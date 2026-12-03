#!/usr/bin/env python3
"""Exercise ViCAR diagrams in real VS Code, Lean LSP and Infoview.

Requires Playwright, Pillow, an installed Chromium executable, code-server and an
extensions directory containing the official ``leanprover.lean4`` extension.
Build the Lean project before running. No toolchains or extensions are installed
by this check. The caller's Elan/PATH environment selects the pinned toolchain.
The server defaults to four Lean threads, matching the editor acceptance setup.
``LEAN_NUM_THREADS`` can override this.
An empty temporary workspace avoids indexing dependency caches; the real Lean
example is opened by absolute path and resolves its own project's lakefile.
"""

from __future__ import annotations

import argparse
import contextlib
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import tempfile
import time
import traceback
import urllib.parse
import urllib.request


SETTINGS = {
    "workbench.startupEditor": "none",
    "workbench.welcomePage.walkthroughs.openOnInstall": False,
    "security.workspace.trust.enabled": False,
    "telemetry.telemetryLevel": "off",
    "update.mode": "none",
    "extensions.autoUpdate": False,
    "extensions.autoCheckUpdates": False,
    "chat.disableAIFeatures": True,
    "lean4.infoview.autoOpen": True,
    "lean4.infoview.autoOpenShowsGoal": True,
    "lean4.automaticallyBuildDependencies": False,
    "editor.fontSize": 14,
    "files.watcherExclude": {"**/.lake/**": True, "**/node_modules/**": True},
}

# Stable mathematical/layout attributes, excluding React's generated title IDs.
SCENE_JS = """svg => ({
  width: Number(svg.getAttribute('width')),
  height: Number(svg.getAttribute('height')),
  ports: [...svg.querySelectorAll('[data-port]')].map(p => ({
    id: p.getAttribute('data-port'), title: p.querySelector('title').textContent,
    x: Number(p.querySelector('circle').getAttribute('cx')),
    y: Number(p.querySelector('circle').getAttribute('cy'))
  })),
  wires: [...svg.querySelectorAll('path[data-from]')].map(p => ({
    from: p.getAttribute('data-from'), to: p.getAttribute('data-to'),
    path: p.getAttribute('d'), bundle: p.classList.contains('vd-bundle')
  })),
  nodes: [...svg.querySelectorAll('[data-node]')].map(n => ({
    id: n.getAttribute('data-node'), kind: n.getAttribute('data-kind'),
    title: n.querySelector('title').textContent,
    boxes: [...n.querySelectorAll('rect')].map(r => ({
      x: r.getAttribute('x'), y: r.getAttribute('y'),
      width: r.getAttribute('width'), height: r.getAttribute('height')
    }))
  }))
})"""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def wait_for(page, predicate, description: str, timeout: float):
    deadline = time.monotonic() + timeout
    last_error = None
    while time.monotonic() < deadline:
        try:
            value = predicate()
            if value:
                return value
        except AssertionError:
            raise
        except Exception as error:
            last_error = error
        page.wait_for_timeout(100)
    suffix = f": {last_error}" if last_error else ""
    raise AssertionError(f"Timed out waiting for {description}{suffix}")


def infoview_frame(page):
    # VS Code's live webview contents occupy the child of the webview shell.
    for frame in page.frames:
        if "/webview/" in frame.url and "fake.html" in frame.url:
            return frame
    return None


def open_file(page, path: Path, timeout: float) -> None:
    page.keyboard.press("Escape")
    page.keyboard.press("Control+p")
    quick = page.locator(".quick-input-widget")
    quick.locator("input").fill(str(path))
    result = quick.get_by_text(path.name, exact=True).first
    result.wait_for(state="visible", timeout=timeout * 1000)
    result.click()
    quick.wait_for(state="hidden", timeout=timeout * 1000)


def go_to(page, line: int, column: int, timeout: float) -> None:
    page.keyboard.press("Escape")
    # Clicking an Infoview control can make its editor group active. Return to
    # the actual text editor before invoking VS Code's Go to Line command.
    page.locator(".monaco-editor textarea").first.focus(timeout=timeout * 1000)
    page.wait_for_function("document.activeElement?.closest('.monaco-editor') !== null",
                           timeout=timeout * 1000)
    page.keyboard.press("Control+g")
    quick = page.locator(".quick-input-widget")
    quick.wait_for(state="visible", timeout=timeout * 1000)
    # The colon is the Go to Line provider prefix, not part of the line number.
    quick.locator("input").fill(f":{line}:{column}")
    page.wait_for_timeout(200)
    page.keyboard.press("Enter")
    quick.wait_for(state="hidden", timeout=timeout * 1000)


def marker_positions(source: str) -> dict[str, tuple[int, int]]:
    positions = {}
    for number, text in enumerate(source.splitlines(), 1):
        match = re.search(r"-- (display-[a-z-]+)\s*$", text)
        if match:
            require(match[1] not in positions, f"Duplicate marker {match[1]}")
            positions[match[1]] = (number, text.index("skip") + 1)
    return positions


def at_marker(page, positions, marker: str, timeout: float):
    require(marker in positions, f"Missing example marker {marker}")
    line, column = positions[marker]
    print(f"Moving editor cursor to {marker} ({line}:{column})", flush=True)
    go_to(page, line, column, timeout)
    location = f"DisplayExamples.lean:{line}:{column - 1}"

    def current():
        frame = infoview_frame(page)
        text = frame.locator("body").inner_text(timeout=1000) if frame else ""
        require("Imports are out of date" not in text,
                "Lean reports stale imports; rebuild DisplayExamples and its dependencies before this check")
        if location in text:
            panel = frame.locator("[data-vicar-panel]")
            if panel.count() == 1:
                return frame, panel
        return None

    return wait_for(page, current, f"current Infoview panel at {marker}", timeout)


def scenes(panel, sides=("lhs", "rhs")):
    result = {}
    for side in sides:
        svg = panel.locator(f'[data-diagram-side="{side}"] svg')
        if svg.count() != 1:
            return None
        result[side] = svg.evaluate(SCENE_JS)
    return result


def ready_scenes(page, panel, timeout: float, sides=("lhs", "rhs")):
    return wait_for(page, lambda: scenes(panel, sides), "rendered diagram SVGs", timeout)


def boundary_count(scene, side: str) -> int:
    return sum(port["id"].startswith(f"diagram:{side}:") for port in scene["ports"])


def direct_routing(scene):
    """Read actual displayed root output -> root input edges."""
    routes = {}
    for wire in scene["wires"]:
        source = re.fullmatch(r"diagram:source:(\d+)", wire["from"])
        target = re.fullmatch(r"diagram:target:(\d+)", wire["to"])
        if source and target:
            routes[int(target[1])] = int(source[1])
    return [routes[index] for index in range(len(routes))]


def has_crossing(scene) -> bool:
    for wire in scene["wires"]:
        source = re.fullmatch(r"(.+):source:(\d+)", wire["from"])
        target = re.fullmatch(r"(.+):target:(\d+)", wire["to"])
        if source and target and source[1] == target[1] and source[2] != target[2]:
            return True
    return False


def scene_summary(scene):
    return {
        "inputs": boundary_count(scene, "source"),
        "outputs": boundary_count(scene, "target"),
        "width": scene["width"],
        "nodes": len(scene["nodes"]),
        "wires": len(scene["wires"]),
        "bundled_wires": sum(wire["bundle"] for wire in scene["wires"]),
    }


def download_png(args, page, panel, side: str, name: str, scene, *, require_offscreen=False):
    """Use the actual Infoview button and inspect the browser's downloaded image."""
    from PIL import Image

    card = panel.locator(f'[data-diagram-side="{side}"]')
    svg = card.locator("svg")
    background = svg.evaluate("svg => getComputedStyle(svg.parentElement).backgroundColor")
    hidden_ports = svg.evaluate("""svg => [...svg.querySelectorAll('[data-port] circle')]
      .map(circle => {
        const point = svg.createSVGPoint();
        point.x = circle.cx.baseVal.value; point.y = circle.cy.baseVal.value;
        const position = point.matrixTransform(circle.getCTM());
        return { x: position.x, y: position.y };
      }).filter(point => point.x > svg.parentElement.clientWidth + 5)""")
    if require_offscreen:
        require(bool(hidden_ports), "The wide-diagram export fixture did not extend beyond its viewport")
    with page.expect_download(timeout=args.timeout * 1000) as event:
        card.get_by_role("button", name=re.compile(r"^Download .+ as PNG$")).click()
    download = event.value
    require(download.suggested_filename == f"vicar-{side}.png",
            "The PNG button downloaded a different diagram's file")
    path = args.report.with_name(f"{args.report.stem}-{name}.png")
    download.save_as(str(path))
    payload = path.read_bytes()
    require(payload.startswith(b"\x89PNG\r\n\x1a\n"), "The downloaded file is not a PNG")
    with Image.open(path) as image:
        require(image.format == "PNG", "The browser download is not a decoded PNG")
        require(image.size == (int(scene["width"]), int(scene["height"])),
                "The PNG clipped the full SVG to its visible scroll viewport")
        rgb = image.convert("RGB")
        require(any(low != high for low, high in rgb.getextrema()),
                "The downloaded PNG is blank")
        for port in hidden_ports:
            patch = rgb.crop((max(0, int(port["x"]) - 5), max(0, int(port["y"]) - 5),
                              min(image.width, int(port["x"]) + 6),
                              min(image.height, int(port["y"]) + 6)))
            require(any(low != high for low, high in patch.getextrema()),
                    "The PNG omitted a wire port outside the visible SVG viewport")
        color = re.fullmatch(r"rgb\((\d+),\s*(\d+),\s*(\d+)\)", background)
        if color:
            require(rgb.getpixel((0, 0)) == tuple(map(int, color.groups())),
                    "The PNG lost the editor's actual background color")
        details = {"width": image.width, "height": image.height,
                   "background": background, "nonblank": True,
                   "offscreen_ports_checked": len(hidden_ports)}
    return {"file": str(path), "filename": download.suggested_filename,
            "bytes": len(payload), "sha256": hashlib.sha256(payload).hexdigest(), **details}


@contextlib.contextmanager
def editor_session(args, profile: Path, log):
    from playwright.sync_api import sync_playwright

    env = os.environ.copy()
    if env.get("ELAN_HOME"):
        env["PATH"] = str(Path(env["ELAN_HOME"]) / "bin") + os.pathsep + env["PATH"]
    env.setdefault("LEAN_NUM_THREADS", "4")
    settings = profile / "User" / "settings.json"
    settings.parent.mkdir(parents=True)
    # VS Code can resolve a login shell environment for its extension host.
    # Preserve the tool paths explicitly for Lean's subprocesses as well.
    settings_data = {**SETTINGS, "lean4.envPathExtensions": env["PATH"].split(os.pathsep)}
    settings.write_text(json.dumps(settings_data, indent=2) + "\n")
    workspace = profile / "workspace"
    workspace.mkdir()
    server = subprocess.Popen(
        [str(args.code_server), "--bind-addr", f"127.0.0.1:{args.port}",
         "--auth", "none", "--disable-telemetry", "--disable-update-check",
         "--extensions-dir", str(args.extensions_dir), "--user-data-dir", str(profile),
         str(workspace)], env=env, stdout=log, stderr=subprocess.STDOUT,
        start_new_session=True,
    )
    origin = f"http://127.0.0.1:{args.port}"
    try:
        deadline = time.monotonic() + args.timeout
        while True:
            if server.poll() is not None:
                raise RuntimeError(f"code-server exited with status {server.returncode}")
            try:
                urllib.request.urlopen(origin + "/", timeout=1).close()
                break
            except OSError:
                if time.monotonic() >= deadline:
                    raise TimeoutError("code-server HTTP startup")
                time.sleep(0.1)
        # Keep browser and server in this process namespace: execution cells can
        # have separate loopback networks even when they share the filesystem.
        with sync_playwright() as playwright:
            browser = playwright.chromium.launch(
                executable_path=str(args.browser), headless=True,
                args=["--no-sandbox", "--disable-dev-shm-usage"],
            )
            page = browser.new_page(viewport={"width": 1600, "height": 1100})
            page.goto(origin + "/?folder=" + urllib.parse.quote(str(workspace), safe="/"),
                      wait_until="domcontentloaded")
            page.wait_for_selector(".monaco-workbench", timeout=args.timeout * 1000)
            try:
                yield page
            finally:
                browser.close()
    finally:
        # code-server owns child extension hosts and Lean workers. Reap its
        # entire process group so repeated checks cannot retain old servers.
        with contextlib.suppress(ProcessLookupError):
            os.killpg(server.pid, signal.SIGTERM)
        try:
            server.wait(timeout=10)
        except subprocess.TimeoutExpired:
            with contextlib.suppress(ProcessLookupError):
                os.killpg(server.pid, signal.SIGKILL)
            server.wait(timeout=5)


def run_checks(args, page, positions, report):
    def record(name, details):
        report["checks"].append({"name": name, "status": "passed", **details})
        print(f"PASS {name}", flush=True)
        if args.screenshots:
            path = args.report.with_name(f"{args.report.stem}-{name}.png")
            page.screenshot(path=str(path), full_page=True)
            report["checks"][-1]["screenshot"] = str(path)

    open_file(page, args.repo / "Tests/ViCAR/DisplayExamples.lean", args.timeout)
    _, panel = at_marker(page, positions, "display-native-before", args.timeout)
    before = ready_scenes(page, panel, args.timeout)
    require(panel.get_attribute("data-live") == "true", "Panel did not start live")
    require(all(boundary_count(scene, side) == 1 for scene in before.values()
                for side in ("source", "target")), "Native arrows lost their typed boundaries")
    record("native-equation", {side: scene_summary(scene) for side, scene in before.items()})
    record("native-full-png", download_png(args, page, panel, "lhs", "native-export", before["lhs"],
                                           require_offscreen=True))

    panel.get_by_role("button", name="Pause", exact=True).click()
    require(panel.get_attribute("data-live") == "false", "Pause did not disable live updates")
    _, panel = at_marker(page, positions, "display-native-after", args.timeout)
    page.wait_for_timeout(300)
    frozen = ready_scenes(page, panel, args.timeout)
    require(panel.get_attribute("data-live") == "false", "Cursor movement reset Pause")
    require(frozen == before, "Paused SVG changed when the actual editor cursor moved")
    record("pause-at-new-cursor", {"scene_unchanged": True})

    panel.get_by_role("button", name="Resume", exact=True).click()
    after = wait_for(page, lambda: (value if (value := scenes(panel)) and value != before else None),
                     "resumed diagram after the actual rewrite", args.timeout)
    require(panel.get_attribute("data-live") == "true", "Resume did not enable live updates")
    require(after["rhs"] == before["rhs"], "The unchanged equation side changed its SVG")
    require(len(after["lhs"]["wires"]) < len(before["lhs"]["wires"]),
            "Rewriting away an identity did not remove its displayed wires")
    require(after["lhs"]["width"] < before["lhs"]["width"],
            "Rewriting away an identity did not shorten the displayed composition")
    record("resume-after-rewrite", {"before": scene_summary(before["lhs"]),
                                     "after": scene_summary(after["lhs"])})

    _, panel = at_marker(page, positions, "display-types", args.timeout)
    types = ready_scenes(page, panel, args.timeout)
    require(all(boundary_count(scene, side) == 2 for scene in types.values()
                for side in ("source", "target")), "Types product did not have two typed ports")
    require(has_crossing(types["lhs"]), "Actual Types braiding did not display a crossing")
    record("types-product-crossing", {side: scene_summary(scene) for side, scene in types.items()})

    _, panel = at_marker(page, positions, "display-zx", args.timeout)
    zx = ready_scenes(page, panel, args.timeout)
    require(all(boundary_count(scene, side) == 3 for scene in zx.values()
                for side in ("source", "target")), "Concrete ZX block swap lost its three ports")
    require(direct_routing(zx["rhs"]) == [1, 2, 0],
            f"Unequal ZX blocks have incorrect displayed routing: {direct_routing(zx['rhs'])}")
    record("zx-unequal-blocks", {"output_to_input": direct_routing(zx["rhs"]),
                                 **scene_summary(zx["rhs"])})
    if args.screenshots:
        path = args.report.with_name(args.report.stem + "-zx-panel.png")
        panel.screenshot(path=str(path))
        report["checks"][-1]["panel_screenshot"] = str(path)
    record("zx-braid-png", download_png(args, page, panel, "rhs", "zx-export", zx["rhs"]))

    _, panel = at_marker(page, positions, "display-zx-symbolic", args.timeout)
    symbolic = ready_scenes(page, panel, args.timeout)
    require(all(any(wire["bundle"] for wire in scene["wires"])
                and any("n" in port["title"] for port in scene["ports"])
                for scene in symbolic.values()), "Symbolic ZX registers were not labelled bundles")
    record("zx-symbolic-bundles", {side: scene_summary(scene) for side, scene in symbolic.items()})

    _, panel = at_marker(page, positions, "display-zx-zero", args.timeout)
    scalar = ready_scenes(page, panel, args.timeout)
    require(all(not scene["ports"] and not scene["wires"]
                and any(node["boxes"] for node in scene["nodes"])
                for scene in scalar.values()), "Zero-wire ZX scalar needs a visible box and no ports")
    require(all(box["width"] != "0" and box["height"] != "0"
                for scene in scalar.values() for node in scene["nodes"] for box in node["boxes"]),
            "Scalar box has no visible area")
    record("zx-zero-wire-scalar", {side: scene_summary(scene) for side, scene in scalar.items()})
    record("zx-zero-wire-png", download_png(args, page, panel, "rhs", "scalar-export", scalar["rhs"]))

    _, panel = at_marker(page, positions, "display-zx-before-normalize", args.timeout)
    raw = ready_scenes(page, panel, args.timeout)
    require("Exact ZX" in panel.get_by_label("Goal relation").inner_text(),
            "The raw scene lost its Exact scalar policy")
    require(all(boundary_count(scene, side) == 3 for scene in raw.values()
                for side in ("source", "target")), "The raw normalizer input lost its three ports")
    record("zx-before-native-normalize", {side: scene_summary(scene) for side, scene in raw.items()})

    frame, panel = at_marker(page, positions, "display-zx-after-normalize", args.timeout)
    wait_for(page, lambda: "vicarMonoidal" in frame.locator("body").inner_text(timeout=1000),
             "the actual native quotient goal and its selected monoidal instance", args.timeout)
    normalized = wait_for(page,
                          lambda: (value if (value := scenes(panel)) and value != raw else None),
                          "a fresh native quotient scene after normalization", args.timeout)
    require("Exact ZX" in panel.get_by_label("Goal relation").inner_text(),
            "Native quotient display lost its selected Exact scalar policy")
    require(all(boundary_count(scene, side) == 3 for scene in normalized.values()
                for side in ("source", "target")),
            "The selected quotient display lost its actual three-wire ZX boundaries")
    record("zx-after-native-normalize", {"native_goal_context": True, "scene_refreshed": True,
           **{side: scene_summary(scene) for side, scene in normalized.items()}})

    frame, panel = at_marker(page, positions, "display-native-before", args.timeout)
    ready_scenes(page, panel, args.timeout)
    # Shift-click the actual interactive subexpression in the goal, not the
    # hypothesis declaration or SVG label. Infoview then supplies its selection.
    morphism = frame.locator('span[data-has-tooltip-on-hover="true"]').filter(
        has_text=re.compile(r"^f$")).last
    morphism.wait_for(state="visible", timeout=args.timeout * 1000)
    morphism.click(modifiers=["Shift"])
    selected = ready_scenes(page, panel, args.timeout, sides=("selected",))["selected"]
    require(frame.locator("span.highlight-selected").filter(has_text=re.compile(r"^f$")).count() > 0,
            "The actual goal subexpression was not selected")
    require(boundary_count(selected, "source") == 1 and boundary_count(selected, "target") == 1,
            "Selected morphism lost its source or target")
    require(len(selected["nodes"]) == 1 and selected["nodes"][0]["title"].startswith("f ·"),
            "Selected SVG was not the selected morphism f")
    require(panel.locator('[data-diagram-side="lhs"], [data-diagram-side="rhs"]').count() == 0,
            "Selection retained stale equation diagrams")
    record("actual-expression-selection", scene_summary(selected))
    record("selected-expression-png",
           download_png(args, page, panel, "selected", "selected-export", selected))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--code-server", required=True, type=Path)
    parser.add_argument("--browser", required=True, type=Path)
    parser.add_argument("--extensions-dir", required=True, type=Path)
    parser.add_argument("--report", required=True, type=Path)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--port", type=int, default=8765)
    parser.add_argument("--timeout", type=float, default=90)
    parser.add_argument("--screenshots", action="store_true",
                        help="Save screenshots beside the JSON report")
    args = parser.parse_args()
    for name in ("code_server", "browser", "extensions_dir", "repo", "report"):
        setattr(args, name, getattr(args, name).expanduser().resolve())
    for name in ("code_server", "browser", "extensions_dir", "repo"):
        if not getattr(args, name).exists():
            parser.error(f"--{name.replace('_', '-')} does not exist: {getattr(args, name)}")
    if not 1 <= args.port <= 65535 or args.timeout <= 0:
        parser.error("--port must be 1..65535 and --timeout must be positive")
    args.report.parent.mkdir(parents=True, exist_ok=True)
    example = args.repo / "Tests/ViCAR/DisplayExamples.lean"
    report = {"status": "failed", "checks": [], "repo": str(args.repo),
              "example": str(example), "transport": "real VS Code + Lean LSP + Infoview",
              "workspace": "isolated temporary workspace; actual project file opened by absolute path",
              "screenshots_requested": args.screenshots}
    log_path = args.report.with_suffix(".server.log")
    report["server_log"] = str(log_path)
    try:
        source = example.read_text()
        report["example_sha256"] = hashlib.sha256(source.encode()).hexdigest()
        report["toolchain"] = (args.repo / "lean-toolchain").read_text().strip()
        report["lean_extensions"] = []
        for manifest in args.extensions_dir.glob("leanprover.lean4-*/package.json"):
            data = json.loads(manifest.read_text())
            report["lean_extensions"].append({"version": data["version"], "path": str(manifest.parent)})
        require(bool(report["lean_extensions"]), "No official leanprover.lean4 extension found")
        positions = marker_positions(source)
        with tempfile.TemporaryDirectory(prefix="leanqwire-editor-") as directory:
            with log_path.open("w") as log:
                with editor_session(args, Path(directory), log) as page:
                    report["browser_version"] = page.context.browser.version
                    report["browser_errors"] = []
                    page.on("pageerror", lambda error: report["browser_errors"].append(str(error)))
                    try:
                        run_checks(args, page, positions, report)
                    except Exception as error:
                        report["check_error"] = f"{type(error).__name__}: {error}"
                        report["page_url"] = page.url
                        report["frame_urls"] = [frame.url for frame in page.frames]
                        with contextlib.suppress(Exception):
                            report["editor_text"] = page.locator("body").inner_text(timeout=2000)
                        with contextlib.suppress(Exception):
                            frame = infoview_frame(page)
                            if frame:
                                report["infoview_text"] = frame.locator("body").inner_text(timeout=2000)
                        if args.screenshots:
                            path = args.report.with_name(args.report.stem + "-failure.png")
                            with contextlib.suppress(Exception):
                                page.screenshot(path=str(path), full_page=True, timeout=5000)
                                report["failure_screenshot"] = str(path)
                        raise
        report["status"] = "passed"
    except Exception as error:
        report["error"] = f"{type(error).__name__}: {error}"
        report["traceback"] = traceback.format_exc()
        print(report["error"], flush=True)
    finally:
        args.report.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    print(f"{report['status'].upper()}: {args.report}", flush=True)
    return 0 if report["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
