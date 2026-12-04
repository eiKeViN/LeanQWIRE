"""Project caches cannot cross incompatible pins or stand in for the selected checks."""

from pathlib import Path
import re
import tempfile
import unittest

from scripts.project_cache import PINS, cache_plan, source_files, write_github_outputs


class ProjectCacheTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.write("lean-toolchain", "leanprover/lean4:v4.36.0\n")
        self.write("lake-manifest.json", '{"packages": []}\n')
        self.write("lakefile.toml", '\n'.join(
            f'[[lean_lib]]\nname = "{name}"\n' for name in ("Demo", "Tests")))
        self.write("Demo.lean", "module\n")
        self.write("Tests/Demo.lean", "import Demo\n")
        self.write(".github/workflows/lean.yml", "name: test\n")
        self.platform = "Linux-X64-ubuntu-24.04"

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def plan(self, scope="all", platform=None):
        return cache_plan(self.root, scope, self.platform if platform is None else platform)

    def test_each_pin_change_blocks_incremental_restore(self):
        for name in PINS:
            with self.subTest(name=name):
                before = self.plan()
                original = (self.root / name).read_text()
                self.write(name, original + "\n")
                after = self.plan()
                self.assertNotEqual(before.compatibility, after.compatibility)
                self.assertFalse(any(before.key.startswith(key) for key in after.restore_keys))
                self.write(name, original)

    def test_platform_release_and_architecture_do_not_share_artifacts(self):
        before = self.plan()
        for platform in ("Linux-X64-ubuntu-26.04", "Linux-ARM64-ubuntu-24.04", "Windows-X64"):
            with self.subTest(platform=platform):
                after = self.plan(platform=platform)
                self.assertFalse(any(before.key.startswith(key) for key in after.restore_keys))

    def test_source_edit_gets_new_key_but_can_incrementally_restore(self):
        before = self.plan()
        self.write("Demo.lean", "module\ndef newValue := 2\n")
        after = self.plan()
        self.assertNotEqual(before.key, after.key)
        self.assertEqual(before.compatibility, after.compatibility)
        self.assertTrue(any(before.key.startswith(key) for key in after.restore_keys))

    def test_added_deleted_and_renamed_sources_change_key(self):
        before = self.plan()
        self.write("Demo/New.lean", "module\n")
        added = self.plan()
        (self.root / "Demo/New.lean").rename(self.root / "Demo/Renamed.lean")
        renamed = self.plan()
        (self.root / "Demo/Renamed.lean").unlink()
        self.assertNotEqual(before.key, added.key)
        self.assertNotEqual(added.key, renamed.key)
        self.assertEqual(before.key, self.plan().key)

    def test_verification_and_workflow_changes_create_new_source_keys(self):
        before = self.plan()
        self.write("scripts/check.py", "raise SystemExit(1)\n")
        self.assertNotEqual(before.key, self.plan().key)
        before = self.plan()
        self.write(".github/workflows/lean.yml", "name: changed\n")
        self.assertNotEqual(before.key, self.plan().key)

    def test_build_outputs_and_prose_do_not_make_self_changing_keys(self):
        before = self.plan()
        self.write(".lake/build/generated.lean", "module\n")
        self.write("node_modules/tool/config.json", "{}\n")
        self.write("docs/history/data/measurement.json", "{}\n")
        self.write("README.md", "Changed prose\n")
        self.write("ViCAR/widget/node_modules/tool/index.js", "export default 1;\n")
        self.write("ViCAR/widget/dist/unrelated.js", "export default 1;\n")
        self.write("Other/dist/diagram.js", "export default 1;\n")
        self.assertEqual(before.key, self.plan().key)
        self.assertIn(".github/workflows/lean.yml", source_files(self.root))

    def test_widget_sources_build_script_and_tests_change_primary_key(self):
        names = (
            "ViCAR/widget/src/panel.tsx", "ViCAR/widget/src/layout.mjs",
            "ViCAR/widget/src/types.ts", "ViCAR/widget/src/style.css",
            "ViCAR/widget/index.html", "ViCAR/widget/build.mjs",
            "ViCAR/widget/tests/layout.test.mjs",
        )
        for name in names:
            with self.subTest(name=name):
                self.write(name, "before\n")
                before = self.plan()
                self.write(name, "after\n")
                after = self.plan()
                self.assertNotEqual(before.key, after.key)
                self.assertEqual(before.compatibility, after.compatibility)
                self.assertTrue(any(before.key.startswith(key) for key in after.restore_keys))

    def test_lean_embedded_bundle_blocks_restore_even_when_lake_trace_omits_it(self):
        name = "ViCAR/widget/dist/diagram.js"
        self.write(name, "export default 'before';\n")
        # This models the pinned Lake trace: only the .lean source appears as an input.
        self.write(".lake/build/lib/lean/ViCAR/Display/Panel.trace",
                   '{"inputs": [["ViCAR/Display/Panel.lean", "unchanged"]]}\n')
        before = self.plan()
        self.write(name, "export default 'after';\n")
        after = self.plan()
        self.assertIn(name, source_files(self.root))
        self.assertNotEqual(before.key, after.key)
        self.assertNotEqual(before.compatibility, after.compatibility)
        self.assertFalse(any(before.key.startswith(key) for key in after.restore_keys))
        (self.root / name).unlink()
        missing = self.plan()
        self.assertFalse(any(after.key.startswith(key) for key in missing.restore_keys))

    def test_missing_empty_and_nonempty_embedded_inputs_are_distinct(self):
        name = "ViCAR/widget/dist/diagram.js"
        missing = self.plan()
        self.write(name, "")
        empty = self.plan()
        self.write(name, "export default 1;\n")
        present = self.plan()
        self.assertEqual(len({p.compatibility for p in (missing, empty, present)}), 3)
        for old, new in ((missing, empty), (empty, present), (present, missing)):
            self.assertFalse(any(old.key.startswith(key) for key in new.restore_keys))

    def test_full_restore_never_selects_a_component_cache(self):
        full, component = self.plan(), self.plan("Demo")
        self.assertNotEqual(full.key, component.key)
        self.assertFalse(any(component.key.startswith(key) for key in full.restore_keys))
        self.assertIn(full.key, component.restore_keys)

    def test_bad_scope_is_rejected_before_constructing_action_inputs(self):
        for scope in ("Tests", "Unknown", "Demo\nkey=other", "all-other"):
            with self.subTest(scope=scope), self.assertRaises(ValueError):
                self.plan(scope)

    def test_action_outputs_preserve_the_same_primary_key(self):
        output = self.root / "outputs"
        plan = self.plan("Demo")
        write_github_outputs(plan, output)
        text = output.read_text()
        self.assertTrue(text.startswith("key=" + plan.key + "\n"))
        self.assertIn("\n".join(plan.restore_keys), text)
        self.assertLessEqual(len(plan.key), 512)


class ProjectCacheWorkflowTests(unittest.TestCase):
    def setUp(self):
        root = Path(__file__).resolve().parents[2]
        self.full = (root / ".github/workflows/lean.yml").read_text()
        self.component = (root / ".github/workflows/component.yml").read_text()
        # Step boundaries are fixed YAML indentation, as in the existing workflow menu test.
        self.steps = re.split(r"(?m)^      - ", self.full)[1:]

    def step(self, action):
        matches = [step for step in self.steps if f"uses: {action}\n" in step]
        self.assertEqual(len(matches), 1)
        return matches[0]

    def test_restore_and_save_use_same_key_and_only_project_build_path(self):
        restore = self.step("actions/cache/restore@v4")
        save = self.step("actions/cache/save@v4")
        for step in (restore, save):
            self.assertIn("path: .lake/build\n", step)
            self.assertIn("key: ${{ steps.project-cache-key.outputs.key }}\n", step)
            self.assertIn("continue-on-error: true\n", step)
        self.assertIn("restore-keys: ${{ steps.project-cache-key.outputs.restore-keys }}", restore)
        self.assertLess(self.full.index(restore), self.full.index("name: Fetch Mathlib cache"))

    def test_save_requires_success_after_every_selected_check(self):
        save = self.step("actions/cache/save@v4")
        self.assertIn("if: success() && steps.project-cache.outputs.cache-hit != 'true'", save)
        self.assertNotIn("always()", save)
        self.assertGreater(self.full.index(save),
                           self.full.index("name: Check source-scale Heisenberg outputs"))
        for step in self.steps:
            if step.startswith(("name: Check ", "name: Build ")):
                self.assertNotIn("project-cache.outputs", step)

    def test_two_manual_entries_and_fresh_audits_are_retained(self):
        for text in (self.full, self.component):
            self.assertIn("  workflow_dispatch:\n", text)
            for event in ("push", "pull_request", "schedule", "workflow_run"):
                self.assertNotIn(f"\n  {event}:", text)
        self.assertIn("uses: ./.github/workflows/lean.yml", self.component)
        self.assertIn('scripts.project_cache "$VALIDATION_COMPONENT"', self.full)
        self.assertIn('scripts.check_component "$VALIDATION_COMPONENT"', self.full)
        self.assertIn("python -B -m scripts.check_audit_coverage", self.full)
        self.assertIn("python -B -m unittest discover -s Tests/Project", self.full)


if __name__ == "__main__":
    unittest.main()
