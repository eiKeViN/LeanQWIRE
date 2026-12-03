import React, { useEffect, useId, useMemo, useRef, useState } from 'react';
import { mapRpcError, PanelWidgetProps, useRpcSession } from '@leanprover/infoview';
import { layoutDiagram, wirePath } from './layout.mjs';
import { createLatestRequest, RequestState } from './request.mjs';
import { downloadPNG } from './png.mjs';
import type { Diagram, DiagramResponse, Node, Point, Scene } from './types';

// This opaque RPC reference is created by `with_vicar_diagrams using M`. It must
// be forwarded unchanged; only the current Infoview goal supplies ctx/mvarId.
type Props = PanelWidgetProps & { monoidal?: unknown };
type Detail = 'compact' | 'standard' | 'expanded';
const limits = {
  compact: { maxDepth: 5, maxNodes: 80 },
  standard: { maxDepth: 12, maxNodes: 250 },
  expanded: { maxDepth: 24, maxNodes: 800 },
};

const css = `
.vicar-diagrams { color:var(--vscode-editor-foreground,#263445); font-size:13px; line-height:1.45; }
.vicar-diagrams * { box-sizing:border-box; }
.vicar-diagrams .vd-toolbar { display:flex; flex-wrap:wrap; align-items:center; gap:8px 12px; margin:0 0 10px; }
.vicar-diagrams .vd-title { font-weight:600; margin-right:auto; }
.vicar-diagrams button,.vicar-diagrams select { font:inherit; color:inherit; background:var(--vscode-input-background,#fff); border:1px solid var(--vscode-input-border,#a9b5c2); border-radius:3px; padding:3px 7px; }
.vicar-diagrams button { cursor:pointer; }
.vicar-diagrams button:disabled { cursor:wait; opacity:.65; }
.vicar-diagrams button:focus-visible,.vicar-diagrams select:focus-visible { outline:2px solid var(--vscode-focusBorder,#2878c7); outline-offset:2px; }
.vicar-diagrams label { display:flex; gap:5px; align-items:center; }
.vicar-diagrams .vd-note { font-size:12px; color:var(--vscode-descriptionForeground,#667788); margin:5px 0; }
.vicar-diagrams .vd-message { padding:10px 12px; border-left:3px solid var(--vscode-textBlockQuote-border,#9aa8b6); background:var(--vscode-textBlockQuote-background,#f5f7f9); }
.vicar-diagrams .vd-error { border-color:var(--vscode-errorForeground,#c63f35); }
.vicar-diagrams .vd-card { border:1px solid var(--vscode-panel-border,#d0d8df); border-radius:4px; margin:8px 0; overflow:hidden; }
.vicar-diagrams .vd-card-heading { display:flex; gap:8px; justify-content:space-between; padding:5px 9px; background:var(--vscode-editorWidget-background,#f5f7f9); border-bottom:1px solid var(--vscode-panel-border,#d0d8df); font-size:12px; }
.vicar-diagrams .vd-card-actions { display:flex; align-items:center; gap:8px; }
.vicar-diagrams .vd-scroll { overflow:auto; max-height:480px; background:var(--vscode-editor-background,#fff); }
.vicar-diagrams svg { display:block; font-family:var(--vscode-editor-font-family,monospace); font-size:12px; }
.vicar-diagrams .vd-wire { fill:none; stroke:var(--vscode-textLink-foreground,#2878c7); stroke-width:1.8; }
.vicar-diagrams .vd-wire-halo { fill:none; stroke:var(--vscode-editor-background,#fff); stroke-width:5; }
.vicar-diagrams .vd-bundle { stroke-width:2.7; stroke-dasharray:5 3; }
.vicar-diagrams .vd-gate { fill:var(--vscode-editorWidget-background,#f4f7fa); stroke:var(--vscode-editor-foreground,#536577); stroke-width:1.1; }
.vicar-diagrams .vd-gate-collapsed { stroke-dasharray:4 3; }
.vicar-diagrams .vd-svg-text { fill:var(--vscode-editor-foreground,#263445); }
.vicar-diagrams .vd-tag { font-size:10px; fill:var(--vscode-descriptionForeground,#667788); }
.vicar-diagrams .vd-port { fill:var(--vscode-editor-background,#fff); stroke:var(--vscode-textLink-foreground,#2878c7); stroke-width:1.3; }
.vicar-diagrams .vd-structure { paint-order:stroke; stroke:var(--vscode-editor-background,#fff); stroke-width:5px; stroke-linejoin:round; }
.vicar-diagrams .vd-relation { text-align:center; font-weight:600; margin:7px 0; }
.vicar-diagrams .vd-paused { color:var(--vscode-editorWarning-foreground,#9a6700); }
`;

function shorten(text: string, count = 24): string {
  const chars = [...text];
  return chars.length > count ? `${chars.slice(0, count - 1).join('')}…` : text;
}

function gateTag(node: Node): string {
  if (node.collapsed) return 'collapsed';
  const tags: Record<string, string> = {
    opaque: 'atom', associator: 'associator', leftUnitor: 'left unitor',
    rightUnitor: 'right unitor', braiding: 'braid', inverse: 'inverse',
    dagger: 'dagger †', transport: 'transport',
  };
  return `${tags[node.atomKind ?? 'opaque'] ?? 'atom'}${node.inverse ? ' ⁻¹' : ''}`;
}

function Gate({ node }: { node: Node }) {
  if (node.kind === 'permutation') return <g data-node={node.id} data-kind={node.atomKind ?? 'permutation'}>
    <title>{node.label} ({gateTag(node)})</title>
    <text className="vd-svg-text vd-structure" x={node.x + node.width / 2} y={node.y + 3}
      textAnchor="middle">{shorten(node.label, 28)}</text>
    <text className="vd-tag vd-structure" x={node.x + node.width / 2} y={node.y + 16}
      textAnchor="middle">{gateTag(node)}</text>
  </g>;
  if (node.kind === 'emptyIdentity') return <g data-node={node.id} data-kind="emptyIdentity">
    <title>Identity on the monoidal unit: no wires</title>
    <text className="vd-svg-text" x={node.x + node.width / 2} y={node.y + node.height / 2}
      textAnchor="middle" dominantBaseline="central">{shorten(node.label)} (0 wires)</text>
  </g>;
  const chars = Math.max(10, Math.floor((node.width - 12) / 7));
  const label = shorten(node.label, chars);
  return <g data-node={node.id} data-kind={node.atomKind ?? 'opaque'}>
    <title>{node.label} · {gateTag(node)} · {node.source.length} inputs, {node.target.length} outputs</title>
    <rect className={`vd-gate${node.collapsed ? ' vd-gate-collapsed' : ''}`}
      x={node.x} y={node.y} width={node.width} height={node.height} rx={4} />
    <text className="vd-svg-text" x={node.x + node.width / 2} y={node.y + node.height / 2 - 4}
      dominantBaseline="central" textAnchor="middle">{label}</text>
    <text className="vd-tag" x={node.x + node.width / 2} y={node.y + node.height / 2 + 13}
      textAnchor="middle">{gateTag(node)}</text>
  </g>;
}

function Boundary({ point, output, width }: { point: Point; output: boolean; width: number }) {
  return <g data-port={point.id}>
    <title>{point.label}{point.bundle ? ' (symbolic or large bundle)' : ''}</title>
    <circle className="vd-port" cx={output ? width : 0} cy={point.y} r={point.bundle ? 3.5 : 2.5} />
    <text className="vd-svg-text" x={output ? width + 9 : -9} y={point.y}
      textAnchor={output ? 'start' : 'end'} dominantBaseline="central">
      {shorten(point.label, 15)}{point.bundle ? ' ⋯' : ''}
    </text>
  </g>;
}

function DiagramSvg({ scene, name }: { scene: Scene; name: string }) {
  const titleId = `vd-${useId().replace(/[^a-zA-Z0-9_-]/g, '')}`;
  const marginX = 128; const marginY = 32;
  const width = scene.width + marginX * 2; const height = scene.height + marginY * 2;
  return <div className="vd-scroll">
    <svg width={width} height={height} viewBox={`0 0 ${width} ${height}`} role="img" aria-labelledby={titleId}>
      <title id={titleId}>{name}. {scene.source.length} input ports, {scene.target.length} output ports. Flow left to right.</title>
      <g transform={`translate(${marginX},${marginY})`}>
        <text className="vd-tag" x={0} y={-15} textAnchor="middle">inputs</text>
        <text className="vd-tag" x={scene.width} y={-15} textAnchor="middle">outputs</text>
        {scene.wires.map(wire => <g key={wire.id}>
          <path className="vd-wire-halo" d={wirePath(wire)} />
          <path className={`vd-wire${wire.bundle ? ' vd-bundle' : ''}`}
            data-from={wire.from.id} data-to={wire.to.id} d={wirePath(wire)} />
        </g>)}
        {scene.nodes.map(node => <Gate key={node.id} node={node} />)}
        {scene.source.map(point => <Boundary key={point.id} point={point} output={false} width={scene.width} />)}
        {scene.target.map(point => <Boundary key={point.id} point={point} output width={scene.width} />)}
      </g>
    </svg>
  </div>;
}

function DiagramCard({ diagram, name, side, detail }: { diagram: Diagram; name: string; side: string; detail: Detail }) {
  const element = useRef<HTMLElement>(null);
  const exportGeneration = useRef(0);
  const [exporting, setExporting] = useState(false);
  const [exportError, setExportError] = useState<string>();
  const [exportNote, setExportNote] = useState<string>();
  useEffect(() => {
    exportGeneration.current += 1;
    setExporting(false); setExportError(undefined); setExportNote(undefined);
    return () => { exportGeneration.current += 1; };
  }, [diagram, detail]);
  const layout = useMemo(() => {
    try { return { scene: layoutDiagram(diagram, limits[detail]) }; }
    catch (error) { return { error: error instanceof Error ? error.message : String(error) }; }
  }, [diagram, detail]);
  if (!layout.scene) return <div className="vd-message vd-error" role="alert">
    Cannot lay out {name.toLowerCase()}: {layout.error}
  </div>;
  const scene = layout.scene;
  async function savePNG() {
    const svg = element.current?.querySelector('svg');
    if (!svg) return;
    const generation = exportGeneration.current;
    setExporting(true); setExportError(undefined); setExportNote(undefined);
    try {
      const image = await downloadPNG(svg, `vicar-${side}.png`);
      if (generation === exportGeneration.current && image.scaled) {
        setExportNote(`PNG scaled to ${image.width} × ${image.height}; all diagram content retained.`);
      }
    } catch (error) {
      if (generation === exportGeneration.current) {
        setExportError(error instanceof Error ? error.message : String(error));
      }
    } finally {
      if (generation === exportGeneration.current) setExporting(false);
    }
  }
  return <section ref={element} className="vd-card" aria-label={name} data-diagram-side={side}>
    <div className="vd-card-heading"><span>{name}</span>
      <span className="vd-card-actions"><span>{scene.source.length} in → {scene.target.length} out
        {scene.collapsedCount > 0 ? ` · ${scene.collapsedCount} collapsed` : ''}</span>
        <button type="button" aria-label={`Download ${name.toLowerCase()} as PNG`}
          disabled={exporting} aria-busy={exporting} onClick={savePNG}>
          {exporting ? 'Exporting…' : 'PNG'}
        </button>
      </span></div>
    <DiagramSvg scene={scene} name={name} />
    {exportError && <div className="vd-message vd-error" role="alert">{exportError}</div>}
    {exportNote && <p className="vd-note" role="status">{exportNote}</p>}
  </section>;
}

function ResponseView({ data, detail }: { data: DiagramResponse; detail: Detail }) {
  if (data.status !== 'ok') return <div className={`vd-message${data.status === 'error' ? ' vd-error' : ''}`} role="status">
    {data.message || (data.status === 'unsupported' ? 'No supported morphism at this goal.' : 'Diagram extraction failed.')}
  </div>;
  if (data.selected) return <>
    <DiagramCard diagram={data.selected} name="Selected expression" side="selected" detail={detail} />
    {data.message && <p className="vd-note">{data.message}</p>}
  </>;
  if (data.lhs && data.rhs) return <>
    <DiagramCard diagram={data.lhs} name="Left side" side="lhs" detail={detail} />
    <div className="vd-relation" aria-label="Goal relation">{data.relationLabel || '='}</div>
    <DiagramCard diagram={data.rhs} name="Right side" side="rhs" detail={detail} />
    {data.message && <p className="vd-note">{data.message}</p>}
  </>;
  if (data.lhs) return <DiagramCard diagram={data.lhs} name="Morphism" side="lhs" detail={detail} />;
  return <div className="vd-message" role="status">The server returned no diagram for this expression.</div>;
}

/** Cursor-synchronous ProofWidgets panel; no pretty-printed Lean is parsed here. */
export default function Panel(props: Props) {
  const rs = useRpcSession();
  const [enabled, setEnabled] = useState(true);
  const [detail, setDetail] = useState<Detail>('standard');
  const selectedGoal = props.selectedLocations[0]?.mvarId;
  const goal = props.goals.find(g => g.mvarId === selectedGoal) ?? props.goals[0];
  const request = useMemo(() => goal ? {
    rs, params: { ctx: goal.ctx, mvarId: goal.mvarId,
      selectedLocations: props.selectedLocations, monoidal: props.monoidal },
  } : undefined, [rs, goal?.ctx, goal?.mvarId, props.selectedLocations, props.monoidal,
    props.pos.uri, props.pos.line, props.pos.character]);
  const controller = useRef(createLatestRequest());
  const [state, setState] = useState<{ request: typeof request; result: RequestState<DiagramResponse> }>();
  const [paused, setPaused] = useState<DiagramResponse>();

  useEffect(() => {
    controller.current.invalidate();
    if (!enabled || !request) return;
    void controller.current.run<DiagramResponse>(
      () => request.rs.call('ViCAR.Display.getDiagram', request.params),
      result => setState({ request, result }),
    );
    return () => controller.current.invalidate();
  }, [request, enabled]);

  // The identity check hides the old diagram on the very render that changes
  // cursor/selection, before useEffect has had an opportunity to start the RPC.
  const current = state?.request === request ? state?.result : undefined;
  const currentData = current?.phase === 'resolved' ? current.data : undefined;
  function toggleLive() {
    controller.current.invalidate();
    if (enabled) setPaused(currentData);
    else { setPaused(undefined); setState(undefined); }
    setEnabled(!enabled);
  }
  return <div className="vicar-diagrams" data-vicar-panel="" data-live={enabled}>
    <style>{css}</style>
    <div className="vd-toolbar">
      <span className="vd-title">String diagrams</span>
      <button type="button" aria-pressed={!enabled} onClick={toggleLive}>{enabled ? 'Pause' : 'Resume'}</button>
      <label>Detail <select value={detail} onChange={event => setDetail(event.target.value as Detail)}>
        <option value="compact">Compact</option><option value="standard">Standard</option><option value="expanded">Expanded</option>
      </select></label>
    </div>
    <p className={`vd-note${enabled ? '' : ' vd-paused'}`}>
      {enabled ? 'Live at cursor' : 'Paused · showing the snapshot from when Pause was pressed'}
      {' · composition → · tensor order ↓'}
    </p>
    {!enabled ? paused ? <ResponseView data={paused} detail={detail} /> :
      <div className="vd-message" role="status">Paused. Resume to load the current goal.</div> :
      !request ? <div className="vd-message" role="status">No active tactic goal at this cursor position.</div> :
      !current || current.phase === 'loading' ? <div className="vd-message" role="status">Loading current goal…</div> :
      current.phase === 'error' ? <div className="vd-message vd-error" role="alert">{mapRpcError(current.error).message}</div> :
      <ResponseView data={current.data} detail={detail} />}
    <p className="vd-note">Port labels come from Lean types. Dashed wires are symbolic or large bundles. Unknown atoms retain their typed boundaries.</p>
  </div>;
}
