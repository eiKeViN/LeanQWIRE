/** Pure layout of typed diagrams. Wires expose endpoint identities for topology checks. */
export class LayoutError extends Error {
  constructor(message) { super(message); this.name = 'LayoutError'; }
}

const ROW = 30;
const MARGIN = 38;
const GAP = 42;
const PARALLEL_GAP = 28;
const PORT_LIMIT = 128;

function ports(value, location) {
  if (!Array.isArray(value)) throw new LayoutError(`${location} must be a port array`);
  if (value.length > PORT_LIMIT) throw new LayoutError(`${location} exceeds ${PORT_LIMIT} ports; use bundles`);
  for (const p of value) {
    if (!p || typeof p.label !== 'string') throw new LayoutError(`${location} contains an invalid label`);
  }
  return value;
}

function validate(d) {
  if (!d || !['atom', 'identity', 'composition', 'tensor'].includes(d.kind)) {
    throw new LayoutError('Unknown diagram operation');
  }
  ports(d.source, 'Source'); ports(d.target, 'Target');
  if (!Array.isArray(d.children)) throw new LayoutError('Diagram children must be an array');
  if ((d.kind === 'composition' || d.kind === 'tensor') && d.children.length !== 2) {
    throw new LayoutError(`${d.kind} requires exactly two children`);
  }
  if ((d.kind === 'atom' || d.kind === 'identity') && d.children.length !== 0) {
    throw new LayoutError(`${d.kind} cannot contain children`);
  }
}

function emptyScene(width, height) {
  return { width, height, source: [], target: [], nodes: [], wires: [], points: [], collapsedCount: 0 };
}

function point(scene, id, x, y, port, side, index) {
  const p = { id, x, y, label: port.label, bundle: !!port.bundle, side, index };
  scene.points.push(p);
  return p;
}

function wire(scene, from, to) {
  scene.wires.push({ id: `${from.id}->${to.id}`, from, to, bundle: from.bundle || to.bundle });
}

function translated(scene, dx, dy) {
  const points = scene.points.map(p => ({ ...p, x: p.x + dx, y: p.y + dy }));
  const byId = new Map(points.map(p => [p.id, p]));
  const move = p => byId.get(p.id);
  return {
    ...scene, points,
    source: scene.source.map(move), target: scene.target.map(move),
    wires: scene.wires.map(w => ({ ...w, from: move(w.from), to: move(w.to) })),
    nodes: scene.nodes.map(n => ({
      ...n, x: n.x + dx, y: n.y + dy, source: n.source.map(move), target: n.target.map(move),
    })),
  };
}

function merge(scene, child) {
  scene.points.push(...child.points); scene.wires.push(...child.wires); scene.nodes.push(...child.nodes);
  scene.collapsedCount += child.collapsedCount;
}

function outer(scene, path, d, sourcePositions, targetPositions) {
  scene.source = d.source.map((p, i) => point(scene, `${path}:source:${i}`, 0,
    sourcePositions[i], p, 'source', i));
  scene.target = d.target.map((p, i) => point(scene, `${path}:target:${i}`, scene.width,
    targetPositions[i], p, 'target', i));
}

function rowPositions(count, height) {
  return Array.from({ length: count }, (_, i) => (height - (count - 1) * ROW) / 2 + i * ROW);
}

function label(d, collapsed) {
  if (collapsed && d.kind === 'composition') return 'Sequence';
  if (collapsed && d.kind === 'tensor') return 'Parallel';
  return typeof d.label === 'string' && d.label ? d.label : (d.kind === 'identity' ? '𝟙' : 'Morphism');
}

function permutation(d) {
  if (d.permutation === undefined || d.permutation === null) return null;
  const p = d.permutation;
  // Lean's encoder uses [] for an atom without a declared routing. In particular,
  // the empty array must not turn an opaque scalar into a transparent identity.
  if (Array.isArray(p) && p.length === 0) return null;
  const n = d.source.length;
  if (!Array.isArray(p) || p.length !== n || d.target.length !== n ||
      p.some(i => !Number.isInteger(i) || i < 0 || i >= n) || new Set(p).size !== n) {
    throw new LayoutError('Permutation must bijectively map output ports to input ports');
  }
  return p;
}

function leaf(d, path, collapsed) {
  const count = Math.max(d.source.length, d.target.length);
  const height = Math.max(74, (count - 1) * ROW + 54);
  const title = label(d, collapsed);
  const bodyWidth = Math.max(94, Math.min(220, [...title].length * 7 + 28));
  const width = bodyWidth + MARGIN * 2;
  const scene = emptyScene(width, height);
  outer(scene, path, d, rowPositions(d.source.length, height), rowPositions(d.target.length, height));
  if (!collapsed && d.kind === 'identity') {
    if (d.source.length !== d.target.length) throw new LayoutError('Identity boundaries have different arities');
    scene.source.forEach((p, i) => wire(scene, p, scene.target[i]));
    if (count === 0) scene.nodes.push({
      id: `${path}:node`, kind: 'emptyIdentity', label: title, x: MARGIN, y: 19,
      width: bodyWidth, height: 36, source: [], target: [], inverse: false,
    });
    return scene;
  }
  const perm = !collapsed ? permutation(d) : null;
  if (perm) {
    perm.forEach((input, output) => wire(scene, scene.source[input], scene.target[output]));
    scene.nodes.push({
      id: `${path}:node`, kind: 'permutation', atomKind: d.atomKind, label: title,
      inverse: !!d.inverse, x: MARGIN, y: 8, width: bodyWidth, height: height - 16,
      source: [...scene.source], target: [...scene.target], permutation: [...perm],
    });
    return scene;
  }
  const source = d.source.map((p, i) => point(scene, `${path}:node:source:${i}`, MARGIN,
    scene.source[i].y, p, 'source', i));
  const target = d.target.map((p, i) => point(scene, `${path}:node:target:${i}`, MARGIN + bodyWidth,
    scene.target[i].y, p, 'target', i));
  source.forEach((p, i) => wire(scene, scene.source[i], p));
  target.forEach((p, i) => wire(scene, p, scene.target[i]));
  scene.nodes.push({
    id: `${path}:node`, kind: 'box', atomKind: d.atomKind ?? 'opaque', label: title,
    inverse: !!d.inverse, x: MARGIN, y: 12, width: bodyWidth, height: height - 24,
    source, target, collapsed, originalKind: d.kind,
  });
  if (collapsed) scene.collapsedCount = 1;
  return scene;
}

function boundedInteger(value, fallback, minimum, maximum) {
  return Number.isInteger(value) ? Math.min(maximum, Math.max(minimum, value)) : fallback;
}

/**
 * Render time left-to-right and tensor order top-to-bottom. Declared ports remain
 * present when detail limits collapse a subtree; opaque boxes do not invent an
 * internal source/target correspondence.
 */
export function layoutDiagram(diagram, options = {}) {
  const maxDepth = boundedInteger(options.maxDepth, 12, 0, 50);
  const maxNodes = boundedInteger(options.maxNodes, 250, 0, 2000);
  let visited = 0;
  function visit(d, path, depth) {
    validate(d);
    visited += 1;
    if (d.collapsed || depth >= maxDepth || visited > maxNodes) return leaf(d, path, true);
    if (d.kind === 'atom' || d.kind === 'identity') return leaf(d, path, false);
    const left = visit(d.children[0], `${path}/0`, depth + 1);
    const right = visit(d.children[1], `${path}/1`, depth + 1);
    if (d.kind === 'composition') {
      if (left.target.length !== right.source.length) {
        throw new LayoutError('Composition boundaries have different arities');
      }
      if (d.source.length !== left.source.length || d.target.length !== right.target.length) {
        throw new LayoutError('Composition outer boundaries disagree with its children');
      }
      const height = Math.max(left.height, right.height);
      const a = translated(left, 0, (height - left.height) / 2);
      const b = translated(right, left.width + GAP, (height - right.height) / 2);
      const scene = emptyScene(left.width + GAP + right.width, height);
      merge(scene, a); merge(scene, b);
      outer(scene, path, d, a.source.map(p => p.y), b.target.map(p => p.y));
      scene.source.forEach((p, i) => wire(scene, p, a.source[i]));
      a.target.forEach((p, i) => wire(scene, p, b.source[i]));
      b.target.forEach((p, i) => wire(scene, p, scene.target[i]));
      return scene;
    }
    if (d.source.length !== left.source.length + right.source.length ||
        d.target.length !== left.target.length + right.target.length) {
      throw new LayoutError('Tensor outer boundaries disagree with its children');
    }
    const width = Math.max(left.width, right.width);
    const a = translated(left, (width - left.width) / 2, 0);
    const b = translated(right, (width - right.width) / 2, left.height + PARALLEL_GAP);
    const scene = emptyScene(width, left.height + PARALLEL_GAP + right.height);
    merge(scene, a); merge(scene, b);
    const sources = [...a.source, ...b.source]; const targets = [...a.target, ...b.target];
    outer(scene, path, d, sources.map(p => p.y), targets.map(p => p.y));
    scene.source.forEach((p, i) => wire(scene, p, sources[i]));
    targets.forEach((p, i) => wire(scene, p, scene.target[i]));
    return scene;
  }
  const scene = visit(diagram, 'diagram', 0);
  return { ...scene, visitedNodes: visited };
}

/** Cubic connectors preserve port order without treating a visual crossing as a junction. */
export function wirePath(wire) {
  const a = wire.from; const b = wire.to;
  const middle = (a.x + b.x) / 2;
  return `M ${a.x} ${a.y} C ${middle} ${a.y}, ${middle} ${b.y}, ${b.x} ${b.y}`;
}
