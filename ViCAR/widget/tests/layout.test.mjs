import test from 'node:test';
import assert from 'node:assert/strict';
import { layoutDiagram, LayoutError } from '../src/layout.mjs';

const ports = (...labels) => labels.map(label => ({ label }));
const atom = (label, source, target, extra = {}) => ({
  kind: 'atom', label, source, target, children: [], ...extra,
});
const identity = (...labels) => ({
  kind: 'identity', label: 'id', source: ports(...labels), target: ports(...labels), children: [],
});
const compose = (...children) => ({
  kind: 'composition', label: '≫', source: children[0].source,
  target: children.at(-1).target, children,
});
const tensor = (...children) => ({
  kind: 'tensor', label: '⊗', source: children.flatMap(c => c.source),
  target: children.flatMap(c => c.target), children,
});
const braid = (inverse = false) => atom(
  inverse ? 'β⁻¹' : 'β',
  inverse ? ports('B₀', 'B₁', 'A') : ports('A', 'B₀', 'B₁'),
  inverse ? ports('A', 'B₀', 'B₁') : ports('B₀', 'B₁', 'A'),
  { atomKind: 'braiding', inverse, permutation: inverse ? [2, 0, 1] : [1, 2, 0] },
);

// Follow declared wire endpoints rather than infer connectivity from SVG pixels.
// Opaque gates intentionally have no inferred internal input/output correspondence.
function reaches(scene, from, to) {
  const queue = [from.id];
  const seen = new Set();
  const next = new Map();
  for (const wire of scene.wires) {
    assert.ok(wire.from.id && wire.to.id, 'every wire must have stable endpoint identifiers');
    if (!next.has(wire.from.id)) next.set(wire.from.id, []);
    next.get(wire.from.id).push(wire.to.id);
  }
  while (queue.length) {
    const current = queue.shift();
    if (current === to.id) return true;
    if (seen.has(current)) continue;
    seen.add(current);
    queue.push(...(next.get(current) ?? []));
  }
  return false;
}

function finiteScene(scene) {
  assert.ok(Number.isFinite(scene.width) && scene.width > 0);
  assert.ok(Number.isFinite(scene.height) && scene.height > 0);
  for (const point of [...scene.source, ...scene.target]) {
    assert.ok(Number.isFinite(point.x) && Number.isFinite(point.y));
  }
  for (const node of scene.nodes) {
    for (const key of ['x', 'y', 'width', 'height']) assert.ok(Number.isFinite(node[key]));
  }
}

function assertBijection(scene, outputToInput) {
  assert.equal(scene.source.length, outputToInput.length);
  assert.equal(scene.target.length, outputToInput.length);
  for (let output = 0; output < outputToInput.length; output++) {
    for (let input = 0; input < scene.source.length; input++) {
      assert.equal(reaches(scene, scene.source[input], scene.target[output]),
        input === outputToInput[output], `output ${output} must originate only at input ${outputToInput[output]}`);
    }
  }
}

test('identity retains one-to-one ordered connectivity and boundary labels', () => {
  const scene = layoutDiagram(identity('A', 'B', 'C'));
  assertBijection(scene, [0, 1, 2]);
  assert.deepEqual(scene.source.map(p => p.label), ['A', 'B', 'C']);
  assert.deepEqual(scene.target.map(p => p.label), ['A', 'B', 'C']);
  finiteScene(scene);
});

test('asymmetric block braid uses output-to-input action, not its inverse', () => {
  assertBijection(layoutDiagram(braid()), [1, 2, 0]);
});

test('inverse braid uses the supplied inverse action exactly once', () => {
  const scene = layoutDiagram(braid(true));
  assertBijection(scene, [2, 0, 1]);
});

test('composition executes the left operand before the right', () => {
  const scene = layoutDiagram(compose(
    atom('f', ports('A'), ports('B')),
    atom('g', ports('B'), ports('C')),
  ));
  const f = scene.nodes.find(n => n.label === 'f');
  const g = scene.nodes.find(n => n.label === 'g');
  assert.ok(f && g);
  assert.ok(f.x + f.width <= g.x, 'f must be placed before g along composition flow');
  assert.equal(scene.source.length, 1);
  assert.equal(scene.target.length, 1);
  assert.deepEqual(scene.source.map(p => p.label), ['A']);
  assert.deepEqual(scene.target.map(p => p.label), ['C']);
  assert.ok(reaches(scene, scene.source[0], f.source[0]), 'the input enters the first operand');
  assert.ok(reaches(scene, f.target[0], g.source[0]), 'the first output enters the second operand');
  assert.ok(reaches(scene, g.target[0], scene.target[0]), 'the second output reaches the boundary');
  assert.equal(reaches(scene, scene.source[0], scene.target[0]), false,
    'opaque atoms must not fabricate an internal function on ports');
  finiteScene(scene);
});

test('composition connects rectangular atoms at matching intermediate port indices', () => {
  const scene = layoutDiagram(compose(
    atom('split', ports('A'), ports('B', 'C')),
    atom('merge', ports('B', 'C'), ports('D')),
  ));
  const split = scene.nodes.find(n => n.label === 'split');
  const merge = scene.nodes.find(n => n.label === 'merge');
  assert.ok(split && merge);
  assert.ok(reaches(scene, scene.source[0], split.source[0]));
  assert.ok(reaches(scene, merge.target[0], scene.target[0]));
  for (let output = 0; output < 2; output++) {
    for (let input = 0; input < 2; input++) {
      assert.equal(reaches(scene, split.target[output], merge.source[input]), output === input);
    }
  }
  finiteScene(scene);
});

test('braid followed by inverse has identity connectivity through nested composition', () => {
  const scene = layoutDiagram(compose(braid(), compose(identity('B₀', 'B₁', 'A'), braid(true))));
  assertBijection(scene, [0, 1, 2]);
});

test('tensor preserves left-factor ports before right-factor ports', () => {
  const scene = layoutDiagram(tensor(identity('A'), identity('B₀', 'B₁')));
  assertBijection(scene, [0, 1, 2]);
  assert.deepEqual(scene.source.map(p => p.label), ['A', 'B₀', 'B₁']);
  assert.deepEqual(scene.target.map(p => p.label), ['A', 'B₀', 'B₁']);
  assert.ok(scene.source[0].y < scene.source[1].y && scene.source[1].y < scene.source[2].y);
});

test('tensor of a braid and a wire preserves the spectator without mixing branches', () => {
  const scene = layoutDiagram(tensor(braid(), identity('C')));
  assertBijection(scene, [1, 2, 0, 3]);
});

test('nested tensor and composition retain unequal branch widths', () => {
  const scene = layoutDiagram(compose(
    tensor(identity('L'), tensor(identity('M₀', 'M₁'), identity('R'))),
    tensor(identity('L'), tensor(identity('M₀', 'M₁'), identity('R'))),
  ));
  assertBijection(scene, [0, 1, 2, 3]);
  assert.deepEqual(scene.source.map(p => p.label), ['L', 'M₀', 'M₁', 'R']);
});

test('zero-boundary scalar is a visible box with no invented ports or wires', () => {
  const scene = layoutDiagram(atom('s : 𝟙 → 𝟙', [], []));
  assert.equal(scene.source.length, 0);
  assert.equal(scene.target.length, 0);
  assert.equal(scene.wires.length, 0);
  assert.ok(scene.nodes.some(n => n.label === 's : 𝟙 → 𝟙'));
  finiteScene(scene);
});

test('composition of scalars shows both operations and no connecting fake wire', () => {
  const scene = layoutDiagram(compose(atom('s', [], []), atom('t', [], [])));
  assert.equal(scene.wires.length, 0);
  const s = scene.nodes.find(n => n.label === 's');
  const t = scene.nodes.find(n => n.label === 't');
  assert.ok(s && t && s.x + s.width <= t.x);
  finiteScene(scene);
});

test('empty identity has empty boundaries and no false one-wire representation', () => {
  const scene = layoutDiagram(identity());
  assert.equal(scene.source.length, 0);
  assert.equal(scene.target.length, 0);
  assert.equal(scene.wires.length, 0);
  finiteScene(scene);
});

test('scalar tensor wire retains the actual wire boundary and its path', () => {
  const scene = layoutDiagram(tensor(atom('s', [], []), identity('Q')));
  assertBijection(scene, [0]);
  assert.equal(scene.source[0].label, 'Q');
  assert.ok(scene.nodes.some(n => n.label === 's'));
});

test('symbolic bundles are retained as labelled bundles', () => {
  const q = { label: 'n', bundle: true };
  const scene = layoutDiagram({ kind: 'identity', label: 'id', source: [q], target: [q], children: [] });
  assert.equal(scene.source[0].bundle, true);
  assert.equal(scene.target[0].bundle, true);
  assertBijection(scene, [0]);
});

test('collapsed expressions keep complete outer boundaries without inferred internals', () => {
  const diagram = compose(tensor(identity('A'), identity('B')), tensor(identity('A'), identity('B')));
  const scene = layoutDiagram(diagram, { maxDepth: 0 });
  assert.ok(scene.collapsedCount > 0);
  assert.deepEqual(scene.source.map(p => p.label), ['A', 'B']);
  assert.deepEqual(scene.target.map(p => p.label), ['A', 'B']);
  assert.ok(scene.nodes.some(n => n.collapsed));
  for (const input of scene.source) for (const output of scene.target) {
    assert.equal(reaches(scene, input, output), false);
  }
  finiteScene(scene);
});

test('node budget collapses complex diagrams without dropping external ports', () => {
  const scene = layoutDiagram(tensor(identity('A'), tensor(identity('B'), identity('C'))), { maxNodes: 1 });
  assert.ok(scene.collapsedCount > 0);
  assert.equal(scene.source.length, 3);
  assert.equal(scene.target.length, 3);
  finiteScene(scene);
});

test('rectangular opaque atoms preserve distinct source and target port counts', () => {
  const scene = layoutDiagram(atom('split', ports('A'), ports('B', 'C')));
  assert.equal(scene.source.length, 1);
  assert.equal(scene.target.length, 2);
  assert.deepEqual(scene.target.map(p => p.label), ['B', 'C']);
  for (const output of scene.target) assert.equal(reaches(scene, scene.source[0], output), false);
  finiteScene(scene);
});

test('backend empty permutation keeps an unknown atom opaque', () => {
  const scene = layoutDiagram(atom('unknown', ports('A'), ports('B'), { permutation: [] }));
  assert.equal(scene.nodes.length, 1);
  assert.equal(scene.nodes[0].kind, 'box');
  assert.equal(reaches(scene, scene.source[0], scene.target[0]), false);
  finiteScene(scene);
});

test('backend empty permutation keeps a scalar visibly opaque without fake wires', () => {
  const scene = layoutDiagram(atom('scalar', [], [], { permutation: [] }));
  assert.equal(scene.nodes.length, 1);
  assert.equal(scene.nodes[0].kind, 'box');
  assert.equal(scene.nodes[0].label, 'scalar');
  assert.equal(scene.source.length, 0);
  assert.equal(scene.target.length, 0);
  assert.equal(scene.wires.length, 0);
  finiteScene(scene);
});

test('backend collapsed flag preserves state boundary and suppresses inferred internals', () => {
  const scene = layoutDiagram(atom('limited state', [], ports('Q'), {
    permutation: [], collapsed: true,
  }));
  assert.equal(scene.source.length, 0);
  assert.deepEqual(scene.target.map(p => p.label), ['Q']);
  assert.equal(scene.collapsedCount, 1);
  assert.equal(scene.nodes.length, 1);
  assert.equal(scene.nodes[0].collapsed, true);
  assert.equal(scene.nodes[0].kind, 'box');
  assert.ok(reaches(scene, scene.nodes[0].target[0], scene.target[0]));
  finiteScene(scene);
});

test('states and effects retain empty boundaries on the correct side', () => {
  const state = layoutDiagram(atom('ψ', [], ports('Q')));
  const effect = layoutDiagram(atom('ε', ports('Q'), []));
  assert.equal(state.source.length, 0);
  assert.equal(state.target.length, 1);
  assert.equal(effect.source.length, 1);
  assert.equal(effect.target.length, 0);
  finiteScene(state);
  finiteScene(effect);
});

test('mismatched composition arity fails explicitly', () => {
  assert.throws(() => layoutDiagram(compose(identity('A'), identity('A', 'B'))), LayoutError);
});

test('parent/child boundary arity mismatch fails explicitly', () => {
  const bad = tensor(identity('A'), identity('B'));
  bad.source = ports('A');
  assert.throws(() => layoutDiagram(bad), LayoutError);
});

test('invalid permutations are rejected rather than drawn as plausible crossings', () => {
  for (const permutation of [[0, 0, 2], [0, 1], [0, 1, 3], [-1, 1, 2], [0, 1, 1.5]]) {
    assert.throws(() => layoutDiagram({ ...braid(), permutation }), LayoutError);
  }
});
