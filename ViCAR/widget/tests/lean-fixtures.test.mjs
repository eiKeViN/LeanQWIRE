import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { layoutDiagram } from '../src/layout.mjs';

// This file deliberately accepts only the actual Lean export. The expected port
// counts and block-swap action below are stated independently of its JSON tree.
const fixturePath = process.env.VICAR_DISPLAY_FIXTURES;
const names = [
  'rectangular', 'identity-zero', 'identity-three', 'tensor-rectangles',
  'sequence-rectangle', 'braid-one-two', 'braid-two-one', 'large-tensor',
  'nullary-scalar', 'symbolic-register',
];

function reaches(scene, from, to) {
  const pending = [from.id];
  const seen = new Set();
  const next = new Map();
  for (const { from: a, to: b } of scene.wires) {
    assert.equal(typeof a.id, 'string');
    assert.equal(typeof b.id, 'string');
    if (!next.has(a.id)) next.set(a.id, []);
    next.get(a.id).push(b.id);
  }
  while (pending.length) {
    const current = pending.shift();
    if (current === to.id) return true;
    if (seen.has(current)) continue;
    seen.add(current);
    pending.push(...(next.get(current) ?? []));
  }
  return false;
}

function boundary(scene, source, target) {
  assert.equal(scene.source.length, source);
  assert.equal(scene.target.length, target);
  assert.ok(Number.isFinite(scene.width) && scene.width > 0);
  assert.ok(Number.isFinite(scene.height) && scene.height > 0);
  for (const point of scene.points) {
    assert.ok(Number.isFinite(point.x) && Number.isFinite(point.y));
  }
}

function bijection(scene, outputToInput) {
  boundary(scene, outputToInput.length, outputToInput.length);
  for (let output = 0; output < outputToInput.length; output++) {
    for (let input = 0; input < outputToInput.length; input++) {
      assert.equal(reaches(scene, scene.source[input], scene.target[output]),
        outputToInput[output] === input,
        `output ${output} must originate only at input ${outputToInput[output]}`);
    }
  }
}

function noInferredInternalRouting(scene) {
  for (const input of scene.source) for (const output of scene.target) {
    assert.equal(reaches(scene, input, output), false,
      'an opaque Lean morphism must not acquire an invented internal port map');
  }
}

function checkFixture(name, diagram) {
  const scene = layoutDiagram(diagram);
  switch (name) {
    case 'rectangular': {
      boundary(scene, 1, 2);
      assert.equal(scene.nodes.length, 1);
      const box = scene.nodes[0];
      assert.equal(box.kind, 'box');
      assert.equal(box.source.length, 1);
      assert.equal(box.target.length, 2);
      assert.ok(reaches(scene, scene.source[0], box.source[0]));
      for (let i = 0; i < 2; i++) assert.ok(reaches(scene, box.target[i], scene.target[i]));
      noInferredInternalRouting(scene);
      break;
    }
    case 'identity-zero':
      boundary(scene, 0, 0);
      assert.equal(diagram.kind, 'identity');
      assert.equal(scene.wires.length, 0);
      break;
    case 'identity-three':
      assert.equal(diagram.kind, 'identity');
      bijection(scene, [0, 1, 2]);
      break;
    case 'tensor-rectangles': {
      boundary(scene, 2, 4);
      assert.equal(diagram.kind, 'tensor');
      assert.equal(scene.nodes.length, 2);
      const boxes = [...scene.nodes].sort((a, b) => a.y - b.y);
      for (let branch = 0; branch < 2; branch++) {
        const box = boxes[branch];
        assert.equal(box.kind, 'box');
        assert.equal(box.source.length, 1);
        assert.equal(box.target.length, 2);
        for (let input = 0; input < 2; input++) {
          assert.equal(reaches(scene, scene.source[input], box.source[0]), input === branch);
        }
        for (let local = 0; local < 2; local++) {
          for (let output = 0; output < 4; output++) {
            assert.equal(reaches(scene, box.target[local], scene.target[output]),
              output === branch * 2 + local);
          }
        }
      }
      noInferredInternalRouting(scene);
      break;
    }
    case 'sequence-rectangle': {
      boundary(scene, 1, 2);
      assert.equal(diagram.kind, 'composition');
      assert.equal(scene.nodes.length, 1);
      const box = scene.nodes[0];
      assert.equal(box.kind, 'box');
      assert.ok(reaches(scene, scene.source[0], box.source[0]));
      for (let input = 0; input < 2; input++) for (let output = 0; output < 2; output++) {
        assert.equal(reaches(scene, box.target[input], scene.target[output]), input === output);
      }
      noInferredInternalRouting(scene);
      break;
    }
    case 'braid-one-two':
      bijection(scene, [1, 2, 0]);
      break;
    case 'braid-two-one':
      bijection(scene, [2, 0, 1]);
      break;
    case 'large-tensor':
      boundary(scene, 1, 1);
      assert.equal(scene.source[0].bundle, true);
      assert.equal(scene.target[0].bundle, true);
      assert.equal(diagram.collapsed, true);
      assert.equal(scene.collapsedCount, 1);
      assert.equal(scene.nodes.length, 1);
      assert.equal(scene.nodes[0].collapsed, true);
      noInferredInternalRouting(scene);
      break;
    case 'nullary-scalar':
      boundary(scene, 0, 0);
      assert.equal(scene.wires.length, 0);
      assert.equal(scene.nodes.length, 1);
      assert.equal(scene.nodes[0].kind, 'box');
      assert.ok(scene.nodes[0].label.length > 0);
      break;
    case 'symbolic-register':
      boundary(scene, 1, 1);
      assert.equal(scene.source[0].bundle, true);
      assert.equal(scene.target[0].bundle, true);
      assert.ok(scene.source[0].label.length > 0);
      assert.ok(scene.target[0].label.length > 0);
      assert.equal(scene.nodes.length, 1);
      assert.equal(scene.nodes[0].kind, 'box');
      noInferredInternalRouting(scene);
      break;
    default:
      assert.fail(`No independent expectation for Lean fixture ${name}`);
  }
}

test('actual Lean-exported diagrams preserve typed boundaries and topology', {
  skip: fixturePath ? false : 'Set VICAR_DISPLAY_FIXTURES to the actual Lean exporter JSON file',
}, async t => {
  const fixtures = JSON.parse(readFileSync(fixturePath, 'utf8'));
  assert.ok(Array.isArray(fixtures), 'Lean exporter must emit a JSON array');
  assert.deepEqual(fixtures.map(f => f.name).sort(), [...names].sort(),
    'Every Lean fixture needs an independent named expectation; duplicates are invalid');
  for (const { name, diagram } of fixtures) {
    assert.ok(diagram && typeof diagram === 'object', `${name} must contain its actual diagram`);
    await t.test(name, () => checkFixture(name, diagram));
  }
});
