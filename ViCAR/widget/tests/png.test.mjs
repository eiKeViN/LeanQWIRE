import test from 'node:test';
import assert from 'node:assert/strict';
import { pngDimensions } from '../src/png.mjs';

test('ordinary and zero-wire diagram images retain their complete SVG size', () => {
  assert.deepEqual(pngDimensions(1062, 138), { width: 1062, height: 138, scaled: false });
  assert.deepEqual(pngDimensions(472, 138), { width: 472, height: 138, scaled: false });
});

test('wide diagrams fit canvas limits by scaling the whole image without clipping', () => {
  const image = pngDimensions(100000, 1000);
  assert.equal(image.width, 16384);
  assert.equal(image.height, 163);
  assert.equal(image.scaled, true);
  assert.ok(Math.abs(image.width / image.height - 100) < 1);
});

test('large square diagrams respect the pixel budget', () => {
  const image = pngDimensions(20000, 20000);
  assert.equal(image.width, image.height);
  assert.ok(image.width * image.height <= 16777216);
  assert.equal(image.scaled, true);
});

test('thin diagrams keep a positive image dimension', () => {
  assert.deepEqual(pngDimensions(100000, 1), { width: 16384, height: 1, scaled: true });
});

test('invalid SVG dimensions fail explicitly', () => {
  for (const [width, height] of [[0, 5], [5, 0], [-1, 10], [NaN, 2], [3, Infinity]]) {
    assert.throws(() => pngDimensions(width, height), /valid image dimensions/);
  }
});
