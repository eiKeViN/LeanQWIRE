import test from 'node:test';
import assert from 'node:assert/strict';
import { createLatestRequest } from '../src/request.mjs';

function deferred() {
  let resolve;
  let reject;
  const promise = new Promise((yes, no) => { resolve = yes; reject = no; });
  return { promise, resolve, reject };
}

test('a superseded cursor response cannot overwrite the current goal', async () => {
  const request = createLatestRequest();
  const before = deferred();
  const after = deferred();
  const events = [];
  const first = request.run(() => before.promise, event => events.push(event));
  const second = request.run(() => after.promise, event => events.push(event));
  after.resolve({ goal: 'current' });
  await second;
  before.resolve({ goal: 'superseded' });
  await first;
  assert.deepEqual(events, [
    { phase: 'loading' },
    { phase: 'loading' },
    { phase: 'resolved', data: { goal: 'current' } },
  ]);
});

test('a rejected superseded request cannot replace a successful current diagram', async () => {
  const request = createLatestRequest();
  const before = deferred();
  const events = [];
  const first = request.run(() => before.promise, event => events.push(event));
  await request.run(async () => ({ goal: 'current' }), event => events.push(event));
  before.reject(new Error('obsolete RPC session'));
  await first;
  assert.deepEqual(events.map(event => event.phase), ['loading', 'loading', 'resolved']);
  assert.deepEqual(events.at(-1).data, { goal: 'current' });
});

test('invalidation on pause or unmount suppresses both eventual outcomes', async () => {
  for (const outcome of ['resolve', 'reject']) {
    const request = createLatestRequest();
    const pending = deferred();
    const events = [];
    const running = request.run(() => pending.promise, event => events.push(event));
    request.invalidate();
    if (outcome === 'resolve') pending.resolve({ goal: 'frozen' });
    else pending.reject(new Error('disposed RPC session'));
    await running;
    assert.deepEqual(events, [{ phase: 'loading' }]);
  }
});

test('resuming after invalidation accepts a fresh result and rejects the pre-pause result', async () => {
  const request = createLatestRequest();
  const paused = deferred();
  const events = [];
  const original = request.run(() => paused.promise, event => events.push(event));
  request.invalidate();
  await request.run(async () => ({ goal: 'resumed' }), event => events.push(event));
  paused.resolve({ goal: 'before pause' });
  await original;
  assert.deepEqual(events, [
    { phase: 'loading' },
    { phase: 'loading' },
    { phase: 'resolved', data: { goal: 'resumed' } },
  ]);
});

test('an active synchronous load failure is published as a structured error', async () => {
  const request = createLatestRequest();
  const failure = new Error('unsupported current RPC input');
  const events = [];
  await request.run(() => { throw failure; }, event => events.push(event));
  assert.deepEqual(events, [{ phase: 'loading' }, { phase: 'error', error: failure }]);
});
