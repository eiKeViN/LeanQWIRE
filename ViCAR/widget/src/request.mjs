/** Keep a cursor change, pause, or unmount from publishing a superseded RPC result. */
export function createLatestRequest() {
  let serial = 0;
  return {
    invalidate() { serial += 1; },
    async run(load, publish) {
      const current = ++serial;
      publish({ phase: 'loading' });
      try {
        const data = await load();
        if (current === serial) publish({ phase: 'resolved', data });
      } catch (error) {
        if (current === serial) publish({ phase: 'error', error });
      }
    },
  };
}
