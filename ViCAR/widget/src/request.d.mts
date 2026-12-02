export type RequestState<T> = { phase: 'loading' } | { phase: 'resolved'; data: T } |
  { phase: 'error'; error: unknown };
export function createLatestRequest(): {
  invalidate(): void;
  run<T>(load: () => Promise<T>, publish: (state: RequestState<T>) => void): Promise<void>;
};
