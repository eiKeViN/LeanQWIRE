import type { Diagram, Scene, Wire } from './types';
export class LayoutError extends Error {}
export function layoutDiagram(diagram: Diagram, options?: {maxDepth?: number; maxNodes?: number}): Scene;
export function wirePath(wire: Wire): string;
