/** JSON produced by the Lean RPC. Port order is mathematical tensor order. */
export interface Port { label: string; bundle?: boolean }
export interface Diagram {
  kind: 'atom' | 'identity' | 'composition' | 'tensor';
  label: string;
  source: Port[];
  target: Port[];
  children: Diagram[];
  atomKind?: 'opaque' | 'associator' | 'leftUnitor' | 'rightUnitor' | 'braiding' |
    'inverse' | 'dagger' | 'transport';
  inverse?: boolean;
  /** The backend deliberately retained only this subtree's typed boundaries. */
  collapsed?: boolean;
  /** Actual arrow's output index -> input index, never inverted by the frontend. */
  permutation?: number[];
}
export interface DiagramResponse {
  status: 'ok' | 'unsupported' | 'error'; relationLabel: string;
  lhs?: Diagram; rhs?: Diagram; selected?: Diagram; message?: string;
}
export interface Point extends Port { id: string; x: number; y: number; side: string; index: number }
export interface Wire { id: string; from: Point; to: Point; bundle: boolean }
export interface Node {
  id: string; kind: string; label: string;
  x: number; y: number; width: number; height: number;
  source: Point[]; target: Point[];
  atomKind?: string; inverse?: boolean; collapsed?: boolean;
}
export interface Scene {
  width: number; height: number;
  source: Point[]; target: Point[]; nodes: Node[]; wires: Wire[]; points: Point[];
  collapsedCount: number; visitedNodes: number;
}
