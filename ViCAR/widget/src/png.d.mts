export interface PNGDimensions { width: number; height: number; scaled: boolean }
export function pngDimensions(width: number, height: number): PNGDimensions;
export function downloadPNG(svg: SVGSVGElement, filename: string): Promise<PNGDimensions>;
