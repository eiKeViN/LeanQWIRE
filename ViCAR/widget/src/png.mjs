/** Export the displayed SVG, including its resolved editor theme, as a PNG. */

const MAX_DIMENSION = 16384;
const MAX_PIXELS = 16777216;

/** Keep the complete image and aspect ratio within browser canvas limits. */
export function pngDimensions(width, height) {
  if (!Number.isFinite(width) || !Number.isFinite(height) || width <= 0 || height <= 0) {
    throw new Error('The diagram has no valid image dimensions.');
  }
  const scale = Math.min(1, MAX_DIMENSION / width, MAX_DIMENSION / height,
    Math.sqrt(MAX_PIXELS / width / height));
  return {
    width: Math.max(1, Math.floor(width * scale)),
    height: Math.max(1, Math.floor(height * scale)),
    scaled: scale < 1,
  };
}

const PRESENTATION = [
  'fill', 'fill-opacity', 'stroke', 'stroke-opacity', 'stroke-width',
  'stroke-dasharray', 'stroke-linecap', 'stroke-linejoin', 'opacity',
  'font-family', 'font-size', 'font-style', 'font-weight', 'letter-spacing',
  'text-anchor', 'dominant-baseline', 'paint-order', 'visibility',
];

function snapshot(svg) {
  const document = svg.ownerDocument;
  const window = document.defaultView;
  if (!window) throw new Error('The diagram is no longer attached to its editor.');
  const width = svg.viewBox.baseVal.width || svg.width.baseVal.value;
  const height = svg.viewBox.baseVal.height || svg.height.baseVal.value;
  const dimensions = pngDimensions(width, height);
  const clone = svg.cloneNode(true);
  // The widget stylesheet lives outside the SVG. Resolve its variables and
  // inherited presentation before loading the standalone image into a canvas.
  const originals = [svg, ...svg.querySelectorAll('*')];
  const copies = [clone, ...clone.querySelectorAll('*')];
  originals.forEach((element, index) => {
    const style = window.getComputedStyle(element);
    for (const property of PRESENTATION) {
      copies[index].style.setProperty(property, style.getPropertyValue(property));
    }
  });
  clone.setAttribute('xmlns', 'http://www.w3.org/2000/svg');
  clone.setAttribute('width', String(width));
  clone.setAttribute('height', String(height));
  const background = window.getComputedStyle(svg.parentElement ?? svg).backgroundColor;
  return { document, window, dimensions, background,
    source: new window.XMLSerializer().serializeToString(clone) };
}

/** Download a snapshot of this complete SVG, including content outside its scroll viewport. */
export async function downloadPNG(svg, filename) {
  const { document, window, dimensions, background, source } = snapshot(svg);
  const sourceURL = window.URL.createObjectURL(
    new Blob([source], { type: 'image/svg+xml;charset=utf-8' }));
  try {
    const image = new window.Image();
    await new Promise((resolve, reject) => {
      image.onload = resolve;
      image.onerror = () => reject(new Error('The browser could not load the diagram image.'));
      image.src = sourceURL;
    });
    const canvas = document.createElement('canvas');
    canvas.width = dimensions.width;
    canvas.height = dimensions.height;
    const context = canvas.getContext('2d');
    if (!context) throw new Error('This browser does not provide PNG export.');
    context.fillStyle = background;
    context.fillRect(0, 0, canvas.width, canvas.height);
    context.drawImage(image, 0, 0, canvas.width, canvas.height);
    const blob = await new Promise(resolve => canvas.toBlob(resolve, 'image/png'));
    if (!blob) throw new Error('The browser could not encode the diagram as PNG.');
    const downloadURL = window.URL.createObjectURL(blob);
    try {
      const link = document.createElement('a');
      link.href = downloadURL;
      link.download = filename;
      document.body.appendChild(link);
      try { link.click(); } finally { link.remove(); }
    } finally {
      // A download may consume its object URL after the click handler returns.
      window.setTimeout(() => window.URL.revokeObjectURL(downloadURL), 1000);
    }
    return dimensions;
  } finally {
    window.URL.revokeObjectURL(sourceURL);
  }
}
