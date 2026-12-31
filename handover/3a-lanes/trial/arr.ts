import { writeFileSync } from "node:fs";
const D = `${import.meta.dir}/`;
const next = (x: number) => (Math.imul(x, 1664525) + 1) >>> 0;
const mix = (a: number, b: number) => (Math.imul(a, 2654435761) + b) >>> 0;
const fold = (d: number, i: number): number => {
  if (d === 0) { let x = i, s = i; for (let k = 0; k < 7; k++) { x = next(x); s = mix(s, x); } return s; }
  return mix(fold(d - 1, (i << 1) >>> 0), fold(d - 1, ((i << 1) + 1) >>> 0));
};
const spin = (n: number, x: number) => { for (let k = 0; k < n; k++) x = next(x); return x; };
const churn = (m: number, x: number) => { for (let k = 0; k < m; k++) x = mix(x, fold(12, x)); return x; };
export const want = (w: number, n: number, m: number, s: number, i: number) => {
  if (w === 0) { const x = churn(m, spin(n, i)); return mix(mix(x, spin(s, i)), i); }
  const x = churn(m, spin(n, i)); return mix(mix(x, spin(s, i)), fold(8, i));
};
for (const [name, ...a] of [["arrays_kept", 0, 20000, 40, 50, 7], ["arrays_held", 1, 20000, 40, 50, 7], ["arrays_short", 0, 2000, 3, 50, 9]] as const) {
  writeFileSync(`${D}${name}.in`, new Uint8Array(Uint32Array.from(a).buffer)); writeFileSync(`${D}${name}.want`, new Uint8Array(Uint32Array.of(want(...a)).buffer));
}
for (const s of process.argv.slice(2)) { const a = s.split(",").map(Number) as [number, number, number, number, number]; const f = `${D}arrays_${s.replaceAll(",", "_")}`; writeFileSync(`${f}.in`, new Uint8Array(Uint32Array.from(a).buffer)); writeFileSync(`${f}.want`, new Uint8Array(Uint32Array.of(want(...a)).buffer)); }
