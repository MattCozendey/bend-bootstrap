const host = "TREES/5-pairhost/src/Targets/Spirv/Model/host/target/release/spvhost.exe"; const D = `${import.meta.dirname}/win/.cache/pair-Intel`;
for (const d of ["NVIDIA", "Intel"]) for (const n of [250, 500, 1000, 2000]) {
  const p = Bun.spawnSync([host, "--framed", "--stats", "--device", d, `${D}/many.spirv`, `${D}/row.${n}`], { stdin: new Uint8Array(), stdout: "pipe", stderr: "pipe" });
  const last = `${p.stderr}`.trim().split("\n").at(-1)!; let j: any; try { j = JSON.parse(last); } catch { console.log(d, n, "exit", p.exitCode, last.slice(0, 300)); continue; }
  const rounds = j.dispatches as number[][]; const by: Record<string, number> = {}; for (const r of rounds) { const k = JSON.stringify(r); by[k] = (by[k] ?? 0) + 1; }
  delete j.dispatches; console.log(d, n, "exit", p.exitCode, rounds.length, "dispatches", JSON.stringify(j).slice(0, 420), "| most common", Object.entries(by).sort((a, b) => b[1] - a[1]).slice(0, 4).map(([k, c]) => `${c} x ${k}`).join("  "));
}
