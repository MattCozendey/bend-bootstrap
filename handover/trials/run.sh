#!/bin/bash
# run.sh [N..] : compiles said.bend with seed.wasm (a trial, no proof) and runs the trials; the numbers say what the host reads
set -e
mkdir -p .cache/trials
UNCHECKED=1 REACH=1 bun tools/compile.ts handover/trials/said.bend .cache/trials/said.book
bun -e 'import { runModule } from "./src/Shared/shared.ts"; runModule("bin/seed.wasm", ".cache/trials/said.book", ".cache/trials/said.wasm"); runModule(".cache/trials/said.wasm", "/dev/null", ".cache/trials/said.out"); const b = require("fs").readFileSync(".cache/trials/said.out"); const xs = Array.from({ length: b.length / 4 }, (_, i) => b.readUInt32LE(i * 4)); console.log(xs.join(" ").split("1000 ").join("\n"));'
