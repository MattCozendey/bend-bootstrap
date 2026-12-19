// Publish only the interpreter output, after it has reproduced itself.
// bun src/selfhost.ts WORK
import { ok } from "node:assert/strict";
import { copyFileSync, mkdirSync, readFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { getArgs, getBend, getLake, REPO, run } from "./Shared/shared.ts";

const [workArg] = getArgs("WORK");
const work = resolve(workArg);
mkdirSync(work, { recursive: true });
const at = (file: string) => join(work, file);
const candidate = at("service.wasm");
const request = at("self.request");
const again = at("again.wasm");
run(getBend(join(REPO, "src/main.bend"), at("main.bendtt")));
run(getLake(["lean", "src/Joining/scripts/SelfHost.lean", "--", "-j", "1", "--tstack=4194304"], {
  BOOK: at("main.bendtt"), SELF_REQUEST: request, OUTPUT: candidate,
}));
run({ cmd: [process.execPath, join(REPO, "src/Compiler/tests/host.ts"), candidate, request, again] });
ok(readFileSync(candidate).equals(readFileSync(again)), "compiler failed to reproduce its own bytes");
copyFileSync(candidate, join(REPO, "src/main.wasm"));
