// Khronos' official compute tests of SPIR-V assembly, as cases for the runner, in the folder official of
// a WORK folder: official.ts runs them, and validator.ts puts faults in their modules.

// imports

import { mkdirSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { getFileHash, getStamp, isKept } from "../../../../Shared/shared.ts";
import { readFolder, runCases } from "./cases.ts";
import { EXE, getPrograms } from "./spec.ts";

// types

// the folder of the tests, and the program that made them and checks their outputs
export type Official = { readonly folder: string; readonly program: string };

// constants

// the status of runner.bend for a module that does not decode
const NOT_DECODED = 2;

// functions

// writes the tests that this compiled runner decodes, unless an earlier run wrote them with the same
// programs. The others use instructions or types that the model does not have
export const getOfficial = async (work: string, runner: string): Promise<Official> => {
  const program = join(getPrograms(work, "official"), `official${EXE}`);
  const folder = join(work, "official");
  const made = [program, runner].map(getFileHash).join(" ");
  if (!isKept(folder, made)) {
    rmSync(folder, { recursive: true, force: true });
    ["fast", "slow"].forEach((part) => mkdirSync(join(folder, part), { recursive: true }));
    const written = Bun.spawnSync([program, "write", folder], { stderr: "inherit" });
    if (!written.success) throw Error(`${program} write: exit ${written.exitCode}`);
    writeFileSync(join(folder, "left.txt"), written.stdout);
    const said = await runCases(runner, readFolder(join(folder, "fast")));
    const others = said.filter(({ out }) => out?.[0] === NOT_DECODED);
    others.forEach(({ name }) => ["in", "spv"].forEach((end) => rmSync(join(folder, "fast", `${name}.${end}`))));
    console.log(`${said.length - others.length} of ${said.length} official tests decode`);
    writeFileSync(getStamp(folder), made);
  }
  return { folder, program };
};
