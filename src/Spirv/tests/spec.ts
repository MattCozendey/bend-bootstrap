// What the tests of the SPIR-V model take from Khronos, each at one commit: the official tests of
// Vulkan, and the headers, the tools and googletest at the commits that the official tests and the
// tools name (external/fetch_sources.py, DEPS). khronos/ builds our programs on them. The scripts run
// on Linux (on Windows, in WSL), with git, cmake 3.22 or later, make, python3 and a C++ compiler:
//
//   bun <the script> WORK

// imports

import { mkdirSync } from "node:fs";
import { availableParallelism } from "node:os";
import { join } from "node:path";
import { REPO, run } from "../../Shared/shared.ts";

// types

// a repository at a commit, and the parts of it that the tests read (all of it when none is named)
type Pin = { readonly url: string; readonly commit: string; readonly paths: readonly string[] };

// constants

const PINS: Record<string, Pin> = {
  // branch vulkan-cts-1.4.8; the release tag replaces it once Khronos makes one
  cts: {
    url: "https://github.com/KhronosGroup/VK-GL-CTS.git",
    commit: "32f64956879de6a683f75805f578c10a44455839",
    paths: [
      "framework",
      "external/vulkancts/framework/vulkan",
      "external/vulkancts/modules/vulkan",
    ],
  },
  headers: {
    url: "https://github.com/KhronosGroup/SPIRV-Headers.git",
    commit: "fb7d5ab23313c09950e95d55d88366a2ce6f40c6",
    paths: [],
  },
  tools: {
    url: "https://github.com/KhronosGroup/SPIRV-Tools.git",
    commit: "58239f33b7dc29c1ed9c4d1eba6a4713bde04160",
    paths: [],
  },
  googletest: {
    url: "https://github.com/google/googletest.git",
    commit: "d8a8cd5ba501883131dfe41e39ee33759371b6e0",
    paths: [],
  },
};
const HERE = import.meta.dir;
// the most processes at a time, of a build and of the model
export const JOBS = Math.min(6, availableParallelism());

// functions

// clones the pin in the folder work; it is fetched only when the clone is not at the pinned commit
const fetchPin = (work: string, name: string, { url, commit, paths }: Pin): void => {
  const folder = join(work, name);
  const git = (...args: readonly string[]) => ["git", "-C", folder, ...args];
  const getHead = () => Bun.spawnSync(git("rev-parse", "HEAD")).stdout.toString().trim();
  if (getHead() === commit) return;
  const filter = paths.length > 0 ? ["--filter=blob:none"] : [];
  run({ cmd: ["git", "init", "-q", folder] });
  if (paths.length > 0) run({ cmd: git("sparse-checkout", "set", ...paths) });
  run({ cmd: git("fetch", "-q", "--depth", "1", ...filter, url, commit) });
  run({ cmd: git("checkout", "-q", "--detach", "FETCH_HEAD") });
  if (getHead() !== commit) {
    console.error(`${folder} is not at ${commit} of ${url}`);
    process.exit(1);
  }
};

// builds these programs of khronos/CMakeLists.txt in the folder work, and gives the folder that they
// are in
export const getPrograms = (work: string, ...programs: readonly string[]): string => {
  mkdirSync(work, { recursive: true });
  Object.entries(PINS).forEach(([name, pin]) => fetchPin(work, name, pin));
  const build = join(work, "build");
  run({
    cmd: ["cmake", "-S", join(HERE, "khronos"), "-B", build, `-DWORK=${work}`, "-DCMAKE_BUILD_TYPE=Release"],
    stdout: "ignore",
  });
  run({
    cmd: ["cmake", "--build", build, "-j", String(JOBS), "--target", ...programs],
    stdout: Bun.file(join(work, "build.log")),
  });
  return join(build, "bin");
};

// compiles a runner of the model, name.bend next to this script, to a module in the folder work
export const getModel = (work: string, name: string): string => {
  const wasm = join(work, `${name}.wasm`);
  run({ cmd: [process.execPath, join(REPO, "tools/compile.ts"), join(HERE, `${name}.bend`), wasm] });
  return wasm;
};
