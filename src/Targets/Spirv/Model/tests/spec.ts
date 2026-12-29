// What the tests of the SPIR-V model take from Khronos, each at one commit: the official tests of
// Vulkan, and the headers, the tools and googletest at the commits that the official tests and the
// tools name (external/fetch_sources.py, DEPS). khronos/ builds our programs on them. The scripts need
// git, cmake 3.22 or later, Python 3 and a C++ compiler: the one that CC and CXX name, or else clang,
// or else cmake's choice. On Linux they also need make. On Windows they need ninja, and the C++
// libraries and the SDK of Visual Studio, where clang finds them, but no shell of Visual Studio. A tool
// that is not on PATH there is taken from where the installers of LLVM and Visual Studio put it.
//
//   bun <the script> WORK

// imports

import { globSync, mkdirSync, openSync, readFileSync } from "node:fs";
import { availableParallelism } from "node:os";
import { delimiter, join } from "node:path";
import { getPosixPath, REPO, run } from "../../../../Shared/shared.ts";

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
const IS_WINDOWS = process.platform === "win32";
// the end of the name of a program's file
export const EXE = IS_WINDOWS ? ".exe" : "";
// the folders where a tool can be: those of PATH first
const FOLDERS = [
  process.env.PATH,
  ...(IS_WINDOWS
    ? [
        "C:/Program Files/LLVM/bin",
        ...globSync("C:/Program Files/Microsoft Visual Studio/*/*/Common7/IDE/CommonExtensions/Microsoft/CMake/{CMake/bin,Ninja}"),
      ]
    : []),
].join(delimiter);
// clang, by the variables that name another to cmake
const COMPILERS = Object.fromEntries(
  Object.entries({ CC: "clang", CXX: "clang++", RC: "llvm-rc" }).map(([name, tool]) => [name, Bun.which(tool, { PATH: FOLDERS }) ?? undefined]),
);
// the most processes at a time, of a build and of the model
export const JOBS = Math.min(6, availableParallelism());

// functions

// the path of a tool that the scripts cannot do without
const getTool = (name: string): string => {
  const path = Bun.which(name, { PATH: FOLDERS });
  if (path !== null) return path;
  console.error(`the tests of SPIR-V need ${name}, which is not on PATH: src/Targets/Spirv/Model/tests/spec.ts says what they need`);
  process.exit(1);
};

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
  // the same bytes on each system: LF line endings
  run({ cmd: git("-c", "core.autocrlf=input", "checkout", "-q", "--detach", "FETCH_HEAD") });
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
  const cmake = getTool("cmake");
  run({
    cmd: [
      ...[cmake, "-S", join(HERE, "khronos"), "-B", build],
      ...[`-DWORK=${getPosixPath(work)}`, "-DCMAKE_BUILD_TYPE=Release"],
      ...(IS_WINDOWS ? ["-G", "Ninja", `-DCMAKE_MAKE_PROGRAM=${getTool("ninja")}`] : []),
    ],
    env: { ...COMPILERS, ...process.env },
    stdout: "ignore",
  });
  const log = join(work, "build.log");
  const { success, exitCode } = Bun.spawnSync([cmake, "--build", build, "-j", String(JOBS), "--target", ...programs], {
    stdout: openSync(log, "w"),
    stderr: "inherit",
  });
  if (!success) {
    console.error(readFileSync(log, "utf8"));
    process.exit(exitCode || 1);
  }
  return join(build, "bin");
};

// runs these commands at the same time, without their output. Each must succeed, or else the script stops
export const runAll = async (commands: readonly { readonly cmd: string[]; readonly env?: NodeJS.ProcessEnv }[]): Promise<void> => {
  const codes = await Promise.all(commands.map((command) => Bun.spawn({ stdout: "ignore", stderr: "ignore", ...command }).exited));
  const failed = commands.filter((_, k) => codes[k] !== 0);
  failed.forEach(({ cmd }) => console.error(`${cmd[0]} failed`));
  if (failed.length > 0) process.exit(1);
};

// compiles a runner of the model, name.bend next to this script, to a module in the folder work
export const getModel = (work: string, name: string): string => {
  const wasm = join(work, `${name}.wasm`);
  run({ cmd: [process.execPath, join(REPO, "tools/compile.ts"), join(HERE, `${name}.bend`), wasm] });
  return wasm;
};
