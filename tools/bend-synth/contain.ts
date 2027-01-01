// contain.ts: what keeps bend-synth's heavy work bounded, its shared files whole when many callers run
// at once, and the Bend it runs found. It imports nothing outside this folder, so bend-synth works in
// any repo; parable's bend.ts runs Bend through it too.
//
// A process is named by its pid and its start time, so a reused pid holds nothing. A file is replaced
// whole (a temporary, then a rename). A lock is a file made exclusively, which names its holder; a dead
// holder's lock is broken. A Bend run reserves its share of a machine-wide memory pool (and one
// run slot) and runs below normal priority, under a memory limit and a time limit: on Windows the limit is a job object (the process
// and every child it starts, which die with it); on Linux the runner polls the RSS of the run's process
// tree.
//
// Limits of a run (environment): BEND_MEM_MB (default 2048, at most the caller's share), BEND_TIME_S
// (default 300, at most 3600), BEND_WAIT_S (how long a run waits for memory; default BEND_TIME_S, 0
// fails at once), BEND_SLOTS (runs at once), and BEND_POOL_PCT (default 90, at most 90) /
// BEND_POOL_MAX_MB (default 21504 MiB, 0 = no absolute ceiling) for the pool itself. The pool is a
// percentage of the host's RAM, held by the orchestrator: one unit is UNIT_MB, and a run reserves
// ceil(BEND_MEM_MB / UNIT_MB) units for its whole life. The orchestrator hands shares to agents as
// grants: a run of a principal named by BEND_POOL_GRANT may use only that grant. Grants are
// zero-sum and strictly decreasing: each comes out of the orchestrator's unassigned units and is
// strictly smaller than what remains, so no unit is promised twice. tools/bend-synth/pool.ts is the
// orchestrator's view; bend-synth's workers reserve their memory from the same pool.

import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { spawn, spawnSync } from "node:child_process";
import { createHash, randomBytes } from "node:crypto";
import { dlopen, ptr, type Library } from "bun:ffi";

const MIB = 1048576;
const WIN = process.platform === "win32";
// the machine-wide folder of these tools' slots and locks (per user: another user's lock is not ours to break)
const SHARED = path.join(
  os.tmpdir(),
  "parable",
  String(process.getuid?.() ?? ""),
);

// exit codes of a contained run that did not end on its own (a run that ends gives its own code)
export const BUSY_EXIT = 3,
  CAP_EXIT = 4;

// ---- Windows: kernel32 ----
const SYMBOLS = {
  CreateJobObjectW: { args: ["ptr", "ptr"], returns: "ptr" },
  SetInformationJobObject: {
    args: ["ptr", "i32", "ptr", "u32"],
    returns: "i32",
  },
  QueryInformationJobObject: {
    args: ["ptr", "i32", "ptr", "u32", "ptr"],
    returns: "i32",
  },
  AssignProcessToJobObject: { args: ["ptr", "ptr"], returns: "i32" },
  GetCurrentProcess: { args: [], returns: "ptr" },
  OpenProcess: { args: ["u32", "i32", "u32"], returns: "ptr" },
  CloseHandle: { args: ["ptr"], returns: "i32" },
  GetExitCodeProcess: { args: ["ptr", "ptr"], returns: "i32" },
  GetProcessTimes: {
    args: ["ptr", "ptr", "ptr", "ptr", "ptr"],
    returns: "i32",
  },
  K32GetProcessMemoryInfo: { args: ["ptr", "ptr", "u32"], returns: "i32" },
  GetLastError: { args: [], returns: "u32" },
} as const;
let K32: Library<typeof SYMBOLS>["symbols"] | undefined;
const kernel32 = () => (K32 ??= dlopen("kernel32.dll", SYMBOLS).symbols);

// JOBOBJECT_EXTENDED_LIMIT_INFORMATION (Win64, class 9): LimitFlags at 16, ProcessMemoryLimit at 112,
// JobMemoryLimit at 120, PeakJobMemoryUsed at 136
const JOB_INFO = 9,
  JOB_INFO_SIZE = 144;
const LIMIT_PROCESS_MEMORY = 0x100,
  LIMIT_JOB_MEMORY = 0x200,
  KILL_ON_JOB_CLOSE = 0x2000;
// a handle as kernel32 gives it
type Handle = NonNullable<
  ReturnType<Library<typeof SYMBOLS>["symbols"]["CreateJobObjectW"]>
>;
const newJob = (flags: number, memoryMb: number): Handle => {
  if (process.arch !== "x64" && process.arch !== "arm64")
    throw new Error("unsupported Windows ABI for a job object");
  const k = kernel32(),
    job = k.CreateJobObjectW(null, null);
  if (!job) throw new Error("CreateJobObjectW failed: " + k.GetLastError());
  const info = new Uint8Array(JOB_INFO_SIZE),
    view = new DataView(info.buffer);
  view.setUint32(16, flags, true);
  view.setBigUint64(112, BigInt(memoryMb) * BigInt(MIB), true);
  view.setBigUint64(120, BigInt(memoryMb) * BigInt(MIB), true);
  if (!k.SetInformationJobObject(job, JOB_INFO, ptr(info), info.length))
    throw new Error("Windows refused the job's limits: " + k.GetLastError());
  return job;
};
const peakMb = (job: Handle): number => {
  const out = new Uint8Array(JOB_INFO_SIZE);
  return kernel32().QueryInformationJobObject(
    job,
    JOB_INFO,
    ptr(out),
    out.length,
    null,
  )
    ? Number(new DataView(out.buffer).getBigUint64(136, true)) / MIB
    : 0;
};
// this process, and every process it starts from now on, under one memory limit, killed with it; a
// failed limit is an error, never an unbounded run. A process joins one job: a second call reuses it
let joined: { job: Handle; memoryMb: number } | undefined;
const joinJob = (memoryMb: number): Handle => {
  if (joined) {
    if (joined.memoryMb !== memoryMb)
      throw new Error(
        "this process is already contained at " + joined.memoryMb + " MiB",
      );
    return joined.job;
  }
  const k = kernel32(),
    job = newJob(
      LIMIT_PROCESS_MEMORY | LIMIT_JOB_MEMORY | KILL_ON_JOB_CLOSE,
      memoryMb,
    );
  if (!k.AssignProcessToJobObject(job, k.GetCurrentProcess()))
    throw new Error("Windows refused the memory limit: " + k.GetLastError());
  joined = { job, memoryMb };
  return job;
};
const belowNormal = () => {
  try {
    os.setPriority(0, os.constants.priority.PRIORITY_BELOW_NORMAL);
  } catch {
    /* a hint */
  }
};

// A worker applies this to itself before it loads Bend. It gives the measure the limit counts, for the
// worker's own guard: on Windows the committed memory (the job object limits commit, which runs well
// above RSS), elsewhere RSS, which the worker's parent also polls (treeRssMb)
export const contain = (memoryMb: number): (() => number) => {
  belowNormal();
  const rss = () => process.memoryUsage.rss();
  if (!WIN) return rss;
  joinJob(memoryMb);
  const k = kernel32();
  // PROCESS_MEMORY_COUNTERS_EX (Win64): cb at 0, PrivateUsage (the commit charge) at 72
  const pmc = new Uint8Array(80),
    pv = new DataView(pmc.buffer);
  pv.setUint32(0, pmc.length, true);
  return () =>
    k.K32GetProcessMemoryInfo(k.GetCurrentProcess(), ptr(pmc), pmc.length)
      ? Number(pv.getBigUint64(72, true))
      : rss();
};
// a group of processes that dies with this one (Windows closes the job when its last handle goes);
// undefined elsewhere
export const killGroup = (): ((pid: number) => void) | undefined => {
  if (!WIN) return undefined;
  const k = kernel32(),
    job = newJob(KILL_ON_JOB_CLOSE, 0);
  return (pid) => {
    const h = k.OpenProcess(0x101, 0, pid); // PROCESS_TERMINATE | PROCESS_SET_QUOTA
    const ok = h && k.AssignProcessToJobObject(job, h);
    if (h) k.CloseHandle(h);
    if (!ok)
      throw new Error(
        "could not contain process " + pid + ": " + k.GetLastError(),
      );
  };
};

// ---- processes: a pid and its start time ----
const runs = (pid: number): boolean => {
  try {
    process.kill(pid, 0);
    return true;
  } catch (e) {
    return (e as NodeJS.ErrnoException).code === "EPERM";
  }
};
// the fields of /proc/<pid>/stat after the command's name (which may hold spaces): [0] is the state
const statOf = (pid: number | string): string[] => {
  const st = fs.readFileSync("/proc/" + pid + "/stat", "utf8");
  return st.slice(st.lastIndexOf(")") + 2).split(" ");
};
// a process's start time ("" when it runs but its start is unknown), or null when it does not run
export const startOf = (pid: number): string | null => {
  if (!(pid > 0)) return null;
  if (!WIN) {
    try {
      return statOf(pid)[19] ?? "";
    } catch {
      return runs(pid) ? "" : null;
    }
  }
  const k = kernel32(),
    h = k.OpenProcess(0x1000, 0, pid); // PROCESS_QUERY_LIMITED_INFORMATION
  if (!h) return runs(pid) ? "" : null;
  try {
    const code = new Uint8Array(4),
      times = new Uint8Array(32);
    if (
      k.GetExitCodeProcess(h, ptr(code)) &&
      new DataView(code.buffer).getUint32(0, true) !== 259
    )
      return null; // not STILL_ACTIVE
    return k.GetProcessTimes(
      h,
      ptr(times),
      ptr(times, 8),
      ptr(times, 16),
      ptr(times, 24),
    )
      ? String(new DataView(times.buffer).getBigUint64(0, true))
      : "";
  } finally {
    k.CloseHandle(h);
  }
};
export type Holder = { pid: number; start: string; token: string };
export const holds = (h: Holder): boolean => {
  const s = startOf(h.pid);
  return s !== null && (s === "" || h.start === "" || s === h.start);
};
let myStart: string | undefined;
const self = (): Holder => ({
  pid: process.pid,
  start: (myStart ??= startOf(process.pid) ?? ""),
  token: randomBytes(8).toString("hex"),
});

// a process and every process below it (Linux: /proc), at this moment
const treeOf = (root: number): number[] => {
  const kids = new Map<number, number[]>();
  for (const d of fs.readdirSync("/proc")) {
    if (!/^\d+$/.test(d)) continue;
    try {
      const ppid = Number(statOf(d)[1]);
      kids.set(ppid, [...(kids.get(ppid) ?? []), Number(d)]);
    } catch {
      /* gone */
    }
  }
  const below = (pid: number): number[] => [
    pid,
    ...(kids.get(pid) ?? []).flatMap(below),
  ];
  return below(root);
};
// the RSS of a process and every process below it, in MiB (Linux)
export const treeRssMb = (root: number): number =>
  treeOf(root).reduce((kb, pid) => {
    try {
      return (
        kb +
        Number(
          /^VmRSS:\s*(\d+)/m.exec(
            fs.readFileSync("/proc/" + pid + "/status", "utf8"),
          )?.[1] ?? 0,
        )
      );
    } catch {
      return kb;
    }
  }, 0) / 1024;
const killTree = (root: number) => {
  for (const pid of WIN ? [root] : treeOf(root)) {
    try {
      process.kill(pid, "SIGKILL");
    } catch {
      /* gone */
    }
  }
};

// ---- files ----
// text in file, whole or not at all: a reader sees the old text or the new, never a part
export const writeAtomic = (file: string, text: string) => {
  fs.mkdirSync(path.dirname(file), { recursive: true });
  const tmp =
    file + "." + process.pid + "." + randomBytes(4).toString("hex") + ".tmp";
  try {
    fs.writeFileSync(tmp, text);
    try {
      fs.chmodSync(tmp, fs.statSync(file).mode);
    } catch {
      /* a new file */
    }
    // Windows refuses a rename while another process has the file open without sharing: a few tries
    for (let i = 0; ; i++) {
      try {
        fs.renameSync(tmp, file);
        return;
      } catch (e) {
        if (
          i >= 20 ||
          !["EPERM", "EBUSY", "EACCES"].includes(
            String((e as NodeJS.ErrnoException).code),
          )
        )
          throw e;
        Bun.sleepSync(25);
      }
    }
  } catch (e) {
    try {
      fs.unlinkSync(tmp);
    } catch {
      /* gone */
    }
    throw e;
  }
};
const mtime = (file: string) => {
  try {
    return fs.statSync(file).mtimeMs;
  } catch {
    return 0;
  }
};
// a lock's holder; "torn" while it is being written (or when a crash left it so)
const readHolder = (file: string): Holder | "torn" | undefined => {
  let text: string;
  try {
    text = fs.readFileSync(file, "utf8");
  } catch {
    return undefined;
  }
  try {
    const h = JSON.parse(text) as unknown;
    if (typeof h === "number") return { pid: h, start: "", token: "" }; // an older lock: a pid alone
    if (h && typeof h === "object" && typeof (h as Holder).pid === "number")
      return {
        pid: (h as Holder).pid,
        start: String((h as Holder).start ?? ""),
        token: String((h as Holder).token ?? ""),
      };
  } catch {
    /* torn */
  }
  return "torn";
};
// the live holder of the lock at file, if any
export const holderOf = (file: string): Holder | undefined => {
  const h = readHolder(file);
  return typeof h === "object" && holds(h) ? h : undefined;
};
// a holder that is young enough to be still writing its lock, or breaking a dead one
const TORN_MS = 5000,
  BUSY: Holder = { pid: 0, start: "", token: "" };
export type Lock = { release: () => void };
// the lock at file, or its live holder. A dead holder's lock is broken under a second lock (file.break),
// so two callers that find the same dead holder cannot both break it and then both hold the lock
export const tryLock = (file: string): Lock | Holder => {
  fs.mkdirSync(path.dirname(file), { recursive: true });
  for (;;) {
    const me = self();
    try {
      fs.writeFileSync(file, JSON.stringify(me), { flag: "wx" });
      return {
        release: () => {
          const h = readHolder(file);
          if (typeof h === "object" && h.token === me.token) {
            try {
              fs.unlinkSync(file);
            } catch {
              /* gone */
            }
          }
        },
      };
    } catch (e) {
      if ((e as NodeJS.ErrnoException).code !== "EEXIST") throw e;
    }
    const held = readHolder(file);
    if (typeof held === "object" && holds(held)) return held;
    if (held === "torn" && Date.now() - mtime(file) < TORN_MS) return BUSY;
    if (held !== undefined && !breakStale(file, held)) return BUSY;
  }
};
// true when it broke the lock (or found it changed); false when another caller is breaking it
const breakStale = (file: string, held: Holder | "torn"): boolean => {
  const brk = file + ".break";
  try {
    fs.writeFileSync(brk, JSON.stringify(self()), { flag: "wx" });
  } catch {
    // a breaker holds it for microseconds: one that does not run, or a torn one past a while, left it
    const b = readHolder(brk);
    if (
      b === undefined ||
      (typeof b === "object" && !holds(b)) ||
      (b === "torn" && Date.now() - mtime(brk) > TORN_MS)
    ) {
      try {
        fs.unlinkSync(brk);
      } catch {
        /* gone */
      }
    }
    return false;
  }
  try {
    const now = readHolder(file);
    const same =
      typeof held === "object"
        ? typeof now === "object" &&
          now.pid === held.pid &&
          now.token === held.token
        : now === "torn";
    if (same) {
      try {
        fs.unlinkSync(file);
      } catch {
        /* gone */
      }
    }
    return true;
  } finally {
    try {
      fs.unlinkSync(brk);
    } catch {
      /* gone */
    }
  }
};
// tryLock until it holds, or waitMs passes (then the holder)
export const waitLock = async (
  file: string,
  waitMs: number,
): Promise<Lock | Holder> => {
  const until = Date.now() + waitMs;
  for (;;) {
    const l = tryLock(file);
    if ("release" in l || Date.now() >= until) return l;
    await Bun.sleep(50);
  }
};
// the lock that guards a file's read, edit and write, among all of these tools' callers on this machine
export const lockOf = (file: string): string => {
  const real = (() => {
    try {
      return fs.realpathSync(file);
    } catch {
      return path.resolve(file);
    }
  })();
  return path.join(
    SHARED,
    "locks",
    createHash("sha256")
      .update(WIN ? real.toLowerCase() : real)
      .digest("hex")
      .slice(0, 24) + ".lock",
  );
};

// ---- the shared memory pool ----
// One pool unit. A run reserves ceil(memoryMb / UNIT_MB) units for its whole life, so a 3 GiB and
// an 8 GiB caller reserve 3 and 8 units and cannot both believe a unit is free.
export const UNIT_MB = 1024;
// The pool is a percentage of the total RAM, never above an absolute ceiling. The user's rule is
// "at most 90%"; the ceiling was 14 GiB, raised to 17 then 21 GiB on 2026-11-30/12-01 as the user freed
// the host's browser memory, so the 31.7 GB the OS reports does not make the pool 28 GB
// (BEND_POOL_MAX_MB=0 drops the ceiling, BEND_POOL_PCT the percentage).
const POOL_PCT = 90,
  POOL_MAX_MB = 21504;
// one JSON per principal the orchestrator has given a share to, and the lock that guards them
const GRANTS = path.join(SHARED, "pool", "grants");
const POOL_LOCK = path.join(SHARED, "pool", "state.lock");
const GRANT_NAME = /^[a-z0-9][a-z0-9_-]{0,39}$/;
const envNumber = (name: string, fallback: number): number => {
  const v = process.env[name];
  const n = v === undefined || v.trim() === "" ? NaN : Number(v);
  return Number.isFinite(n) ? n : fallback;
};
export type Pool = { ramMb: number; pct: number; maxMb: number; units: number };
export const pool = (): Pool => {
  const ramMb = os.totalmem() / MIB;
  const pct = Math.max(5, Math.min(90, envNumber("BEND_POOL_PCT", POOL_PCT)));
  const maxMb = Math.max(0, envNumber("BEND_POOL_MAX_MB", POOL_MAX_MB));
  const byPct = Math.floor((ramMb * pct) / 100 / UNIT_MB);
  const units = Math.max(
    1,
    maxMb === 0 ? byPct : Math.min(byPct, Math.floor(maxMb / UNIT_MB)),
  );
  return { ramMb, pct, maxMb, units };
};

// A principal's share: a name, and how many units of the pool it may hold at once.
export type Grant = { name: string; units: number };
const grantFile = (name: string) => path.join(GRANTS, name + ".json");
const readGrant = (name: string): Grant | undefined => {
  if (!GRANT_NAME.test(name)) return undefined;
  try {
    const units = Math.floor(
      Number(
        (
          JSON.parse(fs.readFileSync(grantFile(name), "utf8")) as {
            units?: unknown;
          }
        ).units,
      ),
    );
    return Number.isFinite(units) && units >= 1 ? { name, units } : undefined;
  } catch {
    return undefined;
  }
};
export const listGrants = (): Grant[] => {
  try {
    return fs
      .readdirSync(GRANTS)
      .filter((f) => f.endsWith(".json"))
      .map((f) => readGrant(f.slice(0, -5)))
      .filter((g): g is Grant => g !== undefined);
  } catch {
    return [];
  }
};
const grantedUnits = (): number =>
  listGrants().reduce((n, g) => n + g.units, 0);

// what a run asks of the pool, before timing: the memory it gets (clamped by its share) and why
export type Share = {
  memoryMb: number;
  need: number;
  grant?: Grant;
  problem?: string;
  note: string;
};
const shareOf = (requestMb: number, p: Pool): Share => {
  const name = (process.env.BEND_POOL_GRANT ?? "").trim();
  let grant: Grant | undefined, problem: string | undefined;
  if (name !== "") {
    const found = readGrant(name);
    if (!found)
      problem =
        'no grant "' +
        name +
        '": the orchestrator makes one with bun run pool grant ' +
        name +
        " --mb N";
    else if (found.units > p.units)
      problem =
        'grant "' +
        name +
        '" holds ' +
        found.units +
        " units but the pool is " +
        p.units +
        "; ask the orchestrator to remake it";
    else grant = found;
  }
  const ceiling = (grant ? grant.units : p.units) * UNIT_MB;
  const memoryMb = Math.round(
    Math.max(256, Math.min(requestMb, p.ramMb / 2, ceiling)),
  );
  const need = Math.max(1, Math.ceil(memoryMb / UNIT_MB));
  const note = grant
    ? 'the grant "' + grant.name + '" holds ' + grant.units + " unit(s)"
    : "BEND_MEM_MB raises it";
  return { memoryMb, need, grant, problem, note };
};
export type Limits = Share & {
  timeMs: number;
  runs: number;
  units: number;
  waitMs: number;
};
export const limits = (): Limits => {
  const p = pool();
  const timeMs =
    Math.max(1, Math.min(3600, envNumber("BEND_TIME_S", 300))) * 1000;
  const runs = Math.max(
    1,
    Math.min(p.units, Math.floor(envNumber("BEND_SLOTS", p.units))),
  );
  const waitMs =
    Math.max(0, Math.min(3600, envNumber("BEND_WAIT_S", timeMs / 1000))) * 1000;
  return {
    ...shareOf(Math.round(envNumber("BEND_MEM_MB", 2048)), p),
    timeMs,
    runs,
    units: p.units,
    waitMs,
  };
};

// how many of the n locks named prefix-i a live holder holds (free ones are taken and given back)
const heldUnits = (prefix: string, n: number): number => {
  let held = 0;
  for (let i = 0; i < n; i++) {
    const t = tryLock(path.join(SHARED, "slots", prefix + "-" + i + ".lock"));
    if ("release" in t) t.release();
    else held++;
  }
  return held;
};
export type PoolStatus = {
  ramMb: number;
  pct: number;
  maxMb: number;
  units: number;
  grants: { name: string; units: number; used: number }[];
  rootUsed: number;
  unassigned: number;
};
export const poolStatus = (): PoolStatus => {
  const p = pool();
  const grants = listGrants().map((g) => ({
    ...g,
    used: heldUnits("unit-g-" + g.name, g.units),
  }));
  const rootUsed = heldUnits("unit-root", p.units);
  return {
    ramMb: p.ramMb,
    pct: p.pct,
    maxMb: p.maxMb,
    units: p.units,
    grants,
    rootUsed,
    unassigned: p.units - grants.reduce((n, g) => n + g.units, 0) - rootUsed,
  };
};
// the pool's state changes under one lock, so two grants cannot both count the same unassigned units
const withPoolLock = async (
  f: () => { ok: boolean; message: string },
): Promise<{ ok: boolean; message: string }> => {
  const got = await waitLock(POOL_LOCK, 5000);
  if (!("release" in got))
    return {
      ok: false,
      message:
        "the pool's state lock is held by pid " + got.pid + "; try again",
    };
  try {
    return f();
  } finally {
    got.release();
  }
};
export const grantPool = async (
  name: string,
  units: number,
): Promise<{ ok: boolean; message: string }> =>
  withPoolLock(() => {
    const p = pool();
    if (!GRANT_NAME.test(name))
      return {
        ok: false,
        message:
          'grant name "' + name + '" must be 1-40 chars of a-z, 0-9, _ or -',
      };
    if (readGrant(name))
      return {
        ok: false,
        message: 'grant "' + name + '" already exists (revoke it first)',
      };
    const unassigned =
      p.units - grantedUnits() - heldUnits("unit-root", p.units);
    if (units < 1 || units >= unassigned) {
      return {
        ok: false,
        message:
          units < 1
            ? "a grant holds at least 1 unit"
            : "a grant must be strictly smaller than the " +
              unassigned +
              " unassigned unit(s): ask for at most " +
              (unassigned - 1),
      };
    }
    writeAtomic(
      grantFile(name),
      JSON.stringify({ units, at: Date.now() }) + "\n",
    );
    return {
      ok: true,
      message:
        'grant "' +
        name +
        '": ' +
        units +
        " unit(s) = " +
        units +
        " GiB; " +
        (unassigned - units) +
        " unit(s) stay unassigned. Its runs set BEND_POOL_GRANT=" +
        name +
        ".",
    };
  });
export const revokePool = async (
  name: string,
): Promise<{ ok: boolean; message: string }> =>
  withPoolLock(() => {
    const g = readGrant(name);
    if (!g) return { ok: false, message: 'no grant "' + name + '"' };
    // remove it first, so no run can start with it; one that slipped in is seen below and gets it back
    fs.unlinkSync(grantFile(name));
    const used = heldUnits("unit-g-" + name, g.units);
    if (used > 0) {
      writeAtomic(
        grantFile(name),
        JSON.stringify({ units: g.units, at: Date.now() }) + "\n",
      );
      return {
        ok: false,
        message:
          'grant "' +
          name +
          '" still has ' +
          used +
          " unit(s) in use; stop its runs first",
      };
    }
    return {
      ok: true,
      message:
        'grant "' +
        name +
        '" revoked: ' +
        g.units +
        " unit(s) returned to the orchestrator",
    };
  });
// exit: the run ended on its own (code is its own); time, memory: a cap stopped it; output: it printed
// more than a captured run keeps; busy: the pool stayed held for the whole wait
export type Ran = {
  stop: "exit" | "time" | "memory" | "output" | "busy";
  code: number;
  stdout: string;
  stderr: string;
  message: string;
};
const OUTPUT_MAX = 64 * MIB;
// `need` free locks among the `pool` files named prefix-i.lock, or null (releasing what it got)
const acquire = (
  prefix: string,
  units: number,
  need: number,
): Lock[] | null => {
  const got: Lock[] = [];
  for (let i = 0; i < units && got.length < need; i++) {
    const t = tryLock(path.join(SHARED, "slots", prefix + "-" + i + ".lock"));
    if ("release" in t) got.push(t);
  }
  if (got.length === need) return got;
  for (const l of got) l.release();
  return null;
};
const takeSlots = async (
  runs: number,
  need: number,
  waitMs: number,
): Promise<Lock[] | null> => {
  const until = Date.now() + waitMs;
  for (;;) {
    const got = acquire("run", runs, need);
    if (got !== null) return got;
    if (Date.now() >= until) return null;
    await Bun.sleep(100);
  }
};
// the caller's memory units from its share (a grant, or the orchestrator's unassigned units), or
// null when the wait passed, or the reason they can never come while the grants stay as they are
const takeUnits = async (
  l: Share,
  rootUnits: number,
  waitMs: number,
  say: (s: string) => void,
): Promise<Lock[] | { problem: string } | null> => {
  if (l.problem) return { problem: l.problem };
  const until = Date.now() + waitMs;
  const prefix = l.grant ? "unit-g-" + l.grant.name : "unit-root";
  const size = l.grant ? l.grant.units : rootUnits;
  for (let told = false; ; told = true) {
    const granted = grantedUnits();
    if (!l.grant && l.need > rootUnits - granted) {
      return {
        problem:
          "the orchestrator has " +
          (rootUnits - granted) +
          " unassigned unit(s) of " +
          rootUnits +
          " (grants hold " +
          granted +
          "), but this run needs " +
          l.need +
          "; revoke a grant or lower BEND_MEM_MB",
      };
    }
    const got = acquire(prefix, size, l.need);
    if (got !== null) {
      if (!l.grant) {
        if (heldUnits("unit-root", rootUnits) + grantedUnits() <= rootUnits)
          return got;
      } else {
        const now = readGrant(l.grant.name);
        if (now !== undefined && now.units === l.grant.units) return got;
      }
      got.forEach((x) => x.release());
      if (l.grant)
        return {
          problem:
            'grant "' +
            l.grant.name +
            '" was revoked; ask the orchestrator for a new one',
        };
    }
    if (Date.now() >= until) return null;
    if (!told)
      say(
        "waiting for " +
          l.need +
          " of " +
          size +
          " memory unit(s)" +
          (l.grant
            ? ' of grant "' + l.grant.name + '"'
            : " of the orchestrator's unassigned share") +
          ", at most " +
          waitMs / 1000 +
          " s",
      );
    await Bun.sleep(250);
  }
};
// one run slot plus the run's memory units, or null when the wait passed, or why they can never come
const takePool = async (
  l: Limits,
  say: (s: string) => void,
): Promise<Lock[] | { problem: string } | null> => {
  const units = await takeUnits(l, l.units, l.waitMs, say);
  if (units === null || !Array.isArray(units)) return units;
  const run = await takeSlots(l.runs, 1, l.waitMs);
  if (run === null) {
    units.forEach((x) => x.release());
    return null;
  }
  return [...run, ...units];
};
// the memory a bend-synth worker may hold for its life, reserved from the same pool in one try.
// Its memory is the argument (not BEND_MEM_MB); the clamped value comes back so the supervisor
// contains the worker by the units it actually got. A supervisor retries on its own timer.
export type Reservation =
  { release: () => void; memoryMb: number } | { problem: string };
export const reserveNow = (memoryMb: number): Reservation => {
  const p = pool();
  const l = shareOf(memoryMb, p);
  if (l.problem) return { problem: l.problem };
  const prefix = l.grant ? "unit-g-" + l.grant.name : "unit-root";
  const size = l.grant ? l.grant.units : p.units;
  const got = acquire(prefix, size, l.need);
  if (got === null) return { problem: "busy: no memory unit is free" };
  if (!l.grant && heldUnits("unit-root", p.units) + grantedUnits() > p.units) {
    got.forEach((x) => x.release());
    return { problem: "busy: no unassigned unit is free" };
  }
  if (l.grant) {
    const now = readGrant(l.grant.name);
    if (now === undefined || now.units !== l.grant.units) {
      got.forEach((x) => x.release());
      return {
        problem:
          'grant "' +
          l.grant.name +
          '" was revoked; ask the orchestrator for a new one',
      };
    }
  }
  return {
    release: () => got.forEach((x) => x.release()),
    memoryMb: l.memoryMb,
  };
};
// cmd in a slot, under the limits: its output captured (capture) or passed through
export const runContained = async (
  cmd: string[],
  o: {
    cwd?: string;
    env?: Record<string, string | undefined>;
    capture: boolean;
    say?: (s: string) => void;
  },
): Promise<Ran> => {
  const l = limits();
  if (!WIN && !fs.existsSync("/proc"))
    throw new Error(
      "no memory containment on " +
        process.platform +
        ": a Bend run needs Windows or Linux",
    );
  const pool = await takePool(l, o.say ?? ((s) => console.error(s)));
  if (pool === null) {
    return {
      stop: "busy",
      code: BUSY_EXIT,
      stdout: "",
      stderr: "",
      message:
        "busy: the pool (" +
        l.units +
        " units of " +
        UNIT_MB +
        " MiB, " +
        l.runs +
        " runs; this run needs " +
        l.need +
        " from its share) stayed held for " +
        l.waitMs / 1000 +
        " s; call again, or raise BEND_WAIT_S",
    };
  }
  if (!Array.isArray(pool)) {
    return {
      stop: "busy",
      code: BUSY_EXIT,
      stdout: "",
      stderr: "",
      message: "pool: " + pool.problem,
    };
  }
  try {
    const job = WIN ? joinJob(l.memoryMb) : undefined;
    belowNormal();
    return await new Promise<Ran>((resolve) => {
      const p = spawn(cmd[0], cmd.slice(1), {
        cwd: o.cwd,
        env: o.env ?? process.env,
        windowsHide: true,
        stdio: o.capture ? ["ignore", "pipe", "pipe"] : "inherit",
      });
      const out: Buffer[] = [],
        err: Buffer[] = [];
      let size = 0,
        stop: Ran["stop"] = "exit",
        ended = false;
      const halt = (why: Ran["stop"]) => {
        if (stop === "exit") {
          stop = why;
          if (p.pid) killTree(p.pid);
        }
      };
      const keep = (into: Buffer[]) => (b: Buffer) => {
        size += b.length;
        if (size > OUTPUT_MAX) halt("output");
        else into.push(b);
      };
      p.stdout?.on("data", keep(out));
      p.stderr?.on("data", keep(err));
      const timer = setTimeout(() => halt("time"), l.timeMs);
      const poll = WIN
        ? undefined
        : setInterval(() => {
            if (p.pid && treeRssMb(p.pid) > l.memoryMb) halt("memory");
          }, 250);
      const onSignal = (sig: NodeJS.Signals) => {
        if (p.pid) killTree(p.pid);
        process.exit(sig === "SIGINT" ? 130 : 143);
      };
      process.on("SIGINT", onSignal);
      process.on("SIGTERM", onSignal);
      const end = (code: number | null) => {
        if (ended) return;
        ended = true;
        clearTimeout(timer);
        if (poll) clearInterval(poll);
        process.off("SIGINT", onSignal);
        process.off("SIGTERM", onSignal);
        // Windows fails an allocation past the job's limit, and the run dies of it
        if (
          stop === "exit" &&
          job &&
          code !== 0 &&
          peakMb(job) >= l.memoryMb * 0.97
        )
          stop = "memory";
        const message =
          stop === "time"
            ? "stopped by the time cap (" +
              l.timeMs / 1000 +
              " s; BEND_TIME_S raises it)"
            : stop === "memory"
              ? "stopped by the memory cap (" +
                l.memoryMb +
                " MiB; " +
                l.note +
                ")"
              : stop === "output"
                ? "stopped: its output passed " + OUTPUT_MAX / MIB + " MiB"
                : "";
        resolve({
          stop,
          code: stop === "exit" ? (code ?? 1) : CAP_EXIT,
          stdout: Buffer.concat(out).toString("utf8"),
          stderr: Buffer.concat(err).toString("utf8"),
          message,
        });
      };
      p.on("error", (e) => {
        err.push(Buffer.from(e.message + "\n"));
        end(1);
      });
      p.on("close", end);
      // a grandchild can hold the pipes open after the run ends (it dies with this process): a grace, then the end
      p.on("exit", (code) => {
        setTimeout(() => end(code), 2000).unref();
      });
    });
  } finally {
    pool.forEach((x) => x.release());
  }
};

// ---- which Bend: --bend-path ($BEND_PATH), the nearest bend2 above the file, then above this tool,
// or the single pinned `bendRelease` (`<owner>/<repo>/<sha>`) from package.json, shallow-fetched once
// into the user cache directory. ----

const bendAt = (p: string): string | null => {
  for (const d of [p, path.join(p, "bend2")])
    if (
      fs.existsSync(path.join(d, "bend.ts")) &&
      fs.existsSync(path.join(d, "base.bend"))
    )
      return fs.realpathSync(d);
  return null;
};

const getBendCacheBase = (): string =>
  path.join(
    process.env.XDG_CACHE_HOME ?? path.join(os.homedir(), ".cache"),
    "parable",
    "bend",
  );

const getBendReleaseFromPackageJson = (
  from?: string,
): { owner: string; repo: string; sha: string } => {
  for (let d = path.resolve(from ?? import.meta.dir); ; d = path.dirname(d)) {
    const pkgPath = path.join(d, "package.json");
    if (fs.existsSync(pkgPath)) {
      const pkg = JSON.parse(fs.readFileSync(pkgPath, "utf8")) as {
        bendRelease?: unknown;
      };
      if (typeof pkg.bendRelease === "string") {
        const parts = pkg.bendRelease.split("/");
        if (parts.length !== 3 || !/^[0-9a-f]{40}$/i.test(parts[2]!)) {
          throw new Error(
            `package.json bendRelease must be <owner>/<repo>/<40-hex-sha>, got ${JSON.stringify(pkg.bendRelease)}`,
          );
        }
        return { owner: parts[0]!, repo: parts[1]!, sha: parts[2]! };
      }
    }
    if (path.dirname(d) === d) break;
  }
  throw new Error("no bendRelease found in package.json");
};

const ensureCachedBend = (owner: string, repo: string, sha: string): string => {
  const target = path.join(getBendCacheBase(), owner, repo, sha);
  const existing = bendAt(target);
  if (existing) return existing;

  const parent = path.dirname(target);
  fs.mkdirSync(parent, { recursive: true });
  const stage = path.join(
    parent,
    `.tmp-${process.pid}-${randomBytes(4).toString("hex")}`,
  );
  const url = `https://github.com/${owner}/${repo}.git`;
  const runGit = (args: string[]): void => {
    const res = spawnSync("git", args, { cwd: stage, encoding: "utf8" });
    if (res.status !== 0) {
      throw new Error(
        `git ${args.join(" ")} failed: ${(res.stderr || res.stdout || "").trim()}`,
      );
    }
  };

  try {
    fs.mkdirSync(stage, { recursive: true });
    runGit(["init", "-q"]);
    runGit(["fetch", "--depth", "1", url, sha]);
    runGit(["checkout", "-q", "--detach", "FETCH_HEAD"]);
    try {
      fs.renameSync(stage, target);
    } catch {
      if (!bendAt(target))
        throw new Error(`could not place cached Bend at ${target}`);
    }
  } finally {
    fs.rmSync(stage, { recursive: true, force: true });
  }

  const resolved = bendAt(target);
  if (!resolved)
    throw new Error(
      `cached Bend at ${target} is missing bend2/bend.ts or bend2/base.bend`,
    );
  return resolved;
};

const getBendAbove = (from: string): string | null => {
  for (let d = path.resolve(from); ; d = path.dirname(d)) {
    const r = bendAt(d) ?? bendAt(path.join(d, "bend"));
    if (r || path.dirname(d) === d) return r;
  }
};

// the bend2 directory of the Bend to run
export const bendDir = async (
  given?: string,
  from?: string,
): Promise<string> => {
  if (given) {
    const r = bendAt(path.resolve(given));
    if (r) return r;
    throw new Error(
      "no Bend at " + given + " (a repository root or its bend2 directory)",
    );
  }
  const near =
    getBendAbove(from ?? import.meta.dir) ?? getBendAbove(import.meta.dir);
  if (near) return near;
  const { owner, repo, sha } = getBendReleaseFromPackageJson(from);
  return ensureCachedBend(owner, repo, sha);
};
