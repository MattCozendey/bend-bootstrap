#!/usr/bin/env bun
// synth.ts: bend-synth's command line and its supervisor. The supervisor never loads Bend: workers
// (engine.ts) do, each contained (contain.ts: a Windows job object with a memory limit, or on
// Linux the worker's own RSS check and its parent's poll; below-normal priority; a wall-clock
// watchdog). It schedules jobs in slices, so several callers share the workers fairly; a job keeps its
// live search in the worker that ran it last (a resume continues the same tree), and every goal a
// search proves is kept in SQLite: the next job that meets that goal (another def, a restart, another
// agent) checks the stored proof first. A bench is a job too, so it runs on the same capped workers.

import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { spawn } from "node:child_process";
import { createHash } from "node:crypto";
import type { Bench, FromWorker, Outcome, Report, Task } from "./engine.ts";
import {
  bendDir,
  holderOf,
  holds,
  killGroup,
  lockOf,
  reserveNow,
  startOf,
  treeRssMb,
  tryLock,
  waitLock,
  writeAtomic,
} from "./contain.ts";

const HERE = import.meta.dir;
const ENGINE = path.join(HERE, "engine.ts");
const sha = (s: string | Buffer) =>
  createHash("sha256").update(s).digest("hex");
const VERSION = sha(
  fs.readFileSync(ENGINE) + "\0" + fs.readFileSync(import.meta.path),
).slice(0, 16);
const STATE = path.resolve(
  process.env.BEND_SYNTH_STATE ??
    path.join(os.tmpdir(), "bend-synth", sha(HERE).slice(0, 12)),
);
const ENDPOINT = path.join(STATE, "endpoint.json");
const SLICE_MS = 1500,
  IDLE_EXIT_MS = 10 * 60 * 1000,
  WORKER_IDLE_MS = 90 * 1000;
// the most a slice may hold its worker past the slice end, for a step that earned more fuel than a slice
// (the other jobs wait meanwhile); the watchdog allows that, plus a slack for what is not under the slice
// (loading a book)
const HOLD_MS = 20000,
  WATCHDOG_SLACK_MS = 40000;
const BENCH_MS = 3600 * 1000; // a bench's whole budget (each def gets its --budget, at most HOLD_MS)
// what the state keeps: a job for JOB_TTL_MS (at most MAX_JOBS), per file the GOALS_PER_FILE newest
// proven goals (all that a session loads), each log up to LOG_MAX bytes and its part before
const JOB_TTL_MS = 30 * 86400000,
  MAX_JOBS = 5000,
  GOALS_PER_FILE = 4000,
  PRUNE_MS = 3600 * 1000,
  LOG_MAX = 8 * 1048576;
const CONNECT_MS = 30000; // how long a client waits for a supervisor to start
const WORKERS = Math.max(
  1,
  Math.min(4, Number(process.env.BEND_SYNTH_WORKERS) || 1),
);
const MEM_MB = Math.max(
  256,
  Math.min(
    4096,
    Number(process.env.BEND_SYNTH_MEM_MB) ||
      Math.min(1024, Math.floor((os.totalmem() / 1048576) * 0.1)),
  ),
);
const bendHash = (dir: string) =>
  sha(
    fs.readFileSync(path.join(dir, "bend.ts")) +
      "\0" +
      fs.readFileSync(path.join(dir, "base.bend")),
  ).slice(0, 16);

// ---- workers and their logs ----
// a log keeps at most LOG_MAX bytes, and its part before (name.1)
const openLog = (name: string): number => {
  fs.mkdirSync(STATE, { recursive: true });
  const file = path.join(STATE, name);
  try {
    if (fs.statSync(file).size > LOG_MAX) fs.renameSync(file, file + ".1");
  } catch {
    /* a new log, or one Windows will not move yet: it grows a while */
  }
  return fs.openSync(file, "a+");
};
// what a log holds from `from` on, read through a descriptor of it (one that wrote it reads it whole,
// even once the log is rotated)
const tailOf = (fd: number, from: number): string => {
  try {
    const b = Buffer.alloc(
      Math.max(0, Math.min(fs.fstatSync(fd).size - from, 4096)),
    );
    fs.readSync(fd, b, 0, b.length, from);
    const t = b.toString("utf8");
    return t.slice(0, 1500) + (t.length > 1500 ? "\n…" : "");
  } catch {
    return "";
  }
};
// a worker contains itself (contain.ts) before it loads Bend: a failed limit is a failed worker, never an
// unbounded one. onExit gets what it wrote to the shared log (not an older worker's lines)
const spawnWorker = (
  bend: string,
  memoryMb: number,
  ipc: (m: FromWorker) => void,
  onExit: (code: number | null, log: string) => void,
) => {
  const log = openLog("worker.log");
  const from = fs.fstatSync(log).size;
  return Bun.spawn([process.execPath, ENGINE, "worker", bend], {
    stdin: "ignore",
    stdout: log,
    stderr: log,
    windowsHide: true,
    ipc: (m: FromWorker) => ipc(m),
    env: {
      ...process.env,
      BEND_SYNTH_MEM_MB: String(memoryMb),
      BEND_NO_TELEMETRY: "1",
    },
    onExit: (_p, code) => {
      const tail = tailOf(log, from);
      try {
        fs.closeSync(log);
      } catch {
        /* closed */
      }
      onExit(code, tail);
    },
  });
};

// ---- the store: jobs, their reports, and every goal a search proved ----
type Job = {
  id: string;
  key: string;
  file: string;
  target: string;
  kind: "prove" | "goals" | "bench";
  spec?: Task["spec"];
  helpers: boolean;
  bend: string;
  bendHash: string;
  deps: Record<string, string>;
  status: string;
  budgetMs: number;
  spentMs: number;
  report: Report;
  submissions: string[];
  created: number;
  updated: number;
  rev: number;
  done: boolean;
  queuedAt?: number;
  bench?: Bench;
};
const FINAL = new Set([
  "proven",
  "synthesized",
  "nothing",
  "error",
  "cancelled",
]);
const NOT_RUNNING =
  "json_extract(json, '$.status') NOT IN ('queued', 'running')";
class Store {
  db: import("bun:sqlite").Database;
  constructor(file: string) {
    const { Database } = require("bun:sqlite") as typeof import("bun:sqlite");
    this.db = new Database(file, { create: true });
    this.db.exec(`PRAGMA journal_mode=WAL; PRAGMA synchronous=NORMAL;
      CREATE TABLE IF NOT EXISTS jobs(id TEXT PRIMARY KEY, key TEXT, json TEXT NOT NULL);
      CREATE INDEX IF NOT EXISTS jobs_key ON jobs(key);
      CREATE TABLE IF NOT EXISTS goals(file TEXT, key TEXT, text TEXT, at INTEGER, PRIMARY KEY(file, key));
      CREATE INDEX IF NOT EXISTS goals_at ON goals(file, at);`);
  }
  save(j: Job) {
    j.updated = Date.now();
    this.db
      .query("INSERT OR REPLACE INTO jobs VALUES(?,?,?)")
      .run(j.id, j.key, JSON.stringify(j));
  }
  get(id: string): Job | null {
    const r = this.db.query("SELECT json FROM jobs WHERE id=?").get(id) as {
      json: string;
    } | null;
    return r ? JSON.parse(r.json) : null;
  }
  byKey(key: string): Job[] {
    return (
      this.db
        .query("SELECT json FROM jobs WHERE key=? ORDER BY rowid DESC LIMIT 4")
        .all(key) as { json: string }[]
    ).map((r) => JSON.parse(r.json));
  }
  recent(): Job[] {
    return (
      this.db
        .query("SELECT json FROM jobs ORDER BY rowid DESC LIMIT 30")
        .all() as { json: string }[]
    ).map((r) => JSON.parse(r.json));
  }
  // every job a stopped supervisor left queued or running
  stranded(): Job[] {
    return (
      this.db.query("SELECT json FROM jobs WHERE NOT " + NOT_RUNNING).all() as {
        json: string;
      }[]
    ).map((r) => JSON.parse(r.json));
  }
  learn(file: string, key: string, text: string) {
    this.db
      .query("INSERT OR REPLACE INTO goals VALUES(?,?,?,?)")
      .run(file, key, text, Date.now());
  }
  // a stored proof's `at` is when a search last proved its goal (a hit proves it again), so the newest are the used ones
  cache(file: string): [string, string][] {
    return (
      this.db
        .query(
          "SELECT key, text FROM goals WHERE file=? ORDER BY at DESC LIMIT ?",
        )
        .all(file, GOALS_PER_FILE) as { key: string; text: string }[]
    ).map((r) => [r.key, r.text]);
  }
  // the jobs past their time or count, the goals no session loads (past a file's newest, or of a file that is gone)
  prune() {
    this.db
      .query(
        "DELETE FROM jobs WHERE " +
          NOT_RUNNING +
          " AND json_extract(json, '$.updated') < ?",
      )
      .run(Date.now() - JOB_TTL_MS);
    this.db
      .query(
        "DELETE FROM jobs WHERE rowid IN (SELECT rowid FROM jobs WHERE " +
          NOT_RUNNING +
          " ORDER BY rowid DESC LIMIT -1 OFFSET ?)",
      )
      .run(MAX_JOBS);
    this.db
      .query(
        "DELETE FROM goals WHERE rowid IN (SELECT rowid FROM (SELECT rowid, row_number() OVER (PARTITION BY file ORDER BY at DESC) AS n FROM goals) WHERE n > ?)",
      )
      .run(GOALS_PER_FILE);
    for (const { file } of this.db
      .query("SELECT DISTINCT file FROM goals")
      .all() as { file: string }[])
      if (!fs.existsSync(file))
        this.db.query("DELETE FROM goals WHERE file=?").run(file);
  }
}

// why a job stopped, the field a caller acts on (`--json`): its search's own reason (engine.ts
// Outcome), or what the supervisor did with it. An open job with no reason is one its budget ended
const stopOf = (
  j: Job,
): Outcome | "running" | "cancelled" | "changed" | "interrupted" =>
  j.status === "queued" || j.status === "running"
    ? "running"
    : j.status === "cancelled" ||
        j.status === "changed" ||
        j.status === "interrupted"
      ? j.status
      : (j.report.stop ??
        (j.status === "proven" ||
        j.status === "synthesized" ||
        j.status === "nothing" ||
        j.status === "error"
          ? j.status
          : "exhausted:time"));

// ---- the supervisor ----
type Worker = {
  p: ReturnType<typeof spawnWorker>;
  bend: string;
  job: string | null;
  warm: string[];
  ready: boolean;
  fatal?: string;
  timer?: ReturnType<typeof setTimeout>;
  idle?: ReturnType<typeof setTimeout>;
};
type Endpoint = {
  pid: number;
  start?: string;
  port: number;
  token: string;
  version: string;
};
const readEndpoint = (): Endpoint | undefined => {
  try {
    return JSON.parse(fs.readFileSync(ENDPOINT, "utf8")) as Endpoint;
  } catch {
    return undefined;
  }
};
// the endpoint of a supervisor that runs (its pid and start time: a reused pid is not it)
const endpoint = (): Endpoint | undefined => {
  const e = readEndpoint();
  return e && holds({ pid: e.pid, start: e.start ?? "", token: "" })
    ? e
    : undefined;
};
// the files of a job (its own from the start, its imports after its first slice) that changed or are gone
const changed = (j: Job): string[] =>
  Object.entries(j.deps)
    .filter(([f, h]) => {
      try {
        return sha(fs.readFileSync(f, "utf8")).slice(0, 16) !== h;
      } catch {
        return true;
      }
    })
    .map(([f]) => f);
const SERVER_LOCK = path.join(STATE, "server.lock");
// a bench's settings, from a start request; its def budget is a slice's hold at most
const benchOf = (a: Record<string, unknown>): Bench => {
  const regex = String(a.regex ?? "");
  try {
    new RegExp(regex);
  } catch (e) {
    throw new Error(
      "bench: REGEX does not parse: " +
        (e instanceof Error ? e.message : String(e)),
    );
  }
  return {
    regex,
    verbose: !!a.verbose,
    proofsOnly: !!a.proofs,
    defMs: Math.max(200, Math.min(HOLD_MS, Number(a.budget ?? 2) * 1000)),
    next: 0,
    tally: { proof: [0, 0], program: [0, 0] },
    totalMs: 0,
  };
};

async function serve(): Promise<void> {
  fs.mkdirSync(STATE, { recursive: true });
  // one supervisor per state; its lock names it by pid and start time, so a reused pid holds nothing
  const lock = tryLock(SERVER_LOCK);
  if (!("release" in lock)) return;
  const store = new Store(path.join(STATE, "synth.sqlite"));
  const group = (() => {
    try {
      return killGroup();
    } catch {
      return undefined;
    }
  })();
  const live = new Map<string, Job>();
  // the supervisor before this one stopped: none of its jobs runs now, so a call resumes them
  for (const j of store.stranded()) {
    j.status = "interrupted";
    store.save(j);
  }
  store.prune();
  setInterval(() => store.prune(), PRUNE_MS).unref();
  const queue: string[] = [];
  const workers: Worker[] = [];
  let lastActive = Date.now(),
    failures: string[] = [];
  const get = (id: string): Job => {
    const j = live.get(id) ?? store.get(id);
    if (!j) throw new Error("no job " + id);
    return j;
  };
  const save = (j: Job) => {
    j.rev++;
    if (FINAL.has(j.status) || !["queued", "running"].includes(j.status))
      live.delete(j.id);
    else live.set(j.id, j);
    store.save(j);
  };
  const retire = (w: Worker) => {
    const i = workers.indexOf(w);
    if (i >= 0) workers.splice(i, 1);
    try {
      w.p.kill();
    } catch {
      /* gone */
    }
  };
  // on Linux a worker's limit is its own RSS check between steps; its parent enforces it too
  if (process.platform !== "win32" && fs.existsSync("/proc"))
    setInterval(() => {
      for (const w of [...workers])
        if (treeRssMb(w.p.pid) > MEM_MB) {
          w.fatal =
            "over its memory limit (" +
            MEM_MB +
            " MiB RSS; BEND_SYNTH_MEM_MB raises it)";
          retire(w);
        }
    }, 1000).unref();
  const onMsg = (w: Worker, m: FromWorker) => {
    if (m.t === "ready") {
      w.ready = true;
      failures = [];
      pump();
      return;
    }
    if (m.t === "fatal") {
      w.fatal = m.message;
      const j = w.job ? live.get(w.job) : undefined;
      if (j) {
        j.status = "error";
        j.report = { status: "error", text: "# worker: " + m.message };
        save(j);
      }
      w.job = null;
      retire(w);
      return;
    }
    if (m.t === "lemma") {
      store.learn(m.file, m.key, m.text);
      return;
    }
    const j = live.get(m.id);
    if (!j) return;
    if (m.t === "progress") {
      j.report = m.report;
      j.rev++;
      return;
    }
    if (m.t === "slice") {
      if (w.timer) clearTimeout(w.timer);
      w.job = null;
      w.warm = [m.id, ...w.warm.filter((x) => x !== m.id)].slice(0, 4);
      j.spentMs += m.spentMs;
      // a bench's report is its rows so far: each slice adds its own
      j.report =
        j.bench && j.bench.next > 0
          ? {
              ...m.report,
              text: [j.report.text, m.report.text].filter(Boolean).join("\n"),
            }
          : m.report;
      if (m.bench) j.bench = m.bench;
      if (m.deps && Object.keys(m.deps).length) j.deps = m.deps;
      if (j.status === "cancelled") {
        save(j);
        pump();
        return;
      }
      if (m.done) {
        j.done = true;
        j.status = m.report.status === "running" ? "open" : m.report.status;
      } else if (j.spentMs < j.budgetMs) {
        j.status = "queued";
        j.queuedAt = Date.now();
        queue.push(j.id);
      } else
        j.status = m.report.status === "running" ? "open" : m.report.status;
      save(j);
      w.idle = setTimeout(() => {
        if (!w.job) retire(w);
      }, WORKER_IDLE_MS);
      pump();
    }
  };
  // a worker, for the share it reserves from the pool: no free memory means the job waits, not a
  // worker outside the pool (the supervisor retries on its 2 s tick and on every worker exit)
  const newWorker = (
    bend: string,
    reservation: { release: () => void; memoryMb: number },
  ): Worker => {
    const w: Worker = {
      bend,
      job: null,
      warm: [],
      ready: false,
    } as unknown as Worker;
    let released = false;
    const release = () => {
      if (!released) {
        released = true;
        reservation.release();
      }
    };
    try {
      w.p = spawnWorker(
        bend,
        reservation.memoryMb,
        (m) => onMsg(w, m),
        (code, log) => {
          release();
          const i = workers.indexOf(w);
          if (i >= 0) workers.splice(i, 1);
          if (w.timer) clearTimeout(w.timer);
          const j = w.job ? live.get(w.job) : undefined;
          if (j && j.status === "running") {
            j.status = "interrupted";
            j.report = {
              ...j.report,
              text:
                j.report.text +
                "\n# the worker stopped (" +
                (w.fatal ?? "exit " + code) +
                "); resume continues from the proven goals",
            };
            save(j);
          }
          // a worker that dies before it is ready (a broken Bend, a bad install): three in a row fail the jobs
          // that wait for that Bend (pump drops them from the queue), each start's exit and reason in the report
          if (!w.ready)
            failures.push(
              "exit " +
                code +
                ": " +
                (w.fatal ??
                  (log.trim() ||
                    "nothing in " + path.join(STATE, "worker.log"))),
            );
          if (failures.length >= 3) {
            const text =
              "# the worker does not start (" +
              failures.length +
              " tries, " +
              reservation.memoryMb +
              " MiB each):\n" +
              [...new Set(failures)].join("\n").replace(/^/gm, "#   ");
            for (const q of queue.map((id) => live.get(id)))
              if (q?.bend === w.bend) {
                q.status = "error";
                q.report = { status: "error", text };
                save(q);
              }
            failures = [];
          }
          pump();
        },
      );
    } catch (e) {
      release();
      throw e;
    }
    // a worker the supervisor cannot contain is a failed start (its exit reports it), never a loose one
    try {
      group?.(w.p.pid);
    } catch (e) {
      w.fatal = e instanceof Error ? e.message : String(e);
      w.p.kill();
    }
    workers.push(w);
    return w;
  };
  const tryWorker = (bend: string): Worker | undefined => {
    const r = reserveNow(MEM_MB);
    return "problem" in r ? undefined : newWorker(bend, r);
  };
  // a job searches the text it was asked about: once its files change (an edit, a delete) it stops, and
  // `prove` again starts a job on the new text (the old text again attaches to this one)
  const stale = (j: Job): boolean => {
    const gone = changed(j);
    if (!gone.length) return false;
    j.status = "changed";
    j.report = {
      status: "open",
      text:
        "# " +
        j.target +
        ": stopped after " +
        (j.spentMs / 1000).toFixed(1) +
        " s: " +
        gone.map((f) => path.basename(f)).join(", ") +
        " changed or went away since the job began; `prove` again searches the new text" +
        (j.spentMs
          ? "\n# the last report, of the old text:\n" + j.report.text
          : ""),
    };
    for (const x of workers)
      if (x.warm.includes(j.id) && !x.job) x.p.send({ t: "drop", id: j.id });
    save(j);
    return true;
  };
  const pump = () => {
    for (let qi = 0; qi < queue.length;) {
      const j = live.get(queue[qi]);
      if (!j || j.status !== "queued") {
        queue.splice(qi, 1);
        continue;
      }
      const idle = workers.filter(
        (w) => w.ready && !w.job && w.bend === j.bend,
      );
      // a job's live tree is in the worker that ran it last: it waits for that worker up to a slice
      // (it finishes within one) rather than start cold elsewhere; other jobs take the idle workers
      const own = idle.find((x) => x.warm.includes(j.id));
      const ownBusy =
        !own && workers.some((x) => x.job && x.warm.includes(j.id));
      if (ownBusy && Date.now() - (j.queuedAt ?? 0) < SLICE_MS) {
        qi++;
        continue;
      }
      const w = own ?? idle[0];
      if (!w) {
        if (workers.length < WORKERS) {
          tryWorker(j.bend);
          qi++;
          continue;
        }
        const other = workers.find(
          (x) => x.ready && !x.job && x.bend !== j.bend,
        );
        if (other) {
          retire(other);
          tryWorker(j.bend);
        }
        qi++;
        continue;
      }
      queue.splice(qi, 1);
      if (stale(j)) continue;
      if (w.idle) clearTimeout(w.idle);
      // another job's warm session in this worker is dropped when the worker's warm list overflows
      w.job = j.id;
      j.status = "running";
      const left = j.budgetMs - j.spentMs;
      const task: Task = {
        id: j.id,
        kind: j.kind,
        file: j.file,
        target: j.target,
        spec: j.spec,
        helpers: j.helpers,
        sliceMs: Math.max(200, Math.min(SLICE_MS, left)),
        budgetMs: Math.max(200, left),
        holdMs: j.bench ? 0 : Math.max(0, Math.min(HOLD_MS, left)),
        cache:
          j.bench || w.warm.includes(j.id)
            ? []
            : store.cache(j.file.replaceAll("\\", "/")),
        submissions: j.submissions,
        bench: j.bench,
      };
      w.p.send({ t: "task", task });
      // a slice ends by its time, plus the hold of one refueled step (a bench: its last def's budget)
      w.timer = setTimeout(
        () => {
          if (w.job === j.id) retire(w);
        },
        task.sliceMs + (j.bench?.defMs ?? task.holdMs ?? 0) + WATCHDOG_SLACK_MS,
      );
      lastActive = Date.now();
    }
  };
  // memory can free when another worker or run ends: a queued job tries a worker again on this tick
  setInterval(() => {
    if (queue.length) pump();
  }, 2000).unref();
  const view = (j: Job) => ({
    id: j.id,
    status: j.status,
    stop: stopOf(j),
    ahead: j.status === "queued" ? queue.indexOf(j.id) : undefined,
    file: j.file,
    target: j.target,
    spentMs: j.spentMs,
    budgetMs: j.budgetMs,
    rev: j.rev,
    done: j.done,
    report: j.report,
  });
  const enqueue = (j: Job, budgetMs: number) => {
    j.budgetMs = j.spentMs + budgetMs;
    j.status = "queued";
    j.queuedAt = Date.now();
    save(j);
    if (!queue.includes(j.id)) queue.push(j.id);
    pump();
  };
  const token = crypto.randomUUID();
  const server = Bun.serve({
    hostname: "127.0.0.1",
    port: 0,
    maxRequestBodySize: 4 * 1048576,
    async fetch(req) {
      if (req.headers.get("authorization") !== "Bearer " + token)
        return new Response("unauthorized", { status: 401 });
      try {
        const a = (await req.json()) as Record<string, unknown>;
        const cmd = String(a.cmd ?? "");
        lastActive = Date.now();
        if (cmd === "hello") return Response.json({ version: VERSION });
        if (cmd === "status")
          return Response.json({
            workers: workers.map((w) => ({
              pid: w.p.pid,
              bend: w.bend,
              job: w.job,
            })),
            queued: queue.length,
            memoryMb: MEM_MB,
            jobs: store
              .recent()
              .slice(0, 12)
              .map((j) => ({
                id: j.id,
                target: j.target,
                file: path.basename(j.file),
                status: live.get(j.id)?.status ?? j.status,
                spentMs: j.spentMs,
              })),
          });
        if (cmd === "stop") {
          setTimeout(stop, 50);
          return Response.json({ stopped: true });
        }
        if (cmd === "start") {
          const file = fs.realpathSync(String(a.file));
          const kind =
            a.kind === "goals" || a.kind === "bench" ? a.kind : "prove";
          const bench = kind === "bench" ? benchOf(a) : undefined;
          const target = bench ? "bench" : String(a.target ?? "");
          if (!/^[A-Za-z_][\w.]*$/.test(target))
            throw new Error("name the def to search");
          const bend = await bendDir(
            a.bendPath ? String(a.bendPath) : undefined,
            path.dirname(file),
          );
          const spec = a.spec as Task["spec"];
          const bh = bendHash(bend),
            text = fs.readFileSync(file, "utf8");
          const key = sha(
            JSON.stringify([
              VERSION,
              bh,
              file,
              text,
              target,
              kind,
              spec ?? null,
              !!a.helpers,
              bench
                ? [bench.regex, bench.defMs, bench.verbose, bench.proofsOnly]
                : null,
            ]),
          ).slice(0, 24);
          const budget = bench
            ? BENCH_MS
            : Math.max(200, Math.min(600000, Number(a.budget ?? 30) * 1000));
          // a bench measures: a finished one is not its answer again, a running one is
          const had = store
            .byKey(key)
            .map((j) => live.get(j.id) ?? j)
            .find(
              (j) =>
                changed(j).length === 0 &&
                j.status !== "cancelled" &&
                (!bench || live.has(j.id)),
            );
          if (had) {
            // the same request attaches; a paused one (any job that does not run now) continues with the budget this call brings
            if (!had.done && !FINAL.has(had.status) && !live.has(had.id)) {
              live.set(had.id, had);
              enqueue(had, budget);
            }
            return Response.json(view(had));
          }
          const now = Date.now();
          const j: Job = {
            id: crypto.randomUUID().slice(0, 8),
            key,
            file,
            target,
            kind,
            spec,
            helpers: !!a.helpers,
            bend,
            bendHash: bh,
            deps: { [file]: sha(text).slice(0, 16) },
            status: "queued",
            budgetMs: budget,
            spentMs: 0,
            report: { status: "running", text: "# queued" },
            submissions: [],
            created: now,
            updated: now,
            rev: 0,
            done: false,
            bench,
          };
          live.set(j.id, j);
          enqueue(j, budget);
          return Response.json(view(j));
        }
        const j = get(String(a.id));
        if (cmd === "view") {
          // a poll that has the current revision gets no report again
          const v = live.get(j.id) ?? j;
          return Response.json(
            a.rev !== undefined && Number(a.rev) === v.rev
              ? { ...view(v), report: undefined, same: true }
              : view(v),
          );
        }
        if (cmd === "cancel") {
          j.status = "cancelled";
          save(j);
          for (const w of workers)
            if (w.warm.includes(j.id) && !w.job)
              w.p.send({ t: "drop", id: j.id });
          return Response.json(view(j));
        }
        if (cmd === "resume" || cmd === "submit") {
          if (changed(j).length)
            throw new Error(
              "the files changed since this job started: start a new job (prove again)",
            );
          if (cmd === "submit") {
            const src = String(a.source ?? "");
            if (src.length > 262144)
              throw new Error("a submission is at most 256 KiB");
            if (!j.submissions.includes(src)) j.submissions.push(src);
            if (j.done) j.done = false; // a sketch reopens an exhausted search
          }
          if (
            FINAL.has(j.status) &&
            j.status !== "cancelled" &&
            cmd === "resume"
          )
            return Response.json(view(j));
          const runs = live.has(j.id);
          live.set(j.id, j);
          if (!runs)
            enqueue(
              j,
              Math.max(200, Math.min(600000, Number(a.budget ?? 30) * 1000)),
            );
          else save(j);
          return Response.json(view(j));
        }
        throw new Error("unknown command " + cmd);
      } catch (e) {
        return Response.json(
          { error: e instanceof Error ? e.message : String(e) },
          { status: 400 },
        );
      }
    },
  });
  const stop = () => {
    for (const w of workers) {
      try {
        w.p.kill();
      } catch {
        /* gone */
      }
    }
    if (readEndpoint()?.pid === process.pid) {
      try {
        fs.unlinkSync(ENDPOINT);
      } catch {
        /* gone */
      }
    }
    lock.release();
    process.exit(0);
  };
  setInterval(() => {
    if (!live.size && !queue.length && Date.now() - lastActive > IDLE_EXIT_MS)
      stop();
  }, 30000).unref();
  const port = server.port;
  if (port === undefined)
    throw new Error("bend-synth: the server listens on no port");
  writeAtomic(
    ENDPOINT,
    JSON.stringify({
      pid: process.pid,
      start: startOf(process.pid) ?? "",
      port,
      token,
      version: VERSION,
    } satisfies Endpoint),
  );
  process.on("SIGINT", stop);
  process.on("SIGTERM", stop);
}

// ---- the client ----
class Transport extends Error {}
const request = async (
  e: Endpoint,
  a: Record<string, unknown>,
): Promise<Record<string, unknown>> => {
  let res: Response, out: Record<string, unknown>;
  try {
    res = await fetch("http://127.0.0.1:" + e.port, {
      method: "POST",
      headers: { authorization: "Bearer " + e.token },
      body: JSON.stringify(a),
      signal: AbortSignal.timeout(a.cmd === "hello" ? 500 : 15000),
    });
    out = (await res.json()) as Record<string, unknown>;
  } catch (x) {
    throw new Transport(x instanceof Error ? x.message : String(x));
  }
  if (!res.ok) throw new Error(String(out.error ?? "request failed"));
  return out;
};
// the end of the supervisor's log
const serverLogEnd = (): string => {
  try {
    const fd = fs.openSync(path.join(STATE, "server.log"), "r");
    try {
      return tailOf(fd, Math.max(0, fs.fstatSync(fd).size - 1500));
    } finally {
      fs.closeSync(fd);
    }
  } catch {
    return "";
  }
};
const connect = async (start: boolean): Promise<Endpoint | undefined> => {
  const until = Date.now() + CONNECT_MS;
  let launched: { exit?: number | null } | undefined;
  while (Date.now() < until) {
    const e = endpoint();
    if (e) {
      if (e.version !== VERSION) {
        // another version serves: stop it (its jobs and proven goals stay in the store)
        try {
          await request(e, { cmd: "stop" });
        } catch {
          /* stopping */
        }
        await Bun.sleep(300);
        continue;
      }
      try {
        await request(e, { cmd: "hello" });
        return e;
      } catch {
        /* starting */
      }
    } else if (!start) return undefined;
    else if (!launched) {
      const log = openLog("server.log");
      const p = spawn(process.execPath, [import.meta.path, "serve"], {
        detached: true,
        windowsHide: true,
        stdio: ["ignore", log, log],
        env: process.env,
      });
      const l: { exit?: number | null } = {};
      p.on("exit", (code) => {
        l.exit = code;
      });
      p.unref();
      fs.closeSync(log);
      launched = l;
    } else if (launched.exit !== undefined && launched.exit !== 0) {
      // it stopped as it started (an exit 0 is one that found another supervisor starting: that one serves)
      throw new Transport(
        "the supervisor stopped as it started (exit " +
          launched.exit +
          "); the end of " +
          path.join(STATE, "server.log") +
          ":\n" +
          serverLogEnd(),
      );
    }
    await Bun.sleep(30);
  }
  const h = holderOf(SERVER_LOCK);
  throw new Transport(
    h
      ? "a supervisor (pid " +
          h.pid +
          ") holds " +
          SERVER_LOCK +
          " but does not answer within " +
          CONNECT_MS / 1000 +
          " s: end pid " +
          h.pid +
          " and call again"
      : "the supervisor did not start within " +
          CONNECT_MS / 1000 +
          " s; the end of " +
          path.join(STATE, "server.log") +
          ":\n" +
          serverLogEnd(),
  );
};
const HELP = `bend-synth: proofs and programs for Bend's ?TODO holes, budgeted, resumable, shared by callers.

  bun tools/bend-synth/synth.ts prove FILE DEF [--budget S] [--wait S] [--spec F.json] [--helpers] [--write] [--json] [--bend-path P]
      DEF's body is ?TODO: a whole body. A body with ?TODO holes: each hole. A proposition is proven
      (Bend checks every step); a data def is synthesized from the laws that name it and --spec
      examples ({"examples": [{"call": "half(4n)", "expect": "2n"}]}): evidence, not a proof.
      Prints the proof, or the best partial with each open hole's goal, context and what was tried.
      --budget: search seconds in all (default 30); --wait: seconds this call waits (default 10); the job
      runs on in the background, and calling the same command again attaches to it (or resumes it).
      --write: put a proven or synthesized body into FILE (only if that def's text did not change).
      --helpers: also print each open hole as a lemma stub over its context.
      --json: the job, whose \`stop\` says why it stopped: proven, synthesized, nothing (no ?TODO),
      refuted, exhausted:time | exhausted:memory (more of it may help), exhausted:nodes |
      exhausted:steps (the search's caps: a sketch may help), ambiguous (the evidence does not pin
      a program down), goals, running, cancelled, changed, interrupted, error.
  ... goals FILE DEF            each hole's goal, context, derived facts and the steps that apply
  ... show JOB | watch JOB [--wait S] | resume JOB [--budget S] | cancel JOB | export JOB
  ... submit JOB SKETCH.bend    an agent's sketch of DEF's body (or a file with DEF), its holes searched first
  ... bench FILE [REGEX] [--budget S] [--verbose] [--proofs] [--wait S]   every proven lemma (and program with
      laws) found again, its body hidden, each in --budget seconds (default 2, at most ${HOLD_MS / 1000}); a job like the others
  ... tally [--json]            every prove job of every checkout on this machine (of the last ${JOB_TTL_MS / 86400000} days), by outcome: is the search used, and does it prove
  ... status | stop
Exit: 0 done (proven, synthesized, nothing to do), 2 open or partial, 3 still running, 4 refuted (Bend
computes the statement false at a small instance: no proof exists), 1 error.
State (jobs, proven goals): ${STATE}. Workers: ${WORKERS} (BEND_SYNTH_WORKERS), ${MEM_MB} MiB each (BEND_SYNTH_MEM_MB).`;
const exitOf = (status: string, stop: unknown) =>
  stop === "refuted"
    ? 4
    : ["proven", "synthesized", "nothing"].includes(status)
      ? 0
      : ["queued", "running"].includes(status)
        ? 3
        : status === "error"
          ? 1
          : 2;
// every --write of a file takes its lock (contain.ts), so two callers' edits of one file both land
const applyEdit = async (r: Report): Promise<string> => {
  const e = r.edit;
  if (!e) return "# --write: nothing to write";
  const lock = await waitLock(lockOf(e.file), 10000);
  if (!("release" in lock))
    return (
      "# --write: " +
      e.file +
      " stayed locked for 10 s (by pid " +
      lock.pid +
      "); nothing written"
    );
  try {
    const text = fs.readFileSync(e.file, "utf8");
    if (e.from === "") {
      writeAtomic(e.file, text.replace(/\s*$/, "\n\n") + e.to + "\n");
      return "# --write: appended to " + e.file;
    }
    const n = text.split(e.from).length - 1;
    if (n !== 1)
      return (
        "# --write: " +
        path.basename(e.file) +
        " changed meanwhile (the def's text is " +
        (n ? "not unique" : "gone") +
        "); nothing written"
      );
    writeAtomic(
      e.file,
      text.replace(e.from, () => e.to),
    );
    return "# --write: written to " + e.file;
  } finally {
    lock.release();
  }
};
const parseArgs = (argv: string[]) => {
  const pos: string[] = [],
    opt = new Map<string, string>();
  const VALUED = new Set(["budget", "wait", "spec", "bend-path"]);
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (!a.startsWith("--")) {
      pos.push(a);
      continue;
    }
    const eq = a.indexOf("=");
    const k = eq > 0 ? a.slice(2, eq) : a.slice(2);
    if (eq > 0) opt.set(k, a.slice(eq + 1));
    else if (VALUED.has(k)) {
      if (argv[i + 1] === undefined) throw new Error(a + " needs a value");
      opt.set(k, argv[++i]);
    } else opt.set(k, "");
  }
  return { pos, opt };
};
// every prove job in the stores of every checkout on this machine (each checkout keeps its own), by
// outcome; it reads the stores only, so it needs no supervisor
const tally = (json: boolean): number => {
  const { Database } = require("bun:sqlite") as typeof import("bun:sqlite");
  const root = path.dirname(STATE);
  const jobs: Record<string, number> = {},
    defs: Record<string, Set<string>> = {};
  for (const d of fs.existsSync(root) ? fs.readdirSync(root) : []) {
    const f = path.join(root, d, "synth.sqlite");
    if (!fs.existsSync(f)) continue;
    const db = new Database(f, { readonly: true });
    try {
      for (const { json: t } of db.query("SELECT json FROM jobs").all() as {
        json: string;
      }[]) {
        const j = JSON.parse(t) as Job;
        if (j.kind !== "prove") continue;
        jobs[j.status] = (jobs[j.status] ?? 0) + 1;
        (defs[j.status] ??= new Set()).add(j.file + " " + j.target);
      }
    } finally {
      db.close();
    }
  }
  const rows = Object.entries(jobs)
    .sort((a, b) => b[1] - a[1])
    .map(([status, n]) => ({ status, jobs: n, defs: defs[status].size }));
  if (json) {
    console.log(JSON.stringify(rows));
    return 0;
  }
  const total = rows.reduce((t, r) => t + r.jobs, 0);
  console.log("prove jobs: " + total);
  for (const r of rows)
    console.log("  " + r.status + ": " + r.jobs + " jobs, " + r.defs + " defs");
  return 0;
};
async function main(argv: string[]): Promise<number> {
  const cmd = argv[0] ?? "help";
  if (cmd === "serve") {
    await serve();
    return 0;
  }
  if (cmd === "help" || cmd === "--help" || cmd === "-h") {
    console.log(HELP);
    return 0;
  }
  const { pos, opt } = parseArgs(argv.slice(1));
  const json = opt.has("json");
  if (cmd === "tally") return tally(json);
  if (cmd === "stop") {
    const e = endpoint();
    if (e) await request(e, { cmd: "stop" }).catch(() => {});
    console.log(e ? "stopped" : "no supervisor is running");
    return 0;
  }
  const e0 = await connect(cmd !== "status");
  if (!e0) {
    console.log(
      json ? JSON.stringify({ running: false }) : "no supervisor is running",
    );
    return 0;
  }
  let e = e0;
  const call = async (a: Record<string, unknown>) => {
    for (let retry = 0; ; retry++) {
      try {
        return await request(e, a);
      } catch (x) {
        if (!(x instanceof Transport) || retry >= 2) throw x;
        e = (await connect(true))!;
      }
    }
  };
  if (cmd === "status") {
    console.log(JSON.stringify(await call({ cmd }), null, json ? 0 : 2));
    return 0;
  }
  let r: Record<string, unknown>;
  const given = opt.get("bend-path") || process.env.BEND_PATH;
  const bendPath = given && path.resolve(given);
  if (cmd === "prove" || cmd === "goals") {
    if (!pos[0] || !pos[1]) throw new Error(HELP);
    r = await call({
      cmd: "start",
      file: path.resolve(pos[0]),
      target: pos[1],
      kind: cmd,
      budget: cmd === "goals" ? 3 : Number(opt.get("budget") ?? 30),
      spec: opt.has("spec")
        ? JSON.parse(fs.readFileSync(opt.get("spec")!, "utf8"))
        : undefined,
      helpers: opt.has("helpers"),
      bendPath,
    });
  } else if (cmd === "bench") {
    if (!pos[0]) throw new Error("bench FILE [REGEX]");
    r = await call({
      cmd: "start",
      kind: "bench",
      file: path.resolve(pos[0]),
      regex: pos[1] ?? "",
      budget: Number(opt.get("budget") ?? 2),
      verbose: opt.has("verbose"),
      proofs: opt.has("proofs"),
      bendPath,
    });
  } else if (
    ["show", "watch", "resume", "cancel", "export", "submit"].includes(cmd)
  ) {
    if (!pos[0]) throw new Error(cmd + " JOB");
    if (cmd === "submit") {
      if (!pos[1]) throw new Error("submit JOB SKETCH.bend");
      r = await call({
        cmd,
        id: pos[0],
        source: fs.readFileSync(pos[1], "utf8"),
        budget: opt.get("budget"),
      });
    } else
      r = await call({
        cmd:
          cmd === "show" || cmd === "watch" || cmd === "export" ? "view" : cmd,
        id: pos[0],
        budget: opt.get("budget"),
      });
  } else throw new Error("unknown command " + cmd + "\n" + HELP);
  // wait: until the job is done or --wait elapses (show and export do not wait; a bench waits for its end)
  const waitS =
    cmd === "show" || cmd === "export" || cmd === "cancel"
      ? 0
      : Number(
          opt.get("wait") ??
            (cmd === "goals" ? 5 : cmd === "bench" ? BENCH_MS / 1000 : 10),
        );
  const until = Date.now() + waitS * 1000;
  // a bench prints its rows as they come
  let shown = -1,
    rows = 0;
  const newRows = () => {
    if (
      cmd !== "bench" ||
      json ||
      (["queued", "running"].includes(String(r.status)) && !Number(r.spentMs))
    )
      return;
    const lines = (r.report as Report).text.split("\n");
    for (const l of lines.slice(rows)) console.log(l);
    rows = lines.length;
  };
  newRows();
  while (
    ["queued", "running"].includes(String(r.status)) &&
    Date.now() < until
  ) {
    await Bun.sleep(Date.now() + 120 < until ? 120 : 20);
    const nr = await call({ cmd: "view", id: r.id, rev: r.rev });
    r = nr.same ? { ...nr, report: r.report } : nr;
    newRows();
    if (cmd !== "bench" && !json && process.stderr.isTTY && r.rev !== shown) {
      shown = Number(r.rev);
      process.stderr.write(
        "\r" +
          String(
            (r.report as Report).text
              .split("\n")
              .find(
                (l) =>
                  l.startsWith("# ") && !l.includes("helper, not the judge"),
              ) ?? "",
          )
            .slice(0, 110)
            .padEnd(110),
      );
    }
  }
  if (!json && process.stderr.isTTY && shown >= 0)
    process.stderr.write("\r" + " ".repeat(110) + "\r");
  const rep = r.report as Report;
  if (cmd === "export") {
    process.stdout.write((rep.body ?? "") + "\n");
    return rep.body ? 0 : 2;
  }
  if (json) console.log(JSON.stringify(r));
  else {
    if (cmd !== "bench") console.log(rep.text);
    const st = String(r.status);
    if (["queued", "running"].includes(st))
      console.log(
        "# job " +
          r.id +
          ": still running (" +
          Math.round(Number(r.spentMs) / 100) / 10 +
          " s of " +
          Number(r.budgetMs) / 1000 +
          " s" +
          (r.ahead !== undefined
            ? "; " + Number(r.ahead) + " jobs ahead of it in the queue"
            : "") +
          "); the same command attaches to it",
      );
    else if (
      !FINAL.has(st) &&
      st !== "changed" &&
      r.stop !== "refuted" &&
      cmd !== "bench"
    )
      console.log(
        "# job " +
          r.id +
          ": " +
          st +
          " after " +
          Math.round(Number(r.spentMs) / 100) / 10 +
          " s; `resume " +
          r.id +
          "` continues it, `submit " +
          r.id +
          " sketch.bend` adds a sketch",
      );
    if (opt.has("write") && (st === "proven" || st === "synthesized"))
      console.log(await applyEdit(rep));
  }
  return exitOf(String(r.status), r.stop);
}

if (import.meta.main) {
  main(process.argv.slice(2))
    .then((c) => {
      process.exitCode = c;
    })
    .catch((x) => {
      console.error(
        "bend-synth: " + (x instanceof Error ? x.message : String(x)),
      );
      process.exitCode = 1;
    });
}
