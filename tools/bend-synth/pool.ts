// pool.ts: the orchestrator's view of the shared memory pool. Status shows the pool, every grant's
// units and use, and what stays unassigned; grant and revoke hand a share to a principal (a run of
// which sets BEND_POOL_GRANT) and take it back. A grant is zero-sum and strictly smaller than the
// unassigned units it comes from, so the same unit is never promised twice.
import { UNIT_MB, grantPool, poolStatus, revokePool } from "./contain.ts";

const argv = process.argv.slice(2);
const [cmd, ...rest] = argv;
const usage = [
  "usage: bun run pool status",
  "       bun run pool grant NAME (--mb M | --units U | --pct P)",
  "       bun run pool revoke NAME",
].join("\n");
const die = (s: string): never => {
  console.error(s);
  process.exit(1);
};
const value = (flag: string): string | undefined => {
  const i = rest.indexOf(flag);
  return i >= 0 ? rest[i + 1] : undefined;
};
const given = (...flags: string[]) =>
  flags.filter((f) => value(f) !== undefined);
const gib = (mb: number) => (mb / UNIT_MB).toFixed(1);

const status = () => {
  const s = poolStatus();
  console.log(
    "pool: " +
      s.units +
      " unit(s) of " +
      UNIT_MB +
      " MiB = " +
      s.units +
      " GiB",
  );
  console.log(
    "  " +
      s.pct +
      "% of " +
      gib(s.ramMb) +
      " GiB" +
      (s.maxMb > 0 ? ", capped at " + gib(s.maxMb) + " GiB" : "") +
      " (BEND_POOL_PCT, BEND_POOL_MAX_MB)",
  );
  console.log(
    "  unassigned: " +
      s.unassigned +
      " unit(s)" +
      (s.rootUsed ? " (" + s.rootUsed + " in use by orchestrator runs)" : ""),
  );
  for (const g of s.grants)
    console.log(
      "  grant " + g.name + ": " + g.units + " unit(s), " + g.used + " in use",
    );
};

const main = async () => {
  if (cmd === undefined || cmd === "status") {
    status();
    return;
  }
  const name = rest.find((a) => !a.startsWith("--")) ?? die(usage);
  if (cmd === "grant") {
    const flags = given("--mb", "--units", "--pct");
    if (flags.length !== 1)
      die("give exactly one of --mb, --units, --pct\n" + usage);
    const n = Number(value(flags[0]));
    if (!Number.isFinite(n)) die("a number, please");
    const units =
      flags[0] === "--mb"
        ? Math.ceil(n / UNIT_MB)
        : flags[0] === "--units"
          ? Math.floor(n)
          : Math.floor((poolStatus().units * n) / 100);
    const r = await grantPool(name, units);
    console.log(r.message);
    if (!r.ok) process.exit(1);
    return;
  }
  if (cmd === "revoke") {
    const r = await revokePool(name);
    console.log(r.message);
    if (!r.ok) process.exit(1);
    return;
  }
  die(usage);
};

main().catch((e) => die(e instanceof Error ? e.message : String(e)));
