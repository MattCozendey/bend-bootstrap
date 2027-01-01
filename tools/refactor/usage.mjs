// The status line of Claude Code: it shows how much of the plan's limits and of the context is used, and saves that to
// USAGE, which tools/refactor/watch.sh waits on. Set in .claude/settings.local.json (statusLine).

import { readFileSync, renameSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

const USAGE = join(tmpdir(), "bend-refactor-usage.json");
const { rate_limits: limits, context_window: context, session_id: session } = JSON.parse(readFileSync(0, "utf8"));
const part = (x) => (typeof x?.used_percentage === "number" ? Math.round(x.used_percentage * 10) / 10 : null);
const usage = { at: Date.now(), session, five_hour: part(limits?.five_hour), seven_day: part(limits?.seven_day), context: part(context) };
writeFileSync(`${USAGE}.new`, JSON.stringify(usage));
renameSync(`${USAGE}.new`, USAGE);
const show = (name, x) => `${name} ${x === null ? "?" : `${x}%`}`;
console.log([show("5 h", usage.five_hour), show("week", usage.seven_day), show("context", usage.context)].join(" | "));
