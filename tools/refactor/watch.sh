#!/bin/bash
# waits until a limit of the plan is used for LIMIT percent, and says which. Run it in the background: its end is the signal.
# The context is not a limit here: Claude Code sums it up when it is full.
LIMIT=${1:-93}
USAGE=$(node -p 'require("path").join(require("os").tmpdir(),"bend-refactor-usage.json")')
while :; do
  node -e '
    const fs = require("fs"); let u;
    try { u = JSON.parse(fs.readFileSync(process.argv[1], "utf8")); } catch { process.exit(0); }
    const hit = ["five_hour", "seven_day"].filter((k) => u[k] !== null && u[k] >= Number(process.argv[2]));
    if (hit.length) { console.log("LIMIT REACHED:", hit.map((k) => k + " " + u[k] + "%").join(", ")); process.exit(3); }
  ' "$USAGE" "$LIMIT"
  [ $? = 3 ] && exit 0
  sleep 20
done
