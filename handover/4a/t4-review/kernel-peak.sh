# usage: kernel-peak.sh LABEL BOOK THREADS COUNT [NAMES]: the Lean kernel on the COUNT first defs in the order of a verdict
# (or on the defs in the file NAMES), with THREADS in parallel: time, peak, and VmHWM and RSS each second with the running
# defs. A diagnosis, not a verdict
set -euo pipefail
M=@REPO@/.cache/merge; out=$M/t4-review; base=/var/tmp/bbmerge-0-ms1UghDv
export BOOK="$2" COUNT="$4" NAMES="${5:-}"; log="$out/peak-$1-j$3.log"
cat > "$out/Peak.lean" <<'LEAN'
import Shared.Check
import Shared.Script
open Term
unsafe def peak : IO Unit := do
  let text ← IO.FS.readFile (← Script.env "BOOK")
  let bk ← Runtime.markPersistent (← IO.ofExcept ((Book.parse text).mapError IO.userError))
  let defs := bk.defs.toArray
  let count := (← Script.env "COUNT").toNat!
  let names ← match (← IO.getEnv "NAMES").filter (· != "") with
    | some p => pure (Std.HashSet.ofList (← IO.FS.lines p).toList)
    | none => pure {}
  let order := (List.range defs.size).toArray.qsort fun a b => defs[a]!.priority > defs[b]!.priority
  let chosen : Std.HashSet Nat := Std.HashSet.ofList (if names.isEmpty then (order.toList.take count)
    else order.toList.filter fun i => names.contains defs[i]!.k)
  let plan (i : Nat) := if chosen.contains i then some (defs[i]!.priority, s!"{i} - {defs[i]!.k}") else none
  IO.eprintln s!"chosen {chosen.size} of {defs.size}"
  let fails := (Task.spawn fun _ => Book.checkAll bk plan).get
  for e in fails do IO.println e
  IO.println s!"failed {fails.length}"
#eval peak
LEAN
cd "$base"; : > "$log"
/usr/bin/time -f 'whole %e s peak %M KiB' lake --no-build lean "$out/Peak.lean" -- -j"$3" --tstack=4194304 > "$log.err" 2>&1 &
job=$!
while kill -0 $job 2>/dev/null; do
  p=$(pgrep -n -f "Peak.lean.*tstack" || true)
  [ -n "$p" ] && [ -r /proc/$p/status ] && echo "$(date +%s.%N | cut -c1-14) $(awk '/VmHWM|VmRSS/{printf "%s ",$2}' /proc/$p/status 2>/dev/null) $(grep -aE '^(start|ok|fail) ' "$log.err" | awk '$1=="start"{r[$2]=$4} $1!="start"{delete r[$2]; n++} END{printf "done %d:",n; for(i in r) printf " %s",r[i]}')" >> "$log"
  sleep 0.5
done
wait $job || echo "exit $?"
grep -aE "chosen|failed|whole|rror" "$log.err" | tail -5
echo "peak samples:"; sort -k2,2n "$log" | tail -3 | cut -c1-500
