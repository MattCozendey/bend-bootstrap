cat > .cache/merge/Focus.lean <<'LEAN'
import Shared.Check
import Shared.Script
open Term
unsafe def focus : IO Unit := do
  let text ← IO.FS.readFile (← Script.env "BOOK")
  let bk ← Runtime.markPersistent (← IO.ofExcept ((Book.parse text).mapError IO.userError))
  let defs := bk.defs.toArray
  let names := (← IO.FS.lines (← Script.env "NAMES")).toList
  let chosen : Std.HashSet String := Std.HashSet.ofList names
  let plan (i : Nat) := if chosen.contains defs[i]!.k then
    some (defs[i]!.priority, s!"{i} focus {defs[i]!.k}") else none
  let planned := (List.range defs.size).filter (plan · |>.isSome) |>.length
  IO.println s!"diagnosis {planned} of {defs.size}"
  for name in names do
    if (Book.index bk name).isNone then throw (IO.userError s!"missing {name}")
  let fails := (Task.spawn fun _ => Book.checkAll bk plan).get
  for e in fails do IO.println e
  if !fails.isEmpty then throw (IO.userError s!"{fails.length} failed")
#eval focus
LEAN
baseline=/var/tmp/bbmerge-0-ms1UghDv
test -s .cache/merge/focus-names
head .cache/merge/focus-names
export BOOK="$PWD/.cache/merge/whole.bendtt" NAMES="$PWD/.cache/merge/focus-names"
script="$PWD/.cache/merge/Focus.lean"
find "$baseline/.lake/build/lib/lean" -maxdepth 2 -name '*.so' | grep -E 'bendtt|Shared_Check|Shared_Script' | head
cd "$baseline"
/usr/bin/time -f 'focus %e s %M KiB' lake --no-build lean "$script" -- -j2 --tstack=4194304
