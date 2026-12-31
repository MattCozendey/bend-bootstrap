# expands the shared template parameters of the proof files on low
import sys,pathlib
H=pathlib.Path(sys.argv[1]); O=pathlib.Path("WORKTREE/src/Targets/Pair/proofs")
MB="Maybe<&2, T.Bytes()>"
RP=f"~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> {MB}, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome"
RA="~X, ~drive, ~read, ~replay"
for n in sys.argv[2:]:
    t=(H/(n+".txt")).read_text(encoding="utf8")
    for a,b in (("$RP",RP),("$RA",RA),("$MB",MB),("$Ns","List<&2, Nat>"),("$Os","List<&2, Raw.Raw>"),("$RH","Raw.Raw.Host<X>")): t=t.replace(a,b)
    assert "$" not in t,[l for l in t.split("\n") if "$" in l][:3]
    (O/(n+".bend")).write_text(t,encoding="utf8",newline="\n")
