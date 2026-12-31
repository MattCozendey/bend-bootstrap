# expands the shared template parameters of the host in the proof files
import sys,re,pathlib
R="Maybe<&2, R.Reach>"; B="Maybe<&2, T.Bytes()>"
P=[("E","Data"),("X","Data"),("registry","E -> H.Regions()"),("change","E -> H.Change -> Maybe<&2, E>"),
("route",f"E -> Nat -> Nat -> {R}"),("read",f"X -> Nat -> Nat -> {B}"),("local",f"E -> Nat -> Nat -> {B}"),
("start","E -> Nat -> Maybe<&2, X>"),("drive","E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>"),
("publish","E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>"),("ask","E -> T.Bytes() -> H.Response<E>"),
("external","E -> H.Request -> H.Response<E>")]
def params(sig): return ", ".join(sig+n+": "+t for n,t in P)
def args(sig): return ", ".join(sig+n for n,_ in P)
src=pathlib.Path(sys.argv[1]).read_text(encoding="utf8")
O="S." if "/host.txt" not in sys.argv[1].replace("\\","/") else ""
src=src.replace("$OPS","as => i => %sactor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => %sViewed(~X, as, ps), as => i => b => p => l => %sActors.settle(~X, as, i, b, p, l), as => i => %sActors.end(~X, as, i)"%(O,O,O,O))
src=src.replace("$A0",args(""))
src=src.replace("$TP",params("-")).replace("$TA",args("")).replace("$P",params("~")).replace("$A",args("~"))
for l in src.splitlines():
    if "$" in l: print("left",l)
pathlib.Path(sys.argv[2]).write_text(src,encoding="utf8",newline="\n")
