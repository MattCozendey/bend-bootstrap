# state_cases.sh: three questions about the state of many lanes, answered by runs from the first dispatch on, with small nurseries, small epochs and lanes that are often away.
# c4 counts, 100000 each in the stops, the dispatches in which the first lane knows a result that one of the two banks lacks: the lane that said it is away.
# c5 fills the words of a value and of a place to go on with nonsense when a record is made: who takes a value that nobody gave ends wrong. c8 shows 2 bits of the epoch on a board, c1 one bit
W='/^def Wait.shader/{n;N;N;N;s/.*/  Group.shader()/}'; S1='/^def Nursery() /{n;s/262144/4096/}'; S2='/^def Helper.nursery() /{n;s/32768/1024/}'; export TUNE='s/Rt.Layout{1024, 262144,/Rt.Layout{1024, 4096,/'
C4='s/Seq(Each(~(i => Heard(i)), Entries(), 0), Seq(Sh.Code.if{V(Me()),/Seq(Seq(When(Ma.Eq(V(Me()), K(0)), Each(~(i => When(Ma.And(Ma.Lt(K(i), V(Fc())), Ma.And(Ma.And(Ma.Shr(M(K(At.ready())), i), K(1)), Ma.Ne(Entry.rec(K(i)), K(0)))), When(Ma.Ne(Rec(Entry.rec(K(i)), K(2)), Rec(Entry.rec(K(i)), K(3))), Bump(Host.stops(), K(100000), Ma.End())))), Entries(), 0)), Each(~(i => Heard(i)), Entries(), 0)), Seq(Sh.Code.if{V(Me()),/'
C5='/^def Record.flags/,/^$/s/  Rec.put(a, K(2), K(0),\(.*\)$/  Rec.put(a, K(4), K(305419896), Rec.put(a, K(5), K(305419896), Rec.put(a, K(8), K(305419896), Rec.put(a, K(2), K(0),\1)))/'
bits() { echo "s/Ma.And(M(K(At.epoch())), K(65535))/Ma.And(M(K(At.epoch())), K($1))/g;s/Ma.Shl(M(K(At.epoch())), 16)/Ma.Shl(Ma.And(M(K(At.epoch())), K($1)), 16)/"; }
v() { timeout 118 bash handover/stop/variant.sh "$1" "$W" "$S1" "$S2" "$2" 2>&1 | tail -3; }
[ "$1" = a ] && { v c4 "$C4" & v c5 "$C5" & wait; }
[ "$1" = b ] && { v c8 "$(bits 3)" & v c1 "$(bits 1)" & wait; }
