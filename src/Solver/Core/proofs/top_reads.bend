import Base
import ../store.bend as S
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ../laws.bend as La
import ./array.bend as Ar
import ./places.bend as P
import ./state.bend as St
import ./top_data.bend as Da

# What the last check read
# ========================
#
# The command R gives back the core as it was: it only reads the log and the defs.

type Same<-log: Ar.Tree<U32>, -defs: Ar.Tree<S.Def>, -r: C.Reads> is Data:
  Same{l: List<&2, Word(8n)>, e: {r == C.Reads{Ar.arr(U32, log), Ar.arr(S.Def, defs), l} : C.Reads}}

def add(n: Nat, +log: Ar.Tree<U32>, +defs: Ar.Tree<S.Def>, +count: U32, +open: Bool, +l: List<&2, Word(8n)>) ->
  Same<log, defs, C.Reads.add(n, count, open, C.Reads{Ar.arr(U32, log), Ar.arr(S.Def, defs), l})>:
  match n:
    case 0n:
      Same{l, {==}}
    case 1n+(+p):
      -t2 = Ar.arr(U32, log)
      -t1 = Ar.arr(S.Def, defs)
      +i = U32.from_nat(p)
      +l2 = C.Bytes.four(C.Read.of(P.At(U32, log, i), P.At(S.Def, defs, U32.shrn(P.At(U32, log, i), 1n)), count, open), l)
      %Equal.sym(C.Reads, C.Reads.key(Array.get(U32, t2, i), t1, count, open, l), C.Reads{t2, t1, l2}, (+k = P.At(U32, log, i); +x = P.At(S.Def, defs, U32.shrn(k, 1n)); -t3: C.Reads = C.Reads{t2, t1, C.Bytes.four(C.Read.of(k, x, count, open), l)}; %Equal.sym(Array<U32> & U32, Array.get(U32, t2, i), (t2, k), P.get_is(U32, log, i)) : {C.Reads.key(_, t1, count, open, l) == t3 : C.Reads}; %Equal.sym(Array<S.Def> & S.Def, Array.get(S.Def, t1, U32.shrn(k, 1n)), (t1, x), P.get_is(S.Def, defs, U32.shrn(k, 1n))) : {C.Reads.def(_, t2, k, count, open, l) == t3 : C.Reads}; {==})) :
        Same<log, defs, C.Reads.add(p, count, open, _)>
      add(p, log, defs, count, open, l2)

def reads_co(x: Da.CD) -> {La.Reply.core(C.Core.reads(Da.co(x))) == Da.co(x) : C.Core}:
  match x:
    case Da.CD{Da.RD{St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, +defs, same, seen, +log, +logged, turn, mark, +wtop, +wera, +open}}, ns, st, order, +count, bad}, us, room, known, whole, steps, most, reads}:
      -t2 = C.Reads.add(U32.to_nat(logged), count, open, C.Reads{Ar.arr(U32, log), Ar.arr(S.Def, defs), Nil{}})
      -t1: C.Core = C.Core{R.Reader{S.St{Ar.arr(S.Row, rows), left, S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, S.World{Ar.arr(S.Head, book), bm, Ar.arr(S.Def, defs), Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, wtop, wera, open}}}, Da.na(ns), st, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, whole, steps, most, reads}
      {\{Same: l => e => (%Equal.sym(C.Reads, t2, C.Reads{Ar.arr(U32, log), Ar.arr(S.Def, defs), l}, e) : {La.Reply.core(C.Core.reads.end(C.St.reads.end(C.World.reads.end(_, Ar.arr(S.Head, book), bm, Ar.arr(S.Same, same), Ar.arr(U32, seen), logged, turn, mark, wtop, wera, open), Ar.arr(S.Row, rows), left, Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new), Da.na(ns), st, Ar.arr(U32, order), count, bad, Ar.arr(U32, us), room, known, whole, steps, most, reads)) == t1 : C.Core}; {==}); \{}} : @h2: Same<log, defs, t2> -> {La.Reply.core(C.Core.reads.end(C.St.reads.end(C.World.reads.end(t2, Ar.arr(S.Head, book), bm, Ar.arr(S.Same, same), Ar.arr(U32, seen), logged, turn, mark, wtop, wera, open), Ar.arr(S.Row, rows), left, Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new), Da.na(ns), st, Ar.arr(U32, order), count, bad, Ar.arr(U32, us), room, known, whole, steps, most, reads)) == t1 : C.Core}}(add(U32.to_nat(logged), log, defs, count, open, Nil{}))

# the core after the command is the one before it
def reads_same(-c: C.Core, o: Da.CoOf<c>) -> {La.Reply.core(C.Core.reads(c)) == c : C.Core}:
  match o:
    case Da.CoOf{x, e}:
      %Equal.sym(C.Core, c, Da.co(x), e) : {La.Reply.core(C.Core.reads(_)) == _ : C.Core}
      reads_co(x)
