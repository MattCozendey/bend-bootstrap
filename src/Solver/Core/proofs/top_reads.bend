import Base
import ../../../Shared/leaf.bend as Lf
import ../store.bend as S
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ../laws.bend as La
import ./array.bend as Ar
import ./places.bend as P
import ./state.bend as St
import ./top_data.bend as Da
import ./ctx.bend as Ctx

# What the last check read
# ========================
#
# The command R gives back the core as it was: it only reads the log and the defs.

type Same<-log: Lf.Leaf<U32>, -defs: Lf.Leaf<S.Def>, -r: C.Reads> is Data:
  Same{l: Ctx.Name(), e: {r == C.Reads{Ar.arr(U32, log), Ar.arr(S.Def, defs), l} : C.Reads}}

def key(+log: Lf.Leaf<U32>, +defs: Lf.Leaf<S.Def>, +i: U32, +count: U32, +open: Bool, +l: Ctx.Name()) ->
  {C.Reads.key(Array.get(U32, Ar.arr(U32, log), i), Ar.arr(S.Def, defs), count, open, l)
    == C.Reads{Ar.arr(U32, log), Ar.arr(S.Def, defs), C.Bytes.four(C.Read.of(P.At(U32, log, i), P.At(S.Def, defs, U32.shrn(P.At(U32, log, i), 1n)), count, open), l)} : C.Reads}:
  +k = P.At(U32, log, i)
  +x = P.At(S.Def, defs, U32.shrn(k, 1n))
  %Equal.sym(Array<U32> & U32, Array.get(U32, Ar.arr(U32, log), i), (Ar.arr(U32, log), k), P.get_is(U32, log, i)) :
    {C.Reads.key(_, Ar.arr(S.Def, defs), count, open, l) == C.Reads{Ar.arr(U32, log), Ar.arr(S.Def, defs), C.Bytes.four(C.Read.of(k, x, count, open), l)} : C.Reads}
  %Equal.sym(Array<S.Def> & S.Def, Array.get(S.Def, Ar.arr(S.Def, defs), U32.shrn(k, 1n)), (Ar.arr(S.Def, defs), x), P.get_is(S.Def, defs, U32.shrn(k, 1n))) :
    {C.Reads.def(_, Ar.arr(U32, log), k, count, open, l) == C.Reads{Ar.arr(U32, log), Ar.arr(S.Def, defs), C.Bytes.four(C.Read.of(k, x, count, open), l)} : C.Reads}
  {==}

def add(n: Nat, +log: Lf.Leaf<U32>, +defs: Lf.Leaf<S.Def>, +count: U32, +open: Bool, +l: Ctx.Name()) ->
  Same<log, defs, C.Reads.add(n, count, open, C.Reads{Ar.arr(U32, log), Ar.arr(S.Def, defs), l})>:
  match n:
    case 0n:
      Same{l, {==}}
    case 1n+(+p):
      +i = U32.from_nat(p)
      +l2 = C.Bytes.four(C.Read.of(P.At(U32, log, i), P.At(S.Def, defs, U32.shrn(P.At(U32, log, i), 1n)), count, open), l)
      %Equal.sym(C.Reads, C.Reads.key(Array.get(U32, Ar.arr(U32, log), i), Ar.arr(S.Def, defs), count, open, l), C.Reads{Ar.arr(U32, log), Ar.arr(S.Def, defs), l2}, key(log, defs, i, count, open, l)) :
        Same<log, defs, C.Reads.add(p, count, open, _)>
      add(p, log, defs, count, open, l2)

def end(-log: Lf.Leaf<U32>, -defs: Lf.Leaf<S.Def>, -r: C.Reads, h: Same<log, defs, r>,
  -book: Array<S.Head>, -bm: U32, -same: Array<S.Same>, -seen: Array<U32>, -logged: U32, -turn: U32, -mark: U32, -wtop: U32, -wera: U32, -open: Bool,
  -rows: Array<S.Row>, -heads: Array<S.Head>, -mask: U32, -weak: Array<S.Weak>, -n: U32, -g: U32, -new: U32, -left: U32,
  -ns: R.Names, -st: List<&2, U32>, -order: Array<U32>, -count: U32, -bad: Bool,
  -us: Array<U32>, -room: U32, -known: Kn.Known, -whole: Bool, -steps: U32, -most: U32, -reads: U32
) -> {La.Reply.core(C.Core.reads.end(C.St.reads.end(C.World.reads.end(r, book, bm, same, seen, logged, turn, mark, wtop, wera, open), rows, left, heads, mask, weak, n, g, new), ns, st, order, count, bad, us, room, known, whole, steps, most, reads))
    == C.Core{R.Reader{S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, S.World{book, bm, Ar.arr(S.Def, defs), same, seen, Ar.arr(U32, log), logged, turn, mark, wtop, wera, open}}}, ns, st, order, count, bad}, us, room, known, whole, steps, most, reads} : C.Core}:
  match h:
    case Same{l, e}:
      %Equal.sym(C.Reads, r, C.Reads{Ar.arr(U32, log), Ar.arr(S.Def, defs), l}, e) :
        {La.Reply.core(C.Core.reads.end(C.St.reads.end(C.World.reads.end(_, book, bm, same, seen, logged, turn, mark, wtop, wera, open), rows, left, heads, mask, weak, n, g, new), ns, st, order, count, bad, us, room, known, whole, steps, most, reads))
          == C.Core{R.Reader{S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, S.World{book, bm, Ar.arr(S.Def, defs), same, seen, Ar.arr(U32, log), logged, turn, mark, wtop, wera, open}}}, ns, st, order, count, bad}, us, room, known, whole, steps, most, reads} : C.Core}
      {==}

def reads_co(x: Da.CD) -> {La.Reply.core(C.Core.reads(Da.co(x))) == Da.co(x) : C.Core}:
  match x:
    case Da.CD{Da.RD{St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, +defs, same, seen, +log, +logged, turn, mark, +wtop, +wera, +open}}, ns, st, order, +count, bad}, us, room, known, whole, steps, most, reads}:
      end(log, defs, C.Reads.add(U32.to_nat(logged), count, open, C.Reads{Ar.arr(U32, log), Ar.arr(S.Def, defs), Nil{}}), add(U32.to_nat(logged), log, defs, count, open, Nil{}),
        Ar.arr(S.Head, book), bm, Ar.arr(S.Same, same), Ar.arr(U32, seen), logged, turn, mark, wtop, wera, open, Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, left,
        Da.na(ns), st, Ar.arr(U32, order), count, bad, Ar.arr(U32, us), room, known, whole, steps, most, reads)

# the core after the command is the one before it
def reads_same(-c: C.Core, o: Da.CoOf<c>) -> {La.Reply.core(C.Core.reads(c)) == c : C.Core}:
  match o:
    case Da.CoOf{x, e}:
      %Equal.sym(C.Core, c, Da.co(x), e) : {La.Reply.core(C.Core.reads(_)) == _ : C.Core}
      reads_co(x)
