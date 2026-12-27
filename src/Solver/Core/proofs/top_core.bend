import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
import ../store.bend as S
import ../check.bend as Ch
import ../live.bend as L
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check.bend as Cl
import ./live.bend as Ll
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ../../../Theory/proofs/free.bend as Fr
import ./store_keep.bend as Sk
import ./store_grow.bend as Gr
import ./store_rows.bend as Rw

import ./impl.bend as I
import ../laws.bend as La
import ./top_data.bend as Da
import ../../spec.bend as D

# The core between the commands
# =============================

# A book that is being checked
# ----------------------------

# the core of a whole book, after any checks
type Checking<-x: St.Ctx, -c: C.Core> is Data:
  Checking{
    -w: Mg.Rows, m: St.M, us: Ar.Tree<U32>, order: Ar.Tree<U32>, n: Da.NM, count: U32, bad: Bool, room: U32, known: Kn.Known, steps: U32, most: U32, reads: U32,
    e: {c == C.Core{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, True{}, steps, most, reads} : C.Core},
    fx: I.Fixed<x>, ok: St.Ok<x, w, m>, fu: P.Uses<us>,
    ec: {count == U.U(List.length(&2, Bk.Def, St.Ctx.ds(x))) : U32}, nb: {N.fits(32n, List.length(&2, Bk.Def, St.Ctx.ds(x))) == True{} : Bool},
    er: {room == U.U(P.Pow(St.Ctx.d(x))) : U32}}

# the place that the core gives the def at the index i
def Self(count: U32, i: U32) -> U32:
  U32.sub(R.DEFS(), U32.sub(U32.sub(count, 1), i))

type One<-x: St.Ctx, -t: C.Tell, -self: U32> is Data:
  One{b: U32, -c: C.Core, e: {t == C.Tell{b, c} : C.Tell}, ck: Checking<x, c>, q: St.If<I.Is1(b), I.Run<x, self>>}

def mark_eq(m: St.M) -> {C.St.mark(St.st(m)) == (St.st(m), St.World.mark(St.M.w(m))) : S.St & U32}:
  match m:
    case St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}:
      {==}

def World.logged(w: St.World) -> U32:
  match w:
    case St.World{_, _, _, _, _, _, x, _, _, _, _, _}:
      x

def used_eq(m: St.M) -> {C.St.used(St.st(m)) == C.Used{St.st(m), St.M.n(m), St.M.left(m), World.logged(St.M.w(m))} : C.Used}:
  match m:
    case St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}:
      {==}

def limit_is(+room: U32, +mark: U32, +n: Nat, +p: Nat, em: {mark == U.U(n) : U32}, er: {room == U.U(p) : U32}, h: {Nat.is_le(n, p) == True{} : Bool}, hp: {N.fits(32n, p) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(n, U32.to_nat(C.Core.limit(room, mark))), p) == True{} : Bool}:
  %Equal.sym(U32, mark, U.U(n), em) : {Nat.is_le(Nat.add(n, U32.to_nat(C.Core.limit(room, _))), p) == True{} : Bool}
  %Equal.sym(U32, room, U.U(p), er) : {Nat.is_le(Nat.add(n, U32.to_nat(C.Core.limit(_, U.U(n)))), p) == True{} : Bool}
  T.limit_fits(n, p, 8388608, h, hp)

# the steps of a check and the rows that stay fit in the store
def limit_of(-x: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<x, w, m>, hc: Su.Checks(x), hn: {Nat.is_le(1n+St.Nb(St.Ctx.w0(x)), P.Pow(St.Ctx.d(x))) == True{} : Bool}, +room: U32, er: {room == U.U(P.Pow(St.Ctx.d(x))) : U32}) ->
  {Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(C.Core.limit(room, St.World.mark(St.M.w(m))))), P.Pow(St.Ctx.d(x))) == True{} : Bool}:
  match ok:
    case St.Ok{_, _, +d, St.Room{+le, +ed}, _, St.Rows.Held{+u, +eu, _}, _, ro, _, _, _, _, _, St.Based.check{e, _, _, _, _, _, _, _, _, _, _}, _}:
      +M0 = St.Mark(m)
      +roT : {Nat.is_le(Nat.add(Nat.add(St.Nc(u), M0), U32.to_nat(St.M.left(m))), P.Pow(d)) == True{} : Bool} =
        (%hc : {Nat.is_le(Nat.add(St.Next(_, M0, u), U32.to_nat(St.M.left(m))), P.Pow(d)) == True{} : Bool};
         %Equal.sym(Mg.Rows, u, w, eu) : {Nat.is_le(Nat.add(St.Next(St.Ctx.checks(x), M0, _), U32.to_nat(St.M.left(m))), P.Pow(d)) == True{} : Bool}; ro)
      +hM = K.le.trans(M0, Nat.add(St.Nc(u), M0), P.Pow(d), Rw.le_add(St.Nc(u), M0), K.le.trans(Nat.add(St.Nc(u), M0), Nat.add(Nat.add(St.Nc(u), M0), U32.to_nat(St.M.left(m))), P.Pow(d), K.le.add(Nat.add(St.Nc(u), M0), U32.to_nat(St.M.left(m))), roT))
      %ed : {Nat.is_le(Nat.add(M0, U32.to_nat(C.Core.limit(room, St.World.mark(St.M.w(m))))), P.Pow(_)) == True{} : Bool}
      limit_is(room, St.World.mark(St.M.w(m)), M0, P.Pow(d), Equal.sym(U32, U.U(M0), St.World.mark(St.M.w(m)), Gr.back(St.World.mark(St.M.w(m)))),
        (%Equal.sym(Nat, d, St.Ctx.d(x), ed) : {room == U.U(P.Pow(_)) : U32}; er), hM, T.pow_fits(d, le))
    case St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _}:
      I.tt_ff({Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(C.Core.limit(room, St.World.mark(St.M.w(m))))), P.Pow(St.Ctx.d(x))) == True{} : Bool}, St.Ctx.checks(x), hc, e)

# the byte of a def is 63 when no step is left, else its mark
def byte_if(z: Bool, -m: St.M, -b: U32, -Q: Data, ez: {U32.is_zero(St.M.left(m)) == z : Bool}, q: I.Marks<m, b, Q>) -> St.If<I.Is1(Bool.pick(U32, Bool.or(z, False{}), 63, b)), Q>:
  match z q:
    case True{} _:
      St.If.no{{==}}
    case False{} I.Marks.no{e}:
      St.If.no{e}
    case False{} I.Marks.yes{St.May.dead{e}}:
      I.tt_ff(St.If<I.Is1(b), Q>, U32.is_zero(St.M.left(m)), e, ez)
    case False{} I.Marks.yes{St.May.yes{p}}:
      St.If.yes{p}

def one_marked(
  -x: St.Ctx, -r: C.Mark, +order: Ar.Tree<U32>, +n: Da.NM, +count: U32, +bad: Bool, +room: U32, +known: Kn.Known, +steps: U32, +most: U32, +reads: U32, +all: U32, -self: U32,
  fx: I.Fixed<x>, ec: {count == U.U(List.length(&2, Bk.Def, St.Ctx.ds(x))) : U32}, nb: {N.fits(32n, List.length(&2, Bk.Def, St.Ctx.ds(x))) == True{} : Bool},
  er: {room == U.U(P.Pow(St.Ctx.d(x))) : U32}, q: I.Checked<x, r, I.Run<x, self>>
) -> One<x, C.Core.marked(r, Da.na(n), Ar.arr(U32, order), count, bad, room, known, True{}, steps, most, reads, all), self>:
  match q:
    case I.Checked{w, +m, +us, +b, e, ok, fu, q}:
      %Equal.sym(C.Mark, r, C.Mark{St.st(m), Ar.arr(U32, us), b}, e) : One<x, C.Core.marked(_, Da.na(n), Ar.arr(U32, order), count, bad, room, known, True{}, steps, most, reads, all), self>
      %Equal.sym(C.Used, C.St.used(St.st(m)), C.Used{St.st(m), St.M.n(m), St.M.left(m), World.logged(St.M.w(m))}, used_eq(m)) :
        One<x, C.Core.tell(_, b, Da.na(n), Ar.arr(U32, order), count, bad, Ar.arr(U32, us), room, known, True{}, steps, most, reads, all), self>
      One{Bool.pick(U32, Bool.or(U32.is_zero(St.M.left(m)), False{}), 63, b),
        C.Core{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, True{},
          U32.add(steps, U32.sub(all, St.M.left(m))), U32.max(most, St.M.n(m)), U32.add(reads, World.logged(St.M.w(m)))},
        {==},
        Checking{w, m, us, order, n, count, bad, room, known, U32.add(steps, U32.sub(all, St.M.left(m))), U32.max(most, St.M.n(m)), U32.add(reads, World.logged(St.M.w(m))), {==}, fx, ok, fu, ec, nb, er},
        byte_if(U32.is_zero(St.M.left(m)), m, b, I.Run<x, self>, {==}, q)}

# the check of one def, in the core
def one(+x: St.Ctx, -c: C.Core, k: Checking<x, c>, +i: U32) -> One<x, C.Core.one(c, i), Self(U.U(List.length(&2, Bk.Def, St.Ctx.ds(x))), i)>:
  match k:
    case Checking{w, +m, +us, +order, +n, +count, +bad, +room, +known, +steps, +most, +reads, e, I.Fixed{+hc, +hn, +ba, +uc}, +ok, fu, +ec, nb, +er}:
      +j = U32.sub(U32.sub(count, 1), i)
      +mk = St.World.mark(St.M.w(m))
      %Equal.sym(C.Core, c, C.Core{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, True{}, steps, most, reads}, e) : One<x, C.Core.one(_, i), Self(U.U(List.length(&2, Bk.Def, St.Ctx.ds(x))), i)>
      %ec : One<x, C.Core.one.mark(C.St.mark(St.st(m)), Da.na(n), Ar.arr(U32, order), count, bad, Ar.arr(U32, us), room, known, True{}, steps, most, reads, j), Self(_, i)>
      %Equal.sym(S.St & U32, C.St.mark(St.st(m)), (St.st(m), mk), mark_eq(m)) : One<x, C.Core.one.mark(_, Da.na(n), Ar.arr(U32, order), count, bad, Ar.arr(U32, us), room, known, True{}, steps, most, reads, j), Self(count, i)>
      %Equal.sym(Array<U32> & U32, Array.get(U32, Ar.arr(U32, order), j), (Ar.arr(U32, order), P.At(U32, order, j)), P.get_is(U32, order, j)) :
        One<x, C.Core.one.at(_, St.st(m), Da.na(n), count, bad, Ar.arr(U32, us), room, known, True{}, steps, most, reads, j, mk), Self(count, i)>
      one_marked(x, C.Def.check(C.Def.of(St.st(m), P.At(U32, order, j)), Ar.arr(U32, us), Self(count, i), C.Core.limit(room, mk)), order, n, count, bad, room, known, steps, most, reads, C.Core.limit(room, mk), Self(count, i),
        I.Fixed{hc, hn, ba, uc}, ec, nb, er,
        I.def_run(x, w, m, ok, I.Fixed{hc, hn, ba, uc}, us, fu, Self(count, i), P.At(U32, order, j), C.Core.limit(room, mk), limit_of(x, w, m, ok, hc, hn, room, er)))
