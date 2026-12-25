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

import ./impl.bend as I
import ../laws.bend as La
import ../../spec.bend as D

import ./top_core.bend as Co
import ./top_data.bend as Da
import ./top_over.bend as Ov

import ./top_ask.bend as As
import ./top_dead.bend as De

# The core between the commands
# =============================

# the core takes no more of the book, and answers no question about it with a 1
type Shut<-c: C.Core> is Data:
  Shut{r: Da.RD, us: Ar.Tree<U32>, room: U32, known: Kn.Known, steps: U32, most: U32, reads: U32, o: Ov.Over<Da.re(r)>, e: {c == C.Core{Da.re(r), Ar.arr(U32, us), room, known, False{}, steps, most, reads} : C.Core}}

# More of the book
# ----------------

def M.fill(m: St.M, +room: U32) -> St.M:
  match m:
    case St.M{rows, heads, mask, weak, +n, g, new, left, w}:
      St.M{rows, heads, mask, weak, n, g, new, Bool.pick(U32, U32.is_zero(left), 0, U32.sub(room, n)), w}

def fill_eq(m: St.M, +room: U32) -> {C.St.refill(St.st(m), room) == St.st(M.fill(m, room)) : S.St}:
  match m:
    case St.M{rows, heads, mask, weak, n, g, new, left, w}:
      {==}

def fill_dead(m: St.M, -room: U32, d: {U32.is_zero(St.M.left(m)) == True{} : Bool}) -> {U32.is_zero(St.M.left(M.fill(m, room))) == True{} : Bool}:
  match m:
    case St.M{rows, heads, mask, weak, n, g, new, left, w}:
      %Equal.sym(Bool, U32.is_zero(left), True{}, d) : {U32.is_zero(Bool.pick(U32, _, 0, U32.sub(room, n))) == True{} : Bool}
      {==}

def fill_out(-m: St.M, +n: Da.NM, +room: U32, +m2: St.M, o: Ov.Out<m2, n>) -> Ov.Out<M.fill(m2, room), n>:
  match o:
    case Ov.Out.steps{e}:
      Ov.Out.steps{fill_dead(m2, room, e)}
    case Ov.Out.room{e}:
      Ov.Out.room{e}

def fill_over(-r: R.Reader, +room: U32, h: Ov.Over<r>) -> Ov.Over<C.Reader.refill(r, room)>:
  match h:
    case Ov.Over.bad{+m, +n, +st, +order, +count, e}:
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, True{}}, e) : Ov.Over<C.Reader.refill(_, room)>
      Ov.Over.bad{M.fill(m, room), n, st, order, count,
        Equal.cong(S.St, R.Reader, s => R.Reader{s, Da.na(n), st, Ar.arr(U32, order), count, True{}}, C.St.refill(St.st(m), room), St.st(M.fill(m, room)), fill_eq(m, room))}
    case Ov.Over.out{+m, +n, +st, +order, +count, +bad, o, e}:
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, e) : Ov.Over<C.Reader.refill(_, room)>
      Ov.Over.out{M.fill(m, room), n, st, order, count, bad, fill_out(m, n, room, m, o),
        Equal.cong(S.St, R.Reader, s => R.Reader{s, Da.na(n), st, Ar.arr(U32, order), count, bad}, C.St.refill(St.st(m), room), St.st(M.fill(m, room)), fill_eq(m, room))}

# the reply to more of the book has the core that read it
def read_core(r: R.Reader, -us: Array<U32>, -room: U32, -known: Kn.Known) -> {La.Reply.core(C.Core.read(r, us, room, known)) == C.Core{r, us, room, known, False{}, 0, 0, 0} : C.Core}:
  match r:
    case R.Reader{s, ns, st, order, count, bad}:
      {==}

def shut_of(-r: R.Reader, +us: Ar.Tree<U32>, +room: U32, +known: Kn.Known, h: Ov.Over<r>) -> Shut<C.Core{r, Ar.arr(U32, us), room, known, False{}, 0, 0, 0}>:
  match h:
    case Ov.Over.bad{+m, +n, +st, +order, +count, e}:
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, True{}}, e) : Shut<C.Core{_, Ar.arr(U32, us), room, known, False{}, 0, 0, 0}>
      Shut{Da.RD{m, n, st, order, count, True{}}, us, room, known, 0, 0, 0, Ov.Over.bad{m, n, st, order, count, {==}}, {==}}
    case Ov.Over.out{+m, +n, +st, +order, +count, +bad, o, e}:
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, e) : Shut<C.Core{_, Ar.arr(U32, us), room, known, False{}, 0, 0, 0}>
      Shut{Da.RD{m, n, st, order, count, bad}, us, room, known, 0, 0, 0, Ov.Over.out{m, n, st, order, count, bad, o, {==}}, {==}}

def shut_text(-c: C.Core, h: Shut<c>, +bs: List<&2, Word(8n)>) -> Shut<La.Reply.core(C.Core.text(c, bs))>:
  match h:
    case Shut{+r, +us, +room, +known, steps, most, reads, o, e}:
      %Equal.sym(C.Core, c, C.Core{Da.re(r), Ar.arr(U32, us), room, known, False{}, steps, most, reads}, e) : Shut<La.Reply.core(C.Core.text(_, bs))>
      +o2 = Ov.bytes(bs, C.Reader.refill(Da.re(r), room), fill_over(Da.re(r), room, o))
      %Equal.sym(C.Core, La.Reply.core(C.Core.read(R.Reader.bytes(bs, C.Reader.refill(Da.re(r), room)), Ar.arr(U32, us), room, known)),
          C.Core{R.Reader.bytes(bs, C.Reader.refill(Da.re(r), room)), Ar.arr(U32, us), room, known, False{}, 0, 0, 0},
          read_core(R.Reader.bytes(bs, C.Reader.refill(Da.re(r), room)), Ar.arr(U32, us), room, known)) : Shut<_>
      shut_of(R.Reader.bytes(bs, C.Reader.refill(Da.re(r), room)), us, room, known, o2)
