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
    case Shut{Da.RD{+m, +n, +st, +order, +count, +bad}, +us, +room, +known, steps, most, reads, o, e}:
      +r : Da.RD = Da.RD{m, n, st, order, count, bad}
      %Equal.sym(C.Core, c, C.Core{Da.re(r), Ar.arr(U32, us), room, known, False{}, steps, most, reads}, e) : Shut<La.Reply.core(C.Core.text(_, bs))>
      +o2 = Ov.bytes(bs, C.Reader.refill(Da.re(r), room), fill_over(Da.re(r), room, o))
      %Equal.sym(C.Core, La.Reply.core(C.Core.read(R.Reader.bytes(bs, C.Reader.refill(Da.re(r), room)), Ar.arr(U32, us), room, known)),
          C.Core{R.Reader.bytes(bs, C.Reader.refill(Da.re(r), room)), Ar.arr(U32, us), room, known, False{}, 0, 0, 0},
          read_core(R.Reader.bytes(bs, C.Reader.refill(Da.re(r), room)), Ar.arr(U32, us), room, known)) : Shut<_>
      shut_of(R.Reader.bytes(bs, C.Reader.refill(Da.re(r), room)), us, room, known, o2)

# a book that was checked takes no more
def any_text(-bad: Bool, -c: C.Core, k: As.Any<True{}, bad, c>, -bs: List<&2, Word(8n)>) -> Shut<La.Reply.core(C.Core.text(c, bs))>:
  match k:
    case As.Any{+m, +n, st, +order, +count, +us, +room, +known, steps, most, reads, e}:
      %Equal.sym(C.Core, c, C.Core{R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, True{}, steps, most, reads}, e) : Shut<La.Reply.core(C.Core.text(_, bs))>
      Shut{Da.RD{m, n, Nil{}, order, count, True{}}, us, room, known, 0, 0, 0, Ov.Over.bad{m, n, Nil{}, order, count, {==}}, {==}}

type Unbad<-c: C.Core> is Data:
  Unbad{bad: Bool, k: As.Any<True{}, bad, c>}

def good_any(-x: St.Ctx, -c: C.Core, k: Co.Checking<x, c>) -> Unbad<c>:
  match k:
    case Co.Checking{w, m, us, order, n, count, +bad, room, known, steps, most, reads, e, fx, ok, fu, ec, nb, er}:
      Unbad{bad, As.Any{m, n, Nil{}, order, count, us, room, known, steps, most, reads, e}}

# a book that is being checked takes no more
def unbad_text(-c: C.Core, k: Unbad<c>, -bs: List<&2, Word(8n)>) -> Shut<La.Reply.core(C.Core.text(c, bs))>:
  match k:
    case Unbad{bad, k}:
      any_text(bad, c, k, bs)

def good_text(-x: St.Ctx, -c: C.Core, k: Co.Checking<x, c>, -bs: List<&2, Word(8n)>) -> Shut<La.Reply.core(C.Core.text(c, bs))>:
  unbad_text(c, good_any(x, c, k), bs)

def dull_shut(-c: C.Core, k: As.Any<False{}, True{}, c>) -> Shut<c>:
  match k:
    case As.Any{+m, +n, +st, +order, +count, us, room, known, steps, most, reads, e}:
      Shut{Da.RD{m, n, st, order, count, True{}}, us, room, known, steps, most, reads, Ov.Over.bad{m, n, st, order, count, {==}}, e}

# A question
# ----------

def and_f(a: Bool) -> {Bool.and(a, False{}) == False{} : Bool}:
  K.and.f(a)

# the core that a question makes of a book that is not whole
def fit_eq(n: Da.NM) -> {C.Names.fit(Da.na(n)) == (Da.na(n), Bool.not(U32.is_zero(Ov.NM.room(n)))) : R.Names & Bool}:
  match n:
    case Da.NM{rows, heads, mask, count, room, dense, used, most}:
      {==}

def left_eq(m: St.M) -> {S.St.left(St.st(m)) == (St.st(m), St.M.left(m)) : S.St & U32}:
  match m:
    case St.M{rows, heads, mask, weak, n, g, new, left, w}:
      {==}

# whether the book is whole
def Whole(bad: Bool, m: St.M, n: Da.NM, st: List<&2, U32>) -> Bool:
  Bool.and(Bool.and(Bool.not(bad), Bool.not(U32.is_zero(Ov.NM.room(n)))), Bool.and(Bool.not(U32.is_zero(St.M.left(m))), C.Stack.is_whole(st)))

def Frozen(+m: St.M, +n: Da.NM, st: List<&2, U32>, order: Ar.Tree<U32>, count: U32, bad: Bool, us: Ar.Tree<U32>, room: U32, +known: Kn.Known) -> C.Core:
  C.Core{R.Reader{C.St.freeze(C.St.known(St.st(m), known)), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Ar.arr(U32, us), room, known, Whole(bad, m, n, st), 0, 0, 0}

def freeze_eq(+m: St.M, +n: Da.NM, -st: List<&2, U32>, -order: Ar.Tree<U32>, -count: U32, -bad: Bool, -us: Ar.Tree<U32>, -room: U32, -known: Kn.Known, -steps: U32, -most: U32, -reads: U32) ->
  {C.Core.freeze(C.Core{R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, False{}, steps, most, reads}) == Frozen(m, n, st, order, count, bad, us, room, known) : C.Core}:
  %Equal.sym(S.St & U32, S.St.left(St.st(m)), (St.st(m), St.M.left(m)), left_eq(m)) : {C.Core.frozen(_, C.Names.fit(Da.na(n)), st, Ar.arr(U32, order), count, bad, Ar.arr(U32, us), room, known) == Frozen(m, n, st, order, count, bad, us, room, known) : C.Core}
  %Equal.sym(R.Names & Bool, C.Names.fit(Da.na(n)), (Da.na(n), Bool.not(U32.is_zero(Ov.NM.room(n)))), fit_eq(n)) : {C.Core.frozen((St.st(m), St.M.left(m)), _, st, Ar.arr(U32, order), count, bad, Ar.arr(U32, us), room, known) == Frozen(m, n, st, order, count, bad, us, room, known) : C.Core}
  {==}

# whatever the store is, the core has it
def frozen_any(-s: S.St, h: Da.StOf<s>, +n: Da.NM, +order: Ar.Tree<U32>, +count: U32, +us: Ar.Tree<U32>, +room: U32, +known: Kn.Known, -w: Bool) ->
  As.Any<w, True{}, C.Core{R.Reader{s, Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Ar.arr(U32, us), room, known, w, 0, 0, 0}>:
  match h:
    case Da.StOf{+m, e}:
      %Equal.sym(S.St, s, St.st(m), e) : As.Any<w, True{}, C.Core{R.Reader{_, Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Ar.arr(U32, us), room, known, w, 0, 0, 0}>
      As.Any{m, n, Nil{}, order, count, us, room, known, 0, 0, 0, {==}}

def any_frozen(+m: St.M, +n: Da.NM, -st: List<&2, U32>, +order: Ar.Tree<U32>, +count: U32, -bad: Bool, +us: Ar.Tree<U32>, +room: U32, +known: Kn.Known, -w: Bool, ew: {Whole(bad, m, n, st) == w : Bool}) ->
  As.Any<w, True{}, Frozen(m, n, st, order, count, bad, us, room, known)>:
  %Equal.sym(Bool, Whole(bad, m, n, st), w, ew) :
    As.Any<w, True{}, C.Core{R.Reader{C.St.freeze(C.St.known(St.st(m), known)), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Ar.arr(U32, us), room, known, _, 0, 0, 0}>
  frozen_any(C.St.freeze(C.St.known(St.st(m), known)), Da.st_of(C.St.freeze(C.St.known(St.st(m), known))), n, order, count, us, room, known, w)

def out_whole(+m: St.M, +n: Da.NM, +bad: Bool, -st: List<&2, U32>, o: Ov.Out<m, n>) -> {Whole(bad, m, n, st) == False{} : Bool}:
  match o:
    case Ov.Out.steps{e}:
      %Equal.sym(Bool, U32.is_zero(St.M.left(m)), True{}, e) : {Bool.and(Bool.and(Bool.not(bad), Bool.not(U32.is_zero(Ov.NM.room(n)))), Bool.and(Bool.not(_), C.Stack.is_whole(st))) == False{} : Bool}
      and_f(Bool.and(Bool.not(bad), Bool.not(U32.is_zero(Ov.NM.room(n)))))
    case Ov.Out.room{e}:
      %Equal.sym(Bool, U32.is_zero(Ov.NM.room(n)), True{}, e) : {Bool.and(Bool.and(Bool.not(bad), Bool.not(_)), Bool.and(Bool.not(U32.is_zero(St.M.left(m))), C.Stack.is_whole(st))) == False{} : Bool}
      %Equal.sym(Bool, Bool.and(Bool.not(bad), False{}), False{}, K.and.f(Bool.not(bad))) : {Bool.and(_, Bool.and(Bool.not(U32.is_zero(St.M.left(m))), C.Stack.is_whole(st))) == False{} : Bool}
      {==}

def over_freeze(-r: R.Reader, h: Ov.Over<r>, +us: Ar.Tree<U32>, +room: U32, +known: Kn.Known, -steps: U32, -most: U32, -reads: U32) -> As.Any<False{}, True{}, C.Core.freeze(C.Core{r, Ar.arr(U32, us), room, known, False{}, steps, most, reads})>:
  match h:
    case Ov.Over.bad{+m, +n, +st, +order, +count, e}:
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, True{}}, e) : As.Any<False{}, True{}, C.Core.freeze(C.Core{_, Ar.arr(U32, us), room, known, False{}, steps, most, reads})>
      %Equal.sym(C.Core, C.Core.freeze(C.Core{R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, True{}}, Ar.arr(U32, us), room, known, False{}, steps, most, reads}),
          Frozen(m, n, st, order, count, True{}, us, room, known), freeze_eq(m, n, st, order, count, True{}, us, room, known, steps, most, reads)) : As.Any<False{}, True{}, _>
      any_frozen(m, n, st, order, count, True{}, us, room, known, False{}, {==})
    case Ov.Over.out{+m, +n, +st, +order, +count, +bad, o, e}:
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, e) : As.Any<False{}, True{}, C.Core.freeze(C.Core{_, Ar.arr(U32, us), room, known, False{}, steps, most, reads})>
      %Equal.sym(C.Core, C.Core.freeze(C.Core{R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, False{}, steps, most, reads}),
          Frozen(m, n, st, order, count, bad, us, room, known), freeze_eq(m, n, st, order, count, bad, us, room, known, steps, most, reads)) : As.Any<False{}, True{}, _>
      any_frozen(m, n, st, order, count, bad, us, room, known, False{}, out_whole(m, n, bad, st, o))

def shut_freeze(-c: C.Core, h: Shut<c>) -> As.Any<False{}, True{}, C.Core.freeze(c)>:
  match h:
    case Shut{+r, +us, +room, +known, steps, most, reads, o, e}:
      %Equal.sym(C.Core, c, C.Core{Da.re(r), Ar.arr(U32, us), room, known, False{}, steps, most, reads}, e) : As.Any<False{}, True{}, C.Core.freeze(_)>
      over_freeze(Da.re(r), o, us, room, known, steps, most, reads)

# a book that is whole stays as it is, with new counts
def any_freeze(-bad: Bool, -c: C.Core, k: As.Any<True{}, bad, c>) -> As.Any<True{}, bad, C.Core.freeze(c)>:
  match k:
    case As.Any{+m, +n, +st, +order, +count, +us, +room, +known, steps, most, reads, e}:
      %Equal.sym(C.Core, c, C.Core{R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, True{}, steps, most, reads}, e) : As.Any<True{}, bad, C.Core.freeze(_)>
      As.Any{m, n, st, order, count, us, room, known, 0, 0, 0, {==}}

def good_freeze(-x: St.Ctx, -c: C.Core, k: Co.Checking<x, c>) -> Co.Checking<x, C.Core.freeze(c)>:
  match k:
    case Co.Checking{w, m, us, order, n, count, bad, room, known, steps, most, reads, e, fx, ok, fu, ec, nb, er}:
      %Equal.sym(C.Core, c, C.Core{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, True{}, steps, most, reads}, e) : Co.Checking<x, C.Core.freeze(_)>
      Co.Checking{w, m, us, order, n, count, bad, room, known, 0, 0, 0, {==}, fx, ok, fu, ec, nb, er}

def dull_freeze(-c: C.Core, k: As.Any<False{}, True{}, c>) -> As.Any<False{}, True{}, C.Core.freeze(c)>:
  shut_freeze(c, dull_shut(c, k))

def ask_freeze(-bs: List<&2, Word(8n)>, -c: C.Core, k: As.Asking<bs, c>) -> As.Asking<bs, C.Core.freeze(c)>:
  match k:
    case As.Asking.dull{k}:
      As.Asking.dull{dull_freeze(c, k)}
    case As.Asking.idle{bad, k, e}:
      As.Asking.idle{bad, any_freeze(bad, c, k), e}
    case As.Asking.good{+x, er, k}:
      As.Asking.good{x, er, good_freeze(x, c, k)}

# the core that a session begins with
def shut_first() -> Shut<C.Core.first()>:
  +z : Ar.Tree<U32> = Ar.Leaf{0}
  +h : Ar.Tree<S.Head> = Ar.Leaf{S.Head{0, 0}}
  +m : St.M = St.M{Ar.Leaf{S.Row{0, 0, 0, 0, 0}}, h, 0, Ar.Leaf{S.Weak{0, 0, 0}}, 1, 1, 0, 0,
    St.World{h, 0, Ar.Leaf{S.Def{0, 0, 0, 0}}, Ar.Leaf{S.Same{0, 0, 0, 0}}, z, z, 0, 0, 0, wtop, wera, False{}}}
  +n : Da.NM = Da.NM{Ar.Leaf{R.Letter{0, 0, 0}}, z, 0, 0, 0, z, 0, 0}
  Shut{Da.RD{m, n, Nil{}, z, 0, True{}}, z, 0, Kn.Known{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, 0, 0, 0, Ov.Over.bad{m, n, Nil{}, z, 0, {==}}, {==}}
