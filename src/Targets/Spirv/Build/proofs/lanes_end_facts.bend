# The end of a lane, piece by piece, and what the lane knows there
# ================================================================
#
# Group.end of ../../Machine/group.bend and Save.code of ./lanes_lane.bend begin with the same code (Front). After it the one leaves out an entry and keeps six words (Rest), and the other writes the board in between,
# turns the bank and speaks to the others (Tell). So from the run that Saved has, the state after Front is there, and both go on from it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/dry.bend as Dr
import ../../Machine/proofs/first_start.bend as Fi
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/names.bend as Na
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/sizes.bend as Sz
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/width.bend as Wd
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_main.bend as M
import ./lanes_lane.bend as Lane
import ./lanes_links.bend as Ln
import ./lanes_end_step.bend as St

# The pieces
# ----------

def Front() -> Sh.Code:
  G.Seq(G.Wrong(), G.Seq(Lane.Fail.code(), G.Seq(Ma.Machine.save(), Ma.End())))

def Rest() -> Sh.Code:
  G.Seq(G.Skip(), Lane.Kept.code())

def Last() -> Sh.Code:
  Sh.Code.if{G.V(G.Me()), Ma.Put(0, Ma.Sub(Ma.Add(G.Counts(), G.V(G.Me())), G.V(G.Base())), G.M(G.K(G.At.count())), Ma.End()), G.Owner.end(), Ma.End()}

def Tell() -> Sh.Code:
  G.Seq(G.Report(), T.Then(St.Seven(), Last()))

def save.is() -> {Lane.Save.code() == T.Then(Front(), Rest()) : Sh.Code}:
  {==}

def end.is() -> {G.Group.end() == T.Then(Front(), G.When(G.V(G.On()), Tell())) : Sh.Code}:
  {==}

def kept.is() -> {Lane.Kept.code() == St.Six() : Sh.Code}:
  {==}

# first a, then b
def seq(+a: Sh.Code, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers) -> {T.Code(G.Seq(a, b), n, vs, bs) == T.Goes(T.Code(a, n, vs, bs), b, n) : Maybe<&2, Me.St>}:
  {==}

def Two.runs(+m: Maybe<&2, Me.St>, +d: Sh.Code, +n: U32, +y: Me.St) -> Data:
  Sigma<&2, &2, List<&2, U32>, us => Sigma<&2, &2, Mm.Buffers, ds => Gc.And({m == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, {T.Code(d, n, us, ds) == Some{y} : Maybe<&2, Me.St>})>>

def goes.of(+m: Maybe<&2, Me.St>, +d: Sh.Code, +n: U32, +y: Me.St, s: Sigma<List<&2, U32>, us => Sigma<Mm.Buffers, ds => {m == Some{Me.St{us, ds}} : Maybe<&2, Me.St>} & {T.Code(d, n, us, ds) == Some{y} : Maybe<&2, Me.St>}>>) -> Two.runs(m, d, n, y):
  match s:
    case (+us, (+ds, (a, b))):
      (us, (ds, (a, b)))

# a run of two pieces has a state between them
def goes(+m: Maybe<&2, Me.St>, +d: Sh.Code, +n: U32, +y: Me.St, h: {T.Goes(m, d, n) == Some{y} : Maybe<&2, Me.St>}) -> Two.runs(m, d, n, y):
  goes.of(m, d, n, y, Ro.then.split(m, us => ds => T.Code(d, n, us, ds), y, h))

def saved(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +y: Me.St, h: {T.Code(Lane.Save.code(), n, vs, bs) == Some{y} : Maybe<&2, Me.St>}) -> Two.runs(T.Code(Front(), n, vs, bs), Rest(), n, y):
  goes(T.Code(Front(), n, vs, bs), Rest(), n, y, Equal.trans(Maybe<&2, Me.St>, T.Goes(T.Code(Front(), n, vs, bs), Rest(), n), T.Code(Lane.Save.code(), n, vs, bs), Some{y},
    Equal.sym(Maybe<&2, Me.St>, T.Code(T.Then(Front(), Rest()), n, vs, bs), T.Goes(T.Code(Front(), n, vs, bs), Rest(), n), T.then(Front(), Rest(), n, vs, bs, {==})), h))

# after the first piece, the second one
def after(+a: Sh.Code, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +us: List<&2, U32>, +ds: Mm.Buffers, +w: {T.Is.whole(a) == True{} : Bool}, +e: {T.Code(a, n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}) -> {T.Code(T.Then(a, b), n, vs, bs) == T.Code(b, n, us, ds) : Maybe<&2, Me.St>}:
  Equal.trans(Maybe<&2, Me.St>, T.Code(T.Then(a, b), n, vs, bs), T.Goes(T.Code(a, n, vs, bs), b, n), T.Code(b, n, us, ds), T.then(a, b, n, vs, bs, w), Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, b, n), T.Code(a, n, vs, bs), Some{Me.St{us, ds}}, e))

def next(+a: Sh.Code, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +us: List<&2, U32>, +ds: Mm.Buffers, +e: {T.Code(a, n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}) -> {T.Code(G.Seq(a, b), n, vs, bs) == T.Code(b, n, us, ds) : Maybe<&2, Me.St>}:
  Equal.trans(Maybe<&2, Me.St>, T.Code(G.Seq(a, b), n, vs, bs), T.Goes(T.Code(a, n, vs, bs), b, n), T.Code(b, n, us, ds), seq(a, b, n, vs, bs), Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, b, n), T.Code(a, n, vs, bs), Some{Me.St{us, ds}}, e))

# a question whose answer is yes
def yes(+t: Sh.Exp, +a: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +x: U32, +e: {Me.Exp.eval(t, n, vs, bs) == Some{x} : Maybe<&2, U32>}, +h: {U32.is_ne(x, 0) == True{} : Bool}) -> {Me.Code.run(G.When(t, a), n, 0, 0, vs, bs) == Me.Code.run(a, n, 0, 0, vs, bs) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, bs), Some{x}, e) : {Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, 0, 0, vs, bs), Some{Me.St{vs, bs}}), us => ds => Some{Me.St{us, ds}})) == Me.Code.run(a, n, 0, 0, vs, bs) : Maybe<&2, Me.St>}
  %Equal.sym(Bool, U32.is_ne(x, 0), True{}, h) : {Me.St.then(Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(a, n, 0, 0, vs, bs), Some{Me.St{vs, bs}}), us => ds => Some{Me.St{us, ds}}) == Me.Code.run(a, n, 0, 0, vs, bs) : Maybe<&2, Me.St>}
  T.whole(Me.Code.run(a, n, 0, 0, vs, bs))

# The variables that no code changes
# ----------------------------------

def Has(+vs: List<&2, U32>, +i: U32, +x: U32) -> Data:
  Bt.Vars.has(vs, i, x)

# w: how many lanes take part. b: the bank that the lane reads
def Fix(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: List<&2, U32>) -> Data:
  Gc.And(Has(vs, G.Me(), Gr.U(l)), Gc.And(Has(vs, G.Base(), Ln.Start(l, two)), Gc.And(Has(vs, Ma.Two(), Gr.U(two)), Gc.And(Has(vs, G.Rel(), Ar.Real(Ar.Wrd{1n, 0}, Ln.Areas(Ln.Halves(two)))), Gc.And(Has(vs, G.On(), 1), Gc.And(Has(vs, G.Bank(), Me.Bit(b)), Has(vs, G.Vars(), Gr.U(w))))))))

# what an assignment that changes nothing says of its variable
def is.value(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: U32, +ev: {Me.Exp.eval(e, n, vs, bs) == Some{v} : Maybe<&2, U32>}, h: Na.First(i, e, d, n, vs, bs)) -> Gc.And(Has(vs, i, v), Na.Again(d, n, vs, bs)):
  match h:
    case (+x, (a, (b, c))):
      ((%K.some.inj(U32, x, v, Equal.trans(Maybe<&2, U32>, Some{x}, Me.Exp.eval(e, n, vs, bs), Some{v}, Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, bs), Some{x}, a), ev)) : Has(vs, i, _); b), c)

def sets(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: U32, +w: {Na.Row(d, i) == True{} : Bool}, +o: L.Yes(L.Ok(i)), +rm: L.Room(vs), +ev: {Me.Exp.eval(e, n, vs, bs) == Some{v} : Maybe<&2, U32>}, h: Na.Again(Sh.Code.set{i, e, d}, n, vs, bs)) -> Gc.And(Has(vs, i, v), Na.Again(d, n, vs, bs)):
  is.value(i, e, d, n, vs, bs, v, ev, Na.first(i, e, d, n, vs, bs, w, L.there(vs, i, rm, o), h))

# the same when the value does not matter
def any(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, h: Na.First(i, e, d, n, vs, bs)) -> Na.Again(d, n, vs, bs):
  match h:
    case (_, (_, (_, c))):
      c

def D3() -> Sh.Code:
  Ma.Let(G.On(), G.K(1), Ma.End())

def D2() -> Sh.Code:
  Ma.Let(G.Rel(), Ma.Add(G.K(128), Ma.Shl(G.V(Ma.Two()), 5)), D3())

def D1() -> Sh.Code:
  Ma.Let(Ma.Two(), Sh.Exp.at{3, Ma.K(4)}, D2())

def T1() -> Sh.Code:
  Ma.Let(G.Turns(), Sh.Exp.at{0, Ma.K(2)}, D1())

def B1() -> Sh.Code:
  Ma.Let(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), T1())

def fixed.is() -> {Lane.Fixed.code() == Ma.Let(G.Me(), Sh.Exp.lane{}, B1()) : Sh.Code}:
  {==}

def links(+two: Nat) -> {U32.add(128, O.Left(Gr.U(two), 5n)) == Ar.Real(Ar.Wrd{1n, 0}, Ln.Areas(Ln.Halves(two))) : U32}:
  Fi.links(two)

def five(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +e: Sh.Exp, +k: U32, +two: Nat, +h: {Me.Exp.eval(e, n, vs, bs) == Some{Gr.U(two)} : Maybe<&2, U32>}) -> {Me.Exp.eval(Ma.Add(G.K(k), Ma.Shl(e, 5)), n, vs, bs) == Some{U32.add(k, O.Left(Gr.U(two), 5n))} : Maybe<&2, U32>}:
  +x = O.Left(Gr.U(two), 5n)
  Wd.op(Sh.Bin.add{}, G.K(k), Ma.Shl(e, 5), n, vs, bs, k, x, U32.add(k, x), {==}, Wd.op(Sh.Bin.shl{}, e, G.K(5), n, vs, bs, Gr.U(two), 5, x, h, {==}, Wo.shl(Gr.U(two), 5)), {==})

def base(+l: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +h: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) -> {Me.Exp.eval(Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Gr.U(l), vs, bs) == Some{Ln.Start(l, two)} : Maybe<&2, U32>}:
  Wd.op(Sh.Bin.mul{}, Sh.Exp.lane{}, G.Group.pitch(), Gr.U(l), vs, bs, Gr.U(l), P.Size(two), Ln.Start(l, two), {==}, five(Gr.U(l), vs, bs, Sh.Exp.at{3, Ma.K(4)}, 256, two, h),
    Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.mul(Gr.U(l), P.Size(two)), Ln.Start(l, two), P.start(l, two, K.le.trans(l, 64n, 448n, K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), hl), {==}))))

def Four(+two: Nat, +l: Nat, +vs: List<&2, U32>) -> Data:
  Gc.And(Has(vs, G.Me(), Gr.U(l)), Gc.And(Has(vs, G.Base(), Ln.Start(l, two)), Gc.And(Has(vs, Ma.Two(), Gr.U(two)), Gc.And(Has(vs, G.Rel(), Ar.Real(Ar.Wrd{1n, 0}, Ln.Areas(Ln.Halves(two)))), Has(vs, G.On(), 1)))))

def four.on(+l: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +rm: L.Room(vs), +h0: Has(vs, G.Me(), Gr.U(l)), +h1: Has(vs, G.Base(), Ln.Start(l, two)), +h2: Has(vs, Ma.Two(), Gr.U(two)), h: Gc.And(Has(vs, G.Rel(), Ar.Real(Ar.Wrd{1n, 0}, Ln.Areas(Ln.Halves(two)))), Na.Again(D3(), Gr.U(l), vs, bs))) -> Four(two, l, vs):
  match h:
    case (h3, +g):
      (h0, (h1, (h2, (h3, K.p2.fst(Has(vs, G.On(), 1), Na.Again(Ma.End(), Gr.U(l), vs, bs), sets(G.On(), G.K(1), Ma.End(), Gr.U(l), vs, bs, 1, {==}, {==}, rm, {==}, g))))))

def four.rel(+l: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +rm: L.Room(vs), +h0: Has(vs, G.Me(), Gr.U(l)), +h1: Has(vs, G.Base(), Ln.Start(l, two)), h: Gc.And(Has(vs, Ma.Two(), Gr.U(two)), Na.Again(D2(), Gr.U(l), vs, bs))) -> Four(two, l, vs):
  match h:
    case (+h2, +g):
      four.on(l, two, vs, bs, rm, h0, h1, h2, sets(G.Rel(), Ma.Add(G.K(128), Ma.Shl(G.V(Ma.Two()), 5)), D3(), Gr.U(l), vs, bs, Ar.Real(Ar.Wrd{1n, 0}, Ln.Areas(Ln.Halves(two))), {==}, {==}, rm, (%links(two) : {Me.Exp.eval(Ma.Add(G.K(128), Ma.Shl(G.V(Ma.Two()), 5)), Gr.U(l), vs, bs) == Some{_} : Maybe<&2, U32>}; five(Gr.U(l), vs, bs, G.V(Ma.Two()), 128, two, h2)), g))

def four.base(+l: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +rm: L.Room(vs), +h: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +h0: Has(vs, G.Me(), Gr.U(l)), g: Gc.And(Has(vs, G.Base(), Ln.Start(l, two)), Na.Again(T1(), Gr.U(l), vs, bs))) -> Four(two, l, vs):
  match g:
    case (+h1, +g):
      four.rel(l, two, vs, bs, rm, h0, h1, sets(Ma.Two(), Sh.Exp.at{3, Ma.K(4)}, D2(), Gr.U(l), vs, bs, Gr.U(two), {==}, {==}, rm, h, any(G.Turns(), Sh.Exp.at{0, Ma.K(2)}, D1(), Gr.U(l), vs, bs, Na.first(G.Turns(), Sh.Exp.at{0, Ma.K(2)}, D1(), Gr.U(l), vs, bs, {==}, L.there(vs, G.Turns(), rm, {==}), g))))

def four.me(+l: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +rm: L.Room(vs), +hl: Gc.Le(1n+l, 64n), +h: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, g: Gc.And(Has(vs, G.Me(), Gr.U(l)), Na.Again(B1(), Gr.U(l), vs, bs))) -> Four(two, l, vs):
  match g:
    case (+h0, +g):
      four.base(l, two, vs, bs, rm, h, h0, sets(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), T1(), Gr.U(l), vs, bs, Ln.Start(l, two), {==}, {==}, rm, base(l, two, vs, bs, hl, h), g))

def four(+l: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +rm: L.Room(vs), +hl: Gc.Le(1n+l, 64n), +h: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +g: Na.Again(Lane.Fixed.code(), Gr.U(l), vs, bs)) -> Four(two, l, vs):
  four.me(l, two, vs, bs, rm, hl, h, sets(G.Me(), Sh.Exp.lane{}, B1(), Gr.U(l), vs, bs, Gr.U(l), {==}, {==}, rm, {==}, g))
