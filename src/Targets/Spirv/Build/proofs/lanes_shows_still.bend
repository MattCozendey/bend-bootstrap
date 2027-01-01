# A lane without room that said so already writes nothing
# =======================================================
#
# Did of ./lanes_shows_asked.bend says what the lane sees when it writes nothing. Here this is said of the buffers: the rest of the pass is the end alone.
#
#   short    LEMMA: without room the lane writes the link full or short, or its questions are answered with no (Zeroes)
#   still    LEMMA: with these answers Due.code of ./lanes_lane_call.bend changes nothing in the buffers

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Nq
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/rows.bend as Ro
import ../../Machine/proofs/slice.bend as Sl
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/top_twice.bend as Tw
import ./lanes_jumps.bend as J
import ./lanes_known_on.bend as Ko
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_quiet.bend as Lq
import ./lanes_on_view.bend as V
import ./lanes_show_code.bend as Sc
import ./lanes_shows_asked.bend as Ak
import ./lanes_shows_due.bend as Du
import ./lanes_shows_word.bend as Wd
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_steps_known.bend as Kn

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

# The answers
# -----------

# on what the lane sees
def Gives(+e: Sh.Exp, +vs: Vs(), +v: Bs(), +q: Bool) -> Data:
  Hp.Ex(U32, x => Gc.And({Me.Exp.eval(e, 0, vs, v) == Some{x} : Mu()}, {U32.is_ne(x, 0) == q : Bool}))

def gives(+e: Sh.Exp, +vs: Vs(), +v: Bs(), +q: Bool, +x: U32, +rm: Le.Room(vs), h: Kn.Ev(Ak.At(vs, v), e, x), eq: {U32.is_ne(x, 0) == q : Bool}) -> Gives(e, vs, v, q):
  (x, (Equal.trans(Mu(), Me.Exp.eval(e, 0, vs, v), Ro.Ev(e, 0, Nil{}, vs, Nil{}, v), Some{x}, Ro.ev(e, 0, Nil{}, vs, Nil{}, v, rm, {==}, Unit{}), h), eq))

def on(+e: Sh.Exp, +n: U32, +vs: Vs(), +v: Bs(), +bs: Bs(), +start: U32, +size: Nat, +q: Bool, +ok: {Sl.Exp.is_local(e) == True{} : Bool}, s: V.Sees(vs, v, bs, start, size), h: Gives(e, vs, v, q)) -> Lq.Answer(e, n, vs, bs, q):
  match s h:
    case Tuple{+f, Tuple{+b, +w}} Tuple{+x, Tuple{+a, +eq}}:
      (x, (Sl.exp(e, n, 0, vs, v, bs, start, size, x, f, ok, b, w, a), eq))

def Three() -> Sh.Exp:
  Ma.Eq(G.M(G.K(G.At.short())), G.K(3))

def None() -> Sh.Exp:
  Ma.Eq(G.M(G.K(G.At.short())), G.K(0))

def Zeroes(+vs: Vs(), +v: Bs()) -> Data:
  Gc.And(Gives(G.Roomy(), vs, v, False{}), Gc.And(Gives(G.V(G.Me()), vs, v, False{}), Gc.And(Gives(Three(), vs, v, False{}), Gives(None(), vs, v, False{}))))

def zeroes(+two: Nat, +vs: Vs(), +v: Bs(), +no: {Ak.Room(two, vs, v) == False{} : Bool}, h: Ak.Seen(two, vs, v), +e1: {U32.is_ne(T.D(vs, G.Me()), 0) == False{} : Bool}, +e3: {U32.is_eq(Ak.Link(two, v, 89), 3) == False{} : Bool}, +e0: {U32.is_eq(Ak.Link(two, v, 89), 0) == False{} : Bool}) -> Zeroes(vs, v):
  match h:
    case Tuple{Tuple{Tuple{+rm, _}, _}, Tuple{Tuple{+em, Tuple{+er, Tuple{+hc, Tuple{+hn, +h3}}}}, Tuple{+hz, +hr}}}:
      +sh = Ak.Link(two, v, G.At.short())
      +c = Ak.At(vs, v)
      (gives(G.Roomy(), vs, v, False{}, Me.Bit(Ak.Room(two, vs, v)), rm, Du.roomy(Ak.Limit(v), 0, Nil{}, vs, Nil{}, v, T.D(vs, G.Me()), Ko.Rel(two), Ak.Link(two, v, G.At.class()), Ak.Link(two, v, G.At.need()), sh, Ak.Part(two, v), Ak.Reg(v, 16), Ak.Reg(v, 18), Ak.Reg(v, 24), Ak.Reg(v, 28), Ak.Reg(v, 32), Ak.Reg(v, 34), Ak.Reg(v, 40), Ak.Reg(v, 50),
        (em, (er, (hc, (hn, h3)))), hz, hr, {==}), Sc.bit.is(Ak.Room(two, vs, v), False{}, no)),
        (gives(G.V(G.Me()), vs, v, False{}, T.D(vs, G.Me()), rm, em, e1),
        (gives(Three(), vs, v, False{}, Me.Bit(U32.is_eq(sh, 3)), rm, Sc.eqs(c, Ko.Rel(two), sh, 3, er, h3), Sc.bit.is(U32.is_eq(sh, 3), False{}, e3)),
          gives(None(), vs, v, False{}, Me.Bit(U32.is_eq(sh, 0)), rm, Sc.eqs(c, Ko.Rel(two), sh, 0, er, h3), Sc.bit.is(U32.is_eq(sh, 0), False{}, e0)))))

# The lane says it, or said it
# ----------------------------

def Does(+two: Nat, +vs: Vs(), +v: Bs()) -> Data:
  Gc.Alt(Zeroes(vs, v), Hp.Ex(Bool, li => Gc.And(J.Runs(Lc.Due.code(), vs, v, vs, Wd.Told(two, Ak.Num(li), 1, v)), Ak.Zero(li, two, v))))

def does(m: Bool, b3: Bool, b0: Bool, +two: Nat, +vs: Vs(), +v: Bs(), +no: {Ak.Room(two, vs, v) == False{} : Bool}, +s: Ak.Seen(two, vs, v), +e1: {U32.is_ne(T.D(vs, G.Me()), 0) == m : Bool}, +e3: {U32.is_eq(Ak.Link(two, v, 89), 3) == b3 : Bool}, +e0: {U32.is_eq(Ak.Link(two, v, 89), 0) == b0 : Bool}, +sh: {Me.Read(v, 0, U32.add(Ko.Rel(two), 89)) == Some{Ak.Link(two, v, 89)} : Mu()},
  h: J.Runs(Lc.Due.code(), vs, v, vs, St.After(Kn.Over(Sc.Shorts(True{}, m, b3, b0, Ko.Rel(two)), Nil{}), v))) -> Does(two, vs, v):
  match m b3 b0:
    case True{} _ _:
      Inr{(False{}, (h, Unit{}))}
    case False{} True{} _:
      Inr{(False{}, (h, Unit{}))}
    case False{} False{} True{}:
      Inr{(True{}, (h, (%Nq.eq.of(Ak.Link(two, v, 89), 0, e0) : S.Link.is(v, two, G.At.short(), _); sh)))}
    case False{} False{} False{}:
      Inl{zeroes(two, vs, v, no, s, e1, e3, e0)}

def short.of(+two: Nat, +vs: Vs(), +v: Bs(), +no: {Ak.Room(two, vs, v) == False{} : Bool}, +h: Ak.Seen(two, vs, v), hg: Du.Asks(Ak.At(vs, v), G.V(G.Goes()), True{}), hd: Du.Asks(Ak.At(vs, v), G.Due(), False{}), hs: Du.Asks(Ak.At(vs, v), G.Soon(), True{}), hb: Du.Asks(Ak.At(vs, v), G.Bare(), False{})) -> Does(two, vs, v):
  match h:
    case ((+f, +pl), (+hl, (+hz, +hr))):
      +sh = Ak.Link(two, v, G.At.short())
      does(U32.is_ne(T.D(vs, G.Me()), 0), U32.is_eq(sh, 3), U32.is_eq(sh, 0), two, vs, v, no, h, {==}, {==}, {==}, Ak.last(Ak.At(vs, v), T.D(vs, G.Me()), Ko.Rel(two), Ak.Link(two, v, G.At.class()), Ak.Link(two, v, G.At.need()), sh, hl),
        Du.short(Ak.Limit(v), U32.is_ne(T.D(vs, G.Me()), 0), U32.is_eq(sh, 3), U32.is_eq(sh, 0), 0, Nil{}, vs, Nil{}, v, T.D(vs, G.Me()), Ko.Rel(two), Ak.Link(two, v, G.At.class()), Ak.Link(two, v, G.At.need()), sh, Ak.Part(two, v), Ak.Reg(v, 16), Ak.Reg(v, 18), Ak.Reg(v, 24), Ak.Reg(v, 28), Ak.Reg(v, 32), Ak.Reg(v, 34), Ak.Reg(v, 40), Ak.Reg(v, 50),
          f, pl, hl, hz, hr, {==}, no, {==}, {==}, {==}, hg, hd, hs, hb))

# LEMMA
def short(+n: U32, +two: Nat, +vs: Vs(), +bs: Bs(), +v: Bs(), +no: {Ak.Room(two, vs, v) == False{} : Bool}, +h: Ak.Seen(two, vs, v), a: Ak.Asks(n, vs, bs)) -> Does(two, vs, v):
  match a:
    case (hg, (hd, (hs, hb))):
      short.of(two, vs, v, no, h, Ak.asks.goes(n, vs, bs, v, hg), Ak.asks.due(n, vs, bs, v, hd), Ak.asks.soon(n, vs, bs, v, hs), Ak.asks.bare(n, vs, bs, v, hb))

# Nothing comes
# -------------

def yes(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +n: U32, +vs: Vs(), +bs: Bs(), e: Lq.Answer(t, n, vs, bs, True{}), +h: Tw.Stays(a, n, vs, bs)) -> Tw.Stays(Sh.Code.if{Tw.X(t), a, b, Ma.End()}, n, vs, bs):
  match e:
    case Tuple{+x, Tuple{+v, +q}}:
      Lv.bind(U32, Me.St, Lv.Eval(Tw.X(t), n, vs, bs), y => Me.St.then(Lv.Arm(U32.is_ne(y, 0), a, b, n, vs, bs), us => ds => Some{Me.St{us, ds}}), x, Some{Me.St{vs, bs}}, v,
        (%Equal.sym(Bool, U32.is_ne(x, 0), True{}, q) : {Me.St.then(Lv.Arm(_, a, b, n, vs, bs), us => ds => Some{Me.St{us, ds}}) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>};
          Lv.then(Lv.Run(a, n, vs, bs), us => ds => Some{Me.St{us, ds}}, vs, bs, Some{Me.St{vs, bs}}, h, {==})))

def no(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +n: U32, +vs: Vs(), +bs: Bs(), e: Lq.Answer(t, n, vs, bs, False{}), +h: Tw.Stays(b, n, vs, bs)) -> Tw.Stays(Sh.Code.if{Tw.X(t), a, b, Ma.End()}, n, vs, bs):
  match e:
    case Tuple{+x, Tuple{+v, +q}}:
      Lv.bind(U32, Me.St, Lv.Eval(Tw.X(t), n, vs, bs), y => Me.St.then(Lv.Arm(U32.is_ne(y, 0), a, b, n, vs, bs), us => ds => Some{Me.St{us, ds}}), x, Some{Me.St{vs, bs}}, v,
        (%Equal.sym(Bool, U32.is_ne(x, 0), False{}, q) : {Me.St.then(Lv.Arm(_, a, b, n, vs, bs), us => ds => Some{Me.St{us, ds}}) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>};
          Lv.then(Lv.Run(b, n, vs, bs), us => ds => Some{Me.St{us, ds}}, vs, bs, Some{Me.St{vs, bs}}, h, {==})))

def X(+c: Sh.Code) -> Sh.Code:
  G.Group.slice(c)

def Full() -> Sh.Code:
  G.Hold(G.K(G.At.full()), G.K(1), Ma.End())

def Two() -> Sh.Code:
  G.When(None(), G.Hold(G.K(G.At.short()), G.K(1), Ma.End()))

def One() -> Sh.Code:
  Sh.Code.if{Three(), Full(), Two(), Ma.End()}

def still.of(+n: U32, +vs: Vs(), +bs: Bs(), a: Ak.Asks(n, vs, bs), er: Lq.Answer(G.Roomy(), n, vs, bs, False{}), em: Lq.Answer(G.V(G.Me()), n, vs, bs, False{}), e3: Lq.Answer(Three(), n, vs, bs, False{}), e0: Lq.Answer(None(), n, vs, bs, False{})) -> Tw.Stays(X(Lc.Due.code()), n, vs, bs):
  match a:
    case (hg, (hd, (hs, hb))):
      +s2 = {no(None(), X(G.Hold(G.K(G.At.short()), G.K(1), Ma.End())), Ma.End(), n, vs, bs, e0, {==}) : Tw.Stays(X(Two()), n, vs, bs)}
      +s1 = {no(Three(), X(Full()), X(Two()), n, vs, bs, e3, s2) : Tw.Stays(X(One()), n, vs, bs)}
      +s0 = {no(G.V(G.Me()), X(Full()), X(One()), n, vs, bs, em, s1) : Tw.Stays(X(G.Short()), n, vs, bs)}
      +r0 = {no(G.Roomy(), X(G.Seq(G.Each(~(i => G.Record(i)), G.Entries(), 0), G.Seq(G.Show(), Ma.Let(G.Ripe(), G.V(G.Ent()), G.Tops())))), X(G.Short()), n, vs, bs, er, s0) : Tw.Stays(X(Du.Room.code()), n, vs, bs)}
      +b0 = {no(G.Bare(), X(G.Pieces.want(G.V(G.KF()))), X(Du.Room.code()), n, vs, bs, hb, r0) : Tw.Stays(X(Du.Bare.code()), n, vs, bs)}
      +c0 = {yes(G.Soon(), X(Du.Bare.code()), Ma.End(), n, vs, bs, hs, b0) : Tw.Stays(X(G.When(G.Soon(), Du.Bare.code())), n, vs, bs)}
      yes(G.V(G.Goes()), X(Sh.Code.if{G.Due(), G.Halt(G.V(G.KF())), G.When(G.Soon(), Du.Bare.code()), Ma.End()}), Ma.End(), n, vs, bs, hg, no(G.Due(), X(G.Halt(G.V(G.KF()))), X(G.When(G.Soon(), Du.Bare.code())), n, vs, bs, hd, c0))

# LEMMA
def still(+n: U32, +vs: Vs(), +v: Bs(), +bs: Bs(), +start: U32, +size: Nat, +s: V.Sees(vs, v, bs, start, size), a: Ak.Asks(n, vs, bs), z: Zeroes(vs, v)) -> Tw.Stays(X(Lc.Due.code()), n, vs, bs):
  match z:
    case Tuple{+r, Tuple{+m, Tuple{+e3, +e0}}}:
      still.of(n, vs, bs, a, on(G.Roomy(), n, vs, v, bs, start, size, False{}, {==}, s, r), on(G.V(G.Me()), n, vs, v, bs, start, size, False{}, {==}, s, m), on(Three(), n, vs, v, bs, start, size, False{}, {==}, s, e3), on(None(), n, vs, v, bs, start, size, False{}, {==}, s, e0))
