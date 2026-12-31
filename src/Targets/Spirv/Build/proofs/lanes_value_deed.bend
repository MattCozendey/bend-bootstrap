# What the kinds pops and joins say of the turn
# =============================================
#
# From the answers of ./lanes_kinds.bend: the instruction is the return (goto_one), its value goes to the frame that the lane watches, the first word of this frame is the function that the return goes to, it is not the bottom frame
# and not the first word of a collection. x: the lane after the head of its turn (L.Fetch.code). FACT value.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../../shared/word.bend as Wo
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/names.bend as Nm
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_lane.bend as L
import ./lanes_kinds.bend as Kd
import ./lanes_turn_last.bend as Tl
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_state.bend as S

def D(+x: Me.St, +i: U32) -> U32:
  Tl.D(x, i)

# An answer yes
# -------------

def On(+e: Sh.Exp, +n: U32, +x: Me.St) -> Maybe<&2, U32>:
  Me.Exp.eval(Ma.Lane.exp(~(b => i => G.Group.index(b, i)), e), n, C.St.vs(x), C.St.bs(x))

def asked.if(m: Maybe<&2, U32>, +vs: List<&2, U32>, +bs: Mm.Buffers, +r: Le.Yes(Maybe.is_some(&2, U32, Me.At(U32, vs, G.T(), 0))), h: {U32.is_ne(L.Asked(Maybe.bind(&2, U32, Me.St, m, z => Some{Me.St{Me.With(U32, vs, G.T(), 0, z), bs}})), 0) == True{} : Bool}) ->
  Hp.Ex(U32, a => Gc.And({m == Some{a} : Maybe<&2, U32>}, {U32.is_ne(a, 0) == True{} : Bool})):
  match m h:
    case None{} h:
      K.ff(Hp.Ex(U32, a => Gc.And({None{} == Some{a} : Maybe<&2, U32>}, {U32.is_ne(a, 0) == True{} : Bool})), h)
    case Some{+a} h:
      (a, ({==}, (%Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Me.At(U32, Me.With(U32, vs, G.T(), 0, a), G.T(), 0), Some{a}, Le.with.same(vs, G.T(), 0, a, r)) : {U32.is_ne(_, 0) == True{} : Bool}; h)))

# LEMMA: then the question has a value, and it is not 0
def yes(+e: Sh.Exp, +n: U32, x: Me.St, +l: Tl.Long(x), h: {L.Is(e, n, x) == True{} : Bool}) -> Hp.Ex(U32, a => Gc.And({On(e, n, x) == Some{a} : Maybe<&2, U32>}, {U32.is_ne(a, 0) == True{} : Bool})):
  match x l h:
    case Me.St{+vs, +bs} +l0 h0:
      asked.if(Me.Exp.eval(Ma.Lane.exp(~(b => i => G.Group.index(b, i)), e), n, vs, bs), vs, bs, Le.there(vs, G.T(), T.room(vs, l0), {==}), h0)

# The variables that the head found, and the mark leaves
# ------------------------------------------------------

def Op(+o: Ma.Op, +n: U32, +x: Me.St) -> Me.St:
  Kd.Op(o, n, x)

def len.op(+o: Ma.Op, +n: U32, +x: Me.St, +l: Tl.Long(x)) -> Tl.Long(Op(o, n, x)):
  Tl.len(G.Group.op(o), n, x, l)

def len.keys(+n: U32, +x: Me.St, +l: Tl.Long(x)) -> Tl.Long(Kd.Keys(n, x)):
  Tl.len(L.Keys.code(), n, x, l)

# a variable that c never sets
def stay(+c: Sh.Code, +n: U32, +x: Me.St, +i: U32, +w: {Nm.Never(c, i) == True{} : Bool}) -> {D(L.From(L.Does(c, n, x), x), i) == D(x, i) : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Me.At(U32, C.St.vs(L.From(L.Does(c, n, x), x)), i, 0), Me.At(U32, C.St.vs(x), i, 0), Tl.keeps(c, n, x, i, w))

def ne.bit(b: Bool) -> {U32.is_ne(Me.Bit(b), 0) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a question whose value is the bit c has the answer c
def bit(+e: Sh.Exp, +n: U32, +x: Me.St, +c: Bool, +l: Tl.Long(x), +v: {On(e, n, x) == Some{Me.Bit(c)} : Maybe<&2, U32>}) -> {L.Is(e, n, x) == c : Bool}:
  %Equal.sym(U32, L.Ask(e, n, x), Me.Bit(c), Tl.ask.is(e, n, x, Me.Bit(c), l, v)) : {U32.is_ne(_, 0) == c : Bool}
  ne.bit(c)

# whether the value of a variable is the number k
def is.eq(+i: U32, +k: U32, +n: U32, +x: Me.St, +l: Tl.Long(x), +ok: Le.Yes(Le.Ok(i)), +b: Bool, +h: {L.Is(Ma.Eq(G.V(i), G.K(k)), n, x) == b : Bool}) -> {U32.is_eq(D(x, i), k) == b : Bool}:
  +c = U32.is_eq(D(x, i), k)
  Equal.trans(Bool, c, L.Is(Ma.Eq(G.V(i), G.K(k)), n, x), b, Equal.sym(Bool, L.Is(Ma.Eq(G.V(i), G.K(k)), n, x), c, bit(Ma.Eq(G.V(i), G.K(k)), n, x, c, l, Tl.eq.val(G.V(i), k, n, x, D(x, i), Tl.has(x, i, l, ok)))), h)

# The instruction is the return
# -----------------------------

def both(+a: Bool, +b: Bool, h: {(a && b) == True{} : Bool}) -> Gc.And({a == True{} : Bool}, {b == True{} : Bool}):
  Tl.both(a, b, h)

# the keys do not change the instruction, nor does the mark
def code(+o: Ma.Op, +n: U32, +x: Me.St, +l: Tl.Long(x), +w: {Nm.Never(G.Group.op(o), Ma.Code()) == True{} : Bool}, h: {L.Is(G.Op.is(Ma.Op.goto_one{}), n, Kd.Keys(n, Op(o, n, x))) == True{} : Bool}) -> {D(x, Ma.Code()) == J.Goto() : U32}:
  +y = Op(o, n, x)
  +k = Kd.Keys(n, y)
  Equal.trans(U32, D(x, Ma.Code()), D(k, Ma.Code()), J.Goto(), Equal.sym(U32, D(k, Ma.Code()), D(x, Ma.Code()), Equal.trans(U32, D(k, Ma.Code()), D(y, Ma.Code()), D(x, Ma.Code()), stay(L.Keys.code(), n, y, Ma.Code(), {==}), stay(G.Group.op(o), n, x, Ma.Code(), w))),
    Q.eq.of(D(k, Ma.Code()), J.Goto(), is.eq(Ma.Code(), J.Goto(), n, k, len.keys(n, y, len.op(o, n, x, l)), {==}, True{}, h)))

def clash(-A: Data, +o: Ma.Op, +n: U32, +x: Me.St, +l: Tl.Long(x), +far: {U32.is_eq(U32.and(J.Goto(), 127), Ma.Op.number(o)) == False{} : Bool}, h: {L.Is(L.Op.exp(o), n, x) == True{} : Bool}, e: {D(x, Ma.Code()) == J.Goto() : U32}) -> A:
  K.ff(A, (%far : {_ == True{} : Bool}; %e : {U32.is_eq(U32.and(_, 127), Ma.Op.number(o)) == True{} : Bool}; Tl.op.is(o, n, x, l, h)))

# The keys
# --------

def Has(+vs: List<&2, U32>, +i: U32, +a: U32) -> Data:
  S.Vars.has(vs, i, a)

def over(+vs: List<&2, U32>, +i: U32, +z: U32, +k: U32, +a: U32, +ne: {U32.is_eq(i, k) == False{} : Bool}, h: Has(vs, k, a)) -> Has(Me.With(U32, vs, i, 0, z), k, a):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, Me.With(U32, vs, i, 0, z), k, 0), Me.At(U32, vs, k, 0), Some{a}, Le.with.other(vs, i, k, 0, z, ne), h)

def set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +z: U32, h: {On(e, n, Me.St{vs, bs}) == Some{z} : Maybe<&2, U32>}) -> {L.Does(Ma.Let(i, e, d), n, Me.St{vs, bs}) == L.Does(d, n, Me.St{Me.With(U32, vs, i, 0, z), bs}) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, On(e, n, Me.St{vs, bs}), Some{z}, h) : {Maybe.bind(&2, U32, Me.St, _, y => L.Does(d, n, Me.St{Me.With(U32, vs, i, 0, y), bs})) == L.Does(d, n, Me.St{Me.With(U32, vs, i, 0, z), bs}) : Maybe<&2, Me.St>}
  {==}

# the return takes the second one of two operands
def pick.y(+i: U32, +j: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +a: U32, +b: U32, +hc: Has(vs, Ma.Code(), J.Goto()), +ha: Has(vs, i, a), +hb: Has(vs, j, b)) -> {On(G.Pick(L.Op.exp(Ma.Op.jump_one{}), Ma.V(i), Ma.V(j)), n, Me.St{vs, bs}) == Some{b} : Maybe<&2, U32>}:
  Sc.eval.pick(L.Op.exp(Ma.Op.jump_one{}), Ma.V(i), Ma.V(j), n, vs, bs, 0, a, b, b, Sc.eval.op(Sh.Bin.eq{}, Ma.And(G.V(Ma.Code()), G.K(127)), G.K(Ma.Op.number(Ma.Op.jump_one{})), n, vs, bs, J.Goto(), Ma.Op.number(Ma.Op.jump_one{}), 0,
    Sc.eval.op(Sh.Bin.and{}, G.V(Ma.Code()), G.K(127), n, vs, bs, J.Goto(), 127, J.Goto(), hc, {==}, {==}), {==}, {==}), ha, hb, {==})

def pick.x(+i: U32, +j: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +a: U32, +b: U32, +hc: Has(vs, Ma.Code(), J.Goto()), +ha: Has(vs, i, a), +hb: Has(vs, j, b)) -> {On(G.Pick(G.Op.is(Ma.Op.goto_one{}), Ma.V(i), Ma.V(j)), n, Me.St{vs, bs}) == Some{a} : Maybe<&2, U32>}:
  Sc.eval.pick(G.Op.is(Ma.Op.goto_one{}), Ma.V(i), Ma.V(j), n, vs, bs, 1, a, b, a, Sc.eval.op(Sh.Bin.eq{}, G.V(Ma.Code()), G.K(J.Goto()), n, vs, bs, J.Goto(), J.Goto(), 1, hc, {==}, {==}), ha, hb, {==})

def Keyed(+vs: List<&2, U32>, +xl: U32, +yl: U32, +yh: U32) -> List<&2, U32>:
  Me.With(U32, Me.With(U32, Me.With(U32, vs, G.KL(), 0, yl), G.KH(), 0, yh), G.KF(), 0, xl)

# LEMMA
def keyed(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +hc: Has(vs, Ma.Code(), J.Goto()), +h1: Has(vs, Ma.XL(), xl), +h2: Has(vs, Ma.XHi(), xh), +h3: Has(vs, Ma.YL(), yl), +h4: Has(vs, Ma.YHi(), yh), +h5: Has(vs, Ma.PD(), d)) ->
  {L.Does(L.Keys.code(), n, Me.St{vs, bs}) == Some{Me.St{Keyed(vs, xl, yl, yh), bs}} : Maybe<&2, Me.St>}:
  +w1 = {Me.With(U32, vs, G.KL(), 0, yl) : List<&2, U32>}
  +w2 = {Me.With(U32, w1, G.KH(), 0, yh) : List<&2, U32>}
  +c3 = {Ma.Let(G.KF(), G.Pick(G.Op.is(Ma.Op.goto_one{}), Ma.X(), G.V(Ma.PD())), Ma.End()) : Sh.Code}
  +c2 = {Ma.Let(G.KH(), G.Pick(L.Op.exp(Ma.Op.jump_one{}), Ma.XH(), Ma.YH()), c3) : Sh.Code}
  +hc1 = {over(vs, G.KL(), yl, Ma.Code(), J.Goto(), {==}, hc) : Has(w1, Ma.Code(), J.Goto())}
  Equal.trans(Maybe<&2, Me.St>, L.Does(L.Keys.code(), n, Me.St{vs, bs}), L.Does(c2, n, Me.St{w1, bs}), Some{Me.St{Keyed(vs, xl, yl, yh), bs}}, set(G.KL(), G.Pick(L.Op.exp(Ma.Op.jump_one{}), Ma.X(), Ma.Y()), c2, n, vs, bs, yl, pick.y(Ma.XL(), Ma.YL(), n, vs, bs, xl, yl, hc, h1, h3)),
    Equal.trans(Maybe<&2, Me.St>, L.Does(c2, n, Me.St{w1, bs}), L.Does(c3, n, Me.St{w2, bs}), Some{Me.St{Keyed(vs, xl, yl, yh), bs}}, set(G.KH(), G.Pick(L.Op.exp(Ma.Op.jump_one{}), Ma.XH(), Ma.YH()), c3, n, w1, bs, yh, pick.y(Ma.XHi(), Ma.YHi(), n, w1, bs, xh, yh, hc1, over(vs, G.KL(), yl, Ma.XHi(), xh, {==}, h2), over(vs, G.KL(), yl, Ma.YHi(), yh, {==}, h4))),
      set(G.KF(), G.Pick(G.Op.is(Ma.Op.goto_one{}), Ma.X(), G.V(Ma.PD())), Ma.End(), n, w2, bs, xl, pick.x(Ma.XL(), Ma.PD(), n, w2, bs, xl, d, over(w1, G.KH(), yh, Ma.Code(), J.Goto(), {==}, hc1), over(w1, G.KH(), yh, Ma.XL(), xl, {==}, over(vs, G.KL(), yl, Ma.XL(), xl, {==}, h1)), over(w1, G.KH(), yh, Ma.PD(), d, {==}, over(vs, G.KL(), yl, Ma.PD(), d, {==}, h5))))))

# the lane after the mark, with the keys
def keys(+n: U32, y: Me.St, +l: Tl.Long(y), +c: {D(y, Ma.Code()) == J.Goto() : U32}) -> {Kd.Keys(n, y) == Me.St{Keyed(C.St.vs(y), D(y, Ma.XL()), D(y, Ma.YL()), D(y, Ma.YHi())), C.St.bs(y)} : Me.St}:
  match y l c:
    case Me.St{+vs, +bs} +l0 +c0:
      +y0 = {Me.St{vs, bs} : Me.St}
      Equal.cong(Maybe<&2, Me.St>, Me.St, m => L.From(m, y0), L.Does(L.Keys.code(), n, y0), Some{Me.St{Keyed(vs, D(y0, Ma.XL()), D(y0, Ma.YL()), D(y0, Ma.YHi())), bs}},
        keyed(n, vs, bs, D(y0, Ma.XL()), D(y0, Ma.XHi()), D(y0, Ma.YL()), D(y0, Ma.YHi()), D(y0, Ma.PD()), (%c0 : Has(vs, Ma.Code(), _); Tl.has(y0, Ma.Code(), l0, {==})), Tl.has(y0, Ma.XL(), l0, {==}), Tl.has(y0, Ma.XHi(), l0, {==}), Tl.has(y0, Ma.YL(), l0, {==}), Tl.has(y0, Ma.YHi(), l0, {==}), Tl.has(y0, Ma.PD(), l0, {==})))

# What the answers say of it
# --------------------------

# the variables with the keys: c the instruction, l and h the frame, w the watched one
def Vals(+ks: List<&2, U32>, +xl: U32, +xh: U32, +l: U32, +h: U32, +w: U32) -> Data:
  Gc.And(Has(ks, Ma.Code(), J.Goto()), Gc.And(Has(ks, Ma.XL(), xl), Gc.And(Has(ks, Ma.XHi(), xh), Gc.And(Has(ks, G.KL(), l), Gc.And(Has(ks, G.KH(), h), Has(ks, G.Watch(), w))))))

def vals(+vs: List<&2, U32>, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +w: U32, +r: Le.Room(vs), +hc: Has(vs, Ma.Code(), J.Goto()), +h1: Has(vs, Ma.XL(), xl), +h2: Has(vs, Ma.XHi(), xh), +h3: Has(vs, G.Watch(), w)) -> Vals(Keyed(vs, xl, yl, yh), xl, xh, yl, yh, w):
  +us = {[Le.Known{G.KF(), xl}, Le.Known{G.KH(), yh}, Le.Known{G.KL(), yl}] : Le.Sets()}
  (Le.knows(us, vs, Ma.Code(), J.Goto(), r, {==}, hc), (Le.knows(us, vs, Ma.XL(), xl, r, {==}, h1), (Le.knows(us, vs, Ma.XHi(), xh, r, {==}, h2), (Le.knows(us, vs, G.KL(), yl, r, {==}, {==}), (Le.knows(us, vs, G.KH(), yh, r, {==}, {==}), Le.knows(us, vs, G.Watch(), w, r, {==}, h3))))))

def eq.vars(+i: U32, +j: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +a: U32, +b: U32, ha: Has(vs, i, a), hb: Has(vs, j, b)) -> {On(Ma.Eq(G.V(i), G.V(j)), n, Me.St{vs, bs}) == Some{Me.Bit(U32.is_eq(a, b))} : Maybe<&2, U32>}:
  Sc.eval.op(Sh.Bin.eq{}, G.V(i), G.V(j), n, vs, bs, a, b, Me.Bit(U32.is_eq(a, b)), ha, hb, {==})

def frame(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +h: U32, hh: Has(vs, G.KH(), h)) -> {On(G.IsFrame(G.V(G.KH())), n, Me.St{vs, bs}) == Some{Me.Bit(J.Jump.is_frame(h))} : Maybe<&2, U32>}:
  Sc.eval.op(Sh.Bin.eq{}, Ma.Shr(G.V(G.KH()), 7), G.K(Wo.Kind.frame()), n, vs, bs, U32.shrn(h, 7n), Wo.Kind.frame(), Me.Bit(J.Jump.is_frame(h)), Sc.eval.op(Sh.Bin.shr{}, G.V(G.KH()), G.K(7), n, vs, bs, h, 7, U32.shrn(h, 7n), hh, {==}, T.shr7(h)), {==}, {==})

def one.and(b: Bool) -> {Me.Bin.eval(Sh.Bin.and{}, 1, Me.Bit(b)) == Some{Me.Bit(b)} : Maybe<&2, U32>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a return, and the question i == k
def with.goto(+i: U32, +k: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +a: U32, hc: Has(vs, Ma.Code(), J.Goto()), ha: Has(vs, i, a)) -> {On(Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(G.V(i), G.K(k))), n, Me.St{vs, bs}) == Some{Me.Bit(U32.is_eq(a, k))} : Maybe<&2, U32>}:
  Sc.eval.op(Sh.Bin.and{}, G.Op.is(Ma.Op.goto_one{}), Ma.Eq(G.V(i), G.K(k)), n, vs, bs, 1, Me.Bit(U32.is_eq(a, k)), Me.Bit(U32.is_eq(a, k)), Sc.eval.op(Sh.Bin.eq{}, G.V(Ma.Code()), G.K(J.Goto()), n, vs, bs, J.Goto(), J.Goto(), 1, hc, {==}, {==}), Sc.eval.op(Sh.Bin.eq{}, G.V(i), G.K(k), n, vs, bs, a, k, Me.Bit(U32.is_eq(a, k)), ha, {==}, {==}), one.and(U32.is_eq(a, k)))

# the word that was read
def read.if(m: Maybe<&2, U32>, +x: U32, h: Hp.Ex(U32, a => Gc.And({Maybe.bind(&2, U32, U32, m, g => Me.Bin.eval(Sh.Bin.eq{}, g, x)) == Some{a} : Maybe<&2, U32>}, {U32.is_ne(a, 0) == True{} : Bool}))) -> {m == Some{x} : Maybe<&2, U32>}:
  match m h:
    case None{} Tuple{+a, Tuple{e, _}}:
      K.none.some(U32, ({None{} == Some{x} : Maybe<&2, U32>}), a, e)
    case Some{+g} Tuple{+a, Tuple{+e, y}}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, g, x, Q.eq.of(g, x, Tl.bit.true(U32.is_eq(g, x), (%Equal.sym(U32, Me.Bit(U32.is_eq(g, x)), a, K.some.inj(U32, Me.Bit(U32.is_eq(g, x)), a, e)) : {U32.is_ne(_, 0) == True{} : Bool}; y))))

def place(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +l: U32, hl: Has(vs, G.KL(), l)) -> {On(Ma.Shr(G.V(G.KL()), 2), n, Me.St{vs, bs}) == Some{U32.shrn(l, 2n)} : Maybe<&2, U32>}:
  Sc.eval.op(Sh.Bin.shr{}, G.V(G.KL()), G.K(2), n, vs, bs, l, 2, U32.shrn(l, 2n), hl, {==}, T.shr(l))

def seen(+vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +l: U32, +x: U32, +hl: Has(vs, G.KL(), l), +hx: Has(vs, Ma.XL(), x), h: Hp.Ex(U32, a => Gc.And({On(Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()), n, Me.St{vs, bs}) == Some{a} : Maybe<&2, U32>}, {U32.is_ne(a, 0) == True{} : Bool}))) ->
  Hp.Ex(U32, a => Gc.And({Maybe.bind(&2, U32, U32, Me.Read(bs, 1, U32.shrn(l, 2n)), g => Me.Bin.eval(Sh.Bin.eq{}, g, x)) == Some{a} : Maybe<&2, U32>}, {U32.is_ne(a, 0) == True{} : Bool})):
  (+a, (+e, y)) = h
  (a, ((%hx : {Maybe.bind(&2, U32, U32, Me.Read(bs, 1, U32.shrn(l, 2n)), g => Maybe.bind(&2, U32, U32, _, z => Me.Bin.eval(Sh.Bin.eq{}, g, z))) == Some{a} : Maybe<&2, U32>};
    %place(n, vs, bs, l, hl) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, j => Me.Read(bs, 1, j)), g => Maybe.bind(&2, U32, U32, Me.At(U32, vs, Ma.XL(), 0), z => Me.Bin.eval(Sh.Bin.eq{}, g, z))) == Some{a} : Maybe<&2, U32>}; e), y))

def reads(+vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +l: U32, +x: U32, +lg: Tl.Long(Me.St{vs, bs}), +hl: Has(vs, G.KL(), l), +hx: Has(vs, Ma.XL(), x), h: {L.Is(Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()), n, Me.St{vs, bs}) == True{} : Bool}) -> {Me.Read(bs, 1, U32.shrn(l, 2n)) == Some{x} : Maybe<&2, U32>}:
  read.if(Me.Read(bs, 1, U32.shrn(l, 2n)), x, seen(vs, bs, n, l, x, hl, hx, yes(Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()), n, Me.St{vs, bs}, lg, h)))

# THE FACTS. bs: the buffers after the mark; w: the frame that the lane watches
def Facts(+bs: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +w: U32) -> Data:
  Gc.And({J.Jump.is_frame(yh) == True{} : Bool}, Gc.And({yl == w : U32}, Gc.And({Me.Read(bs, 1, U32.shrn(yl, 2n)) == Some{xl} : Maybe<&2, U32>}, Gc.And({U32.is_eq(xh, 1920) == False{} : Bool}, {U32.is_eq(yl, G.Bottom.bytes()) == False{} : Bool}))))

def same(+a: Bool, +b: Bool, +c: Bool, e: {a == b : Bool}, h: {a == c : Bool}) -> {b == c : Bool}:
  Equal.trans(Bool, b, a, c, Equal.sym(Bool, a, b, e), h)

# the bottom frame has a kind of its own
def bottom(b: Bool, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +xl: U32, +l: U32, +lg: Tl.Long(Me.St{vs, bs}), +hc: Has(vs, Ma.Code(), J.Goto()), +hx: Has(vs, Ma.XL(), xl), +hl: Has(vs, G.KL(), l), +e: {U32.is_eq(l, G.Bottom.bytes()) == b : Bool}, +rd: {Me.Read(bs, 1, U32.shrn(l, 2n)) == Some{xl} : Maybe<&2, U32>}, no: {Kd.Last(n, Me.St{vs, bs}) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +st = {Me.St{vs, bs} : Me.St}
      +a = {Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes()))) : Sh.Exp}
      +z = {Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()) : Sh.Exp}
      +ya = {Equal.trans(Bool, L.Is(a, n, st), U32.is_eq(l, G.Bottom.bytes()), True{}, bit(a, n, st, U32.is_eq(l, G.Bottom.bytes()), lg, with.goto(G.KL(), G.Bottom.bytes(), n, vs, bs, l, hc, hl)), e) : {L.Is(a, n, st) == True{} : Bool}}
      +rb = {(%Q.eq.of(l, G.Bottom.bytes(), e) : {Me.Read(bs, 1, U32.shrn(_, 2n)) == Some{xl} : Maybe<&2, U32>}; rd) : {Me.Read(bs, 1, U32.shrn(G.Bottom.bytes(), 2n)) == Some{xl} : Maybe<&2, U32>}}
      +yz = {bit(z, n, st, True{}, lg, Sc.eval.op(Sh.Bin.eq{}, Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X(), n, vs, bs, xl, xl, 1, rb, hx, Equal.cong(Bool, Maybe<&2, U32>, q => Some{Me.Bit(q)}, U32.is_eq(xl, xl), True{}, Q.eq.same(xl)))) : {L.Is(z, n, st) == True{} : Bool}}
      Equal.trans(Bool, True{}, L.Is(a, n, st) && L.Is(z, n, st), False{}, (%Equal.sym(Bool, L.Is(a, n, st), True{}, ya) : {True{} == Bool.and(_, L.Is(z, n, st)) : Bool}; Equal.sym(Bool, L.Is(z, n, st), True{}, yz)), no)

def facts(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +w: U32, +lg: Tl.Long(Me.St{vs, bs}), v: Vals(vs, xl, xh, yl, yh, w), no: {Kd.Collected(n, Me.St{vs, bs}) == False{} : Bool}, la: {Kd.Last(n, Me.St{vs, bs}) == False{} : Bool}, fr: {L.Is(G.IsFrame(G.V(G.KH())), n, Me.St{vs, bs}) == True{} : Bool},
  re: {Kd.Return(n, Me.St{vs, bs}) == True{} : Bool}, wa: {Kd.Watched(n, Me.St{vs, bs}) == True{} : Bool}) -> Facts(bs, xl, xh, yl, yh, w):
  match v:
    case Tuple{+hc, Tuple{+hx, Tuple{+hh, Tuple{+hl, Tuple{+hk, +hw}}}}}:
      +st = {Me.St{vs, bs} : Me.St}
      +g = {G.Op.is(Ma.Op.goto_one{}) : Sh.Exp}
      +rx = {Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()) : Sh.Exp}
      +rd = {reads(vs, bs, n, yl, xl, lg, hl, hx, K.p2.snd({L.Is(g, n, st) == True{} : Bool}, {L.Is(rx, n, st) == True{} : Bool}, both(L.Is(g, n, st), L.Is(rx, n, st), re))) : {Me.Read(bs, 1, U32.shrn(yl, 2n)) == Some{xl} : Maybe<&2, U32>}}
      (same(L.Is(G.IsFrame(G.V(G.KH())), n, st), J.Jump.is_frame(yh), True{}, bit(G.IsFrame(G.V(G.KH())), n, st, J.Jump.is_frame(yh), lg, frame(n, vs, bs, yh, hk)), fr),
        (Q.eq.of(yl, w, same(Kd.Watched(n, st), U32.is_eq(yl, w), True{}, bit(Ma.Eq(G.V(G.KL()), G.V(G.Watch())), n, st, U32.is_eq(yl, w), lg, eq.vars(G.KL(), G.Watch(), n, vs, bs, yl, w, hl, hw)), wa)),
          (rd, (same(Kd.Collected(n, st), U32.is_eq(xh, 1920), False{}, bit(Ma.And(g, Ma.Eq(Ma.XH(), G.K(1920))), n, st, U32.is_eq(xh, 1920), lg, with.goto(Ma.XHi(), 1920, n, vs, bs, xh, hc, hh)), no),
            bottom(U32.is_eq(yl, G.Bottom.bytes()), n, vs, bs, xl, yl, lg, hc, hx, hl, {==}, rd, la)))))

# From the kind of the turn
# -------------------------

def To() -> Ma.Op:
  Ma.Op.goto_one{}

# the four answers that lead to a value for the watched frame, at the lane k with the keys
def Leads(+n: U32, +k: Me.St) -> Data:
  Gc.And({Kd.Collected(n, k) == False{} : Bool}, Gc.And({Kd.Last(n, k) == False{} : Bool}, Gc.And({L.Is(G.IsFrame(G.V(G.KH())), n, k) == True{} : Bool}, Gc.And({Kd.Return(n, k) == True{} : Bool}, {Kd.Watched(n, k) == True{} : Bool}))))

def Of(+x: Me.St, +y: Me.St) -> Data:
  Facts(C.St.bs(y), D(x, Ma.XL()), D(x, Ma.XHi()), D(x, Ma.YL()), D(x, Ma.YHi()), D(x, G.Watch()))

def long(+vs: List<&2, U32>, +bs: Mm.Buffers, +xl: U32, +yl: U32, +yh: U32, +l: Tl.Long(Me.St{vs, bs})) -> Tl.Long(Me.St{Keyed(vs, xl, yl, yh), bs}):
  Equal.trans(Nat, List.length(&2, U32, Keyed(vs, xl, yl, yh)), List.length(&2, U32, vs), Nat.add(U32.to_nat(G.Vars()), 2n), T.puts.len([Le.Known{G.KF(), xl}, Le.Known{G.KH(), yh}, Le.Known{G.KL(), yl}], vs), l)

def goto.of(+n: U32, +k: Me.St, h: Leads(n, k)) -> {L.Is(G.Op.is(Ma.Op.goto_one{}), n, k) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{re, _}}}}:
      +a = L.Is(G.Op.is(Ma.Op.goto_one{}), n, k)
      +b = L.Is(Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()), n, k)
      K.p2.fst({a == True{} : Bool}, {b == True{} : Bool}, both(a, b, re))

def of.at(+n: U32, y: Me.St, +l: Tl.Long(y), +c: {D(y, Ma.Code()) == J.Goto() : U32}, +h: Leads(n, Me.St{Keyed(C.St.vs(y), D(y, Ma.XL()), D(y, Ma.YL()), D(y, Ma.YHi())), C.St.bs(y)})) -> Of(y, y):
  match y l c h:
    case Me.St{+vs, +bs} +l0 +c0 Tuple{a, Tuple{b, Tuple{f, Tuple{re, wa}}}}:
      +y0 = {Me.St{vs, bs} : Me.St}
      +r = {T.room(vs, l0) : Le.Room(vs)}
      +ks = {Keyed(vs, D(y0, Ma.XL()), D(y0, Ma.YL()), D(y0, Ma.YHi())) : List<&2, U32>}
      facts(n, ks, bs, D(y0, Ma.XL()), D(y0, Ma.XHi()), D(y0, Ma.YL()), D(y0, Ma.YHi()), D(y0, G.Watch()), long(vs, bs, D(y0, Ma.XL()), D(y0, Ma.YL()), D(y0, Ma.YHi()), l0),
        vals(vs, D(y0, Ma.XL()), D(y0, Ma.XHi()), D(y0, Ma.YL()), D(y0, Ma.YHi()), D(y0, G.Watch()), r, (%c0 : Has(vs, Ma.Code(), _); Tl.has(y0, Ma.Code(), l0, {==})), Tl.has(y0, Ma.XL(), l0, {==}), Tl.has(y0, Ma.XHi(), l0, {==}), Tl.has(y0, G.Watch(), l0, {==})), a, b, f, re, wa)

# x: after the head, y: after the mark
def of(+n: U32, +x: Me.St, +l: Tl.Long(x), +h: Leads(n, Kd.Keys(n, Kd.Op(To(), n, x)))) -> Gc.And({D(x, Ma.Code()) == J.Goto() : U32}, Of(x, Kd.Op(To(), n, x))):
  +y = Kd.Op(To(), n, x)
  +ly = {len.op(To(), n, x, l) : Tl.Long(y)}
  +c = {code(To(), n, x, l, {==}, goto.of(n, Kd.Keys(n, y), h)) : {D(x, Ma.Code()) == J.Goto() : U32}}
  +cy = {Equal.trans(U32, D(y, Ma.Code()), D(x, Ma.Code()), J.Goto(), stay(G.Group.op(To()), n, x, Ma.Code(), {==}), c) : {D(y, Ma.Code()) == J.Goto() : U32}}
  +bs = C.St.bs(y)
  (c, (%stay(G.Group.op(To()), n, x, Ma.XL(), {==}) : Facts(bs, _, D(x, Ma.XHi()), D(x, Ma.YL()), D(x, Ma.YHi()), D(x, G.Watch()));
    %stay(G.Group.op(To()), n, x, Ma.XHi(), {==}) : Facts(bs, D(y, Ma.XL()), _, D(x, Ma.YL()), D(x, Ma.YHi()), D(x, G.Watch()));
    %stay(G.Group.op(To()), n, x, Ma.YL(), {==}) : Facts(bs, D(y, Ma.XL()), D(y, Ma.XHi()), _, D(x, Ma.YHi()), D(x, G.Watch()));
    %stay(G.Group.op(To()), n, x, Ma.YHi(), {==}) : Facts(bs, D(y, Ma.XL()), D(y, Ma.XHi()), D(y, Ma.YL()), _, D(x, G.Watch()));
    %stay(G.Group.op(To()), n, x, G.Watch(), {==}) : Facts(bs, D(y, Ma.XL()), D(y, Ma.XHi()), D(y, Ma.YL()), D(y, Ma.YHi()), _);
    of.at(n, y, ly, cy, (%keys(n, y, ly, cy) : Leads(n, _); h))))

# the variable i of the lane with the keys is that after the head
def same.var(+n: U32, +x: Me.St, +i: U32, +w1: {Nm.Never(L.Keys.code(), i) == True{} : Bool}, +w2: {Nm.Never(G.Group.op(To()), i) == True{} : Bool}) -> {D(Kd.Keys(n, Kd.Op(To(), n, x)), i) == D(x, i) : U32}:
  +y = Kd.Op(To(), n, x)
  Equal.trans(U32, D(Kd.Keys(n, y), i), D(y, i), D(x, i), stay(L.Keys.code(), n, y, i, w1), stay(G.Group.op(To()), n, x, i, w2))

def phase(+n: U32, +x: Me.St, +l: Tl.Long(x), +p: U32, +b: Bool, h: {Kd.Phase(n, Kd.Keys(n, Kd.Op(To(), n, x)), p) == b : Bool}) -> {U32.is_eq(D(x, G.Phase()), p) == b : Bool}:
  +y = Kd.Op(To(), n, x)
  +k = Kd.Keys(n, y)
  %same.var(n, x, G.Phase(), {==}, {==}) : {U32.is_eq(_, p) == b : Bool}
  is.eq(G.Phase(), p, n, k, len.keys(n, y, len.op(To(), n, x, l)), {==}, b, h)

# whatever the kind says of the phase
def Phases(+k: Nat, +p: U32) -> Data:
  match k:
    case 3n:
      Gc.And({U32.is_eq(p, 1) == False{} : Bool}, {U32.is_eq(p, 3) == False{} : Bool})
    case 5n:
      {U32.is_eq(p, 1) == True{} : Bool}
    case _:
      Unit

# x: after the head. And the mark was there, no call of the machine is open, and nothing else comes in this turn
def Value(+k: Nat, +n: U32, +x: Me.St) -> Data:
  +y = Kd.Op(To(), n, x)
  Gc.And(Gc.And({D(x, Ma.Code()) == J.Goto() : U32}, Of(x, y)), Gc.And(Phases(k, D(x, G.Phase())), Gc.And({L.Is(G.V(G.Goes()), n, y) == True{} : Bool}, Gc.And({L.Is(G.Safe(), n, y) == True{} : Bool}, Kd.Quiet(n, Kd.Keys(n, y), Kd.Before(n, y), Kd.Done(n, y))))))

def pops.to(+n: U32, +x: Me.St, +l: Tl.Long(x), h: Kd.Marked(3n, n, Kd.Op(To(), n, x))) -> Value(3n, n, x):
  match h:
    case Tuple{g, Tuple{s, Tuple{q, Tuple{a, Tuple{b, Tuple{f, Tuple{re, Tuple{_, Tuple{w, Tuple{p1, p3}}}}}}}}}}:
      (of(n, x, l, (a, (b, (f, (re, w))))), ((phase(n, x, l, 1, False{}, p1), phase(n, x, l, 3, False{}, p3)), (g, (s, q))))

def joins.to(+n: U32, +x: Me.St, +l: Tl.Long(x), h: Kd.Marked(5n, n, Kd.Op(To(), n, x))) -> Value(5n, n, x):
  match h:
    case Tuple{g, Tuple{s, Tuple{q, Tuple{a, Tuple{b, Tuple{f, Tuple{re, Tuple{_, Tuple{w, p1}}}}}}}}}:
      (of(n, x, l, (a, (b, (f, (re, w))))), (phase(n, x, l, 1, True{}, p1), (g, (s, q))))

# the other two jumps do not go back to a frame
def other(-A: Data, +o: Ma.Op, +n: U32, +x: Me.St, +l: Tl.Long(x), +w: {Nm.Never(G.Group.op(o), Ma.Code()) == True{} : Bool}, +far: {U32.is_eq(U32.and(J.Goto(), 127), Ma.Op.number(o)) == False{} : Bool}, h: {Kd.Is.op(o, n, x) == True{} : Bool}, re: {Kd.Return(n, Kd.Keys(n, Kd.Op(o, n, x))) == True{} : Bool}) -> A:
  +k = Kd.Keys(n, Kd.Op(o, n, x))
  +a = L.Is(G.Op.is(Ma.Op.goto_one{}), n, k)
  +b = L.Is(Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()), n, k)
  clash(A, o, n, x, l, far, h, code(o, n, x, l, w, K.p2.fst({a == True{} : Bool}, {b == True{} : Bool}, both(a, b, re))))

def pops.back(+n: U32, +y: Me.St, h: Kd.Marked(3n, n, y)) -> {Kd.Return(n, Kd.Keys(n, y)) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{re, _}}}}}}}:
      re

def joins.back(+n: U32, +y: Me.St, h: Kd.Marked(5n, n, y)) -> {Kd.Return(n, Kd.Keys(n, y)) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{re, _}}}}}}}:
      re

def pops.of(+n: U32, +x: Me.St, +l: Tl.Long(x), h: Kd.Jumps(3n, n, x)) -> Value(3n, n, x):
  match h:
    case Inl{Tuple{o, m}}:
      other(Value(3n, n, x), Ma.Op.jump_one{}, n, x, l, {==}, {==}, o, pops.back(n, Kd.Op(Ma.Op.jump_one{}, n, x), m))
    case Inr{Inl{Tuple{o, m}}}:
      other(Value(3n, n, x), Ma.Op.jump_two{}, n, x, l, {==}, {==}, o, pops.back(n, Kd.Op(Ma.Op.jump_two{}, n, x), m))
    case Inr{Inr{Tuple{_, m}}}:
      pops.to(n, x, l, m)

def joins.of(+n: U32, +x: Me.St, +l: Tl.Long(x), h: Kd.Jumps(5n, n, x)) -> Value(5n, n, x):
  match h:
    case Inl{Tuple{o, m}}:
      other(Value(5n, n, x), Ma.Op.jump_one{}, n, x, l, {==}, {==}, o, joins.back(n, Kd.Op(Ma.Op.jump_one{}, n, x), m))
    case Inr{Inl{Tuple{o, m}}}:
      other(Value(5n, n, x), Ma.Op.jump_two{}, n, x, l, {==}, {==}, o, joins.back(n, Kd.Op(Ma.Op.jump_two{}, n, x), m))
    case Inr{Inr{Tuple{_, m}}}:
      joins.to(n, x, l, m)

def Deeds(+k: Nat, +n: U32, +x: Me.St) -> Data:
  Gc.And({Kd.Fails(n, x) == False{} : Bool}, Value(k, n, Kd.Fetched(n, x)))

# FACT, for each of the two kinds. x: the lane before its turn
def pops(+n: U32, +x: Me.St, +l: Tl.Long(x), +e: {L.Deed.of(n, x) == L.Deed.pops{} : L.Deed}) -> Deeds(3n, n, x):
  Tl.then({Kd.Fails(n, x) == False{} : Bool}, Kd.Jumps(3n, n, Kd.Fetched(n, x)), Value(3n, n, Kd.Fetched(n, x)), Kd.is.pops(n, x, e), h => pops.of(n, Kd.Fetched(n, x), Tl.len(L.Fetch.code(), n, x, l), h))

def joins(+n: U32, +x: Me.St, +l: Tl.Long(x), +e: {L.Deed.of(n, x) == L.Deed.joins{} : L.Deed}) -> Deeds(5n, n, x):
  Tl.then({Kd.Fails(n, x) == False{} : Bool}, Kd.Jumps(5n, n, Kd.Fetched(n, x)), Value(5n, n, Kd.Fetched(n, x)), Kd.is.joins(n, x, e), h => joins.of(n, Kd.Fetched(n, x), Tl.len(L.Fetch.code(), n, x, l), h))
