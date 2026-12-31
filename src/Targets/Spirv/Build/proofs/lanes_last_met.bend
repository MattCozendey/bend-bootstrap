# The last jump, from the slice to the view
# =========================================
#
# From the kind of a turn, last, to what ./lanes_last_turn.bend asks before the jump, as ./lanes_value_met.bend for pops. The kind (returns of ./lanes_turn_last.bend) speaks of the states of the slice. LEMMA met: so the
# instruction is the return to the bottom frame, this frame has the function, the mark is there, and after the operation nothing else comes in the turn.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/names.bend as Nm
import ../../Machine/proofs/passes.bend as Pa
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_lane.bend as L
import ./lanes_kinds.bend as Kd
import ./lanes_turn_last.bend as Tl
import ./lanes_turn_marked.bend as Tm
import ./lanes_asks_plain.bend as As
import ./lanes_on_view.bend as V
import ./lanes_value_deed.bend as Vd
import ./lanes_joins.bend as Jo
import ./lanes_pops_turn.bend as Pt
import ./lanes_pops_quiet.bend as Qu
import ./lanes_bottom.bend as Bo
import ./lanes_last_turn.bend as Lt
import ./lanes_value_met.bend as Vm

def Has(+vs: List<&2, U32>, +i: U32, +a: U32) -> Data:
  S.Vars.has(vs, i, a)

# What the answers say
# --------------------

# the word of the bottom frame
def seen(+vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +x: U32, +hx: Has(vs, Ma.XL(), x), h: Hp.Ex(U32, a => Gc.And({Vd.On(Tl.Returns(), n, Me.St{vs, bs}) == Some{a} : Maybe<&2, U32>}, {U32.is_ne(a, 0) == True{} : Bool}))) ->
  Hp.Ex(U32, a => Gc.And({Maybe.bind(&2, U32, U32, Me.Read(bs, 1, Bo.Bottom.word()), g => Me.Bin.eval(Sh.Bin.eq{}, g, x)) == Some{a} : Maybe<&2, U32>}, {U32.is_ne(a, 0) == True{} : Bool})):
  (+a, (+e, y)) = h
  (a, ((%hx : {Maybe.bind(&2, U32, U32, Me.Read(bs, 1, Bo.Bottom.word()), g => Maybe.bind(&2, U32, U32, _, z => Me.Bin.eval(Sh.Bin.eq{}, g, z))) == Some{a} : Maybe<&2, U32>}; e), y))

# bs: the buffers after the mark
def Facts(+bs: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32) -> Data:
  Gc.And({U32.is_eq(xh, 1920) == False{} : Bool}, Gc.And({yl == G.Bottom.bytes() : U32}, {Me.Read(bs, 1, Bo.Bottom.word()) == Some{xl} : Maybe<&2, U32>}))

def facts(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +w: U32, +lg: Tl.Long(Me.St{vs, bs}), v: Vd.Vals(vs, xl, xh, yl, yh, w), h: Tl.Jump.says(n, Me.St{vs, bs})) -> Facts(bs, xl, xh, yl):
  match v h:
    case Tuple{+hc, Tuple{+hx, Tuple{+hh, Tuple{+hl, _}}}} Tuple{no, Tuple{bo, re}}:
      +st = {Me.St{vs, bs} : Me.St}
      (Vd.same(L.Is(Tl.Collects(), n, st), U32.is_eq(xh, 1920), False{}, Vd.bit(Tl.Collects(), n, st, U32.is_eq(xh, 1920), lg, Vd.with.goto(Ma.XHi(), 1920, n, vs, bs, xh, hc, hh)), no),
        (Q.eq.of(yl, G.Bottom.bytes(), Vd.same(L.Is(Tl.Bottoms(), n, st), U32.is_eq(yl, G.Bottom.bytes()), True{}, Vd.bit(Tl.Bottoms(), n, st, U32.is_eq(yl, G.Bottom.bytes()), lg, Vd.with.goto(G.KL(), G.Bottom.bytes(), n, vs, bs, yl, hc, hl)), bo)),
          Vd.read.if(Me.Read(bs, 1, Bo.Bottom.word()), xl, seen(vs, bs, n, xl, hx, Vd.yes(Tl.Returns(), n, st, lg, re)))))

def Of(+x: Me.St, +y: Me.St) -> Data:
  Facts(C.St.bs(y), Tl.D(x, Ma.XL()), Tl.D(x, Ma.XHi()), Tl.D(x, Ma.YL()))

def of.at(+n: U32, y: Me.St, +l: Tl.Long(y), +c: {Tl.D(y, Ma.Code()) == J.Goto() : U32}, +h: Tl.Jump.says(n, Me.St{Vd.Keyed(C.St.vs(y), Tl.D(y, Ma.XL()), Tl.D(y, Ma.YL()), Tl.D(y, Ma.YHi())), C.St.bs(y)})) -> Of(y, y):
  match y l c:
    case Me.St{+vs, +bs} +l0 +c0:
      +y0 = {Me.St{vs, bs} : Me.St}
      +r = {T.room(vs, l0) : Le.Room(vs)}
      +ks = {Vd.Keyed(vs, Tl.D(y0, Ma.XL()), Tl.D(y0, Ma.YL()), Tl.D(y0, Ma.YHi())) : List<&2, U32>}
      facts(n, ks, bs, Tl.D(y0, Ma.XL()), Tl.D(y0, Ma.XHi()), Tl.D(y0, Ma.YL()), Tl.D(y0, Ma.YHi()), Tl.D(y0, G.Watch()), Vd.long(vs, bs, Tl.D(y0, Ma.XL()), Tl.D(y0, Ma.YL()), Tl.D(y0, Ma.YHi()), l0),
        Vd.vals(vs, Tl.D(y0, Ma.XL()), Tl.D(y0, Ma.XHi()), Tl.D(y0, Ma.YL()), Tl.D(y0, Ma.YHi()), Tl.D(y0, G.Watch()), r, (%c0 : Has(vs, Ma.Code(), _); Tl.has(y0, Ma.Code(), l0, {==})), Tl.has(y0, Ma.XL(), l0, {==}), Tl.has(y0, Ma.XHi(), l0, {==}), Tl.has(y0, G.Watch(), l0, {==})), h)

def is.goto(+n: U32, +k: Me.St, +l: Tl.Long(k), h: Tl.Jump.says(n, k)) -> {Tl.D(k, Ma.Code()) == J.Goto() : U32}:
  match h:
    case Tuple{_, Tuple{b, _}}:
      Q.eq.of(Tl.D(k, Ma.Code()), J.Goto(), K.p2.fst({U32.is_eq(Tl.D(k, Ma.Code()), J.Goto()) == True{} : Bool}, {U32.is_eq(Tl.D(k, G.KL()), G.Bottom.bytes()) == True{} : Bool}, Tl.bottoms(n, k, l, b)))

# x: after the head, y: after the mark
def of(+n: U32, +x: Me.St, +l: Tl.Long(x), +h: Tl.Jump.says(n, Kd.Keys(n, Kd.Op(Vd.To(), n, x)))) -> Gc.And({Tl.D(x, Ma.Code()) == J.Goto() : U32}, Of(x, Kd.Op(Vd.To(), n, x))):
  +y = Kd.Op(Vd.To(), n, x)
  +ly = {Vd.len.op(Vd.To(), n, x, l) : Tl.Long(y)}
  +e = {Vd.stay(G.Group.op(Vd.To()), n, x, Ma.Code(), {==}) : {Tl.D(y, Ma.Code()) == Tl.D(x, Ma.Code()) : U32}}
  +cy = {Equal.trans(U32, Tl.D(y, Ma.Code()), Tl.D(Kd.Keys(n, y), Ma.Code()), J.Goto(), Equal.sym(U32, Tl.D(Kd.Keys(n, y), Ma.Code()), Tl.D(y, Ma.Code()), Vd.stay(L.Keys.code(), n, y, Ma.Code(), {==})), is.goto(n, Kd.Keys(n, y), Vd.len.keys(n, y, ly), h)) : {Tl.D(y, Ma.Code()) == J.Goto() : U32}}
  +bs = C.St.bs(y)
  (Equal.trans(U32, Tl.D(x, Ma.Code()), Tl.D(y, Ma.Code()), J.Goto(), Equal.sym(U32, Tl.D(y, Ma.Code()), Tl.D(x, Ma.Code()), e), cy),
    (%Vd.stay(G.Group.op(Vd.To()), n, x, Ma.XL(), {==}) : Facts(bs, _, Tl.D(x, Ma.XHi()), Tl.D(x, Ma.YL()));
      %Vd.stay(G.Group.op(Vd.To()), n, x, Ma.XHi(), {==}) : Facts(bs, Tl.D(y, Ma.XL()), _, Tl.D(x, Ma.YL()));
      %Vd.stay(G.Group.op(Vd.To()), n, x, Ma.YL(), {==}) : Facts(bs, Tl.D(y, Ma.XL()), Tl.D(y, Ma.XHi()), _);
      of.at(n, y, ly, cy, (%Vd.keys(n, y, ly, cy) : Tl.Jump.says(n, _); h))))

# The mark
# --------

def marks.of(+xs: List<&2, U32>, +v: Mm.Buffers, +xh: U32, +w: U32, h1: Has(xs, Ma.XHi(), xh), +h2: Has(xs, Ma.YL(), G.Bottom.bytes()), h3: Has(xs, G.Watch(), w), c: Hp.Ex(U32, z => R.Is(Vm.More(), xs, v, z))) -> Vm.Marks(xs, v):
  (+z, hz) = c
  +a = {Me.Bit(U32.is_eq(xh, 1920)) : U32}
  +b = {Me.Bit(U32.is_eq(G.Bottom.bytes(), w)) : U32}
  +m = {U32.or(b, 1) : U32}
  +k = {U32.or(a, m) : U32}
  (U32.or(k, z), (
    R.bin(Sh.Bin.or{}, Ma.Join(Ma.Eq(Ma.XH(), G.K(1920)), Ma.Join(Ma.Eq(Ma.Y(), G.V(G.Watch())), Ma.Eq(Ma.Y(), G.K(G.Bottom.bytes())))), Vm.More(), xs, v, k, z, U32.or(k, z),
      R.bin(Sh.Bin.or{}, Ma.Eq(Ma.XH(), G.K(1920)), Ma.Join(Ma.Eq(Ma.Y(), G.V(G.Watch())), Ma.Eq(Ma.Y(), G.K(G.Bottom.bytes()))), xs, v, a, m, k, R.bin(Sh.Bin.eq{}, Ma.XH(), G.K(1920), xs, v, xh, 1920, a, h1, {==}, {==}),
        R.bin(Sh.Bin.or{}, Ma.Eq(Ma.Y(), G.V(G.Watch())), Ma.Eq(Ma.Y(), G.K(G.Bottom.bytes())), xs, v, b, 1, m, R.bin(Sh.Bin.eq{}, Ma.Y(), G.V(G.Watch()), xs, v, G.Bottom.bytes(), w, b, h2, h3, {==}),
          R.bin(Sh.Bin.eq{}, Ma.Y(), G.K(G.Bottom.bytes()), xs, v, G.Bottom.bytes(), G.Bottom.bytes(), 1, h2, {==}, {==}), {==}), {==}), hz, {==}),
    Vm.some.x(k, z, Vm.some.y(a, m, Vm.some.y(b, 1, {==})))))

# What the kind gives
# -------------------

# q: the late value, k: the turns left
def Met(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +q: U32, +k: U32) -> Data:
  Gc.And(Gc.And(Lt.Returns(xs, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YHi()), q, k), {Me.Read(v, 1, Bo.Bottom.word()) == Some{T.D(xs, Ma.XL())} : Maybe<&2, U32>}),
    Gc.And(Hp.Ex(U32, g => Gc.And(Gc.And(R.Is(Pt.Mark(), xs, v, g), {U32.is_eq(g, 0) == False{} : Bool}), J.Runs(G.Group.op(Vd.To()), xs, v, Pt.On(xs, g), v))), Qu.Said(n, Kd.Op(Vd.To(), n, Kd.Fetched(n, Me.St{vs, bs})))))

# what the kind says after the head, as Vd.Value
def Value(+n: U32, +x: Me.St) -> Data:
  +y = Kd.Op(Vd.To(), n, x)
  Gc.And(Gc.And({Tl.D(x, Ma.Code()) == J.Goto() : U32}, Of(x, y)), Gc.And({L.Is(G.Safe(), n, y) == True{} : Bool}, Qu.Said(n, y)))

def value(+n: U32, +x: Me.St, +l: Tl.Long(x), h: Tl.Op.says(Ma.Op.goto_one{}, n, x)) -> Value(n, x):
  match h:
    case Tuple{_, Tuple{_, Tuple{sa, Tuple{Tuple{du, so}, Tuple{Tuple{le, la}, j}}}}}:
      (of(n, x, l, j), (sa, (du, (so, (le, la)))))

def closed(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +b1: Mm.Buffers, +start: U32, +size: Nat, +q: U32, +k: U32, +s: V.Sees(xs, v, b1, start, size), +r: Le.Room(xs), +hc: Has(xs, Ma.Code(), J.Goto()), +h2: Has(xs, Ma.YL(), G.Bottom.bytes()), +h3: Has(xs, Ma.YHi(), T.D(xs, Ma.YHi())),
  +fl: Has(xs, G.Fail(), 0), +la: Has(xs, G.Late.var(), q), +le: Has(xs, Ma.Left(), k), +sp: Has(xs, Ma.Sp(), 1), +nl: {J.Jump.learns(q, k) == False{} : Bool}, +ev: {U32.and(q, 1) == 0 : U32}, +no: {U32.is_eq(T.D(xs, Ma.XHi()), 1920) == False{} : Bool},
  +rd: {Me.Read(C.St.bs(Kd.Op(Vd.To(), n, Me.St{xs, b1})), 1, Bo.Bottom.word()) == Some{T.D(xs, Ma.XL())} : Maybe<&2, U32>}, sd: Qu.Said(n, Kd.Op(Vd.To(), n, Kd.Fetched(n, Me.St{vs, bs}))), mk: Vm.Marks(xs, v)) -> Met(n, vs, v, xs, bs, q, k):
  match mk:
    case Tuple{+g, Tuple{+hm, +gn}}:
      +run = {Vm.marked(xs, v, g, T.D(xs, Ma.YHi()), r, h3, hm, gn) : J.Runs(G.Group.op(Vd.To()), xs, v, Pt.On(xs, g), v)}
      ((((hc, (T.held(xs, Ma.XL(), r, {==}), (T.held(xs, Ma.XHi(), r, {==}), (h2, h3)))), ((la, (le, (sp, fl))), (no, (nl, ev)))),
          Vm.word(n, xs, b1, v, Pt.On(xs, g), start, size, Bo.Bottom.word(), T.D(xs, Ma.XL()), V.does(G.Group.op(Vd.To()), n, xs, v, b1, Pt.On(xs, g), v, start, size, {==}, s, run), rd)), ((g, ((hm, gn), run)), sd))

def met.of(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +b1: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +q: U32, +k: U32, +l: Pt.Long(xs), +hw: Has(xs, G.Vars(), w), +fl: Has(xs, G.Fail(), 0), +la: Has(xs, G.Late.var(), q), +le: Has(xs, Ma.Left(), k), +nl: {J.Jump.learns(q, k) == False{} : Bool}, +ev: {U32.and(q, 1) == 0 : U32}, +s: V.Sees(xs, v, b1, start, size),
  sd: Qu.Said(n, Kd.Op(Vd.To(), n, Kd.Fetched(n, Me.St{vs, bs}))), h: Value(n, Me.St{xs, b1})) -> Met(n, vs, v, xs, bs, q, k):
  match h:
    case Tuple{Tuple{+hc, Tuple{+no, Tuple{+yb, +rd}}}, Tuple{+sa, _}}:
      +r = {T.room(xs, l) : Le.Room(xs)}
      +x = {Me.St{xs, b1} : Me.St}
      +h2 = {(%yb : Has(xs, Ma.YL(), _); T.held(xs, Ma.YL(), r, {==})) : Has(xs, Ma.YL(), G.Bottom.bytes())}
      +mk = {marks.of(xs, v, T.D(xs, Ma.XHi()), T.D(xs, G.Watch()), T.held(xs, Ma.XHi(), r, {==}), h2, T.held(xs, G.Watch(), r, {==}), Vm.viewed(Vm.More(), n, xs, b1, v, As.value(Vm.More(), n, xs, b1, v, w, r, hw, {==}))) : Vm.Marks(xs, v)}
      closed(n, vs, v, xs, bs, b1, start, size, q, k, s, r, (%hc : Has(xs, Ma.Code(), _); T.held(xs, Ma.Code(), r, {==})), h2, T.held(xs, Ma.YHi(), r, {==}), fl, la, le, Vm.safe(n, x, l, sa), nl, ev, no, rd, sd, mk)

def said.of(+n: U32, +x: Me.St, h: Value(n, x)) -> Qu.Said(n, Kd.Op(Vd.To(), n, x)):
  match h:
    case Tuple{_, Tuple{_, q}}:
      q

def met.head(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +q: U32, +k: U32, +l: Pt.Long(xs), +hw: Has(xs, G.Vars(), w), +fl: Has(xs, G.Fail(), 0), +la: Has(xs, G.Late.var(), q), +le: Has(xs, Ma.Left(), k), +nl: {J.Jump.learns(q, k) == False{} : Bool}, +ev: {U32.and(q, 1) == 0 : U32}, e: V.Ended(L.Fetch.code(), n, vs, bs, xs, v, start, size),
  +h: Value(n, Kd.Fetched(n, Me.St{vs, bs}))) -> Met(n, vs, v, xs, bs, q, k):
  match e:
    case Tuple{+b1, Tuple{+a, +s}}:
      met.of(n, vs, v, xs, bs, b1, start, size, w, q, k, l, hw, fl, la, le, nl, ev, s, said.of(n, Kd.Fetched(n, Me.St{vs, bs}), h), (%V.from(L.Fetch.code(), n, Me.St{vs, bs}, Me.St{xs, b1}, Me.St{vs, bs}, a) : Value(n, _); h))

def value.from(+n: U32, +x: Me.St, +l: Tl.Long(x), +e: {L.Deed.of(n, x) == L.Deed.last{} : L.Deed}) -> Value(n, Kd.Fetched(n, x)):
  value(n, Kd.Fetched(n, x), Tl.len(L.Fetch.code(), n, x, l), K.p2.snd({L.Is(G.V(G.Fail()), n, L.From(L.Run(Pa.Pass(), n, x), x)) == False{} : Bool}, Tl.Op.says(Ma.Op.goto_one{}, n, Tl.Fetched(n, x)), Tl.returns(n, x, l, e)))

# LEMMA. nl, ev: no walk down the stack is to begin, and no late value is there
def met(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +q: U32, +k: U32, +l: Pt.Long(vs), +hw: Has(vs, G.Vars(), w), +fl: Has(vs, G.Fail(), 0), +la: Has(vs, G.Late.var(), q), +le: Has(vs, Ma.Left(), k), +nl: {J.Jump.learns(q, k) == False{} : Bool}, +ev: {U32.and(q, 1) == 0 : U32}, s: V.Sees(vs, v, bs, start, size),
  +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +jx: J.Sets(vs, xs, Pt.Head.vars()), +e: {L.Deed.of(n, Me.St{vs, bs}) == L.Deed.last{} : L.Deed}) -> Met(n, vs, v, xs, bs, q, k):
  +r = {T.room(vs, l) : Le.Room(vs)}
  +hv = Pt.Head.vars()
  met.head(n, vs, v, xs, bs, start, size, w, q, k, Jo.long.sets(vs, xs, hv, l, jx), T.sets.stay(vs, xs, hv, G.Vars(), w, r, {==}, jx, hw), T.sets.stay(vs, xs, hv, G.Fail(), 0, r, {==}, jx, fl), T.sets.stay(vs, xs, hv, G.Late.var(), q, r, {==}, jx, la), T.sets.stay(vs, xs, hv, Ma.Left(), k, r, {==}, jx, le), nl, ev,
    V.does(L.Fetch.code(), n, vs, v, bs, xs, v, start, size, {==}, s, head), value.from(n, Me.St{vs, bs}, l, e))
