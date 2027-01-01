# What the kinds leaves and parks say of the jump
# ================================================
#
# Such a jump goes on under a frame, and the lane is in the frame of its last entry (Join). So it has a mark, whatever else there is to do. LEMMA say: from the answers of ./lanes_kind_leaves.bend to what ./lanes_leaves_before.bend asks where Jumps begins,
# for each of the three jumps. Asked of the state: Join is 1, the frame is in the buffer, and it is not the bottom frame.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_joins.bend as Jo
import ./lanes_lane.bend as L
import ./lanes_kinds.bend as Kd
import ./lanes_kind_leaves.bend as Ck
import ./lanes_turn_last.bend as Tl
import ./lanes_turn_marked.bend as Tm
import ./lanes_value_deed.bend as Vd
import ./lanes_value_met.bend as Vm
import ./lanes_asks_plain.bend as As
import ./lanes_on_view.bend as V
import ./lanes_pops_turn.bend as Pt
import ./lanes_pass_behind.bend as Bh
import ./lanes_jump_steps.bend as Js
import ./lanes_call_mark.bend as Cm
import ./lanes_notes_kind.bend as Nk
import ./lanes_leaves_before.bend as Lb
import ./lanes_leaves_pass.bend as Lp

def Vals() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# The mark
# --------

def Rest() -> Sh.Exp:
  Ma.Join(G.V(G.Late.var()), Ma.Join(G.Due(), G.Soon()))

# what else the operation o asks
def Also(o: Bh.Jump) -> Sh.Exp:
  match o:
    case Bh.Jump.goto{}:
      Ma.Join(Ma.Eq(Ma.XH(), G.K(1920)), Ma.Join(Ma.Eq(Ma.Y(), G.V(G.Watch())), Ma.Eq(Ma.Y(), G.K(G.Bottom.bytes()))))
    case _:
      G.K(0)

def also(o: Bh.Jump, +n: U32, +xs: Vals(), +b1: Mm.Buffers, +v: Mm.Buffers, +w: U32, +r: Le.Room(xs), +hw: S.Vars.has(xs, G.Vars(), w)) -> Hp.Ex(U32, z => R.Is(Also(o), xs, v, z)):
  match o:
    case Bh.Jump.one{}:
      (0, {==})
    case Bh.Jump.two{}:
      (0, {==})
    case Bh.Jump.goto{}:
      Vm.viewed(Also(Bh.Jump.goto{}), n, xs, b1, v, As.value(Also(Bh.Jump.goto{}), n, xs, b1, v, w, r, hw, {==}))

def run(o: Bh.Jump, +xs: Vals(), +v: Mm.Buffers, +g: U32, +r: Le.Room(xs), +hg: R.Is(Ma.Join(Also(o), Ma.Join(G.V(G.Join()), Rest())), xs, v, g), +no: {U32.is_eq(g, 0) == False{} : Bool}) -> J.Runs(Bh.Op(o), xs, v, Pt.On(xs, g), v):
  match o hg:
    case Bh.Jump.one{} +h:
      Tm.marked(Ma.Op.jump_one{}, Ma.X(), Ma.XH(), G.K(0), 0, 0, xs, v, g, Me.Bit(J.Jump.is_frame(T.D(xs, Ma.XHi()))), Le.there(xs, G.Goes(), r, {==}), h, Cm.high(Ma.XHi(), Pt.On(xs, g), v, T.D(xs, Ma.XHi()), Cm.put(xs, g, Ma.XHi(), T.D(xs, Ma.XHi()), {==}, T.held(xs, Ma.XHi(), r, {==}))), no)
    case Bh.Jump.two{} +h:
      Tm.marked(Ma.Op.jump_two{}, Ma.Y(), Ma.YH(), G.K(0), 0, 0, xs, v, g, Me.Bit(J.Jump.is_frame(T.D(xs, Ma.YHi()))), Le.there(xs, G.Goes(), r, {==}), h, Cm.high(Ma.YHi(), Pt.On(xs, g), v, T.D(xs, Ma.YHi()), Cm.put(xs, g, Ma.YHi(), T.D(xs, Ma.YHi()), {==}, T.held(xs, Ma.YHi(), r, {==}))), no)
    case Bh.Jump.goto{} +h:
      Vm.marked(xs, v, g, T.D(xs, Ma.YHi()), r, T.held(xs, Ma.YHi(), r, {==}), h, no)

def mark.of(+o: Bh.Jump, +xs: Vals(), +v: Mm.Buffers, +r: Le.Room(xs), +hj: S.Vars.has(xs, G.Join(), 1), a: Hp.Ex(U32, z => R.Is(Also(o), xs, v, z)), b: Hp.Ex(U32, z => R.Is(Rest(), xs, v, z))) -> Cm.Marks(o, xs, v):
  match a b:
    case Tuple{+x, +hx} Tuple{+z, +hz}:
      +gm = {U32.or(x, U32.or(1, z)) : U32}
      +nz = {Vm.some.y(x, U32.or(1, z), Vm.some.x(1, z, {==})) : {U32.is_eq(gm, 0) == False{} : Bool}}
      (gm, (run(o, xs, v, gm, r, R.bin(Sh.Bin.or{}, Also(o), Ma.Join(G.V(G.Join()), Rest()), xs, v, x, U32.or(1, z), gm, hx, R.bin(Sh.Bin.or{}, G.V(G.Join()), Rest(), xs, v, 1, z, U32.or(1, z), hj, hz, {==}), {==}), nz), Cm.ne(gm, nz)))

# LEMMA. xs: after the head of the turn
def mark(+o: Bh.Jump, +n: U32, +xs: Vals(), +b1: Mm.Buffers, +v: Mm.Buffers, +w: U32, +r: Le.Room(xs), +hw: S.Vars.has(xs, G.Vars(), w), +hj: S.Vars.has(xs, G.Join(), 1)) -> Cm.Marks(o, xs, v):
  mark.of(o, xs, v, r, hj, also(o, n, xs, b1, v, w, r, hw), Vm.viewed(Rest(), n, xs, b1, v, As.value(Rest(), n, xs, b1, v, w, r, hw, {==})))

# With the mark
# -------------

def unset(+xs: Vals(), +g: U32, +i: U32, +n: {U32.is_eq(G.Goes(), i) == False{} : Bool}) -> {T.D(Pt.On(xs, g), i) == T.D(xs, i) : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Me.At(U32, Pt.On(xs, g), i, 0), Me.At(U32, xs, i, 0), Le.with.other(xs, G.Goes(), i, 0, g, n))

def Foot(+xs: Vals()) -> U32:
  J.Jump.word(T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.YL()))

def Top(+xs: Vals()) -> U32:
  J.Jump.word(T.D(xs, Ma.Code()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YHi()))

def and.no(a: Bool, b: Bool, +e: {b == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a b e:
    case True{} _ e1:
      e1
    case False{} _ _:
      {==}

# no return from a collection
def collected(b: Bool, +n: U32, +zs: Vals(), +bs: Mm.Buffers, +c: U32, +xh: U32, +l: Tl.Long(Me.St{zs, bs}), +e: {J.Jump.is_goto(c) == b : Bool}, +hc: S.Vars.has(zs, Ma.Code(), c), +hx: S.Vars.has(zs, Ma.XHi(), xh), +no: {Kd.Collected(n, Me.St{zs, bs}) == False{} : Bool}) -> {Bool.and(b, U32.is_eq(xh, 1920)) == False{} : Bool}:
  match b:
    case True{}:
      +z = Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(Ma.XH(), G.K(1920)))
      Vd.same(L.Is(z, n, Me.St{zs, bs}), U32.is_eq(xh, 1920), False{}, Vd.bit(z, n, Me.St{zs, bs}, U32.is_eq(xh, 1920), l, Vd.with.goto(Ma.XHi(), 1920, n, zs, bs, xh, (%{Q.eq.of(c, J.Goto(), e) : {c == J.Goto() : U32}} : S.Vars.has(zs, Ma.Code(), _); hc), hx)), no)
    case False{}:
      {==}

# no return to the function of the frame
def back.if(q: Bool, +n: U32, +zs: Vals(), +bs: Mm.Buffers, +g0: U32, +l: Tl.Long(Me.St{zs, bs}), +c: {T.D(zs, Ma.Code()) == J.Goto() : U32}, +e: {U32.is_eq(g0, T.D(zs, Ma.XL())) == q : Bool}, +rd: {Me.Read(bs, 1, U32.shrn(T.D(zs, Ma.YL()), 2n)) == Some{g0} : Maybe<&2, U32>}, +no: {Kd.Return(n, Kd.Keys(n, Me.St{zs, bs})) == False{} : Bool}) -> {q == False{} : Bool}:
  match q:
    case True{}:
      Equal.trans(Bool, True{}, Kd.Return(n, Kd.Keys(n, Me.St{zs, bs})), False{}, Equal.sym(Bool, Kd.Return(n, Kd.Keys(n, Me.St{zs, bs})), True{},
        Nk.back.at(n, Me.St{zs, bs}, l, c, (%{Q.eq.of(g0, T.D(zs, Ma.XL()), e) : {g0 == T.D(zs, Ma.XL()) : U32}} : {Me.Read(bs, 1, U32.shrn(T.D(zs, Ma.YL()), 2n)) == Some{_} : Maybe<&2, U32>}; rd))), no)
    case False{}:
      {==}

def back(b: Bool, +n: U32, +zs: Vals(), +bs: Mm.Buffers, +g0: U32, +l: Tl.Long(Me.St{zs, bs}), +e: {J.Jump.is_goto(T.D(zs, Ma.Code())) == b : Bool}, +rd: {Me.Read(bs, 1, U32.shrn(Foot(zs), 2n)) == Some{g0} : Maybe<&2, U32>}, +no: {Kd.Return(n, Kd.Keys(n, Me.St{zs, bs})) == False{} : Bool}) -> {Bool.and(b, U32.is_eq(g0, T.D(zs, Ma.XL()))) == False{} : Bool}:
  match b:
    case True{}:
      +c = {Q.eq.of(T.D(zs, Ma.Code()), J.Goto(), e) : {T.D(zs, Ma.Code()) == J.Goto() : U32}}
      back.if(U32.is_eq(g0, T.D(zs, Ma.XL())), n, zs, bs, g0, l, c, {==}, (%c : {Me.Read(bs, 1, U32.shrn(J.Jump.word(_, T.D(zs, Ma.XL()), T.D(zs, Ma.YL())), 2n)) == Some{g0} : Maybe<&2, U32>}; rd), no)
    case False{}:
      {==}

# What comes out
# --------------

def The(+xs: Vals(), +g0: U32, +q: U32, +k: U32) -> Lb.Ins:
  Lb.Ins.ins{T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), g0, q, k}

def Said(+o: Bh.Jump, +xs: Vals(), +v: Mm.Buffers, +g0: U32, +q: U32, +k: U32) -> Data:
  Hp.Ex(U32, g => Gc.And(Gc.And(J.Runs(Bh.Op(o), xs, v, Pt.On(xs, g), v), {U32.is_ne(g, 0) == True{} : Bool}), Gc.And(S.Vars.has(xs, Ma.Sp(), 1), Gc.And(Lb.Has(The(xs, g0, q, k), Lp.On.start(xs, g)), Lb.Under(The(xs, g0, q, k), v)))))

# a variable that neither the mark nor the start of Jumps sets
def kept(+xs: Vals(), +g: U32, +i: U32, +x: U32, +r: Le.Room(xs), +n: {U32.is_eq(G.Goes(), i) == False{} : Bool}, +m: {U32.is_eq(G.Taken(), i) == False{} : Bool}, h: S.Vars.has(xs, i, x)) -> S.Vars.has(Lp.On.start(xs, g), i, x):
  +ys = {Pt.On(xs, g) : Vals()}
  +zs = {Me.With(U32, ys, G.Taken(), 0, 0) : Vals()}
  Vd.over(zs, G.Goes(), 0, i, x, n, Vd.over(ys, G.Taken(), 0, i, x, m, Cm.put(xs, g, i, x, n, h)))

def held(+xs: Vals(), +g: U32, +i: U32, +r: Le.Room(xs), +o: Le.Yes(Le.Ok(i)), +n: {U32.is_eq(G.Goes(), i) == False{} : Bool}, +m: {U32.is_eq(G.Taken(), i) == False{} : Bool}) -> S.Vars.has(Lp.On.start(xs, g), i, T.D(xs, i)):
  kept(xs, g, i, T.D(xs, i), r, n, m, T.held(xs, i, r, o))

def has(+xs: Vals(), +g: U32, +g0: U32, +q: U32, +k: U32, +r: Le.Room(xs), +hq: S.Vars.has(xs, G.Late.var(), q), +hk: S.Vars.has(xs, Ma.Left(), k)) -> Lb.Has(The(xs, g0, q, k), Lp.On.start(xs, g)):
  ((held(xs, g, Ma.Code(), r, {==}, {==}, {==}), (held(xs, g, Ma.XL(), r, {==}, {==}, {==}), (held(xs, g, Ma.XHi(), r, {==}, {==}, {==}), (held(xs, g, Ma.YL(), r, {==}, {==}, {==}), held(xs, g, Ma.YHi(), r, {==}, {==}, {==}))))),
    (held(xs, g, Ma.PD(), r, {==}, {==}, {==}), (kept(xs, g, G.Late.var(), q, r, {==}, {==}, hq), kept(xs, g, Ma.Left(), k, r, {==}, {==}, hk))))

# the kind, with the state after the mark
def under(+k: Bool, +n: U32, +xs: Vals(), +g: U32, +b2: Mm.Buffers, +v: Mm.Buffers, +g0: U32, +q: U32, +u: U32, +l: Tl.Long(Me.St{Pt.On(xs, g), b2}), +r: Le.Room(Pt.On(xs, g)), +sb: {Mm.Buffers.at(v, 1) == Mm.Buffers.at(b2, 1) : Maybe<&2, Mm.Buffer>}, +nl: {J.Jump.learns(q, u) == False{} : Bool}, +nb: {U32.is_eq(Foot(xs), G.Bottom.bytes()) == False{} : Bool},
  +r0: {Me.Read(v, 1, U32.shrn(Foot(xs), 2n)) == Some{g0} : Maybe<&2, U32>}, m: Ck.Marked(k, n, Me.St{Pt.On(xs, g), b2})) -> Gc.And({T.D(xs, Ma.Sp()) == 1 : U32}, Lb.Under(The(xs, g0, q, u), v)):
  match m:
    case Tuple{_, Tuple{+s, Tuple{_, Tuple{+co, Tuple{_, Tuple{+fr, Tuple{+re, _}}}}}}}:
      +zs = {Pt.On(xs, g) : Vals()}
      +y = {Me.St{zs, b2} : Me.St}
      +c = {T.D(xs, Ma.Code()) : U32}
      +ec = {unset(xs, g, Ma.Code(), {==}) : {T.D(zs, Ma.Code()) == c : U32}}
      +e1 = {unset(xs, g, Ma.XL(), {==}) : {T.D(zs, Ma.XL()) == T.D(xs, Ma.XL()) : U32}}
      +e2 = {unset(xs, g, Ma.XHi(), {==}) : {T.D(zs, Ma.XHi()) == T.D(xs, Ma.XHi()) : U32}}
      +e3 = {unset(xs, g, Ma.YL(), {==}) : {T.D(zs, Ma.YL()) == T.D(xs, Ma.YL()) : U32}}
      +e4 = {unset(xs, g, Ma.YHi(), {==}) : {T.D(zs, Ma.YHi()) == T.D(xs, Ma.YHi()) : U32}}
      +us = {[Le.Known{G.KF(), Nk.At(y)}, Le.Known{G.KH(), Nk.High(y)}, Le.Known{G.KL(), Nk.Low(y)}] : Le.Sets()}
      +ks = {Nk.Keyed(zs, Nk.Low(y), Nk.High(y), Nk.At(y)) : Vals()}
      +ek = {Nk.keys(n, y, l) : {Kd.Keys(n, y) == Me.St{ks, b2} : Me.St}}
      +rb = {(%sb : {Maybe.bind(&2, Mm.Buffer, U32, _, d => Me.Read.of(d, U32.shrn(Foot(xs), 2n))) == Some{g0} : Maybe<&2, U32>}; r0) : {Me.Read(b2, 1, U32.shrn(Foot(xs), 2n)) == Some{g0} : Maybe<&2, U32>}}
      +a1 = {collected(J.Jump.is_goto(c), n, ks, b2, c, T.D(xs, Ma.XHi()), Nk.long(zs, b2, Nk.Low(y), Nk.High(y), Nk.At(y), l), {==}, (%ec : S.Vars.has(ks, Ma.Code(), _); Le.knows(us, zs, Ma.Code(), T.D(zs, Ma.Code()), r, {==}, T.held(zs, Ma.Code(), r, {==}))),
        (%e2 : S.Vars.has(ks, Ma.XHi(), _); Le.knows(us, zs, Ma.XHi(), T.D(zs, Ma.XHi()), r, {==}, T.held(zs, Ma.XHi(), r, {==}))), (%ek : {Kd.Collected(n, _) == False{} : Bool}; co)) : {Bool.and(J.Jump.is_goto(c), U32.is_eq(T.D(xs, Ma.XHi()), 1920)) == False{} : Bool}}
      +ew = {(%Equal.sym(U32, T.D(zs, Ma.Code()), c, ec) : {J.Jump.word(_, T.D(zs, Ma.XL()), T.D(zs, Ma.YL())) == Foot(xs) : U32}; %Equal.sym(U32, T.D(zs, Ma.XL()), T.D(xs, Ma.XL()), e1) : {J.Jump.word(c, _, T.D(zs, Ma.YL())) == Foot(xs) : U32}; %Equal.sym(U32, T.D(zs, Ma.YL()), T.D(xs, Ma.YL()), e3) : {J.Jump.word(c, T.D(xs, Ma.XL()), _) == Foot(xs) : U32}; {==}) : {Foot(zs) == Foot(xs) : U32}}
      +a4 = {(%ec : {Bool.and(J.Jump.is_goto(_), U32.is_eq(g0, T.D(xs, Ma.XL()))) == False{} : Bool}; %e1 : {Bool.and(J.Jump.is_goto(T.D(zs, Ma.Code())), U32.is_eq(g0, _)) == False{} : Bool}; back(J.Jump.is_goto(T.D(zs, Ma.Code())), n, zs, b2, g0, l, {==}, (%Equal.sym(U32, Foot(zs), Foot(xs), ew) : {Me.Read(b2, 1, U32.shrn(_, 2n)) == Some{g0} : Maybe<&2, U32>}; rb), re)) : {Bool.and(J.Jump.is_goto(c), U32.is_eq(g0, T.D(xs, Ma.XL()))) == False{} : Bool}}
      +a3 = {(%ec : {J.Jump.is_frame(J.Jump.word(_, T.D(xs, Ma.XHi()), T.D(xs, Ma.YHi()))) == True{} : Bool}; %e2 : {J.Jump.is_frame(J.Jump.word(T.D(zs, Ma.Code()), _, T.D(xs, Ma.YHi()))) == True{} : Bool}; %e4 : {J.Jump.is_frame(J.Jump.word(T.D(zs, Ma.Code()), T.D(zs, Ma.XHi()), _)) == True{} : Bool}; Nk.frame(n, y, l, fr)) : {J.Jump.is_frame(Top(xs)) == True{} : Bool}}
      (Equal.trans(U32, T.D(xs, Ma.Sp()), T.D(zs, Ma.Sp()), 1, Equal.sym(U32, T.D(zs, Ma.Sp()), T.D(xs, Ma.Sp()), unset(xs, g, Ma.Sp(), {==})), Q.eq.of(T.D(zs, Ma.Sp()), 1, Vd.is.eq(Ma.Sp(), 1, n, y, l, {==}, True{}, s))),
        ((a1, and.no(J.Jump.is_goto(c), U32.is_eq(Foot(xs), G.Bottom.bytes()), nb)), ((a3, a4), (r0, nl))))

def said(+k: Bool, +o: Bh.Jump, +n: U32, +xs: Vals(), +b1: Mm.Buffers, +v: Mm.Buffers, +start: U32, +size: Nat, +g0: U32, +q: U32, +u: U32, +g: U32, +l: Pt.Long(xs), +hq: S.Vars.has(xs, G.Late.var(), q), +hk: S.Vars.has(xs, Ma.Left(), u), +nl: {J.Jump.learns(q, u) == False{} : Bool}, +nb: {U32.is_eq(Foot(xs), G.Bottom.bytes()) == False{} : Bool}, +r0: {Me.Read(v, 1, U32.shrn(Foot(xs), 2n)) == Some{g0} : Maybe<&2, U32>},
  +rn: J.Runs(Bh.Op(o), xs, v, Pt.On(xs, g), v), +ne: {U32.is_ne(g, 0) == True{} : Bool}, +m: Ck.Marked(k, n, Kd.Op(Bh.Jump.op(o), n, Me.St{xs, b1})), h: V.Ended(Bh.Op(o), n, xs, b1, Pt.On(xs, g), v, start, size)) -> Said(o, xs, v, g0, q, u):
  match h:
    case Tuple{+b2, Tuple{+a, +s}}:
      +r = {T.room(xs, l) : Le.Room(xs)}
      +zs = {Pt.On(xs, g) : Vals()}
      +lz = {Jo.long.sets(xs, zs, [G.Goes()], l, Pt.on(xs, g)) : Tl.Long(Me.St{zs, b2})}
      +e = {V.from(Bh.Op(o), n, Me.St{xs, b1}, Me.St{zs, b2}, Me.St{xs, b1}, a) : {Kd.Op(Bh.Jump.op(o), n, Me.St{xs, b1}) == Me.St{zs, b2} : Me.St}}
      +w = {under(k, n, xs, g, b2, v, g0, q, u, lz, T.room(zs, lz), Vm.shared(zs, v, b2, start, size, s), nl, nb, r0, (%e : Ck.Marked(k, n, _); m)) : Gc.And({T.D(xs, Ma.Sp()) == 1 : U32}, Lb.Under(The(xs, g0, q, u), v))}
      (g, ((rn, ne), ((%{K.p2.fst({T.D(xs, Ma.Sp()) == 1 : U32}, Lb.Under(The(xs, g0, q, u), v), w) : {T.D(xs, Ma.Sp()) == 1 : U32}} : S.Vars.has(xs, Ma.Sp(), _); T.held(xs, Ma.Sp(), r, {==})), (has(xs, g, g0, q, u, r, hq, hk), K.p2.snd({T.D(xs, Ma.Sp()) == 1 : U32}, Lb.Under(The(xs, g0, q, u), v), w)))))

def say.of(+k: Bool, +o: Bh.Jump, +n: U32, +xs: Vals(), +b1: Mm.Buffers, +v: Mm.Buffers, +start: U32, +size: Nat, +g0: U32, +q: U32, +u: U32, +l: Pt.Long(xs), +hq: S.Vars.has(xs, G.Late.var(), q), +hk: S.Vars.has(xs, Ma.Left(), u), +nl: {J.Jump.learns(q, u) == False{} : Bool}, +nb: {U32.is_eq(Foot(xs), G.Bottom.bytes()) == False{} : Bool}, +r0: {Me.Read(v, 1, U32.shrn(Foot(xs), 2n)) == Some{g0} : Maybe<&2, U32>},
  s: V.Sees(xs, v, b1, start, size), +h: Ck.Marked(k, n, Kd.Op(Bh.Jump.op(o), n, Me.St{xs, b1})), m: Cm.Marks(o, xs, v)) -> Said(o, xs, v, g0, q, u):
  (+g, (+rn, +ne)) = m
  said(k, o, n, xs, b1, v, start, size, g0, q, u, g, l, hq, hk, nl, nb, r0, rn, ne, h, V.does(Bh.Op(o), n, xs, v, b1, Pt.On(xs, g), v, start, size, Js.local(o), s, rn))

# LEMMA. xs: after the head, b1: the buffers there. q: the late value, u: the turns left, g0: the first word of the frame
def say(+k: Bool, +o: Bh.Jump, +n: U32, +xs: Vals(), +b1: Mm.Buffers, +v: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +g0: U32, +q: U32, +u: U32, +l: Pt.Long(xs), +hw: S.Vars.has(xs, G.Vars(), w), +hj: S.Vars.has(xs, G.Join(), 1), +hq: S.Vars.has(xs, G.Late.var(), q), +hk: S.Vars.has(xs, Ma.Left(), u), +nl: {J.Jump.learns(q, u) == False{} : Bool}, +nb: {U32.is_eq(Foot(xs), G.Bottom.bytes()) == False{} : Bool}, +r0: {Me.Read(v, 1, U32.shrn(Foot(xs), 2n)) == Some{g0} : Maybe<&2, U32>},
  s: V.Sees(xs, v, b1, start, size), h: Ck.By(k, Bh.Jump.op(o), n, Me.St{xs, b1})) -> Said(o, xs, v, g0, q, u):
  (_, +m) = h
  say.of(k, o, n, xs, b1, v, start, size, g0, q, u, l, hq, hk, nl, nb, r0, s, m, mark(o, n, xs, b1, v, w, T.room(xs, l), hw, hj))

# which of the three jumps it is
def Which(+k: Bool, +n: U32, +x: Me.St) -> Data:
  Hp.Ex(Bh.Jump, o => Ck.By(k, Bh.Jump.op(o), n, x))

def which(+k: Bool, +n: U32, +x: Me.St, h: Ck.Jumps(k, n, x)) -> Which(k, n, x):
  match h:
    case Inl{a}:
      (Bh.Jump.one{}, a)
    case Inr{Inl{a}}:
      (Bh.Jump.two{}, a)
    case Inr{Inr{a}}:
      (Bh.Jump.goto{}, a)
