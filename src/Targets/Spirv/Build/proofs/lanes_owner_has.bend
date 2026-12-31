# What the variables of the first lane are when it decides
# =========================================================
#
# Known and Fresh of ./lanes_lane.bend for the lane 0, as the lists that the laws on the pass ask for: Start of ./lanes_owner_opens.bend, Old of ./lanes_first_knows.bend, and Has of ./lanes_owner_saved.bend. The words that they name are links
# of the slice, which are premises here. A variable that no clause says anything of has the value that it has (D of ./lanes_steps.bend).

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ./lanes_code_says.bend as St
import ./lanes_first_knows.bend as Fk
import ./lanes_first_vars.bend as Fv
import ./lanes_lane.bend as La
import ./lanes_lane_quiet.bend as Lq
import ./lanes_main.bend as M
import ./lanes_make_numbers.bend as Mn
import ./lanes_now.bend as N
import ./lanes_owner_opens.bend as Oo
import ./lanes_owner_saved.bend as Os
import ./lanes_state.bend as S
import ./lanes_steps.bend as T

def Xs() -> Data:
  List<&2, U32>

def V(+vs: Xs(), +i: U32) -> U32:
  T.D(vs, i)

# how many variables there are, and which lanes
def Knows(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  La.Known(La.Here{t, d, 0n, w0, most, a, j, b0}, Me.St{vs, bs})

def Fresh(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Gc.And(La.Var(Me.St{vs, bs}, G.Stage(), 9), Gc.And(La.Var(Me.St{vs, bs}, Ma.Run(), 1), La.Fresh(La.Here{t, d, 0n, w0, most, a, j, b0}, Me.St{vs, bs})))

def room.of(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, h: Knows(t, d, w0, most, a, j, b0, vs, bs)) -> Le.Enough(vs):
  match h:
    case (_, (_, (_, (_, e)))):
      Lq.enough(d, vs, e)

# LEMMA
def room(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, h: Knows(t, d, w0, most, a, j, b0, vs, bs)) -> L.Room(vs):
  Le.room(vs, room.of(t, d, w0, most, a, j, b0, vs, bs, h))

# The links that the variables come from
# --------------------------------------

# tn: the turns of a dispatch. b: the bank that the lane reads. m: the mode. pk: whether it has parked its place. cl: the class of the pieces. g: the checkpoint
def Words(+bs: Mm.Buffers, +two: Nat, +tn: U32, +bk: U32, +m: U32, +pk: U32, +cl: U32, +g: U32) -> Data:
  Gc.And(Gc.And({Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}),
    Gc.And(S.Link.is(bs, two, G.At.parity(), bk), Gc.And(S.Link.is(bs, two, G.At.mode(), m), Gc.And(S.Link.is(bs, two, G.At.park(), pk), Gc.And(S.Link.is(bs, two, G.At.class(), cl), Gc.And(S.Link.is(bs, two, G.At.ground(), g), Mn.Class(cl)))))))

# the turns of the dispatch, and that the lane is one of the group
def turns(+vs: Xs(), +bs: Mm.Buffers, +tn: U32, +r: L.Room(vs), +c: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, h: St.Says(La.Fixed.code(), 0, vs, bs)) -> Gc.And(Bt.Vars.has(vs, G.Turns(), tn), Bt.Vars.has(vs, G.On(), 1)):
  match h:
    case (_, (_, (a, (_, (_, (b, _)))))):
      (Fv.value(G.Turns(), Sh.Exp.at{0, Ma.K(2)}, 0, Nil{}, vs, bs, tn, r, {==}, Unit{}, c, a), Fv.value(G.On(), G.K(1), 0, Nil{}, vs, bs, 1, r, {==}, Unit{}, {==}, b))

# all of them
def All(+two: Nat, +tn: U32, +bk: U32, +m: U32, +pk: U32, +cl: U32, +g: U32, +vs: Xs()) -> Data:
  Gc.And(L.Has.all(Fv.Own(two), vs), Gc.And(Gc.And(Bt.Vars.has(vs, G.Turns(), tn), Bt.Vars.has(vs, G.On(), 1)), Gc.And(L.Has.all(Fv.Mode.vars(bk, m, pk, cl), vs), Bt.Vars.has(vs, G.Early.var(), g))))

def all.of(+two: Nat, +tn: U32, +bk: U32, +m: U32, +pk: U32, +cl: U32, +g: U32, +vs: Xs(), +bs: Mm.Buffers, +r: L.Room(vs), +fx: La.Holds(La.Fixed.code(), 0, Me.St{vs, bs}), +wo: La.Stays(La.Words.code(0n), 0, Me.St{vs, bs}), +ea: La.Stays(La.Fresh.code(), 0, Me.St{vs, bs}), w: Words(bs, two, tn, bk, m, pk, cl, g)) -> All(two, tn, bk, m, pk, cl, g, vs):
  match w:
    case ((+c4, +c2), (+l1, (+l2, (+l3, (+l4, (+l5, +k)))))):
      +o = {Fv.fixed(vs, bs, two, r, c4, fx) : L.Has.all(Fv.Own(two), vs)}
      (o, (turns(vs, bs, tn, r, c2, St.says(La.Fixed.code(), 0, vs, bs, r, {==}, fx)), (Fv.modes(vs, bs, two, bk, m, pk, cl, r, o, St.says(G.Group.slice(La.Words.code(0n)), 0, vs, bs, r, {==}, wo), l1, l2, l3, l4, k), Fv.early(vs, bs, two, g, r, o, St.says(G.Group.slice(La.Fresh.code()), 0, vs, bs, r, {==}, ea), l5))))

# What the pass asks for
# ----------------------

# the machine and Join
def Rests(+vs: Xs()) -> Os.Rests:
  Os.Rests{V(vs, Ma.Pc()), V(vs, Ma.Fp()), V(vs, Ma.Alt()), V(vs, Ma.Sp()), V(vs, Ma.Acc()), V(vs, G.Join())}

def held(+vs: Xs(), +i: U32, +r: L.Room(vs), +o: L.Yes(L.Ok(i))) -> Bt.Vars.has(vs, i, V(vs, i)):
  T.held(vs, i, r, o)

def rests(+vs: Xs(), +r: L.Room(vs)) -> Os.Has(Rests(vs), vs):
  (held(vs, Ma.Pc(), r, {==}), (held(vs, Ma.Fp(), r, {==}), (held(vs, Ma.Alt(), r, {==}), (held(vs, Ma.Sp(), r, {==}), (held(vs, Ma.Acc(), r, {==}), held(vs, G.Join(), r, {==}))))))

# b: the bank as a Bool. f, k: how many entries are offered, and how many there are
def Lists(+two: Nat, +tn: U32, +b: Bool, +w: Nat, +g: U32, +f: Nat, +k: Nat, +m: U32, +cl: U32, +vs: Xs()) -> Data:
  Gc.And(L.Has.all(Oo.Start(two, b, f, k, m, cl, V(vs, G.Ready()), 0, V(vs, G.Ripe()), V(vs, G.Spec()), 0, 0, V(vs, G.T2()), V(vs, G.U0()), V(vs, G.FL()), V(vs, G.FH()), Gr.U(w)), vs), Gc.And(L.Has.all(Fk.Old(two, tn, Me.Bit(b), w, g, V(vs, G.Join())), vs), Bt.Vars.has(vs, G.Fail(), 0)))

def lists.of(+two: Nat, +tn: U32, +b: Bool, +w: Nat, +g: U32, +f: Nat, +k: Nat, +m: U32, +cl: U32, +vs: Xs(), +bs: Mm.Buffers, +r: L.Room(vs), +s9: Bt.Vars.has(vs, G.Stage(), 9), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +vw: Bt.Vars.has(vs, G.Vars(), Gr.U(w)), +ke: Bt.Vars.has(vs, G.Ent(), U32.from_nat(k)), +kf: Bt.Vars.has(vs, G.Fc(), Gr.U(f)),
    z: La.Zeros([G.Fail(), G.Goes(), G.Again(), G.Taken(), G.Wish(), G.Flat(), G.Late.var()], Me.St{vs, bs}), h: All(two, tn, Me.Bit(b), m, 0, cl, g, vs)) -> Lists(two, tn, b, w, g, f, k, m, cl, vs):
  match z h:
    case Tuple{+z0, Tuple{+z1, Tuple{+z2, Tuple{_, Tuple{+z4, Tuple{+z5, Tuple{+z6, _}}}}}}} Tuple{Tuple{+me, Tuple{+ba, Tuple{+tw, Tuple{+re, _}}}}, Tuple{Tuple{+ht, +ho}, Tuple{Tuple{+bk, Tuple{+mo, Tuple{+as, Tuple{+pi, _}}}}, +ea}}}:
      ((s9, (ru, (me, (ba, (re, (tw, (as, (bk, (mo, (pi, (ke, (kf, (held(vs, G.Ready(), r, {==}), (z6, (held(vs, G.Ripe(), r, {==}), (held(vs, G.Spec(), r, {==}), (z5, (z4, (held(vs, G.T2(), r, {==}), (held(vs, G.U0(), r, {==}), (held(vs, G.FL(), r, {==}), (held(vs, G.FH(), r, {==}), (vw, Unit{}))))))))))))))))))))))),
        ((ba, (tw, (re, (ht, (ho, (bk, (vw, (z0, (z1, (z2, (ea, (held(vs, G.Join(), r, {==}), Unit{})))))))))))), z0))

# LAW
def lists(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +tn: U32, +b: Bool, +g: U32, +f: Nat, +k: Nat, +m: U32, +cl: U32, +kn: Knows(t, d, w0, most, a, j, b0, vs, bs), +w: Words(bs, M.Turn.two(t), tn, Me.Bit(b), m, 0, cl, g),
    +ke: Bt.Vars.has(vs, G.Ent(), U32.from_nat(k)), +kf: Bt.Vars.has(vs, G.Fc(), Gr.U(f)), h: Fresh(t, d, w0, most, a, j, b0, vs, bs), k1: Knows(t, d, w0, most, a, j, b0, vs, bs)) -> Lists(M.Turn.two(t), tn, b, M.Turn.w(t), g, f, k, m, cl, vs):
  match h k1:
    case Tuple{+s9, Tuple{+ru, Tuple{_, Tuple{+ea, +z}}}} Tuple{+fx, Tuple{+wo, Tuple{_, Tuple{+vw, _}}}}:
      +r = {room(t, d, w0, most, a, j, b0, vs, bs, kn) : L.Room(vs)}
      lists.of(M.Turn.two(t), tn, b, M.Turn.w(t), g, f, k, m, cl, vs, bs, r, s9, ru, vw, ke, kf, z, all.of(M.Turn.two(t), tn, Me.Bit(b), m, 0, cl, g, vs, bs, r, fx, wo, ea, w))
