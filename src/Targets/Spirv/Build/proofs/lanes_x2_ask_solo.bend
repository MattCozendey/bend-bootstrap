# The module of many lanes begins behind a call of the first module
# ==================================================================
#
# LEMMA begins: the first lane waited at the call c, or behind it, in the buffers m of the first module (Waits of ./lanes_solo_on.bend), and cs is as m but for the words of the host.
# Then cs is a state of all lanes, with the number of steps since c. The word 1 of cs is 1, and the walk had it 0; the state asks nothing of it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bits.bend as Bi
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/wait.bend as Wa
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_offer_real.bend as Of
import ./lanes_spares.bend as Np
import ./lanes_now.bend as N
import ./lanes_calm.bend as Cm
import ./lanes_sees.bend as Se
import ./lanes_used.bend as Us
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_placed.bend as Pd
import ./lanes_first.bend as Fi
import ./lanes_first_turn.bend as Ft
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_on.bend as On
import ./lanes_solo_state.bend as St
import ./lanes_unasked.bend as Qu
import ./lanes_rides.bend as Ri
import ./lanes_echo_touched.bend as Ect
import ./lanes_x2_zeros.bend as Zx
import ./lanes_x2_ask_on.bend as Xo
import ./lanes_x2_ask_step.bend as Xs
import ./lanes_x2_ask_answer.bend as Xa
import ./lanes_x2_ask_call.bend as Xc
import ./lanes_x2_ask_walk.bend as Xw
import ./lanes_x2_ask_near.bend as Ne

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# The state, with the number of steps
# ------------------------------------

# Fi.Solo, with its j and last
def Solo(+j: Nat, +last: Bool, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +c: Ss.Call, +m: Ca.Words(), +s: S.Space, +v: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, x => Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, u => Hp.Ex(Mm.Buffers, w => Hp.Ex(Ca.Words(), k => Hp.Ex(N.Halfs(), hs => Hp.Ex(Nt.Wd, a =>
    Gc.And(Gc.And(N.Calls.in(u, two), N.Call.at(n, ms, top, 0n, c, a, x, u, Se.Cells.seen(Fi.One(m, s), k, Nil{}), s)), Gc.And(N.Since(j, 0n, N.Prog{ps, n, y, top, two, ms}, x, u, z, w, last, hs), Gc.And(Gc.And(S.Cpu.stands(z, v), Gc.And(Gc.And(S.Control.is(w, 0, 0), S.Control.is(v, 0, 0)), N.Unread(last, w, v))), Gc.And(Gc.And(Se.Lane.held(0n, y, Nil{}, Fi.One(m, s), s, k, w, v, two), N.Scan.same(w, v, two)), N.Room.now(k, s, 0n))))))))))))

def goes(+j: Nat, +la: Bool, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +c: Ss.Call, +m: Ca.Words(), +s: S.Space, +v: Mm.Buffers, +zv: Fi.Zero(128n, v, two), h: Solo(j, la, ps, n, y, top, two, ms, c, m, s, v)) ->
  N.Lane.goes.far(Some{N.Far.on{False{}, j, la}}, N.Prog{ps, n, y, top, two, ms}, 0n, None{}, c, Nil{}, Fi.One(m, s), s, v):
  match h:
    case (+x, (+z, (+u, (+w, (+k, (+hs, (+a, ((+hq, +ha), (+h2, ((+h3, ((+o0, +v0), +h7)), (+h5, +h6))))))))))):
      +count : N.Entries.count(v, two, 0n, Nil{}) = (Nil{}, (Nil{}, ({==}, ({==}, (Unit{}, ({==}, (Fi.zero.at(128n, v, two, 44n, zv, {==}), (0, (Fi.zero.at(128n, v, two, 45n, zv, {==}), Inl{{==}})))))))))
      (x, (z, (u, (w, (k, (Nil{}, (j, (hs, (a, (la, (False{}, ({==}, (Inl{{==}}, (((hq, Unit{}), ha), (h2, ((h3, ((Inl{(o0, Inl{v0})}, h7), Unit{})), (Nil{}, (Nil{}, (w, (Unit{}, ((hs, {==}), (({==}, {==}), (h5,
        (count, (Fi.zero.at(128n, v, two, 20n, zv, {==}), (Unit{}, (Unit{}, ((Inr{(Fi.zero.at(128n, v, two, 21n, zv, {==}), ({==}, Np.spares(c)))}, Inl{Fi.zero.at(128n, v, two, 21n, zv, {==})}), (h6, Unit{})))))))))))))))))))))))))))))

def works(+j: Nat, +la: Bool, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +v: Mm.Buffers, +bs: Mm.Buffers,
  +room: S.Cells.fine(y, Fi.One(m, x)), +real: Gc.And(N.Cells.real(y, bs, Fi.One(m, x)), Se.Cells.told(n, ms, bs, Fi.One(m, x))), +order: N.Spaces.order([S.Lane{0n, x}], y), +pages: N.Spaces.pages([S.Lane{0n, x}], y), +limits: N.Root.limits([S.Lane{0n, x}], y, q, None{}), +rested: N.Rested(y, None{}, 0n, 0, x), +spare: N.Spare.kept(y, m, 0), +view: S.View.of(bs, 0n, two, v), +zv: Fi.Zero(128n, v, two), +zbs: Fi.Zero(128n, bs, two), +others: Fi.Silent(63n, bs, two), +runs: Solo(j, la, ps, n, y, top, two, ms, c, m, x, v)) ->
  N.Works.now.far(Some{N.Far.on{False{}, j, la}}, N.Turn{N.Prog{ps, n, y, top, two, ms}, q, s, 0, 0, 1n}, N.Alone(c, None{}), bs):
  +g : N.Prog = N.Prog{ps, n, y, top, two, ms}
  +task : N.Task.now.far(Some{N.Far.on{False{}, j, la}}, N.Turn{g, q, s, 0, 0, 1n}, 1n, Nil{}, Fi.One(m, x), bs, S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}) =
    Inl{(Unit{}, (v, (view, (Fi.zero.at(128n, v, two, 47n, zv, {==}), ((Fi.zero.at(128n, v, two, 17n, zv, {==}), (Fi.zero.at(128n, v, two, 119n, zv, {==}), (0, (Fi.zero.at(128n, v, two, 103n, zv, {==}), (Unit{}, {==}))))),
      (x, ({==}, Inl{goes(j, la, ps, n, y, top, two, ms, c, m, x, v, zv, runs)})))))))}
  +rest : N.Lanes.now(63n, N.Turn{g, q, s, 0, 0, 1n}, g, 0, 1n, Fi.Program(c), Nil{}, Fi.One(m, x), bs, 0, 0, 0) = Fi.lanes(63n, g, q, s, c, m, x, bs, others)
  +inside : N.Others.now.far(Some{N.Far.on{False{}, j, la}}, N.Turn{g, q, s, 0, 0, 1n}, 1n, N.Alone(c, None{}), Fi.Program(c), Fi.One(m, x), bs, 0, 0, 0) =
    (((room, real), ((order, ({==}, Unit{})), ({==}, (Unit{}, ({==}, ({==}, {==})))))), ((task, Unit{}), ((Fi.sole(bs, two, zbs, others), Unit{}), (((Unit{}, Unit{}), (Unit{}, (Unit{}, Unit{}))), (Inl{Fi.zero.at(128n, bs, two, 104n, zbs, {==})}, rest)))))
  +root : N.Root.now(bs, two) = ((0, (Fi.zero.at(128n, bs, two, 123n, zbs, {==}), {==})), ((0, (Fi.zero.at(128n, bs, two, 100n, zbs, {==}), {==})), ((0, (Fi.zero.at(128n, bs, two, 57n, zbs, {==}), {==})), Us.used.none(two, bs, 0, Fi.zero.at(128n, bs, two, 49n, zbs, {==}), Fi.zero.at(128n, bs, two, 80n, zbs, {==}), Fi.zero.at(128n, bs, two, 84n, zbs, {==})))))
  +board : N.Board.now(bs, two, 0, 0, Fi.Program(c), 0n) = (v, (view, (0, (Fi.zero.at(128n, v, two, 109n, zv, {==}), Inr{({==}, (S.Board{False{}, Nil{}, False{}, 0}, ({==}, (((({==}, (Nil{}, {==})), Inl{{==}}), {==}), Unit{}))))}))))
  +quiet : N.Board.quiet(bs, two, 0, 0, 0n) = (v, (view, (0, (Fi.zero.at(128n, v, two, 109n, zv, {==}), Inr{({==}, {==})}))))
  +line : N.Lined(bs, two, 0, 0, 0n) = (v, (view, (0, (Fi.zero.at(128n, v, two, 109n, zv, {==}), Inr{(Inl{{==}}, ((0n, (Fi.zero.at(128n, v, two, 44n, zv, {==}), Unit{})), {==}))}))))
  +memory : N.Memory.now(g, q, Fi.One(m, x), bs, 0, None{}) = ((0n, (Fi.zero.at(128n, bs, two, 124n, zbs, {==}), (({==}, ({==}, {==})), ((0n, (Fi.zero.at(128n, bs, two, 125n, zbs, {==}), Inl{{==}})), (Fi.zero.at(128n, bs, two, 127n, zbs, {==}), (Inr{(0, (Fi.zero.at(128n, bs, two, 100n, zbs, {==}), rested))}, (Unit{}, spare))))))), (pages, limits))
  (Fi.One(m, x), (0, (0, (0, (0, (
    (inside, ((((board, Unit{}), (line, Unit{})), Unit{}), ((Inr{((Unit{}, {==}), ((quiet, Unit{}), Cm.start(63n, N.Turn{g, q, s, 0, 0, 1n}, g, 0, 1n, Fi.Program(c), Nil{}, m, Nil{}, [S.Lane{0n, x}], bs, 0, 0, 0, Inr{(Unit{}, {==})}, rest)))}, (Fi.done(c), (Inr{(Fi.zero.at(128n, bs, two, 124n, zbs, {==}), ((Fi.zero.at(128n, bs, two, 20n, zbs, {==}), Fi.zero.at(128n, bs, two, 21n, zbs, {==})), (Fi.zero.at(128n, bs, two, 44n, zbs, {==}), Fi.zero.at(128n, bs, two, 45n, zbs, {==}))))}, Inl{{==}}))), (memory, (((Fi.zero.at(128n, bs, two, 47n, zbs, {==}), root), (Inl{{==}}, Inl{Fi.zero.at(128n, bs, two, 104n, zbs, {==})})), (Fi.zero.at(128n, bs, two, 49n, zbs, {==}), (Inr{({==}, ({==}, (x, {==})))}, {==}))))))),
    ((Fi.zero.at(128n, bs, two, 50n, zbs, {==}), (Inl{({==}, (0, (Fi.zero.at(128n, bs, two, 82n, zbs, {==}), {==})))}, Fi.zero.at(128n, bs, two, 52n, zbs, {==}))), (({==}, (Fi.zero.at(128n, bs, two, 48n, zbs, {==}), Fi.banks(63n, bs, two, zbs, {==}, others))), Inr{({==}, Unit{})}))))))))

# LEMMA
def between(+j: Nat, +la: Bool, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +v: Mm.Buffers, +bs: Mm.Buffers,
  +room: S.Cells.fine(y, Fi.One(m, x)), +real: Gc.And(N.Cells.real(y, bs, Fi.One(m, x)), Se.Cells.told(n, ms, bs, Fi.One(m, x))), +order: N.Spaces.order([S.Lane{0n, x}], y), +pages: N.Spaces.pages([S.Lane{0n, x}], y), +limits: N.Root.limits([S.Lane{0n, x}], y, q, None{}), +rested: N.Rested(y, None{}, 0n, 0, x), +spare: N.Spare.kept(y, m, 0),
  +view: S.View.of(bs, 0n, two, v), +zv: Fi.Zero(128n, v, two), +zbs: Fi.Zero(128n, bs, two), +others: Fi.Silent(63n, bs, two), +runs: Solo(j, la, ps, n, y, top, two, ms, c, m, x, v), +loaded: N.Loaded(N.Turn{N.Prog{ps, n, y, top, two, ms}, q, s, 0, 0, 1n}, bs), +asks: S.Control.is(bs, 0, 0)) ->
  N.Between.far(Some{N.Far.on{False{}, j, la}}, N.Turn{N.Prog{ps, n, y, top, two, ms}, q, s, 0, 0, 1n}, N.Alone(c, None{}), bs):
  (Inl{works(j, la, ps, n, y, top, two, ms, q, s, c, m, x, v, bs, room, real, order, pages, limits, rested, spare, view, zv, zbs, others, runs)}, (loaded, Inl{(0, (asks, Inl{{==}}))}))

# The lane in the new buffers
# ---------------------------

def size(+b: U32, +c: U32, +d: U32, +e: U32, +v: Mm.Buffers, +z: Mu(), h: {W.Size(v, 0) == z : Mu()}) -> {W.Size(Xc.V(b, c, d, e, v), 0) == z : Mu()}:
  Equal.trans(Mu(), W.Size(Xc.V(b, c, d, e, v), 0), W.Size(v, 0), z, Xa.size(Xo.Marks(0, b, c, d, e), v), h)

def three(+two: Nat, +b: U32, +c: U32, +d: U32, +e: U32, +x: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +sa: Ne.Said(b, c, d, e, w), +h: Ne.Rode(two, x, v, w)) -> S.Words.both(3n, Xc.V(b, c, d, e, x), 0, 3n, w, 0, 3n):
  (Ne.same(two, b, c, d, e, x, v, w, 5n, {==}, {==}, {==}, sa, h), (Ne.same(two, b, c, d, e, x, v, w, 4n, {==}, {==}, {==}, sa, h), (Ne.same(two, b, c, d, e, x, v, w, 3n, {==}, {==}, {==}, sa, h), Unit{})))

def held(+y: Rt.Layout, +cs: S.Cells, +x: S.Space, +e: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +k: U32, +s1: {W.Size(w, 1) == Some{k} : Mu()}, +q: Sc.Shared.same(e, w), +cp: Se.Cap.now(0n, x, w, two), +b: S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), e, 0, 16n, w, 0, 16n), +a: Sc.Buffer.same(e, w, 1)) ->
  Se.Lane.held(0n, y, Se.Cells.shown(cs), cs, x, S.Cells.mem(cs), e, w, two):
  ((((Nil{}, {==}), Se.same.refl(Con{Se.Bottom(), Se.Cells.shown(cs)}, S.Cells.mem(cs))), cp), (Se.spots.moved(Con{Se.Bottom(), Se.Cells.shown(cs)}, e, e, w, a, Se.spots.refl(Con{Se.Bottom(), Se.Cells.shown(cs)}, e)), (Se.spots.moved(S.Space.spans(y, x), e, e, w, a, Se.spots.refl(S.Space.spans(y, x), e)),
    (St.rest(x, e, w, k, s1, q), (St.shared.three(e, w, q), b)))))

def first(+e: Mm.Buffers, +w: Mm.Buffers, q: Sc.Shared.same(e, w)) -> Sc.Buffer.same(e, w, 1):
  (a, _) = q
  a

def Solos(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +w: Mm.Buffers) -> Data:
  Hp.Ex(Nat, j => Hp.Ex(Bool, la => Solo(j, la, ps, n, y, top, two, ms, c, m, x, w)))

def solo(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +k: U32, +s1: {W.Size(w, 1) == Some{k} : Mu()}, +sv: S.Control.is(v, 0, 0), +sw: S.Control.is(w, 0, 0),
  +sd: S.Cpu.stands(z, w), +room: N.Room.now(m, x, 0n), +cp: Se.Cap.now(0n, x, w, two), +sa: Ne.Said(b1, b2, b3, b4, w), +rode: Ne.Rode(two, e, v, w), +f: A.Fits(two), +rd: Qu.Rides(two, e, v), +t: Pd.Frames(top), h: Ca.Walk(N.Prog{ps, n, y, top, two, ms}, c, m, x, hs, z, e)) -> Solos(ps, n, y, top, two, ms, c, m, x, w):
  (_, (+x0, (+u, (+a, (+j, (+la, ((+ci, +ca), +go))))))) = h
  (+ci1, +ci2) = ci
  +g = {N.Prog{ps, n, y, top, two, ms} : N.Prog}
  +u2 = Xc.V(b1, b2, b3, b4, u)
  +e2 = Xc.V(b1, b2, b3, b4, e)
  +o = Sl.Slice.links(two)
  +f32 = A.size.fits(two, f)
  +q = {Ne.shared(two, b1, b2, b3, b4, e, v, w, rode) : Sc.Shared.same(e2, w)}
  +go2 = {Xw.goes(0, b1, b2, b3, b4, j, g, x0, u, z, e, la, hs, f, go) : Ca.Goes(j, g, x0, u2, z, e2, la, hs)}
  (j, (la, (x0, (z, (u2, (e2, (m, (hs, (a, (((Xs.scans(0, b1, b2, b3, b4, u, two, f, ci1), size(b1, b2, b3, b4, u, Some{Gr.U(Sl.Slice.size(two))}, ci2)), Xc.starts(b1, b2, b3, b4, g, c, a, x0, u, Fi.One(m, x), x, ci2, f, t, ca)),
    (Ca.goes.within(j, False{}, la, g, S.Cpu.vars(x0, Gr.U(two)), u2, z, e2, hs, go2),
      ((sd, ((Xc.says(b1, b2, b3, b4, e, 0, 0, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), Ri.high(two, e, v, 0n, 0, {==}, {==}, rd, sv)), sw), Inr{(three(two, b1, b2, b3, b4, e, v, w, sa, rode), Inl{sw})})),
        ((held(y, Fi.One(m, x), x, e2, w, two, k, s1, q, cp, Ne.both(Nat.sub(o, 16n), two, b1, b2, b3, b4, e, v, w, 16n, {==}, K.le.trans(o, Nat.add(o, 128n), Sl.Slice.size(two), K.le.add(o, 128n), St.tail(two)), f32, sa, rode), first(e2, w, q)),
          Ne.both(4n, two, b1, b2, b3, b4, e, v, w, Nat.add(o, 96n), {==}, K.le.trans(Nat.add(Nat.add(o, 96n), 4n), Nat.add(o, 128n), Sl.Slice.size(two), (%Equal.sym(Nat, Nat.add(Nat.add(o, 96n), 4n), Nat.add(o, 100n), K.add.assoc(o, 96n, 4n)) : Gc.Le(_, Nat.add(o, 128n)); Bi.le.add2(o, 100n, o, 128n, K.le.refl(o), {==})), St.tail(two)), f32, sa, rode)), room)))))))))))))

# What is behind the machines
# ---------------------------

def low.if(z: Bool, +j: U32, +i: U32, +e: {U32.is_eq(j, i) == z : Bool}, +l: Ne.Yes(U32.is_lt(i, 50)), +h: Ne.No(U32.is_lt(j, 50))) -> Ne.No(z):
  match z:
    case False{}:
      {==}
    case True{}:
      Sc.no(U32.is_lt(i, 50), Ne.No(True{}), l, (%Q.eq.of(j, i, e) : Ne.No(U32.is_lt(_, 50)); h))

def low(+j: U32, +i: U32, +l: Ne.Yes(U32.is_lt(i, 50)), +h: Ne.No(U32.is_lt(j, 50))) -> Ne.No(U32.is_eq(j, i)):
  low.if(U32.is_eq(j, i), j, i, {==}, l, h)

# a word from 50 on is none of the host
def high(+j: U32, +h: Ne.No(U32.is_lt(j, 50))) -> Ne.No(Wa.Words.has(Wa.Asks(), j)):
  Ne.free.asks(j, Ne.or.no(U32.is_eq(j, 46), U32.is_eq(j, 47) || (U32.is_eq(j, 48) || U32.is_eq(j, 49)), low(j, 46, {==}, h), Ne.or.no(U32.is_eq(j, 47), U32.is_eq(j, 48) || U32.is_eq(j, 49), low(j, 47, {==}, h), Ne.or.no(U32.is_eq(j, 48), U32.is_eq(j, 49), low(j, 48, {==}, h), low(j, 49, {==}, h)))),
    low(j, 1, {==}, h))

def blank.at(z: Bool, +lo: Nat, +size: Nat, +cs: Mm.Buffers, +m: Mm.Buffers, +p: Nat, +hi: Gc.Le(50n, lo), +lt: Ne.Yes(Nat.is_lt(p, size)), +fp: Ne.Yes(Nm.fits(Nu.n32(), p)), +ws: Wa.Words.like(size, cs, m, Wa.Asks()), +e: {Nat.is_lt(p, lo) == z : Bool}, h: {Me.Read(m, 0, Gr.U(p)) == Some{0} : Mu()}) -> Gc.Alt({z == True{} : Bool}, {Me.Read(cs, 0, Gr.U(p)) == Some{0} : Mu()}):
  match z:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{Equal.trans(Mu(), Me.Read(cs, 0, Gr.U(p)), Me.Read(m, 0, Gr.U(p)), Some{0}, Wa.words.at(size, cs, m, Wa.Asks(), p, lt, high(Gr.U(p), Ft.no.lt(p, 50n, fp, {==}, K.le.trans(50n, lo, p, hi, K.lt.not(p, lo, e)))), ws), h)}

def blank.alt(+lo: Nat, +size: Nat, +cs: Mm.Buffers, +m: Mm.Buffers, +p: Nat, +hi: Gc.Le(50n, lo), +lt: Ne.Yes(Nat.is_lt(p, size)), +fp: Ne.Yes(Nm.fits(Nu.n32(), p)), +ws: Wa.Words.like(size, cs, m, Wa.Asks()), h: Gc.Alt({Nat.is_lt(p, lo) == True{} : Bool}, {Me.Read(m, 0, Gr.U(p)) == Some{0} : Mu()})) ->
  Gc.Alt({Nat.is_lt(p, lo) == True{} : Bool}, {Me.Read(cs, 0, Gr.U(p)) == Some{0} : Mu()}):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{r}:
      blank.at(Nat.is_lt(p, lo), lo, size, cs, m, p, hi, lt, fp, ws, {==}, r)

def blank(n: Nat, +lo: Nat, +size: Nat, +cs: Mm.Buffers, +m: Mm.Buffers, +hi: Gc.Le(50n, lo), +le: Gc.Le(n, size), +f: Ne.Yes(Nm.fits(Nu.n32(), size)), +ws: Wa.Words.like(size, cs, m, Wa.Asks()), h: Fi.Blank(n, lo, m)) -> Fi.Blank(n, lo, cs):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{x, r}:
      +lt = {K.le.lt(p, size, le) : Ne.Yes(Nat.is_lt(p, size))}
      +l2 = {K.lt.weak(p, size, lt) : Gc.Le(p, size)}
      (blank.alt(lo, size, cs, m, p, hi, lt, Nm.fits.le(Nu.n32(), p, size, l2, f), ws, x), blank(p, lo, size, cs, m, hi, l2, f, ws, r))

# LEMMA
def behind(+two: Nat, +size: Nat, +cs: Mm.Buffers, +m: Mm.Buffers, +le: Gc.Le(Nat.mul(64n, Sl.Slice.size(two)), size), +f: Ne.Yes(Nm.fits(Nu.n32(), size)), l: Wa.Like(cs, m, size, Wa.Asks()), h: Fi.Behind(m, two)) -> Fi.Behind(cs, two):
  (ws, _) = l
  blank(Nat.mul(64n, Sl.Slice.size(two)), Sl.Slice.links(two), size, cs, m, {==}, le, f, ws, h)

# The two slices
# --------------

def near.both(n: Nat, +two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +i: Nat, +hi: Gc.Le(50n, i), +le: Gc.Le(Nat.add(i, n), Sl.Slice.size(two)), +f: Ne.Yes(Nm.fits(Nu.n32(), Sl.Slice.size(two))), +h: Ne.Near(two, w, v)) -> S.Words.both(n, v, 0, i, w, 0, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +l2 = {Ft.less(i, p, Sl.Slice.size(two), le) : Gc.Le(Nat.add(i, p), Sl.Slice.size(two))}
      +fp = {Nm.fits.le(Nu.n32(), Nat.add(i, p), Sl.Slice.size(two), l2, f) : Ne.Yes(Nm.fits(Nu.n32(), Nat.add(i, p)))}
      (Equal.sym(Mu(), Me.Read(w, 0, Gr.U(Nat.add(i, p))), Me.Read(v, 0, Gr.U(Nat.add(i, p))), Ne.near.at(two, w, v, Nat.add(i, p), K.le.lt(Nat.add(i, p), Sl.Slice.size(two), Ft.step(i, p, Sl.Slice.size(two), le)), high(Gr.U(Nat.add(i, p)), Ft.no.lt(Nat.add(i, p), 50n, fp, {==}, K.le.trans(50n, i, Nat.add(i, p), hi, K.le.add(i, p)))), h)),
        near.both(p, two, w, v, i, hi, l2, f, h))

def near.shared(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, h: Ne.Near(two, w, v)) -> Sc.Shared.same(w, v):
  (_, (_, (_, q))) = h
  q

def saved(+two: Nat, z: S.Cpu, +w: Mm.Buffers, +v: Mm.Buffers, +n: Ne.Near(two, w, v), h: S.Cpu.saved(z, v)) -> S.Cpu.saved(z, w):
  match z h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{a, Tuple{b, Tuple{c, Tuple{d, e}}}}:
      (Ne.near.says(two, w, v, 6n, pc, {==}, {==}, n, a), (Ne.near.says(two, w, v, 7n, fp, {==}, {==}, n, b), (Ne.near.says(two, w, v, 8n, alt, {==}, {==}, n, c), (Ne.near.says(two, w, v, 9n, sp, {==}, {==}, n, d), Ne.near.says(two, w, v, 10n, acc, {==}, {==}, n, e)))))

def space(+g: N.Prog, +fx: Ss.Fix, +m: Ca.Words(), +x: S.Space, +w: Mm.Buffers, +v: Mm.Buffers, +f: A.Fits(N.Prog.two(g)), +n: Ne.Near(N.Prog.two(g), w, v), h: Ca.Space(g, fx, m, x, v)) -> Ca.Space(g, fx, m, x, w):
  Ca.space.link(g, fx, m, x, v, w, Equal.sym(Mu(), Me.Read(w, 1, Se.Cap.at(x)), Me.Read(v, 1, Se.Cap.at(x)), Se.cap.read(w, v, x, first(w, v, near.shared(N.Prog.two(g), w, v, n)))),
    near.both(128n, N.Prog.two(g), w, v, Sl.Slice.links(N.Prog.two(g)), {==}, St.tail(N.Prog.two(g)), A.size.fits(N.Prog.two(g), f), n), h)

# The state
# ---------

# the lanes are at the call c alone, after j steps, in the buffers cs
def At(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +cs: Mm.Buffers, +c: Ss.Call, +j: Nat, +la: Bool) -> Type:
  N.Means(N.Turn{g, fx, s, 0, 0, 1n}, N.Alone(c, None{})) & Gc.And(N.Between.far(Some{N.Far.on{False{}, j, la}}, N.Turn{g, fx, s, 0, 0, 1n}, N.Alone(c, None{}), cs), Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}))

def Begun(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +cs: Mm.Buffers) -> Type:
  Sigma<&2, &1, Ss.Call, c => Sigma<&2, &1, Nat, j => Sigma<&2, &1, Bool, la => At(g, fx, s, cs, c, j, la)>>>

def turned(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +v: Mm.Buffers, +bs: Mm.Buffers,
  comes: Hp.Ex(Nat, n => {Fl.State.run(n, ps, s) == Ss.Call.step(ps, c) : Fl.Step}), +good: S.Call.suits(ps, c), has: Of.Root(c, ps, s),
  +room: S.Cells.fine(y, Fi.One(m, x)), +real: Gc.And(N.Cells.real(y, bs, Fi.One(m, x)), Se.Cells.told(n, ms, bs, Fi.One(m, x))), +order: N.Spaces.order([S.Lane{0n, x}], y), +pages: N.Spaces.pages([S.Lane{0n, x}], y), +limits: N.Root.limits([S.Lane{0n, x}], y, q, None{}), +rested: N.Rested(y, None{}, 0n, 0, x), +spare: N.Spare.kept(y, m, 0),
  +view: S.View.of(bs, 0n, two, v), +zv: Fi.Zero(128n, v, two), +zbs: Fi.Zero(128n, bs, two), +others: Fi.Silent(63n, bs, two), +loaded: N.Loaded(N.Turn{N.Prog{ps, n, y, top, two, ms}, q, s, 0, 0, 1n}, bs), +asks: S.Control.is(bs, 0, 0), runs: Solos(ps, n, y, top, two, ms, c, m, x, v)) ->
  Begun(N.Prog{ps, n, y, top, two, ms}, q, s, bs):
  (+i, +co) = comes
  (+j, (+la, +solo)) = runs
  (c, (j, (la, (Fi.means(ps, s, c, good, (i, co), has), (between(j, la, ps, n, y, top, two, ms, q, s, c, m, x, v, bs, room, real, order, pages, limits, rested, spare, view, zv, zbs, others, solo, loaded, asks), (i, co))))))

def frames(q: Ss.Fix, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +s: Fl.Step, +bs: Mm.Buffers, h: N.Loaded(N.Turn{N.Prog{ps, n, y, top, two, ms}, q, s, 0, 0, 1n}, bs)) -> Pd.Frames(top):
  (_, (pr, _)) = h
  Pd.frames(q, ps, n, y, top, two, ms, bs, pr)

def begins.of(g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +m0: Mm.Buffers, +cs: Mm.Buffers, +w: Mm.Buffers, +size: Nat, +k: U32, +sz: Gc.Le(Sl.Slice.size(N.Prog.two(g)), size), +f: A.Fits(N.Prog.two(g)), +fine: Hp.Ex(U32, z => Fi.Fine(cs, N.Prog.two(g), z)), +bh: Fi.Behind(cs, N.Prog.two(g)), +l: Wa.Like(cs, m0, size, Wa.Asks()),
  +vw: S.View.of(cs, 0n, N.Prog.two(g), w), +sk: {W.Size(cs, 1) == Some{k} : Mu()}, +loaded: N.Loaded(N.Turn{g, fx, s, 0, 0, 1n}, cs), b1: Ne.There(w, 46), b2: Ne.There(w, 47), b3: Ne.There(w, 48), b4: Ne.There(w, 49), h: On.Waits(g, fx, s, m0)) -> Begun(g, fx, s, cs):
  match g b1 b2 b3 b4 h:
    case N.Prog{+ps, +n, +y, +top, +two, +ms} Tuple{+h1, +i1} Tuple{+h2, +i2} Tuple{+h3, +i3} Tuple{+h4, +i4} Tuple{+d, Tuple{+v, Tuple{Tuple{_, Tuple{pz, Tuple{+c, Tuple{+m, Tuple{+x, Tuple{+hs, Tuple{+e, Tuple{Tuple{Tuple{comes, Tuple{has, Tuple{+good, _}}}, Tuple{Tuple{+room, Tuple{Tuple{+order, Tuple{+watch, +sp}}, Tuple{+pages, Tuple{+limits, +rested}}}}, Tuple{pl, wk}}}, +rd}}}}}}}}, Tuple{sd, Tuple{+vv, +st}}}}}:
      +g1 = {N.Prog{ps, n, y, top, two, ms} : N.Prog}
      +ne = {Ne.views(two, size, cs, m0, w, v, sz, l, vw, vv) : Ne.Near(two, w, v)}
      +sw = {Ne.near.says(two, w, v, 0n, 0, {==}, {==}, ne, st) : S.Control.is(w, 0, 0)}
      +zs = {Fi.zero.slice(128n, 0n, cs, two, w, vw, bh, {==}, {==}) : Fi.Zero(128n, w, two)}
      +spw = {space(g1, fx, m, x, w, v, f, ne, St.space(g1, fx, m, x, e, v, f, rd, (room, ((order, (watch, sp)), (pages, (limits, rested)))))) : Ca.Space(g1, fx, m, x, w)}
      +plv = {St.places(g1, m, x, e, v, Ri.one(two, e, v, rd), pl) : Ca.Places(g1, m, x, v)}
      turned(ps, n, y, top, two, ms, fx, s, c, m, x, w, cs, comes, good, has, room,
        St.places(g1, m, x, w, cs, St.one(w, cs, two, vw), St.places(g1, m, x, v, w, Equal.sym(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(v, 1), first(w, v, near.shared(two, w, v, ne))), plv)),
        order, pages, limits, rested, St.spare.of(g1, fx, m, x, w, Fi.zero.at(128n, w, two, 49n, zs, {==}), spw), vw, zs, Fi.zero.first(128n, cs, two, bh, {==}), Zx.silent(cs, two, fine, bh), loaded, A.view.read(w, cs, two, 0, 0, f, vw, sw),
        solo(ps, n, y, top, two, ms, c, m, x, hs, d, e, v, w, h1, h2, h3, h4, k, St.size.view(w, cs, two, k, vw, sk), st, sw, (saved(two, d, w, v, ne, sd), pz), watch, St.cap(g1, fx, m, x, w, spw), (i1, (i2, (i3, i4))), (f, (rd, ne)), f, rd, frames(fx, ps, n, y, top, two, ms, s, cs, loaded), wk))

def fine(+two: Nat, +size: Nat, +cs: Mm.Buffers, +m: Mm.Buffers, +le: Gc.Le(Nat.mul(64n, Sl.Slice.size(two)), size), +fs: Ne.Yes(Nm.fits(Nu.n32(), size)), +f: A.Fits(two), l: Wa.Like(cs, m, size, Wa.Asks())) -> Hp.Ex(U32, z => Fi.Fine(cs, two, z)):
  (_, (e, _)) = l
  (Gr.U(size), (e, ((%Equal.sym(Nat, U32.to_nat(Gr.U(size)), size, Ect.number(size, fs)) : Gc.Le(Nat.mul(64n, Sl.Slice.size(two)), _); le), f)))

def one.size(+two: Nat, +cs: Mm.Buffers, h: Hp.Ex(U32, z => Fi.Fine(cs, two, z)), +w: Mm.Buffers, v: S.View.of(cs, 0n, two, w)) -> {W.Size(w, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}:
  (_, (s, _)) = v
  s

# LEMMA
def begins(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +m: Mm.Buffers, +cs: Mm.Buffers, +size: Nat, +k: U32, +le: Gc.Le(Nat.mul(64n, Sl.Slice.size(N.Prog.two(g))), size), +fs: Ne.Yes(Nm.fits(Nu.n32(), size)), +f: A.Fits(N.Prog.two(g)), +bm: Fi.Behind(m, N.Prog.two(g)), +l: Wa.Like(cs, m, size, Wa.Asks()), +sk: {W.Size(cs, 1) == Some{k} : Mu()},
  +loaded: N.Loaded(N.Turn{g, fx, s, 0, 0, 1n}, cs), h: On.Waits(g, fx, s, m)) -> Begun(g, fx, s, cs):
  +two = N.Prog.two(g)
  +fi = {fine(two, size, cs, m, le, fs, f, l) : Hp.Ex(U32, z => Fi.Fine(cs, two, z))}
  +w = Fi.Slice(cs, 0n, two)
  +vw = {Zx.view(cs, two, fi) : S.View.of(cs, 0n, two, w)}
  +sw = {one.size(two, cs, fi, w, vw) : {W.Size(w, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}}
  begins.of(g, fx, s, m, cs, w, size, k, K.le.trans(Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), size, K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two))), le), f, fi, behind(two, size, cs, m, le, fs, l, bm), l, vw, sk, loaded,
    Ne.there(two, w, 46n, f, {==}, {==}, {==}, sw), Ne.there(two, w, 47n, f, {==}, {==}, {==}, sw), Ne.there(two, w, 48n, f, {==}, {==}, {==}, sw), Ne.there(two, w, 49n, f, {==}, {==}, {==}, sw), h)
