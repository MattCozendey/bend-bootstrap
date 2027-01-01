# The state after a stop, over a turn that stays in its call
# ==========================================================
#
# The first lane works alone on the call that stopped the others (L.Open.stop.far of ./lanes_lane.bend). No other lane has a task or a space then, and nothing is said of the cells. So of the memory each place may be written (ps); of
# the slice only the zones of the lane. What the state says of the machine of the first lane is new, and a premise here.
#
#   stop   LEMMA

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_fresh_code.bend as Fc
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_rest.bend as Re
import ./lanes_rest_boards.bend as Bo
import ./lanes_rest_others.bend as Ot
import ./lanes_rest_told.bend as Td
import ./lanes_rest_view.bend as V
import ./lanes_rest_word.bend as Wo
import ./lanes_lane.bend as L
import ./lanes_joins_count.bend as Jc
import ./lanes_inside_law.bend as I
import ./lanes_used.bend as Us

def Mu() -> Data:
  Maybe<&2, U32>

def None.cells() -> S.Cells:
  S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}

# What the lane wrote
# -------------------

def Wrote(+g: N.Prog, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Re.Room(N.Prog.two(g)), Sa.Keeps(Re.Zones(g, 0n, None.cells(), Nil{}, Nil{}, ps), u, w))

def told(+g: N.Prog, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, h: Wrote(g, ps, u, w)) -> Td.Pre(g, 0n, Nil{}, Nil{}, ps, None.cells(), u, w):
  (r, k) = h
  (r, (k, (Unit{}, Unit{})))

# a link of the first lane that the state names
def first(+g: N.Prog, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, +t: Wo.Yes(Re.Told.has(Re.Told.links(), i)), +hi: Gc.Le(1n+U32.to_nat(i), 128n), k: Wrote(g, ps, u, w), h: S.Link.is(u, N.Prog.two(g), i, x)) -> S.Link.is(w, N.Prog.two(g), i, x):
  (+ro, kp) = k
  +two = N.Prog.two(g)
  +j = {U32.add(Gr.U(Sl.Slice.links(two)), i) : U32}
  Equal.trans(Mu(), Me.Read(w, 0, j), Me.Read(u, 0, j), Some{x}, V.same.read(u, w, 0, j, Pl.keeps(Re.Zones(g, 0n, None.cells(), Nil{}, Nil{}, ps), u, w, 0, j, Wo.same(g, 0n, None.cells(), Nil{}, Nil{}, ps, i, j, t, Unit{}, Jc.place(two, i, hi, ro)), kp, {==})), h)

# The other lanes
# ---------------

def link(+v: Mm.Buffers, +x: Mm.Buffers, +two: Nat, +i: U32, +y: U32, +e: Sc.Buffer.same(x, v, 0), h: S.Link.is(v, two, i, y)) -> S.Link.is(x, two, i, y):
  Equal.trans(Mu(), S.Link(x, two, i), S.Link(v, two, i), Some{y}, V.at.read(v, x, 0, U32.add(Gr.U(Sl.Slice.links(two)), i), e), h)

def before(+v: Mm.Buffers, +x: Mm.Buffers, +two: Nat, +ep: U32, +e: Sc.Buffer.same(x, v, 0), h: N.Made.before(v, two, ep)) -> N.Made.before(x, two, ep):
  (+y, (a, b)) = h
  (y, (link(v, x, two, G.At.made(), y, e, a), b))

def echo(+t: N.Turn, +o: Nat, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), h: N.Echo.now(t, o, two, v, u, Nil{}, Nil{}, Nil{})) -> N.Echo.now(t, o, two, x, w, Nil{}, Nil{}, Nil{}):
  match h:
    case Inl{a}:
      Inl{link(v, x, two, G.At.echo(), 0, e, a)}
    case Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{z, _}}}}}}}}:
      Empty.absurd(N.Echo.now(t, o, two, x, w, Nil{}, Nil{}, Nil{}), z)

def free(+two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), h: Gc.Alt({False{} == True{} : Bool}, N.Lane.free(two, v, u, Nil{}, Nil{}, Nil{}, Nil{}))) -> Gc.Alt({False{} == True{} : Bool}, N.Lane.free(two, x, w, Nil{}, Nil{}, Nil{}, Nil{})):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{Tuple{a, Tuple{b, c}}}}:
      Inr{Inl{(link(v, x, two, 17, 0, e, a), (link(v, x, two, 44, 0, e, b), link(v, x, two, 45, 0, e, c)))}}
    case Inr{Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{z, _}}}}}}}}}}:
      Empty.absurd(Gc.Alt({False{} == True{} : Bool}, N.Lane.free(two, x, w, Nil{}, Nil{}, Nil{}, Nil{})), z)

def piece(+g: N.Prog, +ep: U32, +i: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), h: N.Piece.now(g, ep, i, None.cells(), u, v, 0, 0, 0, False{})) -> N.Piece.now(g, ep, i, None.cells(), w, x, 0, 0, 0, False{}):
  match h:
    case Inl{Tuple{_, Tuple{+s, Tuple{z, _}}}}:
      K.none.some(S.Space, N.Piece.now(g, ep, i, None.cells(), w, x, 0, 0, 0, False{}), s, z)
    case Inr{Tuple{a, b}}:
      Inr{(before(v, x, N.Prog.two(g), ep, e, a), b)}

def Says(+t: N.Turn, +g: N.Prog, +ep: U32, +o: Nat, +i: Nat, +bs: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And(Hp.Ex(U32, z => Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), z), S.Yes(U32.is_lt(z, ep)))), Gc.And(N.Made.before(v, N.Prog.two(g), ep), N.Piece.free(i, None.cells(), 0, 0, 0))),
    Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), ep), N.Lane.has(t, g, ep, o, Nil{}, Nil{}, None.cells(), bs, v, 0, 0, 0, i)))

def says(+t: N.Turn, +g: N.Prog, +ep: U32, +o: Nat, +i: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), h: Says(t, g, ep, o, i, u, v)) -> Says(t, g, ep, o, i, w, x):
  match h:
    case Inl{Tuple{Tuple{+z, Tuple{a, b}}, Tuple{m, f}}}:
      Inl{((z, (link(v, x, N.Prog.two(g), G.At.epoch(), z, e, a), b)), (before(v, x, N.Prog.two(g), ep, e, m), f))}
    case Inr{Tuple{a, Tuple{b, Tuple{c, Tuple{d, p}}}}}:
      Inr{(link(v, x, N.Prog.two(g), G.At.epoch(), ep, e, a), (Ot.full(v, x, e, N.Prog.two(g), b), (echo(t, o, N.Prog.two(g), v, x, u, w, e, c), (free(N.Prog.two(g), v, x, u, w, e, d), piece(g, ep, i, v, x, u, w, e, p)))))}

def lane.of(+t: N.Turn, +g: N.Prog, +ep: U32, +o: Nat, +i: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, st: Gc.And(N.Status.right(v), Fc.Blank(N.Prog.nums(g), v, Nt.Wd.raw{Nil{}})), h: Says(t, g, ep, o, i, u, v), y: Hp.Ex(Mm.Buffers, x => Gc.And(V.New(v, w, x), S.View.of(w, 1n+i, N.Prog.two(g), x)))) -> Re.Own.lane(t, g, ep, o, Nil{}, Nil{}, None.cells(), w, 0, 0, 0, i):
  match st y:
    case Tuple{a, b} Tuple{+x, Tuple{Tuple{+e, _}, z}}:
      (x, ((z, (Ot.status(v, x, e, a), Ot.blank(v, x, e, N.Prog.nums(g), Nt.Wd.raw{Nil{}}, b))), says(t, g, ep, o, i, u, w, v, x, e, h)))

def lane(+t: N.Turn, +g: N.Prog, +ep: U32, +o: Nat, +i: Nat, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +hi: Gc.Le(2n+i, 64n), k: Wrote(g, ps, u, w), h: Re.Own.lane(t, g, ep, o, Nil{}, Nil{}, None.cells(), u, 0, 0, 0, i)) -> Re.Own.lane(t, g, ep, o, Nil{}, Nil{}, None.cells(), w, 0, 0, 0, i):
  match k h:
    case Tuple{ro, kp} Tuple{+v, Tuple{Tuple{y, st}, z}}:
      lane.of(t, g, ep, o, i, u, w, v, st, z, V.view(g, 0n, Nil{}, Nil{}, ps, None.cells(), u, w, 1n+i, v, Unit{}, ro, hi, {==}, kp, y))

def lanes(k: Nat, +t: N.Turn, +g: N.Prog, +ep: U32, +o: Nat, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +hk: Gc.Le(1n+k, 64n), +wr: Wrote(g, ps, u, w), h: N.Lanes.now(k, t, g, ep, o, Nil{}, Nil{}, None.cells(), u, 0, 0, 0)) -> N.Lanes.now(k, t, g, ep, o, Nil{}, Nil{}, None.cells(), w, 0, 0, 0):
  match k hk h:
    case 0n _ _:
      Unit{}
    case 1n++i +hk Tuple{a, more}:
      (lane(t, g, ep, o, i, ps, u, w, hk, wr, a), lanes(i, t, g, ep, o, ps, u, w, K.le.trans(1n+i, 2n+i, 64n, K.le.succ(i, i, K.le.refl(i)), hk), wr, more))

# The state
# ---------

def root(+g: N.Prog, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +k: Wrote(g, ps, u, w), h: N.Root.now(u, N.Prog.two(g))) -> N.Root.now(w, N.Prog.two(g)):
  match h:
    case Tuple{Tuple{+x, Tuple{a, b}}, Tuple{Tuple{+c, Tuple{d, e}}, Tuple{ls, us}}}:
      ((x, (first(g, ps, u, w, G.At.asks(), x, {==}, {==}, k, a), b)), ((c, (first(g, ps, u, w, G.At.class(), c, {==}, {==}, k, d), e)), (Us.less(N.Prog.two(g), u, w, +z => z0 => first(g, ps, u, w, G.At.less(), z, {==}, {==}, k, z0), ls), Us.used(N.Prog.two(g), u, w, +z => z0 => first(g, ps, u, w, G.At.mode(), z, {==}, {==}, k, z0), +z => z0 => first(g, ps, u, w, G.At.used(), z, {==}, {==}, k, z0), +z => z0 => first(g, ps, u, w, G.At.away.now(), z, {==}, {==}, k, z0), us))))

# what the state says of the machine of the first lane
def Machine(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +a: S.All, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Ss.Call, c => Hp.Ex(Maybe<&2, Ss.Call>, ck => Gc.And({a == N.Alone(c, ck) : S.All}, Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 0n, N.Prog.two(g), v), N.Halts.at.far(Some{i}, g, q, c, ck, v))))))

# LEMMA
def stop(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +a: S.All, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +h0: Gc.Le(w0, 64n), +ot: S.Yes(U32.is_lt(N.Other(r), 2)), +k: Wrote(g, ps, u, w), m: Machine(I.Next(0n, i), g, q, a, w), h: L.Open.stop.far(Some{i}, N.Turn{g, q, s, r, e, wd}, 0n, w0, a, u)) ->
  L.Open.stop.far(Some{I.Next(0n, i)}, N.Turn{g, q, s, r, e, wd}, 0n, w0, a, w):
  match h:
    case Tuple{_, Tuple{la, Tuple{_, Tuple{Tuple{ep, rn}, Tuple{Tuple{mo, lt}, Tuple{Tuple{fi, bq}, Tuple{_, bk}}}}}}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +pr = {told(g, ps, u, w, k) : Td.Pre(g, 0n, Nil{}, Nil{}, ps, None.cells(), u, w)}
      (m, (lanes(Nat.sub(N.Lanes.most(), 1n), t, g, e, 1n, ps, u, w, {==}, k, la), (Unit{}, ((first(g, ps, u, w, G.At.epoch(), e, {==}, {==}, k, ep), root(g, ps, u, w, k, rn)), ((first(g, ps, u, w, G.At.mode(), G.Mode.stop(), {==}, {==}, k, mo), lt),
        ((Bo.firsts.of(g, 0n, Nil{}, Nil{}, ps, None.cells(), u, w, N.Other(r), e, w0, G.Mode.stop(), 0, 0, 0, ot, pr, fi), Bo.quiets(w0, g, 0n, Nil{}, Nil{}, ps, None.cells(), u, w, N.Other(r), e, h0, ot, pr, bq)), (Inl{{==}}, Bo.banks.of(g, 0n, Nil{}, Nil{}, ps, None.cells(), u, w, r, 0n, wd, pr, bk))))))))
