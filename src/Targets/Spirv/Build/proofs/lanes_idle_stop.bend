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
import ./lanes_rest.bend as Re
import ./lanes_rest_boards.bend as Bo
import ./lanes_rest_others.bend as Ot
import ./lanes_rest_told.bend as Td
import ./lanes_rest_view.bend as V
import ./lanes_lane.bend as La
import ./lanes_idle_bare.bend as Ib
import ./lanes_inside_stop.bend as Ih
import ./lanes_still.bend as Q
import ./lanes_still_first.bend as Sf
import ./lanes_rests_first.bend as F
import ./lanes_rests_slot.bend as Mw
import ./lanes_reads.bend as Rd
import ./lanes_waits_open.bend as O
import ../../Machine/proofs/banks.bend as Bk

# A lane with nothing to do in a stop, when it has saved
# ======================================================
#
# The program is alone at a call, and no other lane has a task or a space. The lane 1 + k wrote only its own slice: LEMMA stop takes N.Mid.stop.far before the save to L.Open.stop.far after it. u, w: the memory before and after it.

def None.cells() -> S.Cells:
  Ih.None.cells()

# The lanes
# ---------

def echo(+t: N.Turn, +o: Nat, +o2: Nat, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), h: N.Echo.now(t, o, two, v, u, Nil{}, Nil{}, Nil{})) -> N.Echo.now(t, o2, two, x, w, Nil{}, Nil{}, Nil{}):
  match h:
    case Inl{a}:
      Inl{Ih.link(v, x, two, G.At.echo(), 0, e, a)}
    case Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{z, _}}}}}}}}:
      Empty.absurd(N.Echo.now(t, o2, two, x, w, Nil{}, Nil{}, Nil{}), z)

def says(+t: N.Turn, +g: N.Prog, +ep: U32, +o: Nat, +o2: Nat, +i: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), h: Ih.Says(t, g, ep, o, i, u, v)) -> Ih.Says(t, g, ep, o2, i, w, x):
  match h:
    case Inl{Tuple{Tuple{+z, Tuple{a, b}}, Tuple{m, f}}}:
      Inl{((z, (Ih.link(v, x, N.Prog.two(g), G.At.epoch(), z, e, a), b)), (Ih.before(v, x, N.Prog.two(g), ep, e, m), f))}
    case Inr{Tuple{a, Tuple{b, Tuple{c, Tuple{d, p}}}}}:
      Inr{(Ih.link(v, x, N.Prog.two(g), G.At.epoch(), ep, e, a), (Ot.full(v, x, e, N.Prog.two(g), b), (echo(t, o, o2, N.Prog.two(g), v, x, u, w, e, c), (Ih.free(N.Prog.two(g), v, x, u, w, e, d), Ih.piece(g, ep, i, v, x, u, w, e, p)))))}

def lane.of(+t: N.Turn, +g: N.Prog, +ep: U32, +o: Nat, +o2: Nat, +i: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, st: Gc.And(N.Status.right(v), Fc.Blank(N.Prog.nums(g), v, Nt.Wd.raw{Nil{}})), h: Ih.Says(t, g, ep, o, i, u, v), y: Hp.Ex(Mm.Buffers, x => Gc.And(V.New(v, w, x), S.View.of(w, 1n+i, N.Prog.two(g), x)))) -> Re.Own.lane(t, g, ep, o2, Nil{}, Nil{}, None.cells(), w, 0, 0, 0, i):
  match st y:
    case Tuple{a, b} Tuple{+x, Tuple{Tuple{+e, _}, z}}:
      (x, ((z, (Ot.status(v, x, e, a), Ot.blank(v, x, e, N.Prog.nums(g), Nt.Wd.raw{Nil{}}, b))), says(t, g, ep, o, o2, i, u, w, v, x, e, h)))

# the lane itself, when only the count of the lanes that are done is another one
def same.of(+t: N.Turn, +g: N.Prog, +ep: U32, +o: Nat, +o2: Nat, +i: Nat, +u: Mm.Buffers, h: Re.Own.lane(t, g, ep, o, Nil{}, Nil{}, None.cells(), u, 0, 0, 0, i)) -> Re.Own.lane(t, g, ep, o2, Nil{}, Nil{}, None.cells(), u, 0, 0, 0, i):
  match h:
    case Tuple{+v, Tuple{Tuple{y, st}, z}}:
      (v, ((y, st), says(t, g, ep, o, o2, i, u, u, v, v, {==}, z)))

def Wrote(+g: N.Prog, +k: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Re.Room(N.Prog.two(g)), F.Keep(g, k, None.cells(), u, w))

def lane(+t: N.Turn, +g: N.Prog, +ep: U32, +o: Nat, +o2: Nat, +k: Nat, +i: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +hi: Gc.Le(2n+i, 64n), +ne: {Nat.is_eq(1n+i, 1n+k) == False{} : Bool}, wr: Wrote(g, k, u, w), h: Re.Own.lane(t, g, ep, o, Nil{}, Nil{}, None.cells(), u, 0, 0, 0, i)) -> Re.Own.lane(t, g, ep, o2, Nil{}, Nil{}, None.cells(), w, 0, 0, 0, i):
  match wr h:
    case Tuple{ro, kp} Tuple{+v, Tuple{Tuple{y, st}, z}}:
      lane.of(t, g, ep, o, o2, i, u, w, v, st, z, V.view(g, 1n+k, Nil{}, Nil{}, Nil{}, None.cells(), u, w, 1n+i, v, Unit{}, ro, hi, ne, kp, y))

def lane.if(b: Bool, +t: N.Turn, +g: N.Prog, +ep: U32, +o: Nat, +o2: Nat, +k: Nat, +i: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +hi: Gc.Le(2n+i, 64n), +wr: Wrote(g, k, u, w), +e: {Nat.is_eq(1n+i, 1n+k) == b : Bool}, h: Re.Own.lane(t, g, ep, o, Nil{}, Nil{}, None.cells(), u, 0, 0, 0, i)) -> Gc.Alt({1n+i == 1n+k : Nat}, Re.Own.lane(t, g, ep, o2, Nil{}, Nil{}, None.cells(), w, 0, 0, 0, i)):
  match b e:
    case True{} +e:
      Inl{K.eq.nat(1n+i, 1n+k, e)}
    case False{} +e:
      Inr{lane(t, g, ep, o, o2, k, i, u, w, hi, e, wr, h)}

def lanes(j: Nat, +t: N.Turn, +g: N.Prog, +ep: U32, +o: Nat, +o2: Nat, +k: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +hk: Gc.Le(1n+j, 64n), +wr: Wrote(g, k, u, w), h: N.Lanes.now(j, t, g, ep, o, Nil{}, Nil{}, None.cells(), u, 0, 0, 0)) -> Re.Lanes.but(j, 1n+k, t, g, ep, o2, Nil{}, Nil{}, None.cells(), w, 0, 0, 0):
  match j hk h:
    case 0n _ _:
      Unit{}
    case 1n++i +hk Tuple{a, more}:
      (lane.if(Nat.is_eq(1n+i, 1n+k), t, g, ep, o, o2, k, i, u, w, hk, wr, {==}, a), lanes(i, t, g, ep, o, o2, k, u, w, K.le.trans(1n+i, 2n+i, 64n, K.le.succ(i, i, K.le.refl(i)), hk), wr, more))

def all(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +k: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +l63: Gc.Le(1n+k, 63n), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ro: Re.Room(N.Prog.two(g)), +kp: F.Keep(g, k, None.cells(), u, w), +mv: Mw.Moved(N.Prog.two(g), 1n+k, u, w), +h: N.Lanes.now(63n, N.Turn{g, q, s, r, e, wd}, g, e, 1n+k, Nil{}, Nil{}, None.cells(), u, 0, 0, 0)) -> N.Lanes.now(63n, N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, Nil{}, Nil{}, None.cells(), w, 0, 0, 0):
  +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
  Ot.fill(63n, t, g, e, k, Nil{}, Nil{}, 2n+k, None.cells(), w, 0, 0, 0, lanes(63n, t, g, e, 1n+k, 2n+k, k, u, w, {==}, (ro, kp), h),
    Ib.slot(g, q, s, r, e, wd, k, u, w, hw, hr, (kp, (ro, (Unit{}, Unit{}))), Nil{}, Nil{}, 0, 0, 0, mv, same.of(t, g, e, 1n+k, 2n+k, k, u, Rd.lane.at(63n, k, t, g, e, 1n+k, Nil{}, Nil{}, None.cells(), u, 0, 0, 0, h, l63))))

# The first lane
# --------------

def words(n: Nat, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0)) -> Q.Words.sim(n, False{}, False{}, Sl.Slice.links(two), v, x):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Inr{V.at.read(v, x, 0, Gr.U(p), e)}, words(p, two, v, x, e))

def sim(+two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), +sh: Sc.Shared.same(x, v)) -> Q.Sim(False{}, False{}, two, v, x):
  (words(Sl.Slice.size(two), two, v, x, e), (Inl{(V.at.read(v, x, 0, 4, e), (V.at.read(v, x, 0, 3, e), (V.at.read(v, x, 0, 2, e), (V.at.read(v, x, 0, 1, e), (V.at.read(v, x, 0, 0, e), Unit{})))))}, sh))

def one(+a: Mm.Buffers, +b: Mm.Buffers, +i: U32, h: Sc.Buffer.same(a, b, i)) -> Sc.Buffer.same(b, a, i):
  Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(a, i), Mm.Buffers.at(b, i), h)

def flip(+a: Mm.Buffers, +b: Mm.Buffers, h: Sc.Shared.same(a, b)) -> Sc.Shared.same(b, a):
  match h:
    case Tuple{+x, Tuple{+y, +z}}:
      (one(a, b, 1, x), (one(a, b, 2, y), one(a, b, 3, z)))

def shared(+u: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +w: Mm.Buffers, a: Sc.Shared.same(v, u), b: Sc.Shared.same(x, w), d: Sc.Shared.same(w, u)) -> Sc.Shared.same(x, v):
  F.shared.of(v, u, w, x, flip(v, u, a), flip(x, w, b), d)

def halts.of(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +vv: S.View.of(u, 0n, N.Prog.two(g), v), +wu: Sc.Shared.same(w, u), h: N.Halts.at.far(ix, g, q, c, ck, v), y: Hp.Ex(Mm.Buffers, x => Gc.And(V.New(v, w, x), S.View.of(w, 0n, N.Prog.two(g), x)))) -> Hp.Ex(Mm.Buffers, x => Gc.And(S.View.of(w, 0n, N.Prog.two(g), x), N.Halts.at.far(ix, g, q, c, ck, x))):
  match y:
    case Tuple{+x, Tuple{Tuple{+e, +sh}, +z}}:
      +xv = {shared(u, v, x, w, Ot.shared(u, 0n, N.Prog.two(g), v, vv), sh, wu) : Sc.Shared.same(x, v)}
      (x, (z, Sf.halts(ix, g, q, c, ck, False{}, False{}, v, x, sim(N.Prog.two(g), v, x, e, xv), (Inl{((V.at.read(x, v, 0, 5, one(x, v, 0, e)), (V.at.read(x, v, 0, 4, one(x, v, 0, e)), (V.at.read(x, v, 0, 3, one(x, v, 0, e)), Unit{}))), V.at.read(v, x, 0, 0, e))}, Inl{V.at.read(v, x, 0, 0, e)}), h)))

def halts(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +k: Nat, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +w: Mm.Buffers, +wu: Sc.Shared.same(w, u), wr: Wrote(g, k, u, w), h: Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(u, 0n, N.Prog.two(g), v), N.Halts.at.far(ix, g, q, c, ck, v)))) -> Hp.Ex(Mm.Buffers, x => Gc.And(S.View.of(w, 0n, N.Prog.two(g), x), N.Halts.at.far(ix, g, q, c, ck, x))):
  match wr h:
    case Tuple{ro, kp} Tuple{+v, Tuple{+y, a}}:
      halts.of(ix, g, q, c, ck, u, w, v, y, wu, a, V.view(g, 1n+k, Nil{}, Nil{}, Nil{}, None.cells(), u, w, 0n, v, Unit{}, ro, {==}, {==}, kp, y))

# The state
# ---------

def said(+k: Nat, +two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +c: Bool, +e: U32, +wd: Nat, +m: Q.Sim(False{}, False{}, two, u, w), h: N.Said.first(1n+k, N.Firsts(u, two, Me.Bit(c), e, wd, G.Mode.stop(), 0, 0, 0))) -> N.Said.first(1n+k, N.Firsts(w, two, Me.Bit(c), e, wd, G.Mode.stop(), 0, 0, 0)):
  match h:
    case Inl{z}:
      Inl{z}
    case Inr{f}:
      Inr{Sf.firsts(1n+k, False{}, two, u, w, c, e, wd, G.Mode.stop(), 0, 0, 0, m, Inr{{==}}, f)}

# LEMMA
def stop(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +w0: Nat, +k: Nat, +a: S.All, +u: Mm.Buffers, +w: Mm.Buffers, +l64: Gc.Le(2n+k, 64n), +l63: Gc.Le(1n+k, 63n), +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(Me.Bit(c), 2)), +hb: S.Yes(U32.is_lt(N.Other(Me.Bit(c)), 2)), +ro: Re.Room(N.Prog.two(g)), +kp: F.Keep(g, k, None.cells(), u, w), +mv: Mw.Moved(N.Prog.two(g), 1n+k, u, w), h: N.Mid.stop.far(ix, O.T(g, q, s, c, e, wd), 1n+k, w0, a, u)) -> La.Open.stop.far(ix, O.T(g, q, s, c, e, wd), 1n+k, w0, a, w):
  match h:
    case Tuple{Tuple{Tuple{+cc, Tuple{+ck, Tuple{x1, x2}}}, Tuple{+x3, Tuple{x4, Tuple{Tuple{x5, x6}, Tuple{x7, x8}}}}}, Tuple{Tuple{x9, y1}, Tuple{y2, y3}}}:
      +two = {N.Prog.two(g) : Nat}
      +sh = {F.shared(two, 1n+k, u, w, mv) : Sc.Shared.same(w, u)}
      +m = {F.sim(g, k, None.cells(), u, w, ro, sh, kp) : Q.Sim(False{}, False{}, two, u, w)}
      +pr = {(ro, (kp, (Unit{}, Unit{}))) : Td.Pre(g, 1n+k, Nil{}, Nil{}, Nil{}, None.cells(), u, w)}
      +o = {Equal.sym(U32, N.Other(Me.Bit(c)), Me.Bit(Bool.not(c)), Bk.other(c)) : {Me.Bit(Bool.not(c)) == N.Other(Me.Bit(c)) : U32}}
      ((cc, (ck, (x1, halts(ix, g, q, k, cc, ck, u, w, sh, (ro, kp), x2)))), (all(g, q, s, Me.Bit(c), e, wd, k, u, w, l63, hw, hr, ro, kp, mv, x3), (Bo.quiets(1n+k, g, 1n+k, Nil{}, Nil{}, Nil{}, None.cells(), u, w, Me.Bit(c), e, K.le.trans(1n+k, 2n+k, 64n, K.le.succ(1n+k, 1n+k, K.le.refl(1n+k)), l64), hr, pr, x4),
        ((Q.link(False{}, False{}, two, u, w, 47n, e, m, {==}, {==}, x5), Sf.asks(False{}, False{}, two, u, w, m, x6)), ((Q.link(False{}, False{}, two, u, w, 49n, G.Mode.stop(), m, {==}, {==}, x7), x8),
          (((%o : N.Firsts(w, two, _, e, w0, G.Mode.stop(), 0, 0, 0); Sf.firsts(1n+k, False{}, two, u, w, Bool.not(c), e, w0, G.Mode.stop(), 0, 0, 0, m, Inr{{==}}, (%Bk.other(c) : N.Firsts(u, two, _, e, w0, G.Mode.stop(), 0, 0, 0); x9))),
              Bo.quiets(w0, g, 1n+k, Nil{}, Nil{}, Nil{}, None.cells(), u, w, N.Other(Me.Bit(c)), e, h0, hb, pr, y1)),
            (said(k, two, u, w, c, e, wd, m, y2), Bo.banks.of(g, 1n+k, Nil{}, Nil{}, Nil{}, None.cells(), u, w, Me.Bit(c), 1n+k, wd, pr, y3))))))))
