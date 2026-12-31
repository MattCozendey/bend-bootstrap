import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_bridge.bend as Br
import ./lanes_kept_same.bend as Ks
import ./lanes_lane.bend as La
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_board.bend as Lb
import ./lanes_left_decided.bend as De
import ./lanes_left_facts.bend as Fa
import ./lanes_left_given.bend as Gv
import ./lanes_left_join.bend as Lj
import ./lanes_left_law.bend as Ll
import ./lanes_left_reads.bend as Ld
import ./lanes_left_records.bend as Re
import ./lanes_left_shared.bend as Sh
import ./lanes_left_starts.bend as Ls
import ./lanes_left_state.bend as Lt
import ./lanes_left_way.bend as Lw
import ./lanes_left_which.bend as Lh
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_reads.bend as Lr
import ./lanes_state.bend as S

# Reads.law
# =========
#
# What a lane that leaves reads (Reads.law of ./lanes_left_law.bend), from Decides of ./lanes_lane.bend. The state is one of three: all lanes work, or the first lane has stopped the others in this dispatch: then ./lanes_left_join.bend
# says it. Or a stop began before: then no lane but the first one has anything, and none leaves. Two named premises: Regs.law of ./lanes_left_state.bend and Owed.law of ./lanes_left_records.bend.

def Xs() -> Data:
  List<&2, U32>

def small(+two: Nat, +w: Nat, +bs: Mm.Buffers, h: Gv.Given(two, w, bs)) -> Sw.Small(two):
  (a, _) = h
  a

# All lanes work
# --------------

def lead(a: S.All, h: S.All.once(a)) -> S.Tasks.lead(N.All.tasks(a)):
  match a h:
    case S.All{_, _, _} Tuple{+l, _}:
      l

def once(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +ts: List<&2, S.Task>, +cl: S.Cells, +ds: Mm.Buffers, +p: U32, +m: U32, +dd: U32, h: N.Others.now.far(i, N.Turn{g, q, s, Me.Bit(c), e, w}, 1n+k, a, ts, cl, ds, p, m, dd)) -> S.Tasks.lead(N.All.tasks(a)):
  match h:
    case Tuple{Tuple{_, Tuple{_, +o}}, _}:
      lead(a, o)

def on(regs: Lt.Regs.law(), owed: Re.Owed.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +tn: U32, +ds: Mm.Buffers, +hw: Gc.Le(2n+k, w), +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +ks: Ks.Same(ds, bs), +gv: Gv.Given(N.Prog.two(g), w, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +sy: Lw.Says(Gr.U(1n+k), Me.St{vs, bs}), +sa: Lh.Says(bs, N.Prog.two(g), 1n+k), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +rd: Lb.Read(k, N.Prog.two(g), Bool.not(c), e, vs, bs, w0), h: N.Mid.on.far(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, w}, 1n+k, w0, a, ds)) -> Ld.Some.reads(k, vs, bs):
  match h:
    case Tuple{+cl, Tuple{+m0, Tuple{+p, Tuple{+m, Tuple{+dd, Tuple{Tuple{+ot, _}, Tuple{Tuple{+rn, _}, _}}}}}}}:
      Lj.reads(regs, owed, Some{j}, g, q, s, c, e, w, k, w0, a, N.All.tasks(a), cl, ds, p, m, dd, tn, vs, bs, hw, l64, n64, small(N.Prog.two(g), w, bs, gv), ks, gv, dc, sy, sa, ep, rd, (Inl{{==}}, (ot, rn)))

# The first lane has stopped the others in this dispatch
# ------------------------------------------------------

def off(regs: Lt.Regs.law(), owed: Re.Owed.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +tn: U32, +ds: Mm.Buffers, +hw: Gc.Le(2n+k, w), +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +ks: Ks.Same(ds, bs), +gv: Gv.Given(N.Prog.two(g), w, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +sy: Lw.Says(Gr.U(1n+k), Me.St{vs, bs}), +sa: Lh.Says(bs, N.Prog.two(g), 1n+k), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +rd: Lb.Read(k, N.Prog.two(g), Bool.not(c), e, vs, bs, w0), h: N.Mid.off.far(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, w}, 1n+k, w0, a, ds)) -> Ld.Some.reads(k, vs, bs):
  match h:
    case Tuple{+cl, Tuple{+p, Tuple{+m, Tuple{+dd, Tuple{_, Tuple{+ot, Tuple{_, Tuple{Tuple{+rn, _}, _}}}}}}}}:
      Lj.reads(regs, owed, None{}, g, q, s, c, e, w, k, w0, a, S.Tasks.rest(N.All.tasks(a)), cl, ds, p, m, dd, tn, vs, bs, hw, l64, n64, small(N.Prog.two(g), w, bs, gv), ks, gv, dc, sy, sa, ep, rd, (Inr{({==}, once(None{}, g, q, s, c, e, w, d, k, w0, most, a, j, us, vs, bs, S.Tasks.rest(N.All.tasks(a)), cl, ds, p, m, dd, ot))}, (ot, rn)))

# A stop began before
# -------------------

def given(+two: Nat, +v: Mm.Buffers, +ds: Mm.Buffers, h: N.Lane.gone(two, v, ds, Nil{}, Nil{}, Nil{}, Nil{})) -> Empty:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+x, _}}}}}}}}:
      x

def nobody(+g: N.Prog, +c: Bool, +e: U32, +w: Nat, +k: Nat, +ds: Mm.Buffers, h: Lh.Either.way(g, Me.Bit(c), e, w, Nil{}, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, ds, 1n+k)) -> Empty:
  match h:
    case Inl{Tuple{_, Tuple{+x, _}}}:
      x
    case Inr{Tuple{+v, Tuple{_, Tuple{_, +z}}}}:
      given(N.Prog.two(g), v, ds, z)

def stop(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +tn: U32, +ds: Mm.Buffers, +hw: Gc.Le(2n+k, w), +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +ks: Ks.Same(ds, bs), +gv: Gv.Given(N.Prog.two(g), w, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +sy: Lw.Says(Gr.U(1n+k), Me.St{vs, bs}), +sa: Lh.Says(bs, N.Prog.two(g), 1n+k), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +rd: Lb.Read(k, N.Prog.two(g), Bool.not(c), e, vs, bs, w0), h: N.Mid.stop.far(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, w}, 1n+k, w0, a, ds)) -> Empty:
  match h:
    case Tuple{Tuple{_, Tuple{+ln, _}}, _}:
      +sm = small(N.Prog.two(g), w, bs, gv)
      +vx = Sh.view(k, g, q, s, c, e, w, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, ds, 0, 0, 0, Lr.lane.at(63n, k, N.Turn{g, q, s, Me.Bit(c), e, w}, g, e, 1n+k, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, ds, 0, 0, 0, ln, l64))
      nobody(g, c, e, w, k, ds, Lh.which(None{}, k, g, q, s, c, e, w, 1n+k, Nil{}, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, ds, 0, 0, 0, l64, sm, Sh.link(N.Prog.two(g), 1n+k, bs, ds, 17n, 17, 4, sm, ks, {==}, {==}, vx, sa), Sh.link(N.Prog.two(g), 1n+k, bs, ds, 47n, G.At.epoch(), e, sm, ks, {==}, {==}, vx, ep), Inl{{==}}, Unit{}, ln))

def modes(regs: Lt.Regs.law(), owed: Re.Owed.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +tn: U32, +ds: Mm.Buffers, +hw: Gc.Le(2n+k, w), +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +ks: Ks.Same(ds, bs), +gv: Gv.Given(N.Prog.two(g), w, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +sy: Lw.Says(Gr.U(1n+k), Me.St{vs, bs}), +sa: Lh.Says(bs, N.Prog.two(g), 1n+k), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +rd: Lb.Read(k, N.Prog.two(g), Bool.not(c), e, vs, bs, w0), h: Gc.Alt(N.Mid.on.far(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, w}, 1n+k, w0, a, ds), Gc.Alt(N.Mid.off.far(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, w}, 1n+k, w0, a, ds), N.Mid.stop.far(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, w}, 1n+k, w0, a, ds)))) -> Ld.Some.reads(k, vs, bs):
  match h:
    case Inl{+x}:
      on(regs, owed, g, q, s, c, e, w, d, k, w0, most, a, j, us, vs, bs, tn, ds, hw, l64, n64, ks, gv, dc, sy, sa, ep, rd, x)
    case Inr{Inl{+x}}:
      off(regs, owed, g, q, s, c, e, w, d, k, w0, most, a, j, us, vs, bs, tn, ds, hw, l64, n64, ks, gv, dc, sy, sa, ep, rd, x)
    case Inr{Inr{+x}}:
      Empty.absurd(Ld.Some.reads(k, vs, bs), stop(g, q, s, c, e, w, d, k, w0, most, a, j, us, vs, bs, tn, ds, hw, l64, n64, ks, gv, dc, sy, sa, ep, rd, x))

# The memory of the state
# -----------------------

def same(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, +y: Me.St, d: Fa.Decided(k, two, tn, b, vs, bs), sa: Lh.Says(bs, two, 1n+k), +run: {La.Does(La.Kept.code(), Gr.U(1n+k), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>}) -> Ks.Same(C.St.bs(y), bs):
  match d sa:
    case Tuple{Tuple{+en, Tuple{+sl, +sm}}, Tuple{_, Tuple{_, Tuple{Tuple{+c2, +c4}, Tuple{+hf, Tuple{_, +hl}}}}}} Tuple{+v, Tuple{+vw, _}}:
      Ks.flip(bs, C.St.bs(y), Ls.same(k, two, tn, vs, bs, v, y, sl, Le.room(vs, en), sm, vw, c2, c4, hf, hl, run))

def started(regs: Lt.Regs.law(), owed: Re.Owed.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +hw: Gc.Le(2n+k, w), +l64: Gc.Le(2n+k, 64n), +gv: Gv.Given(N.Prog.two(g), w, bs), +bd: La.Boarded(De.H(g, q, s, c, e, w, d, 1n+k, w0, most, a, j, us), Me.St{vs, bs}), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +y: Me.St, +run: {La.Does(La.Kept.code(), Gr.U(1n+k), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>},
    h: De.Start(k, N.Prog.two(g), Bool.not(c), vs, bs), wi: N.Within.far(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, w}, 1n+k, w0, a, C.St.bs(y))) -> Ld.Some.reads(k, vs, bs):
  match h wi:
    case Tuple{+tn, Tuple{+dc, Tuple{+sy, +sa}}} Tuple{Tuple{+md, _}, Tuple{+n64, _}}:
      modes(regs, owed, g, q, s, c, e, w, d, k, w0, most, a, j, us, vs, bs, tn, C.St.bs(y), hw, l64, n64, same(k, N.Prog.two(g), tn, Bool.not(c), vs, bs, y, dc, sa, run), gv, dc, sy, sa, ep, Sh.read(g, q, s, c, e, w, d, k, w0, most, a, j, us, vs, bs, bd), md)

# The lane is not the first one
# -----------------------------

def H(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers) -> La.Here:
  La.Here{N.Turn{g, q, s, r, e, w}, d, l, w0, most, a, j, us}

# all that the law gives
def Given(+h: La.Here, +x: Me.St) -> Data:
  Gc.And({La.Way.of(h, x) == La.Way.leaves{} : La.Way}, Ll.Seen(h, x))

def width(+two: Nat, +w: Nat, +bs: Mm.Buffers, h: Gv.Given(two, w, bs)) -> Gc.Le(w, N.Lanes.most()):
  (_, (x, _)) = h
  x

def none.of(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +w: Nat, +e0: {La.Here.l(h) == 0n : Nat}, +r: L.Room(vs), +way: {La.Way.of(h, Me.St{vs, bs}) == La.Way.leaves{} : La.Way}, +hf: Ag.Still(La.Fixed.code(), Gr.U(0n), vs, bs), g: Gv.Given(two, w, bs)) -> Empty:
  match g:
    case Tuple{_, Tuple{_, Tuple{+c4, Tuple{Tuple{+tn, +c2}, _}}}}:
      De.first(h, vs, bs, two, tn, e0, r, c2, c4, way, hf)

def fixed(+h: La.Here, x: Me.St, k: La.Known(h, x)) -> Ag.Still(La.Fixed.code(), La.Here.n(h), C.St.vs(x), C.St.bs(x)):
  match x k:
    case Me.St{_, _} Tuple{+a, _}:
      a

def lane(regs: Lt.Regs.law(), owed: Re.Owed.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +d: M.Disp, l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +le: Gc.Le(1n+l, w), h: Given(H(g, q, s, Me.Bit(c), e, w, d, l, w0, most, a, j, us), Me.St{vs, bs})) -> Hp.Ex(Ll.Reads, r => Ll.Reads.right(r, l, vs, bs)):
  match l le h:
    case 0n _ Tuple{+way, Tuple{Tuple{_, Tuple{+kn, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ft, _}}}}}}}, _}}:
      +hh = {H(g, q, s, Me.Bit(c), e, w, d, 0n, w0, most, a, j, us) : La.Here}
      Empty.absurd(Hp.Ex(Ll.Reads, r => Ll.Reads.right(r, 0n, vs, bs)), none.of(hh, vs, bs, N.Prog.two(g), w, {==}, Lv.room(hh, Me.St{vs, bs}, kn), way, fixed(hh, Me.St{vs, bs}, kn), Gv.given(d, N.Prog.two(g), w, bs, ft)))
    case 1n+(+k) +le Tuple{+way, Tuple{Tuple{Tuple{+st, Tuple{+ru, +fr}}, Tuple{+kn, Tuple{+lo, Tuple{+bd, Tuple{_, Tuple{+ep, Tuple{+ft, _}}}}}}}, Tuple{+y, Tuple{+run, Tuple{+wi, _}}}}}:
      +gv = Gv.given(d, N.Prog.two(g), w, bs, ft)
      +l64 = {K.le.trans(2n+k, w, 64n, le, width(N.Prog.two(g), w, bs, gv)) : Gc.Le(2n+k, 64n)}
      started(regs, owed, g, q, s, c, e, w, d, k, w0, most, a, j, us, vs, bs, le, l64, gv, bd, ep, y, run, De.start(g, q, s, c, e, w, d, k, w0, most, a, j, us, vs, bs, l64, gv, way, st, ru, fr, kn, lo, ep), wi)

# The bank
# --------

def low(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +w0: Nat, +a: S.All, +ds: Mm.Buffers, h: N.Within.far(i, N.Turn{g, q, s, r, e, w}, o, w0, a, ds)) -> S.Yes(U32.is_lt(r, 2)):
  match h:
    case Tuple{Tuple{Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+x, _}}}}}}}}}}, _}, _}:
      x
    case Tuple{Tuple{Inr{Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+x, _}, _}}}}}}}}}}}}}}, _}, _}:
      x
    case Tuple{Tuple{Inr{Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{+x, _}}}}}}, _}, _}:
      x

def banks(+h: La.Here, +x: Me.St, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +et: {La.Here.t(h) == N.Turn{g, q, s, r, e, w} : N.Turn}, k: Ll.Seen(h, x)) -> S.Yes(U32.is_lt(r, 2)):
  match k:
    case Tuple{_, Tuple{+y, Tuple{_, Tuple{+wi, _}}}}:
      low(Some{La.Here.j(h)}, g, q, s, r, e, w, La.Here.l(h), La.Here.w0(h), La.Here.a(h), C.St.bs(y), (%et : N.Within.far(Some{La.Here.j(h)}, _, La.Here.l(h), La.Here.w0(h), La.Here.a(h), C.St.bs(y)); wi))

def go(regs: Lt.Regs.law(), owed: Re.Owed.law(), h: La.Here, x: Me.St, +le: Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))), +k: Given(h, x)) -> Hp.Ex(Ll.Reads, r => Ll.Reads.right(r, La.Here.l(h), C.St.vs(x), C.St.bs(x))):
  match h x le k:
    case La.Here{N.Turn{+g, +q, +s, +r, +e, +w}, +d, +l, +w0, +most, +a, +j, +us} Me.St{+vs, +bs} +le Tuple{+way, +sn}:
      +c = U32.is_eq(r, 1)
      +hh = {H(g, q, s, r, e, w, d, l, w0, most, a, j, us) : La.Here}
      +xx = {Me.St{vs, bs} : Me.St}
      +er = {Br.bit.of(r, banks(hh, xx, g, q, s, r, e, w, {==}, sn)) : {Me.Bit(c) == r : U32}}
      lane(regs, owed, g, q, s, c, e, w, d, l, w0, most, a, j, us, vs, bs, le, (%Equal.sym(U32, Me.Bit(c), r, er) : Given(H(g, q, s, _, e, w, d, l, w0, most, a, j, us), xx); (way, sn)))

# LEMMA
def reads(regs: Lt.Regs.law(), owed: Re.Owed.law()) -> Ll.Reads.law():
  +h => +x => +le => +way => +sn => go(regs, owed, h, x, le, (way, sn))

# LEMMA. Decide.law of this way, from the two named premises and the state after the pass
def leaves(regs: Lt.Regs.law(), owed: Re.Owed.law(), after: Ll.After.law()) -> La.Decide.law(La.Way.leaves{}):
  Ll.leaves(reads(regs, owed), after)
