# What Decides says of a lane that goes on
# ========================================
#
# As ./lanes_left_decided.bend, for a lane with work of an offer: the lane 1 + k has its variables, its link 17 is 1, so it has not forgotten its entries, and it loaded them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_lane.bend as La
import ./lanes_lane_sets.bend as Ls
import ./lanes_lane_vars.bend as Lv
import ./lanes_inside_find.bend as If
import ./lanes_left_decided.bend as De
import ./lanes_left_facts.bend as Fa
import ./lanes_left_given.bend as Gv
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_takes_on.bend as Tk
import ./lanes_works_way.bend as Wy

def Xs() -> Data:
  List<&2, U32>

def Start(+k: Nat, +two: Nat, +b: Bool, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, tn => Gc.And(Fa.Decided(k, two, tn, b, vs, bs), Gc.And(Wy.Says(Gr.U(1n+k), Me.St{vs, bs}), If.Works(1n+k, two, bs))))

def seventeen(+k: Nat, +two: Nat, +tn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +r: L.Room(vs), +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v), +wh: L.Has.all(Lv.Where(1n+k, two, tn), vs), +sy: Wy.Says(Gr.U(1n+k), Me.St{vs, bs})) -> If.Works(1n+k, two, bs):
  +d = Tk.Val(v, two, 17)
  +ps = {[V.Cell{1n, 17, A.Num{d}}] : V.Cells()}
  +fi = Ln.fine(two, sm)
  +e = {Wy.does(Gr.U(1n+k), vs, bs, d, r, Ls.link(17, d, Gr.U(1n+k), vs, bs, two, Ls.At(1n+k, two), ps, r, fi, Ls.near(k, two, tn, vs, wh), (Tk.read(bs, two, 1n+k, v, 17n, 17, sm, vw, {==}, {==}, {==}), Unit{}), {==}), sy) : {d == 1 : U32}}
  (v, (vw, (%e : S.Link.is(v, two, 17, _); Tk.val(bs, two, 1n+k, v, 17n, {==}, sm, vw))))

# it has not forgotten its entries
def forgot(+bs: Mm.Buffers, +two: Nat, +l: Nat, +sm: Sw.Small(two), h: N.Lane.link(bs, two, l, 17, 0), +sa: If.Works(l, two, bs)) -> Empty:
  match h:
    case Tuple{+u, Tuple{+uw, +a}}:
      If.one(0, l, two, bs, u, Empty, sm, uw, sa, a, {==})

def start.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +en: Le.Enough(vs), +sl: Se.Small(1n+k), +sm: Sw.Small(N.Prog.two(g)), +st: Bt.Vars.has(vs, G.Stage(), 9), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +bk: Bt.Vars.has(vs, G.Bank(), Me.Bit(Bool.not(c))), +tn: U32, +c2: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +c4: {Me.Read(bs, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Maybe<&2, U32>},
    +hf: Ag.Still(La.Fixed.code(), Gr.U(1n+k), vs, bs), +hw: Ag.Still(G.Group.slice(La.Words.code(1n+k)), Gr.U(1n+k), vs, bs), +sy: Wy.Says(Gr.U(1n+k), Me.St{vs, bs}), +sa: If.Works(1n+k, N.Prog.two(g), bs), z: La.Zeros([G.Fail(), G.Goes(), G.Again(), G.Taken(), G.Wish(), G.Flat(), G.Late.var()], Me.St{vs, bs}), l: La.Loaded(De.H(g, q, s, c, e, w, d, 1n+k, w0, most, a, j, us), Me.St{vs, bs})) -> Start(k, N.Prog.two(g), Bool.not(c), vs, bs):
  match z l:
    case Tuple{+z1, Tuple{+z2, Tuple{+z3, Tuple{_, Tuple{+z5, Tuple{+z6, Tuple{+z7, _}}}}}}} Inl{+hl}:
      (tn, (((en, (sl, sm)), ((st, (ru, bk)), (((z1, (z5, (z6, (z7, Unit{})))), (z2, z3)), ((c2, c4), (hf, (hw, hl)))))), (sy, sa)))
    case Tuple{+z1, Tuple{+z2, Tuple{+z3, Tuple{_, Tuple{+z5, Tuple{+z6, Tuple{+z7, _}}}}}}} Inr{Tuple{+f, _}}:
      Empty.absurd(Start(k, N.Prog.two(g), Bool.not(c), vs, bs), forgot(bs, N.Prog.two(g), 1n+k, sm, f, sa))

# LEMMA
def start(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +hk: Gc.Le(2n+k, 64n), +gv: Gv.Given(N.Prog.two(g), w, bs), +way: {La.Way.of(De.H(g, q, s, c, e, w, d, 1n+k, w0, most, a, j, us), Me.St{vs, bs}) == La.Way.works{} : La.Way}, +st: Bt.Vars.has(vs, G.Stage(), 9), +ru: Bt.Vars.has(vs, Ma.Run(), 1),
    +fr: La.Fresh(De.H(g, q, s, c, e, w, d, 1n+k, w0, most, a, j, us), Me.St{vs, bs}), +kn: La.Known(De.H(g, q, s, c, e, w, d, 1n+k, w0, most, a, j, us), Me.St{vs, bs}), +lo: La.Loaded(De.H(g, q, s, c, e, w, d, 1n+k, w0, most, a, j, us), Me.St{vs, bs}), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e)) -> Start(k, N.Prog.two(g), Bool.not(c), vs, bs):
  match gv kn ep:
    case Tuple{+sm, Tuple{_, Tuple{+c4, Tuple{Tuple{+tn, +c2}, _}}}} Tuple{+hf, Tuple{+hw, Tuple{+bk, _}}} Tuple{+v, Tuple{+vw, _}}:
      +h = {De.H(g, q, s, c, e, w, d, 1n+k, w0, most, a, j, us) : La.Here}
      +x = {Me.St{vs, bs} : Me.St}
      +en = {(%Equal.sym(Nat, List.length(&2, U32, vs), 88n, Lv.Known.len(h, x, kn)) : {Nat.is_le(U32.to_nat(G.Vars()), _) == True{} : Bool}; {==}) : Le.Enough(vs)}
      +r = Le.room(vs, en)
      +sl = {K.le.trans(1n+k, 2n+k, 448n, K.le.right(1n, 1n+k), K.le.trans(2n+k, 64n, 448n, hk, {==})) : Se.Small(1n+k)}
      +wh = Lv.placed(1n+k, vs, bs, N.Prog.two(g), tn, sl, r, c2, c4, hf)
      +sy = Wy.says(h, x, way)
      start.of(g, q, s, c, e, w, d, k, w0, most, a, j, us, vs, bs, en, sl, sm, st, ru, De.bank(c, vs, bk), tn, c2, c4, hf, hw, sy, seventeen(k, N.Prog.two(g), tn, vs, bs, v, r, sm, vw, wh, sy), De.zeros(g, q, s, c, e, w, d, 1n+k, w0, most, a, j, us, x, fr), lo)

# LEMMA. The first lane has no work of an offer
def first(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +tn: U32, +e0: {La.Here.l(h) == 0n : Nat}, +r: L.Room(vs), +c2: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +c4: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +way: {La.Way.of(h, Me.St{vs, bs}) == La.Way.works{} : La.Way}, +hf: Ag.Still(La.Fixed.code(), Gr.U(0n), vs, bs)) -> Empty:
  +wh = Lv.placed(0n, vs, bs, two, tn, {==}, r, c2, c4, hf)
  +sy = {(%e0 : Wy.Says(Gr.U(_), Me.St{vs, bs}); Wy.says(h, Me.St{vs, bs}, way)) : Wy.Says(Gr.U(0n), Me.St{vs, bs})}
  K.ff(Empty, Wy.other(Gr.U(0n), vs, bs, r, De.me(0n, two, tn, vs, wh), sy))
