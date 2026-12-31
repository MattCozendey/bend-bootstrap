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
import ./lanes_left_facts.bend as Fa
import ./lanes_left_given.bend as Gv
import ./lanes_left_way.bend as Lw
import ./lanes_left_which.bend as Lh
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_takes_on.bend as Tk

# What Decides says of a lane that leaves
# =======================================
#
# From the parts of Decides (./lanes_lane.bend) and the way of the lane to Decided of ./lanes_left_facts.bend: the lane 1 + k has its variables, its link 17 is 4, so it has not forgotten its entries, and it loaded them.

def Xs() -> Data:
  List<&2, U32>

# c: whether the next dispatch reads the bank 1. This one reads the other one
def H(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers) -> La.Here:
  La.Here{N.Turn{g, q, s, Me.Bit(c), e, w}, d, l, w0, most, a, j, us}

def Start(+k: Nat, +two: Nat, +b: Bool, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, tn => Gc.And(Fa.Decided(k, two, tn, b, vs, bs), Gc.And(Lw.Says(Gr.U(1n+k), Me.St{vs, bs}), Lh.Says(bs, two, 1n+k))))

# The link 17
# -----------

def seventeen(+k: Nat, +two: Nat, +tn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +r: L.Room(vs), +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v), +wh: L.Has.all(Lv.Where(1n+k, two, tn), vs), +sy: Lw.Says(Gr.U(1n+k), Me.St{vs, bs})) -> Lh.Says(bs, two, 1n+k):
  +d = Tk.Val(v, two, 17)
  +ps = {[V.Cell{1n, 17, A.Num{d}}] : V.Cells()}
  +fi = Ln.fine(two, sm)
  +e = {Lw.does(Gr.U(1n+k), vs, bs, d, r, Ls.link(17, d, Gr.U(1n+k), vs, bs, two, Ls.At(1n+k, two), ps, r, fi, Ls.near(k, two, tn, vs, wh), (Tk.read(bs, two, 1n+k, v, 17n, 17, sm, vw, {==}, {==}, {==}), Unit{}), {==}), sy) : {d == 4 : U32}}
  (v, (vw, (%e : S.Link.is(v, two, 17, _); Tk.val(bs, two, 1n+k, v, 17n, {==}, sm, vw))))

# it has not forgotten its entries
def forgot(+bs: Mm.Buffers, +two: Nat, +l: Nat, +sm: Sw.Small(two), h: N.Lane.link(bs, two, l, 17, 0), +sa: Lh.Says(bs, two, l)) -> Empty:
  match h:
    case Tuple{+u, Tuple{+uw, +a}}:
      Lh.never(Empty, bs, two, l, u, 0, sm, uw, a, {==}, sa)

# All parts
# ---------

def start.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +en: Le.Enough(vs), +sl: Se.Small(1n+k), +sm: Sw.Small(N.Prog.two(g)), +st: Bt.Vars.has(vs, G.Stage(), 9), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +bk: Bt.Vars.has(vs, G.Bank(), Me.Bit(Bool.not(c))), +tn: U32, +c2: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +c4: {Me.Read(bs, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Maybe<&2, U32>},
    +hf: Ag.Still(La.Fixed.code(), Gr.U(1n+k), vs, bs), +hw: Ag.Still(G.Group.slice(La.Words.code(1n+k)), Gr.U(1n+k), vs, bs), +sy: Lw.Says(Gr.U(1n+k), Me.St{vs, bs}), +sa: Lh.Says(bs, N.Prog.two(g), 1n+k), z: La.Zeros([G.Fail(), G.Goes(), G.Again(), G.Taken(), G.Wish(), G.Flat(), G.Late.var()], Me.St{vs, bs}), l: La.Loaded(H(g, q, s, c, e, w, d, 1n+k, w0, most, a, j, us), Me.St{vs, bs})) -> Start(k, N.Prog.two(g), Bool.not(c), vs, bs):
  match z l:
    case Tuple{+z1, Tuple{+z2, Tuple{+z3, Tuple{_, Tuple{+z5, Tuple{+z6, Tuple{+z7, _}}}}}}} Inl{+hl}:
      (tn, (((en, (sl, sm)), ((st, (ru, bk)), (((z1, (z5, (z6, (z7, Unit{})))), (z2, z3)), ((c2, c4), (hf, (hw, hl)))))), (sy, sa)))
    case Tuple{+z1, Tuple{+z2, Tuple{+z3, Tuple{_, Tuple{+z5, Tuple{+z6, Tuple{+z7, _}}}}}}} Inr{Tuple{+f, _}}:
      Empty.absurd(Start(k, N.Prog.two(g), Bool.not(c), vs, bs), forgot(bs, N.Prog.two(g), 1n+k, sm, f, sa))

def zeros(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +x: Me.St, h: La.Fresh(H(g, q, s, c, e, w, d, l, w0, most, a, j, us), x)) -> La.Zeros([G.Fail(), G.Goes(), G.Again(), G.Taken(), G.Wish(), G.Flat(), G.Late.var()], x):
  (_, (_, z)) = h
  z

def bank(+c: Bool, +vs: Xs(), h: Bt.Vars.has(vs, G.Bank(), N.Other(Me.Bit(c)))) -> Bt.Vars.has(vs, G.Bank(), Me.Bit(Bool.not(c))):
  %Equal.sym(U32, Me.Bit(Bool.not(c)), N.Other(Me.Bit(c)), Lh.turn(c)) : Bt.Vars.has(vs, G.Bank(), _)
  h

# LEMMA
def start(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +hk: Gc.Le(2n+k, 64n), +gv: Gv.Given(N.Prog.two(g), w, bs), +way: {La.Way.of(H(g, q, s, c, e, w, d, 1n+k, w0, most, a, j, us), Me.St{vs, bs}) == La.Way.leaves{} : La.Way}, +st: Bt.Vars.has(vs, G.Stage(), 9), +ru: Bt.Vars.has(vs, Ma.Run(), 1),
    +fr: La.Fresh(H(g, q, s, c, e, w, d, 1n+k, w0, most, a, j, us), Me.St{vs, bs}), +kn: La.Known(H(g, q, s, c, e, w, d, 1n+k, w0, most, a, j, us), Me.St{vs, bs}), +lo: La.Loaded(H(g, q, s, c, e, w, d, 1n+k, w0, most, a, j, us), Me.St{vs, bs}), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e)) -> Start(k, N.Prog.two(g), Bool.not(c), vs, bs):
  match gv kn ep:
    case Tuple{+sm, Tuple{_, Tuple{+c4, Tuple{Tuple{+tn, +c2}, _}}}} Tuple{+hf, Tuple{+hw, Tuple{+bk, _}}} Tuple{+v, Tuple{+vw, _}}:
      +h = {H(g, q, s, c, e, w, d, 1n+k, w0, most, a, j, us) : La.Here}
      +x = {Me.St{vs, bs} : Me.St}
      +en = {(%Equal.sym(Nat, List.length(&2, U32, vs), 88n, Lv.Known.len(h, x, kn)) : {Nat.is_le(U32.to_nat(G.Vars()), _) == True{} : Bool}; {==}) : Le.Enough(vs)}
      +r = Le.room(vs, en)
      +sl = {K.le.trans(1n+k, 2n+k, 448n, K.le.right(1n, 1n+k), K.le.trans(2n+k, 64n, 448n, hk, {==})) : Se.Small(1n+k)}
      +wh = Lv.placed(1n+k, vs, bs, N.Prog.two(g), tn, sl, r, c2, c4, hf)
      +sy = Lw.says(h, x, way)
      start.of(g, q, s, c, e, w, d, k, w0, most, a, j, us, vs, bs, en, sl, sm, st, ru, bank(c, vs, bk), tn, c2, c4, hf, hw, sy, seventeen(k, N.Prog.two(g), tn, vs, bs, v, r, sm, vw, wh, sy), zeros(g, q, s, c, e, w, d, 1n+k, w0, most, a, j, us, x, fr), lo)

def me(+l: Nat, +two: Nat, +tn: U32, +vs: Xs(), h: L.Has.all(Lv.Where(l, two, tn), vs)) -> Bt.Vars.has(vs, G.Me(), Gr.U(l)):
  (a, _) = h
  a

# LEMMA. The first lane does not leave
def first(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +tn: U32, +e0: {La.Here.l(h) == 0n : Nat}, +r: L.Room(vs), +c2: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +c4: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +way: {La.Way.of(h, Me.St{vs, bs}) == La.Way.leaves{} : La.Way}, +hf: Ag.Still(La.Fixed.code(), Gr.U(0n), vs, bs)) -> Empty:
  +wh = Lv.placed(0n, vs, bs, two, tn, {==}, r, c2, c4, hf)
  +sy = {(%e0 : Lw.Says(Gr.U(_), Me.St{vs, bs}); Lw.says(h, Me.St{vs, bs}, way)) : Lw.Says(Gr.U(0n), Me.St{vs, bs})}
  K.ff(Empty, Lw.other(Gr.U(0n), vs, bs, r, me(0n, two, tn, vs, wh), sy))
