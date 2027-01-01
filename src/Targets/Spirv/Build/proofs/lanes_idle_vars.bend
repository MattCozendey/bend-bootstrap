import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/u32.bend as U3
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/work_start_text.bend as Wt
import ./lanes_decide_left.bend as Dl
import ./lanes_idle_mid.bend as Mi
import ./lanes_idle_pass.bend as Ip
import ./lanes_idle_state.bend as Is
import ./lanes_kept_back.bend as Kb
import ./lanes_lane.bend as La
import ./lanes_lane_first.bend as Fs
import ./lanes_lane_sets.bend as Ls
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_facts.bend as Fa
import ./lanes_left_found.bend as Lf
import ./lanes_left_given.bend as Gv
import ./lanes_left_pass.bend as Lp
import ./lanes_left_waited.bend as Wd
import ./lanes_links.bend as Ln
import ./lanes_reads.bend as Rd
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_takes_on.bend as Tk
import ./lanes_waits_vars.bend as Wv

# The pass of a lane with nothing to do, and its variables
# ========================================================
#
# What a lane knows when it decides gives the premises of ./lanes_idle_pass.bend. The pass ends the turns, and leaves the variables as they are, but for the results that are there (LEMMA ran).

def Xs() -> Data:
  List<&2, U32>

# m: the number of its entries, as the variable Ent has it
def Ents(+vs: Xs()) -> Nat:
  U32.to_nat(T.D(vs, G.Ent()))

# The variables before the pass
# -----------------------------

def loads(+vs: Xs(), +r: L.Room(vs), h: Is.Bare(vs)) -> L.Has.all(Ls.Loads(Ents(vs), T.D(vs, G.Join()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), 0, 0), vs):
  match h:
    case Tuple{+f, +p}:
      ((%Equal.sym(U32, U32.from_nat(Ents(vs)), T.D(vs, G.Ent()), U3.back(T.D(vs, G.Ent()))) : Bt.Vars.has(vs, G.Ent(), _); T.held(vs, G.Ent(), r, {==})),
        (T.held(vs, G.Join(), r, {==}), (T.held(vs, G.Spec(), r, {==}), (T.held(vs, G.Ready(), r, {==}), (f, (p, Unit{}))))))

# those after it
# --------------

def sort(+l: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rp: U32, +rv: U32, +fc: U32, +vs: Xs(), +ws: Xs(), h: L.Has.all(Wd.Regs(vs, Ip.Then(two, l, tn, b, p, m, jo, se, rp, rv)), ws), +hf: Bt.Vars.has(ws, G.Fc(), fc)) -> L.Has.all(Wv.Fin(l, two, tn, b, p, m, jo, se, rp, rv, fc, vs), ws):
  match h:
    case Tuple{+r1, Tuple{+r2, Tuple{+r3, Tuple{+r4, Tuple{+r5, Tuple{+r6, Tuple{+en, Tuple{_, Tuple{+lo, Tuple{+rd, Tuple{_, Tuple{+hj, Tuple{+hs, Tuple{+hr, Tuple{+ht, Tuple{+h2, Tuple{+on, Tuple{+md, Tuple{+pc, Tuple{+as, Tuple{+fa, Tuple{_, Tuple{+re, Tuple{+ba, Tuple{+bk, Tuple{+me, _}}}}}}}}}}}}}}}}}}}}}}}}}}:
      (me, (ba, (ht, (h2, ((%Fs.rel(two) : Bt.Vars.has(ws, G.Rel(), _); re), (on, (bk, (md, (as, (pc, (lo, (fa, (en, (hf, (hj, (hs, (hr, (rd, (r1, (r2, (r3, (r4, (r5, (r6, Unit{}))))))))))))))))))))))))

def idle(+kp: L.Sets(), +ws: Xs(), +r: L.Room(ws), h: L.Has.all(kp, ws), n: L.Sets.not(kp, [Ma.Run()])) -> L.Has.all(kp, Ip.Idle(ws)):
  L.keep(kp, [L.Known{Ma.Run(), 0}], [Ma.Run()], ws, r, {==}, {==}, h, n)

def from(+l: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rp: U32, +rv: U32, +fc: U32, +vs: Xs(), +bs: Mm.Buffers, h: Ip.Ends(vs, bs, l, Ip.Then(two, l, tn, b, p, m, jo, se, rp, rv), fc)) -> Wv.Rested(l, two, tn, b, p, m, jo, se, rp, rv, fc, vs, bs):
  match h:
    case Tuple{+ws, Tuple{+hk, Tuple{+hf, Tuple{Tuple{+en, +ln}, +go}}}}:
      +r = {Lp.many(vs, ws, en, ln) : L.Room(ws)}
      (Ip.Idle(ws), (go, ((en, (L.knows([L.Known{Ma.Run(), 0}], ws, Ma.Run(), 0, r, {==}, {==}), Equal.trans(Nat, List.length(&2, U32, Ip.Idle(ws)), List.length(&2, U32, ws), List.length(&2, U32, vs), Lp.length([L.Known{Ma.Run(), 0}], ws), ln))),
        idle(Wv.Fin(l, two, tn, b, p, m, jo, se, rp, rv, fc, vs), ws, r, sort(l, two, tn, b, p, m, jo, se, rp, rv, fc, vs, ws, hk, hf),
          ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))

# The pass
# --------

# p: the word of the pieces
def Ran(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, p => Hp.Ex(U32, rv => Gc.And(S.Link.is(bs, two, U32.add(G.At.pieces(), Me.Bit(b)), p), Wv.Rested(1n+k, two, tn, b, p, Ents(vs), T.D(vs, G.Join()), T.D(vs, G.Spec()), 0, rv, 0, vs, bs))))

def pieces(+two: Nat, +w: Nat, +bs: Mm.Buffers, b: Bool, +h: Gv.Given(two, w, bs)) -> Gv.Known(two, bs, U32.add(G.At.pieces(), Me.Bit(b))):
  match b:
    case True{}:
      Gv.link(two, w, bs, 53n, 53, {==}, {==}, h)
    case False{}:
      Gv.link(two, w, bs, 52n, 52, {==}, {==}, h)

def zero.val(+two: Nat, +l: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +h: Bt.Slot.is(bs, two, l, 17n, 0)) -> {Tk.Val(v, two, 17) == 0 : U32}:
  Rd.one(bs, two, l, 17n, Tk.Val(v, two, 17), 0, Sw.link.slot(bs, l, two, v, 17n, Tk.Val(v, two, 17), Ln.fits(two, sm), vw, Tk.val(bs, two, l, v, 17n, {==}, sm, vw)), h)

def own(+two: Nat, +l: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +h: Bt.Slot.is(bs, two, l, 17n, 0)) -> V.All(Ip.Words(), Wt.Areas(Y.Halves(two)), Lp.At(l, two), bs):
  %zero.val(two, l, bs, v, sm, vw, h) : V.All([V.Cell{1n, 17, A.Num{_}}], Wt.Areas(Y.Halves(two)), Lp.At(l, two), bs)
  (Tk.read(bs, two, l, v, 17n, 17, sm, vw, {==}, {==}, {==}), Unit{})

def told(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +jo: U32, +se: U32, +rd: U32, +bw: U32, +m: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v), +hp: S.Link.is(bs, two, U32.add(G.At.pieces(), Me.Bit(b)), p), +hf: S.Link.is(bs, two, U32.add(G.At.free.said(), Me.Bit(b)), f)) -> Dl.Told(two, 1n+k, tn, b, p, m, jo, se, rd, 0, 0, f, bw, 0, Tk.Val(v, two, 64), Tk.Val(v, two, 65), Tk.Val(v, two, 66), Tk.Val(v, two, 67), Tk.Val(v, two, 68), Tk.Val(v, two, 69), Tk.Val(v, two, 70), Tk.Val(v, two, 71), Tk.Val(v, two, 72), Tk.Val(v, two, 73), Tk.Val(v, two, 74), Tk.Val(v, two, 75), Tk.Val(v, two, 76), Tk.Val(v, two, 77), Tk.Val(v, two, 78), Tk.Val(v, two, 79), 0, 0, 0, 0, 0, 0, 0, 0, bs):
  (Fa.said(two, b, bs, G.At.pieces(), p, hp), (Fa.said(two, b, bs, G.At.free.said(), f, hf), (Lf.links(two, 1n+k, bs, v, sm, vw), (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Inl{{==}}))))))))))

def pass(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +e: U32, +p: U32, +f: U32, +bw: U32, +xs: Xs(), +sa: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +en: Le.Enough(vs), +sl: Se.Small(1n+k), +sm: Sw.Small(two), +ne: {U32.is_eq(Gr.U(1n+k), 0) == False{} : Bool}, +vw: S.View.of(bs, 1n+k, two, v), +hp: S.Link.is(bs, two, U32.add(G.At.pieces(), Me.Bit(b)), p), +hf: S.Link.is(bs, two, U32.add(G.At.free.said(), Me.Bit(b)), f),
    +wh: L.Has.all(Lv.Where(1n+k, two, tn), vs), +bk: Bt.Vars.has(vs, G.Bank(), Me.Bit(b)), +st: Bt.Vars.has(vs, G.Stage(), 9), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +hv: Bt.Vars.has(vs, G.Vars(), T.D(vs, G.Vars())), +z: L.Has.all(Ls.Zeros(), vs), +wo: Ag.Still(G.Group.slice(La.Words.code(1n+k)), Gr.U(1n+k), vs, bs), +ba: Is.Bare(vs), +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +s0: Bt.Slot.is(bs, two, 1n+k, 17n, 0), +re: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}) -> Ran(k, two, tn, b, vs, bs):
  +r = Le.room(vs, en)
  +fi = Ln.fine(two, sm)
  +jo = T.D(vs, G.Join())
  +se = T.D(vs, G.Spec())
  +rd = T.D(vs, G.Ready())
  +m = Ents(vs)
  +pv = Ln.told(G.At.pieces(), vs, bs, two, Ln.Halves(two), Ln.Start(1n+k, two), Gr.U(1n+k), b, p, Ln.halves(two), fi, r, Fa.told(k, two, tn, b, vs, bk, wh), hp)
  +ha = {Ls.all(k, two, tn, b, p, m, jo, se, rd, 0, 0, vs, st, ru, bk, z, wh, Lv.lent(k, Gr.U(1n+k), vs, bs, p, r, pv, wo), loads(vs, r, ba)) : L.Has.all(Dl.Sets(two, 1n+k, tn, b, p, m, jo, se, rd, 0, 0), vs)}
  +rv = Dl.Results(0, rd, Tk.Val(v, two, 64), Tk.Val(v, two, 65), Tk.Val(v, two, 66), Tk.Val(v, two, 67), Tk.Val(v, two, 68), Tk.Val(v, two, 69), Tk.Val(v, two, 70), Tk.Val(v, two, 71), Tk.Val(v, two, 72), Tk.Val(v, two, 73), Tk.Val(v, two, 74), Tk.Val(v, two, 75), Tk.Val(v, two, 76), Tk.Val(v, two, 77), Tk.Val(v, two, 78), Tk.Val(v, two, 79), 0, 0, 0, 0, 0, 0, 0, 0)
  (p, (rv, (hp, from(1n+k, two, tn, b, p, m, jo, se, 0, rv, 0, vs, bs,
    Ip.passes(two, 1n+k, tn, b, p, m, jo, se, rd, 0n, 0, f, bw, 0, Tk.Val(v, two, 64), Tk.Val(v, two, 65), Tk.Val(v, two, 66), Tk.Val(v, two, 67), Tk.Val(v, two, 68), Tk.Val(v, two, 69), Tk.Val(v, two, 70), Tk.Val(v, two, 71), Tk.Val(v, two, 72), Tk.Val(v, two, 73), Tk.Val(v, two, 74), Tk.Val(v, two, 75), Tk.Val(v, two, 76), Tk.Val(v, two, 77), Tk.Val(v, two, 78), Tk.Val(v, two, 79), 0, 0, 0, 0, 0, 0, 0, 0, e, xs, sa, vs, bs,
      hv, en, sl, ne, ha, fi, told(k, two, tn, b, p, f, jo, se, rd, bw, m, bs, v, sm, vw, hp, hf), bo, own(two, 1n+k, bs, v, sm, vw, s0), Lf.start(two, 1n+k, bs, v, sa, sm, vw, re))))))

# LEMMA
def ran(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +e: U32, +w: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +gv: Gv.Given(two, w, bs), +st: Bt.Vars.has(vs, G.Stage(), 9), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +hv: Bt.Vars.has(vs, G.Vars(), T.D(vs, G.Vars())), +z: L.Has.all(Ls.Zeros(), vs), +wo: Ag.Still(G.Group.slice(La.Words.code(1n+k)), Gr.U(1n+k), vs, bs),
    +ne: {U32.is_eq(Gr.U(1n+k), 0) == False{} : Bool}, pp: Gv.Known(two, bs, U32.add(G.At.pieces(), Me.Bit(b))), pf: Gv.Known(two, bs, U32.add(G.At.free.said(), Me.Bit(b))), vq: K.P2(Sw.Small(two), S.View.of(bs, 1n+k, two, v)), rg: Fa.First.word(v), h: Is.Base(k, two, tn, b, e, vs, bs, v, ws, ds), m: Mi.Rest(k, two, b, e, vs, bs, v)) -> Ran(k, two, tn, b, vs, bs):
  match pp pf vq rg h m:
    case Tuple{+p, +hp} Tuple{+f, +hf} Tuple{+sm, +vw} Tuple{+sa, +re} Tuple{Tuple{Tuple{+en, +sl}, _}, Tuple{_, Tuple{Tuple{+wh, +bk}, _}}} Tuple{+ba, Tuple{Tuple{+bw, Tuple{+xs, +bo}}, Tuple{+s0, _}}}:
      pass(k, two, tn, b, e, p, f, bw, xs, sa, vs, bs, v, en, sl, sm, ne, vw, hp, hf, wh, bk, st, ru, hv, z, wo, ba, bo, s0, re)
