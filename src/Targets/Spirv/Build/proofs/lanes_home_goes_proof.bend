# lanes: the way back gives the state, the proof (lanes_home_goes.bend)
# ======================================================================

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as As
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_holds.bend as H
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Code/impl.bend as Cd
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/group.bend as G
import ../../Machine/proofs/fetch.bend as Fe
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../tuning.bend as Tu
import ./lanes_boots_act.bend as Boa
import ./lanes_clean_code.bend as Cc
import ./lanes_ground.bend as Eg
import ./lanes_home.bend as Hm
import ./lanes_home_kept.bend as Hk
import ./lanes_loads.bend as Lo
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/back_flat_text.bend as Hf
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as Sx
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/back_text.bend as Y
import ./lanes_links.bend as Ln
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_places.bend as Mp
import ./lanes_home_turn.bend as H2
import ./lanes_home_turn_proof.bend as Hq
import ./lanes_home_goes.bend as Go
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Shared/proofs/numop.bend as Q
import ../../Link/proofs/refs.bend as Rf
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_home_arrays.bend as Aw
import ./lanes_home_cells.bend as Ce
import ./lanes_home_frame.bend as Fw
import ./lanes_home_heap.bend as Hh
import ./lanes_home_keep.bend as Ke
import ./lanes_home_proof.bend as Hp2
import ./lanes_home_regs.bend as Rg
import ./lanes_home_state.bend as St2
import ./lanes_home_view.bend as Vw
import ./lanes_loads_proof.bend as Lp

# Numbers
# -------

# the youngest old cell is before the end of the old space
def young(ps: H.Spots(), +lo: Nat, +hi: Nat, +b: Nat, h: Gc.Spots.aged(ps, lo, hi, b)) -> Gc.Le(b, hi):
  match ps h:
    case Nil{} Tuple{e, l}:
      %Equal.sym(Nat, b, lo, e) : Gc.Le(_, hi)
      l
    case Con{Gc.Spot{+a, 0n}, _} Tuple{e, Tuple{l, _}}:
      %Equal.sym(Nat, b, a, e) : Gc.Le(_, hi)
      l
    case Con{Gc.Spot{+a, 1n+(+n)}, +rest} Tuple{+l, more}:
      K.le.trans(b, a, hi, young(rest, lo, a, b, more), K.le.trans(a, 1n+Nat.add(n, a), hi, K.le.right(1n+n, a), l))

def half.of(+tp: Nat, +two: Nat, +e: {two == Nat.double(tp) : Nat}, h: Sw.Small(two)) -> {O.Right(Gr.U(two), 1n) == Gr.U(tp) : U32}:
  match h:
    case (f, _):
      +g = {Nu.fits.le(Nms.n32(), two, Sl.Slice.size(two), Li.lin([two], [], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, {==}, {==}), f) : {Nu.fits(Nms.n32(), two) == True{} : Bool}}
      Equal.trans(U32, O.Right(Gr.U(two), 1n), Gr.U(Q.halved(1n, two)), Gr.U(tp), Fn.right(1n, two, g), (%Equal.sym(Nat, two, Nat.double(tp), e) : {Gr.U(Q.halved(1n, _)) == Gr.U(tp) : U32}; Equal.cong(Nat, U32, x => Gr.U(x), Q.half(Nat.double(tp)), tp, Rf.half.double(tp))))

def by.len(+ws: H.Mem(), +m: H.Mem(), +a: Nat, +n: Nat, e: {List.length(&2, Nt.Wd, ws) == n : Nat}, h: {ws == Hp.Mem.words(List.length(&2, Nt.Wd, ws), m, a) : List<&2, Nt.Wd>}) -> {ws == Hp.Mem.words(n, m, a) : List<&2, Nt.Wd>}:
  %e : {ws == Hp.Mem.words(_, m, a) : List<&2, Nt.Wd>}
  h

def near(+b: Nat, +e: Nat, +p: Nat, +bs: Mm.Buffers, +be: Gc.Le(b, e), +ee: {e == Nat.mul(p, N.Page.words()) : Nat}, x: Ls.Counts(bs, 1, 16n, p)) -> Mn.Near(b):
  match x:
    case (+q, (+pq, (+ql, _))):
      St2.near.b(b, e, p, q, be, ee, pq, ql)

# The turns that load the words of the call
# -----------------------------------------

def comes(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +bb: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +b: Nat, +m: H.Mem(), +e: Nat, +p: Nat, +next: Nt.Wd, +f: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +olds: H.Spots(), +a: Nat, +fw: U32, +ws: H.Mem(), +ar: U32, +kk: Nat, +kc: U32, +ep: U32, +ho: S.Holds.all(Hh.Mem(f, b, m), S.Lay{Nil{}, olds}, Nil{}, Ss.Call.trees(c), ws), +wm: {ws == Hp.Mem.words(List.length(&2, Nt.Wd, ws), Hh.Mem(f, b, m), a) : List<&2, Nt.Wd>}, +el: {List.length(&2, Nt.Wd, ws) == U32.to_nat(ar) : Nat}, +pl: Lr.Place.at(nn, Ss.Call.fn(c), fw), +e2: {two == Nat.double(tp) : Nat}, +lg: Hk.Long(two, ds),
  +e3: {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}, +na: Mn.Near(a), +fl: As.Flat.is(f, Nil{}, N.Pages.most()), kp: Lo.Keep(nn, ms, Hh.Mem(f, b, m), Hm.Space(Hh.Y(), from, to, top, full, e, next, olds), tp, a, fw, 1920, ar, Vw.View(ds, two)), x: Go.Loader(nn, tp, fw, ar, kk, z, kc, bs)) -> Hm.Comes(nn, ms, tp, two, c, Hh.Mem(f, b, m), Hm.Space(Hh.Y(), from, to, top, full, e, next, olds), Fw.Cpu(tp, z), Vw.View(ds, two)):
  match x:
    case (_, (ek, ((l3, (tl, l41)), hb))):
      Lp.loads()(nn)(ms)(Hh.Mem(f, b, m))(Hm.Space(Hh.Y(), from, to, top, full, e, next, olds))(tp)(two)(a)(fw)(1920)(ar)(kk)(U32.add(z, 1))(kc)(Vw.View(ds, two))(c)(e2)(l3)(tl)(l41)(ek)(Mp.fits8(a, na))(kp)(Bl.block.same3(Lo.Code(kk, 0n, ar), nn, bs, Vw.View(ds, two), U32.add(z, 1), kc, Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Vw.View(ds, two), 3), Mm.Buffers.at(ds, 3), Mm.Buffers.at(bs, 3), Ke.three(ds, two, Vw.shared(ds, two, lg)), e3), hb))(pl)(
        (%by.len(ws, Hh.Mem(f, b, m), a, U32.to_nat(ar), el, wm) : S.Holds.all(Hh.Mem(f, b, m), S.Lay{Nil{}, olds}, Nil{}, Ss.Call.trees(c), _); ho))({==})((Nil{}, fl))

def fetch.of(+nn: Lr.Nums, +tp: Nat, +fw: U32, +ar: U32, +kk: Nat, +z: U32, +kc: U32, +bs: Mm.Buffers, x: Go.Loader(nn, tp, fw, ar, kk, z, kc, bs)) -> Fe.At(bs, 3, fw, ar):
  match x:
    case (a, _):
      a

# All of it
# ---------

def joined(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +bb: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +b: Nat, +m: H.Mem(), +e: Nat, +p: Nat, +next: Nt.Wd, +f: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +olds: H.Spots(), +a: Nat, +fw: U32, +ws: H.Mem(), +ar: U32, +kk: Nat, +kc: U32, +ep: U32, +ey: {Eg.Fix.layout(q) == Hh.Y() : Rt.Layout}, +ft: Boa.Fits(two), +en: {nn == Lw.Marked(nn, ms) : Lr.Nums}, +e2: {two == Nat.double(tp) : Nat}, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +xe: S.Link.is(bs, two, G.At.epoch(), ep), +el: {List.length(&2, Nt.Wd, ws) == U32.to_nat(ar) : Nat}, +oa: Gc.Le(Hh.Old(), a), +ja: Gc.Le(Nat.add(List.length(&2, Nt.Wd, ws), a), b), +le0: Gc.Le(e0, e), +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full), +ce: Go.Cells(nn, ms, Hh.Y(), b, m, f, bs), +l: Gc.Le(Hh.Old(), b), +lg: Hk.Long(two, ds), +hh: {O.Right(Gr.U(two), 1n) == Gr.U(tp) : U32}, +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), +cl: H2.Clean(flat, bs, cs), +a2: {Mm.Buffers.at(ds, 2) == Mm.Buffers.at(cs, 2) : Maybe<&2, Mm.Buffer>}, +b3: {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>},
  +k0: S.Link.is(bs, two, G.At.back(), S.Bytes(a)), +k1: S.Link.is(bs, two, U32.inc(G.At.back()), fw), +pl: Lr.Place.at(nn, Ss.Call.fn(c), fw), +wm: {ws == Hp.Mem.words(List.length(&2, Nt.Wd, ws), Hh.Mem(f, b, m), a) : List<&2, Nt.Wd>}, +ti: Ss.Here.tight(q, Ss.Here{Hh.Mem(f, b, m), Hm.Regs(Hh.Y(), from, to, top, full, e0, next0), g0, Nil{}, olds}), +go: N.Call.goes(c), +tob: Gc.Le(top, b),
  +l2: S.Link.is(bs, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from))), +l3: S.Link.is(bs, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to))), +l4: S.Link.is(bs, two, U32.add(G.At.back(), 4), S.Bytes(top)), +l5: S.Link.is(bs, two, U32.add(G.At.back(), 5), S.Bytes(full)), +ho: S.Holds.all(Hh.Mem(f, b, m), S.Lay{Nil{}, olds}, Nil{}, Ss.Call.trees(c), ws),
  fit: Hp2.Fit(from, to, top, e0, olds), re: Go.Rest(flat, nn, Ss.Fix.max(q), Hh.Y(), tp, two, b, e, p, next, f, bs), +lo: Go.Loader(nn, tp, fw, ar, kk, z, kc, bs)) -> N.Root.back(N.Prog{bb, nn, Hh.Y(), tp, two, ms}, q, U32.add(ep, 1), c, ds):
  match fit re:
    case Tuple{Tuple{+ef, Tuple{+et, +ag}}, _} Tuple{+hz, Tuple{Tuple{Tuple{+ee, +be}, Tuple{+yp, +pm}}, Tuple{Tuple{+he, +ct}, Tuple{+hn, Tuple{Tuple{Tuple{_, +fl}, +aw}, Tuple{Tuple{+z1, +z2}, Tuple{+sc, Tuple{+cn, Tuple{+rm, +gf}}}}}}}}}:
      +nb = {near(b, e, p, bs, be, ee, ct) : Mn.Near(b)}
      +lim2 = {Mn.T(13n, U32.to_nat(65535)) : Nat}
      +nt = {K.le.trans(top, b, lim2, tob, nb) : Mn.Near(top)}
      +ab = {K.le.trans(a, Nat.add(List.length(&2, Nt.Wd, ws), a), b, K.le.right(List.length(&2, Nt.Wd, ws), a), ja) : Gc.Le(a, b)}
      +ja2 = {(%el : Gc.Le(Nat.add(_, a), b); ja) : Gc.Le(Nat.add(U32.to_nat(ar), a), b)}
      +yo = {young(olds, Hh.Old(), top, Gc.Wd.place(from), ag) : Gc.Le(Gc.Wd.place(from), top)}
      +nf = {K.le.trans(Gc.Wd.place(from), top, lim2, yo, nt) : Mn.Near(Gc.Wd.place(from))}
      +sp = {Rg.space(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, from, to, top, full, e, next, olds, h, r, al, hz, he, hn, ef, et, nf, nt, lt, lf, l2, l3, l4, l5) : S.Space.at(nn, ds, Hm.Space(Hh.Y(), from, to, top, full, e, next, olds))}
      +mem = {St2.memory(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, ms, b, m, f, e, p, h, r, al, l, be, ee, z1, z2, ce, ct) : Lw.Words(Hh.Mem(f, b, m), nn, ms, ds, 1, 0n)}
      +cds = {Ce.counts(flat, vs, bs, two, n, tb, k, z, le, cs, ds, p, h, r, Hk.kept.cell(flat, vs, bs, two, n, tb, k, z, le, 0, cs, ds, {==}, {==}, h, r), Hk.kept.ctl(flat, vs, bs, two, n, tb, k, z, le, 32, cs, ds, {==}, {==}, {==}, h, r), Hk.kept.ctl(flat, vs, bs, two, n, tb, k, z, le, 33, cs, ds, {==}, {==}, {==}, h, r), Hk.kept.ctl(flat, vs, bs, two, n, tb, k, z, le, 34, cs, ds, {==}, {==}, {==}, h, r), Hk.kept.ctl(flat, vs, bs, two, n, tb, k, z, le, 35, cs, ds, {==}, {==}, {==}, h, r), ct) : Ls.Counts(ds, 1, 16n, p)}
      +kw = {St2.cells(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, ms, b, m, h, r, al, nb, l, K.p2.snd(Gc.And(Lw.Has(nn, ms, f, bs, 1, 1n), Gc.And(Lw.Has(nn, ms, Nt.Mem.get(m, 2n), bs, 1, 2n), Lw.Has(nn, ms, Nt.Mem.get(m, 3n), bs, 1, 3n))), Lw.Words(Hp.Mem.words(Eg.Below(Hh.Y(), b), m, Hh.Old()), nn, ms, bs, 1, Hh.Old()), ce)) : Lw.Words(Hp.Mem.words(Eg.Below(Hh.Y(), b), m, Hh.Old()), nn, ms, ds, 1, Hh.Old())}
      +fe = {fetch.of(nn, tp, fw, ar, kk, z, kc, bs, lo) : Fe.At(bs, 3, fw, ar)}
      Hp2.home()(N.Prog{bb, nn, Hh.Y(), tp, two, ms})(q)(c)(Hh.Mem(f, b, m))(from)(to)(top)(full)(e0)(next0)(g0)(e)(next)(olds)(U32.add(ep, 1))(Fw.Cpu(tp, z))(Vw.View(ds, two))(ds)({==})(ey)(ft)(Vw.view(ds, two, lg))(go)(St2.was(flat, vs, bs, two, n, tb, k, z, le, cs, ds, q, Hh.Mem(f, b, m), from, to, top, full, e0, next0, g0, e, p, olds, h, r, al, ti, le0, ee, yp, pm, ct))(St2.told(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, ms, b, m, f, Hm.Space(Hh.Y(), from, to, top, full, e, next, olds), h, r, al, ce))(
        St2.leaves(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, tp, ep, b, m, f, from, to, top, full, e, next, olds, h, r, al, lg, e2, hh, xe, sc, cn))(
        comes(flat, vs, bs, two, n, tb, k, z, le, cs, ds, bb, nn, tp, ms, q, c, b, m, e, p, next, f, from, to, top, full, e0, next0, g0, olds, a, fw, ws, ar, kk, kc, ep, ho, wm, el, pl, e2, lg, b3, K.le.trans(a, b, lim2, ab, nb), fl, Ke.keep(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, ms, tp, b, m, f, from, to, top, full, e, next, olds, a, fw, ar, p, h, r, al, lg, e2, b3, hz, rm, k0, k1, fe, Ke.call(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, ms, b, a, ar, m, f, lg, en, l, oa, ja2, kw), sp, gf, Aw.arrays(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, f, h, r, a2, cl, aw), cds, ee, mem), lo))
