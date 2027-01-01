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
import ./lanes_low_half.bend as Lh2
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
import ./lanes_home_aside.bend as Ha
import ./lanes_home_memory.bend as Me3
import ./lanes_home_regs.bend as Rg
import ./lanes_home_state.bend as St2
import ./lanes_home_view.bend as Vw
import ./lanes_loads_proof.bend as Lp
import ../../../../Compiler/Native/proofs/view.bend as Vi
import ./lanes_home_zero.bend as Hz0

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

def near(+b: Nat, +e: Nat, +p: Nat, +bs: Mm.Buffers, +be: Gc.Le(b, e), +ee: {e == Nat.mul(p, N.Page.words()) : Nat}, x: Ls.Counts(True{}, bs, 1, 16n, p)) -> Mn.Near(b):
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
        (%by.len(ws, Hh.Mem(f, b, m), a, U32.to_nat(ar), el, wm) : S.Holds.all(Hh.Mem(f, b, m), S.Lay{Nil{}, olds}, Nil{}, Ss.Call.trees(c), _); ho))(({==}, {==}))((Nil{}, fl))

def fetch.of(+nn: Lr.Nums, +tp: Nat, +fw: U32, +ar: U32, +kk: Nat, +z: U32, +kc: U32, +bs: Mm.Buffers, x: Go.Loader(nn, tp, fw, ar, kk, z, kc, bs)) -> Fe.At(bs, 3, fw, ar):
  match x:
    case (a, _):
      a

# All of it
# ---------

# how long the memory of the way back is: up to the word b
def raws(n: Nat, +ws: H.Mem()) -> {List.length(&2, Nt.Wd, Me3.Raws(n, ws)) == Nat.add(n, List.length(&2, Nt.Wd, ws)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Nt.Wd, Me3.Raws(p, ws)), Nat.add(p, List.length(&2, Nt.Wd, ws)), raws(p, ws))

def taken(k: Nat, +m: H.Mem(), +a: Nat) -> {List.length(&2, Nt.Wd, Hp.Mem.words(k, m, a)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Nt.Wd, Hp.Mem.words(p, m, 1n+a)), p, taken(p, m, 1n+a))

def raws.on(+n: Nat, +ws: H.Mem(), +k: Nat, e: {List.length(&2, Nt.Wd, ws) == k : Nat}) -> {List.length(&2, Nt.Wd, Me3.Raws(n, ws)) == Nat.add(n, k) : Nat}:
  %e : {List.length(&2, Nt.Wd, Me3.Raws(n, ws)) == Nat.add(n, _) : Nat}
  raws(n, ws)

def words.long(+f: Nt.Wd, +o: Nat, +k: Nat, +m: H.Mem(), +l: Gc.Le(1024n, o)) -> {List.length(&2, Nt.Wd, Me3.Words(f, o, k, m)) == Nat.add(o, k) : Nat}:
  +g = {Nat.add(Nat.sub(o, 1024n), k) : Nat}
  +e1 = {raws.on(Nat.sub(o, 1024n), Hp.Mem.words(k, m, o), k, taken(k, m, o)) : {List.length(&2, Nt.Wd, Me3.Part1(o, k, m)) == g : Nat}}
  +e2 = {raws.on(958n, Con{Nt.Wd.num{24n}, Me3.Part1(o, k, m)}, 1n+g, Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Nt.Wd, Me3.Part1(o, k, m)), g, e1)) : {List.length(&2, Nt.Wd, Me3.Part2(o, k, m)) == Nat.add(958n, 1n+g) : Nat}}
  +e3 = {raws.on(60n, Con{Nt.Wd.num{0n}, Me3.Part2(o, k, m)}, 1n+Nat.add(958n, 1n+g), Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Nt.Wd, Me3.Part2(o, k, m)), Nat.add(958n, 1n+g), e2)) : {List.length(&2, Nt.Wd, Me3.Part3(o, k, m)) == Nat.add(60n, 1n+Nat.add(958n, 1n+g)) : Nat}}
  +e4 = {Equal.cong(Nat, Nat, x => 4n+x, List.length(&2, Nt.Wd, Me3.Part3(o, k, m)), Nat.add(60n, 1n+Nat.add(958n, 1n+g)), e3) : {List.length(&2, Nt.Wd, Me3.Words(f, o, k, m)) == Nat.add(1024n, g) : Nat}}
  %Me3.gap(o, l) : {List.length(&2, Nt.Wd, Me3.Words(f, o, k, m)) == Nat.add(_, k) : Nat}
  e4

def long(+f: Nt.Wd, +b: Nat, +m: H.Mem(), +l: Gc.Le(Hh.Old(), b)) -> Gc.Le(List.length(&2, Nt.Wd, Hh.Mem(f, b, m)), b):
  +e = {Equal.trans(Nat, List.length(&2, Nt.Wd, Hh.Mem(f, b, m)), Nat.add(Hh.Old(), Nat.sub(b, Hh.Old())), b, words.long(f, Hh.Old(), Eg.Below(Hh.Y(), b), m, {==}), K.le.sub(Hh.Old(), b, l)) : {List.length(&2, Nt.Wd, Hh.Mem(f, b, m)) == b : Nat}}
  %Equal.sym(Nat, List.length(&2, Nt.Wd, Hh.Mem(f, b, m)), b, e) : Gc.Le(_, b)
  K.le.refl(b)

def joined(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +bb: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +b: Nat, +m: H.Mem(), +e: Nat, +p: Nat, +next: Nt.Wd, +f: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +olds: H.Spots(), +a: Nat, +fw: U32, +ws: H.Mem(), +ar: U32, +kk: Nat, +kc: U32, +ep: U32, +ey: {Eg.Fix.layout(q) == Hh.Y() : Rt.Layout}, +ft: Boa.Fits(two), +en: {nn == Lw.Marked(nn, ms) : Lr.Nums}, +e2: {two == Nat.double(tp) : Nat}, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +xe: S.Link.is(bs, two, G.At.epoch(), ep), +el: {List.length(&2, Nt.Wd, ws) == U32.to_nat(ar) : Nat}, +oa: Gc.Le(Hh.Old(), a), +ja: Gc.Le(Nat.add(List.length(&2, Nt.Wd, ws), a), b), +le0: Gc.Le(e0, e), +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full), +ce: Go.Cells(nn, ms, Hh.Y(), b, m, f, bs), +l: Gc.Le(Hh.Old(), b), +lg: Hk.Long(two, ds), +hh: {O.Right(Gr.U(two), 1n) == Gr.U(tp) : U32}, +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), +cl: H2.Clean(flat, bs, cs), +a2: {Mm.Buffers.at(ds, 2) == Mm.Buffers.at(cs, 2) : Maybe<&2, Mm.Buffer>}, +b3: {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>},
  +k0: S.Link.is(bs, two, G.At.back(), S.Bytes(a)), +k1: S.Link.is(bs, two, U32.inc(G.At.back()), fw), +pl: Lr.Place.at(nn, Ss.Call.fn(c), fw), +wm: {ws == Hp.Mem.words(List.length(&2, Nt.Wd, ws), Hh.Mem(f, b, m), a) : List<&2, Nt.Wd>}, +ti: Ss.Here.tight(q, Ss.Here{Hh.Mem(f, b, m), Hm.Regs(Hh.Y(), from, to, top, full, e0, next0), g0, Nil{}, olds}), +go: N.Call.goes(c), +tob: Gc.Le(top, b),
  +l2: S.Link.is(bs, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from))), +l3: S.Link.is(bs, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to))), +l4: S.Link.is(bs, two, U32.add(G.At.back(), 4), S.Bytes(top)), +l5: S.Link.is(bs, two, U32.add(G.At.back(), 5), S.Bytes(full)), +ho: S.Holds.all(Hh.Mem(f, b, m), S.Lay{Nil{}, olds}, Nil{}, Ss.Call.trees(c), ws),
  fit: Hp2.Fit(from, to, top, e0, olds), re: Go.Rest(flat, nn, Ss.Fix.max(q), Hh.Y(), tp, two, b, e, p, next, f, bs), +lo: Go.Loader(nn, tp, fw, ar, kk, z, kc, bs)) -> N.Root.aside.far(None{}, N.Prog{bb, nn, Hh.Y(), tp, two, ms}, q, U32.add(ep, 1), c, b, ds):
  match fit re:
    case Tuple{Tuple{+ef, Tuple{+et, +ag}}, _} Tuple{+hz, Tuple{Tuple{Tuple{+ee, +be}, Tuple{+yp, +pm}}, Tuple{Tuple{+he, +ct}, Tuple{+hn, Tuple{Tuple{Tuple{_, +fl}, Tuple{+aw, +az}}, Tuple{Tuple{+z1, +z2}, Tuple{Tuple{+sc, +qa}, Tuple{+cn, Tuple{+rm, +gf}}}}}}}}}:
      +nb = {near(b, e, p, bs, be, ee, ct) : Mn.Near(b)}
      +lim2 = {Mn.T(13n, U32.to_nat(65535)) : Nat}
      +nt = {K.le.trans(top, b, lim2, tob, nb) : Mn.Near(top)}
      +ab = {K.le.trans(a, Nat.add(List.length(&2, Nt.Wd, ws), a), b, K.le.right(List.length(&2, Nt.Wd, ws), a), ja) : Gc.Le(a, b)}
      +ja2 = {(%el : Gc.Le(Nat.add(_, a), b); ja) : Gc.Le(Nat.add(U32.to_nat(ar), a), b)}
      +yo = {young(olds, Hh.Old(), top, Gc.Wd.place(from), ag) : Gc.Le(Gc.Wd.place(from), top)}
      +nf = {K.le.trans(Gc.Wd.place(from), top, lim2, yo, nt) : Mn.Near(Gc.Wd.place(from))}
      +sp = {Rg.space(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, from, to, top, full, e, next, olds, h, r, al, hz, he, hn, ef, et, nf, nt, lt, lf, l2, l3, l4, l5) : S.Space.at(nn, ds, Hm.Space(Hh.Y(), from, to, top, full, e, next, olds))}
      +mem = {St2.memory(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, ms, b, m, f, e, p, h, r, al, l, be, ee, z1, z2, ce, ct) : Lw.Words(Hh.Mem(f, b, m), nn, ms, ds, 1, 0n)}
      +cds = {Ce.counts(flat, vs, bs, two, n, tb, k, z, le, cs, ds, p, h, r, Hk.kept.cell(flat, vs, bs, two, n, tb, k, z, le, 0, cs, ds, {==}, {==}, h, r), Hk.kept.ctl(flat, vs, bs, two, n, tb, k, z, le, 32, cs, ds, {==}, {==}, {==}, h, r), Hk.kept.ctl(flat, vs, bs, two, n, tb, k, z, le, 33, cs, ds, {==}, {==}, {==}, h, r), Hk.kept.ctl(flat, vs, bs, two, n, tb, k, z, le, 34, cs, ds, {==}, {==}, {==}, h, r), Hk.kept.ctl(flat, vs, bs, two, n, tb, k, z, le, 35, cs, ds, {==}, {==}, {==}, h, r), ct) : Ls.Counts(True{}, ds, 1, 16n, p)}
      +kw = {St2.cells(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, ms, b, m, h, r, al, nb, l, K.p2.snd(Gc.And(Lw.Has(nn, ms, f, bs, 1, 1n), Gc.And(Lw.Has(nn, ms, Nt.Mem.get(m, 2n), bs, 1, 2n), Lw.Has(nn, ms, Nt.Mem.get(m, 3n), bs, 1, 3n))), Lw.Words(Hp.Mem.words(Eg.Below(Hh.Y(), b), m, Hh.Old()), nn, ms, bs, 1, Hh.Old()), ce)) : Lw.Words(Hp.Mem.words(Eg.Below(Hh.Y(), b), m, Hh.Old()), nn, ms, ds, 1, Hh.Old())}
      +fe = {fetch.of(nn, tp, fw, ar, kk, z, kc, bs, lo) : Fe.At(bs, 3, fw, ar)}
      Ha.aside()(N.Prog{bb, nn, Hh.Y(), tp, two, ms})(q)(c)(Hh.Mem(f, b, m))(from)(to)(top)(full)(e0)(next0)(g0)(e)(next)(olds)(U32.add(ep, 1))(Fw.Cpu(tp, z))(Vw.View(ds, two))(ds)(b)(long(f, b, m, l))(tob)({==})(ey)(ft)(Vw.view(ds, two, lg))(go)(St2.was(flat, vs, bs, two, n, tb, k, z, le, cs, ds, q, Hh.Mem(f, b, m), from, to, top, full, e0, next0, g0, e, p, olds, h, r, al, ti, le0, ee, yp, pm, ct))(St2.told(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, ms, b, m, f, Hm.Space(Hh.Y(), from, to, top, full, e, next, olds), h, r, al, ce))(
        St2.leaves(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, tp, ep, b, m, f, from, to, top, full, e, next, olds, h, r, al, lg, e2, hh, xe, qa, sc, cn))(
        comes(flat, vs, bs, two, n, tb, k, z, le, cs, ds, bb, nn, tp, ms, q, c, b, m, e, p, next, f, from, to, top, full, e0, next0, g0, olds, a, fw, ws, ar, kk, kc, ep, ho, wm, el, pl, e2, lg, b3, K.le.trans(a, b, lim2, ab, nb), fl, Ke.keep(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, ms, tp, b, m, f, from, to, top, full, e, next, olds, a, fw, ar, p, h, r, al, lg, e2, b3, hz, rm, k0, k1, fe, Ke.call(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, ms, b, a, ar, m, f, lg, en, l, oa, ja2, kw), sp, gf, (Aw.arrays(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, f, h, r, a2, cl, aw), Hz0.zeros(flat, vs, bs, two, n, tb, k, z, le, cs, ds, Vi.Wds.length(Nt.Flat.ws(f)), a2, r, az)), cds, ee, mem), lo))

def ready.long(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le)) -> Hk.Long(two, bs):
  match h:
    case (_, (_, (_, (a, _)))):
      a

def under(+a: Nat, +b: Nat, +ws: H.Mem(), +oa: Gc.Le(Hh.Old(), a), +ja: Gc.Le(Nat.add(List.length(&2, Nt.Wd, ws), a), b)) -> Gc.Le(Hh.Old(), b):
  K.le.trans(Hh.Old(), a, b, oa, K.le.trans(a, Nat.add(List.length(&2, Nt.Wd, ws), a), b, K.le.right(List.length(&2, Nt.Wd, ws), a), ja))

def gather(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +bb: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +b: Nat, +m: H.Mem(), +e: Nat, +p: Nat, +next: Nt.Wd, +f: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +olds: H.Spots(), +a: Nat, +fw: U32, +ws: H.Mem(), +ar: U32, +kk: Nat, +kc: U32, +ep: U32, +ey: {Eg.Fix.layout(q) == Hh.Y() : Rt.Layout}, +ft: Boa.Fits(two), +en: {nn == Lw.Marked(nn, ms) : Lr.Nums}, +e2: {two == Nat.double(tp) : Nat}, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +xe: S.Link.is(bs, two, G.At.epoch(), ep), +el: {List.length(&2, Nt.Wd, ws) == U32.to_nat(ar) : Nat}, +oa: Gc.Le(Hh.Old(), a), +ja: Gc.Le(Nat.add(List.length(&2, Nt.Wd, ws), a), b), +le0: Gc.Le(e0, e), +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full), +ce: Go.Cells(nn, ms, Hh.Y(), b, m, f, bs), re: Go.Rest(flat, nn, Ss.Fix.max(q), Hh.Y(), tp, two, b, e, p, next, f, bs), +lo: Go.Loader(nn, tp, fw, ar, kk, z, kc, bs), x: Hh.Heap(q, nn, two, Hh.Mem(f, b, m), bs, c, b, from, to, top, full, e0, next0, g0, olds, a, fw, ws), d: Hk.Done(flat, vs, bs, two, n, tb, k, z, le, cs, ds)) -> Gc.And(Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), N.Root.aside.far(None{}, N.Prog{bb, nn, Hh.Y(), tp, two, ms}, q, U32.add(ep, 1), c, b, ds)):
  match x d:
    case Tuple{+k0, Tuple{+k1, Tuple{+pl, Tuple{+wm, Tuple{+ti, Tuple{+go, Tuple{+tob, Tuple{Tuple{+l2, Tuple{+l3, Tuple{+l4, +l5}}}, +ho}}}}}}}} Tuple{+r, Tuple{+al, Tuple{+cl, Tuple{+a2, +b3}}}}:
      +lb = {ready.long(flat, vs, bs, two, n, tb, k, z, le, h) : Hk.Long(two, bs)}
      (r, joined(flat, vs, bs, two, n, tb, k, z, le, cs, ds, bb, nn, tp, ms, q, c, b, m, e, p, next, f, from, to, top, full, e0, next0, g0, olds, a, fw, ws, ar, kk, kc, ep, ey, ft, en, e2, h, xe, el, oa, ja, le0, lt, lf, ce, under(a, b, ws, oa, ja), Vw.long.on(two, bs, ds, 1, Hk.kept.ctl(flat, vs, bs, two, n, tb, k, z, le, 1, cs, ds, {==}, {==}, {==}, h, r), lb), half.of(tp, two, e2, Hk.small(two, bs, lb)), r, al, cl, a2, b3, k0, k1, pl, wm, ti, go, tob, l2, l3, l4, l5, ho,
        Hp2.fit.of(from, to, top, full, e0, next0, olds, Hp2.layout.of(q, Hm.Regs(Hh.Y(), from, to, top, full, e0, next0), g0, Hh.Mem(f, b, m), olds, ey, ti)), re, lo))

def flat.of(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +bb: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +b: Nat, +m: H.Mem(), +e: Nat, +p: Nat, +next: Nt.Wd, +f: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +olds: H.Spots(), +a: Nat, +fw: U32, +ws: H.Mem(), +ar: U32, +kk: Nat, +kc: U32, +ep: U32, x: Go.Rest(flat, nn, Ss.Fix.max(q), Hh.Y(), tp, two, b, e, p, next, f, bs)) -> As.Flat.is(f, Nil{}, Ss.Fix.max(q)):
  match x:
    case (_, (_, (_, (_, (((fm, _), _), _))))):
      fm

def finish(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +bb: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +b: Nat, +m: H.Mem(), +e: Nat, +p: Nat, +next: Nt.Wd, +f: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +olds: H.Spots(), +a: Nat, +fw: U32, +ws: H.Mem(), +ar: U32, +kk: Nat, +kc: U32, +ep: U32, +ey: {Eg.Fix.layout(q) == Hh.Y() : Rt.Layout}, +ft: Boa.Fits(two), +en: {nn == Lw.Marked(nn, ms) : Lr.Nums}, +e2: {two == Nat.double(tp) : Nat}, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +xe: S.Link.is(bs, two, G.At.epoch(), ep), +el: {List.length(&2, Nt.Wd, ws) == U32.to_nat(ar) : Nat}, +oa: Gc.Le(Hh.Old(), a), +ja: Gc.Le(Nat.add(List.length(&2, Nt.Wd, ws), a), b), +le0: Gc.Le(e0, e), +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full), +ce: Go.Cells(nn, ms, Hh.Y(), b, m, f, bs), +re: Go.Rest(flat, nn, Ss.Fix.max(q), Hh.Y(), tp, two, b, e, p, next, f, bs), +lo: Go.Loader(nn, tp, fw, ar, kk, z, kc, bs), x: Hh.Heap(q, nn, two, Hh.Mem(f, b, m), bs, c, b, from, to, top, full, e0, next0, g0, olds, a, fw, ws), d: Hp.Ex(Mm.Buffers, cs => Hp.Ex(Mm.Buffers, ds => Hk.Done(flat, vs, bs, two, n, tb, k, z, le, cs, ds)))) -> Hp.Ex(Mm.Buffers, cs => Hp.Ex(Mm.Buffers, ds => Gc.And(Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), N.Root.aside.far(None{}, N.Prog{bb, nn, Hh.Y(), tp, two, ms}, q, U32.add(ep, 1), c, b, ds)))):
  match d:
    case (+cs, (+ds, y)):
      (cs, (ds, gather(flat, vs, bs, two, n, tb, k, z, le, cs, ds, bb, nn, tp, ms, q, c, b, m, e, p, next, f, from, to, top, full, e0, next0, g0, olds, a, fw, ws, ar, kk, kc, ep, ey, ft, en, e2, h, xe, el, oa, ja, le0, lt, lf, ce, re, lo, x, y)))

def opened(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +bb: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +b: Nat, +m: H.Mem(), +e: Nat, +p: Nat, +next: Nt.Wd, +f: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +olds: H.Spots(), +a: Nat, +fw: U32, +ws: H.Mem(), +ar: U32, +kk: Nat, +kc: U32, +ep: U32, +mk: H.Mem(), +hp: Nat, +lim: Nat, +new: H.Spots(), +ey: {Eg.Fix.layout(q) == Hh.Y() : Rt.Layout}, +ft: Boa.Fits(two), +en: {nn == Lw.Marked(nn, ms) : Lr.Nums}, +e2: {two == Nat.double(tp) : Nat}, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +xe: S.Link.is(bs, two, G.At.epoch(), ep), +el: {List.length(&2, Nt.Wd, ws) == U32.to_nat(ar) : Nat}, +le0: Gc.Le(e0, e), +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full), +ce: Go.Cells(nn, ms, Hh.Y(), b, m, f, bs), +t: Eg.Kept(q, nn, Hh.Y(), two, m, bs, c, b, Ss.Here{mk, Gc.Regs{hp, lim, from, to, top, full, e0, next0}, g0, new, olds}, a, fw, ws), +s: Eg.Sure(Hh.Y(), m, b, Ss.Here{mk, Gc.Regs{hp, lim, from, to, top, full, e0, next0}, g0, new, olds}, a, ws), +oa: Gc.Le(Hh.Old(), a), +ja: Gc.Le(Nat.add(List.length(&2, Nt.Wd, ws), a), b), +re: Go.Rest(flat, nn, Ss.Fix.max(q), Hh.Y(), tp, two, b, e, p, next, f, bs), +lo: Go.Loader(nn, tp, fw, ar, kk, z, kc, bs)) -> Hp.Ex(Mm.Buffers, cs => Hp.Ex(Mm.Buffers, ds => Gc.And(Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), N.Root.aside.far(None{}, N.Prog{bb, nn, Hh.Y(), tp, two, ms}, q, U32.add(ep, 1), c, b, ds)))):
  finish(flat, vs, bs, two, n, tb, k, z, le, bb, nn, tp, ms, q, c, b, m, e, p, next, f, from, to, top, full, e0, next0, g0, olds, a, fw, ws, ar, kk, kc, ep, ey, ft, en, e2, h, xe, el, oa, ja, le0, lt, lf, ce, re, lo, Hh.heap(q, nn, two, m, f, bs, c, b, mk, hp, lim, from, to, top, full, e0, next0, g0, new, olds, a, fw, ws, ey, flat.of(flat, vs, bs, two, n, tb, k, z, le, bb, nn, tp, ms, q, c, b, m, e, p, next, f, from, to, top, full, e0, next0, g0, olds, a, fw, ws, ar, kk, kc, ep, re), t, s, under(a, b, ws, oa, ja), oa, ja), Hk.done(flat, vs, bs, two, n, tb, k, z, le, h))

# the checkpoint is below the word b
def below(+q: Ss.Fix, +nn: Lr.Nums, +two: Nat, +m: H.Mem(), +bs: Mm.Buffers, +c: Ss.Call, +b: Nat, +mk: H.Mem(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +new: H.Spots(), +olds: H.Spots(), +a: Nat, +fw: U32, +ws: H.Mem(), t: Eg.Kept(q, nn, Hh.Y(), two, m, bs, c, b, Ss.Here{mk, Gc.Regs{hp, lim, from, to, top, full, e0, next0}, g0, new, olds}, a, fw, ws)) -> Gc.Le(top, b):
  match t:
    case (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (l, _)))))))))))):
      l

def ends.of(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +bb: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +b: Nat, +m: H.Mem(), +e: Nat, +p: Nat, +next: Nt.Wd, +f: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +olds: H.Spots(), +a: Nat, +fw: U32, +ws: H.Mem(), +ar: U32, +kk: Nat, +kc: U32, +ep: U32, +mk: H.Mem(), +hp: Nat, +lim: Nat, +new: H.Spots(), +ey: {Eg.Fix.layout(q) == Hh.Y() : Rt.Layout}, +ft: Boa.Fits(two), +en: {nn == Lw.Marked(nn, ms) : Lr.Nums}, +e2: {two == Nat.double(tp) : Nat}, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +xe: S.Link.is(bs, two, G.At.epoch(), ep), +el: {List.length(&2, Nt.Wd, ws) == U32.to_nat(ar) : Nat}, en0: Go.Ends(Ss.Here{mk, Gc.Regs{hp, lim, from, to, top, full, e0, next0}, g0, new, olds}, e), +ce: Go.Cells(nn, ms, Hh.Y(), b, m, f, bs), +t: Eg.Kept(q, nn, Hh.Y(), two, m, bs, c, b, Ss.Here{mk, Gc.Regs{hp, lim, from, to, top, full, e0, next0}, g0, new, olds}, a, fw, ws), s: Eg.Sure(Hh.Y(), m, b, Ss.Here{mk, Gc.Regs{hp, lim, from, to, top, full, e0, next0}, g0, new, olds}, a, ws), +re: Go.Rest(flat, nn, Ss.Fix.max(q), Hh.Y(), tp, two, b, e, p, next, f, bs), +lo: Go.Loader(nn, tp, fw, ar, kk, z, kc, bs)) -> Hp.Ex(Mm.Buffers, cs => Hp.Ex(Mm.Buffers, ds => Gc.And(Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), N.Root.aside.far(None{}, N.Prog{bb, nn, Hh.Y(), tp, two, ms}, q, U32.add(ep, 1), c, b, ds)))):
  match en0 s:
    case +le0 Tuple{Tuple{+oa, Tuple{+ja, +sp}}, +more}:
      opened(flat, vs, bs, two, n, tb, k, z, le, bb, nn, tp, ms, q, c, b, m, e, p, next, f, from, Nt.Wd.adr{Lh2.Lo(Gc.Wd.place(to))}, top, Lh2.Lo(full), e0, next0, g0, olds, a, fw, ws, ar, kk, kc, ep, mk, hp, lim, new, ey, ft, en, e2, h, xe, el, le0, Lh2.low(Gc.Wd.place(to)), Lh2.low(full), ce, Lh2.kept(q, nn, Hh.Y(), two, m, bs, c, b, Ss.Here{mk, Gc.Regs{hp, lim, from, to, top, full, e0, next0}, g0, new, olds}, a, fw, ws, t), Lh2.sure(Hh.Y(), m, b, Ss.Here{mk, Gc.Regs{hp, lim, from, to, top, full, e0, next0}, g0, new, olds}, a, ws, ((oa, (ja, sp)), more)), oa, K.le.trans(Nat.add(List.length(&2, Nt.Wd, ws), a), top, b, ja, below(q, nn, two, m, bs, c, b, mk, hp, lim, from, to, top, full, e0, next0, g0, new, olds, a, fw, ws, t)), re, lo)

def of.prog(g: N.Prog, h0: Ss.Here, +flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +q: Ss.Fix, +c: Ss.Call, +b: Nat, +m: H.Mem(), +e: Nat, +p: Nat, +next: Nt.Wd, +f: Nt.Wd, +a: Nat, +fw: U32, +ws: H.Mem(), +ar: U32, +kk: Nat, +kc: U32, +ep: U32, eg: {N.Prog.layout(g) == Tu.layout() : Rt.Layout}) -> {Eg.Fix.layout(q) == N.Prog.layout(g) : Rt.Layout} -> Boa.Fits(N.Prog.two(g)) -> {N.Prog.nums(g) == Lw.Marked(N.Prog.nums(g), Hm.Prog.marks(g)) : Lr.Nums} -> {N.Prog.two(g) == Nat.double(Hm.Prog.top(g)) : Nat} -> Hk.Ready(flat, vs, bs, N.Prog.two(g), n, tb, k, z, le) -> S.Link.is(bs, N.Prog.two(g), G.At.epoch(), ep) -> Eg.Kept(q, N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), m, bs, c, b, h0, a, fw, ws) -> Eg.Sure(N.Prog.layout(g), m, b, h0, a, ws) -> {List.length(&2, Nt.Wd, ws) == U32.to_nat(ar) : Nat} -> Go.Ends(h0, e) -> Go.Cells(N.Prog.nums(g), Hm.Prog.marks(g), N.Prog.layout(g), b, m, f, bs) -> Go.Rest(flat, N.Prog.nums(g), Ss.Fix.max(q), N.Prog.layout(g), Hm.Prog.top(g), N.Prog.two(g), b, e, p, next, f, bs) -> Go.Loader(N.Prog.nums(g), Hm.Prog.top(g), fw, ar, kk, z, kc, bs) -> Hp.Ex(Mm.Buffers, cs => Hp.Ex(Mm.Buffers, ds => Gc.And(Hk.Runs(flat, vs, bs, N.Prog.two(g), n, tb, k, z, le, cs, ds), N.Root.aside.far(None{}, g, q, U32.add(ep, 1), c, b, ds)))):
  match g h0 eg:
    case N.Prog{+bb, +nn, +y, +tp, +two, +ms} Ss.Here{+mk, Gc.Regs{+hp, +lim, +from, +to, +top, +full, +e0, +next0}, +g0, +new, +olds} +e1:
      %Equal.sym(Rt.Layout, y, Tu.layout(), e1) : {Eg.Fix.layout(q) == _ : Rt.Layout} -> Boa.Fits(two) -> {nn == Lw.Marked(nn, ms) : Lr.Nums} -> {two == Nat.double(tp) : Nat} -> Hk.Ready(flat, vs, bs, two, n, tb, k, z, le) -> S.Link.is(bs, two, G.At.epoch(), ep) -> Eg.Kept(q, nn, _, two, m, bs, c, b, Ss.Here{mk, Gc.Regs{hp, lim, from, to, top, full, e0, next0}, g0, new, olds}, a, fw, ws) -> Eg.Sure(_, m, b, Ss.Here{mk, Gc.Regs{hp, lim, from, to, top, full, e0, next0}, g0, new, olds}, a, ws) -> {List.length(&2, Nt.Wd, ws) == U32.to_nat(ar) : Nat} -> Go.Ends(Ss.Here{mk, Gc.Regs{hp, lim, from, to, top, full, e0, next0}, g0, new, olds}, e) -> Go.Cells(nn, ms, _, b, m, f, bs) -> Go.Rest(flat, nn, Ss.Fix.max(q), _, tp, two, b, e, p, next, f, bs) -> Go.Loader(nn, tp, fw, ar, kk, z, kc, bs) -> Hp.Ex(Mm.Buffers, cs => Hp.Ex(Mm.Buffers, ds => Gc.And(Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), N.Root.aside.far(None{}, N.Prog{bb, nn, _, tp, two, ms}, q, U32.add(ep, 1), c, b, ds))))
      +ey => +ft => +en => +e2 => +h => +xe => +t => s => +el => en0 => +ce => +re => +lo => ends.of(flat, vs, bs, two, n, tb, k, z, le, bb, nn, tp, ms, q, c, b, m, e, p, next, f, from, to, top, full, e0, next0, g0, olds, a, fw, ws, ar, kk, kc, ep, mk, hp, lim, new, ey, ft, en, e2, h, xe, el, en0, ce, t, s, re, lo)

# LAW
def goes() -> Go.Goes.law():
  +flat => +vs => +bs => +n => +tb => +k => +z => +le => +g => +q => +c => +b => +m => +e => +p => +next => +f => +h0 => +a => +fw => +ws => +ar => +kk => +kc => +ep => eg => of.prog(g, h0, flat, vs, bs, n, tb, k, z, le, q, c, b, m, e, p, next, f, a, fw, ws, ar, kk, kc, ep, eg)
