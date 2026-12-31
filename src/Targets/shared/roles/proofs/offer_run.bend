# roles: the run of an offer
# ==========================
#
# Fun.offer of main.bend: the call A under a frame F that can wait. The offer is not made and main goes on with A, or the step ends
# with a fork of the block that means F with the values that go over (S.Entries.item of block_spec.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Gl
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../names.bend as Nm
import ../slots.bend as Ss
import ../block.bend as Bl
import ../main.bend as Ma
import ../pays.bend as Py
import ./names_spec.bend as Ns
import ./field_spec.bend as Fs
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./message_fields.bend as Mf
import ./block_spec.bend as S
import ./block_items.bend as I
import ./block_laws.bend as Lw
import ./said_base.bend as Sb
import ./said_rows.bend as Sr
import ./said_wait.bend as Sw
import ./offer_fields.bend as Of
import ./offer_levels.bend as Lv
import ./offer_frame.bend as Fr
import ./offer_off.bend as Oo
import ./offer_open.bend as Op
import ./offer_write.bend as Ow
import ./offer_slot.bend as Ot
import ./offer_sums.bend as Om
import ./offer_after.bend as Oa

# What it does
# ------------

# from the memory m of the cell of A, whose word is w, to the memory mb after the writer. es: the entries of the offer
def Ends(+pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +f: Nt.Fn, +bn: B.Names, +item: Maybe<&2, B.Item>, +mb: T.Mem(), +p: Nat, +t: Nat, +w: Nt.Wd, +r: Gc.Regs, +g: Hp.Eng, +j: Nat, +a: Nat, +c: Nat, +xs: T.Slots(), +q: Nat, +fs: R.Funs(), +run: Nt.Res) -> Data:
  Gc.Alt({run == Oa.Off(pays, d, n, ws, f, mb, r, g, q, fs) : Nt.Res}, Hp.Ex(Fs.Bytes(), bs => Hp.Ex(Nat, k => Gc.And({run == Nt.Res.ret{Nt.Status.more(), Oa.Out(mb, p, bs, k, t, w, r, g, j, a, c, xs)} : Nt.Res},
    Gc.And(Oa.Sent(mb, p, bs, k, t, w, r, g, j, a, c, xs), Gc.And(Sr.Eights(bs, k), {B.Body.is(bn, Nil{}, bs) == item : Maybe<&2, B.Item>}))))))

def Offers(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +f: Nt.Fn, +bn: B.Names, +item: Maybe<&2, B.Item>, +m: T.Mem(), +p: Nat, +t: Nat, +w: Nt.Wd, +r: Gc.Regs, +new: Lv.Spots(), +old: Lv.Spots(), +j: Nat, +a: Nat, +c: Nat, +xs: T.Slots(), +q: Nat, +fs: R.Funs(), +run: Nt.Res) -> Data:
  Gc.Alt(Gc.And({Hp.Lim.is_none(l) == True{} : Bool}, Hp.Ex(Nt.State, s => {run == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res})),
    Hp.Ex(Hp.Eng, i => Hp.Ex(Nat, end => Hp.Ex(T.Mem(), mb => Gc.And(Hp.Live(y, l, max, Hp.Regs.ended(r, end), i, new, old), Gc.And(Gc.And(S.Same.below(p, m, mb), Ah.Keeps(m, new, old, mb, new, old)),
      Ends(pays, d, n, ws, f, bn, item, mb, p, t, w, Hp.Regs.ended(r, end), i, j, a, c, xs, q, fs, run)))))))

# The writer
# ----------

def item.whole(+bs: Fs.Bytes(), +bn: B.Names, +item: Maybe<&2, B.Item>, +i: B.Item, +e: {item == Some{i} : Maybe<&2, B.Item>}, +h: {B.Body.is(bn, Nil{}, bs) == item : Maybe<&2, B.Item>}) -> Sr.Whole(bs):
  Sr.block.whole(bs, bn, Nil{}, i, Equal.trans(Maybe<&2, B.Item>, B.Body.is(bn, Nil{}, bs), item, Some{i}, h, e))

# what is known before the writer runs, but for its answer
def with.block(+b: Nat, +pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +f: Nt.Fn, +bn: B.Names, +item: Maybe<&2, B.Item>, +ls: T.Mem(), +len: {Nv.Wds.length(ls) == 9n+n : Nat}, +mb: T.Mem(), +p: Nat, +t: Nat, +w: Nt.Wd, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +low: Gc.Le(39n, end), +q: Nat, +fs: R.Funs(),
  +a: Nat, +c: Nat, +xs: T.Slots(), +j: Nat, +tab: T.Table(xs, mb, a, c), +fput: {Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.put(Ma.Code.slots(b))}) == Some{Ss.Fun.put(Ma.Code.slots(b), Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>}, +lo: Gc.Le(32n, a), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), p), +hi: Gc.Le(1n+Nat.mul(2n, t), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, t)), +sj: Gc.Le(1n+j, q),
  +fw: Mf.Writes(Ma.Code.codec(b), fs), +ip: Of.Is(ls, 5n+n, Nt.Wd.adr{p}), +ic: Of.Is(ls, 4n+n, w), +ht: {Nt.Mem.get(mb, 26n) == Nt.Wd.num{t} : Nt.Wd}, +few: Gc.Le(t, 64n), +want: Gc.Le(Nat.add(Op.Want(), p), end), +steps: Gc.Le(5n, q), +run: Nt.Res, +bs: Fs.Bytes(), +kk: Nat, +hk: Gc.Le(kk, Nat.add(32n, Om.W())),
  go: @+z: Nt.Res -> Do.Does(Op.After(b, pays, n), q, Nt.Wds.snoc(ls, Nt.Wd.num{By.len(bs)}), R.St(mb, r, g), fs, z) -> {run == z : Nt.Res}, +has: By.words(bs, mb, p), +le: Gc.Le(Nt.Byte.words(By.len(bs)), kk), +ibs: {B.Body.is(bn, Nil{}, bs) == item : Maybe<&2, B.Item>}, h: Sr.Whole(bs)) ->
  Ends(pays, d, n, ws, f, bn, item, mb, p, t, w, r, g, j, a, c, xs, q, fs, run):
  (+k, +e8) = h
  +v = {Nt.Wd.num{By.len(bs)} : Nt.Wd}
  +ls2 = Nt.Wds.snoc(ls, v)
  +ek = {(%Sr.eights.words(bs, k, e8) : Gc.Le(_, kk); le) : Gc.Le(k, kk)}
  +o = {Oa.after.does(b, pays, n, ls2, Equal.trans(Nat, Nv.Wds.length(ls2), 1n+Nv.Wds.length(ls), 10n+n, Of.snoc.len(ls, v), Equal.cong(Nat, Nat, i => 1n+i, Nv.Wds.length(ls), 9n+n, len)), bs, k, mb, p, t, w, r, g, end, pg, cap, low, q, fs, a, c, xs, j, tab, fput, lo, past, hi, far, sj, fw,
      Of.snoc.old(ls, 5n+n, Nt.Wd.adr{p}, v, ip), (%len : Of.Is(ls2, _, v); Of.snoc.new(ls, v)), Of.snoc.old(ls, 4n+n, w, v, ic), ht, few, e8, K.le.trans(k, kk, Nat.add(32n, Om.W()), ek, hk), want, has, steps) :
    Gc.And(Do.Does(Op.After(b, pays, n), q, ls2, R.St(mb, r, g), fs, Nt.Res.ret{Nt.Status.more(), Oa.Out(mb, p, bs, k, t, w, r, g, j, a, c, xs)}), Oa.Sent(mb, p, bs, k, t, w, r, g, j, a, c, xs))}
  Inr{(bs, (k, (go(Nt.Res.ret{Nt.Status.more(), Oa.Out(mb, p, bs, k, t, w, r, g, j, a, c, xs)}, L.fst(Do.Does(Op.After(b, pays, n), q, ls2, R.St(mb, r, g), fs, Nt.Res.ret{Nt.Status.more(), Oa.Out(mb, p, bs, k, t, w, r, g, j, a, c, xs)}), Oa.Sent(mb, p, bs, k, t, w, r, g, j, a, c, xs), o)),
    (L.snd(Do.Does(Op.After(b, pays, n), q, ls2, R.St(mb, r, g), fs, Nt.Res.ret{Nt.Status.more(), Oa.Out(mb, p, bs, k, t, w, r, g, j, a, c, xs)}), Oa.Sent(mb, p, bs, k, t, w, r, g, j, a, c, xs), o), (e8, ibs)))))}

# the answer of the writer, whose memory before it is mc
def with.answer(+b: Nat, +pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +k0: Nt.Wd, +f: Nt.Fn, +name: Nt.Wd, +mask: Nt.Wd, +h: Nt.Fn, +bn: B.Names, +item: Maybe<&2, B.Item>, +it: B.Item, +eit: {item == Some{it} : Maybe<&2, B.Item>}, +ls: T.Mem(), +has: Op.Call.has(Op.Call{ws, k0, f, name, mask, h}, n, ls), +len: {Nv.Wds.length(ls) == 9n+n : Nat},
  +m: T.Mem(), +mc: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots(), +p: Nat, +sc: S.Same.below(p, m, mc), +kc: Ah.Keeps(m, new, old, mc, new, old), +t: Nat, +w: Nt.Wd, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +low: Gc.Le(39n, end), +q: Nat, +fs: R.Funs(),
  +a: Nat, +c: Nat, +xs: T.Slots(), +j: Nat, +tab: T.Table(xs, m, a, c), +fput: {Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.put(Ma.Code.slots(b))}) == Some{Ss.Fun.put(Ma.Code.slots(b), Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>}, +lo: Gc.Le(32n, a), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), p), +p40: Gc.Le(40n, p), +hi: Gc.Le(1n+Nat.mul(2n, t), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, t)), +sj: Gc.Le(1n+j, q),
  +fw: Mf.Writes(Ma.Code.codec(b), fs), +ip: Of.Is(ls, 5n+n, Nt.Wd.adr{p}), +ic: Of.Is(ls, 4n+n, w), +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd}, +few: Gc.Le(t, 64n), +hd: {Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, +dm: Gc.Le(d, Nat.add(Py.Pays.most(pays), Py.Pays.most(pays))), +sums: Oo.Sums(pays, Gc.Regs.hp(r)), +want: Gc.Le(Nat.add(Op.Want(), p), end), +steps: Gc.Le(5n, q),
  +run: Nt.Res, +kk: Nat, +hk: Gc.Le(kk, Nat.add(32n, Om.W())), +writer: Nt.Res,
  go: @+v: Nt.Wd -> @+mb: T.Mem() -> @+z: Nt.Res -> {writer == Nt.Res.ret{v, R.St(mb, r, g)} : Nt.Res} -> Do.Does(Op.After(b, pays, n), q, Nt.Wds.snoc(ls, v), R.St(mb, r, g), fs, z) -> {run == z : Nt.Res},
  o: S.Wrote(item, bn, Nil{}, mc, new, old, r, g, p, kk, writer)) ->
  Hp.Ex(T.Mem(), mb => Gc.And(Gc.And(S.Same.below(p, m, mb), Ah.Keeps(m, new, old, mb, new, old)), Ends(pays, d, n, ws, f, bn, item, mb, p, t, w, r, g, j, a, c, xs, q, fs, run))):
  match o:
    case Tuple{+mb, Tuple{Tuple{+sb, +kb}, Inl{+e}}}:
      +sm = {Om.below.trans(p, m, mc, mb, sc, sb) : S.Same.below(p, m, mb)}
      +no = {Nt.Wd.none{} : Nt.Wd}
      +e25 = {Equal.trans(Nt.Wd, Nt.Mem.get(mb, 25n), Nt.Mem.get(m, 25n), Nt.Wd.num{d}, Ot.below.get(p, m, mb, 25n, K.le.trans(26n, 40n, p, {==}, p40), sm), hd) : {Nt.Mem.get(mb, 25n) == Nt.Wd.num{d} : Nt.Wd}}
      (mb, ((sm, Ah.keeps.trans(m, new, old, mc, new, old, mb, new, old, kc, kb)), Inl{go(no, mb, Oa.Off(pays, d, n, ws, f, mb, r, g, q, fs), e,
        Oa.none.does(b, pays, d, n, ws, k0, f, name, mask, h, Nt.Wds.snoc(ls, no), Op.call.snoc(Op.Call{ws, k0, f, name, mask, h}, n, ls, no, has), mb, r, g, end, pg, low, q, fs, (%len : Of.Is(Nt.Wds.snoc(ls, no), _, no); Of.snoc.new(ls, no)), (e25, dm), sums))}))
    case Tuple{+mb, Tuple{Tuple{+sb, +kb}, Inr{Tuple{+bs, Tuple{+e, Tuple{+wd, Tuple{+le, +ibs}}}}}}}:
      +sm = {Om.below.trans(p, m, mc, mb, sc, sb) : S.Same.below(p, m, mb)}
      +e26 = {Equal.trans(Nt.Wd, Nt.Mem.get(mb, 26n), Nt.Mem.get(m, 26n), Nt.Wd.num{t}, Ot.below.get(p, m, mb, 26n, K.le.trans(27n, 40n, p, {==}, p40), sm), ht) : {Nt.Mem.get(mb, 26n) == Nt.Wd.num{t} : Nt.Wd}}
      (mb, ((sm, Ah.keeps.trans(m, new, old, mc, new, old, mb, new, old, kc, kb)),
        with.block(b, pays, d, n, ws, f, bn, item, ls, len, mb, p, t, w, r, g, end, pg, cap, low, q, fs, a, c, xs, j, Om.table.below(xs, p, m, mb, a, c, lo, past, sm, tab), fput, lo, past, hi, far, sj, fw, ip, ic, e26, few, want, steps, run, bs, kk, hk,
          +z => next => go(Nt.Wd.num{By.len(bs)}, mb, z, e, next), wd, le, ibs, item.whole(bs, bn, item, it, eit, ibs))))
