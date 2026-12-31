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
import ./tail_run.bend as Tr
import ./message_fields.bend as Mf
import ./block_spec.bend as S
import ./block_items.bend as I
import ./block_laws.bend as Lw
import ./said_base.bend as Sb
import ./said_item.bend as Si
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
def Ends(+pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +f: Nt.Fn, +bn: B.Names, +item: Maybe<&2, B.Item>, +mb: T.Mem(), +p: Nat, +t: Nat, +w: Nt.Wd, +r: Gc.Regs, +g: Hp.Eng, +j: Nat, +a: Nat, +c: Nat, +xs: T.Slots(), +q: Nat, +fs: R.Funs(), +run: Nt.Res, -Lo: Nt.Wd -> T.Mem() -> Nt.State -> Data) -> Data:
  Gc.Alt(Gc.And({run == Oa.Off(pays, d, n, ws, f, mb, r, g, q, fs) : Nt.Res}, Lo(Nt.Wd.hdr{2n+n, f})(ws)(R.St(Oo.Mem(pays, mb, r, d), Oo.Regs(pays, r, d), g))), Hp.Ex(Fs.Bytes(), bs => Hp.Ex(Nat, k => Gc.And({run == Nt.Res.ret{Nt.Status.more(), Oa.Out(mb, p, bs, k, t, w, r, g, j, a, c, xs)} : Nt.Res},
    Gc.And(Oa.Sent(mb, p, bs, k, t, w, r, g, j, a, c, xs), Gc.And(Sr.Eights(bs, k), {B.Body.is(bn, Nil{}, bs) == item : Maybe<&2, B.Item>}))))))

def Offers(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +f: Nt.Fn, +bn: B.Names, +item: Maybe<&2, B.Item>, +m: T.Mem(), +p: Nat, +t: Nat, +w: Nt.Wd, +r: Gc.Regs, +new: Lv.Spots(), +old: Lv.Spots(), +j: Nat, +a: Nat, +c: Nat, +xs: T.Slots(), +q: Nat, +fs: R.Funs(), +run: Nt.Res, -Lo: Nt.Wd -> T.Mem() -> Nt.State -> Data) -> Data:
  Gc.Alt(Gc.And({Hp.Lim.is_none(l) == True{} : Bool}, Hp.Ex(Nt.State, s => {run == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res})),
    Hp.Ex(Hp.Eng, i => Hp.Ex(Nat, end => Hp.Ex(T.Mem(), mb => Gc.And(Gc.And(Hp.Live(y, l, max, Hp.Regs.ended(r, end), i, new, old), Gc.Le(Gc.Regs.end(r), end)), Gc.And(Gc.And(S.Same.below(p, m, mb), Ah.Keeps(m, new, old, mb, new, old)),
      Ends(pays, d, n, ws, f, bn, item, mb, p, t, w, Hp.Regs.ended(r, end), i, j, a, c, xs, q, fs, run, Lo)))))))

# The writer
# ----------

def item.whole(+bs: Fs.Bytes(), +bn: B.Names, +item: Maybe<&2, B.Item>, +i: B.Item, +e: {item == Some{i} : Maybe<&2, B.Item>}, +h: {B.Body.is(bn, Nil{}, bs) == item : Maybe<&2, B.Item>}) -> Sr.Whole(bs):
  Sr.block.whole(bs, bn, Nil{}, i, Equal.trans(Maybe<&2, B.Item>, B.Body.is(bn, Nil{}, bs), item, Some{i}, h, e))

# what is known before the writer runs, but for its answer
def with.block(+b: Nat, +pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +f: Nt.Fn, +bn: B.Names, +item: Maybe<&2, B.Item>, +ls: T.Mem(), +len: {Nv.Wds.length(ls) == 9n+n : Nat}, +mb: T.Mem(), +p: Nat, +t: Nat, +w: Nt.Wd, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +low: Gc.Le(39n, end), +q: Nat, +fs: R.Funs(),
  +a: Nat, +c: Nat, +xs: T.Slots(), +j: Nat, +tab: T.Table(xs, mb, a, c), +fput: {Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.put(Ma.Code.slots(b))}) == Some{Ss.Fun.put(Ma.Code.slots(b), Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>}, +lo: Gc.Le(32n, a), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), p), +hi: Gc.Le(1n+Nat.mul(2n, t), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, t)), +sj: Gc.Le(1n+j, q),
  +fw: Mf.Writes(Ma.Code.codec(b), fs), +ip: Of.Is(ls, 5n+n, Nt.Wd.adr{p}), +ic: Of.Is(ls, 4n+n, w), +ht: {Nt.Mem.get(mb, 26n) == Nt.Wd.num{t} : Nt.Wd}, +few: Gc.Le(t, 64n), +want: Gc.Le(Nat.add(Op.Want(), p), end), +steps: Gc.Le(5n, q), +run: Nt.Res, -Lo: Nt.Wd -> T.Mem() -> Nt.State -> Data, +bs: Fs.Bytes(), +kk: Nat, +hk: Gc.Le(kk, Nat.add(32n, Om.W())),
  go: @+z: Nt.Res -> Do.Does(Op.After(b, pays, n), q, Nt.Wds.snoc(ls, Nt.Wd.num{By.len(bs)}), R.St(mb, r, g), fs, z) -> {run == z : Nt.Res}, +has: By.words(bs, mb, p), +le: Gc.Le(Nt.Byte.words(By.len(bs)), kk), +ibs: {B.Body.is(bn, Nil{}, bs) == item : Maybe<&2, B.Item>}, h: Sr.Whole(bs)) ->
  Ends(pays, d, n, ws, f, bn, item, mb, p, t, w, r, g, j, a, c, xs, q, fs, run, Lo):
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
  +fw: Mf.Writes(Ma.Code.codec(b), fs), +ip: Of.Is(ls, 5n+n, Nt.Wd.adr{p}), +ic: Of.Is(ls, 4n+n, w), +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd}, +few: Gc.Le(t, 64n), +hd: {Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, +dm: Gc.Le(d, Oo.Far()), +sums: Oo.Sums(pays, Gc.Regs.hp(r)), +want: Gc.Le(Nat.add(Op.Want(), p), end), +steps: Gc.Le(5n, q),
  +run: Nt.Res, +kk: Nat, +hk: Gc.Le(kk, Nat.add(32n, Om.W())), +writer: Nt.Res,
  go: @+v: Nt.Wd -> @+mb: T.Mem() -> @+z: Nt.Res -> {writer == Nt.Res.ret{v, R.St(mb, r, g)} : Nt.Res} -> Do.Does(Op.After(b, pays, n), q, Nt.Wds.snoc(ls, v), R.St(mb, r, g), fs, z) -> {run == z : Nt.Res},
  -Lo: Nt.Wd -> T.Mem() -> Nt.State -> Data, goto: @+v: Nt.Wd -> @+mb: T.Mem() -> @+z: Nt.Res -> @+e9: {writer == Nt.Res.ret{v, R.St(mb, r, g)} : Nt.Res} -> @+d9: Do.Does(Op.After(b, pays, n), q, Nt.Wds.snoc(ls, v), R.St(mb, r, g), fs, z) -> @+x9: Nt.Wd -> @+us9: T.Mem() -> @+t9: Nt.State -> Tr.Ends(Op.After(b, pays, n), q, Nt.Wds.snoc(ls, v), R.St(mb, r, g), fs, z, d9, x9, us9, t9) -> Lo(x9)(us9)(t9),
  o: S.Wrote(item, bn, Nil{}, mc, new, old, r, g, p, kk, writer)) ->
  Hp.Ex(T.Mem(), mb => Gc.And(Gc.And(S.Same.below(p, m, mb), Ah.Keeps(m, new, old, mb, new, old)), Ends(pays, d, n, ws, f, bn, item, mb, p, t, w, r, g, j, a, c, xs, q, fs, run, Lo))):
  match o:
    case Tuple{+mb, Tuple{Tuple{+sb, +kb}, Inl{+e}}}:
      +sm = {Om.below.trans(p, m, mc, mb, sc, sb) : S.Same.below(p, m, mb)}
      +no = {Nt.Wd.none{} : Nt.Wd}
      +e25 = {Equal.trans(Nt.Wd, Nt.Mem.get(mb, 25n), Nt.Mem.get(m, 25n), Nt.Wd.num{d}, Ot.below.get(p, m, mb, 25n, K.le.trans(26n, 40n, p, {==}, p40), sm), hd) : {Nt.Mem.get(mb, 25n) == Nt.Wd.num{d} : Nt.Wd}}
      (mb, ((sm, Ah.keeps.trans(m, new, old, mc, new, old, mb, new, old, kc, kb)), Inl{(go(no, mb, Oa.Off(pays, d, n, ws, f, mb, r, g, q, fs), e,
        Oa.none.does(b, pays, d, n, ws, k0, f, name, mask, h, Nt.Wds.snoc(ls, no), Op.call.snoc(Op.Call{ws, k0, f, name, mask, h}, n, ls, no, has), mb, r, g, end, pg, low, q, fs, (%len : Of.Is(Nt.Wds.snoc(ls, no), _, no); Of.snoc.new(ls, no)), (e25, dm), sums)),
        goto(no, mb, Oa.Off(pays, d, n, ws, f, mb, r, g, q, fs), e, Oa.none.does(b, pays, d, n, ws, k0, f, name, mask, h, Nt.Wds.snoc(ls, no), Op.call.snoc(Op.Call{ws, k0, f, name, mask, h}, n, ls, no, has), mb, r, g, end, pg, low, q, fs, (%len : Of.Is(Nt.Wds.snoc(ls, no), _, no); Of.snoc.new(ls, no)), (e25, dm), sums), Nt.Wd.hdr{2n+n, f}, ws, R.St(Oo.Mem(pays, mb, r, d), Oo.Regs(pays, r, d), g), Oa.none.ends(b, pays, d, n, ws, k0, f, name, mask, h, Nt.Wds.snoc(ls, no), Op.call.snoc(Op.Call{ws, k0, f, name, mask, h}, n, ls, no, has), mb, r, g, end, pg, low, q, fs, (%len : Of.Is(Nt.Wds.snoc(ls, no), _, no); Of.snoc.new(ls, no)), (e25, dm), sums)))}))
    case Tuple{+mb, Tuple{Tuple{+sb, +kb}, Inr{Tuple{+bs, Tuple{+e, Tuple{+wd, Tuple{+le, +ibs}}}}}}}:
      +sm = {Om.below.trans(p, m, mc, mb, sc, sb) : S.Same.below(p, m, mb)}
      +e26 = {Equal.trans(Nt.Wd, Nt.Mem.get(mb, 26n), Nt.Mem.get(m, 26n), Nt.Wd.num{t}, Ot.below.get(p, m, mb, 26n, K.le.trans(27n, 40n, p, {==}, p40), sm), ht) : {Nt.Mem.get(mb, 26n) == Nt.Wd.num{t} : Nt.Wd}}
      (mb, ((sm, Ah.keeps.trans(m, new, old, mc, new, old, mb, new, old, kc, kb)),
        with.block(b, pays, d, n, ws, f, bn, item, ls, len, mb, p, t, w, r, g, end, pg, cap, low, q, fs, a, c, xs, j, Om.table.below(xs, p, m, mb, a, c, lo, past, sm, tab), fput, lo, past, hi, far, sj, fw, ip, ic, e26, few, want, steps, run, Lo, bs, kk, hk,
          +z => next => go(Nt.Wd.num{By.len(bs)}, mb, z, e, next), wd, le, ibs, item.whole(bs, bn, item, it, eit, ibs))))

# The memory
# ----------


def end.hp(r: Gc.Regs, +a: Nat) -> {Gc.Regs.hp(Hp.Regs.ended(r, a)) == Gc.Regs.hp(r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

# the law of the writer, for the entries of the frame
def writer.wrote(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +b: Nat, +fs: R.Funs(), +ns: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(Ma.Code.block(b), ns, o), fs), +nf: Ns.Names.fine(ns), +us: List<&2, B.Func>, +it: B.Item, +rs: Lv.Vals(), +mask: U32, +name: U32, +c24: Word(24n), +mc: T.Mem(), +r1: Gc.Regs, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ee: {Gc.Regs.end(r) == end : Nat},
  +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, r, g, new, old), +fit: Gc.Regs.fit(y, r1, new, old), +few: Gc.Le(Lv.len(rs), 31n), +most: Nat, +hm: Gc.Le(most, Om.W()), +want: Gc.Le(Nat.add(Op.Want(), Hp.Regs.free(y, r1)), end),
  +at: S.Entries.at(Ow.Stack(rs, mask, name, c24), mc, new, old, Ow.At(Hp.Regs.free(y, r1)), Ow.Top(rs, Hp.Regs.free(y, r1))), +q: Nat, +steps: Gc.Le(S.Steps(Nat.add(S.Count(Ow.Stack(rs, mask, name, c24)), most), ns), q), +lv: Si.Leaves(Ow.Stack(rs, mask, name, c24), Ns.Names.of(ns, us), it)) ->
  S.Wrote(Some{it}, Ns.Names.of(ns, us), Nil{}, mc, new, old, r, g, Hp.Regs.free(y, r1), Nat.add(S.Count(Ow.Stack(rs, mask, name, c24)), most), Ow.Writer(b, q, rs, Hp.Regs.free(y, r1), most, mc, r, g, fs)):
  +p = Hp.Regs.free(y, r1)
  +es = Ow.Stack(rs, mask, name, c24)
  +kk = {Nat.add(S.Count(es), most) : Nat}
  +et = {Ow.stack.top(rs, mask, name, c24, p) : {Ow.Top(rs, p) == Nat.add(Nat.double(S.Count(es)), Ow.At(p)) : Nat}}
  +hk = {Om.count.le(rs, mask, name, c24, few, most, hm) : Gc.Le(kk, Nat.add(32n, Om.W()))}
  +n0 = {Nat.add(Nat.double(kk), Nat.sub(Ow.At(p), p)) : Nat}
  +ap = {Hp.apart.free(y, fine, r1, new, old, fit, p, n0, K.le.refl(p)) : Gc.And(Gc.Le(4n, p), Gc.And(Hp.Spots.apart(new, p, n0), Hp.Spots.apart(old, p, n0)))}
  %Equal.sym(Nat, Ow.Top(rs, p), Nat.add(Nat.double(S.Count(es)), Ow.At(p)), et) :
    S.Wrote(Some{it}, Ns.Names.of(ns, us), Nil{}, mc, new, old, r, g, p, kk, Gc.Fn.run(q, Nt.Fn.rt{Bl.Code.next(Ma.Code.block(b))}, [Nt.Wd.adr{p}, Nt.Wd.num{0n}, Nt.Wd.adr{_}, Nt.Wd.adr{Ow.At(p)}, Nt.Wd.num{most}], R.St(mc, r, g), fs))
  Si.write.item(fs, Ma.Code.block(b), ns, o, linked, nf, us, y, fine, l, max, mc, r, g, new, old, live, es, most, p, Ow.At(p), (%et : S.Entries.at(es, mc, new, old, Ow.At(p), _); at), Om.low.le(kk, p, hk),
    (L.fst(Gc.Le(4n, p), Gc.And(Hp.Spots.apart(new, p, n0), Hp.Spots.apart(old, p, n0)), ap), ((%Equal.sym(Nat, Gc.Regs.end(r), end, ee) : Gc.Le(Nat.add(n0, p), _); Om.room.le(kk, p, end, hk, want)), L.snd(Gc.Le(4n, p), Gc.And(Hp.Spots.apart(new, p, n0), Hp.Spots.apart(old, p, n0)), ap))), q, steps, it, lv)

# LEMMA: the run once there is memory. p: where the free memory was
def with.memory(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +b: Nat, +fs: R.Funs(), +ns: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(Ma.Code.block(b), ns, o), fs), +nf: Ns.Names.fine(ns), +us: List<&2, B.Func>, +pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +f: Nt.Fn, +name: U32, +mask: U32, +h: Nt.Fn, +it: B.Item, +rs: Lv.Vals(), +c24: Word(24n), +ec: {Word.to_nat(24n, c24) == Lv.len(rs) : Nat},
  +lv: Si.Leaves(Ow.Stack(rs, mask, name, c24), Ns.Names.of(ns, us), it), +ls: T.Mem(), +af: Nat, +uf: Bool, +has: Op.Call.has(Op.Call{ws, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, af, uf}, f, Fs.Wd.u32(name), Fs.Wd.u32(mask), h}, n, ls), +len: {Nv.Wds.length(ls) == 8n+n : Nat},
  +m: T.Mem(), +r1: Gc.Regs, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ee: {Gc.Regs.end(r) == end : Nat}, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, r, g, new, old), +fit: Gc.Regs.fit(y, r1, new, old), +t: Nat, +w: Nt.Wd,
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +low: Gc.Le(39n, end), +q: Nat, +a: Nat, +c: Nat, +xs: T.Slots(), +j: Nat, +tab: T.Table(xs, m, a, c),
  +fput: {Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.put(Ma.Code.slots(b))}) == Some{Ss.Fun.put(Ma.Code.slots(b), Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>}, +flev: {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.levels(b)}) == Some{Ma.Fun.levels(b)} : Maybe<&2, Nt.Fun>}, +lo: Gc.Le(32n, a), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), Hp.Regs.free(y, r1)), +p40: Gc.Le(40n, Hp.Regs.free(y, r1)), +hi: Gc.Le(1n+Nat.mul(2n, t), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, t)), +sj: Gc.Le(1n+j, q),
  +fw: Mf.Writes(Ma.Code.codec(b), fs), +ip: Of.Is(ls, 5n+n, Nt.Wd.adr{Hp.Regs.free(y, r1)}), +ic: Of.Is(ls, 4n+n, w), +icnt: Of.Is(ls, 6n+n, Nt.Wd.num{Lv.len(rs)}), +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd}, +few: Gc.Le(t, 64n), +hd: {Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, +dm: Gc.Le(d, Oo.Far()), +sums: Oo.Sums(pays, Gc.Regs.hp(r)),
  +want: Gc.Le(Nat.add(Op.Want(), Hp.Regs.free(y, r1)), end), +held: Lv.Held(rs, m, new, old, af), +before: Gc.Le(2n+Nat.add(Lv.len(rs), af), Hp.Regs.free(y, r1)), +fv: Gc.Le(Lv.len(rs), 31n), +most: Nat, +hm: {Nt.Mem.get(m, 38n) == Nt.Wd.num{most} : Nt.Wd}, +mm: Gc.Le(most, Om.W()), +steps: Gc.Le(S.Steps(Nat.add(S.Count(Ow.Stack(rs, mask, name, c24)), most), ns), q), +s33: Gc.Le(33n, q), +run: Nt.Res,
  go: @+z: Nt.Res -> Do.Does(Op.Write(b, pays, n), q, ls, R.St(m, r, g), fs, z) -> {run == z : Nt.Res}, -Lo: Nt.Wd -> T.Mem() -> Nt.State -> Data,
  goto: @+z: Nt.Res -> @+d9: Do.Does(Op.Write(b, pays, n), q, ls, R.St(m, r, g), fs, z) -> @+x9: Nt.Wd -> @+us9: T.Mem() -> @+t9: Nt.State -> Tr.Ends(Op.Write(b, pays, n), q, ls, R.St(m, r, g), fs, z, d9, x9, us9, t9) -> Lo(x9)(us9)(t9)) ->
  Hp.Ex(T.Mem(), mb => Gc.And(Gc.And(S.Same.below(Hp.Regs.free(y, r1), m, mb), Ah.Keeps(m, new, old, mb, new, old)), Ends(pays, d, n, ws, f, Ns.Names.of(ns, us), Some{it}, mb, Hp.Regs.free(y, r1), t, w, r, g, j, a, c, xs, q, fs, run, Lo))):
  +p = Hp.Regs.free(y, r1)
  +z = {Ow.At(p) : Nat}
  +es = Ow.Stack(rs, mask, name, c24)
  +bn = Ns.Names.of(ns, us)
  +k0 = {Nt.Wd.ptr{Nt.Cell.frame{}, False{}, af, uf} : Nt.Wd}
  +mc = Ow.All(rs, mask, m, af, p, name, c24)
  +top = {Om.top.le(rs, p, end, fv, want) : Gc.Le(Ow.Top(rs, p), end)}
  +n1 = {Nat.sub(end, z) : Nat}
  +free = {(K.le.trans(4n, 40n, z, {==}, K.le.trans(40n, p, z, p40, L.le.up(Op.Far(), p))), (K.le.refl(end), L.snd(Gc.Le(4n, z), Gc.And(Hp.Spots.apart(new, z, n1), Hp.Spots.apart(old, z, n1)), Hp.apart.free(y, fine, r1, new, old, fit, z, n1, L.le.up(Op.Far(), p))))) : I.Free(z, end, new, old, end)}
  +st = {Ow.stack.at(rs, mask, name, c24, m, new, old, af, p, end, free, top, before, held) : Gc.And(S.Entries.at(es, mc, new, old, z, Ow.Top(rs, p)), Ah.Keeps(m, new, old, Ow.First(m, p, name, c24), new, old))}
  +kc = {Ah.keeps.trans(m, new, old, Ow.First(m, p, name, c24), new, old, mc, new, old, L.snd(S.Entries.at(es, mc, new, old, z, Ow.Top(rs, p)), Ah.Keeps(m, new, old, Ow.First(m, p, name, c24), new, old), st),
      Om.mem.keeps(rs, mask, Ow.First(m, p, name, c24), new, old, af, z, 2n+z, end, free, L.le.up(2n, z), top)) : Ah.Keeps(m, new, old, mc, new, old)}
  +wt = {Nt.Wd.adr{Ow.Top(rs, p)} : Nt.Wd}
  +ls1 = Nt.Wds.snoc(ls, wt)
  with.answer(b, pays, d, n, ws, k0, f, Fs.Wd.u32(name), Fs.Wd.u32(mask), h, bn, Some{it}, it, {==}, ls1, Op.call.snoc(Op.Call{ws, k0, f, Fs.Wd.u32(name), Fs.Wd.u32(mask), h}, n, ls, wt, has),
    Equal.trans(Nat, Nv.Wds.length(ls1), 1n+Nv.Wds.length(ls), 9n+n, Of.snoc.len(ls, wt), Equal.cong(Nat, Nat, i => 1n+i, Nv.Wds.length(ls), 8n+n, len)), m, mc, new, old, p, Ot.all.below(rs, mask, m, af, p, name, c24), kc, t, w, r, g, end, pg, cap, low, q, fs, a, c, xs, j, tab, fput, lo, past, p40, hi, far, sj, fw,
    Of.snoc.old(ls, 5n+n, Nt.Wd.adr{p}, wt, ip), Of.snoc.old(ls, 4n+n, w, wt, ic), ht, few, hd, dm, sums, want, K.le.trans(5n, 33n, q, {==}, s33), run, Nat.add(S.Count(es), most), Om.count.le(rs, mask, name, c24, fv, most, mm), Ow.Writer(b, q, rs, p, most, mc, r, g, fs),
    +v => +mb => +u => e => next => go(u, Ow.write.does(b, pays, n, ws, f, name, mask, h, ls, af, uf, has, len, p, rs, c24, ec, ip, icnt, m, r, g, end, pg, cap, top, K.le.trans(2n, 40n, p, {==}, p40),
      K.le.trans(2n+Nat.add(Lv.len(rs), af), p, end, before, K.le.trans(p, Nat.add(Op.Want(), p), end, L.le.up(Op.Want(), p), want)), most, Equal.trans(Nt.Wd, Nt.Mem.get(mc, 38n), Nt.Mem.get(m, 38n), Nt.Wd.num{most}, Ow.all.low(rs, mask, m, af, p, name, c24, 38n, K.le.trans(39n, 40n, p, {==}, p40)), hm), low, q, fs, u, flev, K.le.trans(1n+Lv.len(rs), 32n, q, fv, K.le.trans(32n, 33n, q, {==}, s33)), v, mb, e, next)),
    Lo, +v => +mb => +u => +e => +d9 => +x9 => +us9 => +t9 => h9 => goto(u, Ow.write.does(b, pays, n, ws, f, name, mask, h, ls, af, uf, has, len, p, rs, c24, ec, ip, icnt, m, r, g, end, pg, cap, top, K.le.trans(2n, 40n, p, {==}, p40),
      K.le.trans(2n+Nat.add(Lv.len(rs), af), p, end, before, K.le.trans(p, Nat.add(Op.Want(), p), end, L.le.up(Op.Want(), p), want)), most, Equal.trans(Nt.Wd, Nt.Mem.get(mc, 38n), Nt.Mem.get(m, 38n), Nt.Wd.num{most}, Ow.all.low(rs, mask, m, af, p, name, c24, 38n, K.le.trans(39n, 40n, p, {==}, p40)), hm), low, q, fs, u, flev, K.le.trans(1n+Lv.len(rs), 32n, q, fv, K.le.trans(32n, 33n, q, {==}, s33)), v, mb, e, d9), x9, us9, t9, Ow.write.ends(b, pays, n, ws, f, name, mask, h, ls, af, uf, has, len, p, rs, c24, ec, ip, icnt, m, r, g, end, pg, cap, top, K.le.trans(2n, 40n, p, {==}, p40),
      K.le.trans(2n+Nat.add(Lv.len(rs), af), p, end, before, K.le.trans(p, Nat.add(Op.Want(), p), end, L.le.up(Op.Want(), p), want)), most, Equal.trans(Nt.Wd, Nt.Mem.get(mc, 38n), Nt.Mem.get(m, 38n), Nt.Wd.num{most}, Ow.all.low(rs, mask, m, af, p, name, c24, 38n, K.le.trans(39n, 40n, p, {==}, p40)), hm), low, q, fs, u, flev, K.le.trans(1n+Lv.len(rs), 32n, q, fv, K.le.trans(32n, 33n, q, {==}, s33)), v, mb, e, d9, x9, us9, t9, h9)),
    writer.wrote(y, fine, l, max, b, fs, ns, o, linked, nf, us, it, rs, mask, name, c24, mc, r1, r, g, end, ee, new, old, live, fit, fv, most, mm, want, L.fst(S.Entries.at(es, mc, new, old, z, Ow.Top(rs, p)), Ah.Keeps(m, new, old, Ow.First(m, p, name, c24), new, old), st), q, steps, lv))
