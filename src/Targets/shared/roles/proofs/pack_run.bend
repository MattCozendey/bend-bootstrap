# roles: the calls that are done become a message
# ===============================================
#
# The run of Fun.pack of worker.bend, for any list of calls.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as Gb
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_free.bend as Fr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/role.bend as Ro
import ../../../Pair/body.bend as B
import ../names.bend as Nm
import ../message.bend as Ms
import ../block.bend as Bl
import ../worker.bend as Wk
import ../codec.bend as Cd
import ./names_spec.bend as Ns
import ./field_spec.bend as Fs
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./row_bytes.bend as Rb
import ./message_fields.bend as Mf
import ./message_bytes.bend as Mb
import ./block_spec.bend as S
import ./said_base.bend as Sb
import ./said_put.bend as Sp
import ./said_ask.bend as Sa
import ./said_rows.bend as Sr
import ./said_wait.bend as Sw
import ./offer_fields.bend as Of
import ./offer_levels.bend as Lv
import ./offer_slot.bend as Ot
import ./offer_sums.bend as Om
import ./pack_spec.bend as Ps
import ./pack_write.bend as Pw
import ./pack_words.bend as Pd
import ./pack_step.bend as Pp
import ./pack_end.bend as Pe
import ./pack_inv.bend as Pi

# Registers
# ---------

def ended.two(r: Gc.Regs, +a: Nat, +b: Nat) -> {Hp.Regs.ended(Hp.Regs.ended(r, a), b) == Hp.Regs.ended(r, b) : Gc.Regs}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

# how a call of Rt.ensure ends, for the registers r with the end a
def Grew(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +q: Nat, +e: Nat, +m: T.Mem(), +r: Gc.Regs, +a: Nat, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +fs: R.Funs()) -> Data:
  Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Gc.And(Hp.Live(y, l, max, Hp.Regs.ended(r, end), h, new, old), Gc.And(Gc.Le(a, end),
    Gc.Alt(Gc.And(Gc.Le(e, end), {En.Ensure(q, e, m, Hp.Regs.ended(r, a), g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, R.St(m, Hp.Regs.ended(r, end), h)} : Nt.Res}),
      Gc.And({Hp.Lim.is_none(l) == True{} : Bool}, {En.Ensure(q, e, m, Hp.Regs.ended(r, a), g, fs) == Nt.Res.ret{Nt.Wd.none{}, R.St(m, Hp.Regs.ended(r, end), h)} : Nt.Res}))))))

def grew.of(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +q: Nat, +e: Nat, +m: T.Mem(), +r: Gc.Regs, +a: Nat, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +fs: R.Funs(), h: Sb.Grew(y, l, max, q, e, m, Hp.Regs.ended(r, a), g, new, old, fs)) -> Grew(y, l, max, q, e, m, r, a, g, new, old, fs):
  match h:
    case Tuple{+i, Tuple{+end, Tuple{+live, Tuple{+up, Inl{Tuple{+le, +run}}}}}}:
      +t = ended.two(r, a, end)
      (i, (end, ((%t : Hp.Live(y, l, max, _, i, new, old); live), ((%En.ended.end(r, a) : Gc.Le(_, end); up), Inl{(le, (%t : {En.Ensure(q, e, m, Hp.Regs.ended(r, a), g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, R.St(m, _, i)} : Nt.Res}; run))}))))
    case Tuple{+i, Tuple{+end, Tuple{+live, Tuple{+up, Inr{Tuple{+no, +run}}}}}}:
      +t = ended.two(r, a, end)
      (i, (end, ((%t : Hp.Live(y, l, max, _, i, new, old); live), ((%En.ended.end(r, a) : Gc.Le(_, end); up), Inr{(no, (%t : {En.Ensure(q, e, m, Hp.Regs.ended(r, a), g, fs) == Nt.Res.ret{Nt.Wd.none{}, R.St(m, _, i)} : Nt.Res}; run))}))))

def near.sum(+k: Nat, +p: Nat, +end: Nat, +cap: Nat, +ask: Nat, +a: Gc.Le(k, ask), +b: Gc.Le(p, end), +c: Gc.Le(end, cap)) -> Gc.Le(Nat.add(k, p), Nat.add(ask, Nat.add(cap, cap))):
  L.lin([k, p, end, cap, ask], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{4n}, L.P{L.V{3n}, L.V{3n}}}, [L.F{L.V{0n}, L.V{4n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (a, (b, (c, Unit{}))), {==})

# an address that the memory has, and some words more
def near.fits(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +r: Gc.Regs, +end: Nat, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, Hp.Regs.ended(r, end), g, new, old), +k: Nat, +hk: Gc.Upto(k, Gc.Ask.most()), +p: Nat, +le: Gc.Le(p, end)) -> {Nt.Nat.fits(Nat.add(k, p)) == True{} : Bool}:
  +cap = Nat.mul(Hp.Eng.max(g), Nt.Page.words())
  Fr.near.live(y, l, max, Hp.Regs.ended(r, end), g, new, old, live, Nat.add(k, p), near.sum(k, p, end, cap, U32.to_nat(Gc.Ask.most()), Ft.upto.le(k, Gc.Ask.most(), hk), le,
    (%En.ended.end(r, end) : Gc.Le(_, cap); Fr.end.cap(y, l, max, Hp.Regs.ended(r, end), g, new, old, live))))

# LEMMA: the memory reaches k words past p, or it can not
def grown(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +q: Nat, +e: Nat, +m: T.Mem(), +r: Gc.Regs, +a: Nat, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +fs: R.Funs(), +fe: Sb.Has.ensure(y, fs), +live: Hp.Live(y, l, max, Hp.Regs.ended(r, a), g, new, old), +sp: Sb.Space(y, l, max, e), +steps: Gc.Le(2n+max, q)) -> Grew(y, l, max, q, e, m, r, a, g, new, old, fs):
  grew.of(y, l, max, q, e, m, r, a, g, new, old, fs, Sb.ensured(y, fine, l, max, q, e, m, Hp.Regs.ended(r, a), g, new, old, fs, fe, live, sp, steps))

# the pages of the memory after it
def pages.of(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +r: Gc.Regs, +end: Nat, +i: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, Hp.Regs.ended(r, end), i, new, old)) -> {end == Nat.mul(Hp.Eng.pages(i), Nt.Page.words()) : Nat}:
  +r2 = Hp.Regs.ended(r, end)
  Equal.trans(Nat, end, Gc.Regs.end(r2), Nat.mul(Hp.Eng.pages(i), Nt.Page.words()), Equal.sym(Nat, Gc.Regs.end(r2), end, En.ended.end(r, end)), Gr.live.pages(y, l, max, r2, i, new, old, live))

# The last step
# -------------

def Bn(+nm: Nm.Names, +us: List<&2, B.Func>) -> B.Names:
  Ns.Names.of(nm, us)

def back.adr(+x: Nat, +n: Nat, +ls: T.Mem(), +l1: Of.Is(ls, 1n, Nt.Wd.adr{Nat.add(n, x)}), +fx: {Nt.Nat.fits(x) == True{} : Bool}) -> Pd.Adr(Wk.Exp.back(Rt.L(1n), n), ls, x):
  Inr{(1n, (n, (Nat.add(n, x), ({==}, (l1, (K.sub.add(n, x), (K.le.add(n, x), fx)))))))}

def last.alt(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +b: Nat, +fs: R.Funs(), +nm: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(Wk.Code.block(b), nm, o), fs), +nf: Ns.Names.fine(nm), +us: List<&2, B.Func>, +b0: Nat, +new: Lv.Spots(), +old: Lv.Spots(), +r0: Gc.Regs, +fit: Gc.Regs.fit(y, r0, new, old),
  +fp: {Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.pack(b)}) == Some{Wk.Fun.pack(b)} : Maybe<&2, Nt.Fun>}, +fe: Sb.Has.ensure(y, fs), +ft: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.tell(Wk.Code.tell(b))}) == Some{Ms.Fun.tell(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>},
  +fz: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.size(Wk.Code.tell(b))}) == Some{Ms.Fun.size(Wk.Code.tell(b))} : Maybe<&2, Nt.Fun>}, +ff: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.fields(Wk.Code.tell(b))}) == Some{Ms.Fun.fields(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>}, +fw: Mf.Writes(Wk.Code.codec(b), fs),
  +kk: Nat, +k1: Gc.Le(2n+max, kk), +k2: Gc.Le(S.Steps(Pw.V(), nm), kk), +k3: Gc.Le(Nat.add(Pe.Fields(), 7n), kk), +ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, +k: Nat, +j: Nat, +x: Nat, +e: Nat, +p: Nat, +mid: Nat, +m: T.Mem(), +end: Nat, +g: Hp.Eng, +live0: Hp.Live(y, l, max, Hp.Regs.ended(r0, end), g, new, old),
  +ws: Mf.Words(Pi.Row(ns, es), m, 1n+x), +eh: {Nat.add(Mf.len(Mb.Notes.nums(ns)), 1n+x) == mid : Nat}, +eg: {Nat.add(Mf.len(Mb.Entries.nums(es)), mid) == e : Nat}, +qx: Gc.Le(Hp.Regs.free(y, r0), x), +eb0: Gc.Le(e, b0), +eb: {Nat.add(j, b0) == p : Nat}, +fes: Mb.Entries.fits(es),
  +few: Gc.Le(1n+Nat.add(Mf.len(Mb.Notes.nums(ns)), Mf.len(Mb.Entries.nums(es))), Pe.Fields()), +pr: Gc.Le(p, end), +i: Hp.Eng, +end2: Nat, +up2: Gc.Le(Gc.Regs.end(r0), end2), +live: Hp.Live(y, l, max, Hp.Regs.ended(r0, end2), i, new, old),
  alt: Gc.Alt(Gc.And(Gc.Le(Nat.add(Pe.Asks(), p), end2), {En.Ensure(kk, Nat.add(Pe.Asks(), p), Nt.Wds.set(m, x, Fs.Wd.u32(7)), Hp.Regs.ended(r0, end), g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, R.St(Nt.Wds.set(m, x, Fs.Wd.u32(7)), Hp.Regs.ended(r0, end2), i)} : Nt.Res}),
      Gc.And({Hp.Lim.is_none(l) == True{} : Bool}, {En.Ensure(kk, Nat.add(Pe.Asks(), p), Nt.Wds.set(m, x, Fs.Wd.u32(7)), Hp.Regs.ended(r0, end), g, fs) == Nt.Res.ret{Nt.Wd.none{}, R.St(Nt.Wds.set(m, x, Fs.Wd.u32(7)), Hp.Regs.ended(r0, end2), i)} : Nt.Res}))) ->
  Ps.Packs(y, l, max, Bn(nm, us), Nil{}, k, ns, es, j, b0, m, r0, new, old, Pp.Pack(b, 1n+kk, Nt.Wd.nil{}, 1n+x, e, p, mid, k, m, Hp.Regs.ended(r0, end), g, fs)):
  match alt:
    case Inr{Tuple{+no, +run}}:
      +hs = Mb.Notes.nums(ns)
      +gs = Mb.Entries.nums(es)
      +r = Hp.Regs.ended(r0, end)
      +r2 = Hp.Regs.ended(r0, end2)
      +seven = Fs.Wd.u32(7)
      +m1 = {Nt.Wds.set(m, x, seven) : T.Mem()}
      +ls = Pp.Args(Nt.Wd.nil{}, 1n+x, e, p, mid, k)
      +pg = pages.of(y, l, max, r0, end, g, new, old, live0)
      +cap = {En.cap.of(g, end, Gr.live.engine(y, l, max, r, g, new, old, live0), pg) : Ft.Cap(Gc.Pages.most(), end)}
      +xe1 = {(%eg : Gc.Le(1n+x, _); %eh : Gc.Le(1n+x, Nat.add(Mf.len(gs), _)); L.lin([Mf.len(hs), Mf.len(gs), x], L.P{L.C{1n}, L.V{2n}}, L.P{L.V{1n}, L.P{L.V{0n}, L.P{L.C{1n}, L.V{2n}}}}, [], Unit{}, {==})) : Gc.Le(1n+x, e)}
      +bp = {(%eb : Gc.Le(b0, _); L.le.up(j, b0)) : Gc.Le(b0, p)}
      +ep = {K.le.trans(e, b0, p, eb0, bp) : Gc.Le(e, p)}
      +xe = {K.le.trans(1n+x, p, end, K.le.trans(1n+x, e, p, xe1, ep), pr) : Gc.Le(1n+x, end)}
      +xp = {K.le.trans(x, 1n+x, p, L.le.up(1n, x), K.le.trans(1n+x, e, p, xe1, ep)) : Gc.Le(x, p)}
      +four = {L.fst(Gc.Le(4n, x), Gc.And(Hp.Spots.apart(new, x, 0n), Hp.Spots.apart(old, x, 0n)), Hp.apart.free(y, fine, r0, new, old, fit, x, 0n, qx)) : Gc.Le(4n, x)}
      +x2 = {K.le.trans(2n, 4n, x, {==}, four) : Gc.Le(2n, x)}
      +p2 = {K.le.trans(2n, x, p, x2, xp) : Gc.Le(2n, p)}
      +fx = {Ft.below(x, end, cap, K.le.trans(x, 1n+x, end, L.le.up(1n, x), xe)) : {Nt.Nat.fits(x) == True{} : Bool}}
      +px = {Pd.adr.plus(Wk.Exp.back(Rt.L(1n), 1n), ls, x, 0n, m, r, g, back.adr(x, 1n, ls, {==}, fx)) : {Nt.Wd.plus(Nt.State.exp(R.St(m, r, g), Wk.Exp.back(Rt.L(1n), 1n), ls), 0n) == Some{x} : Maybe<&2, Nat>}}
      +fa = {near.fits(y, l, max, r0, end, g, new, old, live0, Pe.Asks(), ({==}, {==}), p, pr) : {Nt.Nat.fits(Nat.add(Pe.Asks(), p)) == True{} : Bool}}
      Inl{(no, (R.St(m1, r2, i), Do.fun.run(Wk.Fun.pack(b), kk, ls, R.St(m, r, g), fs, Nt.Res.ret{Nt.Status.memory(), R.St(m1, r2, i)}, fp, {==}, Inl{({==}, (x, (seven, (R.St(m1, r, g), (px, (Of.u32.imm(7, R.St(m, r, g), ls), (O.store(m, r, g, end, x, seven, pg, xe, x2),
        ([Nt.Wd.adr{Nat.add(Pe.Asks(), p)}], (Nt.Wd.none{}, (R.St(m1, r2, i), (Sw.plus.exp(p, Pe.Asks(), fa), (run, Inl{({==}, (Nt.Status.memory(), ({==}, {==})))}))))))))))))})))}
    case Inl{Tuple{+want, +run}}:
      +hs = Mb.Notes.nums(ns)
      +gs = Mb.Entries.nums(es)
      +r = Hp.Regs.ended(r0, end)
      +r2 = Hp.Regs.ended(r0, end2)
      +seven = Fs.Wd.u32(7)
      +m1 = {Nt.Wds.set(m, x, seven) : T.Mem()}
      +ls = Pp.Args(Nt.Wd.nil{}, 1n+x, e, p, mid, k)
      +pg = pages.of(y, l, max, r0, end, g, new, old, live0)
      +cap = {En.cap.of(g, end, Gr.live.engine(y, l, max, r, g, new, old, live0), pg) : Ft.Cap(Gc.Pages.most(), end)}
      +xe1 = {(%eg : Gc.Le(1n+x, _); %eh : Gc.Le(1n+x, Nat.add(Mf.len(gs), _)); L.lin([Mf.len(hs), Mf.len(gs), x], L.P{L.C{1n}, L.V{2n}}, L.P{L.V{1n}, L.P{L.V{0n}, L.P{L.C{1n}, L.V{2n}}}}, [], Unit{}, {==})) : Gc.Le(1n+x, e)}
      +bp = {(%eb : Gc.Le(b0, _); L.le.up(j, b0)) : Gc.Le(b0, p)}
      +ep = {K.le.trans(e, b0, p, eb0, bp) : Gc.Le(e, p)}
      +xe = {K.le.trans(1n+x, p, end, K.le.trans(1n+x, e, p, xe1, ep), pr) : Gc.Le(1n+x, end)}
      +xp = {K.le.trans(x, 1n+x, p, L.le.up(1n, x), K.le.trans(1n+x, e, p, xe1, ep)) : Gc.Le(x, p)}
      +four = {L.fst(Gc.Le(4n, x), Gc.And(Hp.Spots.apart(new, x, 0n), Hp.Spots.apart(old, x, 0n)), Hp.apart.free(y, fine, r0, new, old, fit, x, 0n, qx)) : Gc.Le(4n, x)}
      +x2 = {K.le.trans(2n, 4n, x, {==}, four) : Gc.Le(2n, x)}
      +p2 = {K.le.trans(2n, x, p, x2, xp) : Gc.Le(2n, p)}
      +fx = {Ft.below(x, end, cap, K.le.trans(x, 1n+x, end, L.le.up(1n, x), xe)) : {Nt.Nat.fits(x) == True{} : Bool}}
      +px = {Pd.adr.plus(Wk.Exp.back(Rt.L(1n), 1n), ls, x, 0n, m, r, g, back.adr(x, 1n, ls, {==}, fx)) : {Nt.Wd.plus(Nt.State.exp(R.St(m, r, g), Wk.Exp.back(Rt.L(1n), 1n), ls), 0n) == Some{x} : Maybe<&2, Nat>}}
      +fa = {near.fits(y, l, max, r0, end, g, new, old, live0, Pe.Asks(), ({==}, {==}), p, pr) : {Nt.Nat.fits(Nat.add(Pe.Asks(), p)) == True{} : Bool}}
      +pg2 = pages.of(y, l, max, r0, end2, i, new, old, live)
      +cap2 = {En.cap.of(i, end2, Gr.live.engine(y, l, max, r2, i, new, old, live), pg2) : Ft.Cap(Gc.Pages.most(), end2)}
      +pe = {K.le.trans(1n+p, Nat.add(Pe.Asks(), p), end2, L.le.right(1n, Pe.Asks(), p, {==}), want) : Gc.Le(1n+p, end2)}
      +f8 = {Ft.eight(p, end2, cap2, pe) : {Nt.Nat.fits8(p) == True{} : Bool}}
      +w = {Ro.Tell{es, ns, Ro.Last.go{}} : Ro.Tell}
      +hd = {Con{7, hs} : Rb.Us()}
      +xs = Rb.Told(hd, gs)
      +cs = Ro.Tell.bytes(w)
      +ex = {Mb.tell.is(w, Pe.tell.fits(ns, es, K.le.trans(1n+Mf.len(hs), 1n+Nat.add(Mf.len(hs), Mf.len(gs)), Pe.Fields(), K.le.add(Mf.len(hs), Mf.len(gs)), few), fes)) : {xs == cs : Fs.Bytes()}}
      +tl = {Pe.told.len(hd, gs, few) : Gc.Le(By.len(xs), Nat.add(Pe.Five(Pe.Fields()), 5n))}
      +wl = {Gb.words.mono(By.len(xs), Nat.add(Pe.Five(Pe.Fields()), 5n), tl) : Gc.Le(Nt.Byte.words(By.len(xs)), Nt.Byte.words(Nat.add(Pe.Five(Pe.Fields()), 5n)))}
      +room = {(pg2, (cap2, (p2, K.le.trans(Nat.add(Nt.Byte.words(By.len(xs)), p), Nat.add(Pe.Asks(), p), end2, L.le.right(Nt.Byte.words(By.len(xs)), Pe.Asks(), p, K.le.trans(Nt.Byte.words(By.len(xs)), Nt.Byte.words(Nat.add(Pe.Five(Pe.Fields()), 5n)), Pe.Asks(), wl, {==})), want)))) : Fs.Room(xs, p, end2, i)}
      +z = {Nt.Res.ret{Nt.Status.more(), R.St(Sb.Sent(xs, m1, p), r2, i)} : Nt.Res}
      +row = Pi.Row(ns, es)
      +w7 = {(Me.get.same(m, x, seven), Pd.words.same(row, m, m1, 1n+x, Me.words.high(Mf.len(row), m, x, seven, 1n+x, K.le.refl(1n+x)), ws)) : Mf.Words(Con{7, row}, m1, x)}
      +go = {Do.fun.run(Wk.Fun.pack(b), kk, ls, R.St(m, r, g), fs, z, fp, {==}, Inl{({==}, (x, (seven, (R.St(m1, r, g), (px, (Of.u32.imm(7, R.St(m, r, g), ls), (O.store(m, r, g, end, x, seven, pg, xe, x2),
        ([Nt.Wd.adr{Nat.add(Pe.Asks(), p)}], (Nt.Wd.num{0n}, (R.St(m1, r2, i), (Sw.plus.exp(p, Pe.Asks(), fa), (run, Inr{({==}, Pe.last.does(b, hs, gs, x, e, p, mid, k, m1, r2, i, end2, pg2, cap2, kk, fs, ft, fz, ff, fw, w7, eh, eg, few, ep, p2, pe, room, f8, k3))}))))))))))))}) : {Pp.Pack(b, 1n+kk, Nt.Wd.nil{}, 1n+x, e, p, mid, k, m, r, g, fs) == z : Nt.Res}}
      +n = {Fs.Mem.with(cs, m1, p) : T.Mem()}
      +kb = {Pd.put.keeps(y, fine, r0, new, old, fit, [seven], m, x, qx) : Ah.Keeps(m, new, old, m1, new, old)}
      Inr{(Nil{}, (i, (end2, (n, (p, ((%ex : {Pp.Pack(b, 1n+kk, Nt.Wd.nil{}, 1n+x, e, p, mid, k, m, r, g, fs) == Nt.Res.ret{Nt.Status.more(), R.St(Sb.Sent(_, m1, p), r2, i)} : Nt.Res}; go),
        ((%ex : {Nt.State.read(R.St(Sb.Sent(_, m1, p), r2, i)) == Some{cs} : Maybe<&2, Fs.Bytes()>}; %ex : {Nt.State.read(R.St(Sb.Sent(xs, m1, p), r2, i)) == Some{_} : Maybe<&2, Fs.Bytes()>}; Sb.read.sent(xs, m1, p, r2, i, end2, room, f8)),
          (live, (Unit{}, (((%Equal.sym(Nat, Nat.add(j, b0), p, eb) : Gc.Le(_, end2); K.le.trans(p, 1n+p, end2, L.le.up(1n, p), pe)), up2), (Equal.trans(T.Mem(), Hp.Mem.words(j, n, b0), Hp.Mem.words(j, m1, b0), Hp.Mem.words(j, m, b0), Me.put.low(Nt.Bytes.words(cs), j, m1, p, b0, L.le.eq(Nat.add(j, b0), p, eb)), Me.words.high(j, m, x, seven, b0, K.le.trans(1n+x, e, b0, xe1, eb0))),
            (Ah.keeps.trans(m, new, old, m1, new, old, n, new, old, kb, Pd.put.keeps(y, fine, r0, new, old, fit, Nt.Bytes.words(cs), m1, p, K.le.trans(Hp.Regs.free(y, r0), x, p, qx, xp))), Om.below.trans(Hp.Regs.free(y, r0), m, m1, n, Pd.put.below([seven], m, x, Hp.Regs.free(y, r0), qx), Pd.put.below(Nt.Bytes.words(cs), m1, p, Hp.Regs.free(y, r0), K.le.trans(Hp.Regs.free(y, r0), x, p, qx, xp)))))))))))))))}

# LEMMA: no call is left and the head starts at 1 + x, by how Rt.ensure ends
def last.with(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +b: Nat, +fs: R.Funs(), +nm: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(Wk.Code.block(b), nm, o), fs), +nf: Ns.Names.fine(nm), +us: List<&2, B.Func>, +b0: Nat, +new: Lv.Spots(), +old: Lv.Spots(), +r0: Gc.Regs, +fit: Gc.Regs.fit(y, r0, new, old),
  +fp: {Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.pack(b)}) == Some{Wk.Fun.pack(b)} : Maybe<&2, Nt.Fun>}, +fe: Sb.Has.ensure(y, fs), +ft: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.tell(Wk.Code.tell(b))}) == Some{Ms.Fun.tell(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>},
  +fz: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.size(Wk.Code.tell(b))}) == Some{Ms.Fun.size(Wk.Code.tell(b))} : Maybe<&2, Nt.Fun>}, +ff: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.fields(Wk.Code.tell(b))}) == Some{Ms.Fun.fields(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>}, +fw: Mf.Writes(Wk.Code.codec(b), fs),
  +kk: Nat, +k1: Gc.Le(2n+max, kk), +k2: Gc.Le(S.Steps(Pw.V(), nm), kk), +k3: Gc.Le(Nat.add(Pe.Fields(), 7n), kk), +ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, +k: Nat, +j: Nat, +x: Nat, +e: Nat, +p: Nat, +mid: Nat, +m: T.Mem(), +end: Nat, +g: Hp.Eng, +live0: Hp.Live(y, l, max, Hp.Regs.ended(r0, end), g, new, old),
  +ws: Mf.Words(Pi.Row(ns, es), m, 1n+x), +eh: {Nat.add(Mf.len(Mb.Notes.nums(ns)), 1n+x) == mid : Nat}, +eg: {Nat.add(Mf.len(Mb.Entries.nums(es)), mid) == e : Nat}, +qx: Gc.Le(Hp.Regs.free(y, r0), x), +eb0: Gc.Le(e, b0), +eb: {Nat.add(j, b0) == p : Nat}, +fes: Mb.Entries.fits(es),
  +few: Gc.Le(1n+Nat.add(Mf.len(Mb.Notes.nums(ns)), Mf.len(Mb.Entries.nums(es))), Pe.Fields()), +pr: Gc.Le(p, end), +up: Gc.Le(Gc.Regs.end(r0), end), grew: Grew(y, l, max, kk, Nat.add(Pe.Asks(), p), Nt.Wds.set(m, x, Fs.Wd.u32(7)), r0, end, g, new, old, fs)) ->
  Ps.Packs(y, l, max, Bn(nm, us), Nil{}, k, ns, es, j, b0, m, r0, new, old, Pp.Pack(b, 1n+kk, Nt.Wd.nil{}, 1n+x, e, p, mid, k, m, Hp.Regs.ended(r0, end), g, fs)):
  match grew:
    case Tuple{+i, Tuple{+end2, Tuple{+live, Tuple{+gr, +alt}}}}:
      last.alt(y, fine, l, max, b, fs, nm, o, linked, nf, us, b0, new, old, r0, fit, fp, fe, ft, fz, ff, fw, kk, k1, k2, k3, ns, es, k, j, x, e, p, mid, m, end, g, live0, ws, eh, eg, qx, eb0, eb, fes, few, pr, i, end2, K.le.trans(Gc.Regs.end(r0), end, end2, up, gr), live, alt)
