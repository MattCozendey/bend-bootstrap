# roles: one more call that is done
# =================================
#
# A step of Fun.pack: there is memory, the writer gives a block or none, and the note of the call is made. Then the induction over the calls.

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
import ./fits_spec.bend as Fi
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
import ./pack_run.bend as Pr

# What a step leaves
# ------------------

def Note1(o: Maybe<&2, Ps.Block>, t: U32, k: Nat) -> Ro.Note:
  match o:
    case Some{_}:
      Ro.Note.ready{t, U32.from_nat(k)}
    case None{}:
      Ro.Note.none{t}

def Es1(o: Maybe<&2, Ps.Block>, +k: Nat, es: List<&2, Ro.Entry>) -> List<&2, Ro.Entry>:
  match o:
    case Some{Ps.Block{+p, +bs}}:
      List.append(&2, Ro.Entry, es, [Ps.Entry(p, bs, k)])
    case None{}:
      es

def K1(o: Maybe<&2, Ps.Block>, k: Nat) -> Nat:
  match o:
    case Some{_}:
      1n+k
    case None{}:
      k

def J1(o: Maybe<&2, Ps.Block>, j: Nat) -> Nat:
  match o:
    case Some{Ps.Block{_, bs}}:
      Nat.add(Nt.Byte.words(By.len(bs)), j)
    case None{}:
      j

# the block of the value x is right after the j words from b0 on
def Made(o: Maybe<&2, Ps.Block>, +x: Fl.Val, +bn: B.Names, +j: Nat, +b0: Nat, +n: T.Mem()) -> Data:
  match o:
    case Some{Ps.Block{+p, +bs}}:
      Gc.And(Gc.And(By.words(bs, n, p), Gc.And({B.Body.is(bn, Nil{}, bs) == Some{B.Item.val{S.Val.sent(x)}} : Maybe<&2, B.Item>}, {Fi.Val.is_own(x) == True{} : Bool})), {Nat.add(j, b0) == p : Nat})
    case None{}:
      Unit

def Stepped(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +bn: B.Names, +b: Nat, +fs: R.Funs(), +b0: Nat, +new: Lv.Spots(), +old: Lv.Spots(), +r0: Gc.Regs, +kk: Nat, +t: U32, +x: Fl.Val, +rest: Ps.Calls(), +ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, +k: Nat, +j: Nat, +mid: Nat, +m: T.Mem(), +run: Nt.Res) -> Data:
  Gc.Alt(Gc.And({Hp.Lim.is_none(l) == True{} : Bool}, Hp.Ex(Nt.State, s => {run == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res})),
    Hp.Ex(Maybe<&2, Ps.Block>, o => Hp.Ex(Hp.Eng, i => Hp.Ex(Nat, end => Hp.Ex(T.Mem(), n => Hp.Ex(Nt.Wd, w => Hp.Ex(Nat, h => Hp.Ex(Nat, e => Hp.Ex(Nat, p =>
      Gc.And({run == Pp.Pack(b, Nat.add(Pi.Cost(rest, 1n), 1n+kk), w, h, e, p, mid, K1(o, k), n, Hp.Regs.ended(r0, end), i, fs) : Nt.Res}, Gc.And(Pi.Inv(y, l, max, b0, new, old, r0, rest, Con{Note1(o, t, k), ns}, Es1(o, k, es), K1(o, k), J1(o, j), h, e, p, mid, w, n, end, i),
        Gc.And(Made(o, x, bn, j, b0, n), Gc.And(Ps.Kept(j, b0, m, n), Ps.Stays(Hp.Regs.free(y, r0), m, new, old, n))))))))))))))

# The writer
# ----------

def whole.fits(+bs: Fs.Bytes(), +le: Gc.Le(Nt.Byte.words(By.len(bs)), Pw.V()), h: Sr.Whole(bs)) -> {Nt.Nat.fits(By.len(bs)) == True{} : Bool}:
  (+c, +e8) = h
  Sp.fits.few(By.len(bs), Om.Eight(Pw.V()), K.le.trans(By.len(bs), Om.Eight(c), Om.Eight(Pw.V()), Om.eights.len(bs, c, e8), Om.eight.le(c, Pw.V(), (%Sr.eights.words(bs, c, e8) : Gc.Le(_, Pw.V()); le))), ({==}, {==}))

def steps.le(+a: Nat, +b: Nat, +c: Nat, +h: Gc.Le(a, b)) -> Gc.Le(Nat.add(Nat.mul(5n, a), Nat.add(4n, c)), Nat.add(Nat.mul(5n, b), Nat.add(4n, c))):
  L.lin([a, b, c], L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}, L.P{L.C{4n}, L.V{2n}}}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}}, L.P{L.C{4n}, L.V{2n}}},
    [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}], (h, (h, (h, (h, (h, Unit{}))))), {==})

def step.ready(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +bn: B.Names, +b: Nat, +fs: R.Funs(), +b0: Nat, +new: Lv.Spots(), +old: Lv.Spots(), +r0: Gc.Regs, +kk: Nat, +t: U32, +x: Fl.Val, +rest: Ps.Calls(), +ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, +k: Nat, +j: Nat, +mid: Nat, +m: T.Mem(), +run: Nt.Res,
  +i: Hp.Eng, +end: Nat, +n: T.Mem(), +w: Nt.Wd, +h: Nat, +e: Nat, +p: Nat, +bs: Fs.Bytes(), +er: {run == Pp.Pack(b, Nat.add(Pi.Cost(rest, 1n), 1n+kk), w, h, 5n+e, Nat.add(Nt.Byte.words(By.len(bs)), p), mid, 1n+k, n, Hp.Regs.ended(r0, end), i, fs) : Nt.Res},
  +ibs: Gc.And({B.Body.is(bn, Nil{}, bs) == Some{B.Item.val{S.Val.sent(x)}} : Maybe<&2, B.Item>}, {Fi.Val.is_own(x) == True{} : Bool}), +eb: {Nat.add(j, b0) == p : Nat},
  nx: Gc.And(Pi.Inv(y, l, max, b0, new, old, r0, rest, Con{Ro.Note.ready{t, U32.from_nat(k)}, ns}, List.append(&2, Ro.Entry, es, [Ps.Entry(p, bs, k)]), 1n+k, Nat.add(Nt.Byte.words(By.len(bs)), j), h, 5n+e, Nat.add(Nt.Byte.words(By.len(bs)), p), mid, w, n, end, i),
    Gc.And(Gc.And(Ps.Kept(j, b0, m, n), Ps.Stays(Hp.Regs.free(y, r0), m, new, old, n)), By.words(bs, n, p)))) -> Stepped(y, l, max, bn, b, fs, b0, new, old, r0, kk, t, x, rest, ns, es, k, j, mid, m, run):
  match nx:
    case Tuple{inv, Tuple{two, wd}}:
      Inr{(Some{Ps.Block{p, bs}}, (i, (end, (n, (w, (h, (5n+e, (Nat.add(Nt.Byte.words(By.len(bs)), p), (er, (inv, (((wd, ibs), eb), two)))))))))))}

# LEMMA: a call by what the writer gave. The head starts at 3 + h, and the frame of the call is at a
def step.wrote(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +b: Nat, +fs: R.Funs(), +nm: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(Wk.Code.block(b), nm, o), fs), +nf: Ns.Names.fine(nm), +us: List<&2, B.Func>, +b0: Nat, +new: Lv.Spots(), +old: Lv.Spots(), +r0: Gc.Regs, +fit: Gc.Regs.fit(y, r0, new, old),
  +fp: {Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.pack(b)}) == Some{Wk.Fun.pack(b)} : Maybe<&2, Nt.Fun>}, +fe: Sb.Has.ensure(y, fs), +ft: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.tell(Wk.Code.tell(b))}) == Some{Ms.Fun.tell(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>},
  +fz: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.size(Wk.Code.tell(b))}) == Some{Ms.Fun.size(Wk.Code.tell(b))} : Maybe<&2, Nt.Fun>}, +ff: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.fields(Wk.Code.tell(b))}) == Some{Ms.Fun.fields(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>}, +fw: Mf.Writes(Wk.Code.codec(b), fs),
  +kk: Nat, +k1: Gc.Le(2n+max, kk), +k2: Gc.Le(S.Steps(Pw.V(), nm), kk), +k3: Gc.Le(Nat.add(Pe.Fields(), 7n), kk), +t: U32, +x: Fl.Val, +pw: Nat, +rest: Ps.Calls(), +ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, +k: Nat, +j: Nat, +h: Nat, +e: Nat, +p: Nat, +mid: Nat, +m: T.Mem(), +end: Nat, +g: Hp.Eng, +a: Nat, +u: Bool, +live0: Hp.Live(y, l, max, Hp.Regs.ended(r0, end), g, new, old),
  +ws: Mf.Words(Pi.Row(ns, es), m, 3n+h), +eh: {Nat.add(Mf.len(Mb.Notes.nums(ns)), 3n+h) == mid : Nat}, +eg: {Nat.add(Mf.len(Mb.Entries.nums(es)), mid) == e : Nat}, +hh: Gc.Le(Nat.add(4n+Pi.Cost(rest, 3n), Hp.Regs.free(y, r0)), 3n+h), +he: Gc.Le(Nat.add(5n+Pi.Cost(rest, 5n), e), b0), +eb: {Nat.add(j, b0) == p : Nat}, +fes: Mb.Entries.fits(es),
  +hc: Gc.Le(Nat.add(8n+Pi.Cost(rest, 8n), 1n+Nat.add(Mf.len(Mb.Notes.nums(ns)), Mf.len(Mb.Entries.nums(es)))), Pe.Fields()), +hk: Gc.Le(Nat.add(1n+Pi.Cost(rest, 1n), k), 64n), +pr: Gc.Le(p, end), +sp: Sb.Space(y, l, max, Nat.add(Nat.add(Pw.V(), Pi.Cost(rest, Pw.V())), Nat.add(Pw.Want(), p))),
  +la: Gc.Le(5n+a, Hp.Regs.free(y, r0)), +et: {Nt.Mem.get(m, 2n+a) == Fs.Wd.u32(t) : Nt.Wd}, +good: {Re.Val.is_good(x, Re.Place.value{}) == True{} : Bool}, +hold: Ah.Holds(Re.Tree.of(x), m, new, old, Nt.Mem.get(m, 3n+a)), +worth: Ps.Worth(Nt.Mem.get(m, 4n+a), pw), +dn: Ps.Done(rest, m, new, old, Hp.Regs.free(y, r0), Nt.Mem.get(m, 1n+a)),
  +qh: Gc.Le(Hp.Regs.free(y, r0), h), +h3: Gc.Le(3n+h, e), +e5: Gc.Le(5n+e, b0), +bp: Gc.Le(b0, p), +ep: Gc.Le(e, p), +qp: Gc.Le(Hp.Regs.free(y, r0), p), +two: Gc.Le(2n, p), +i: Hp.Eng, +end2: Nat, +up2: Gc.Le(Gc.Regs.end(r0), end2), +live: Hp.Live(y, l, max, Hp.Regs.ended(r0, end2), i, new, old), +want: Gc.Le(Nat.add(Pw.Want(), p), end2), +run: Nt.Res,
  go: @+v: Nt.Wd -> @+mb: T.Mem() -> @+z: Nt.Res -> {Pw.Writer(Wk.Code.block(b), Nat.add(Pi.Cost(rest, 1n), 1n+kk), p, Pw.Most(pw), Pw.Mem(m, p, Nt.Mem.get(m, 3n+a)), Hp.Regs.ended(r0, end2), i, fs) == Nt.Res.ret{v, R.St(mb, Hp.Regs.ended(r0, end2), i)} : Nt.Res} -> Do.Does(Pp.After(b), Nat.add(Pi.Cost(rest, 1n), 1n+kk), Pp.Locs(a, u, 3n+h, e, p, mid, k, v), R.St(mb, Hp.Regs.ended(r0, end2), i), fs, z) -> {run == z : Nt.Res},
  +k0: Ah.Keeps(m, new, old, Pw.Mem(m, p, Nt.Mem.get(m, 3n+a)), new, old), own: Pw.Owned(x, Pw.Writer(Wk.Code.block(b), Nat.add(Pi.Cost(rest, 1n), 1n+kk), p, Pw.Most(pw), Pw.Mem(m, p, Nt.Mem.get(m, 3n+a)), Hp.Regs.ended(r0, end2), i, fs)), o: S.Wrote(Some{B.Item.val{S.Val.sent(x)}}, Pr.Bn(nm, us), Nil{}, Pw.Mem(m, p, Nt.Mem.get(m, 3n+a)), new, old, Hp.Regs.ended(r0, end2), i, p, 1n+Pw.Most(pw), Pw.Writer(Wk.Code.block(b), Nat.add(Pi.Cost(rest, 1n), 1n+kk), p, Pw.Most(pw), Pw.Mem(m, p, Nt.Mem.get(m, 3n+a)), Hp.Regs.ended(r0, end2), i, fs))) ->
  Stepped(y, l, max, Pr.Bn(nm, us), b, fs, b0, new, old, r0, kk, t, x, rest, ns, es, k, j, mid, m, run):
  match own o:
    case _ Tuple{+mb, Tuple{Tuple{+sb0, +kb0}, Inl{+er}}}:
      +q = {Nat.add(Pi.Cost(rest, 1n), 1n+kk) : Nat}
      +q0 = Hp.Regs.free(y, r0)
      +r2 = Hp.Regs.ended(r0, end2)
      +v3 = Nt.Mem.get(m, 3n+a)
      +m2 = Pw.Mem(m, p, v3)
      +w = Nt.Mem.get(mb, 1n+a)
      +pg2 = Pr.pages.of(y, l, max, r0, end2, i, new, old, live)
      +cap2 = {En.cap.of(i, end2, Gr.live.engine(y, l, max, r2, i, new, old, live), pg2) : Ft.Cap(Gc.Pages.most(), end2)}
      +sb = {Om.below.trans(p, m, m2, mb, Ot.two.below(m, Pw.At(p), v3, Nt.Wd.num{0n}, p, L.le.up(Pw.V(), p)), sb0) : S.Same.below(p, m, mb)}
      +kb = {Ah.keeps.trans(m, new, old, m2, new, old, mb, new, old, k0, kb0) : Ah.Keeps(m, new, old, mb, new, old)}
      +ap = {K.le.trans(5n+a, q0, p, la, qp) : Gc.Le(5n+a, p)}
      +ah = {K.le.trans(5n+a, q0, h, la, qh) : Gc.Le(5n+a, h)}
      +pr2 = {K.le.trans(p, Nat.add(Pw.Want(), p), end2, L.le.up(Pw.Want(), p), want) : Gc.Le(p, end2)}
      +ht = {Equal.trans(Nt.Wd, Nt.Mem.get(mb, 2n+a), Nt.Mem.get(m, 2n+a), Fs.Wd.u32(t), Ot.below.get(p, m, mb, 2n+a, K.le.trans(3n+a, 5n+a, p, L.le.up(2n, 3n+a), ap), sb), et) : {Nt.Mem.get(mb, 2n+a) == Fs.Wd.u32(t) : Nt.Wd}}
      +dn2 = {(%Equal.sym(Nt.Wd, w, Nt.Mem.get(m, 1n+a), Ot.below.get(p, m, mb, 1n+a, K.le.trans(2n+a, 5n+a, p, L.le.up(3n, 2n+a), ap), sb)) : Ps.Done(rest, m, new, old, q0, _); dn) : Ps.Done(rest, m, new, old, q0, w)}
      +nx = {Pi.none.next(y, fine, l, max, b0, new, old, r0, fit, t, rest, ns, es, k, j, h, e, p, mid, w, m, mb, end2, i, live, sb, kb, ws, eh, eg, hh, he, eb, fes, hc, hk, up2, pr2, sp, dn2) :
        Gc.And(Pi.Inv(y, l, max, b0, new, old, r0, rest, Con{Ro.Note.none{t}, ns}, es, k, j, 1n+h, e, p, mid, w, Pp.None.mem(mb, 1n+h, t), end2, i), Gc.And(Ps.Kept(j, b0, m, Pp.None.mem(mb, 1n+h, t)), Ps.Stays(Hp.Regs.free(y, r0), m, new, old, Pp.None.mem(mb, 1n+h, t))))}
      Inr{(None{}, (i, (end2, (Pp.None.mem(mb, 1n+h, t), (w, (1n+h, (e, (p, (go(Nt.Wd.none{}, mb, Pp.Pack(b, q, w, 1n+h, e, p, mid, k, Pp.None.mem(mb, 1n+h, t), r2, i, fs), er, Pp.none.does(b, t, a, u, h, e, p, mid, k, mb, r2, i, end2, pg2, cap2, ah, K.le.trans(3n+h, e, end2, h3, K.le.trans(e, p, end2, ep, pr2)), ht, q, fs)),
        (L.fst(Pi.Inv(y, l, max, b0, new, old, r0, rest, Con{Ro.Note.none{t}, ns}, es, k, j, 1n+h, e, p, mid, w, Pp.None.mem(mb, 1n+h, t), end2, i), Gc.And(Ps.Kept(j, b0, m, Pp.None.mem(mb, 1n+h, t)), Ps.Stays(Hp.Regs.free(y, r0), m, new, old, Pp.None.mem(mb, 1n+h, t))), nx),
          (Unit{}, L.snd(Pi.Inv(y, l, max, b0, new, old, r0, rest, Con{Ro.Note.none{t}, ns}, es, k, j, 1n+h, e, p, mid, w, Pp.None.mem(mb, 1n+h, t), end2, i), Gc.And(Ps.Kept(j, b0, m, Pp.None.mem(mb, 1n+h, t)), Ps.Stays(Hp.Regs.free(y, r0), m, new, old, Pp.None.mem(mb, 1n+h, t))), nx))))))))))))}
    case +own Tuple{+mb, Tuple{Tuple{+sb0, +kb0}, Inr{Tuple{+bs, Tuple{+er, Tuple{+wd, Tuple{+wl, +ibs}}}}}}}:
      +q = {Nat.add(Pi.Cost(rest, 1n), 1n+kk) : Nat}
      +q0 = Hp.Regs.free(y, r0)
      +r2 = Hp.Regs.ended(r0, end2)
      +v3 = Nt.Mem.get(m, 3n+a)
      +m2 = Pw.Mem(m, p, v3)
      +w = Nt.Mem.get(mb, 1n+a)
      +pg2 = Pr.pages.of(y, l, max, r0, end2, i, new, old, live)
      +cap2 = {En.cap.of(i, end2, Gr.live.engine(y, l, max, r2, i, new, old, live), pg2) : Ft.Cap(Gc.Pages.most(), end2)}
      +sb = {Om.below.trans(p, m, m2, mb, Ot.two.below(m, Pw.At(p), v3, Nt.Wd.num{0n}, p, L.le.up(Pw.V(), p)), sb0) : S.Same.below(p, m, mb)}
      +kb = {Ah.keeps.trans(m, new, old, m2, new, old, mb, new, old, k0, kb0) : Ah.Keeps(m, new, old, mb, new, old)}
      +ap = {K.le.trans(5n+a, q0, p, la, qp) : Gc.Le(5n+a, p)}
      +ah = {K.le.trans(5n+a, q0, h, la, qh) : Gc.Le(5n+a, h)}
      +pr2 = {K.le.trans(p, Nat.add(Pw.Want(), p), end2, L.le.up(Pw.Want(), p), want) : Gc.Le(p, end2)}
      +ht = {Equal.trans(Nt.Wd, Nt.Mem.get(mb, 2n+a), Nt.Mem.get(m, 2n+a), Fs.Wd.u32(t), Ot.below.get(p, m, mb, 2n+a, K.le.trans(3n+a, 5n+a, p, L.le.up(2n, 3n+a), ap), sb), et) : {Nt.Mem.get(mb, 2n+a) == Fs.Wd.u32(t) : Nt.Wd}}
      +dn2 = {(%Equal.sym(Nt.Wd, w, Nt.Mem.get(m, 1n+a), Ot.below.get(p, m, mb, 1n+a, K.le.trans(2n+a, 5n+a, p, L.le.up(3n, 2n+a), ap), sb)) : Ps.Done(rest, m, new, old, q0, _); dn) : Ps.Done(rest, m, new, old, q0, w)}
      +c = Nt.Byte.words(By.len(bs))
      +hkw = {L.snd({Nt.Mem.get(m, 4n+a) == Fs.Wd.u32(U32.from_nat(pw)) : Nt.Wd}, Gc.Le(pw, Wk.Value.words()), worth) : Gc.Le(pw, Wk.Value.words())}
      +cv = {K.le.trans(c, 1n+Pw.Most(pw), Pw.V(), wl, hkw) : Gc.Le(c, Pw.V())}
      +fl = {whole.fits(bs, cv, Sr.block.whole(bs, Pr.Bn(nm, us), Nil{}, B.Item.val{S.Val.sent(x)}, ibs)) : {Nt.Nat.fits(By.len(bs)) == True{} : Bool}}
      +pc = {K.le.trans(1n+Nat.add(c, p), 1n+Nat.add(Pw.V(), p), end2, L.le.right(c, Pw.V(), p, cv), Pw.in.want(1n+Pw.V(), p, end2, want, {==})) : Gc.Le(1n+Nat.add(c, p), end2)}
      +f8 = {Sa.eight.fits(p, Ft.eight(p, end2, cap2, K.le.trans(1n+p, 1n+Nat.add(c, p), end2, L.le.up(c, p), pc))) : {Nt.Nat.fits(Nat.mul(8n, p)) == True{} : Bool}}
      +k64 = {K.le.trans(k, 1n+Nat.add(Pi.Cost(rest, 1n), k), 64n, L.le.up(1n+Pi.Cost(rest, 1n), k), hk) : Gc.Le(k, 64n)}
      +n = Pp.Ready.mem(mb, h, e, t, p, By.len(bs), k)
      step.ready(y, l, max, Pr.Bn(nm, us), b, fs, b0, new, old, r0, kk, t, x, rest, ns, es, k, j, mid, m, run, i, end2, n, w, h, e, p, bs,
        go(Nt.Wd.num{By.len(bs)}, mb, Pp.Pack(b, q, w, h, 5n+e, Nat.add(c, p), mid, 1n+k, n, r2, i, fs), er, Pp.ready.does(b, t, a, u, h, e, p, mid, k, By.len(bs), mb, r2, i, end2, pg2, cap2, ah, h3, K.le.trans(5n+e, b0, end2, e5, K.le.trans(b0, p, end2, bp, pr2)), pc, ht, fl,
          Sp.fits.few(1n+k, 65n, k64, ({==}, {==})), Sp.fits.few(k, 64n, k64, ({==}, {==})), q, fs)), (ibs, Pw.owned.yes(x, Pw.Writer(Wk.Code.block(b), Nat.add(Pi.Cost(rest, 1n), 1n+kk), p, Pw.Most(pw), Pw.Mem(m, p, Nt.Mem.get(m, 3n+a)), Hp.Regs.ended(r0, end2), i, fs), By.len(bs), R.St(mb, Hp.Regs.ended(r0, end2), i), er, own)), eb,
        Pi.ready.next(y, fine, l, max, b0, new, old, r0, fit, t, rest, ns, es, k, j, h, e, p, mid, w, m, mb, end2, i, live, sb, kb, ws, eh, eg, hh, he, eb, fes, hc, hk, sp, dn2, bs, c, {==}, cv, up2, K.le.trans(Nat.add(c, p), 1n+Nat.add(c, p), end2, L.le.up(1n, Nat.add(c, p)), pc), f8, fl, wd))

# There is memory, or not
# -----------------------

def step.alt(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +b: Nat, +fs: R.Funs(), +nm: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(Wk.Code.block(b), nm, o), fs), +nf: Ns.Names.fine(nm), +us: List<&2, B.Func>, +b0: Nat, +new: Lv.Spots(), +old: Lv.Spots(), +r0: Gc.Regs, +fit: Gc.Regs.fit(y, r0, new, old),
  +fp: {Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.pack(b)}) == Some{Wk.Fun.pack(b)} : Maybe<&2, Nt.Fun>}, +fe: Sb.Has.ensure(y, fs), +ft: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.tell(Wk.Code.tell(b))}) == Some{Ms.Fun.tell(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>},
  +fz: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.size(Wk.Code.tell(b))}) == Some{Ms.Fun.size(Wk.Code.tell(b))} : Maybe<&2, Nt.Fun>}, +ff: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.fields(Wk.Code.tell(b))}) == Some{Ms.Fun.fields(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>}, +fw: Mf.Writes(Wk.Code.codec(b), fs),
  +kk: Nat, +k1: Gc.Le(2n+max, kk), +k2: Gc.Le(S.Steps(Pw.V(), nm), kk), +k3: Gc.Le(Nat.add(Pe.Fields(), 7n), kk), +t: U32, +x: Fl.Val, +pw: Nat, +rest: Ps.Calls(), +ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, +k: Nat, +j: Nat, +h: Nat, +e: Nat, +p: Nat, +mid: Nat, +m: T.Mem(), +end: Nat, +g: Hp.Eng, +a: Nat, +u: Bool, +live0: Hp.Live(y, l, max, Hp.Regs.ended(r0, end), g, new, old),
  +ws: Mf.Words(Pi.Row(ns, es), m, 3n+h), +eh: {Nat.add(Mf.len(Mb.Notes.nums(ns)), 3n+h) == mid : Nat}, +eg: {Nat.add(Mf.len(Mb.Entries.nums(es)), mid) == e : Nat}, +hh: Gc.Le(Nat.add(4n+Pi.Cost(rest, 3n), Hp.Regs.free(y, r0)), 3n+h), +he: Gc.Le(Nat.add(5n+Pi.Cost(rest, 5n), e), b0), +eb: {Nat.add(j, b0) == p : Nat}, +fes: Mb.Entries.fits(es),
  +hc: Gc.Le(Nat.add(8n+Pi.Cost(rest, 8n), 1n+Nat.add(Mf.len(Mb.Notes.nums(ns)), Mf.len(Mb.Entries.nums(es)))), Pe.Fields()), +hk: Gc.Le(Nat.add(1n+Pi.Cost(rest, 1n), k), 64n), +pr: Gc.Le(p, end), +sp: Sb.Space(y, l, max, Nat.add(Nat.add(Pw.V(), Pi.Cost(rest, Pw.V())), Nat.add(Pw.Want(), p))),
  +la: Gc.Le(5n+a, Hp.Regs.free(y, r0)), +et: {Nt.Mem.get(m, 2n+a) == Fs.Wd.u32(t) : Nt.Wd}, +good: {Re.Val.is_good(x, Re.Place.value{}) == True{} : Bool}, +hold: Ah.Holds(Re.Tree.of(x), m, new, old, Nt.Mem.get(m, 3n+a)), +worth: Ps.Worth(Nt.Mem.get(m, 4n+a), pw), +dn: Ps.Done(rest, m, new, old, Hp.Regs.free(y, r0), Nt.Mem.get(m, 1n+a)),
  +qh: Gc.Le(Hp.Regs.free(y, r0), h), +h3: Gc.Le(3n+h, e), +e5: Gc.Le(5n+e, b0), +bp: Gc.Le(b0, p), +ep: Gc.Le(e, p), +qp: Gc.Le(Hp.Regs.free(y, r0), p), +two: Gc.Le(2n, p), +i: Hp.Eng, +end2: Nat, +up2: Gc.Le(Gc.Regs.end(r0), end2), +live: Hp.Live(y, l, max, Hp.Regs.ended(r0, end2), i, new, old),
  alt: Gc.Alt(Gc.And(Gc.Le(Nat.add(Pw.Want(), p), end2), {En.Ensure(Nat.add(Pi.Cost(rest, 1n), 1n+kk), Nat.add(Pw.Want(), p), m, Hp.Regs.ended(r0, end), g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, R.St(m, Hp.Regs.ended(r0, end2), i)} : Nt.Res}),
      Gc.And({Hp.Lim.is_none(l) == True{} : Bool}, {En.Ensure(Nat.add(Pi.Cost(rest, 1n), 1n+kk), Nat.add(Pw.Want(), p), m, Hp.Regs.ended(r0, end), g, fs) == Nt.Res.ret{Nt.Wd.none{}, R.St(m, Hp.Regs.ended(r0, end2), i)} : Nt.Res}))) ->
  Stepped(y, l, max, Pr.Bn(nm, us), b, fs, b0, new, old, r0, kk, t, x, rest, ns, es, k, j, mid, m, Pp.Pack(b, 1n+Nat.add(Pi.Cost(rest, 1n), 1n+kk), Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, 3n+h, e, p, mid, k, m, Hp.Regs.ended(r0, end), g, fs)):
  match alt:
    case Inr{Tuple{+no, +er}}:
      +q = {Nat.add(Pi.Cost(rest, 1n), 1n+kk) : Nat}
      +r = Hp.Regs.ended(r0, end)
      +r2 = Hp.Regs.ended(r0, end2)
      +fa = {Pr.near.fits(y, l, max, r0, end, g, new, old, live0, Pw.Want(), ({==}, {==}), p, pr) : {Nt.Nat.fits(Nat.add(Pw.Want(), p)) == True{} : Bool}}
      Inl{(no, (R.St(m, r2, i), Do.fun.run(Wk.Fun.pack(b), q, Pp.Args(Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, 3n+h, e, p, mid, k), R.St(m, r, g), fs, Nt.Res.ret{Nt.Status.memory(), R.St(m, r2, i)}, fp, {==},
        Inr{({==}, ([Nt.Wd.adr{Nat.add(Pw.Want(), p)}], (Nt.Wd.none{}, (R.St(m, r2, i), (Sw.plus.exp(p, Pw.Want(), fa), (er, Inl{({==}, (Nt.Status.memory(), ({==}, {==})))}))))))})))}
    case Inl{Tuple{+want, +er}}:
      +q = {Nat.add(Pi.Cost(rest, 1n), 1n+kk) : Nat}
      +r = Hp.Regs.ended(r0, end)
      +r2 = Hp.Regs.ended(r0, end2)
      +q0 = Hp.Regs.free(y, r0)
      +v3 = Nt.Mem.get(m, 3n+a)
      +fa = {Pr.near.fits(y, l, max, r0, end, g, new, old, live0, Pw.Want(), ({==}, {==}), p, pr) : {Nt.Nat.fits(Nat.add(Pw.Want(), p)) == True{} : Bool}}
      +pg2 = Pr.pages.of(y, l, max, r0, end2, i, new, old, live)
      +cap2 = {En.cap.of(i, end2, Gr.live.engine(y, l, max, r2, i, new, old, live), pg2) : Ft.Cap(Gc.Pages.most(), end2)}
      +kq = {K.le.trans(kk, 1n+kk, q, L.le.up(1n, kk), L.le.up(Pi.Cost(rest, 1n), 1n+kk)) : Gc.Le(kk, q)}
      +hkw = {L.snd({Nt.Mem.get(m, 4n+a) == Fs.Wd.u32(U32.from_nat(pw)) : Nt.Wd}, Gc.Le(pw, Wk.Value.words()), worth) : Gc.Le(pw, Wk.Value.words())}
      +wr = {Pw.value.wrote(y, fine, l, max, Wk.Code.block(b), fs, nm, o, linked, nf, us, x, v3, good, m, r0, r2, i, end2, En.ended.end(r0, end2), new, old, live, fit, p, qp, hold, Pw.Most(pw), hkw, want, q,
          K.le.trans(S.Steps(1n+Pw.Most(pw), nm), S.Steps(Pw.V(), nm), q, steps.le(1n+Pw.Most(pw), Pw.V(), Ns.Names.count(nm), hkw), K.le.trans(S.Steps(Pw.V(), nm), kk, q, k2, kq))) :
        Gc.And(S.Wrote(Some{B.Item.val{S.Val.sent(x)}}, Pr.Bn(nm, us), Nil{}, Pw.Mem(m, p, v3), new, old, r2, i, p, 1n+Pw.Most(pw), Pw.Writer(Wk.Code.block(b), Nat.add(Pi.Cost(rest, 1n), 1n+kk), p, Pw.Most(pw), Pw.Mem(m, p, Nt.Mem.get(m, 3n+a)), Hp.Regs.ended(r0, end2), i, fs)), Ah.Keeps(m, new, old, Pw.Mem(m, p, v3), new, old))}
      step.wrote(y, fine, l, max, b, fs, nm, o, linked, nf, us, b0, new, old, r0, fit, fp, fe, ft, fz, ff, fw, kk, k1, k2, k3, t, x, pw, rest, ns, es, k, j, h, e, p, mid, m, end, g, a, u, live0, ws, eh, eg, hh, he, eb, fes, hc, hk, pr, sp, la, et, good, hold, worth, dn, qh, h3, e5, bp, ep, qp, two, i, end2, up2, live, want, Pp.Pack(b, 1n+Nat.add(Pi.Cost(rest, 1n), 1n+kk), Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, 3n+h, e, p, mid, k, m, Hp.Regs.ended(r0, end), g, fs),
        +v => +mb => +z => ew => next => Do.fun.run(Wk.Fun.pack(b), q, Pp.Args(Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, 3n+h, e, p, mid, k), R.St(m, r, g), fs, z, fp, {==},
          Inr{({==}, ([Nt.Wd.adr{Nat.add(Pw.Want(), p)}], (Nt.Wd.num{0n}, (R.St(m, r2, i), (Sw.plus.exp(p, Pw.Want(), fa), (er,
            Inr{({==}, Pw.most.does(Wk.Code.block(b), Pp.After(b), a, u, 3n+h, e, p, mid, k, pw, m, r2, i, end2, pg2, cap2, K.le.trans(5n+a, q0, p, la, qp), two, want, worth, q, fs, z, v, mb, ew, next))}))))))}),
        L.snd(S.Wrote(Some{B.Item.val{S.Val.sent(x)}}, Pr.Bn(nm, us), Nil{}, Pw.Mem(m, p, v3), new, old, r2, i, p, 1n+Pw.Most(pw), Pw.Writer(Wk.Code.block(b), Nat.add(Pi.Cost(rest, 1n), 1n+kk), p, Pw.Most(pw), Pw.Mem(m, p, Nt.Mem.get(m, 3n+a)), Hp.Regs.ended(r0, end2), i, fs)), Ah.Keeps(m, new, old, Pw.Mem(m, p, v3), new, old), wr),
        Pw.value.own(y, fine, l, max, Wk.Code.block(b), fs, nm, o, linked, nf, us, x, v3, good, m, r0, r2, i, end2, En.ended.end(r0, end2), new, old, live, fit, p, qp, hold, Pw.Most(pw), hkw, want, q, K.le.trans(S.Steps(1n+Pw.Most(pw), nm), S.Steps(Pw.V(), nm), q, steps.le(1n+Pw.Most(pw), Pw.V(), Ns.Names.count(nm), hkw), K.le.trans(S.Steps(Pw.V(), nm), kk, q, k2, kq))),
        L.fst(S.Wrote(Some{B.Item.val{S.Val.sent(x)}}, Pr.Bn(nm, us), Nil{}, Pw.Mem(m, p, v3), new, old, r2, i, p, 1n+Pw.Most(pw), Pw.Writer(Wk.Code.block(b), Nat.add(Pi.Cost(rest, 1n), 1n+kk), p, Pw.Most(pw), Pw.Mem(m, p, Nt.Mem.get(m, 3n+a)), Hp.Regs.ended(r0, end2), i, fs)), Ah.Keeps(m, new, old, Pw.Mem(m, p, v3), new, old), wr))
