# roles: all calls that are done
# ==============================
#
# The induction over the calls: Fun.pack ends the step, and the message has a note for each call.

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
import ./pack_run.bend as Pr
import ./pack_loop.bend as Pl

# Blocks that stay
# ----------------

def head.eq(-v: Nt.Wd, -w: Nt.Wd, -vs: T.Mem(), -ws: T.Mem(), h: {Con{v, vs} == Con{w, ws} : T.Mem()}) -> {v == w : Nt.Wd}:
  Equal.cong(T.Mem(), Nt.Wd, xs => Nt.Mem.get(xs, 0n), Con{v, vs}, Con{w, ws}, h)

def cut.join(+j: Nat, +c: Nat, +b: Nat, +m: T.Mem(), +n: T.Mem(), +e: {Nt.Mem.get(n, b) == Nt.Mem.get(m, b) : Nt.Wd}, h: Gc.And(Ps.Kept(j, 1n+b, m, n), Ps.Kept(c, Nat.add(j, 1n+b), m, n))) -> Gc.And(Ps.Kept(1n+j, b, m, n), Ps.Kept(c, 1n+Nat.add(j, b), m, n)):
  (one, two) = h
  (Me.words.eq(Nt.Mem.get(n, b), Nt.Mem.get(m, b), Hp.Mem.words(j, n, 1n+b), Hp.Mem.words(j, m, 1n+b), e, one), (%K.add.succ(j, b) : Ps.Kept(c, _, m, n); two))

# words that stay, as two rows
def kept.cut(j: Nat, +c: Nat, +b: Nat, +m: T.Mem(), +n: T.Mem(), h: Ps.Kept(Nat.add(j, c), b, m, n)) -> Gc.And(Ps.Kept(j, b, m, n), Ps.Kept(c, Nat.add(j, b), m, n)):
  match j h:
    case 0n h:
      ({==}, h)
    case 1n+(+i) +h:
      +k = {Nat.add(i, c) : Nat}
      cut.join(i, c, b, m, n, head.eq(Nt.Mem.get(n, b), Nt.Mem.get(m, b), Hp.Mem.words(k, n, 1n+b), Hp.Mem.words(k, m, 1n+b), h), kept.cut(i, c, 1n+b, m, n, Sr.tail.eq(Nt.Mem.get(n, b), Nt.Mem.get(m, b), Hp.Mem.words(k, n, 1n+b), Hp.Mem.words(k, m, 1n+b), h)))

def kept.trans(+j: Nat, +b: Nat, +m: T.Mem(), +n: T.Mem(), +o: T.Mem(), +h: Ps.Kept(j, b, m, n), +g: Ps.Kept(j, b, n, o)) -> Ps.Kept(j, b, m, o):
  Equal.trans(T.Mem(), Hp.Mem.words(j, o, b), Hp.Mem.words(j, n, b), Hp.Mem.words(j, m, b), g, h)

# One more call
# -------------

def packs.some(+j: Nat, +c: Nat, +b0: Nat, +m: T.Mem(), +n: T.Mem(), +z: T.Mem(), +kept: Ps.Kept(j, b0, m, n), h: Gc.And(Ps.Kept(j, b0, n, z), Ps.Kept(c, Nat.add(j, b0), n, z))) -> Gc.And(Ps.Kept(j, b0, m, z), Ps.Kept(c, Nat.add(j, b0), n, z)):
  (one, two) = h
  (kept.trans(j, b0, m, n, z, kept, one), two)

# LEMMA: the message for the calls after this one is the one for all of them
def packs.more(o: Maybe<&2, Ps.Block>, +y: Rt.Layout, +l: Gc.Lim, +max: Nat, +bn: B.Names, +t: U32, +x: Fl.Val, +pw: Nat, +rest: Ps.Calls(), +k: Nat, +ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, +j: Nat, +b0: Nat, +m: T.Mem(), +n: T.Mem(), +r0: Gc.Regs, +new: Lv.Spots(), +old: Lv.Spots(), +run: Nt.Res, +run2: Nt.Res,
  +b1: Gc.Le(1n, b0), +er: {run == run2 : Nt.Res}, made: Pl.Made(o, x, bn, j, b0, n), +kept: Ps.Kept(j, b0, m, n), +keeps: Ps.Stays(Hp.Regs.free(y, r0), m, new, old, n), h: Ps.Packs(y, l, max, bn, rest, Pl.K1(o, k), Con{Pl.Note1(o, t, k), ns}, Pl.Es1(o, k, es), Pl.J1(o, j), b0, n, r0, new, old, run2)) ->
  Ps.Packs(y, l, max, bn, Con{Ps.Call{t, x, pw}, rest}, k, ns, es, j, b0, m, r0, new, old, run):
  match o made h:
    case None{} _ Inl{Tuple{+no, Tuple{+s, +e}}}:
      Inl{(no, (s, Equal.trans(Nt.Res, run, run2, Nt.Res.ret{Nt.Status.memory(), s}, er, e)))}
    case Some{_} _ Inl{Tuple{+no, Tuple{+s, +e}}}:
      Inl{(no, (s, Equal.trans(Nt.Res, run, run2, Nt.Res.ret{Nt.Status.memory(), s}, er, e)))}
    case None{} _ Inr{Tuple{+os, Tuple{+i, Tuple{+end, Tuple{+z, Tuple{+pz, Tuple{+e, Tuple{+says, Tuple{+live, Tuple{+bl, Tuple{+lj, Tuple{+kept2, +keeps2}}}}}}}}}}}}:
      Inr{(Con{None{}, os}, (i, (end, (z, (pz, ((%Equal.sym(Nt.Res, run, run2, er) : {_ == Nt.Res.ret{Nt.Status.more(), R.St(Nt.Wds.set(z, 0n, Sb.Slot(Ro.Tell.bytes(Ps.Tell(rest, os, k, Con{Ro.Note.none{t}, ns}, es)), pz)), Hp.Regs.ended(r0, end), i)} : Nt.Res}; e),
        (says, (live, (bl, (lj, (kept.trans(j, b0, m, n, z, kept, kept2), Ps.stays.trans(Hp.Regs.free(y, r0), m, new, old, n, z, keeps, keeps2))))))))))))}
    case Some{Ps.Block{+p, +bs}} Tuple{Tuple{+wd, +ibs}, +eb} Inr{Tuple{+os, Tuple{+i, Tuple{+end, Tuple{+z, Tuple{+pz, Tuple{+e, Tuple{+says, Tuple{+live, Tuple{+bl, Tuple{+lk, Tuple{+kept2, +keeps2}}}}}}}}}}}}:
      +c = Nt.Byte.words(By.len(bs))
      +lj = L.fst(Gc.Le(Nat.add(Nat.add(c, j), b0), end), Gc.Le(Gc.Regs.end(r0), end), lk)
      +la = {(%K.add.assoc(c, j, b0) : Gc.Le(_, end); lj) : Gc.Le(Nat.add(c, Nat.add(j, b0)), end)}
      +lp = {(%eb : Gc.Le(Nat.add(c, _), end); la) : Gc.Le(Nat.add(c, p), end)}
      +two = {packs.some(j, c, b0, m, n, z, kept, kept.cut(j, c, b0, n, z, (%K.add.comm(c, j) : Ps.Kept(_, b0, n, z); kept2))) : Gc.And(Ps.Kept(j, b0, m, z), Ps.Kept(c, Nat.add(j, b0), n, z))}
      Inr{(Con{Some{Ps.Block{p, bs}}, os}, (i, (end, (z, (pz, ((%Equal.sym(Nt.Res, run, run2, er) : {_ == Nt.Res.ret{Nt.Status.more(), R.St(Nt.Wds.set(z, 0n, Sb.Slot(Ro.Tell.bytes(Ps.Tell(rest, os, 1n+k, Con{Ro.Note.ready{t, U32.from_nat(k)}, ns}, List.append(&2, Ro.Entry, es, [Ps.Entry(p, bs, k)]))), pz)), Hp.Regs.ended(r0, end), i)} : Nt.Res}; e),
        (says, (live, ((((Equal.trans(T.Mem(), Hp.Mem.words(c, Nt.Wds.set(z, 0n, Sb.Slot(Ro.Tell.bytes(Ps.Tell(rest, os, 1n+k, Con{Ro.Note.ready{t, U32.from_nat(k)}, ns}, List.append(&2, Ro.Entry, es, [Ps.Entry(p, bs, k)]))), pz)), p), Hp.Mem.words(c, z, p), Nt.Bytes.words(bs), Me.words.high(c, z, 0n, Sb.Slot(Ro.Tell.bytes(Ps.Tell(rest, os, 1n+k, Con{Ro.Note.ready{t, U32.from_nat(k)}, ns}, List.append(&2, Ro.Entry, es, [Ps.Entry(p, bs, k)]))), pz), p, K.le.trans(1n, b0, p, b1, (%eb : Gc.Le(b0, _); L.le.up(j, b0)))), Equal.trans(T.Mem(), Hp.Mem.words(c, z, p), Hp.Mem.words(c, n, p), Nt.Bytes.words(bs), (%eb : Ps.Kept(c, _, n, z); L.snd(Ps.Kept(j, b0, m, z), Ps.Kept(c, Nat.add(j, b0), n, z), two)), wd)), Sa.in.of(p, By.len(bs), end, lp)), ibs), bl), ((K.le.trans(Nat.add(j, b0), Nat.add(c, Nat.add(j, b0)), end, L.le.up(c, Nat.add(j, b0)), la), L.snd(Gc.Le(Nat.add(Nat.add(c, j), b0), end), Gc.Le(Gc.Regs.end(r0), end), lk)), (L.fst(Ps.Kept(j, b0, m, z), Ps.Kept(c, Nat.add(j, b0), n, z), two), Ps.stays.trans(Hp.Regs.free(y, r0), m, new, old, n, z, keeps, keeps2))))))))))))}

# The induction
# -------------

# what one step leaves, for any list
def Next(ds: Ps.Calls(), +y: Rt.Layout, +l: Gc.Lim, +max: Nat, +bn: B.Names, +b: Nat, +fs: R.Funs(), +b0: Nat, +new: Lv.Spots(), +old: Lv.Spots(), +r0: Gc.Regs, +kk: Nat, +ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, +k: Nat, +j: Nat, +mid: Nat, +m: T.Mem(), +run: Nt.Res) -> Data:
  match ds:
    case Nil{}:
      Ps.Packs(y, l, max, bn, Nil{}, k, ns, es, j, b0, m, r0, new, old, run)
    case Con{Ps.Call{+t, +x, _}, +rest}:
      Pl.Stepped(y, l, max, bn, b, fs, b0, new, old, r0, kk, t, x, rest, ns, es, k, j, mid, m, run)

def step.grew(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +b: Nat, +fs: R.Funs(), +nm: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(Wk.Code.block(b), nm, o), fs), +nf: Ns.Names.fine(nm), +us: List<&2, B.Func>, +b0: Nat, +new: Lv.Spots(), +old: Lv.Spots(), +r0: Gc.Regs, +fit: Gc.Regs.fit(y, r0, new, old),
  +fp: {Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.pack(b)}) == Some{Wk.Fun.pack(b)} : Maybe<&2, Nt.Fun>}, +fe: Sb.Has.ensure(y, fs), +ft: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.tell(Wk.Code.tell(b))}) == Some{Ms.Fun.tell(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>},
  +fz: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.size(Wk.Code.tell(b))}) == Some{Ms.Fun.size(Wk.Code.tell(b))} : Maybe<&2, Nt.Fun>}, +ff: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.fields(Wk.Code.tell(b))}) == Some{Ms.Fun.fields(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>}, +fw: Mf.Writes(Wk.Code.codec(b), fs),
  +kk: Nat, +k1: Gc.Le(2n+max, kk), +k2: Gc.Le(S.Steps(Pw.V(), nm), kk), +k3: Gc.Le(Nat.add(Pe.Fields(), 7n), kk), +t: U32, +x: Fl.Val, +pw: Nat, +rest: Ps.Calls(), +ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, +k: Nat, +j: Nat, +h: Nat, +e: Nat, +p: Nat, +mid: Nat, +m: T.Mem(), +end: Nat, +g: Hp.Eng, +a: Nat, +u: Bool, +live0: Hp.Live(y, l, max, Hp.Regs.ended(r0, end), g, new, old),
  +ws: Mf.Words(Pi.Row(ns, es), m, 3n+h), +eh: {Nat.add(Mf.len(Mb.Notes.nums(ns)), 3n+h) == mid : Nat}, +eg: {Nat.add(Mf.len(Mb.Entries.nums(es)), mid) == e : Nat}, +hh: Gc.Le(Nat.add(4n+Pi.Cost(rest, 3n), Hp.Regs.free(y, r0)), 3n+h), +he: Gc.Le(Nat.add(5n+Pi.Cost(rest, 5n), e), b0), +eb: {Nat.add(j, b0) == p : Nat}, +fes: Mb.Entries.fits(es),
  +hc: Gc.Le(Nat.add(8n+Pi.Cost(rest, 8n), 1n+Nat.add(Mf.len(Mb.Notes.nums(ns)), Mf.len(Mb.Entries.nums(es)))), Pe.Fields()), +hk: Gc.Le(Nat.add(1n+Pi.Cost(rest, 1n), k), 64n), +pr: Gc.Le(p, end), +up: Gc.Le(Gc.Regs.end(r0), end), +sp: Sb.Space(y, l, max, Nat.add(Nat.add(Pw.V(), Pi.Cost(rest, Pw.V())), Nat.add(Pw.Want(), p))),
  +la: Gc.Le(5n+a, Hp.Regs.free(y, r0)), +et: {Nt.Mem.get(m, 2n+a) == Fs.Wd.u32(t) : Nt.Wd}, +good: {Re.Val.is_good(x, Re.Place.value{}) == True{} : Bool}, +hold: Ah.Holds(Re.Tree.of(x), m, new, old, Nt.Mem.get(m, 3n+a)), +worth: Ps.Worth(Nt.Mem.get(m, 4n+a), pw), +dn: Ps.Done(rest, m, new, old, Hp.Regs.free(y, r0), Nt.Mem.get(m, 1n+a)),
  +qh: Gc.Le(Hp.Regs.free(y, r0), h), +h3: Gc.Le(3n+h, e), +e5: Gc.Le(5n+e, b0), +bp: Gc.Le(b0, p), +ep: Gc.Le(e, p), +qp: Gc.Le(Hp.Regs.free(y, r0), p), +two: Gc.Le(2n, p), grew: Pr.Grew(y, l, max, Nat.add(Pi.Cost(rest, 1n), 1n+kk), Nat.add(Pw.Want(), p), m, r0, end, g, new, old, fs)) -> Pl.Stepped(y, l, max, Pr.Bn(nm, us), b, fs, b0, new, old, r0, kk, t, x, rest, ns, es, k, j, mid, m, Pp.Pack(b, 1n+Nat.add(Pi.Cost(rest, 1n), 1n+kk), Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, 3n+h, e, p, mid, k, m, Hp.Regs.ended(r0, end), g, fs)):
  (+i, (+end2, (+live, (+gr, alt)))) = grew
  Pl.step.alt(y, fine, l, max, b, fs, nm, o, linked, nf, us, b0, new, old, r0, fit, fp, fe, ft, fz, ff, fw, kk, k1, k2, k3, t, x, pw, rest, ns, es, k, j, h, e, p, mid, m, end, g, a, u, live0, ws, eh, eg, hh, he, eb, fes, hc, hk, pr, sp, la, et, good, hold, worth, dn, qh, h3, e5, bp, ep, qp, two, i, end2, K.le.trans(Gc.Regs.end(r0), end, end2, up, gr), live, alt)

# LEMMA: a step with a call. The head starts at 3 + h
def step.call(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +b: Nat, +fs: R.Funs(), +nm: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(Wk.Code.block(b), nm, o), fs), +nf: Ns.Names.fine(nm), +us: List<&2, B.Func>, +b0: Nat, +new: Lv.Spots(), +old: Lv.Spots(), +r0: Gc.Regs, +fit: Gc.Regs.fit(y, r0, new, old),
  +fp: {Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.pack(b)}) == Some{Wk.Fun.pack(b)} : Maybe<&2, Nt.Fun>}, +fe: Sb.Has.ensure(y, fs), +ft: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.tell(Wk.Code.tell(b))}) == Some{Ms.Fun.tell(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>},
  +fz: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.size(Wk.Code.tell(b))}) == Some{Ms.Fun.size(Wk.Code.tell(b))} : Maybe<&2, Nt.Fun>}, +ff: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.fields(Wk.Code.tell(b))}) == Some{Ms.Fun.fields(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>}, +fw: Mf.Writes(Wk.Code.codec(b), fs),
  +kk: Nat, +k1: Gc.Le(2n+max, kk), +k2: Gc.Le(S.Steps(Pw.V(), nm), kk), +k3: Gc.Le(Nat.add(Pe.Fields(), 7n), kk), +t: U32, +x: Fl.Val, +pw: Nat, +rest: Ps.Calls(), +ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, +k: Nat, +j: Nat, +h: Nat, +e: Nat, +p: Nat, +mid: Nat, +m: T.Mem(), +end: Nat, +g: Hp.Eng, +a: Nat, +u: Bool, +live0: Hp.Live(y, l, max, Hp.Regs.ended(r0, end), g, new, old), +ws: Mf.Words(Pi.Row(ns, es), m, 3n+h), +eh: {Nat.add(Mf.len(Mb.Notes.nums(ns)), 3n+h) == mid : Nat}, +eg: {Nat.add(Mf.len(Mb.Entries.nums(es)), mid) == e : Nat}, +hh: Gc.Le(Nat.add(4n+Pi.Cost(rest, 3n), Hp.Regs.free(y, r0)), 3n+h), +he: Gc.Le(Nat.add(5n+Pi.Cost(rest, 5n), e), b0), +eb: {Nat.add(j, b0) == p : Nat}, +fes: Mb.Entries.fits(es), +hc: Gc.Le(Nat.add(8n+Pi.Cost(rest, 8n), 1n+Nat.add(Mf.len(Mb.Notes.nums(ns)), Mf.len(Mb.Entries.nums(es)))), Pe.Fields()), +hk: Gc.Le(Nat.add(1n+Pi.Cost(rest, 1n), k), 64n), +pr: Gc.Le(p, end), +up: Gc.Le(Gc.Regs.end(r0), end), +sp: Sb.Space(y, l, max, Nat.add(Nat.add(Pw.V(), Pi.Cost(rest, Pw.V())), Nat.add(Pw.Want(), p))), +la: Gc.Le(5n+a, Hp.Regs.free(y, r0)), +et: {Nt.Mem.get(m, 2n+a) == Fs.Wd.u32(t) : Nt.Wd}, +good: {Re.Val.is_good(x, Re.Place.value{}) == True{} : Bool}, +hold: Ah.Holds(Re.Tree.of(x), m, new, old, Nt.Mem.get(m, 3n+a)), +worth: Ps.Worth(Nt.Mem.get(m, 4n+a), pw), +dn: Ps.Done(rest, m, new, old, Hp.Regs.free(y, r0), Nt.Mem.get(m, 1n+a))) ->
  Pl.Stepped(y, l, max, Pr.Bn(nm, us), b, fs, b0, new, old, r0, kk, t, x, rest, ns, es, k, j, mid, m, Pp.Pack(b, 1n+Nat.add(Pi.Cost(rest, 1n), 1n+kk), Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, 3n+h, e, p, mid, k, m, Hp.Regs.ended(r0, end), g, fs)):
  +q0 = Hp.Regs.free(y, r0)
  +c3 = Pi.Cost(rest, 3n)
  +q = {Nat.add(Pi.Cost(rest, 1n), 1n+kk) : Nat}
  +row = Pi.Row(ns, es)
  +sum = {Pi.sum.of(Mf.len(Mb.Notes.nums(ns)), Mf.len(Mb.Entries.nums(es)), 3n+h, mid, e, row, Pd.app.len(Mb.Notes.nums(ns), Mb.Entries.nums(es)), eh, eg) : {Nat.add(Mf.len(row), 3n+h) == e : Nat}}
  +qh = {L.lin([c3, q0, h], L.V{1n}, L.V{2n}, [L.F{L.P{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}, L.P{L.C{3n}, L.V{2n}}}], (hh, Unit{}), {==}) : Gc.Le(q0, h)}
  +h3 = {(%sum : Gc.Le(3n+h, _); L.le.up(Mf.len(row), 3n+h)) : Gc.Le(3n+h, e)}
  +e5 = {L.lin([Pi.Cost(rest, 5n), e, b0], L.P{L.C{5n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (he, Unit{}), {==}) : Gc.Le(5n+e, b0)}
  +bp = {(%eb : Gc.Le(b0, _); L.le.up(j, b0)) : Gc.Le(b0, p)}
  +ep = {K.le.trans(e, b0, p, K.le.trans(e, 5n+e, b0, L.le.up(5n, e), e5), bp) : Gc.Le(e, p)}
  +qp = {K.le.trans(q0, 3n+h, p, K.le.trans(q0, h, 3n+h, qh, L.le.up(3n, h)), K.le.trans(3n+h, e, p, h3, ep)) : Gc.Le(q0, p)}
  +two = {K.le.trans(2n, 4n, p, {==}, L.fst(Gc.Le(4n, p), Gc.And(Hp.Spots.apart(new, p, 0n), Hp.Spots.apart(old, p, 0n)), Hp.apart.free(y, fine, r0, new, old, fit, p, 0n, qp))) : Gc.Le(2n, p)}
  step.grew(y, fine, l, max, b, fs, nm, o, linked, nf, us, b0, new, old, r0, fit, fp, fe, ft, fz, ff, fw, kk, k1, k2, k3, t, x, pw, rest, ns, es, k, j, h, e, p, mid, m, end, g, a, u, live0, ws, eh, eg, hh, he, eb, fes, hc, hk, pr, up, sp, la, et, good, hold, worth, dn, qh, h3, e5, bp, ep, qp, two,
    Pr.grown(y, fine, l, max, q, Nat.add(Pw.Want(), p), m, r0, end, g, new, old, fs, fe, live0, Pi.space.less(y, l, max, Nat.add(Pw.Want(), p), Nat.add(Nat.add(Pw.V(), Pi.Cost(rest, Pw.V())), Nat.add(Pw.Want(), p)), L.le.up(Nat.add(Pw.V(), Pi.Cost(rest, Pw.V())), Nat.add(Pw.Want(), p)), sp),
      K.le.trans(2n+max, kk, q, k1, K.le.trans(kk, 1n+kk, q, L.le.up(1n, kk), L.le.up(Pi.Cost(rest, 1n), 1n+kk)))))

def few.zero(-G: Data, +c: Nat, +q: Nat, +h: Nat, +small: Gc.Le(h, 2n), +le: Gc.Le(Nat.add(4n+c, q), h)) -> G:
  K.ff(G, K.le.trans(4n+Nat.add(c, q), h, 2n, le, small))

# LEMMA: what holds between two calls is enough for a step
def step.of(ds: Ps.Calls(), h: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +b: Nat, +fs: R.Funs(), +nm: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(Wk.Code.block(b), nm, o), fs), +nf: Ns.Names.fine(nm), +us: List<&2, B.Func>, +b0: Nat, +new: Lv.Spots(), +old: Lv.Spots(), +r0: Gc.Regs, +fit: Gc.Regs.fit(y, r0, new, old),
  +fp: {Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.pack(b)}) == Some{Wk.Fun.pack(b)} : Maybe<&2, Nt.Fun>}, +fe: Sb.Has.ensure(y, fs), +ft: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.tell(Wk.Code.tell(b))}) == Some{Ms.Fun.tell(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>},
  +fz: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.size(Wk.Code.tell(b))}) == Some{Ms.Fun.size(Wk.Code.tell(b))} : Maybe<&2, Nt.Fun>}, +ff: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.fields(Wk.Code.tell(b))}) == Some{Ms.Fun.fields(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>}, +fw: Mf.Writes(Wk.Code.codec(b), fs),
  +kk: Nat, +k1: Gc.Le(2n+max, kk), +k2: Gc.Le(S.Steps(Pw.V(), nm), kk), +k3: Gc.Le(Nat.add(Pe.Fields(), 7n), kk), +ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, +k: Nat, +j: Nat, +e: Nat, +p: Nat, +mid: Nat, w: Nt.Wd, +m: T.Mem(), +end: Nat, +g: Hp.Eng, inv: Pi.Inv(y, l, max, b0, new, old, r0, ds, ns, es, k, j, h, e, p, mid, w, m, end, g)) ->
  Next(ds, y, l, max, Pr.Bn(nm, us), b, fs, b0, new, old, r0, kk, ns, es, k, j, mid, m, Pp.Pack(b, Nat.add(Pi.Cost(ds, 1n), 1n+kk), w, h, e, p, mid, k, m, Hp.Regs.ended(r0, end), g, fs)):
  match ds h inv:
    case Nil{} 0n Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+hh, _}, _}}}}:
      K.ff(Ps.Packs(y, l, max, Pr.Bn(nm, us), Nil{}, k, ns, es, j, b0, m, r0, new, old, Pp.Pack(b, 1n+kk, w, 0n, e, p, mid, k, m, Hp.Regs.ended(r0, end), g, fs)), hh)
    case Nil{} 1n+(+x) Tuple{+live, Tuple{+ws, Tuple{Tuple{+eh, +eg}, Tuple{Tuple{+hh, +he}, Tuple{+eb, Tuple{+fes, Tuple{Tuple{+hc, _}, Tuple{Tuple{Tuple{+pr, +up}, +sp}, +dn}}}}}}}}:
      +m1 = {Nt.Wds.set(m, x, Fs.Wd.u32(7)) : T.Mem()}
      %Equal.sym(Nt.Wd, w, Nt.Wd.nil{}, dn) : Ps.Packs(y, l, max, Pr.Bn(nm, us), Nil{}, k, ns, es, j, b0, m, r0, new, old, Pp.Pack(b, 1n+kk, _, 1n+x, e, p, mid, k, m, Hp.Regs.ended(r0, end), g, fs))
      Pr.last.with(y, fine, l, max, b, fs, nm, o, linked, nf, us, b0, new, old, r0, fit, fp, fe, ft, fz, ff, fw, kk, k1, k2, k3, ns, es, k, j, x, e, p, mid, m, end, g, live, ws, eh, eg, hh, he, eb, fes, hc, pr, up,
        Pr.grown(y, fine, l, max, kk, Nat.add(Pe.Asks(), p), m1, r0, end, g, new, old, fs, fe, live, Pi.space.less(y, l, max, Nat.add(Pe.Asks(), p), Nat.add(Pw.Want(), p), L.le.right(Pe.Asks(), Pw.Want(), p, {==}), sp), k1))
    case Con{Ps.Call{+t, +x, +pw}, +rest} 0n Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+hh, _}, _}}}}:
      few.zero(Pl.Stepped(y, l, max, Pr.Bn(nm, us), b, fs, b0, new, old, r0, kk, t, x, rest, ns, es, k, j, mid, m, Pp.Pack(b, 1n+Nat.add(Pi.Cost(rest, 1n), 1n+kk), w, 0n, e, p, mid, k, m, Hp.Regs.ended(r0, end), g, fs)), Pi.Cost(rest, 3n), Hp.Regs.free(y, r0), 0n, {==}, hh)
    case Con{Ps.Call{+t, +x, +pw}, +rest} 1n Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+hh, _}, _}}}}:
      few.zero(Pl.Stepped(y, l, max, Pr.Bn(nm, us), b, fs, b0, new, old, r0, kk, t, x, rest, ns, es, k, j, mid, m, Pp.Pack(b, 1n+Nat.add(Pi.Cost(rest, 1n), 1n+kk), w, 1n, e, p, mid, k, m, Hp.Regs.ended(r0, end), g, fs)), Pi.Cost(rest, 3n), Hp.Regs.free(y, r0), 1n, {==}, hh)
    case Con{Ps.Call{+t, +x, +pw}, +rest} 2n Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+hh, _}, _}}}}:
      few.zero(Pl.Stepped(y, l, max, Pr.Bn(nm, us), b, fs, b0, new, old, r0, kk, t, x, rest, ns, es, k, j, mid, m, Pp.Pack(b, 1n+Nat.add(Pi.Cost(rest, 1n), 1n+kk), w, 2n, e, p, mid, k, m, Hp.Regs.ended(r0, end), g, fs)), Pi.Cost(rest, 3n), Hp.Regs.free(y, r0), 2n, {==}, hh)
    case Con{Ps.Call{+t, +x, +pw}, +rest} 3n+(+x3) Tuple{+live, Tuple{+ws, Tuple{Tuple{+eh, +eg}, Tuple{Tuple{+hh, +he}, Tuple{+eb, Tuple{+fes, Tuple{Tuple{+hc, +hk}, Tuple{Tuple{Tuple{+pr, +up}, +sp}, Tuple{+a, Tuple{+u, Tuple{+ew, Tuple{+la, Tuple{Tuple{+et, Tuple{Tuple{+good, +hold}, +worth}}, +dn}}}}}}}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, ew) : Pl.Stepped(y, l, max, Pr.Bn(nm, us), b, fs, b0, new, old, r0, kk, t, x, rest, ns, es, k, j, mid, m, Pp.Pack(b, 1n+Nat.add(Pi.Cost(rest, 1n), 1n+kk), _, 3n+x3, e, p, mid, k, m, Hp.Regs.ended(r0, end), g, fs))
      step.call(y, fine, l, max, b, fs, nm, o, linked, nf, us, b0, new, old, r0, fit, fp, fe, ft, fz, ff, fw, kk, k1, k2, k3, t, x, pw, rest, ns, es, k, j, x3, e, p, mid, m, end, g, a, u, live, ws, eh, eg, hh, he, eb, fes, hc, hk, pr, up, sp, la, et, good, hold, worth, dn)

# FACT: Fun.pack ends the step with the message for all calls
def loop(ds: Ps.Calls(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +b: Nat, +fs: R.Funs(), +nm: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(Wk.Code.block(b), nm, o), fs), +nf: Ns.Names.fine(nm), +us: List<&2, B.Func>, +b0: Nat, +new: Lv.Spots(), +old: Lv.Spots(), +r0: Gc.Regs, +fit: Gc.Regs.fit(y, r0, new, old),
  +fp: {Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.pack(b)}) == Some{Wk.Fun.pack(b)} : Maybe<&2, Nt.Fun>}, +fe: Sb.Has.ensure(y, fs), +ft: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.tell(Wk.Code.tell(b))}) == Some{Ms.Fun.tell(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>},
  +fz: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.size(Wk.Code.tell(b))}) == Some{Ms.Fun.size(Wk.Code.tell(b))} : Maybe<&2, Nt.Fun>}, +ff: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.fields(Wk.Code.tell(b))}) == Some{Ms.Fun.fields(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>}, +fw: Mf.Writes(Wk.Code.codec(b), fs),
  +kk: Nat, +k1: Gc.Le(2n+max, kk), +k2: Gc.Le(S.Steps(Pw.V(), nm), kk), +b1: Gc.Le(1n, b0), +k3: Gc.Le(Nat.add(Pe.Fields(), 7n), kk), +ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, +k: Nat, +j: Nat, +mid: Nat, +m: T.Mem(), +run: Nt.Res, s: Next(ds, y, l, max, Pr.Bn(nm, us), b, fs, b0, new, old, r0, kk, ns, es, k, j, mid, m, run)) -> Ps.Packs(y, l, max, Pr.Bn(nm, us), ds, k, ns, es, j, b0, m, r0, new, old, run):
  match ds s:
    case Nil{} s:
      s
    case Con{Ps.Call{+t, +x, +pw}, +rest} Inl{+no}:
      Inl{no}
    case Con{Ps.Call{+t, +x, +pw}, +rest} Inr{Tuple{+o1, Tuple{+i, Tuple{+end, Tuple{+n, Tuple{+w, Tuple{+h, Tuple{+e, Tuple{+p, Tuple{+er, Tuple{+inv, Tuple{+made, Tuple{+kept, +keeps}}}}}}}}}}}}}:
      +run2 = Pp.Pack(b, Nat.add(Pi.Cost(rest, 1n), 1n+kk), w, h, e, p, mid, Pl.K1(o1, k), n, Hp.Regs.ended(r0, end), i, fs)
      packs.more(o1, y, l, max, Pr.Bn(nm, us), t, x, pw, rest, k, ns, es, j, b0, m, n, r0, new, old, run, run2, b1, er, made, kept, keeps,
        loop(rest, y, fine, l, max, b, fs, nm, o, linked, nf, us, b0, new, old, r0, fit, fp, fe, ft, fz, ff, fw, kk, k1, k2, b1, k3, Con{Pl.Note1(o1, t, k), ns}, Pl.Es1(o1, k, es), Pl.K1(o1, k), Pl.J1(o1, j), mid, n, run2,
          step.of(rest, h, y, fine, l, max, b, fs, nm, o, linked, nf, us, b0, new, old, r0, fit, fp, fe, ft, fz, ff, fw, kk, k1, k2, k3, Con{Pl.Note1(o1, t, k), ns}, Pl.Es1(o1, k, es), Pl.K1(o1, k), Pl.J1(o1, j), e, p, mid, w, n, end, i, inv)))
