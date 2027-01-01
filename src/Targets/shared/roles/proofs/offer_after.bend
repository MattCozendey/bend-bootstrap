# roles: after the writer of blocks
# =================================
#
# Without a block main goes on with the call A. With one, it says so and the step ends.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/role.bend as Ro
import ../../../Pair/body.bend as B
import ../slots.bend as Ss
import ../main.bend as Ma
import ../../../Pair/tuning.bend as Pt
import ../pays.bend as Py
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./tail_run.bend as Tr
import ./row_bytes.bend as Rb
import ./message_fields.bend as Mf
import ./said_base.bend as Sb
import ./said_put.bend as Sp
import ./said_ask.bend as Sa
import ./said_rows.bend as Sr
import ./offer_fields.bend as Of
import ./offer_off.bend as Oo
import ./offer_open.bend as Op
import ./offer_say.bend as Os
import ./offer_slot.bend as Ot
import ./offer_sums.bend as Om

# the run that goes on with the call: only the numbers of the offers change
def Off(+pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +f: Nt.Fn, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +q: Nat, +fs: R.Funs()) -> Nt.Res:
  Gc.Wd.run(q, Nt.Wd.hdr{2n+n, f}, ws, R.St(Oo.Mem(pays, m, r, d), Oo.Regs(pays, r, d), g), fs)

# LEMMA: the code of an offer that is not made
def off.does(+pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +k: Nt.Wd, +f: Nt.Fn, +name: Nt.Wd, +mask: Nt.Wd, +h: Nt.Fn, +ls: T.Mem(), has: Op.Call.has(Op.Call{ws, k, f, name, mask, h}, n, ls), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +low: Gc.Le(39n, end), +q: Nat, +fs: R.Funs(),
  +dist: Oo.Dist(pays, m, d), +sums: Oo.Sums(pays, Gc.Regs.hp(r))) -> Do.Does(Op.Off(pays, n), q, ls, R.St(m, r, g), fs, Off(pays, d, n, ws, f, m, r, g, q, fs)):
  match has:
    case Tuple{+ew, Tuple{+gs, Tuple{_, Tuple{+ia, _}}}}:
      +s = {R.St(Oo.Mem(pays, m, r, d), Oo.Regs(pays, r, d), g) : Nt.State}
      Oo.bad.does(pays, Nt.Ins.goto{Rt.L(n), Op.Args(n)}, m, r, g, end, pg, low, ls, q, fs, Off(pays, d, n, ws, f, m, r, g, q, fs), d, dist, sums, (ws, (Nt.Wd.hdr{2n+n, f}, (Op.args.exp(ws, n, s, ls, ew, gs), (Os.loc.exp(s, ls, n, Nt.Wd.hdr{2n+n, f}, ia), {==})))))

# the way ends as that of the rest does
def off.ends(+pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +k: Nt.Wd, +f: Nt.Fn, +name: Nt.Wd, +mask: Nt.Wd, +h: Nt.Fn, +ls: T.Mem(), has: Op.Call.has(Op.Call{ws, k, f, name, mask, h}, n, ls), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +low: Gc.Le(39n, end), +q: Nat, +fs: R.Funs(), +dist: Oo.Dist(pays, m, d), +sums: Oo.Sums(pays, Gc.Regs.hp(r))) ->
  Tr.Ends(Op.Off(pays, n), q, ls, R.St(m, r, g), fs, Off(pays, d, n, ws, f, m, r, g, q, fs), off.does(pays, d, n, ws, k, f, name, mask, h, ls, has, m, r, g, end, pg, low, q, fs, dist, sums), Nt.Wd.hdr{2n+n, f}, ws, R.St(Oo.Mem(pays, m, r, d), Oo.Regs(pays, r, d), g)):
  match has:
    case Tuple{+ew, Tuple{+gs, Tuple{_, Tuple{+ia, _}}}}:
      +s = {R.St(Oo.Mem(pays, m, r, d), Oo.Regs(pays, r, d), g) : Nt.State}
      Oo.bad.ends(pays, Nt.Ins.goto{Rt.L(n), Op.Args(n)}, m, r, g, end, pg, low, ls, q, fs, Off(pays, d, n, ws, f, m, r, g, q, fs), d, dist, sums, (ws, (Nt.Wd.hdr{2n+n, f}, (Op.args.exp(ws, n, s, ls, ew, gs), (Os.loc.exp(s, ls, n, Nt.Wd.hdr{2n+n, f}, ia), {==})))),
        Nt.Wd.hdr{2n+n, f}, ws, s, ({==}, ({==}, {==})))

# LEMMA: the writer gave none
def none.does(+b: Nat, +pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +k: Nt.Wd, +f: Nt.Fn, +name: Nt.Wd, +mask: Nt.Wd, +h: Nt.Fn, +ls: T.Mem(), +has: Op.Call.has(Op.Call{ws, k, f, name, mask, h}, n, ls), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +low: Gc.Le(39n, end), +q: Nat, +fs: R.Funs(),
  +ie: Of.Is(ls, 9n+n, Nt.Wd.none{}), +dist: Oo.Dist(pays, m, d), +sums: Oo.Sums(pays, Gc.Regs.hp(r))) -> Do.Does(Op.After(b, pays, n), q, ls, R.St(m, r, g), fs, Off(pays, d, n, ws, f, m, r, g, q, fs)):
  Inl{(Ao.test.at(Nt.Test.none{}, Nt.Wds.get(ls, 9n+n), Some{Nt.Wd.none{}}, Nt.Wd.none{}, Nt.Wd.none{}, Some{True{}}, ie, {==}, {==}), off.does(pays, d, n, ws, k, f, name, mask, h, ls, has, m, r, g, end, pg, low, q, fs, dist, sums))}

# the way ends as that of the rest does
def none.ends(+b: Nat, +pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +k: Nt.Wd, +f: Nt.Fn, +name: Nt.Wd, +mask: Nt.Wd, +h: Nt.Fn, +ls: T.Mem(), +has: Op.Call.has(Op.Call{ws, k, f, name, mask, h}, n, ls), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +low: Gc.Le(39n, end), +q: Nat, +fs: R.Funs(), +ie: Of.Is(ls, 9n+n, Nt.Wd.none{}), +dist: Oo.Dist(pays, m, d), +sums: Oo.Sums(pays, Gc.Regs.hp(r))) ->
  Tr.Ends(Op.After(b, pays, n), q, ls, R.St(m, r, g), fs, Off(pays, d, n, ws, f, m, r, g, q, fs), none.does(b, pays, d, n, ws, k, f, name, mask, h, ls, has, m, r, g, end, pg, low, q, fs, ie, dist, sums), Nt.Wd.hdr{2n+n, f}, ws, R.St(Oo.Mem(pays, m, r, d), Oo.Regs(pays, r, d), g)):
  off.ends(pays, d, n, ws, k, f, name, mask, h, ls, has, m, r, g, end, pg, low, q, fs, dist, sums)

# the state after the message
def Out(+m: T.Mem(), +p: Nat, +bs: S.Bytes(), +k: Nat, +t: Nat, +w: Nt.Wd, +r: Gc.Regs, +g: Hp.Eng, +j: Nat, +a: Nat, +c: Nat, +xs: T.Slots()) -> Nt.State:
  R.St(Os.Final(Ot.Slots(j, m, a, c, xs, t), p, bs, Ro.Tell.bytes(Os.Tell(t, p, By.len(bs))), k, t), Hp.Regs.keep(r, w), g)

# the block bs of k words has the item i. The host reads the message, and the block is where the message says
def Sent(+m: T.Mem(), +p: Nat, +bs: S.Bytes(), +k: Nat, +t: Nat, +w: Nt.Wd, +r: Gc.Regs, +g: Hp.Eng, +j: Nat, +a: Nat, +c: Nat, +xs: T.Slots()) -> Data:
  Gc.And(Sb.Says(Os.Tell(t, p, By.len(bs)), Out(m, p, bs, k, t, w, r, g, j, a, c, xs)), Gc.And(By.words(bs, Os.Final(Ot.Slots(j, m, a, c, xs, t), p, bs, Ro.Tell.bytes(Os.Tell(t, p, By.len(bs))), k, t), p), Sa.In(p, By.len(bs), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()))))

def fits.eight(+bs: S.Bytes(), +k: Nat, +e: Sr.Eights(bs, k), +h: Gc.Le(k, Nat.add(32n, Om.W()))) -> {Nt.Nat.fits(By.len(bs)) == True{} : Bool}:
  Sp.fits.few(By.len(bs), Om.Eight(Nat.add(32n, Om.W())), K.le.trans(By.len(bs), Om.Eight(k), Om.Eight(Nat.add(32n, Om.W())), Om.eights.len(bs, k, e), Om.eight.le(k, Nat.add(32n, Om.W()), h)), ({==}, {==}))

def few.tell(+t: Nat, +p: Nat, +l: Nat, +fm: {Nt.Nat.fits(Nat.mul(8n, p)) == True{} : Bool}, +fl: {Nt.Nat.fits(l) == True{} : Bool}) -> Gc.Le(By.len(Ro.Tell.bytes(Os.Tell(t, p, l))), 50n):
  %Sp.nums.are(Os.Tell(t, p, l), Os.fits(t, p, l, fm, fl)) : Gc.Le(By.len(_), 50n)
  Sb.end.five(Os.Vs(t, p, l), Nil{})

def after.with(+b: Nat, +pays: Py.Pays, +n: Nat, +ls: T.Mem(), +len: {Nv.Wds.length(ls) == 10n+n : Nat}, +bs: S.Bytes(), +k: Nat, +m: T.Mem(), +p: Nat, +t: Nat, +w: Nt.Wd, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +low: Gc.Le(39n, end), +q: Nat, +fs: R.Funs(),
  +a: Nat, +c: Nat, +xs: T.Slots(), +j: Nat, +tab: T.Table(xs, m, a, c), +fput: {Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.put(Ma.Code.slots(b))}) == Some{Ss.Fun.put(Ma.Code.slots(b), Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>}, +lo: Gc.Le(32n, a), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), p), +hi: Gc.Le(1n+Nat.mul(2n, t), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, t)), +sj: Gc.Le(1n+j, q),
  +fw: Mf.Writes(Ma.Code.codec(b), fs), +ip: Of.Is(ls, 5n+n, Nt.Wd.adr{p}), +ie: Of.Is(ls, 9n+n, Nt.Wd.num{By.len(bs)}), +ic: Of.Is(ls, 4n+n, w), +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd}, +few: Gc.Le(t, 64n), +e8: Sr.Eights(bs, k), +hk: Gc.Le(k, Nat.add(32n, Om.W())), +want: Gc.Le(Nat.add(Op.Want(), p), end),
  +fp: {Nt.Nat.fits(p) == True{} : Bool}, +fm: {Nt.Nat.fits(Nat.mul(8n, p)) == True{} : Bool}, +fl: {Nt.Nat.fits(By.len(bs)) == True{} : Bool}, +has: By.words(bs, m, p), +steps: Gc.Le(5n, q),
  h: Gc.And(Gc.Le(Nt.Byte.words(By.len(Rb.End(Os.Vs(t, p, By.len(bs)), bs))), 7n+k), Gc.Le(Nt.Byte.words(By.len(Ro.Tell.bytes(Os.Tell(t, p, By.len(bs))))), 7n))) ->
  Gc.And(Do.Does(Op.After(b, pays, n), q, ls, R.St(m, r, g), fs, Nt.Res.ret{Nt.Status.more(), Out(m, p, bs, k, t, w, r, g, j, a, c, xs)}), Sent(m, p, bs, k, t, w, r, g, j, a, c, xs)):
  (+h1, +h2) = h
  +tell = Os.Tell(t, p, By.len(bs))
  +cs = Ro.Tell.bytes(tell)
  +i = Nt.Byte.words(By.len(cs))
  +ms = Ot.Slots(j, m, a, c, xs, t)
  +ka = {Om.tell.le(1n+k, k, p, end, L.le.right(1n, 7n, k, {==}), hk, want) : Gc.Le(1n+Nat.add(k, p), end)}
  +p32 = {L.lin([a, c, p], L.C{32n}, L.V{2n}, [L.F{L.C{32n}, L.V{0n}}, L.F{L.P{L.V{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (lo, (past, Unit{})), {==}) : Gc.Le(32n, p)}
  +f8 = {Ft.eight(Nat.add(k, p), end, cap, ka) : {Nt.Nat.fits8(Nat.add(k, p)) == True{} : Bool}}
  +two = {Ot.final.words(ms, p, bs, cs, k, t, e8, K.le.trans(31n, 32n, p, {==}, p32)) : Gc.And(By.words(bs, Os.Final(ms, p, bs, cs, k, t), p), By.words(cs, Os.Final(ms, p, bs, cs, k, t), Nat.add(k, p)))}
  (Inr{(Ao.test.at(Nt.Test.none{}, Nt.Wds.get(ls, 9n+n), Some{Nt.Wd.none{}}, Nt.Wd.num{By.len(bs)}, Nt.Wd.none{}, Some{False{}}, ie, {==}, {==}),
      Ot.say.does(b, n, ls, len, bs, k, m, p, t, w, r, g, end, pg, cap, low, q, fs, a, c, xs, j, tab, fput, lo, past, hi, far, sj, fw, ip, ie, ic, ht, Sp.fits.few(1n+t, 65n, few, ({==}, {==})), Sp.fits.few(t, 64n, few, ({==}, {==})), Sp.fits.few(Nat.mul(2n, t), 128n, Om.two.le(t, few), ({==}, {==})), e8, K.le.lt.lt(t, Ma.Open.most(), U32.to_nat(Pt.slots()), few, Ma.open.fits()),
        Ft.below(Nat.add(k, p), end, cap, K.le.trans(Nat.add(k, p), 1n+Nat.add(k, p), end, L.le.up(1n, Nat.add(k, p)), ka)), f8, fp, fm, fl, has, (pg, (cap, (K.le.trans(2n, 32n, p, {==}, p32), Om.tell.le(Nt.Byte.words(By.len(Rb.End(Os.Vs(t, p, By.len(bs)), bs))), k, p, end, h1, hk, want)))), steps))},
    (Ot.final.says(ms, p, bs, tell, k, t, Hp.Regs.keep(r, w), g, end, pg, f8, Om.tell.after(i, k, p, end, h2, hk, want), L.snd(By.words(bs, Os.Final(ms, p, bs, cs, k, t), p), By.words(cs, Os.Final(ms, p, bs, cs, k, t), Nat.add(k, p)), two)),
      (L.fst(By.words(bs, Os.Final(ms, p, bs, cs, k, t), p), By.words(cs, Os.Final(ms, p, bs, cs, k, t), Nat.add(k, p)), two),
        (%pg : Sa.In(p, By.len(bs), _); Sa.in.of(p, By.len(bs), end, (%Equal.sym(Nat, Nt.Byte.words(By.len(bs)), k, Sr.eights.words(bs, k, e8)) : Gc.Le(Nat.add(_, p), end); K.le.trans(Nat.add(k, p), 1n+Nat.add(k, p), end, L.le.up(1n, Nat.add(k, p)), ka)))))))

# LEMMA: the writer gave the block bs of k words
def after.does(+b: Nat, +pays: Py.Pays, +n: Nat, +ls: T.Mem(), +len: {Nv.Wds.length(ls) == 10n+n : Nat}, +bs: S.Bytes(), +k: Nat, +m: T.Mem(), +p: Nat, +t: Nat, +w: Nt.Wd, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +low: Gc.Le(39n, end), +q: Nat, +fs: R.Funs(),
  +a: Nat, +c: Nat, +xs: T.Slots(), +j: Nat, +tab: T.Table(xs, m, a, c), +fput: {Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.put(Ma.Code.slots(b))}) == Some{Ss.Fun.put(Ma.Code.slots(b), Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>}, +lo: Gc.Le(32n, a), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), p), +hi: Gc.Le(1n+Nat.mul(2n, t), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, t)), +sj: Gc.Le(1n+j, q),
  +fw: Mf.Writes(Ma.Code.codec(b), fs), +ip: Of.Is(ls, 5n+n, Nt.Wd.adr{p}), +ie: Of.Is(ls, 9n+n, Nt.Wd.num{By.len(bs)}), +ic: Of.Is(ls, 4n+n, w), +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd}, +few: Gc.Le(t, 64n), +e8: Sr.Eights(bs, k), +hk: Gc.Le(k, Nat.add(32n, Om.W())), +want: Gc.Le(Nat.add(Op.Want(), p), end), +has: By.words(bs, m, p), +steps: Gc.Le(5n, q)) ->
  Gc.And(Do.Does(Op.After(b, pays, n), q, ls, R.St(m, r, g), fs, Nt.Res.ret{Nt.Status.more(), Out(m, p, bs, k, t, w, r, g, j, a, c, xs)}), Sent(m, p, bs, k, t, w, r, g, j, a, c, xs)):
  +pe = {Om.in.want(1n, p, end, want, {==}) : Gc.Le(1n+p, end)}
  +fp = {Ft.below(p, end, cap, K.le.trans(p, 1n+p, end, L.le.up(1n, p), pe)) : {Nt.Nat.fits(p) == True{} : Bool}}
  +fm = {Sa.eight.fits(p, Ft.eight(p, end, cap, pe)) : {Nt.Nat.fits(Nat.mul(8n, p)) == True{} : Bool}}
  +fl = {fits.eight(bs, k, e8, hk) : {Nt.Nat.fits(By.len(bs)) == True{} : Bool}}
  after.with(b, pays, n, ls, len, bs, k, m, p, t, w, r, g, end, pg, cap, low, q, fs, a, c, xs, j, tab, fput, lo, past, hi, far, sj, fw, ip, ie, ic, ht, few, e8, hk, want, fp, fm, fl, has, steps,
    Ot.end.words(t, p, bs, k, e8, Sp.nums.after(Os.Tell(t, p, By.len(bs)), bs, Os.fits(t, p, By.len(bs), fm, fl)), few.tell(t, p, By.len(bs), fm, fl)))
