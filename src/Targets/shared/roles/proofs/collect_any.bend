# roles: a collection of a role, with any number of steps
# =======================================================
#
# collect.run of collect_talk.bend asks for enough steps, and says how a run of the code after it ends. Here the run has any number of steps,
# and the code after the collection goes on with them (Ends).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_code.bend as Co
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Lo
import ../../../../Compiler/Runtime/proofs/gc_core.bend as Gc
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../slots.bend as Ss
import ./slots_table.bend as T
import ./talk_held.bend as Th
import ./collect_run.bend as Cr
import ./collect_heap.bend as Ch
import ./collect_mid.bend as Cm
import ./collect_keeps.bend as Ck
import ./collect_does.bend as Cd
import ./collect_role.bend as Cl
import ./collect_pure.bend as Cp
import ./collect_talk.bend as Ct
import ./code_hole.bend as Ho
import ./code_walk.bend as Wa
import ./code_fill.bend as Fi

def Ws() -> Data:
  List<&2, Nt.Wd>

# The short code
# --------------

# only an address goes through: the status of a full memory is a number, and a sum of an address takes none
def Short(+j: Nat) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.Plus(Rt.L(j), Rt.N(0n)), Nt.Ins.ret{Rt.L(j)}, Nt.Ins.ret{Rt.L(j)})

def short.does(+j: Nat, +q: Nat, +ls: Ws(), +b: Nat, +gt1: Cm.Is(ls, j, Nt.Wd.adr{b}), +f: {Nt.Nat.fits(b) == True{} : Bool}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +fs: Cr.Fs()) -> D.Does(Short(j), q, ls, Cr.St(m, r, g), fs, Nt.Res.ret{Nt.Wd.adr{b}, Cr.St(m, r, g)}):
  Inr{(Co.test.get(Nt.Test.none{}, Nt.State.exp(Cr.St(m, r, g), Rt.Plus(Rt.L(j), Rt.N(0n)), ls), Nt.Wd.adr{b}, False{}, Cr.adr.plus(m, r, g, ls, Rt.L(j), b, 0n, gt1, f), {==}), (Nt.Wd.adr{b}, (gt1, {==})))}

def no.sum(-G: Data, t: Nt.State, +j: Nat, +ls: Ws(), +k: Nat, +b: Bool, +gt1: {Nt.State.exp(t, Rt.L(j), ls) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, h: {Nt.State.test(t, Nt.Test.none{}, Rt.Plus(Rt.L(j), Rt.N(0n)), Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}) -> G:
  match t gt1 h:
    case Nt.State{_, _, _, _, _} +gt1 +h:
      K.none.some(Bool, G, b, (%gt1 : {Nt.Exp.test.run(Nt.Test.none{}, Nt.Exp.op.run(Nt.Op.plus{}, _, Some{Nt.Wd.num{0n}}), Some{Nt.Wd.none{}}) == Some{b} : Maybe<&2, Bool>}; h))

# How it ends
# -----------

# the run r of 1 + q steps comes short of big ones, or there is no more memory, or the code c goes on: its locals are ls and 4 more. The words
# of the function are at b, which is the local j
def Ends(+y: Rt.Layout, +s: Ss.Slots, +q: Nat, +big: Nat, +fs: Cr.Fs(), +m: Ws(), +g: Hp.Eng, +xs: Sp.Tree, +z: Sp.Tree, +ss: Th.Seens(), +a: Nat, +ls: Ws(), +j: Nat, +c: Nt.Ins, +r: Nt.Res) -> Data:
  Sp.Alt(Sp.And({r == Nt.Res.more{} : Nt.Res}, Sp.Lt(q, big)), Sp.Alt(Hp.Ex(Nt.State, t => {r == Nt.Res.ret{Nt.Status.memory(), t} : Nt.Res}),
    Hp.Ex(Ws(), ls2 => Hp.Ex(Nat, b => Hp.Ex(Ws(), m3 => Hp.Ex(Sp.Regs, r3 => Hp.Ex(Hp.Eng, h => Hp.Ex(Nt.Wd, w => Hp.Ex(Nat, end => Sp.And({r == Nt.Ins.run(1n+q, c, ls2, Cr.St(m3, Hp.Regs.keep(r3, w), h), fs) : Nt.Res},
      Sp.And(Cr.Ends(h, end), Sp.And(Sp.Le(Nat.add(Sp.Tree.count(xs), b), end), Sp.And(Ct.New(y, s, m, g, xs, z, ss, a, m3, r3, h, w, b), Sp.And(Cm.Is(ls2, j, Nt.Wd.adr{b}), Sp.And({Nv.Wds.length(ls2) == 4n+Nv.Wds.length(ls) : Nat}, Hp.Ex(Ws(), us => {ls2 == Lo.app(ls, us) : Ws()}))))))))))))))))

# what the result of the run with the short code says
def Told(+y: Rt.Layout, +s: Ss.Slots, +m: Ws(), +g: Hp.Eng, +xs: Sp.Tree, +z: Sp.Tree, +ss: Th.Seens(), +a: Nat, +res: Nt.Res) -> Data:
  Sp.Alt(Hp.Ex(Nt.State, t => {res == Nt.Res.ret{Nt.Status.memory(), t} : Nt.Res}),
    Hp.Ex(Nat, b => Hp.Ex(Ws(), m3 => Hp.Ex(Sp.Regs, r3 => Hp.Ex(Hp.Eng, h => Hp.Ex(Nt.Wd, w => Hp.Ex(Nat, end => Sp.And({res == Nt.Res.ret{Nt.Wd.adr{b}, Cr.St(m3, Hp.Regs.keep(r3, w), h)} : Nt.Res},
      Sp.And(Cr.Ends(h, end), Sp.And(Sp.Le(Nat.add(Sp.Tree.count(xs), b), end), Ct.New(y, s, m, g, xs, z, ss, a, m3, r3, h, w, b)))))))))))

def told.goes(+y: Rt.Layout, +s: Ss.Slots, +q: Nat, +fs: Cr.Fs(), +m: Ws(), +g: Hp.Eng, +xs: Sp.Tree, +z: Sp.Tree, +ss: Th.Seens(), +a: Nat, +ls: Ws(), +n: Nat, +len: {Nv.Wds.length(ls) == 2n+n : Nat}) -> Ct.Goes(res => Told(y, s, m, g, xs, z, ss, a, res), y, s, q, fs, m, g, xs, z, ss, a, ls, Short(4n+n)):
  +top => +b => +m3 => +r => +h => +w => +end => +ends => +le => new =>
    +l1 = Nt.Wds.snoc(ls, Nt.Wd.adr{top})
    +e1 = {Equal.trans(Nat, Nv.Wds.length(l1), 1n+Nv.Wds.length(ls), 3n+n, Cm.len.snoc(ls, Nt.Wd.adr{top}), Equal.cong(Nat, Nat, x => 1n+x, Nv.Wds.length(ls), 2n+n, len)) : {Nv.Wds.length(l1) == 3n+n : Nat}}
    +l2 = Cm.Ls2(l1, Nt.Wd.adr{b})
    +gt1 = {Cm.is.snoc(l2, Nt.Wd.num{0n}, 4n+n, Nt.Wd.adr{b}, Cm.is.two(l1, 2n+n, Nt.Wd.adr{b}, e1)) : Cm.Is(Nt.Wds.snoc(l2, Nt.Wd.num{0n}), 4n+n, Nt.Wd.adr{b})}
    +be = K.le.trans(b, Nat.add(Sp.Tree.count(xs), b), end, L.le.up(Sp.Tree.count(xs), b), le)
    (Nt.Res.ret{Nt.Wd.adr{b}, Cr.St(m3, Hp.Regs.keep(r, w), h)}, (short.does(4n+n, q, Nt.Wds.snoc(l2, Nt.Wd.num{0n}), b, gt1, Ft.below(b, end, L.snd({end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, Ft.Cap(Sp.Pages.most(), end), ends), be), m3, Hp.Regs.keep(r, w), h, fs),
      Inr{(b, (m3, (r, (h, (w, (end, ({==}, (ends, (le, new)))))))))}))

# at the hole
def hole.of(+y: Rt.Layout, +s: Ss.Slots, +q: Nat, +big: Nat, +fs: Cr.Fs(), +m: Ws(), +g: Hp.Eng, +xs: Sp.Tree, +z: Sp.Tree, +ss: Th.Seens(), +a: Nat, +ls: Ws(), +j: Nat, +c: Nt.Ins, +r: Nt.Res, +res: Nt.Res, +ls2: Ws(), +t: Nt.State, +run: {r == Nt.Ins.run(1n+q, c, ls2, t, fs) : Nt.Res},
  +w1: Nt.Wd, +b1: Bool, +tst: {Nt.State.test(t, Nt.Test.none{}, Rt.Plus(Rt.L(j), Rt.N(0n)), Sl.Exp.any(), ls2) == Some{b1} : Maybe<&2, Bool>}, +gt1: {Nt.State.exp(t, Rt.L(j), ls2) == Some{w1} : Maybe<&2, Nt.Wd>}, +e: {Nt.Res.ret{w1, t} == res : Nt.Res},
  +len: {Nv.Wds.length(ls2) == 4n+Nv.Wds.length(ls) : Nat}, +ext: Hp.Ex(Ws(), us => {ls2 == Lo.app(ls, us) : Ws()}), told: Told(y, s, m, g, xs, z, ss, a, res)) -> Ends(y, s, q, big, fs, m, g, xs, z, ss, a, ls, j, c, r):
  match told:
    case Inl{Tuple{+t2, +e2}}:
      +ew = {Ho.ret.word(w1, t, Nt.Status.memory(), t2, Equal.trans(Nt.Res, Nt.Res.ret{w1, t}, res, Nt.Res.ret{Nt.Status.memory(), t2}, e, e2)) : {w1 == Nt.Status.memory() : Nt.Wd}}
      no.sum(Ends(y, s, q, big, fs, m, g, xs, z, ss, a, ls, j, c, r), t, j, ls2, 1n, b1, (%ew : {Nt.State.exp(t, Rt.L(j), ls2) == Some{_} : Maybe<&2, Nt.Wd>}; gt1), tst)
    case Inr{Tuple{+b, Tuple{+m3, Tuple{+r3, Tuple{+h, Tuple{+w, Tuple{+end, Tuple{+e2, Tuple{ends, Tuple{le, new}}}}}}}}}}:
      +t2 = {Cr.St(m3, Hp.Regs.keep(r3, w), h) : Nt.State}
      +ee = {Equal.trans(Nt.Res, Nt.Res.ret{w1, t}, res, Nt.Res.ret{Nt.Wd.adr{b}, t2}, e, e2) : {Nt.Res.ret{w1, t} == Nt.Res.ret{Nt.Wd.adr{b}, t2} : Nt.Res}}
      +ew = {Ho.ret.word(w1, t, Nt.Wd.adr{b}, t2, ee) : {w1 == Nt.Wd.adr{b} : Nt.Wd}}
      +et = {Ho.ret.state(w1, t, Nt.Wd.adr{b}, t2, ee) : {t == t2 : Nt.State}}
      Inr{Inr{(ls2, (b, (m3, (r3, (h, (w, (end, ((%et : {r == Nt.Ins.run(1n+q, c, ls2, _, fs) : Nt.Res}; run), (ends, (le, (new, ((%et : {Nt.State.exp(_, Rt.L(j), ls2) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}; (%ew : {Nt.State.exp(t, Rt.L(j), ls2) == Some{_} : Maybe<&2, Nt.Wd>}; gt1)), (len, ext)))))))))))))}}

def ways.of(+y: Rt.Layout, +s: Ss.Slots, +q: Nat, +big: Nat, +fs: Cr.Fs(), +m: Ws(), +g: Hp.Eng, +xs: Sp.Tree, +z: Sp.Tree, +ss: Th.Seens(), +a: Nat, +ls: Ws(), +j: Nat, +c: Nt.Ins, +r: Nt.Res, +res: Nt.Res, told: Told(y, s, m, g, xs, z, ss, a, res),
  h: Wa.Way(q, big, Nt.Status.memory(), c, Short(j), res, fs, ls, 4n, r)) -> Ends(y, s, q, big, fs, m, g, xs, z, ss, a, ls, j, c, r):
  match h:
    case Inl{short}:
      Inl{short}
    case Inr{Inl{Tuple{+t, Tuple{+e, +run}}}}:
      Inr{Inl{(t, Equal.trans(Nt.Res, r, res, Nt.Res.ret{Nt.Status.memory(), t}, run, e))}}
    case Inr{Inr{Tuple{+ls2, Tuple{+t, Tuple{+run, Tuple{Inl{Tuple{+tst, Tuple{+w1, Tuple{+gt1, +e}}}}, Tuple{+len, +ext}}}}}}}:
      hole.of(y, s, q, big, fs, m, g, xs, z, ss, a, ls, j, c, r, res, ls2, t, run, w1, True{}, tst, gt1, e, len, ext, told)
    case Inr{Inr{Tuple{+ls2, Tuple{+t, Tuple{+run, Tuple{Inr{Tuple{+tst, Tuple{+w1, Tuple{+gt1, +e}}}}, Tuple{+len, +ext}}}}}}}:
      hole.of(y, s, q, big, fs, m, g, xs, z, ss, a, ls, j, c, r, res, ls2, t, run, w1, False{}, tst, gt1, e, len, ext, told)

def run.of(+y: Rt.Layout, +s: Ss.Slots, +q: Nat, +big: Nat, +fs: Cr.Fs(), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +xs: Sp.Tree, +z: Sp.Tree, +ss: Th.Seens(), +a: Nat, +ls: Ws(), +e: Nat, +c: Nt.Ins, h: Cd.Ends(res => Told(y, s, m, g, xs, z, ss, a, res), Cd.Code(Sp.Tree.count(xs), s, e, Short(4n+Sp.Tree.count(xs))), big, ls, Cr.St(m, r, g), fs)) ->
  Ends(y, s, q, big, fs, m, g, xs, z, ss, a, ls, 4n+Sp.Tree.count(xs), c, Nt.Ins.run(1n+q, Cd.Code(Sp.Tree.count(xs), s, e, c), ls, Cr.St(m, r, g), fs)):
  (+res, (does, told)) = h
  +n = Sp.Tree.count(xs)
  +d = Short(4n+n)
  +v = Nt.Status.memory()
  +x = Fi.Whole(n, s, e)
  %Equal.sym(Nt.Ins, Cd.Code(n, s, e, c), Ho.fill(x, v, c), Fi.collect(n, s, e, c)) : Ends(y, s, q, big, fs, m, g, xs, z, ss, a, ls, 4n+n, c, Nt.Ins.run(1n+q, _, ls, Cr.St(m, r, g), fs))
  ways.of(y, s, q, big, fs, m, g, xs, z, ss, a, ls, 4n+n, c, Nt.Ins.run(1n+q, Ho.fill(x, v, c), ls, Cr.St(m, r, g), fs), res, told,
    (%Fi.collect.depth(n, s, e) : Wa.Way(q, big, v, c, d, res, fs, ls, _, Nt.Ins.run(1n+q, Ho.fill(x, v, c), ls, Cr.St(m, r, g), fs));
      Wa.walk(x, big, q, v, c, d, res, fs, ls, Cr.St(m, r, g), (%Fi.collect(n, s, e, d) : D.Does(_, big, ls, Cr.St(m, r, g), fs, res); does))))

# LEMMA: collect.run with 1 + q steps, for any q. k: those that are enough for the collector
def run(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +ws: Ws(), +xs: Sp.Tree, +z: Sp.Tree, +ss: Th.Seens(), +sl: T.Slots(), +a: Nat, +f: Nt.Fn, +e: Nat, +c: Nt.Ins,
  +heap: Ck.Heap(y, r, g, new, old, k), +px: Ak.Pure(xs), +pz: Ak.Pure(z), +flats: Ah.Flats(m, Hp.Eng.max(g)), +hx: Ah.Holds.all(xs, m, new, old, ws), +hz: Ah.Holds(z, m, new, old, Sp.Regs.next(r)), +t: Ct.Table(s, ss, sl, m, new, old), +room: Ct.Room(y, s, Sp.Tree.count(xs)), +small: Sp.Le(Nat.add(e, a), U32.to_nat(Ft.Ask.wide())), +q: Nat) ->
  Ends(y, s, q, 4n+k, fs, m, g, xs, z, ss, Nat.add(e, a), Cl.Ls(ws, a, f), 4n+Sp.Tree.count(xs), c, Nt.Ins.run(1n+q, Cd.Code(Sp.Tree.count(xs), s, e, c), Cl.Ls(ws, a, f), Cr.St(m, r, g), fs)):
  +n = Sp.Tree.count(xs)
  run.of(y, s, q, 4n+k, fs, m, r, g, xs, z, ss, Nat.add(e, a), Cl.Ls(ws, a, f), e, c,
    Ct.collect.run(res => Told(y, s, m, g, xs, z, ss, Nat.add(e, a), res), y, s, k, fs, core, m, r, g, new, old, ws, xs, z, ss, sl, a, f, e, Short(4n+n), heap, px, pz, flats, hx, hz, t, room, small,
      +t => _ => Inl{(t, {==})}, told.goes(y, s, 4n+k, fs, m, g, xs, z, ss, Nat.add(e, a), Cl.Ls(ws, a, f), n, Cl.len.ls(ws, a, f, n, Cp.all.count(xs, m, new, old, ws, hx)))))
