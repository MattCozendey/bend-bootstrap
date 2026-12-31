# roles: Rt.collect of a main
# ===========================
#
# While the program runs, Reg.next is the mark. The function of a main for Rt.collect takes it off, collects (collect_talk.bend) and puts
# it back. So the program goes on with the same trees, the same slots and a mark again.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_steps.bend as Sg
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Lo
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_core.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_alloc.bend as Al
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../slots.bend as Ss
import ../collect.bend as Co
import ../main.bend as Ma
import ./slots_table.bend as T
import ./talk_held.bend as Th
import ./talk_slots.bend as Ts
import ./slots_free.bend as Fe
import ./collect_run.bend as Cr
import ./collect_heap.bend as Ch
import ./collect_mid.bend as Cm
import ./collect_keeps.bend as Ck
import ./collect_does.bend as Cd
import ./collect_role.bend as Cl
import ./collect_start.bend as Cs
import ./collect_table.bend as Ct
import ./collect_pure.bend as Cp
import ./collect_talk.bend as Ck2
import ./collect_bottom.bend as Cb
import ./collect_mark.bend as Mk
import ./code_hole.bend as Ho
import ./collect_any.bend as An

def Ws() -> Data:
  List<&2, Nt.Wd>

def Nil.tree() -> Sp.Tree:
  Sp.Tree.leaf{Nt.Wd.nil{}}

# What a main has after it
# ------------------------

# the words from 2 up to the slots are as they were, but for the one at 28 (Ma.Carry.at)
def Others(+s: Ss.Slots, +m: Ws(), +n: Ws()) -> Data:
  Sp.And({Hp.Mem.words(26n, n, 2n) == Hp.Mem.words(26n, m, 2n) : Ws()}, {Hp.Mem.words(Nat.sub(Ss.Slots.values(s), 29n), n, 29n) == Hp.Mem.words(Nat.sub(Ss.Slots.values(s), 29n), m, 29n) : Ws()})

def Has(+y: Rt.Layout, +s: Ss.Slots, +m0: Ws(), +g0: Hp.Eng, +xs: Sp.Tree, +ss: Th.Seens(), +a: Nat, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +cs: Ch.Spots(), +sl: T.Slots(), +ws: Ws(), +c: Nat, +k: Nat) -> Data:
  Sp.And(Sp.Regs.fit(y, r, Nil{}, cs), Sp.And({Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(En.Grown(g0, g), Sp.And(Sp.Regs.room(r, a), Sp.And(Ck.Spans(r), Sp.And(Ah.Flats(m, Hp.Eng.max(g0)),
    Sp.And(Ah.Holds.all(xs, m, Nil{}, cs, ws), Sp.And(Ck2.Table(s, ss, sl, m, Nil{}, cs), Sp.And(Others(s, m0, m), Sp.And({Nt.Mem.get(m, 28n) == Nt.Wd.num{c} : Nt.Wd}, Sp.And(Sp.Le(c, U32.to_nat(Sp.Ask.most())), Sp.And({Sp.Regs.next(r) == Nt.Wd.adr{k} : Nt.Wd}, Sp.Le(k, Hp.Regs.lim(r)))))))))))))))

# the function f goes on with the words ws, and q steps are left
def Goes(+y: Rt.Layout, +s: Ss.Slots, +q: Nat, +fs: Cr.Fs(), +m0: Ws(), +g0: Hp.Eng, +xs: Sp.Tree, +ss: Th.Seens(), +a: Nat, +f: Nt.Fn, +res: Nt.Res) -> Data:
  Hp.Ex(Ws(), m => Hp.Ex(Sp.Regs, r => Hp.Ex(Hp.Eng, g => Hp.Ex(Ch.Spots(), cs => Hp.Ex(T.Slots(), sl => Hp.Ex(Ws(), ws => Hp.Ex(Nat, c => Hp.Ex(Nat, k =>
    Sp.And({res == Sp.Wd.run(q, Nt.Wd.hdr{0n, f}, ws, Cr.St(m, r, g), fs) : Nt.Res}, Has(y, s, m0, g0, xs, ss, a, m, r, g, cs, sl, ws, c, k))))))))))

# a run of p steps comes short, where big steps are enough; or there is no more memory; or f goes on
def Ends(+y: Rt.Layout, +s: Ss.Slots, +p: Nat, +big: Nat, +fs: Cr.Fs(), +m0: Ws(), +g0: Hp.Eng, +xs: Sp.Tree, +ss: Th.Seens(), +a: Nat, +f: Nt.Fn, +res: Nt.Res) -> Data:
  Sp.Alt(Sp.And({res == Nt.Res.more{} : Nt.Res}, Sp.Lt(p, big)), Sp.Alt(Hp.Ex(Nt.State, t => {res == Nt.Res.ret{Nt.Status.memory(), t} : Nt.Res}),
    Hp.Ex(Nat, q => Sp.And({p == 1n+q : Nat}, Goes(y, s, q, fs, m0, g0, xs, ss, a, f, res)))))

# The word Carry.at
# -----------------

def places(-y: Rt.Layout, -s: Ss.Slots, -n: Nat, h: Ck2.Room(y, s, n)) -> Sp.Le(Nat.add(Ss.Slots.most(s), Ss.Slots.values(s)), Rt.Layout.start(y)):
  (_, (p, _)) = h
  p

# the slots are past the words with numbers
def out(s: Ss.Slots, +lo: Sp.Le(39n, Ss.Slots.states(s))) -> Fe.Out(28n, Ss.Slots.states(s), Ss.Slots.most(s)):
  match s lo:
    case Ss.Slots{+a, +c} +lo:
      +l = K.le.trans(29n, 39n, a, {==}, lo)
      ({==}, (Inl{l}, Inl{K.le.trans(29n, a, Nat.add(a, c), l, K.le.add(a, c))}))

def values.low(s: Ss.Slots, +lo: Sp.Le(39n, Ss.Slots.states(s))) -> Sp.Le(39n, Ss.Slots.values(s)):
  match s lo:
    case Ss.Slots{+a, +c} +lo:
      K.le.trans(39n, a, Nat.add(a, c), lo, K.le.add(a, c))

def others.of(+s: Ss.Slots, +lo: Sp.Le(39n, Ss.Slots.values(s)), +m: Ws(), +n: Ws(), +w: Nt.Wd, +h: Ck.Lows(s, m, n)) -> Others(s, m, Nt.Wds.set(n, 28n, w)):
  +v = Ss.Slots.values(s)
  +k = Nat.sub(v, 29n)
  +n2 = Nt.Wds.set(n, 28n, w)
  +e = {K.le.sub(29n, v, K.le.trans(29n, 39n, v, {==}, lo)) : {Nat.add(29n, k) == v : Nat}}
  +le = {(%Equal.trans(Nat, Nat.add(k, 29n), Nat.add(29n, k), v, K.add.comm(k, 29n), e) : Sp.Le(Nat.add(k, 29n), _); K.le.refl(Nat.add(k, 29n))) : Sp.Le(Nat.add(k, 29n), v)}
  (Equal.trans(Ws(), Hp.Mem.words(26n, n2, 2n), Hp.Mem.words(26n, n, 2n), Hp.Mem.words(26n, m, 2n), M.words.low(26n, n, 28n, w, 2n, {==}), Ct.low.part(s, m, n, 0n, 26n, K.le.trans(28n, 39n, v, {==}, lo), h)),
    Equal.trans(Ws(), Hp.Mem.words(k, n2, 29n), Hp.Mem.words(k, n, 29n), Hp.Mem.words(k, m, 29n), M.words.high(k, n, 28n, w, 29n, {==}), Ct.low.part(s, m, n, 27n, k, le, h)))

# the slots, with s given by its parts
def table.set(s: Ss.Slots, +ss: Th.Seens(), +sl: T.Slots(), +m: Ws(), +cs: Ch.Spots(), +w: Nt.Wd, o: Fe.Out(28n, Ss.Slots.states(s), Ss.Slots.most(s)), +k: Ah.Keeps(m, Nil{}, cs, Nt.Wds.set(m, 28n, w), Nil{}, cs), h: Ck2.Table(s, ss, sl, m, Nil{}, cs)) -> Ck2.Table(s, ss, sl, Nt.Wds.set(m, 28n, w), Nil{}, cs):
  match s o h:
    case Ss.Slots{+a, +c} o h:
      Ts.table.set(ss, sl, m, Nil{}, cs, a, c, 28n, w, o, k, h)

# The end of it
# -------------

# the memory m has all that New says, and the mark is set
def has.of(+y: Rt.Layout, +s: Ss.Slots, +lo: Sp.Le(39n, Ss.Slots.states(s)), +so: Sp.Le(39n, Rt.Layout.start(y)), +m0: Ws(), +g0: Hp.Eng, +xs: Sp.Tree, +ss: Th.Seens(), +a: Nat, +d: Nat, +small: Sp.Le(d, U32.to_nat(Sp.Ask.most())), +m: Ws(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +w: Nt.Wd, +g: Hp.Eng, +cs: Ch.Spots(), +sl: T.Slots(), +b: Nat,
  +fit: Sp.Regs.fit(y, Sp.Regs{hp, lim, from, to, top, full, end, w}, Nil{}, cs), pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, ok: En.Engine(g), gr: En.Grown(g0, g), +room: Sp.Le(Nat.add(a, hp), lim), sp: Ck.Spans(Sp.Regs{hp, lim, from, to, top, full, end, w}), +ob: Sp.Le(Rt.Layout.old(y), b), fl: Ah.Flats(m, Hp.Eng.max(g0)),
  hx: Ah.Holds.list(xs, m, Nil{}, cs, b), t: Ck2.Table(s, ss, sl, m, Nil{}, cs), +low: Ck.Lows(s, m0, m)) ->
  Has(y, s, m0, g0, xs, ss, a, Nt.Wds.set(m, 28n, Nt.Wd.num{Mk.Left(d, hp, lim)}), Mk.Regs.marked(hp, lim, from, to, top, full, end, d), g, cs, sl, Hp.Mem.words(Sp.Tree.count(xs), Nt.Wds.set(m, 28n, Nt.Wd.num{Mk.Left(d, hp, lim)}), b), Mk.Left(d, hp, lim), Mk.Mark(d, hp, lim)):
  +c = Mk.Left(d, hp, lim)
  +v = {Nt.Wd.num{c} : Nt.Wd}
  +n = Sp.Tree.count(xs)
  +m1 = Nt.Wds.set(m, 28n, v)
  +hl = K.le.trans(hp, Nat.add(a, hp), lim, L.le.up(a, hp), room)
  +oo = K.le.trans(39n, Rt.Layout.start(y), Rt.Layout.old(y), so, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))
  +k = {Ts.quiet(m, Nil{}, cs, 39n, 28n, v, {==}, {==}, Ts.low.fit(y, Sp.Regs{hp, lim, from, to, top, full, end, w}, Nil{}, cs, 39n, so, oo, fit)) : Ah.Keeps(m, Nil{}, cs, m1, Nil{}, cs)}
  +ew = {M.words.high(n, m, 28n, v, b, K.le.trans(29n, 39n, b, {==}, K.le.trans(39n, Rt.Layout.old(y), b, oo, ob))) : {Hp.Mem.words(n, m1, b) == Hp.Mem.words(n, m, b) : Ws()}}
  (fit, (pg, (ok, (gr, (room, (sp, (Ah.flats.put([v], m, 28n, Hp.Eng.max(g0), {==}, fl), ((%Equal.sym(Ws(), Hp.Mem.words(n, m1, b), Hp.Mem.words(n, m, b), ew) : Ah.Holds.all(xs, m1, Nil{}, cs, _); Ah.keep.all(xs, m, Nil{}, cs, m1, Nil{}, cs, k, Hp.Mem.words(n, m, b), Ah.words.hold(xs, m, Nil{}, cs, b, hx))),
    (table.set(s, ss, sl, m, cs, v, out(s, lo), k, t), (others.of(s, values.low(s, lo), m0, m, v, low), (M.get.same(m, 28n, v), (K.le.trans(c, d, U32.to_nat(Sp.Ask.most()), Mk.left.le(d, hp, lim, hl), small), ({==}, Mk.mark.le(d, hp, lim))))))))))))))

def around.start(+y: Rt.Layout, +r: Sp.Regs, h: Cs.Around(y, r)) -> Sp.Le(Rt.Layout.start(y), Sp.Regs.hp(r)):
  (a, _) = h
  a

def around.end(+y: Rt.Layout, +r: Sp.Regs, h: Cs.Around(y, r)) -> Sp.Le(Sp.Regs.hp(r), Sp.Regs.end(r)):
  (_, (a, _)) = h
  a

def ends.at(-g: Hp.Eng, -end: Nat, h: Cr.Ends(g, end)) -> {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}:
  (e, _) = h
  e

def is.app(ls: Ws(), +xs: Ws(), j: Nat, +w: Nt.Wd, h: Cm.Is(ls, j, w)) -> Cm.Is(Lo.app(ls, xs), j, w):
  match ls j h:
    case Nil{} 0n h:
      K.none.some(Nt.Wd, Cm.Is(Lo.app(Nil{}, xs), 0n, w), w, h)
    case Nil{} 1n+(+p) h:
      K.none.some(Nt.Wd, Cm.Is(Lo.app(Nil{}, xs), 1n+p, w), w, h)
    case Con{_, _} 0n h:
      h
    case Con{_, +rest} 1n+(+p) h:
      is.app(rest, xs, p, w, h)

# the header of the function is still there in the locals that begin with those of Rt.collect
def local.head(+ws: Ws(), +a: Nat, +f: Nt.Fn, +n: Nat, +len: {Nv.Wds.length(ws) == n : Nat}, +ls2: Ws(), pre: Hp.Ex(Ws(), xs => {ls2 == Lo.app(Cl.Ls(ws, a, f), xs) : Ws()})) -> Cm.Is(ls2, 1n+n, Nt.Wd.hdr{0n, f}):
  (+xs, e) = pre
  %Equal.sym(Ws(), ls2, Lo.app(Cl.Ls(ws, a, f), xs), e) : Cm.Is(_, 1n+n, Nt.Wd.hdr{0n, f})
  is.app(Cl.Ls(ws, a, f), xs, 1n+n, Nt.Wd.hdr{0n, f}, Lo.local(ws, n, 1n, [Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}], len))

def goes.at(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +s: Ss.Slots, +lo: Sp.Le(39n, Ss.Slots.states(s)), +so: Sp.Le(39n, Rt.Layout.start(y)), +q: Nat, +fs: Cr.Fs(), +m0: Ws(), +g0: Hp.Eng, +xs: Sp.Tree, +ss: Th.Seens(), +a: Nat, +f: Nt.Fn, +u: Nat, +d: Nat, +ed: {Nt.Mem.get(m0, 28n) == Nt.Wd.num{d} : Nt.Wd}, +small: Sp.Le(d, U32.to_nat(Sp.Ask.most())),
  +ls: Ws(), +b: Nat, +iw: Cm.Is(ls, 4n+Sp.Tree.count(xs), Nt.Wd.adr{b}), +ih: Cm.Is(ls, 1n+Sp.Tree.count(xs), Nt.Wd.hdr{0n, f}), +m: Ws(), r: Sp.Regs, +g: Hp.Eng, +w: Nt.Wd, +end: Nat, +ends: Cr.Ends(g, end), +le: Sp.Le(Nat.add(Sp.Tree.count(xs), b), end), h: Ck2.New(y, s, m0, g0, xs, Nil.tree(), ss, a, m, r, g, w, b)) ->
  Cd.Ends(res => Goes(y, s, q, fs, m0, g0, xs, ss, a, f, res), Ma.Collect.on(u, Sp.Tree.count(xs), Rt.L(4n+Sp.Tree.count(xs))), q, ls, Cr.St(m, Hp.Regs.keep(r, w), g), fs):
  match r h:
    case Sp.Regs{+hp, +lim, +from, +to, +tp, +full, +en, _} Tuple{+cs, Tuple{+sl, Tuple{+fit, Tuple{+pg, Tuple{+ok, Tuple{+gr, Tuple{Tuple{+room, _}, Tuple{Tuple{+sp, +ob}, Tuple{+fl, Tuple{+hx, Tuple{_, Tuple{+t, Tuple{+low, _}}}}}}}}}}}}}:
      +n = Sp.Tree.count(xs)
      +c = Mk.Left(d, hp, lim)
      +m1 = Nt.Wds.set(m, 28n, Nt.Wd.num{c})
      +r0 = {Sp.Regs{hp, lim, from, to, tp, full, en, w} : Sp.Regs}
      +r1 = Mk.Regs.marked(hp, lim, from, to, tp, full, en, d)
      +ar = {Cs.around.of(y, fine, r0, Nil{}, cs, fit) : Cs.Around(y, r0)}
      +he = around.end(y, r0, ar)
      +l32 = {K.le.trans(32n, 39n, en, {==}, K.le.trans(39n, Rt.Layout.start(y), en, so, K.le.trans(Rt.Layout.start(y), hp, en, around.start(y, r0, ar), he))) : Sp.Le(32n, en)}
      +e2 = {(pg, En.cap.of(g, en, ok, pg)) : Cr.Ends(g, en)}
      +ee = {Equal.trans(Nat, end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), en, ends.at(g, end, ends), Equal.sym(Nat, en, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), pg)) : {end == en : Nat}}
      +v = Ss.Slots.values(s)
      +dd = {Equal.trans(Nt.Wd, Nt.Mem.get(m, 28n), Nt.Mem.get(m0, 28n), Nt.Wd.num{d}, Ct.low.word(s, m0, m, 26n, K.le.trans(29n, 39n, v, {==}, values.low(s, lo)), low), ed) : {Nt.Mem.get(m, 28n) == Nt.Wd.num{d} : Nt.Wd}}
      +wz = Hp.Mem.words(n, m1, b)
      (Sp.Wd.run(q, Nt.Wd.hdr{0n, f}, wz, Cr.St(m1, r1, g), fs),
        (Mk.mark.set(q, ls, m, hp, lim, from, to, tp, full, en, w, g, fs, Sp.Wd.run(q, Nt.Wd.hdr{0n, f}, wz, Cr.St(m1, r1, g), fs), Co.Go.on(u, n, Rt.L(4n+n)), d, e2, l32, dd, small, he,
            Mk.go.on(q, u, n, ls, m1, r1, g, fs, en, e2, b, Nt.Wd.hdr{0n, f}, (%ee : Sp.Le(Nat.add(n, b), _); le), iw, ih)),
          (m1, (r1, (g, (cs, (sl, (wz, (c, (Mk.Mark(d, hp, lim), ({==},
            has.of(y, s, lo, so, m0, g0, xs, ss, a, d, small, m, hp, lim, from, to, tp, full, en, w, g, cs, sl, b, fit, pg, ok, gr, room, sp, ob, fl, hx, t, low))))))))))))

# The function
# ------------

def nil.next(+m: Ws(), r: Sp.Regs, +new: Ch.Spots(), +old: Ch.Spots()) -> Ah.Holds(Nil.tree(), m, new, old, Sp.Regs.next(Hp.Regs.keep(r, Nt.Wd.nil{}))):
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      Inl{({==}, {==})}

def heap.keep(+y: Rt.Layout, +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +k: Nat, +w: Nt.Wd, h: Ck.Heap(y, r, g, new, old, k)) -> Ck.Heap(y, Hp.Regs.keep(r, w), g, new, old, k):
  (fine, (fit, (pg, more))) = h
  (fine, (Al.fit.keep(y, r, new, old, w, fit), (Equal.trans(Nat, Sp.Regs.end(Hp.Regs.keep(r, w)), Sp.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), Al.end.keep(r, w), pg), more)))

def heap.fine(-y: Rt.Layout, -r: Sp.Regs, -g: Hp.Eng, -new: Ch.Spots(), -old: Ch.Spots(), -k: Nat, h: Ck.Heap(y, r, g, new, old, k)) -> Sp.Layout.fine(y):
  (f, _) = h
  f

# the code of the function for n words
def Code(+u: Nat, +s: Ss.Slots, +n: Nat) -> Nt.Ins:
  Ma.Mark.off(Cd.Code(n, s, 0n, Ma.Collect.on(u, n, Rt.L(4n+n))))

def mark.off(+c: Nt.Ins, +p: Nat, +ls: Ws(), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +fs: Cr.Fs()) -> {Nt.Ins.run(p, Ma.Mark.off(c), ls, Cr.St(m, r, g), fs) == Nt.Ins.run(p, c, ls, Cr.St(m, Hp.Regs.keep(r, Nt.Wd.nil{}), g), fs) : Nt.Res}:
  %Hp.set.next(m, r, g, Nt.Wd.nil{}) : {Nt.Ins.run(p, Ma.Mark.off(c), ls, Cr.St(m, r, g), fs) == Nt.Ins.run(p, c, ls, _, fs) : Nt.Res}
  Ho.set.step(p, Nt.Reg.next(), Rt.W(Nt.Wd.nil{}), c, ls, Cr.St(m, r, g), fs, Nt.Wd.nil{}, {==})

# the function runs as the code of its collection, without the mark
def fn.code(+s: Ss.Slots, +p: Nat, +fs: Cr.Fs(), +u: Nat, +n: Nat, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n)}) == Some{Rt.Def(Sl.Rt.collect(n), 2n+n, Code(u, s, n))} : Maybe<&2, Nt.Fun>}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +ws: Ws(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn) ->
  {Sp.Fn.run(p, Nt.Fn.rt{Sl.Rt.collect(n)}, Cl.Ls(ws, a, f), Cr.St(m, r, g), fs) == Nt.Ins.run(p, Cd.Code(n, s, 0n, Ma.Collect.on(u, n, Rt.L(4n+n))), Cl.Ls(ws, a, f), Cr.St(m, Hp.Regs.keep(r, Nt.Wd.nil{}), g), fs) : Nt.Res}:
  +ls = Cl.Ls(ws, a, f)
  Equal.trans(Nt.Res, Sp.Fn.run(p, Nt.Fn.rt{Sl.Rt.collect(n)}, ls, Cr.St(m, r, g), fs), Nt.Ins.run(p, Code(u, s, n), ls, Cr.St(m, r, g), fs), Nt.Ins.run(p, Cd.Code(n, s, 0n, Ma.Collect.on(u, n, Rt.L(4n+n))), ls, Cr.St(m, Hp.Regs.keep(r, Nt.Wd.nil{}), g), fs),
    Sg.fun.code(Rt.Def(Sl.Rt.collect(n), 2n+n, Code(u, s, n)), p, ls, Cr.St(m, r, g), fs, found, (%Equal.sym(Nat, Nv.Wds.length(ls), 2n+n, Cl.len.ls(ws, a, f, n, len)) : {Nat.is_eq(2n+n, _) == True{} : Bool}; K.eq.refl(n))),
    mark.off(Cd.Code(n, s, 0n, Ma.Collect.on(u, n, Rt.L(4n+n))), p, ls, m, r, g, fs))

def goes.run(-P: Nt.Res -> Data, +c: Nt.Ins, +q: Nat, +ls: Ws(), +t: Nt.State, +fs: Cr.Fs(), +run: Nt.Res, +e: {run == Nt.Ins.run(1n+q, c, ls, t, fs) : Nt.Res}, h: Cd.Ends(P, c, q, ls, t, fs)) -> P(run):
  (+res, (does, p)) = h
  %Equal.sym(Nt.Res, run, res, Equal.trans(Nt.Res, run, Nt.Ins.run(1n+q, c, ls, t, fs), res, e, D.does.ok(c, q, ls, t, fs, res, does))) : P(_)
  p

# what comes after the collection
def ends.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +s: Ss.Slots, +lo: Sp.Le(39n, Ss.Slots.states(s)), +so: Sp.Le(39n, Rt.Layout.start(y)), +q: Nat, +big: Nat, +fs: Cr.Fs(), +m: Ws(), +g: Hp.Eng, +ws: Ws(), +xs: Sp.Tree, +len: {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat}, +ss: Th.Seens(), +a: Nat, +f: Nt.Fn, +u: Nat, +d: Nat,
  +ed: {Nt.Mem.get(m, 28n) == Nt.Wd.num{d} : Nt.Wd}, +small: Sp.Le(d, U32.to_nat(Sp.Ask.most())), +run: Nt.Res, h: An.Ends(y, s, q, big, fs, m, g, xs, Nil.tree(), ss, a, Cl.Ls(ws, a, f), 4n+Sp.Tree.count(xs), Ma.Collect.on(u, Sp.Tree.count(xs), Rt.L(4n+Sp.Tree.count(xs))), run)) -> Ends(y, s, 1n+q, 1n+big, fs, m, g, xs, ss, a, f, run):
  match h:
    case Inl{short}:
      Inl{short}
    case Inr{Inl{stop}}:
      Inr{Inl{stop}}
    case Inr{Inr{Tuple{+ls2, Tuple{+b, Tuple{+m3, Tuple{+r3, Tuple{+h, Tuple{+w, Tuple{+end, Tuple{+e, Tuple{+ends, Tuple{+le, Tuple{new, Tuple{+iw, Tuple{_, +pre}}}}}}}}}}}}}}}:
      +n = Sp.Tree.count(xs)
      Inr{Inr{(q, ({==}, goes.run(res => Goes(y, s, q, fs, m, g, xs, ss, a, f, res), Ma.Collect.on(u, n, Rt.L(4n+n)), q, ls2, Cr.St(m3, Hp.Regs.keep(r3, w), h), fs, run, e,
        goes.at(y, fine, s, lo, so, q, fs, m, g, xs, ss, a, f, u, d, ed, small, ls2, b, iw, local.head(ws, a, f, n, len, ls2, pre), m3, r3, h, w, end, ends, le, new))))}}

# LEMMA: Rt.collect of a main with any number p of steps (collect_main.bend finds it, and Core)
def run(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +u: Nat, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +ws: Ws(), +xs: Sp.Tree, +ss: Th.Seens(), +sl: T.Slots(), +a: Nat, +f: Nt.Fn, +d: Nat,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(Sp.Tree.count(xs))}) == Some{Co.Fun.collect(u, s, i => 0n, c => Ma.Mark.off(c), v => i => e => Ma.Collect.on(v, i, e), Sp.Tree.count(xs))} : Maybe<&2, Nt.Fun>},
  +heap: Ck.Heap(y, r, g, new, old, k), +px: Ak.Pure(xs), +flats: Ah.Flats(m, Hp.Eng.max(g)), +hx: Ah.Holds.all(xs, m, new, old, ws), +t: Ck2.Table(s, ss, sl, m, new, old), +room: Ck2.Room(y, s, Sp.Tree.count(xs)), +lo: Sp.Le(39n, Ss.Slots.states(s)), +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())),
  +ed: {Nt.Mem.get(m, 28n) == Nt.Wd.num{d} : Nt.Wd}, +small: Sp.Le(d, U32.to_nat(Sp.Ask.most())), p: Nat) ->
  Ends(y, s, p, 5n+k, fs, m, g, xs, ss, a, f, Sp.Fn.run(p, Nt.Fn.rt{Sl.Rt.collect(Sp.Tree.count(xs))}, Cl.Ls(ws, a, f), Cr.St(m, r, g), fs)):
  match p:
    case 0n:
      +n = Sp.Tree.count(xs)
      Inl{(fn.code(s, 0n, fs, u, n, found, m, r, g, ws, Cp.all.count(xs, m, new, old, ws, hx), a, f), {==})}
    case 1n+(+q):
      +n = Sp.Tree.count(xs)
      +v = Ss.Slots.values(s)
      +so = {K.le.trans(39n, v, Rt.Layout.start(y), values.low(s, lo), K.le.trans(v, Nat.add(Ss.Slots.most(s), v), Rt.Layout.start(y), L.le.up(Ss.Slots.most(s), v), places(y, s, n, room))) : Sp.Le(39n, Rt.Layout.start(y))}
      +c = Ma.Collect.on(u, n, Rt.L(4n+n))
      +len = {Cp.all.count(xs, m, new, old, ws, hx) : {Nv.Wds.length(ws) == n : Nat}}
      +nil = {Nt.Wd.nil{} : Nt.Wd}
      +r0 = Hp.Regs.keep(r, nil)
      %Equal.sym(Nt.Res, Sp.Fn.run(1n+q, Nt.Fn.rt{Sl.Rt.collect(n)}, Cl.Ls(ws, a, f), Cr.St(m, r, g), fs), Nt.Ins.run(1n+q, Cd.Code(n, s, 0n, c), Cl.Ls(ws, a, f), Cr.St(m, r0, g), fs), fn.code(s, 1n+q, fs, u, n, found, m, r, g, ws, len, a, f)) :
        Ends(y, s, 1n+q, 5n+k, fs, m, g, xs, ss, a, f, _)
      ends.of(y, heap.fine(y, r, g, new, old, k, heap), s, lo, so, q, 4n+k, fs, m, g, ws, xs, len, ss, a, f, u, d, ed, small, Nt.Ins.run(1n+q, Cd.Code(n, s, 0n, c), Cl.Ls(ws, a, f), Cr.St(m, r0, g), fs),
        An.run(y, s, k, fs, core, m, r0, g, new, old, ws, xs, Nil.tree(), ss, sl, a, f, 0n, c, heap.keep(y, r, g, new, old, k, nil, heap), px, {==}, flats, hx, nil.next(m, r, new, old), t, room, Ft.wide.up(a, ask), q))
