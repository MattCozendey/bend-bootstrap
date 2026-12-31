# roles: Rt.alloc of a role
# =========================
#
# The function gives a row at Reg.hp when it fits (row_free.bend), and else runs the one that collects (collect_role.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../Compiler/Runtime/proofs/gc_major.bend as Mj
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as By
import ../../../../Compiler/Runtime/proofs/gc_tidy.bend as Ti
import ../../../../Compiler/Runtime/proofs/gc_core.bend as Gc
import ../slots.bend as Ss
import ../collect.bend as Co
import ./row_free.bend as Rf
import ./collect_run.bend as Cr
import ./collect_heap.bend as Ch
import ./collect_keeps.bend as Ck
import ./collect_role.bend as Cl

def Ws() -> Data:
  List<&2, Nt.Wd>

def Alloc(+q: Nat, +b: Nat, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +fs: Cr.Fs()) -> Nt.Res:
  Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{b}], Cr.St(m, r, g), fs)

def Collect(+q: Nat, +b0: Nat, +b: Nat, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +fs: Cr.Fs()) -> Nt.Res:
  Sp.Fn.run(q, Nt.Fn.rt{Co.Code.alloc(b0)}, [Nt.Wd.num{b}], Cr.St(m, r, g), fs)

def Found(+fs: Cr.Fs(), +b0: Nat, +y: Rt.Layout) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Co.Fun.start(b0, y)} : Maybe<&2, Nt.Fun>}

# The first row of all
# --------------------

# no cell is there: the nursery starts at its start, and no slot was used
def first.run(+q: Nat, +b0: Nat, +y: Rt.Layout, +fs: Cr.Fs(), +found: Found(fs, b0, y), +b: Nat, +m: Ws(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +lt: Sp.Le(1n+hp, Rt.Layout.start(y)), +l32: Sp.Le(32n, end)) ->
  {Alloc(1n+q, b, m, Sp.Regs{hp, lim, from, to, top, full, end, next}, g, fs) == Collect(q, b0, b, Nt.Wds.set(m, Ss.Used.at(), Nt.Wd.num{0n}), Sp.Regs{Rt.Layout.start(y), lim, Nt.Wd.adr{Rt.Layout.old(y)}, Nt.Wd.adr{0n}, top, 0n, end, next}, g, fs) : Nt.Res}:
  +st = Rt.Layout.start(y)
  +r1 = {Sp.Regs{st, lim, Nt.Wd.adr{Rt.Layout.old(y)}, Nt.Wd.adr{0n}, top, 0n, end, next} : Sp.Regs}
  +m1 = Nt.Wds.set(m, 31n, Nt.Wd.num{0n})
  D.fun.run(Co.Fun.start(b0, y), q, [Nt.Wd.num{b}], Cr.St(m, Sp.Regs{hp, lim, from, to, top, full, end, next}, g), fs, Collect(q, b0, b, m1, r1, g, fs), found, {==},
    Inl{(O.lt.yes(hp, st, lt), (Nt.Wd.adr{st}, ({==}, (Nt.Wd.adr{Rt.Layout.old(y)}, ({==}, (Nt.Wd.adr{0n}, ({==}, (Nt.Wd.adr{0n}, ({==}, (31n, (Nt.Wd.num{0n}, (Cr.St(m1, r1, g), ({==}, ({==}, (O.store(m, r1, g, end, 31n, Nt.Wd.num{0n}, pg, l32, {==}), ([Nt.Wd.num{b}], ({==}, {==})))))))))))))))))})

# It does not fit
# ---------------

def test.no(-x: Maybe<&2, Nt.Wd>, -z: Maybe<&2, Nt.Wd>, +sum: Nat, +end: Nat, e: {x == Some{Nt.Wd.adr{sum}} : Maybe<&2, Nt.Wd>}, g: {z == Some{Nt.Wd.adr{end}} : Maybe<&2, Nt.Wd>}, le: Sp.Le(end, sum)) -> {Nt.Exp.test.run(Nt.Test.lt{}, x, z) == Some{False{}} : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, x, Some{Nt.Wd.adr{sum}}, e) : {Nt.Exp.test.run(Nt.Test.lt{}, _, z) == Some{False{}} : Maybe<&2, Bool>}
  %Equal.sym(Maybe<&2, Nt.Wd>, z, Some{Nt.Wd.adr{end}}, g) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.adr{sum}}, _) == Some{False{}} : Maybe<&2, Bool>}
  O.lt.no(sum, end, le)

def Sum(+b: Nat, +hp: Nat) -> Nat:
  Nat.add(Sp.Alloc.words(b), hp)

def late.at(+q: Nat, +b0: Nat, +y: Rt.Layout, +fs: Cr.Fs(), +found: Found(fs, b0, y), +b: Nat, +few: Sp.Le(b, Rt.Layout.input(y)), +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +m: Ws(), +hp: Nat, +lim: Nat, +u: Nat, +to: Nt.Wd, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng,
  +at: Sp.Le(Rt.Layout.start(y), hp), +ut: Sp.Le(u, t), +ft: {Nt.Nat.fits(t) == True{} : Bool}, +fs0: {Nt.Nat.fits(Sum(b, hp)) == True{} : Bool}, +le: Sp.Le(Rf.Rows.at(y, Nat.sub(t, u)), Sum(b, hp))) ->
  {Alloc(1n+q, b, m, Sp.Regs{hp, lim, Nt.Wd.adr{u}, to, t, full, end, next}, g, fs) == Collect(q, b0, b, m, Sp.Regs{hp, lim, Nt.Wd.adr{u}, to, t, full, end, next}, g, fs) : Nt.Res}:
  +w = Nt.Byte.words(b)
  +r = {Sp.Regs{hp, lim, Nt.Wd.adr{u}, to, t, full, end, next} : Sp.Regs}
  +rows = Rf.Rows.at(y, Nat.sub(t, u))
  +test = test.no(Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{hp}}, Nt.Exp.op.run(Nt.Op.add{}, Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{b}}, Some{Nt.Wd.num{b}}), Some{Nt.Wd.num{w}})),
    Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Nt.Exp.op.run(Nt.Op.span{}, Some{Nt.Wd.adr{t}}, Some{Nt.Wd.adr{u}}), Some{Nt.Wd.num{Co.Rows.few(y)}}), Some{Nt.Wd.adr{Co.Rows.half(y)}}, Some{Nt.Wd.adr{Rt.Layout.lim(y)}}),
    Sum(b, hp), rows, Rf.sum.run(w, b, hp, Sum(b, hp), fs0, K.le.refl(Sum(b, hp))), Rf.rows.run(y, u, t, ut, Rf.fits(Nat.sub(t, u), t, K.sub.le(t, u), ft)), le)
  D.fun.run(Co.Fun.start(b0, y), q, [Nt.Wd.num{b}], Cr.St(m, r, g), fs, Collect(q, b0, b, m, r, g, fs), found, {==},
    Inr{(O.lt.no(hp, Rt.Layout.start(y), at), Inr{(O.less.no(Rt.Layout.input(y), b, few), (Nt.Wd.num{w}, (O.fit.yes(Nt.Wd.num{w}, Nt.Nat.fits(w), Ft.fits.le(w, Sp.Ask.most(), By.sum.one(b, U32.to_nat(Sp.Ask.most()), small))), (Nt.Wd.adr{hp}, ({==},
      Inr{(test, ([Nt.Wd.num{b}], ({==}, {==})))})))))})})

# Both ways
# ---------

# the row is at hp, and all else is as it was
def Free(+y: Rt.Layout, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +b: Nat, +res: Nt.Res) -> Data:
  Sp.And({res == Nt.Res.ret{Nt.Wd.adr{Sp.Regs.hp(r)}, Cr.St(m, Hp.Regs.at(r, Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r))), g)} : Nt.Res}, Sp.And(Sp.Regs.fit(y, Hp.Regs.at(r, Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r))), new, old),
    Sp.And(Sp.Le(Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r)), Sp.Regs.end(r)), Sp.And(Hp.Spots.apart(new, Sp.Regs.hp(r), Nt.Byte.words(b)), Sp.And(Hp.Spots.apart(old, Sp.Regs.hp(r), Nt.Byte.words(b)), Cl.Behind(y, Hp.Regs.at(r, Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r))), b, Sp.Regs.hp(r)))))))

# where Reg.hp and the end of the room are
def Around(+y: Rt.Layout, +r: Sp.Regs) -> Data:
  Sp.And(Sp.Le(Rt.Layout.start(y), Sp.Regs.hp(r)), Sp.And(Sp.Le(Sp.Regs.hp(r), Sp.Regs.end(r)), Sp.And(Sp.Le(Rt.Layout.lim(y), Hp.Regs.most(y, r)), Sp.And(Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)), Sp.Le(Rt.Layout.lim(y), Hp.Regs.lim(r))))))

def around.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), r: Sp.Regs, +new: Ch.Spots(), +old: Ch.Spots(), h: Sp.Regs.fit(y, r, new, old)) -> Around(y, r):
  match r h:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inl{+in}:
      (+e, (fn, (+ho, (+fo, +te)))) = in
      +old1 = {K.le.trans(Rt.Layout.old(y), top, end, Wr.old.le(from, to, old, Rt.Layout.old(y), top, fo), te) : Sp.Le(Rt.Layout.old(y), end)}
      (Wr.fit.le(new, Rt.Layout.start(y), hp, fn), (K.le.trans(hp, Rt.Layout.old(y), end, ho, old1), ((%Equal.sym(Nat, lim, Rt.Layout.lim(y), e) : Sp.Le(Rt.Layout.lim(y), Nat.add(Rt.Layout.spare(y), _)); L.le.up(Rt.Layout.spare(y), Rt.Layout.lim(y))),
        (L.snd(Sp.Le(4n, end), Sp.Le(Nat.add(Rt.Layout.spare(y), lim), end), Ce.end.of(y, fine, Sp.Regs{hp, lim, from, to, top, full, end, next}, new, old, Inl{in})), L.eq.le(Rt.Layout.lim(y), lim, e)))))
    case Sp.Regs{+hp, +lim, +from, +to, +top, _, +end, _} Inr{Tuple{+ol, Tuple{_, Tuple{+fo, Tuple{+x, +te}}}}}:
      +lo = Rt.Layout.old(y)
      +sl = L.le.up(Rt.Layout.spare(y), lim)
      +yo = {K.le.trans(Rt.Layout.lim(y), 1n+Rt.Layout.lim(y), lo, L.le.up(1n, Rt.Layout.lim(y)), Wr.lim.lt(y, fine)) : Sp.Le(Rt.Layout.lim(y), lo)}
      (K.le.trans(Rt.Layout.start(y), lo, hp, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)), Wr.old.le(from, to, old, lo, hp, fo)), (K.le.trans(hp, Nat.add(Rt.Layout.spare(y), lim), end, x, te),
        (K.le.trans(Rt.Layout.lim(y), lo, Nat.add(Rt.Layout.spare(y), lim), yo, K.le.trans(lo, lim, Nat.add(Rt.Layout.spare(y), lim), ol, sl)), (te, K.le.trans(Rt.Layout.lim(y), lo, lim, yo, ol)))))

def with.room(-new: Ch.Spots(), -old: Ch.Spots(), -a: Nat, -n: Nat, -Z: Data, room: Z, h: Sp.And(Sp.Le(Nat.add(2n, Rt.Bottom.frame()), a), Sp.And(Hp.Spots.apart(new, a, n), Hp.Spots.apart(old, a, n)))) -> Sp.And(Hp.Spots.apart(new, a, n), Sp.And(Hp.Spots.apart(old, a, n), Z)):
  (_, (x, o)) = h
  (x, (o, room))

def ask.some(+y: Rt.Layout, +b: Nat, h: Cl.Ask(y, b)) -> Sp.Le(1n, b):
  (_, (s, _)) = h
  s

# 3 words are free behind the row
def room.after(r: Sp.Regs, +b: Nat, +ly: Nat, +some: Sp.Le(1n, b), li: Sp.Le(ly, Hp.Regs.lim(r)), lt: Sp.Le(1n+Sum(b, Sp.Regs.hp(r)), ly)) -> Sp.Regs.room(Hp.Regs.at(r, Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r))), 3n):
  match r li lt:
    case Sp.Regs{+hp, +lim, _, _, _, _, _, _} +li +lt:
      L.lin([Nt.Byte.words(b), b, hp, ly, lim], L.P{L.C{3n}, L.P{L.V{0n}, L.V{2n}}}, L.V{4n}, [L.F{L.C{1n}, L.V{1n}}, L.F{L.C{1n}, L.V{1n}}, L.F{L.P{L.C{1n}, L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.V{1n}}}, L.V{2n}}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}], (some, (some, (lt, (li, Unit{})))), {==})

def room.sum(r: Sp.Regs, +b: Nat, +ly: Nat, li: Sp.Le(ly, Hp.Regs.lim(r)), lt: Sp.Le(1n+Sum(b, Sp.Regs.hp(r)), ly)) -> Sp.Regs.room(r, Sp.Alloc.words(b)):
  match r li lt:
    case Sp.Regs{+hp, +lim, _, _, _, _, _, _} +li +lt:
      K.le.trans(Sum(b, hp), 1n+Sum(b, hp), lim, L.le.up(1n, Sum(b, hp)), K.le.trans(1n+Sum(b, hp), ly, lim, lt, li))

def sum.is(+b: Nat, +hp: Nat) -> {Nat.add(Sp.Alloc.words(b), hp) == Sum(b, hp) : Nat}:
  {==}

def sum.fits(+b: Nat, +hp: Nat, +end: Nat, +cap: Ft.Cap(Sp.Pages.most(), end), +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +he: Sp.Le(hp, end)) -> {Nt.Nat.fits(Sum(b, hp)) == True{} : Bool}:
  Ft.near(Sum(b, hp), end, cap, (%sum.is(b, hp) : Sp.Le(_, Nat.add(U32.to_nat(Sp.Ask.most()), Nat.add(end, end))); Ft.near.sum(Sp.Alloc.words(b), hp, U32.to_nat(Sp.Ask.most()), end, small, he)))

def Goal(+q: Nat, +b0: Nat, +y: Rt.Layout, +fs: Cr.Fs(), +b: Nat, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng) -> Data:
  Sp.Alt(Sp.And(Sp.Le(1n+Sum(b, Sp.Regs.hp(r)), Rt.Layout.lim(y)), {Alloc(1n+q, b, m, r, g, fs) == Nt.Res.ret{Nt.Wd.adr{Sp.Regs.hp(r)}, Cr.St(m, Hp.Regs.at(r, Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r))), g)} : Nt.Res}),
    {Alloc(1n+q, b, m, r, g, fs) == Collect(q, b0, b, m, r, g, fs) : Nt.Res})

def sum.lim(+b: Nat, +hp: Nat, +lim: Nat, +h: Sp.Le(1n+Sum(b, hp), lim)) -> Sp.Le(Nat.add(Nt.Byte.words(b), hp), lim):
  L.lin([Nt.Byte.words(b), b, hp, lim], L.P{L.V{0n}, L.V{2n}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.V{1n}}}, L.V{2n}}}, L.V{3n}}], (h, Unit{}), {==})

def either.of(+q: Nat, +b0: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: Cr.Fs(), +found: Found(fs, b0, y), +b: Nat, +few: Sp.Le(b, Rt.Layout.input(y)), +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +m: Ws(), +hp: Nat, +lim: Nat, +u: Nat, +to: Nt.Wd, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, g: Hp.Eng,
  +at: Sp.Le(Rt.Layout.start(y), hp), +ut: Sp.Le(u, t), +ft: {Nt.Nat.fits(t) == True{} : Bool}, +fs0: {Nt.Nat.fits(Sum(b, hp)) == True{} : Bool}, +fl: {Nt.Nat.fits(Rt.Layout.lim(y)) == True{} : Bool}, o: Sp.Alt(Sp.Le(Rf.Rows.at(y, Nat.sub(t, u)), Sum(b, hp)), Sp.Le(1n+Sum(b, hp), Rf.Rows.at(y, Nat.sub(t, u))))) ->
  Goal(q, b0, y, fs, b, m, Sp.Regs{hp, lim, Nt.Wd.adr{u}, to, t, full, end, next}, g):
  match g o:
    case +g Inl{le}:
      Inr{late.at(q, b0, y, fs, found, b, few, small, m, hp, lim, u, to, t, full, end, next, g, at, ut, ft, fs0, le)}
    case Hp.Eng{+pages, +max, +oks} Inr{+lt}:
      +rows = Rf.Rows.at(y, Nat.sub(t, u))
      +rl = {Rf.rows.lim(y, Nat.sub(t, u), Mj.fine.spare(y, fine)) : Sp.Le(rows, Rt.Layout.lim(y))}
      Inl{(K.le.trans(1n+Sum(b, hp), rows, Rt.Layout.lim(y), lt, rl),
        Rf.row.free(q, b0, y, fs, found, b, few, hp, at, u, t, ut, ft, lt, Rf.fits(rows, Rt.Layout.lim(y), rl, fl), Nt.Wd.adr{lim}, to, [Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], m, pages, max, oks))}

def either.run(+q: Nat, +b0: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: Cr.Fs(), +found: Found(fs, b0, y), +b: Nat, +few: Sp.Le(b, Rt.Layout.input(y)), +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +m: Ws(), r: Sp.Regs, +g: Hp.Eng, sp: Ck.Spans(r), +cap: Ft.Cap(Sp.Pages.most(), Sp.Regs.end(r)), ar: Around(y, r)) -> Goal(q, b0, y, fs, b, m, r, g):
  match r sp cap ar:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Tuple{+e, Tuple{+ut, +te}} +cap Tuple{at, Tuple{+he, Tuple{le, Tuple{me, _}}}}:
      +u = Sp.Wd.place(from)
      +ly = Rt.Layout.lim(y)
      %Equal.sym(Nt.Wd, from, Nt.Wd.adr{u}, e) : Goal(q, b0, y, fs, b, m, Sp.Regs{hp, lim, _, to, top, full, end, next}, g)
      either.of(q, b0, y, fine, fs, found, b, few, small, m, hp, lim, u, to, top, full, end, next, g, at, ut, Ft.below(top, end, cap, te), sum.fits(b, hp, end, cap, small, he), Ft.below(ly, end, cap, K.le.trans(ly, Nat.add(Rt.Layout.spare(y), lim), end, le, me)), M.le.or(Rf.Rows.at(y, Nat.sub(top, u)), Sum(b, hp)))

# LEMMA: Rt.alloc of a role gives a row, in one of the two ways; or there is no more memory
def role.of(+y: Rt.Layout, +b: Nat, +some: Sp.Le(1n, b), +fine: Sp.Layout.fine(y), +s: Ss.Slots, +b0: Nat, +q: Nat, +fs: Cr.Fs(), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +z: Sp.Tree, +vs: Sp.Tree, +ds: Ck.Arrs(), +fit: Sp.Regs.fit(y, r, new, old), ar: Around(y, r),
  late: Cl.RowEnds(y, s, m, g, z, vs, ds, b, Collect(q, b0, b, m, r, g, fs)), o: Goal(q, b0, y, fs, b, m, r, g)) -> Sp.Alt(Free(y, m, r, g, new, old, b, Alloc(1n+q, b, m, r, g, fs)), Cl.RowEnds(y, s, m, g, z, vs, ds, b, Alloc(1n+q, b, m, r, g, fs))):
  (+st, (_, (+lm, (+me, +li)))) = ar
  match o:
    case Inl{Tuple{+lt, run}}:
      +hp = Sp.Regs.hp(r)
      +w = Nt.Byte.words(b)
      +le = {sum.lim(b, hp, Rt.Layout.lim(y), lt) : Sp.Le(Nat.add(w, hp), Rt.Layout.lim(y))}
      +wm = {K.le.trans(Nat.add(w, hp), Rt.Layout.lim(y), Hp.Regs.most(y, r), le, lm) : Sp.Le(Nat.add(w, hp), Hp.Regs.most(y, r))}
      Inl{(run, (Wr.fit.move(y, fine, r, new, old, fit, Nat.add(w, hp), L.le.up(w, hp), wm), (K.le.trans(Nat.add(w, hp), Hp.Regs.most(y, r), Sp.Regs.end(r), wm, me), with.room(new, old, hp, w, Cl.Behind(y, Hp.Regs.at(r, Nat.add(w, hp)), b, hp), Cl.behind.of(y, r, b, room.after(r, b, Rt.Layout.lim(y), some, li, lt), st, room.sum(r, b, Rt.Layout.lim(y), li, lt)), Hp.apart.hp(y, fine, r, new, old, fit, hp, w, K.le.refl(hp), Inl{wm})))))}
    case Inr{+run}:
      Inr{(%Equal.sym(Nt.Res, Alloc(1n+q, b, m, r, g, fs), Collect(q, b0, b, m, r, g, fs), run) : Cl.RowEnds(y, s, m, g, z, vs, ds, b, _); late)}

def role.run(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +b0: Nat, +found: Found(fs, b0, y), +other: {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(b0)}) == Some{Co.Fun.alloc(b0, s, y)} : Maybe<&2, Nt.Fun>}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +z: Sp.Tree, +vs: Sp.Tree, +ds: Ck.Arrs(), +b: Nat,
  +le: Cl.Ask(y, b), +heap: Ck.Heap(y, r, g, new, old, k), +spans: Ck.Spans(r), +hold: Ck.Holds(s, m, r, new, old, Nil{}, Sp.Tree.nil{}, z, vs), +arr: Ck.Arrays(m, g, Sp.Tree.nil{}, z, vs, ds), +sl: Ck.Slots(y, s, m, Sp.Tree.count(vs)), +few: Gc.Few(Ck.Lq(), 1n+Sp.Tree.count(vs))) ->
  Sp.Alt(Free(y, m, r, g, new, old, b, Alloc(6n+k, b, m, r, g, fs)), Cl.RowEnds(y, s, m, g, z, vs, ds, b, Alloc(6n+k, b, m, r, g, fs))):
  (+fine, (+fit, (+pg, (+ok, _)))) = heap
  +ar = {around.of(y, fine, r, new, old, fit) : Around(y, r)}
  role.of(y, b, ask.some(y, b, le), fine, s, b0, 5n+k, fs, m, r, g, new, old, z, vs, ds, fit, ar, Cl.alloc.run(y, s, k, fs, core, b0, other, m, r, g, new, old, z, vs, ds, b, le, heap, hold, arr, sl, few),
    either.run(5n+k, b0, y, fine, fs, found, b, Cl.ask.input(y, b, le), By.alloc.ask(y, fine, b, Cl.ask.input(y, b, le)), m, r, g, spans, En.cap.of(g, Sp.Regs.end(r), ok, pg), ar))
