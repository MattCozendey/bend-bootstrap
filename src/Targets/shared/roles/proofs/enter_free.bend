# roles: Rt.alloc of a helper
# ===========================
#
# A helper has two stores before the code of Rt.alloc that both roles have (Wo.Alloc.first): they run for the first row alone. So this is
# collect_start.bend for that function. y: the layout of the target, whose nursery has the slots too.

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
import ../../../../Compiler/Runtime/proofs/gc_major.bend as Mj
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as By
import ../slots.bend as Ss
import ../collect.bend as Co
import ../worker.bend as Wo
import ./row_free.bend as Rf
import ./collect_run.bend as Cr
import ./collect_keeps.bend as Ck
import ./collect_start.bend as Cs
import ./collect_work.bend as Cw

def Ws() -> Data:
  List<&2, Nt.Wd>

def Lay(+y: Rt.Layout) -> Rt.Layout:
  Ss.Layout.role(y)

# u: the number of the first function of the role
def Found(+fs: Cr.Fs(), +u: Nat, +y: Rt.Layout) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Cw.Start(u, y)} : Maybe<&2, Nt.Fun>}

# The first row of all
# --------------------

def Zero(+m: Ws(), +a: Nat) -> Ws():
  Nt.Wds.set(m, a, Nt.Wd.num{0n})

# no slot was used, no call runs, and none waits
def First.mem(+m: Ws()) -> Ws():
  Zero(Zero(Zero(m, Wo.First.at()), Wo.Busy.at()), Ss.Used.at())

def first.run(+q: Nat, +u: Nat, +y: Rt.Layout, +fs: Cr.Fs(), +found: Found(fs, u, y), +b: Nat, +m: Ws(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +lt: Sp.Le(1n+hp, Rt.Layout.start(Lay(y))), +l40: Sp.Le(40n, end)) ->
  {Cs.Alloc(1n+q, b, m, Sp.Regs{hp, lim, from, to, top, full, end, next}, g, fs) == Cs.Collect(q, Wo.Code.alloc(u), b, First.mem(m), Sp.Regs{Rt.Layout.start(Lay(y)), lim, Nt.Wd.adr{Rt.Layout.old(Lay(y))}, Nt.Wd.adr{0n}, top, 0n, end, next}, g, fs) : Nt.Res}:
  +z = Lay(y)
  +st = Rt.Layout.start(z)
  +zero = {Nt.Wd.num{0n} : Nt.Wd}
  +r0 = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
  +r1 = {Sp.Regs{st, lim, Nt.Wd.adr{Rt.Layout.old(z)}, Nt.Wd.adr{0n}, top, 0n, end, next} : Sp.Regs}
  +m1 = Zero(m, 36n)
  +m2 = Zero(m1, 33n)
  +m3 = Zero(m2, 31n)
  +small = {O.lt.yes(hp, st, lt) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.adr{hp}}, Some{Nt.Wd.adr{st}}) == Some{True{}} : Maybe<&2, Bool>}}
  D.fun.run(Cw.Start(u, y), q, [Nt.Wd.num{b}], Cr.St(m, r0, g), fs, Cs.Collect(q, Wo.Code.alloc(u), b, m3, r1, g, fs), found, {==},
    Inl{(small, (36n, (zero, (Cr.St(m1, r0, g), ({==}, ({==}, (O.store(m, r0, g, end, 36n, zero, pg, K.le.trans(37n, 40n, end, {==}, l40), {==}),
      (33n, (zero, (Cr.St(m2, r0, g), ({==}, ({==}, (O.store(m1, r0, g, end, 33n, zero, pg, K.le.trans(34n, 40n, end, {==}, l40), {==}),
        Inl{(small, (Nt.Wd.adr{st}, ({==}, (Nt.Wd.adr{Rt.Layout.old(z)}, ({==}, (Nt.Wd.adr{0n}, ({==}, (Nt.Wd.adr{0n}, ({==}, (31n, (zero, (Cr.St(m3, r1, g), ({==}, ({==}, (O.store(m2, r1, g, end, 31n, zero, pg, K.le.trans(32n, 40n, end, {==}, l40), {==}), ([Nt.Wd.num{b}], ({==}, {==})))))))))))))))))})))))))))))))})

# The rows after it
# -----------------

# it does not fit
def late.at(+q: Nat, +u0: Nat, +y: Rt.Layout, +fs: Cr.Fs(), +found: Found(fs, u0, y), +b: Nat, +few: Sp.Le(b, Rt.Layout.input(Lay(y))), +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +m: Ws(), +hp: Nat, +lim: Nat, +u: Nat, +to: Nt.Wd, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng,
  +at: Sp.Le(Rt.Layout.start(Lay(y)), hp), +ut: Sp.Le(u, t), +ft: {Nt.Nat.fits(t) == True{} : Bool}, +fs0: {Nt.Nat.fits(Cs.Sum(b, hp)) == True{} : Bool}, +le: Sp.Le(Rf.Rows.at(Lay(y), Nat.sub(t, u)), Cs.Sum(b, hp))) ->
  {Cs.Alloc(1n+q, b, m, Sp.Regs{hp, lim, Nt.Wd.adr{u}, to, t, full, end, next}, g, fs) == Cs.Collect(q, Wo.Code.alloc(u0), b, m, Sp.Regs{hp, lim, Nt.Wd.adr{u}, to, t, full, end, next}, g, fs) : Nt.Res}:
  +z = Lay(y)
  +w = Nt.Byte.words(b)
  +r = {Sp.Regs{hp, lim, Nt.Wd.adr{u}, to, t, full, end, next} : Sp.Regs}
  +rows = Rf.Rows.at(z, Nat.sub(t, u))
  +test = Cs.test.no(Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{hp}}, Nt.Exp.op.run(Nt.Op.add{}, Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{b}}, Some{Nt.Wd.num{b}}), Some{Nt.Wd.num{w}})),
    Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Nt.Exp.op.run(Nt.Op.span{}, Some{Nt.Wd.adr{t}}, Some{Nt.Wd.adr{u}}), Some{Nt.Wd.num{Co.Rows.few(z)}}), Some{Nt.Wd.adr{Co.Rows.half(z)}}, Some{Nt.Wd.adr{Rt.Layout.lim(z)}}),
    Cs.Sum(b, hp), rows, Rf.sum.run(w, b, hp, Cs.Sum(b, hp), fs0, K.le.refl(Cs.Sum(b, hp))), Rf.rows.run(z, u, t, ut, Rf.fits(Nat.sub(t, u), t, K.sub.le(t, u), ft)), le)
  +past = {O.lt.no(hp, Rt.Layout.start(z), at) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.adr{hp}}, Some{Nt.Wd.adr{Rt.Layout.start(z)}}) == Some{False{}} : Maybe<&2, Bool>}}
  D.fun.run(Cw.Start(u0, y), q, [Nt.Wd.num{b}], Cr.St(m, r, g), fs, Cs.Collect(q, Wo.Code.alloc(u0), b, m, r, g, fs), found, {==},
    Inr{(past, Inr{(past, Inr{(O.less.no(Rt.Layout.input(z), b, few), (Nt.Wd.num{w}, (O.fit.yes(Nt.Wd.num{w}, Nt.Nat.fits(w), Ft.fits.le(w, Sp.Ask.most(), By.sum.one(b, U32.to_nat(Sp.Ask.most()), small))), (Nt.Wd.adr{hp}, ({==},
      Inr{(test, ([Nt.Wd.num{b}], ({==}, {==})))})))))})})})

# it fits: row_free.bend, row.free
def row.free(+q: Nat, +u0: Nat, +y: Rt.Layout, +fs: Cr.Fs(), +found: Found(fs, u0, y), +b: Nat, +few: Sp.Le(b, Rt.Layout.input(Lay(y))),
  +h: Nat, +at: Sp.Le(Rt.Layout.start(Lay(y)), h), +u: Nat, +t: Nat, +ut: Sp.Le(u, t), +ft: {Nt.Nat.fits(t) == True{} : Bool}, +le: Sp.Le(1n+Nat.add(Sp.Alloc.words(b), h), Rf.Rows.at(Lay(y), Nat.sub(t, u))), +f: {Nt.Nat.fits(Rf.Rows.at(Lay(y), Nat.sub(t, u))) == True{} : Bool},
  +w1: Nt.Wd, +w2: Nt.Wd, +gs: Ws(), +m: Ws(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>) ->
  {Sp.Fn.run(1n+q, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{b}], Rf.At(h, u, t, w1, w2, gs, m, pages, max, oks), fs) == Nt.Res.ret{Nt.Wd.adr{h}, Rf.At(Nat.add(Nt.Byte.words(b), h), u, t, w1, w2, gs, m, pages, max, oks)} : Nt.Res}:
  +z = Lay(y)
  +w = Nt.Byte.words(b)
  +end = Rf.Rows.at(z, Nat.sub(t, u))
  +sum = Nat.add(Sp.Alloc.words(b), h)
  +ok = K.le.trans(sum, 1n+sum, end, L.le.up(1n, sum), le)
  +past = K.le.trans(Nat.add(w, h), sum, end, L.lin([w, Nat.add(b, b), h], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, Nil{}, Unit{}, {==}), ok)
  +fw = Rf.fits(w, end, K.le.trans(w, Nat.add(w, h), end, K.le.add(w, h), past), f)
  +fk = Rf.fits(Nat.sub(t, u), t, K.sub.le(t, u), ft)
  +test = Rf.test.run(Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{h}}, Nt.Exp.op.run(Nt.Op.add{}, Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{b}}, Some{Nt.Wd.num{b}}), Some{Nt.Wd.num{w}})),
    Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Nt.Exp.op.run(Nt.Op.span{}, Some{Nt.Wd.adr{t}}, Some{Nt.Wd.adr{u}}), Some{Nt.Wd.num{Co.Rows.few(z)}}), Some{Nt.Wd.adr{Co.Rows.half(z)}}, Some{Nt.Wd.adr{Rt.Layout.lim(z)}}),
    sum, end, Rf.sum.run(w, b, h, end, f, ok), Rf.rows.run(z, u, t, ut, fk), le)
  +no = {O.lt.no(h, Rt.Layout.start(z), at) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.adr{h}}, Some{Nt.Wd.adr{Rt.Layout.start(z)}}) == Some{False{}} : Maybe<&2, Bool>}}
  D.fun.run(Cw.Start(u0, y), q, [Nt.Wd.num{b}], Rf.At(h, u, t, w1, w2, gs, m, pages, max, oks), fs, Nt.Res.ret{Nt.Wd.adr{h}, Rf.At(Nat.add(w, h), u, t, w1, w2, gs, m, pages, max, oks)}, found, {==},
    Inr{(no, Inr{(no, Inr{(O.less.no(Rt.Layout.input(z), b, few), (Nt.Wd.num{w}, (O.fit.yes(Nt.Wd.num{w}, Nt.Nat.fits(w), fw), (Nt.Wd.adr{h}, ({==},
      Inl{(test, (Nt.Wd.adr{Nat.add(w, h)}, (O.plus(h, w, Rf.fits(Nat.add(w, h), end, past, f)), (Nt.Wd.adr{h}, ({==}, {==})))))})))))})})})

# Both ways
# ---------

def either.of(+q: Nat, +u0: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(Lay(y)), +fs: Cr.Fs(), +found: Found(fs, u0, y), +b: Nat, +few: Sp.Le(b, Rt.Layout.input(Lay(y))), +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +m: Ws(), +hp: Nat, +lim: Nat, +u: Nat, +to: Nt.Wd, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, g: Hp.Eng,
  +at: Sp.Le(Rt.Layout.start(Lay(y)), hp), +ut: Sp.Le(u, t), +ft: {Nt.Nat.fits(t) == True{} : Bool}, +fs0: {Nt.Nat.fits(Cs.Sum(b, hp)) == True{} : Bool}, +fl: {Nt.Nat.fits(Rt.Layout.lim(Lay(y))) == True{} : Bool}, o: Sp.Alt(Sp.Le(Rf.Rows.at(Lay(y), Nat.sub(t, u)), Cs.Sum(b, hp)), Sp.Le(1n+Cs.Sum(b, hp), Rf.Rows.at(Lay(y), Nat.sub(t, u))))) ->
  Cs.Goal(q, Wo.Code.alloc(u0), Lay(y), fs, b, m, Sp.Regs{hp, lim, Nt.Wd.adr{u}, to, t, full, end, next}, g):
  match g o:
    case +g Inl{le}:
      Inr{late.at(q, u0, y, fs, found, b, few, small, m, hp, lim, u, to, t, full, end, next, g, at, ut, ft, fs0, le)}
    case Hp.Eng{+pages, +max, +oks} Inr{+lt}:
      +z = Lay(y)
      +rows = Rf.Rows.at(z, Nat.sub(t, u))
      +rl = {Rf.rows.lim(z, Nat.sub(t, u), Mj.fine.spare(z, fine)) : Sp.Le(rows, Rt.Layout.lim(z))}
      Inl{(K.le.trans(1n+Cs.Sum(b, hp), rows, Rt.Layout.lim(z), lt, rl),
        row.free(q, u0, y, fs, found, b, few, hp, at, u, t, ut, ft, lt, Rf.fits(rows, Rt.Layout.lim(z), rl, fl), Nt.Wd.adr{lim}, to, [Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], m, pages, max, oks))}

# LEMMA: the row is at Reg.hp, or the function that collects gets the size
def either.run(+q: Nat, +u0: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(Lay(y)), +fs: Cr.Fs(), +found: Found(fs, u0, y), +b: Nat, +few: Sp.Le(b, Rt.Layout.input(Lay(y))), +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +m: Ws(), r: Sp.Regs, +g: Hp.Eng, sp: Ck.Spans(r), +cap: Ft.Cap(Sp.Pages.most(), Sp.Regs.end(r)), ar: Cs.Around(Lay(y), r)) ->
  Cs.Goal(q, Wo.Code.alloc(u0), Lay(y), fs, b, m, r, g):
  match r sp cap ar:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Tuple{+e, Tuple{+ut, +te}} +cap Tuple{at, Tuple{+he, Tuple{le, Tuple{me, _}}}}:
      +z = Lay(y)
      +u = Sp.Wd.place(from)
      +ly = Rt.Layout.lim(z)
      %Equal.sym(Nt.Wd, from, Nt.Wd.adr{u}, e) : Cs.Goal(q, Wo.Code.alloc(u0), z, fs, b, m, Sp.Regs{hp, lim, _, to, top, full, end, next}, g)
      either.of(q, u0, y, fine, fs, found, b, few, small, m, hp, lim, u, to, top, full, end, next, g, at, ut, Ft.below(top, end, cap, te), Cs.sum.fits(b, hp, end, cap, small, he), Ft.below(ly, end, cap, K.le.trans(ly, Nat.add(Rt.Layout.spare(z), lim), end, le, me)), M.le.or(Rf.Rows.at(z, Nat.sub(top, u)), Cs.Sum(b, hp)))

# A row that is too long
# ----------------------

# the function that collects refuses it
def big.collect(+q: Nat, +u: Nat, +y: Rt.Layout, +fs: Cr.Fs(), +other: {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(Wo.Code.alloc(u))}) == Some{Co.Fun.alloc(Wo.Code.alloc(u), Ss.Slots.of(y), Lay(y))} : Maybe<&2, Nt.Fun>}, +b: Nat, +big: Sp.Le(1n+Rt.Layout.input(Lay(y)), b), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng) ->
  {Cs.Collect(1n+q, Wo.Code.alloc(u), b, m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, Cr.St(m, r, g)} : Nt.Res}:
  D.fun.run(Co.Fun.alloc(Wo.Code.alloc(u), Ss.Slots.of(y), Lay(y)), q, [Nt.Wd.num{b}], Cr.St(m, r, g), fs, Nt.Res.ret{Nt.Wd.none{}, Cr.St(m, r, g)}, other, {==},
    Inl{(O.less.yes(Rt.Layout.input(Lay(y)), b, big), (Nt.Wd.none{}, ({==}, {==})))})

# LEMMA: and so does Rt.alloc
def big.run(+q: Nat, +u: Nat, +y: Rt.Layout, +fs: Cr.Fs(), +found: Found(fs, u, y), +other: {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(Wo.Code.alloc(u))}) == Some{Co.Fun.alloc(Wo.Code.alloc(u), Ss.Slots.of(y), Lay(y))} : Maybe<&2, Nt.Fun>}, +b: Nat, +big: Sp.Le(1n+Rt.Layout.input(Lay(y)), b), +m: Ws(), r: Sp.Regs, +g: Hp.Eng,
  at: Sp.Le(Rt.Layout.start(Lay(y)), Sp.Regs.hp(r))) -> {Cs.Alloc(2n+q, b, m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, Cr.St(m, r, g)} : Nt.Res}:
  match r at:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} +at:
      +z = Lay(y)
      +r1 = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
      +past = {O.lt.no(hp, Rt.Layout.start(z), at) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.adr{hp}}, Some{Nt.Wd.adr{Rt.Layout.start(z)}}) == Some{False{}} : Maybe<&2, Bool>}}
      Equal.trans(Nt.Res, Cs.Alloc(2n+q, b, m, r1, g, fs), Cs.Collect(1n+q, Wo.Code.alloc(u), b, m, r1, g, fs), Nt.Res.ret{Nt.Wd.none{}, Cr.St(m, r1, g)},
        D.fun.run(Cw.Start(u, y), 1n+q, [Nt.Wd.num{b}], Cr.St(m, r1, g), fs, Cs.Collect(1n+q, Wo.Code.alloc(u), b, m, r1, g, fs), found, {==},
          Inr{(past, Inr{(past, Inl{(O.less.yes(Rt.Layout.input(z), b, big), ([Nt.Wd.num{b}], ({==}, {==})))})})}),
        big.collect(q, u, y, fs, other, b, big, m, r1, g))
