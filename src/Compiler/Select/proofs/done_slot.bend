# selection: where the host finds the bytes of an output
# ======================================================
#
# At the end of the list Rt.output stores the address and the count of the bytes at the address
# 0, which is in no cell. The host reads them from there.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_keep.bend as Hk
import ../../Runtime/proofs/gc_mem.bend as M
import ../../../Shared/proofs/lin.bend as L
import ../../Runtime/proofs/gc_ops.bend as O
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_cells.bend as Ce
import ../../Runtime/proofs/gc_grow.bend as Gr
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./sim_spec.bend as Ss
import ./sim_run.bend as Sr
import ./rt_kit.bend as Rk
import ./rt_fields.bend as Rf
import ./turn_bytes.bend as By
import ./strict_fields.bend as Sf
import ./done_bytes.bend as Db
import ./done_later.bend as Dl
import ./done_put.bend as P
import ./sim_heap.bend as Sh

# The slot
# --------

# the address of the bytes: an empty output has the address 0
def At(bs: List<&2, Word(8n)>, a: Nat) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{_, _}:
      a

def Slot.exp() -> Nt.Exp:
  Nt.Exp.op{Nt.Op.slot{}, Nt.Exp.if{Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), Rt.A(0n), Rt.L(1n)}, Rt.L(2n)}

def Nil.code() -> Nt.Ins:
  Nt.Ins.store{Rt.A(0n), 0n, Slot.exp(), Nt.Ins.ret{Rt.L(3n)}}

# the locals after the word of the constructor
def Args(+w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd) -> List<&2, Nt.Wd>:
  [w, Nt.Wd.adr{a}, Nt.Wd.num{n}, st1, w4]

# the words of the bytes, when there are some
def first.in(+n: Nat, +a: Nat, +end: Nat, +bound: Gc.Le(Nat.add(Nt.Byte.words(1n+n), a), end)) -> Gc.Le(1n+a, end):
  By.bound.first(Nt.Byte.words(1n+n), a, end, By.some.words(1n+n, K.le.of_zero(n)), bound)

def at.fits(bs: List<&2, Word(8n)>, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +a: Nat, bound: Dl.Bound(bs, a, Gc.Regs.end(r))) -> {Nt.Nat.fits8(At(bs, a)) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      P.to.eight(y, q, max, r, g, new, old, live, a, first.in(By.len(rest), a, Gc.Regs.end(r), bound))

def len.fits(bs: List<&2, Word(8n)>, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +a: Nat, +low: Gc.Le(1n, a), bound: Dl.Bound(bs, a, Gc.Regs.end(r))) -> {Nt.Nat.fits(By.len(bs)) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      P.count.fits(y, q, max, r, g, new, old, live, By.len(rest), a, low, (%Equal.sym(Nat, 1n+P.To(By.len(rest), a), Nat.add(Nt.Byte.words(1n+By.len(rest)), a), Db.place.next(By.len(rest), a)) : Gc.Le(_, Gc.Regs.end(r)); bound))

def slot.op(+a: Nat, +n: Nat, f8: {Nt.Nat.fits8(a) == True{} : Bool}, f: {Nt.Nat.fits(n) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.slot{}, Nt.Wd.adr{a}, Nt.Wd.num{n}) == Some{Nt.Wd.slot{a, n}} : Maybe<&2, Nt.Wd>}:
  O.fit.yes(Nt.Wd.slot{a, n}, Nt.Nat.fits8(a) && Nt.Nat.fits(n), K.and.i(Nt.Nat.fits8(a), Nt.Nat.fits(n), f8, f))

# the address, by the count of the bytes
def at.exp(bs: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +w: Nt.Wd, +a: Nat, +st1: Nt.Wd, +w4: Nt.Wd) ->
  {Nt.State.exp(Hp.State.of(m, r, g), Nt.Exp.if{Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), Rt.A(0n), Rt.L(1n)}, Args(w, a, By.len(bs), st1, w4)) == Some{Nt.Wd.adr{At(bs, a)}} : Maybe<&2, Nt.Wd>}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def slot.run(+bs: List<&2, Word(8n)>, +h: Ss.Here, +w: Nt.Wd, +a: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +f8: {Nt.Nat.fits8(At(bs, a)) == True{} : Bool}, +f: {Nt.Nat.fits(By.len(bs)) == True{} : Bool},
  +at: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.if{Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), Rt.A(0n), Rt.L(1n)}, Args(w, a, By.len(bs), st1, w4)) == Some{Nt.Wd.adr{At(bs, a)}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(Ss.Here.state(h), Slot.exp(), Args(w, a, By.len(bs), st1, w4)) == Some{Nt.Wd.slot{At(bs, a), By.len(bs)}} : Maybe<&2, Nt.Wd>}:
  Rk.exp.op(h, Nt.Op.slot{}, Nt.Exp.if{Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), Rt.A(0n), Rt.L(1n)}, Rt.L(2n), Args(w, a, By.len(bs), st1, w4), Nt.Wd.adr{At(bs, a)}, Nt.Wd.num{By.len(bs)}, Some{Nt.Wd.slot{At(bs, a), By.len(bs)}},
    at, Rk.exp.loc(h, 2n, Args(w, a, By.len(bs), st1, w4), Nt.Wd.num{By.len(bs)}, {==}), slot.op(At(bs, a), By.len(bs), f8, f))

# the code, in any program
def nil.run(+x: Ss.Fix, +p0: Nat, +ls: List<&2, Nt.Wd>, h: Ss.Here, k: Ss.Here, +v: Nt.Wd, +st1: Nt.Wd, he: {Nt.State.exp(Ss.Here.state(h), Slot.exp(), ls) == Some{v} : Maybe<&2, Nt.Wd>}, hs: {Nt.State.store(Ss.Here.state(h), 0n, v) == Some{Ss.Here.state(k)} : Maybe<&2, Nt.State>},
  l3: {Nt.Wds.get(ls, 3n) == Some{st1} : Maybe<&2, Nt.Wd>}) -> {Rf.Runs(x, p0, Nil.code(), ls, h) == Nt.Res.ret{st1, Ss.Here.state(k)} : Nt.Res}:
  match h k:
    case Ss.Here{+m, +r, +g, _, _} Ss.Here{+m2, +r2, +g2, +new2, +old2}:
      Equal.trans(Nt.Res, Nt.Ins.run(p0, Nil.code(), ls, Hp.State.of(m, r, g), Ss.Fix.fs(x)), Nt.Ins.run(p0, Nt.Ins.ret{Rt.L(3n)}, ls, Hp.State.of(m2, r2, g2), Ss.Fix.fs(x)), Nt.Res.ret{st1, Hp.State.of(m2, r2, g2)},
        Rk.run.store(p0, Rt.A(0n), 0n, Slot.exp(), Nt.Ins.ret{Rt.L(3n)}, ls, Hp.State.of(m, r, g), Ss.Fix.fs(x), 0n, v, Hp.State.of(m2, r2, g2), {==}, he, hs),
        Sr.run.ret(p0, Rt.L(3n), ls, Hp.State.of(m2, r2, g2), Ss.Fix.fs(x), st1, Rk.exp.loc(Ss.Here{m2, r2, g2, new2, old2}, 3n, ls, st1, l3)))

# The address 0
# -------------

def two.same(m: List<&2, Nt.Wd>, +v: Nt.Wd) -> {Nt.Mem.get(Nt.Wds.set(m, 0n, v), Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}:
  match m:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# a word at the address 0 changes no cell
def zero.keeps(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old), +m: List<&2, Nt.Wd>, +v: Nt.Wd) -> Ah.Keeps(m, new, old, Nt.Wds.set(m, 0n, v), new, old):
  +ap = Sf.cells.low(y, fine, r, new, old, 0n, {==}, fit)
  ((Wr.same.put(new, m, [v], 0n, K.p2.fst(Hp.Spots.apart(new, 0n, 1n), Hp.Spots.apart(old, 0n, 1n), ap)), (Wr.same.put(old, m, [v], 0n, K.p2.snd(Hp.Spots.apart(new, 0n, 1n), Hp.Spots.apart(old, 0n, 1n), ap)),
    (Hk.more.refl(new), (Hk.more.refl(old), M.words.high(2n, m, 0n, v, Rt.Bottom.frame(), {==}))))), Inl{two.same(m, v)})

# The bytes that the host reads
# -----------------------------

def at.words(bs: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +v: Nt.Wd, +a: Nat, +low: Gc.Le(1n, a), +ws: By.words(bs, m, a)) -> By.words(bs, Nt.Wds.set(m, 0n, v), At(bs, a)):
  match bs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +k = Nt.Byte.words(1n+By.len(rest))
      Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, Nt.Wds.set(m, 0n, v), a), Hp.Mem.words(k, m, a), Nt.Bytes.words(Con{x, rest}), M.words.high(k, m, 0n, v, a, low), ws)

def at.bound(bs: List<&2, Word(8n)>, +a: Nat, +end: Nat, bound: Dl.Bound(bs, a, end)) -> Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), At(bs, a)), end):
  match bs:
    case Nil{}:
      K.le.of_zero(end)
    case Con{_, _}:
      bound

def next.zero(z: Maybe<&2, Gc.Tree>, +m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +n: List<&2, Nt.Wd>, +keep: Ah.Keeps(m, new, old, n, new, old), h: Dl.Here.next(Ss.Here{m, r, g, new, old}, z)) -> Dl.Here.next(Ss.Here{n, r, g, new, old}, z):
  match z r:
    case Some{+t} Gc.Regs{_, _, _, _, _, _, _, +next}:
      Ah.keep(t, m, new, old, n, new, old, keep, next, h)
    case None{} Gc.Regs{_, _, _, _, _, _, _, _}:
      Unit{}

# LEMMA: the end of an output, with the status st1
def nil.goes(+n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +bound: Dl.Bound(bs, a, Gc.Regs.end(r)), +z: Maybe<&2, Gc.Tree>, +next: Dl.Here.next(Ss.Here{m, r, g, new, old}, z), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd) ->
  Hp.Ex(Ss.Here, k => Gc.And({Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Nil.code(), Args(w, a, By.len(bs), st1, w4), Ss.Here{m, r, g, new, old}) == Nt.Res.ret{st1, Ss.Here.state(k)} : Nt.Res}, Gc.And({Nt.State.read(Ss.Here.state(k)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}, Gc.And(Ss.Here.live(Ss.Fix{y, q, max, st, ps}, k), Dl.Here.next(k, z))))):
  +fit = Wr.live.fit(y, q, max, r, g, new, old, live)
  +end = Gc.Regs.end(r)
  +sw = {Nt.Wd.slot{At(bs, a), By.len(bs)} : Nt.Wd}
  +m2 = Nt.Wds.set(m, 0n, sw)
  +low = {K.p2.fst(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n)), Hp.apart.free(y, fine, r, new, old, fit, a, 1n, (%Equal.sym(Nat, Hp.Regs.free(y, r), a, free) : Gc.Le(_, a); K.le.refl(a)))) : Gc.Le(4n, a)}
  +one = K.le.trans(1n, 4n, a, {==}, low)
  +f8 = at.fits(bs, y, q, max, r, g, new, old, live, a, bound)
  +ee = K.p2.fst(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, fine, r, new, old, fit))
  +k = {Ss.Here{m2, r, g, new, old} : Ss.Here}
  (k, (nil.run(Ss.Fix{y, q, max, st, ps}, n, Args(w, a, By.len(bs), st1, w4), Ss.Here{m, r, g, new, old}, k, sw, st1, slot.run(bs, Ss.Here{m, r, g, new, old}, w, a, st1, w4, f8, len.fits(bs, y, q, max, r, g, new, old, live, a, one, bound), at.exp(bs, m, r, g, w, a, st1, w4)),
      Hp.store(y, q, max, m, r, g, new, old, live, 0n, sw, M.lt.of(0n, end, K.le.trans(1n, 4n, end, {==}, ee)), {==}), {==}),
    (Db.read.all(m2, Hp.Eng.pages(g), end, At(bs, a), bs, Gr.live.pages(y, q, max, r, g, new, old, live), M.get.same(m, 0n, sw), f8, at.bound(bs, a, end, bound), at.words(bs, m, sw, a, one, ws)),
      (Sh.live.in(y, q, max, st, ps, m2, r, g, new, old, live, Ah.flats.move(m, m2, max, two.same(m, sw), flats)), next.zero(z, m, r, g, new, old, m2, zero.keeps(y, fine, r, new, old, fit, m, sw), next)))))
