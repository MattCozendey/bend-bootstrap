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
import ../../../Shared/shared.bend as Sd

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

# the code, in any program
def nil.run(+x: Ss.Fix, +p0: Nat, +ls: List<&2, Nt.Wd>, h: Ss.Here, k: Ss.Here, +v: Nt.Wd, +st1: Nt.Wd, he: {Nt.State.exp(Ss.Here.state(h), Slot.exp(), ls) == Some{v} : Maybe<&2, Nt.Wd>}, hs: {Nt.State.store(Ss.Here.state(h), 0n, v) == Some{Ss.Here.state(k)} : Maybe<&2, Nt.State>},
  l3: {Nt.Wds.get(ls, 3n) == Some{st1} : Maybe<&2, Nt.Wd>}) -> {Rf.Runs(x, p0, Nil.code(), ls, h) == Ss.ret.state(st1, k) : Nt.Res}:
  match h k:
    case Ss.Here{+m, +r, +g, _, _} Ss.Here{+m2, +r2, +g2, +new2, +old2}:
      %Sr.run.ret(p0, Rt.L(3n), ls, Hp.State.of(m2, r2, g2), Ss.Fix.fs(x), st1, Rk.exp.loc(k, 3n, ls, st1, l3)) : {Nt.Ins.run(p0, Nil.code(), ls, Hp.State.of(m, r, g), Ss.Fix.fs(x)) == _ : Nt.Res}
      Sr.run.store(p0, Rt.A(0n), 0n, Slot.exp(), Nt.Ins.ret{Rt.L(3n)}, ls, Hp.State.of(m, r, g), Ss.Fix.fs(x), 0n, v, Hp.State.of(m2, r2, g2), {==}, he, hs)

# The address 0
# -------------

def two.same(m: List<&2, Nt.Wd>, +v: Nt.Wd) -> {Nt.Mem.get(Nt.Wds.set(m, 0n, v), Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}:
  match m:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# LEMMA: the end of an output, with the status st1
def nil.goes(+n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +bound: Dl.Bound(bs, a, Gc.Regs.end(r)), +z: Maybe<&2, Gc.Tree>, +next: Dl.Here.next(Ss.Here{m, r, g, new, old}, z), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd) ->
  Hp.Ex(Ss.Here, k => Gc.And({Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Nil.code(), Args(w, a, Sd.Name.len(bs), st1, w4), Ss.Here{m, r, g, new, old}) == Nt.Res.ret{st1, Ss.Here.state(k)} : Nt.Res}, Gc.And({Nt.State.read(Ss.Here.state(k)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}, Gc.And(Ss.Here.live(Ss.Fix{y, q, max, st, ps}, k), Dl.Here.next(k, z))))):
  +fit = Wr.live.fit(y, q, max, r, g, new, old, live)
  +end = Gc.Regs.end(r)
  +sw = {Nt.Wd.slot{At(bs, a), Sd.Name.len(bs)} : Nt.Wd}
  +m2 = Nt.Wds.set(m, 0n, sw)
  +low = {K.p2.fst(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n)), Hp.apart.free(y, fine, r, new, old, fit, a, 1n, (%Equal.sym(Nat, Hp.Regs.free(y, r), a, free) : Gc.Le(_, a); K.le.refl(a)))) : Gc.Le(4n, a)}
  +one = K.le.trans(1n, 4n, a, {==}, low)
  +f8 = {\{Nil: bound2 => {==}; \{Con: _ => +rest => bound2 => P.to.eight(y, q, max, r, g, new, old, live, a, By.bound.first(Nt.Byte.words(1n+Sd.Name.len(rest)), a, Gc.Regs.end(r), By.some.words(1n+Sd.Name.len(rest), K.le.of_zero(Sd.Name.len(rest))), bound2)); \{}}} : @bs2: List<&2, Word(8n)> -> @bound2: Dl.Bound(bs2, a, Gc.Regs.end(r)) -> K.Yes(Nt.Nat.fits8(At(bs2, a)))}(bs, bound)
  +ee = K.p2.fst(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, fine, r, new, old, fit))
  +k = {Ss.Here{m2, r, g, new, old} : Ss.Here}
  (k, (nil.run(Ss.Fix{y, q, max, st, ps}, n, Args(w, a, Sd.Name.len(bs), st1, w4), Ss.Here{m, r, g, new, old}, k, sw, st1, Rk.exp.op(Ss.Here{m, r, g, new, old}, Nt.Op.slot{}, Nt.Exp.if{Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), Rt.A(0n), Rt.L(1n)}, Rt.L(2n), Args(w, a, Sd.Name.len(bs), st1, w4), Nt.Wd.adr{At(bs, a)}, Nt.Wd.num{Sd.Name.len(bs)}, Some{Nt.Wd.slot{At(bs, a), Sd.Name.len(bs)}}, {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @bs4: List<&2, Word(8n)> -> {Nt.State.exp(Hp.State.of(m, r, g), Nt.Exp.if{Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), Rt.A(0n), Rt.L(1n)}, Args(w, a, Sd.Name.len(bs4), st1, w4)) == Some{Nt.Wd.adr{At(bs4, a)}} : Maybe<&2, Nt.Wd>}}(bs), Rk.exp.loc(Ss.Here{m, r, g, new, old}, 2n, Args(w, a, Sd.Name.len(bs), st1, w4), Nt.Wd.num{Sd.Name.len(bs)}, {==}), O.fit.yes(Nt.Wd.slot{At(bs, a), Sd.Name.len(bs)}, Nt.Nat.fits8(At(bs, a)) && Nt.Nat.fits(Sd.Name.len(bs)), K.and.i(Nt.Nat.fits8(At(bs, a)), Nt.Nat.fits(Sd.Name.len(bs)), f8, {\{Nil: bound3 => {==}; \{Con: _ => +rest2 => bound3 => P.count.fits(y, q, max, r, g, new, old, live, Sd.Name.len(rest2), a, one, (%Equal.sym(Nat, 1n+P.To(Sd.Name.len(rest2), a), Nat.add(Nt.Byte.words(1n+Sd.Name.len(rest2)), a), Db.place.next(Sd.Name.len(rest2), a)) : Gc.Le(_, Gc.Regs.end(r)); bound3)); \{}}} : @bs3: List<&2, Word(8n)> -> @bound3: Dl.Bound(bs3, a, Gc.Regs.end(r)) -> K.Yes(Nt.Nat.fits(Sd.Name.len(bs3)))}(bs, bound)))),
      Hp.store(y, q, max, m, r, g, new, old, live, 0n, sw, M.lt.of(0n, end, K.le.trans(1n, 4n, end, {==}, ee)), {==}), {==}),
    ((%Equal.sym(Nt.Wd, Nt.Mem.get(m2, 0n), Nt.Wd.slot{At(bs, a), Sd.Name.len(bs)}, M.get.same(m, 0n, sw)) : {Nt.Mem.read(m2, Hp.Eng.pages(g), _) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}; %Equal.sym(Bool, Nt.Mem.has_bytes(At(bs, a), Sd.Name.len(bs), Hp.Eng.pages(g)), True{}, K.and.i(Nt.Nat.fits8(At(bs, a)), Nat.is_le(Nat.add(Nt.Byte.words(Sd.Name.len(bs)), At(bs, a)), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), f8, (%Gr.live.pages(y, q, max, r, g, new, old, live) : Gc.Le(Nat.add(Nt.Byte.words(Sd.Name.len(bs)), At(bs, a)), _); ({\{Nil: bound4 => K.le.of_zero(end); \{Con: _ => _ => bound4 => bound4; \{}}} : @bs6: List<&2, Word(8n)> -> @bound4: Dl.Bound(bs6, a, end) -> Gc.Le(Nat.add(Nt.Byte.words(Sd.Name.len(bs6)), At(bs6, a)), end)}(bs, bound))))) : {Nt.State.read.if(_, Nt.Mem.bytes(Sd.Name.len(bs), 0n, At(bs, a), m2, Hp.Eng.pages(g))) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}; Db.bytes.all(bs, Nil{}, m2, Hp.Eng.pages(g), end, At(bs, a), Gr.live.pages(y, q, max, r, g, new, old, live), ({\{Nil: bound4 => K.le.of_zero(end); \{Con: _ => _ => bound4 => bound4; \{}}} : @bs6: List<&2, Word(8n)> -> @bound4: Dl.Bound(bs6, a, end) -> Gc.Le(Nat.add(Nt.Byte.words(Sd.Name.len(bs6)), At(bs6, a)), end)}(bs, bound)), ({\{Nil: +ws2 => {==}; \{Con: +x => +rest3 => +ws2 => (+k2 = Nt.Byte.words(1n+Sd.Name.len(rest3)); Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k2, Nt.Wds.set(m, 0n, sw), a), Hp.Mem.words(k2, m, a), Nt.Bytes.words(Con{x, rest3}), M.words.high(k2, m, 0n, sw, a, one), ws2)); \{}}} : @bs5: List<&2, Word(8n)> -> @+ws2: By.words(bs5, m, a) -> By.words(bs5, Nt.Wds.set(m, 0n, sw), At(bs5, a))}(bs, ws)))),
      (Sh.live.in(y, q, max, st, ps, m2, r, g, new, old, live, Ah.flats.move(m, m2, max, two.same(m, sw), flats)), {\{Some: +t => \{Gc.Regs: _ => _ => _ => _ => _ => _ => _ => +next2 => h2 => Ah.keep(t, m, new, old, m2, new, old, (+ap = Sf.cells.low(y, fine, r, new, old, 0n, {==}, fit); ((Wr.same.put(new, m, [sw], 0n, K.p2.fst(Hp.Spots.apart(new, 0n, 1n), Hp.Spots.apart(old, 0n, 1n), ap)), (Wr.same.put(old, m, [sw], 0n, K.p2.snd(Hp.Spots.apart(new, 0n, 1n), Hp.Spots.apart(old, 0n, 1n), ap)), (Hk.more.refl(new), (Hk.more.refl(old), M.words.high(2n, m, 0n, sw, Rt.Bottom.frame(), {==}))))), Inl{two.same(m, sw)})), next2, h2); \{}}; \{None: \{Gc.Regs: _ => _ => _ => _ => _ => _ => _ => _ => h2 => Unit{}; \{}}; \{}}} : @z2: Maybe<&2, Gc.Tree> -> @r2: Gc.Regs -> @h2: Dl.Here.next(Ss.Here{m, r2, g, new, old}, z2) -> Dl.Here.next(Ss.Here{m2, r2, g, new, old}, z2)}(z, r, next)))))
