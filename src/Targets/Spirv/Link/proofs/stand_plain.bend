# A turn that does not pack
# =========================

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/bools.bend as Bls
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/label.bend as Lb
import ../../../shared/proofs/label_cells.bend as Lc
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./cell_sums.bend as Cs
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./delta_count.bend as Dc
import ./first_fits.bend as Ff
import ./first_moved.bend as M
import ./first_row.bend as Fi
import ./fit_sizes.bend as Z
import ./fun_runs.bend as Ru
import ./fun_steps.bend as Fu
import ./order.bend as Od
import ./pieces.bend as P
import ./stand.bend as St
import ./stand_run.bend as Sr
import ./stand_size.bend as Sz
import ./store_ops.bend as So
import ./store_steps.bend as Sp

def Fs() -> Data:
  Od.Fns()

def Dn() -> Data:
  Rl.Relocation

# whether the linker packs after d
def Packs(d: Dn()) -> Bool:
  match d:
    case Rl.Relocation.duplicate{}:
      True{}
    case Rl.Relocation{Rl.Store{names, _, t, +count}, _}:
      Rl.Size.pack(Rl.Table.size(t), Lk.Box{}, count) || Bool.not(Nat.is_eq(Maybe.default(&2, Nat, Nm.Trie.get(Nat, St.Key(), names), 1n), 0n))

def not.lt(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case +x 0n:
      K.le.of_zero(x)
    case 0n 1n+q:
      K.ft({Nat.is_le(1n+q, 0n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      not.lt(p, q, h)

# a size that needs no pack is under the limit, and 32 bits count its pieces
def size.facts(s: Rl.Size, +count: Nat, +h: {Rl.Size.pack(s, Lk.Box{}, count) == False{} : Bool}) -> K.P2(Z.Le(Nat.add(5n, Cs.Size.total(s)), Sz.Lim()), {Nt.Nat.fits(count) == True{} : Bool}):
  match s:
    case Rl.Size{_, +total, +live, _}:
      +gap = Nat.sub(total, live)
      +a = Nat.is_lt(live, Nat.add(gap, gap))
      +b = Nat.is_lt(U32.to_nat(Lk.Box.limit(Lk.Box{})), Nat.add(5n, total))
      +c = Bool.not(Nt.Nat.fits(count))
      +ab = Bls.or.f.l(a || b, c, h)
      (not.lt(U32.to_nat(Lk.Box.limit(Lk.Box{})), Nat.add(5n, total), Bls.or.f.r(a, b, ab)), Bls.not.f(Nt.Nat.fits(count), Bls.or.f.r(a || b, c, h)))

def first.of(m: Maybe<&2, Nat>, h: {Bool.not(Nat.is_eq(Maybe.default(&2, Nat, m, 1n), 0n)) == False{} : Bool}) -> {m == Some{0n} : Maybe<&2, Nat>}:
  match m:
    case None{}:
      K.ft({None{} == Some{0n} : Maybe<&2, Nat>}, h)
    case Some{+j}:
      Equal.cong(Nat, Maybe<&2, Nat>, x => Some{x}, j, 0n, K.eq.nat(j, 0n, Bls.not.f(Nat.is_eq(j, 0n), h)))

def row.len0(+cs: R.Cells(), +n: Nat, +row: R.Row(cs, 0n, n)) -> {R.Len(R.Frags(cs)) == n : Nat}:
  %K.add.zero(R.Len(R.Frags(cs))) : {_ == n : Nat}
  R.row.len(cs, 0n, n, row)

# the step after d, from the row cs with the labels os
def Next(d: Dn(), +cs: R.Cells(), +count: Nat, +os: Lc.Ops(), +top: Nat, +start: Fs(), +hs: Rl.Objects(), +rt: Fs(), +most: U32) -> St.Out():
  Ed.Step.install(Rl.Update.finish(d, Lk.Box{}, start, hs, count, rt), Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), top, False{}, Lk.Box{}, most)

# FACT: without a pack, the step makes the program of the functions of d
def plain.made(-d: Dn(), +z: Bool, +cs: R.Cells(), +count: Nat, +row: R.Row(cs, 0n, count), +os: Lc.Ops(), +agree: Lc.Agree(os, Dc.Ops(R.Frags(cs), Nil{})), +top: Nat, +start: Fs(), +hs: Rl.Objects(), +rt: Fs(), +most: U32, +bs: Fs(),
  h: Fu.Has<d, z, R.Frags(cs), Sa.Names.of(cs), Ff.Whole(bs)>, c: {Packs(d) == False{} : Bool}) -> St.Made<Next(d, cs, count, os, top, start, hs, rt, most), z, start, hs, bs, most, True{}>:
  match h:
    case Fu.Has{+ds, So.St{+names, +cl, +n, +js, +small, +at, +row1, +tr, +wj, +pj, +reals, +marks}, +thin, +grow, +ord}:
      +d0 = Fi.Store.at(names, cl, Sp.Tab(ds), n, js)
      +size = Rl.Size.pack(Rl.Table.size(Sp.Tab(ds)), Lk.Box{}, n)
      +boot = Bool.not(Nat.is_eq(Maybe.default(&2, Nat, Nm.Trie.get(Nat, St.Key(), names), 1n), 0n))
      +c0 : {(size || boot) == False{} : Bool} = (%Equal.sym(Dn(), d0, d, at) : {Packs(_) == False{} : Bool}; c)
      +facts = size.facts(Rl.Table.size(Sp.Tab(ds)), n, Bls.or.f.l(size, boot, c0))
      +fit = K.p2.snd(Z.Le(Nat.add(5n, Cs.Size.total(Rl.Table.size(Sp.Tab(ds)))), Sz.Lim()), {Nt.Nat.fits(n) == True{} : Bool}, facts)
      +room : Z.Le(Nat.add(5n, Cs.Total(ds)), Sz.Lim()) = (%Cs.table.total(ds, n, small, row1) : Z.Le(Nat.add(5n, _), Sz.Lim()); K.p2.fst(Z.Le(Nat.add(5n, Cs.Size.total(Rl.Table.size(Sp.Tab(ds)))), Sz.Lim()), {Nt.Nat.fits(n) == True{} : Bool}, facts))
      +head = first.of(Nm.Trie.get(Nat, St.Key(), names), Bls.or.f.r(size, boot, c0))
      +plan : Rl.Plan = Rl.Plan{start, hs, Rl.Store{names, cl, Sp.Tab(ds), n}}
      %at : St.Made<Next(_, cs, count, os, top, start, hs, rt, most), z, start, hs, bs, most, True{}>
      %Equal.sym(Bool, size || boot, False{}, c0) : St.Made<Ed.Step.install(Ct.If(~Rl.Update, _, u => Rl.Update.pack(Lk.Box{}, start, hs, Rl.Objects.pack(hs, n, List.append(&2, Cd.Body, rt, start))), u => Rl.Update.of(d0, start, hs, False{}, count)),
        Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), top, False{}, Lk.Box{}, most), z, start, hs, bs, most, True{}>
      %Equal.sym(Bool, Nt.Nat.fits(n), True{}, fit) : St.Made<Ed.Step.install(Ct.If(~Rl.Update, _, u => Rl.Update{plan, False{}, Rl.Changes.list(count, n, js)}, u => Rl.Update.duplicate{}),
        Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), top, False{}, Lk.Box{}, most), z, start, hs, bs, most, True{}>
      St.made.of(False{}, R.Frags(cs), Sa.Names.of(cs), count, os, R.row.numbered(cs, 0n, count, row), row.len0(cs, count, row), agree, start, hs, bs, top, Ed.Places.count(Sa.Slots.places(cs)), Lb.Labels.others(Lc.Run(os)), False{},
        z, ds, names, cl, n, js, small, row1, tr, wj, pj, reals, marks, thin, grow, ord, fit, head, True{}, room, most)
