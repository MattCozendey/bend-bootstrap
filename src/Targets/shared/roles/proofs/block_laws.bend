# roles: the laws on blocks
# =========================

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../Pair/body.bend as B
import ../names.bend as Nm
import ../block.bend as Bl
import ./names_spec.bend as Ns
import ./block_spec.bend as S

# LAW: the writer gives none, or a block that means its entries. n: how many more words it may have.
#
# Each value of an entry is good: no list is inside of a list. The law round of Select (sim_round.bend) gives this for each
# value of a run: each call that a call goes over into is good, too (Is.call). What a block of the other role has is what that
# role wrote here, from good values
law block.write:
  for +fs: List<&2, Nt.Fun>
  for +b: Nat
  for +ns: Nm.Names
  for +o: Nt.Ins
  for +linked: Gc.Funs.in(Bl.Block.funs(b, ns, o), fs)
  for +fine: Ns.Names.fine(ns)
  for +us: List<&2, B.Func>
  for +kids: B.Vals()
  for +y: Rt.Layout
  for +fit: Gc.Layout.fine(y)
  for +q: Gc.Lim
  for +max: Nat
  for +m: List<&2, Nt.Wd>
  for +r: Gc.Regs
  for +g: Hp.Eng
  for +new: List<&2, Gc.Spot>
  for +old: List<&2, Gc.Spot>
  for +live: Hp.Live(y, q, max, r, g, new, old)
  for +es: List<&2, S.Entry>
  for +n: Nat
  for +a: Nat
  for +z: Nat
  for +at: S.Entries.at(es, m, new, old, z, Nat.add(Nat.double(S.Count(es)), z))
  for +low: Gc.Le(Nat.add(Nat.add(S.Count(es), n), a), z)
  for +room: S.Room(Nat.add(Nat.double(Nat.add(S.Count(es), n)), Nat.sub(z, a)), a, new, old, Gc.Regs.end(r))
  for +k: Nat
  for +steps: Gc.Le(S.Steps(Nat.add(S.Count(es), n), ns), k)
  S.Wrote(S.Entries.item(es, Ns.Names.of(ns, us), kids), Ns.Names.of(ns, us), kids, m, new, old, r, g, a, Nat.add(S.Count(es), n),
    Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(S.Count(es)), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs))

# LAW: it gives a block when the entries can go over and there are enough words
law block.writes:
  for +fs: List<&2, Nt.Fun>
  for +b: Nat
  for +ns: Nm.Names
  for +o: Nt.Ins
  for +linked: Gc.Funs.in(Bl.Block.funs(b, ns, o), fs)
  for +fine: Ns.Names.fine(ns)
  for +us: List<&2, B.Func>
  for +kids: B.Vals()
  for +y: Rt.Layout
  for +fit: Gc.Layout.fine(y)
  for +q: Gc.Lim
  for +max: Nat
  for +m: List<&2, Nt.Wd>
  for +r: Gc.Regs
  for +g: Hp.Eng
  for +new: List<&2, Gc.Spot>
  for +old: List<&2, Gc.Spot>
  for +live: Hp.Live(y, q, max, r, g, new, old)
  for +es: List<&2, S.Entry>
  for +n: Nat
  for +a: Nat
  for +z: Nat
  for +at: S.Entries.at(es, m, new, old, z, Nat.add(Nat.double(S.Count(es)), z))
  for +low: Gc.Le(Nat.add(Nat.add(S.Count(es), n), a), z)
  for +room: S.Room(Nat.add(Nat.double(Nat.add(S.Count(es), n)), Nat.sub(z, a)), a, new, old, Gc.Regs.end(r))
  for +k: Nat
  for +steps: Gc.Le(S.Steps(Nat.add(S.Count(es), n), ns), k)
  for +go: S.Entries.go(es, Ns.Names.keys(ns), m, new, old, Nat.add(Nat.double(S.Count(es)), z))
  for +few: Gc.Le(S.Entries.words(es), Nat.add(S.Count(es), n))
  S.Gives(Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(S.Count(es)), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs))
