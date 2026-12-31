# roles: the laws on blocks that are still open
# =============================================
#
# Our own solver takes no file that imports an open law. So these are apart from block_spec.bend until they are proven.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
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

# LAW: for a block bs of n words that the law reads as the value x, wherever it stands in the row, the reader gives none, or a
# word that holds x
law block.read:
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
  for +xs: List<&2, Word(8n)>
  for +bs: List<&2, Word(8n)>
  for +zs: List<&2, Word(8n)>
  for +a: Nat
  for +n: Nat
  for +size: {By.len(bs) == Nat.mul(8n, n) : Nat}
  for +there: By.words(List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs)), m, a)
  for +s: Nat
  for +t: Nat
  for +places: S.Places(y, m, r, new, old, n, a, By.len(List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs))), s, t, List.length(&2, Fl.Val, kids))
  for +held: S.Kids.at(kids, m, new, old, t)
  for +x: Fl.Val
  for +means: {B.Body.is(Ns.Names.of(ns, us), kids, bs) == Some{B.Item.val{x}} : Maybe<&2, B.Item>}
  for +good: {Re.Val.is_good(x, Re.Place.value{}) == True{} : Bool}
  for +k: Nat
  for +steps: Gc.Le(Nat.add(Nat.mul(16n, n), 32n), k)
  S.Took(x, y, q, max, m, new, old, r, g, n, Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], Hp.State.of(m, r, g), fs))

# LAW: it gives the value when it knows each word
law block.reads:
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
  for +xs: List<&2, Word(8n)>
  for +bs: List<&2, Word(8n)>
  for +zs: List<&2, Word(8n)>
  for +a: Nat
  for +n: Nat
  for +size: {By.len(bs) == Nat.mul(8n, n) : Nat}
  for +there: By.words(List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs)), m, a)
  for +s: Nat
  for +t: Nat
  for +places: S.Places(y, m, r, new, old, n, a, By.len(List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs))), s, t, List.length(&2, Fl.Val, kids))
  for +held: S.Kids.at(kids, m, new, old, t)
  for +x: Fl.Val
  for +means: {B.Body.is(Ns.Names.of(ns, us), kids, bs) == Some{B.Item.val{x}} : Maybe<&2, B.Item>}
  for +good: {Re.Val.is_good(x, Re.Place.value{}) == True{} : Bool}
  for +k: Nat
  for +steps: Gc.Le(Nat.add(Nat.mul(16n, n), 32n), k)
  for +known: {S.Cells.are_known(Maybe.default(&2, B.Cells(), B.Cells.of(bs), Nil{})) == True{} : Bool}
  S.Gives(Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], Hp.State.of(m, r, g), fs))
