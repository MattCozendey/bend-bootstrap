# roles: the law on the values of a row that the writer gave
# ==========================================================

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
import ./fits_spec.bend as Fs

# LAW: the writer gives none, or each value of the entries fits, with no function and no thunk in it. st: what the entries leave, so none of them is for nothing.
# The other premises are those of block.write
law block.fits:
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
  for +st: B.Stack()
  for +leave: {S.Entries.read(es, Ns.Names.of(ns, us), kids, Some{B.Got{Nil{}, Nil{}}}) == Some{B.Got{st, Nil{}}} : Maybe<&2, B.Got>}
  Gc.Alt(Hp.Ex(Nt.State, t => {Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(S.Count(es)), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}), Fs.Entries.fit(es))
