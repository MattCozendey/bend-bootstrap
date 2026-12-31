# roles: the law on a row that is a call
# ======================================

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
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../Pair/partner.bend as Pa
import ../cut.bend as Cu
import ../worker.bend as Wk
import ./call_spec.bend as C

# LAW: for a block bs that the law reads as the offer of the frame f with the values vs, of which those at hs are holes, a
# helper gets none, or the cut of f with these values. So it gets none when f has no cut. fit: a real offer has as many
# values as its frame. good: as in block.read
law call.read:
  for +fs: List<&2, Nt.Fun>
  for +b: Nat
  for +ns: Nm.Names
  for +d: Nat
  for +cs: List<&2, Cu.Cut>
  for +linked: Gc.Funs.in(Con{C.Part.fun(d, cs, ns), Bl.Block.funs(b, ns, Wk.Read.call(d))}, fs)
  for +fine: Ns.Names.fine(ns)
  for +us: List<&2, B.Func>
  for +named: C.Cuts.named(cs, ns, us)
  for +kids: B.Vals()
  for +y: Rt.Layout
  for +layout: Gc.Layout.fine(y)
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
  for +room: C.Room(y, r, n, s)
  for +f: Nt.Fn
  for +vs: Fl.Val
  for +hs: Nc.Holes()
  for +means: {B.Body.is(Ns.Names.of(ns, us), kids, bs) == Some{B.Item.call{Pa.Offer{f, vs, hs}}} : Maybe<&2, B.Item>}
  for +good: {Re.Val.is_good(vs, Re.Place.held{}) == True{} : Bool}
  for +fit: {C.Cuts.fit(cs, f, Fl.Val.length(vs)) == True{} : Bool}
  for +k: Nat
  for +steps: Gc.Le(Nat.add(Nat.mul(16n, n), 32n), k)
  C.Called(cs, f, vs, y, q, max, m, new, old, r, g, Nat.add(n, s), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], Hp.State.of(m, r, g), fs))
