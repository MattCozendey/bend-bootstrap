# turn_spec.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own_done.py

import Base
import ../turn_spec.bend as Me9
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_spec.bend as Ss
import ../../../Flow/spec.bend as Fs
import ../rel.bend as Re
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./deep.bend as Dp9
import ./begin_found.bend as Bf
import ./sim_spec.bend as SsQ
import ../../../Runtime/proofs/gc_heap.bend as Hp

def Begun(+own9: Dp9.Deep(), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +i: List<&2, Word(8n)>, h: Ss.Here, +w: Nt.Wd) -> Data:
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      Gc.And(Gc.And(Ow.Live(Dp9.own(own9), y, q, max, r, g, new, old), Gc.And(Bf.Since(Dp9.own(own9), m, fl), {Hp.Eng.oks(g) == ak : List<&2, Bool>})), Gc.And(Gc.Regs.room(r, 0n), Gc.And(Ow.Holds(Dp9.own(own9), z, m, new, old, Gc.Regs.next(r)),
        Ow.Holds.all(Dp9.own(own9), Re.Pair.trees(Re.Tree.of(Fs.Bytes.val(i)), Re.Frames.tree(Nil{})), m, new, old, [w, Me9.Turn.frame()]))))

law begins:
  for +own9: Dp9.Deep()
  for +y: Rt.Layout
  for +fine: Gc.Layout.fine(y)
  for +fs: List<&2, Nt.Fun>
  for +linked: Bf.Has(fs)
  for +q: Gc.Lim
  for +max: Nat
  for +m: List<&2, Nt.Wd>
  for +r: Gc.Regs
  for +g: Hp.Eng
  for +new: List<&2, Gc.Spot>
  for +old: List<&2, Gc.Spot>
  for +z: Gc.Tree
  for +i: List<&2, Word(8n)>
  for +a: Nat
  for +ws: List<&2, Nt.Wd>
  for +fl: Nt.Wd
  for +same: Bf.Since(Dp9.own(own9), m, fl)
  for +input: Dp9.Input.is(Dp9.own(own9), y, q, max, z, i, a, Hp.Turned.goes{ws, m, r, g, new, old})
  for +free: Ss.T(Me9.Tree.is_free(z))
  exs w: Nt.Wd
  exs h: Ss.Here
  Begun(own9, y, q, max, fl, Hp.Eng.oks(g), z, i, h, w) &
    (@+p: Nat -> {Me9.Turn.run(Nat.add(2n+List.length(&2, Word(8n), i), p), a, List.length(&2, Word(8n), i), Ow.state(Dp9.own(own9), m, r, g), fs) == Nt.Ins.run(p, Me9.Turn.code(), [w], SsQ.Here.state(Dp9.own(own9), h), fs) : Nt.Res}) &
    (@+p: Nat -> Gc.Lt(p, 2n+List.length(&2, Word(8n), i)) -> {Me9.Turn.run(p, a, List.length(&2, Word(8n), i), Ow.state(Dp9.own(own9), m, r, g), fs) == Nt.Res.more{} : Nt.Res})
