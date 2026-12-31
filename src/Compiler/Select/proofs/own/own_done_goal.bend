# done_goal.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own_done.py

import Base
import ./sim_spec.bend as SsQ
import ./own_done_later.bend as DlN
import ../sim_spec.bend as Ss
import ../done_later.bend as Dl
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./deep.bend as Dp9
import ./last.bend as Ls
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Flow/impl.bend as Fl
import ../../../Flow/spec.bend as Fs
import ../done_spec.bend as Ds
import ../../../Runtime/impl.bend as Rt
import ../rel.bend as Re

def Ready(+own9: Ls.Lane(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +z: Maybe<&2, Gc.Tree>, +bs: List<&2, Word(8n)>) -> Data:
  Gc.And(Ls.Here.live(own9, x, h), Gc.And(DlN.Frame(own9, x, h, a, z), Dl.Here.bytes(h, a, bs)))

def Out(+own9: Ls.Lane(), +x: Ss.Fix, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, out: Maybe<&2, List<&2, Word(8n)>>, +r0: Nt.Res) -> Data:
  match out:
    case Some{+cs}:
      Hp.Ex(Ss.Here, k => Gc.And({r0 == Nt.Res.ret{st1, SsQ.Here.state(Ls.own(own9), k)} : Nt.Res}, Gc.And({Nt.State.read(SsQ.Here.state(Ls.own(own9), k)) == Some{List.append(&2, Word(8n), bs, cs)} : Maybe<&2, List<&2, Word(8n)>>},
        Gc.And(Ls.Here.live(own9, x, k), DlN.Here.next(own9, k, z)))))
    case None{}:
      Hp.Ex(Nt.State, s => {r0 == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res})

def Goal(+own9: Ls.Lane(), +x: Ss.Fix, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +n: Nat, +r0: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Nat.add(Ds.Val.size(v), Nat.add(255n, Gc.Steps(Ss.Fix.max(x)))), n, r0), Gc.Alt(Ls.Full(r0), Out(own9, x, z, st1, bs, Fs.Val.bytes(v), r0)))

law output:
  for +own9: Ls.Lane()
  for +x: Ss.Fix
  for +fine: Ss.Fix.fine(x)
  for +a: Nat
  for +z: Maybe<&2, Gc.Tree>
  for +st1: Nt.Wd
  for +h: Ss.Here
  for +ready: Ready(own9, x, h, a, z, Nil{})
  for +v: Fl.Val
  for +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}))
  for +w: Nt.Wd
  for +holds: SsQ.Here.holds(Ls.own(own9), h, Re.Tree.of(v), w)
  for +need: Unit
  for +n: Nat
  Goal(own9, x, z, st1, Nil{}, v, n, SsQ.Helper.run(Ls.own(own9), x, n, Rt.Rt.output(), [w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, st1], h))
