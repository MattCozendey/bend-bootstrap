# selection: what the output of a list of bytes does
# ==================================================
#
# Rt.done calls Rt.output with a list, or with the list of a request. The law output is all that
# it needs of this function.

import Base
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./done_spec.bend as Ds
import ./done_later.bend as Dl
import ./done_grow.bend as Dg
import ../../../Shared/proofs/kit.bend as K

# the heap h has the bytes bs from the address a on, the address of Rt.Exp.free, and the tree z
# in Reg.next, when there is one
def Ready(+x: Ss.Fix, +h: Ss.Here, +a: Nat, +z: Maybe<&2, Gc.Tree>, +bs: List<&2, Word(8n)>) -> Data:
  Gc.And(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)))

# the run r0 ends with the status st1 and the bytes bs and out, or there is no list
def Out(+x: Ss.Fix, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, out: Maybe<&2, List<&2, Word(8n)>>, +r0: Nt.Res) -> Data:
  match out:
    case Some{+cs}:
      Hp.Ex(Ss.Here, k => Gc.And({r0 == Ss.ret.state(st1, k) : Nt.Res}, Gc.And({Nt.State.read(Ss.Here.state(k)) == Some{List.append(&2, Word(8n), bs, cs)} : Maybe<&2, List<&2, Word(8n)>>},
        Gc.And(Ss.Here.live(x, k), Dl.Here.next(k, z)))))
    case None{}:
      Hp.Ex(Nt.State, s => {r0 == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res})

# the run r0 of n steps puts the bytes that the list v is after the bytes bs
def Goal(+x: Ss.Fix, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +n: Nat, +r0: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Nat.add(Ds.Val.size(v), Nat.add(255n, Gc.Steps(Ss.Fix.max(x)))), n, r0), Gc.Alt(Ds.Ends.full(x, r0), Out(x, z, st1, bs, Fs.Val.bytes(v), r0)))

# LAW: the list of the value v, from its first byte on
law output:
  for +x: Ss.Fix
  for +fine: Ss.Fix.fine(x)
  for +a: Nat
  for +z: Maybe<&2, Gc.Tree>
  for +st1: Nt.Wd
  for +h: Ss.Here
  for +ready: Ready(x, h, a, z, Nil{})
  for +v: Fl.Val
  for +good: K.Yes(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}))
  for +w: Nt.Wd
  for +holds: Ss.Here.holds(h, Re.Tree.of(v), w)
  for +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v)))
  for +n: Nat
  Goal(x, z, st1, Nil{}, v, n, Ss.Helper.run(x, n, Rt.Rt.output(), [w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, st1], h))
