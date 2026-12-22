# flat: the load of some blocks is a sum
# ======================================
#
# The table of names of an object does not change how many bytes its functions take. So the load
# of some blocks is the sum of the loads of each, which evaluate also for unknown names.

import Base
import ../../shared/wasm/kit.bend as Kt
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Link/proofs/out.bend as Ou
import ../../Build/proofs/status_code.bend as Sc
import ./plain.bend as Pl
import ./weight_spec.bend as Ws

def Fun.load(f: Nt.Fun) -> Nat:
  7n+Sc.Fun.size(Em.Fun.put(f))

def Sum(bs: List<&2, Fl.Block>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{b, rest}:
      Nat.add(Fun.load(Sl.Block.fun(b)), Sum(rest))

def with.load(o: Ob.Out, +t: U32, +n: Nat, +z: Nat, +bs: List<&2, Ob.Body>) -> {Pl.Obj.load(Ob.Obj.with(o, t, n, z, bs)) == Nat.add(7n+Ou.size(o), Pl.Bodies.load(bs)) : Nat}:
  match o:
    case Ob.Out{_, _, _, _, _}:
      {==}

def add.load(b: Em.Body, o: Ob.Obj) -> {Pl.Obj.load(Ob.Obj.add(b, o)) == Nat.add(7n+Sc.Fun.size(b), Pl.Obj.load(o)) : Nat}:
  match b o:
    case Em.Body{+t, +ls, +xs} Ob.Obj{+n, +z, +bs, +tb}:
      %Sc.fun.size(Em.Body{t, ls, xs}, tb) : {Pl.Obj.load(Ob.Obj.add(Em.Body{t, ls, xs}, Ob.Obj{n, z, bs, tb})) == Nat.add(7n+_, Pl.Bodies.load(bs)) : Nat}
      with.load(Sc.Fun.out(Em.Body{t, ls, xs}, tb), t, n, z, bs)

def funs.load(bs: List<&2, Fl.Block>, +o: Ob.Obj) -> {Pl.Obj.load(Ob.Obj.funs(Sl.Blocks.funs(bs), o)) == Nat.add(Sum(bs), Pl.Obj.load(o)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +f = Em.Fun.put(Sl.Block.fun(b))
      +x = Fun.load(Sl.Block.fun(b))
      Equal.trans(Nat, Pl.Obj.load(Ob.Obj.funs(Sl.Blocks.funs(rest), Ob.Obj.add(f, o))), Nat.add(Sum(rest), Pl.Obj.load(Ob.Obj.add(f, o))), Nat.add(Nat.add(x, Sum(rest)), Pl.Obj.load(o)), funs.load(rest, Ob.Obj.add(f, o)),
        (%Equal.sym(Nat, Pl.Obj.load(Ob.Obj.add(f, o)), Nat.add(x, Pl.Obj.load(o)), add.load(f, o)) : {Nat.add(Sum(rest), _) == Nat.add(Nat.add(x, Sum(rest)), Pl.Obj.load(o)) : Nat}; Sc.swap(x, Sum(rest), Pl.Obj.load(o))))

# FACT: the load is the sum
def load(+bs: List<&2, Fl.Block>) -> {Ws.Blocks.load(bs) == Sum(bs) : Nat}:
  Equal.trans(Nat, Ws.Blocks.load(bs), Nat.add(Sum(bs), 0n), Sum(bs), funs.load(bs, Ob.Obj.empty()), Kt.add.zero(Sum(bs)))
