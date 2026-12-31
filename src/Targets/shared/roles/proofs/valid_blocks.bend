# roles: the functions for fields and blocks, in the place that a role has for them
# =================================================================================

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../codec.bend as Cd
import ../names.bend as Nm
import ../block.bend as Bl
import ./names_spec.bend as Ns
import ./valid_block_spec.bend as Bs
import ./valid_codec.bend as Vc
import ./valid_deep.bend as D
import ./valid_exact.bend as Ex
import ./valid_need.bend as N
import ./valid_role.bend as R

def Funs() -> Data:
  List<&2, Nt.Fun>

def Nats() -> Data:
  List<&2, Nat>

# Fields
# ------

def codec.numbers(+b: Nat) -> R.Numbers(Cd.Codec.funs(b), b):
  ({==}, ({==}, Unit{}))

def codec.are(+b: Nat, +fs: Funs(), +ds: Nats(), +linked: Gc.Funs.in(Cd.Codec.funs(b), fs), d: Bs.Depths.at([0n, 0n], b, ds)) -> N.Are(Cd.Codec.funs(b), [0n, 0n], fs, ds):
  D.are.of(Cd.Codec.funs(b), [0n, 0n], fs, ds, D.bounds.of(Cd.Codec.funs(b), [0n, 0n], b, ds, R.numbers.named(Cd.Codec.funs(b), b, codec.numbers(b)), Unit{}, d), Vc.codec.of(b, fs, ds, linked))

# Blocks
# ------

def labels.numbers(left: List<&2, Nm.Name()>, ks: List<&2, Nm.Name()>, +ns: Nm.Names, +u: Nat) -> R.Numbers(Bl.Label.funs(left, ks, ns, u), u):
  match left ks:
    case Nil{} Nil{}:
      Unit{}
    case Nil{} Con{_, _}:
      Unit{}
    case Con{_, _} Nil{}:
      Unit{}
    case Con{_, +more} Con{+k, +rest}:
      ({==}, labels.numbers(more, Bl.Names.drop(Bl.Label.most(), Con{k, rest}), ns, 1n+u))

def all.numbers(ks: List<&2, Nm.Name()>, +ns: Nm.Names, +u: Nat) -> R.Numbers(Bl.Label.all(ks, ns, u), u):
  match ks:
    case Nil{}:
      ({==}, Unit{})
    case Con{+k, +rest}:
      labels.numbers(Con{k, rest}, Con{k, rest}, ns, u)

def blocks.numbers(+b: Nat, ns: Nm.Names, +o: Nt.Ins) -> R.Numbers(Bl.Block.funs(b, ns, o), b):
  match ns:
    case Nm.Names{+x, +y, +ks, +z}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, all.numbers(ks, Nm.Names{x, y, ks, z}, 7n+b))))))))

def ones.pairs(gs: Funs()) -> D.Pairs(gs, Ex.Ones(gs)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      ones.pairs(rest)

def ones.small(gs: Funs()) -> D.Smalls(Ex.Ones(gs)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      ({==}, ones.small(rest))

def blocks.pairs(+b: Nat, ns: Nm.Names, +o: Nt.Ins) -> D.Pairs(Bl.Block.funs(b, ns, o), Ex.depths.of(ns, b)):
  match ns:
    case Nm.Names{+x, +y, +ks, +z}:
      ones.pairs(Bl.Label.all(ks, Nm.Names{x, y, ks, z}, 7n+b))

def blocks.small(+b: Nat, ns: Nm.Names) -> D.Smalls(Ex.depths.of(ns, b)):
  match ns:
    case Nm.Names{+x, +y, +ks, +z}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ones.small(Bl.Label.all(ks, Nm.Names{x, y, ks, z}, 7n+b)))))))))

# o: the code for the word of an offer
def blocks.are(+b: Nat, +ns: Nm.Names, +o: Nt.Ins, +some: Gc.Le(1n, Ns.Names.count(ns)), +fs: Funs(), +ds: Nats(), +linked: Gc.Funs.in(Bl.Block.funs(b, ns, o), fs), +d: Bs.Depths.at(Ex.depths.of(ns, b), b, ds),
  +offer: V.T(Nt.Ins.is_valid(o, 7n, fs, ds, Nt.Fn.depth(Nt.Fn.rt{Bl.Code.read(b)}, ds)))) -> N.Are(Bl.Block.funs(b, ns, o), Ex.depths.of(ns, b), fs, ds):
  +gs = Bl.Block.funs(b, ns, o)
  +es = Ex.depths.of(ns, b)
  D.are.of(gs, es, fs, ds, D.bounds.of(gs, es, b, ds, R.numbers.named(gs, b, blocks.numbers(b, ns, o)), blocks.pairs(b, ns, o), d), Ex.by.names(b, ns, o, some, fs, ds, linked, d, offer))

def read.first(+b: Nat, ns: Nm.Names, +more: Nats()) -> {List.get(&2, Nat, List.append(&2, Nat, Ex.depths.of(ns, b), more), 4n) == Some{2n} : Maybe<&2, Nat>}:
  match ns:
    case Nm.Names{+x, +y, +ks, +z}:
      {==}

# the names of a program have those that it starts with
def some.of(+l: Nm.Name(), +rest: List<&2, Nm.Name()>) -> Gc.Le(1n, List.length(&2, Nm.Name(), Con{l, rest})):
  {==}
