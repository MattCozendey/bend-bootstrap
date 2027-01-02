# selection: a constructor as a pair, its label with the chain of its fields
# =========================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../../Book/impl.bend as Bk
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Shared/proofs/lin.bend as L
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_round.bend as Rd
import ./sim_words.bend as Wo
import ./rt_kit.bend as Hk

# the chain is Data when the fields are
def data(vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> {Fl.Val.is_data.go(Fl.Val.chain(vs), False{}) == Fl.Val.is_data.go(vs, True{}) : Bool}:
  match vs:
    case Fl.Val.lab{_}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(vs), False{}) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(vs), False{}) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(vs), False{}) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.tup{_, _, _}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(vs), False{}) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.ctor{_, _}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(vs), False{}) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.nat{_}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(vs), False{}) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.u32{_}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(vs), False{}) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.word{_, _}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(vs), False{}) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.odd{_}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(vs), False{}) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.fun{_, _}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(vs), False{}) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.exp{_, _}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(vs), False{}) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a1, +b1}:
      %Equal.sym(Bool, Fl.Val.is_data.go(Fl.Val.chain(b1), False{}), Fl.Val.is_data.go(b1, True{}), data(b1, K.and.r(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), good))) : {Bool.and(Fl.Val.is_data.go(a1, False{}), _) == Bool.and(Fl.Val.is_data.go(a1, False{}), Fl.Val.is_data.go(b1, True{})) : Bool}
      {==}

# the chain has a cell of two words for each field
def words(vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> {Gc.Tree.words(Re.Tree.of(Fl.Val.chain(vs))) == Nat.add(Fl.Val.length(vs), Nat.add(Fl.Val.length(vs), Gc.Tree.words(Re.Val.tree(vs, True{})))) : Nat}:
  match vs:
    case Fl.Val.lab{_}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(vs))) == Nat.add(Fl.Val.length(vs), Nat.add(Fl.Val.length(vs), Gc.Tree.words(Re.Val.tree(vs, True{})))) : Nat}, good)
    case Fl.Val.rfl{}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(vs))) == Nat.add(Fl.Val.length(vs), Nat.add(Fl.Val.length(vs), Gc.Tree.words(Re.Val.tree(vs, True{})))) : Nat}, good)
    case Fl.Val.opq{}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(vs))) == Nat.add(Fl.Val.length(vs), Nat.add(Fl.Val.length(vs), Gc.Tree.words(Re.Val.tree(vs, True{})))) : Nat}, good)
    case Fl.Val.tup{_, _, _}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(vs))) == Nat.add(Fl.Val.length(vs), Nat.add(Fl.Val.length(vs), Gc.Tree.words(Re.Val.tree(vs, True{})))) : Nat}, good)
    case Fl.Val.ctor{_, _}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(vs))) == Nat.add(Fl.Val.length(vs), Nat.add(Fl.Val.length(vs), Gc.Tree.words(Re.Val.tree(vs, True{})))) : Nat}, good)
    case Fl.Val.nat{_}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(vs))) == Nat.add(Fl.Val.length(vs), Nat.add(Fl.Val.length(vs), Gc.Tree.words(Re.Val.tree(vs, True{})))) : Nat}, good)
    case Fl.Val.u32{_}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(vs))) == Nat.add(Fl.Val.length(vs), Nat.add(Fl.Val.length(vs), Gc.Tree.words(Re.Val.tree(vs, True{})))) : Nat}, good)
    case Fl.Val.word{_, _}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(vs))) == Nat.add(Fl.Val.length(vs), Nat.add(Fl.Val.length(vs), Gc.Tree.words(Re.Val.tree(vs, True{})))) : Nat}, good)
    case Fl.Val.odd{_}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(vs))) == Nat.add(Fl.Val.length(vs), Nat.add(Fl.Val.length(vs), Gc.Tree.words(Re.Val.tree(vs, True{})))) : Nat}, good)
    case Fl.Val.fun{_, _}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(vs))) == Nat.add(Fl.Val.length(vs), Nat.add(Fl.Val.length(vs), Gc.Tree.words(Re.Val.tree(vs, True{})))) : Nat}, good)
    case Fl.Val.exp{_, _}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(vs))) == Nat.add(Fl.Val.length(vs), Nat.add(Fl.Val.length(vs), Gc.Tree.words(Re.Val.tree(vs, True{})))) : Nat}, good)
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a1, +b1}:
      %Equal.sym(Nat, Gc.Tree.words(Re.Tree.of(Fl.Val.chain(b1))), Nat.add(Fl.Val.length(b1), Nat.add(Fl.Val.length(b1), Gc.Tree.words(Re.Val.tree(b1, True{})))), words(b1, K.and.r(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), good))) : {2n+Nat.add(Gc.Tree.words(Re.Tree.of(a1)), Nat.add(_, 0n)) == Nat.add(1n+Fl.Val.length(b1), Nat.add(1n+Fl.Val.length(b1), Nat.add(Gc.Tree.words(Re.Tree.of(a1)), Gc.Tree.words(Re.Val.tree(b1, True{}))))) : Nat}
      L.eq([Gc.Tree.words(Re.Tree.of(a1)), Fl.Val.length(b1), Gc.Tree.words(Re.Val.tree(b1, True{}))], [], L.P{L.C{2n}, L.P{L.V{0n}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.V{2n}}}, L.C{0n}}}}, L.P{L.P{L.C{1n}, L.V{1n}}, L.P{L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.V{2n}}}}, {==})

def is_lt.le(+n: Nat, h: Ss.T(Nat.is_lt(n, 16n))) -> Gc.Le(n, 15n):
  K.lt.le(n, 16n, h)

# LAW: the pair has few words more than the constructor
def less(+k1: List<&2, Word(8n)>, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, vs}, Re.Place.value{}))) -> Gc.Le(Rd.Call.words(Ss.Call.eval{Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, fs}), Nat.add(17n, Rd.Call.words(Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}))):
  +few = K.and.l(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), good)
  +flds = K.and.r(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), good)
  L.le([Gc.Tree.words(Re.Tree.of(Fl.Val.chain(vs))), Fl.Val.length(vs), Gc.Tree.words(Re.Val.tree(vs, True{})), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k1, vs})), Gc.Tree.words(Re.Frames.tree(fs)), Fs.Val.words(vs, True{})], [L.F{L.V{0n}, L.P{L.V{1n}, L.P{L.V{1n}, L.V{2n}}}}, L.F{L.P{L.V{1n}, L.V{5n}}, L.V{3n}}, L.F{L.V{2n}, L.V{5n}}, L.F{L.V{1n}, L.C{15n}}], L.P{L.P{L.C{2n}, L.P{L.C{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.V{4n}, L.C{0n}}}, L.P{L.C{17n}, L.P{L.V{3n}, L.P{L.V{4n}, L.C{0n}}}}, (L.eq.le(Gc.Tree.words(Re.Tree.of(Fl.Val.chain(vs))), Nat.add(Fl.Val.length(vs), Nat.add(Fl.Val.length(vs), Gc.Tree.words(Re.Val.tree(vs, True{})))), words(vs, flds)), (L.le.rev(Nat.add(Fl.Val.length(vs), Fs.Val.words(vs, True{})), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k1, vs})), Wo.value(Fl.Val.ctor{k1, vs}, good)), (L.eq.le(Gc.Tree.words(Re.Val.tree(vs, True{})), Fs.Val.words(vs, True{}), Wo.held(vs, Hk.held.of(vs, flds))), (is_lt.le(Fl.Val.length(vs), few), {==})))))
