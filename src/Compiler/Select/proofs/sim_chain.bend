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
import ./good_list.bend as Gl

# the chain is Data when the fields are
def data(+vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs))) -> {Fl.Val.is_data.go(Fl.Val.chain(vs), False{}) == Fl.Val.is_data.go(vs, True{}) : Bool}:
  Gl.fields(~(vs => {Fl.Val.is_data.go(Fl.Val.chain(vs), False{}) == Fl.Val.is_data.go(vs, True{}) : Bool}), ~({==}), ~(a1 => +b1 => _ => ih => Equal.cong(Bool, Bool, o => Bool.and(Fl.Val.is_data.go(a1, False{}), o), Fl.Val.is_data.go(Fl.Val.chain(b1), False{}), Fl.Val.is_data.go(b1, True{}), ih)), vs, good)

# the chain has a cell of two words for each field
def words(vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs))) -> {Re.words.of(vs) == Re.add.length(vs) : Nat}:
  match vs:
    case Fl.Val.lab{_}:
      K.ff({Re.words.of(vs) == Re.add.length(vs) : Nat}, good)
    case Fl.Val.rfl{}:
      K.ff({Re.words.of(vs) == Re.add.length(vs) : Nat}, good)
    case Fl.Val.opq{}:
      K.ff({Re.words.of(vs) == Re.add.length(vs) : Nat}, good)
    case Fl.Val.tup{_, _, _}:
      K.ff({Re.words.of(vs) == Re.add.length(vs) : Nat}, good)
    case Fl.Val.ctor{_, _}:
      K.ff({Re.words.of(vs) == Re.add.length(vs) : Nat}, good)
    case Fl.Val.nat{_}:
      K.ff({Re.words.of(vs) == Re.add.length(vs) : Nat}, good)
    case Fl.Val.u32{_}:
      K.ff({Re.words.of(vs) == Re.add.length(vs) : Nat}, good)
    case Fl.Val.word{_, _}:
      K.ff({Re.words.of(vs) == Re.add.length(vs) : Nat}, good)
    case Fl.Val.odd{_}:
      K.ff({Re.words.of(vs) == Re.add.length(vs) : Nat}, good)
    case Fl.Val.fun{_, _}:
      K.ff({Re.words.of(vs) == Re.add.length(vs) : Nat}, good)
    case Fl.Val.exp{_, _}:
      K.ff({Re.words.of(vs) == Re.add.length(vs) : Nat}, good)
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a1, +b1}:
      %Equal.sym(Nat, Re.words.of(b1), Re.add.length(b1), words(b1, K.and.r(Fl.Val.is_term(a1) && Re.is_good.value(a1), Re.is_good.fields(b1), good))) : {2n+Nat.add(Gc.Tree.words(Re.Tree.of(a1)), Nat.add(_, 0n)) == Nat.add(1n+Fl.Val.length(b1), Nat.add(1n+Fl.Val.length(b1), Nat.add(Gc.Tree.words(Re.Tree.of(a1)), Re.words.tree(b1)))) : Nat}
      L.eq([Gc.Tree.words(Re.Tree.of(a1)), Fl.Val.length(b1), Re.words.tree(b1)], [], L.P{L.C{2n}, L.P{L.V{0n}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.V{2n}}}, L.C{0n}}}}, L.P{L.P{L.C{1n}, L.V{1n}}, L.P{L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.V{2n}}}}, {==})
