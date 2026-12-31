# selection: a constructor as a pair, its label with the chain of its fields
# =========================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../../Book/impl.bend as Bk
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_lin.bend as Li
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_round.bend as Rd
import ./sim_words.bend as Wo
import ./rt_kit.bend as Hk
import ../../../Shared/proofs/nums.bend as Nu

# the chain is Data when the fields are
def data(vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> {Fl.Val.is_data.go(Fl.Val.chain(vs), False{}) == Fl.Val.is_data.go(vs, True{}) : Bool}:
  match vs:
    case Fl.Val.lab{+k1}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(Fl.Val.lab{k1}), False{}) == Fl.Val.is_data.go(Fl.Val.lab{k1}, True{}) : Bool}, good)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(Fl.Val.rfl{}), False{}) == Fl.Val.is_data.go(Fl.Val.rfl{}, True{}) : Bool}, good)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(Fl.Val.opq{}), False{}) == Fl.Val.is_data.go(Fl.Val.opq{}, True{}) : Bool}, good)
    case Fl.Val.tup{+q1, +a1, +b1}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(Fl.Val.tup{q1, a1, b1}), False{}) == Fl.Val.is_data.go(Fl.Val.tup{q1, a1, b1}, True{}) : Bool}, good)
    case Fl.Val.ctor{+k1, +vs1}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(Fl.Val.ctor{k1, vs1}), False{}) == Fl.Val.is_data.go(Fl.Val.ctor{k1, vs1}, True{}) : Bool}, good)
    case Fl.Val.nat{+n1}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(Fl.Val.nat{n1}), False{}) == Fl.Val.is_data.go(Fl.Val.nat{n1}, True{}) : Bool}, good)
    case Fl.Val.u32{+u1}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(Fl.Val.u32{u1}), False{}) == Fl.Val.is_data.go(Fl.Val.u32{u1}, True{}) : Bool}, good)
    case Fl.Val.word{+n1, +w1}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(Fl.Val.word{n1, w1}), False{}) == Fl.Val.is_data.go(Fl.Val.word{n1, w1}, True{}) : Bool}, good)
    case Fl.Val.odd{+k1}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(Fl.Val.odd{k1}), False{}) == Fl.Val.is_data.go(Fl.Val.odd{k1}, True{}) : Bool}, good)
    case Fl.Val.fun{+f1, +vs1}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(Fl.Val.fun{f1, vs1}), False{}) == Fl.Val.is_data.go(Fl.Val.fun{f1, vs1}, True{}) : Bool}, good)
    case Fl.Val.exp{+f1, +vs1}:
      K.ff({Fl.Val.is_data.go(Fl.Val.chain(Fl.Val.exp{f1, vs1}), False{}) == Fl.Val.is_data.go(Fl.Val.exp{f1, vs1}, True{}) : Bool}, good)
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a1, +b1}:
      %Equal.sym(Bool, Fl.Val.is_data.go(Fl.Val.chain(b1), False{}), Fl.Val.is_data.go(b1, True{}), data(b1, K.and.r(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), good))) : {Bool.and(Fl.Val.is_data.go(a1, False{}), _) == Bool.and(Fl.Val.is_data.go(a1, False{}), Fl.Val.is_data.go(b1, True{})) : Bool}
      {==}

# the chain has a cell of two words for each field
def words(vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> {Gc.Tree.words(Re.Tree.of(Fl.Val.chain(vs))) == Nat.add(Fl.Val.length(vs), Nat.add(Fl.Val.length(vs), Gc.Tree.words(Re.Val.tree(vs, True{})))) : Nat}:
  match vs:
    case Fl.Val.lab{+k1}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(Fl.Val.lab{k1}))) == Nat.add(Fl.Val.length(Fl.Val.lab{k1}), Nat.add(Fl.Val.length(Fl.Val.lab{k1}), Gc.Tree.words(Re.Val.tree(Fl.Val.lab{k1}, True{})))) : Nat}, good)
    case Fl.Val.rfl{}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(Fl.Val.rfl{}))) == Nat.add(Fl.Val.length(Fl.Val.rfl{}), Nat.add(Fl.Val.length(Fl.Val.rfl{}), Gc.Tree.words(Re.Val.tree(Fl.Val.rfl{}, True{})))) : Nat}, good)
    case Fl.Val.opq{}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(Fl.Val.opq{}))) == Nat.add(Fl.Val.length(Fl.Val.opq{}), Nat.add(Fl.Val.length(Fl.Val.opq{}), Gc.Tree.words(Re.Val.tree(Fl.Val.opq{}, True{})))) : Nat}, good)
    case Fl.Val.tup{+q1, +a1, +b1}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(Fl.Val.tup{q1, a1, b1}))) == Nat.add(Fl.Val.length(Fl.Val.tup{q1, a1, b1}), Nat.add(Fl.Val.length(Fl.Val.tup{q1, a1, b1}), Gc.Tree.words(Re.Val.tree(Fl.Val.tup{q1, a1, b1}, True{})))) : Nat}, good)
    case Fl.Val.ctor{+k1, +vs1}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(Fl.Val.ctor{k1, vs1}))) == Nat.add(Fl.Val.length(Fl.Val.ctor{k1, vs1}), Nat.add(Fl.Val.length(Fl.Val.ctor{k1, vs1}), Gc.Tree.words(Re.Val.tree(Fl.Val.ctor{k1, vs1}, True{})))) : Nat}, good)
    case Fl.Val.nat{+n1}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(Fl.Val.nat{n1}))) == Nat.add(Fl.Val.length(Fl.Val.nat{n1}), Nat.add(Fl.Val.length(Fl.Val.nat{n1}), Gc.Tree.words(Re.Val.tree(Fl.Val.nat{n1}, True{})))) : Nat}, good)
    case Fl.Val.u32{+u1}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(Fl.Val.u32{u1}))) == Nat.add(Fl.Val.length(Fl.Val.u32{u1}), Nat.add(Fl.Val.length(Fl.Val.u32{u1}), Gc.Tree.words(Re.Val.tree(Fl.Val.u32{u1}, True{})))) : Nat}, good)
    case Fl.Val.word{+n1, +w1}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(Fl.Val.word{n1, w1}))) == Nat.add(Fl.Val.length(Fl.Val.word{n1, w1}), Nat.add(Fl.Val.length(Fl.Val.word{n1, w1}), Gc.Tree.words(Re.Val.tree(Fl.Val.word{n1, w1}, True{})))) : Nat}, good)
    case Fl.Val.odd{+k1}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(Fl.Val.odd{k1}))) == Nat.add(Fl.Val.length(Fl.Val.odd{k1}), Nat.add(Fl.Val.length(Fl.Val.odd{k1}), Gc.Tree.words(Re.Val.tree(Fl.Val.odd{k1}, True{})))) : Nat}, good)
    case Fl.Val.fun{+f1, +vs1}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(Fl.Val.fun{f1, vs1}))) == Nat.add(Fl.Val.length(Fl.Val.fun{f1, vs1}), Nat.add(Fl.Val.length(Fl.Val.fun{f1, vs1}), Gc.Tree.words(Re.Val.tree(Fl.Val.fun{f1, vs1}, True{})))) : Nat}, good)
    case Fl.Val.exp{+f1, +vs1}:
      K.ff({Gc.Tree.words(Re.Tree.of(Fl.Val.chain(Fl.Val.exp{f1, vs1}))) == Nat.add(Fl.Val.length(Fl.Val.exp{f1, vs1}), Nat.add(Fl.Val.length(Fl.Val.exp{f1, vs1}), Gc.Tree.words(Re.Val.tree(Fl.Val.exp{f1, vs1}, True{})))) : Nat}, good)
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a1, +b1}:
      %Equal.sym(Nat, Gc.Tree.words(Re.Tree.of(Fl.Val.chain(b1))), Nat.add(Fl.Val.length(b1), Nat.add(Fl.Val.length(b1), Gc.Tree.words(Re.Val.tree(b1, True{})))), words(b1, K.and.r(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), good))) : {2n+Nat.add(Gc.Tree.words(Re.Tree.of(a1)), Nat.add(_, 0n)) == Nat.add(1n+Fl.Val.length(b1), Nat.add(1n+Fl.Val.length(b1), Nat.add(Gc.Tree.words(Re.Tree.of(a1)), Gc.Tree.words(Re.Val.tree(b1, True{}))))) : Nat}
      Li.ring([Gc.Tree.words(Re.Tree.of(a1)), Fl.Val.length(b1), Gc.Tree.words(Re.Val.tree(b1, True{}))], Li.P{Li.C{2n}, Li.P{Li.V{0n}, Li.P{Li.P{Li.V{1n}, Li.P{Li.V{1n}, Li.V{2n}}}, Li.C{0n}}}}, Li.P{Li.P{Li.C{1n}, Li.V{1n}}, Li.P{Li.P{Li.C{1n}, Li.V{1n}}, Li.P{Li.V{0n}, Li.V{2n}}}}, {==}, {==})

def is_lt.le(+n: Nat, h: Ss.T(Nat.is_lt(n, Nu.n16()))) -> Gc.Le(n, 15n):
  K.lt.le(n, Nu.n16(), h)

# LAW: the pair has few words more than the constructor
def less(+k1: List<&2, Word(8n)>, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, vs}, Re.Place.value{}))) -> Gc.Le(Rd.Call.words(Ss.Call.eval{Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, fs}), Nat.add(Nu.n17(), Rd.Call.words(Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}))):
  +few = K.and.l(Nat.is_lt(Fl.Val.length(vs), Nu.n16()), Re.Val.is_good(vs, Re.Place.fields{}), good)
  +flds = K.and.r(Nat.is_lt(Fl.Val.length(vs), Nu.n16()), Re.Val.is_good(vs, Re.Place.fields{}), good)
  Li.lin([Gc.Tree.words(Re.Tree.of(Fl.Val.chain(vs))), Fl.Val.length(vs), Gc.Tree.words(Re.Val.tree(vs, True{})), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k1, vs})), Gc.Tree.words(Re.Frames.tree(fs)), Fs.Val.words(vs, True{})], Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.C{0n}}}}, Li.P{Li.V{4n}, Li.C{0n}}}, Li.P{Li.C{Nu.n17()}, Li.P{Li.V{3n}, Li.P{Li.V{4n}, Li.C{0n}}}},
    [Li.F{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.V{1n}, Li.V{2n}}}}, Li.F{Li.P{Li.V{1n}, Li.V{5n}}, Li.V{3n}}, Li.F{Li.V{2n}, Li.V{5n}}, Li.F{Li.V{1n}, Li.C{15n}}],
    (Li.le.eq(Gc.Tree.words(Re.Tree.of(Fl.Val.chain(vs))), Nat.add(Fl.Val.length(vs), Nat.add(Fl.Val.length(vs), Gc.Tree.words(Re.Val.tree(vs, True{})))), words(vs, flds)), (Li.eq.le(Nat.add(Fl.Val.length(vs), Fs.Val.words(vs, True{})), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k1, vs})), Wo.value(Fl.Val.ctor{k1, vs}, good)),
      (Li.le.eq(Gc.Tree.words(Re.Val.tree(vs, True{})), Fs.Val.words(vs, True{}), Wo.held(vs, Hk.held.of(vs, flds))), (is_lt.le(Fl.Val.length(vs), few), Unit{})))), {==})
