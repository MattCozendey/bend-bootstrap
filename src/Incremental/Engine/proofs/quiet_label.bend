# The host: labels that keep their numbers
# ========================================
#
# When the labels that are not the first ones with their bits are the same, each label that
# is in use before and after a turn has the same number (number.same).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_sorted.bend as S
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Wasm/Link/proofs/num_labels.bend as L
import ../../../Compiler/Wasm/Link/proofs/label_laws.bend as Ll
import ./laws.bend as La
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/kit.bend as K

def Name() -> Data:
  List<&2, Word(8n)>


# The first label with some bits
# ------------------------------

# the names after a smaller one do not have it
def lows.miss(us: L.Uses(), +j: Name(), +n: Nat, h: S.All(Lk.Use, us, y => {Lk.Use.cmp(Lk.Use{j, n}, y) == LT{} : Cmp})) -> K.No(L.Mem(Lk.Uses.names(us), j)):
  match us:
    case Nil{}:
      {==}
    case Con{Lk.Use{+k, _}, +rest}:
      (a, b) = h
      %Equal.sym(Cmp, Lk.Name.cmp(j, k), LT{}, a) : K.No(Bool.or(Cmp.is_eq(_), L.Mem(Lk.Uses.names(rest), j)))
      lows.miss(rest, j, n, b)

# a label in use is the first one with its bits, or it is in the rest
def first.is(+os: L.Ops(), +k: Name(), +x: Lk.Use, e: {L.Look(L.at.Run(os, k), k) == Some{x} : Maybe<&2, Lk.Use>}) -> {Lk.Uses.is_first(L.at.Run(os, k), k) == Bool.not(L.Late(L.Run(os), k)) : Bool}:
  +t2 = L.at.Run(os, k)
  -t1 = L.Mem(Lk.Uses.rest(t2), k)
  By.bool.of(Lk.Uses.is_first(t2, k), b => {b == Bool.not(t1) : Bool}, eb => (%Equal.sym(Bool, t1, False{}, {\{Nil: h2 => e2 => {==}; \{Con: \{Lk.Use: +j => +n => +rest => \{Tuple: lo => ir => e2 => (%Np.name.eq(j, k, e2) : K.No(L.Mem(Lk.Uses.names(rest), _)); lows.miss(rest, j, n, S.lows(~Lk.Use, ~Lk.Use.cmp, ~L.use.trans, rest, Lk.Use{j, n}, lo, ir))); \{}}; \{}}; \{}}} : @us2: L.Uses() -> @h2: L.Is(us2) -> @e2: K.Yes(Lk.Uses.is_first(us2, k)) -> K.No(L.Mem(Lk.Uses.rest(us2), k))}(t2, L.at.is(os, L.Cell(k)), eb)) : {True{} == Bool.not(_) : Bool}; {==}), eb => (%Equal.sym(Bool, t1, True{}, Ll.look.rest(t2, k, x, e, eb)) : {False{} == Bool.not(_) : Bool}; {==}))

# the others say which labels are in the rest
def late.is(+os: L.Ops(), +k: Name()) -> {L.Late(L.Run(os), k) == Maybe.is_some(&2, Name(), L.Find(Lk.Labels.others(L.Run(os)), k)) : Bool}:
  +t1 = L.Late(L.Run(os), k)
  %Equal.sym(Maybe<&2, Name()>, L.Find(Lk.Labels.others(L.Run(os)), k), L.Also(t1, k, None{}), L.others.find(os, k)) : {t1 == Maybe.is_some(&2, Name(), _) : Bool}
  Equal.sym(Bool, Maybe.is_some(&2, Name(), L.Also(t1, k, None{})), t1, By.bool(t1, b => {Maybe.is_some(&2, Name(), L.Also(b, k, None{})) == b : Bool}, {==}, {==}))

# k is in use after the operations os
def Used(+os: L.Ops(), +k: Name()) -> Data:
  Sigma<&2, &2, Lk.Use, x => {L.Look(L.at.Run(os, k), k) == Some{x} : Maybe<&2, Lk.Use>}>

# with other bits it is not the first one
def fit.first(us: L.Uses(), +c: U32, +k: Name(), h: L.Fit(c, us), +n: K.No(U32.is_eq(L.Cell(k), c))) -> K.No(Lk.Uses.is_first(us, k)):
  match us:
    case Nil{}:
      {==}
    case Con{Lk.Use{+j, _}, _}:
      (a, _) = h
      E.not.by(Sd.Name.is_eq(j, k), q => (%Q.eq.same(c) : K.No(_); (%a : K.No(U32.is_eq(_, c)); (%Equal.sym(Name(), j, k, Np.name.eq(j, k, q)) : K.No(U32.is_eq(L.Cell(_), c)); n) : K.No(U32.is_eq(L.Cell(j), c))) : K.No(U32.is_eq(c, c))))

# the number of a label rests on two things
def Number(b: Bool, +c: U32, +os: L.Names(), +k: Name()) -> U32:
  Sd.U32.or_else(b, U32.or(4194304, c), u => Lk.Label.index(os, k, 0))

def number.is(+h: U32, +k: Name(), +ls: Lk.Labels) -> {Lk.Label.number(h, k, ls) == Number(Lk.Uses.is_first(Lk.Labels.at(ls, Lk.Label.cell(h)), k), Lk.Label.cell(h), Lk.Labels.others(ls), k) : U32}:
  {==}

# FACT: a label in use before and after has the same number, whatever hash h a table has for it
def number.same(+x: L.Ops(), +y: L.Ops(), +h: U32, +k: Name(), +e: {Lk.Labels.others(L.Run(x)) == Lk.Labels.others(L.Run(y)) : L.Names()}, ux: Used(x, k), uy: Used(y, k)) -> {Lk.Label.number(h, k, L.Run(x)) == Lk.Label.number(h, k, L.Run(y)) : U32}:
  -t7 = L.Late(L.Run(y), k)
  -t6 = Lk.Labels.others(L.Run(x))
  -t5 = Lk.Label.number(h, k, L.Run(y))
  -t4 = Lk.Labels.others(L.Run(y))
  -t3 = Lk.Uses.is_first(L.at.Run(y, k), k)
  +c = Lk.Label.cell(h)
  -t2 = Lk.Uses.is_first(Lk.Labels.at(L.Run(y), c), k)
  -t1 = Lk.Uses.is_first(Lk.Labels.at(L.Run(x), c), k)
  Equal.trans(U32, Lk.Label.number(h, k, L.Run(x)), Number(t1, c, t6, k), t5, number.is(h, k, L.Run(x)),
    (%Equal.sym(L.Names(), t6, t4, e) : {Number(t1, c, _, k) == t5 : U32};
     %Equal.sym(Bool, t1, t2, By.bool.of(U32.is_eq(L.Cell(k), c), b => {t1 == t2 : Bool}, +eb => (%Q.eq.of(L.Cell(k), c, eb) : {Lk.Uses.is_first(Lk.Labels.at(L.Run(x), _), k) == Lk.Uses.is_first(Lk.Labels.at(L.Run(y), _), k) : Bool}; {\{Tuple: x2 => ea => \{Tuple: y2 => eb2 => Equal.trans(Bool, Lk.Uses.is_first(L.at.Run(x, k), k), Bool.not(L.Late(L.Run(x), k)), t3, first.is(x, k, x2, ea), (%Equal.sym(Bool, L.Late(L.Run(x), k), t7, Equal.trans(Bool, L.Late(L.Run(x), k), Maybe.is_some(&2, Name(), L.Find(t6, k)), t7, late.is(x, k), (%Equal.sym(L.Names(), t6, t4, e) : {Maybe.is_some(&2, Name(), L.Find(_, k)) == t7 : Bool}; Equal.sym(Bool, t7, Maybe.is_some(&2, Name(), L.Find(t4, k)), late.is(y, k))))) : {Bool.not(_) == t3 : Bool}; Equal.sym(Bool, t3, Bool.not(t7), first.is(y, k, y2, eb2)))); \{}}; \{}} : @ua2: Used(x, k) -> @ub2: Used(y, k) -> {Lk.Uses.is_first(L.at.Run(x, k), k) == t3 : Bool}}(ux, uy)), +eb => (%Equal.sym(Bool, t2, False{}, fit.first(Lk.Labels.at(L.Run(y), c), c, k, L.at.fit(y, c), eb)) : {t1 == _ : Bool}; fit.first(Lk.Labels.at(L.Run(x), c), c, k, L.at.fit(x, c), eb)))) : {Number(_, c, t4, k) == t5 : U32};
     Equal.sym(U32, t5, Number(t2, c, t4, k), number.is(h, k, L.Run(y)))))
