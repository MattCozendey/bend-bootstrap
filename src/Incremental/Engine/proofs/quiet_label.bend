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

def Name() -> Data:
  List<&2, Word(8n)>

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# The first label with some bits
# ------------------------------

# the names after a smaller one do not have it
def lows.miss(us: L.Uses(), +j: Name(), +n: Nat, h: S.All(Lk.Use, us, y => {Lk.Use.cmp(Lk.Use{j, n}, y) == LT{} : Cmp})) -> {L.Mem(Lk.Uses.names(us), j) == False{} : Bool}:
  match us:
    case Nil{}:
      {==}
    case Con{Lk.Use{+k, _}, +rest}:
      (a, b) = h
      %Equal.sym(Cmp, Lk.Name.cmp(j, k), LT{}, a) : {Bool.or(Cmp.is_eq(_), L.Mem(Lk.Uses.names(rest), j)) == False{} : Bool}
      lows.miss(rest, j, n, b)

# a label in use is the first one with its bits, or it is in the rest
def first.is(+os: L.Ops(), +k: Name(), +x: Lk.Use, e: {L.Look(Lk.Labels.at(L.Run(os), L.Cell(k)), k) == Some{x} : Maybe<&2, Lk.Use>}) -> {Lk.Uses.is_first(Lk.Labels.at(L.Run(os), L.Cell(k)), k) == Bool.not(L.Late(L.Run(os), k)) : Bool}:
  By.bool.of(Lk.Uses.is_first(Lk.Labels.at(L.Run(os), L.Cell(k)), k), b => {b == Bool.not(L.Mem(Lk.Uses.rest(Lk.Labels.at(L.Run(os), L.Cell(k))), k)) : Bool}, eb => (%Equal.sym(Bool, L.Mem(Lk.Uses.rest(Lk.Labels.at(L.Run(os), L.Cell(k))), k), False{}, {\{Nil: h2 => e2 => {==}; \{Con: \{Lk.Use: +j => +n => +rest => \{Tuple: lo => ir => e2 => (%Np.name.eq(j, k, e2) : {L.Mem(Lk.Uses.names(rest), _) == False{} : Bool}; lows.miss(rest, j, n, S.lows(~Lk.Use, ~Lk.Use.cmp, ~L.use.trans, rest, Lk.Use{j, n}, lo, ir))); \{}}; \{}}; \{}}} : @us2: L.Uses() -> @h2: L.Is(us2) -> @e2: T(Lk.Uses.is_first(us2, k)) -> {L.Mem(Lk.Uses.rest(us2), k) == False{} : Bool}}(Lk.Labels.at(L.Run(os), L.Cell(k)), L.at.is(os, L.Cell(k)), eb)) : {True{} == Bool.not(_) : Bool}; {==}), eb => (%Equal.sym(Bool, L.Mem(Lk.Uses.rest(Lk.Labels.at(L.Run(os), L.Cell(k))), k), True{}, Ll.look.rest(Lk.Labels.at(L.Run(os), L.Cell(k)), k, x, e, eb)) : {False{} == Bool.not(_) : Bool}; {==}))

# the others say which labels are in the rest
def late.is(+os: L.Ops(), +k: Name()) -> {L.Late(L.Run(os), k) == Maybe.is_some(&2, Name(), L.Find(Lk.Labels.others(L.Run(os)), k)) : Bool}:
  %Equal.sym(Maybe<&2, Name()>, L.Find(Lk.Labels.others(L.Run(os)), k), L.Also(L.Late(L.Run(os), k), k, None{}), L.others.find(os, k)) : {L.Late(L.Run(os), k) == Maybe.is_some(&2, Name(), _) : Bool}
  Equal.sym(Bool, Maybe.is_some(&2, Name(), L.Also(L.Late(L.Run(os), k), k, None{})), L.Late(L.Run(os), k), By.bool(L.Late(L.Run(os), k), b => {Maybe.is_some(&2, Name(), L.Also(b, k, None{})) == b : Bool}, {==}, {==}))

# k is in use after the operations os
def Used(+os: L.Ops(), +k: Name()) -> Data:
  Sigma<&2, &2, Lk.Use, x => {L.Look(Lk.Labels.at(L.Run(os), L.Cell(k)), k) == Some{x} : Maybe<&2, Lk.Use>}>

# with other bits it is not the first one
def fit.first(us: L.Uses(), +c: U32, +k: Name(), h: L.Fit(c, us), +n: {U32.is_eq(L.Cell(k), c) == False{} : Bool}) -> {Lk.Uses.is_first(us, k) == False{} : Bool}:
  match us:
    case Nil{}:
      {==}
    case Con{Lk.Use{+j, _}, _}:
      (a, _) = h
      E.not.by(Sd.Name.is_eq(j, k), q => (%Np.u32.refl(c) : {_ == False{} : Bool}; (%a : {U32.is_eq(_, c) == False{} : Bool}; (%Equal.sym(Name(), j, k, Np.name.eq(j, k, q)) : {U32.is_eq(L.Cell(_), c) == False{} : Bool}; n) : {U32.is_eq(L.Cell(j), c) == False{} : Bool}) : {U32.is_eq(c, c) == False{} : Bool}))

# the number of a label rests on two things
def Number(b: Bool, +c: U32, +os: L.Names(), +k: Name()) -> U32:
  Lk.Label.index.if(b, U32.or(4194304, c), u => Lk.Label.index(os, k, 0))

def number.is(+h: U32, +k: Name(), +ls: Lk.Labels) -> {Lk.Label.number(h, k, ls) == Number(Lk.Uses.is_first(Lk.Labels.at(ls, Lk.Label.cell(h)), k), Lk.Label.cell(h), Lk.Labels.others(ls), k) : U32}:
  {==}

# FACT: a label in use before and after has the same number, whatever hash h a table has for it
def number.same(+x: L.Ops(), +y: L.Ops(), +h: U32, +k: Name(), +e: {Lk.Labels.others(L.Run(x)) == Lk.Labels.others(L.Run(y)) : L.Names()}, ux: Used(x, k), uy: Used(y, k)) -> {Lk.Label.number(h, k, L.Run(x)) == Lk.Label.number(h, k, L.Run(y)) : U32}:
  +c = Lk.Label.cell(h)
  Equal.trans(U32, Lk.Label.number(h, k, L.Run(x)), Number(Lk.Uses.is_first(Lk.Labels.at(L.Run(x), c), k), c, Lk.Labels.others(L.Run(x)), k), Lk.Label.number(h, k, L.Run(y)), number.is(h, k, L.Run(x)),
    (%Equal.sym(L.Names(), Lk.Labels.others(L.Run(x)), Lk.Labels.others(L.Run(y)), e) : {Number(Lk.Uses.is_first(Lk.Labels.at(L.Run(x), c), k), c, _, k) == Lk.Label.number(h, k, L.Run(y)) : U32};
     %Equal.sym(Bool, Lk.Uses.is_first(Lk.Labels.at(L.Run(x), c), k), Lk.Uses.is_first(Lk.Labels.at(L.Run(y), c), k), By.bool.of(U32.is_eq(L.Cell(k), c), b => {Lk.Uses.is_first(Lk.Labels.at(L.Run(x), c), k) == Lk.Uses.is_first(Lk.Labels.at(L.Run(y), c), k) : Bool}, +eb => (%L.u32.is(L.Cell(k), c, eb) : {Lk.Uses.is_first(Lk.Labels.at(L.Run(x), _), k) == Lk.Uses.is_first(Lk.Labels.at(L.Run(y), _), k) : Bool}; {\{Tuple: +x2 => ea => \{Tuple: +y2 => eb2 => Equal.trans(Bool, Lk.Uses.is_first(Lk.Labels.at(L.Run(x), L.Cell(k)), k), Bool.not(L.Late(L.Run(x), k)), Lk.Uses.is_first(Lk.Labels.at(L.Run(y), L.Cell(k)), k), first.is(x, k, x2, ea), (%Equal.sym(Bool, L.Late(L.Run(x), k), L.Late(L.Run(y), k), Equal.trans(Bool, L.Late(L.Run(x), k), Maybe.is_some(&2, Name(), L.Find(Lk.Labels.others(L.Run(x)), k)), L.Late(L.Run(y), k), late.is(x, k), (%Equal.sym(L.Names(), Lk.Labels.others(L.Run(x)), Lk.Labels.others(L.Run(y)), e) : {Maybe.is_some(&2, Name(), L.Find(_, k)) == L.Late(L.Run(y), k) : Bool}; Equal.sym(Bool, L.Late(L.Run(y), k), Maybe.is_some(&2, Name(), L.Find(Lk.Labels.others(L.Run(y)), k)), late.is(y, k))))) : {Bool.not(_) == Lk.Uses.is_first(Lk.Labels.at(L.Run(y), L.Cell(k)), k) : Bool}; Equal.sym(Bool, Lk.Uses.is_first(Lk.Labels.at(L.Run(y), L.Cell(k)), k), Bool.not(L.Late(L.Run(y), k)), first.is(y, k, y2, eb2)))); \{}}; \{}} : @ua2: Used(x, k) -> @ub2: Used(y, k) -> {Lk.Uses.is_first(Lk.Labels.at(L.Run(x), L.Cell(k)), k) == Lk.Uses.is_first(Lk.Labels.at(L.Run(y), L.Cell(k)), k) : Bool}}(ux, uy)), +eb => Equal.trans(Bool, Lk.Uses.is_first(Lk.Labels.at(L.Run(x), c), k), False{}, Lk.Uses.is_first(Lk.Labels.at(L.Run(y), c), k), fit.first(Lk.Labels.at(L.Run(x), c), c, k, L.at.fit(x, c), eb), Equal.sym(Bool, Lk.Uses.is_first(Lk.Labels.at(L.Run(y), c), k), False{}, fit.first(Lk.Labels.at(L.Run(y), c), c, k, L.at.fit(y, c), eb))))) : {Number(_, c, Lk.Labels.others(L.Run(y)), k) == Lk.Label.number(h, k, L.Run(y)) : U32};
     Equal.sym(U32, Lk.Label.number(h, k, L.Run(y)), Number(Lk.Uses.is_first(Lk.Labels.at(L.Run(y), c), k), c, Lk.Labels.others(L.Run(y)), k), number.is(h, k, L.Run(y)))))
