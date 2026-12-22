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
import ../../../Compiler/Object/impl.bend as Ob
import ../../../Compiler/Link/impl.bend as Lk
import ../../../Compiler/Link/numbers.bend as Nb
import ../../../Compiler/Link/proofs/num_order.bend as O
import ../../../Compiler/Link/proofs/num_sorted.bend as S
import ../../../Compiler/Link/proofs/num_reg.bend as G
import ../../../Compiler/Link/proofs/num_edit.bend as E
import ../../../Compiler/Link/proofs/num_labels.bend as L
import ../../../Compiler/Link/proofs/num_first.bend as Fi
import ../../../Compiler/Link/proofs/label_laws.bend as Ll
import ../../../Compiler/shared/wasm/kit.bend as K
import ./turns.bend as Tn
import ./laws.bend as La
import ./all_labels.bend as Al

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

# the first one is not in the rest
def first.not(us: L.Uses(), +k: Name(), h: L.Is(us), e: T(Lk.Uses.is_first(us, k))) -> {L.Mem(Lk.Uses.rest(us), k) == False{} : Bool}:
  match us:
    case Nil{}:
      {==}
    case Con{Lk.Use{+j, +n}, +rest}:
      (lo, ir) = h
      %Np.name.eq(j, k, e) : {L.Mem(Lk.Uses.names(rest), _) == False{} : Bool}
      lows.miss(rest, j, n, S.lows(~Lk.Use, ~Lk.Use.cmp, ~L.use.trans, rest, Lk.Use{j, n}, lo, ir))

def first.if(b: Bool, +us: L.Uses(), +k: Name(), +x: Lk.Use, eb: {Lk.Uses.is_first(us, k) == b : Bool}, h: L.Is(us), e: {L.Look(us, k) == Some{x} : Maybe<&2, Lk.Use>}) -> {b == Bool.not(L.Mem(Lk.Uses.rest(us), k)) : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, L.Mem(Lk.Uses.rest(us), k), False{}, first.not(us, k, h, eb)) : {True{} == Bool.not(_) : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, L.Mem(Lk.Uses.rest(us), k), True{}, Ll.look.rest(us, k, x, e, eb)) : {False{} == Bool.not(_) : Bool}
      {==}

# a label in use is the first one with its bits, or it is in the rest
def first.is(+os: L.Ops(), +k: Name(), +x: Lk.Use, e: {L.Look(Lk.Labels.at(L.Run(os), L.Cell(k)), k) == Some{x} : Maybe<&2, Lk.Use>}) -> {Lk.Uses.is_first(Lk.Labels.at(L.Run(os), L.Cell(k)), k) == Bool.not(L.Late(L.Run(os), k)) : Bool}:
  first.if(Lk.Uses.is_first(Lk.Labels.at(L.Run(os), L.Cell(k)), k), Lk.Labels.at(L.Run(os), L.Cell(k)), k, x, {==}, L.at.is(os, L.Cell(k)), e)

def also.some(b: Bool, -k: Name()) -> {Maybe.is_some(&2, Name(), L.Also(b, k, None{})) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the others say which labels are in the rest
def late.is(+os: L.Ops(), +k: Name()) -> {L.Late(L.Run(os), k) == Maybe.is_some(&2, Name(), L.Find(Lk.Labels.others(L.Run(os)), k)) : Bool}:
  %Equal.sym(Maybe<&2, Name()>, L.Find(Lk.Labels.others(L.Run(os)), k), L.Also(L.Late(L.Run(os), k), k, None{}), L.others.find(os, k)) : {L.Late(L.Run(os), k) == Maybe.is_some(&2, Name(), _) : Bool}
  Equal.sym(Bool, Maybe.is_some(&2, Name(), L.Also(L.Late(L.Run(os), k), k, None{})), L.Late(L.Run(os), k), also.some(L.Late(L.Run(os), k), k))

def late.same(+a: L.Ops(), +b: L.Ops(), +k: Name(), +e: {Lk.Labels.others(L.Run(a)) == Lk.Labels.others(L.Run(b)) : L.Names()}) -> {L.Late(L.Run(a), k) == L.Late(L.Run(b), k) : Bool}:
  Equal.trans(Bool, L.Late(L.Run(a), k), Maybe.is_some(&2, Name(), L.Find(Lk.Labels.others(L.Run(a)), k)), L.Late(L.Run(b), k), late.is(a, k),
    (%Equal.sym(L.Names(), Lk.Labels.others(L.Run(a)), Lk.Labels.others(L.Run(b)), e) : {Maybe.is_some(&2, Name(), L.Find(_, k)) == L.Late(L.Run(b), k) : Bool};
     Equal.sym(Bool, L.Late(L.Run(b), k), Maybe.is_some(&2, Name(), L.Find(Lk.Labels.others(L.Run(b)), k)), late.is(b, k))))

# k is in use after the operations os
def Used(+os: L.Ops(), +k: Name()) -> Data:
  Sigma<&2, &2, Lk.Use, x => {L.Look(Lk.Labels.at(L.Run(os), L.Cell(k)), k) == Some{x} : Maybe<&2, Lk.Use>}>

# with its own bits
def first.near(+a: L.Ops(), +b: L.Ops(), +k: Name(), +e: {Lk.Labels.others(L.Run(a)) == Lk.Labels.others(L.Run(b)) : L.Names()}, ua: Used(a, k), ub: Used(b, k)) ->
  {Lk.Uses.is_first(Lk.Labels.at(L.Run(a), L.Cell(k)), k) == Lk.Uses.is_first(Lk.Labels.at(L.Run(b), L.Cell(k)), k) : Bool}:
  (+x, ea) = ua
  (+y, eb) = ub
  Equal.trans(Bool, Lk.Uses.is_first(Lk.Labels.at(L.Run(a), L.Cell(k)), k), Bool.not(L.Late(L.Run(a), k)), Lk.Uses.is_first(Lk.Labels.at(L.Run(b), L.Cell(k)), k), first.is(a, k, x, ea),
    (%Equal.sym(Bool, L.Late(L.Run(a), k), L.Late(L.Run(b), k), late.same(a, b, k, e)) : {Bool.not(_) == Lk.Uses.is_first(Lk.Labels.at(L.Run(b), L.Cell(k)), k) : Bool};
     Equal.sym(Bool, Lk.Uses.is_first(Lk.Labels.at(L.Run(b), L.Cell(k)), k), Bool.not(L.Late(L.Run(b), k)), first.is(b, k, y, eb))))

# with other bits it is not the first one
def fit.first(us: L.Uses(), +c: U32, +k: Name(), h: L.Fit(c, us), +n: {U32.is_eq(L.Cell(k), c) == False{} : Bool}) -> {Lk.Uses.is_first(us, k) == False{} : Bool}:
  match us:
    case Nil{}:
      {==}
    case Con{Lk.Use{+j, _}, _}:
      (a, _) = h
      E.not.by(Sd.Name.is_eq(j, k), q => (%Np.u32.refl(c) : {_ == False{} : Bool}; (%a : {U32.is_eq(_, c) == False{} : Bool}; (%Equal.sym(Name(), j, k, Np.name.eq(j, k, q)) : {U32.is_eq(L.Cell(_), c) == False{} : Bool}; n) : {U32.is_eq(L.Cell(j), c) == False{} : Bool}) : {U32.is_eq(c, c) == False{} : Bool}))

# with any bits c
def first.any(b: Bool, +x: L.Ops(), +y: L.Ops(), +c: U32, +k: Name(), +eb: {U32.is_eq(L.Cell(k), c) == b : Bool}, +e: {Lk.Labels.others(L.Run(x)) == Lk.Labels.others(L.Run(y)) : L.Names()}, ux: Used(x, k), uy: Used(y, k)) ->
  {Lk.Uses.is_first(Lk.Labels.at(L.Run(x), c), k) == Lk.Uses.is_first(Lk.Labels.at(L.Run(y), c), k) : Bool}:
  match b:
    case True{}:
      %L.u32.is(L.Cell(k), c, eb) : {Lk.Uses.is_first(Lk.Labels.at(L.Run(x), _), k) == Lk.Uses.is_first(Lk.Labels.at(L.Run(y), _), k) : Bool}
      first.near(x, y, k, e, ux, uy)
    case False{}:
      Equal.trans(Bool, Lk.Uses.is_first(Lk.Labels.at(L.Run(x), c), k), False{}, Lk.Uses.is_first(Lk.Labels.at(L.Run(y), c), k), fit.first(Lk.Labels.at(L.Run(x), c), c, k, L.at.fit(x, c), eb),
        Equal.sym(Bool, Lk.Uses.is_first(Lk.Labels.at(L.Run(y), c), k), False{}, fit.first(Lk.Labels.at(L.Run(y), c), c, k, L.at.fit(y, c), eb)))

# the number of a label rests on two things
def Number(b: Bool, +c: U32, +os: L.Names(), +k: Name()) -> U32:
  Lk.Label.index.if(b, U32.or(33554432, c), u => Lk.Label.index(os, k, 64))

def number.is(+h: U32, +k: Name(), +ls: Lk.Labels) -> {Lk.Label.number(h, k, ls) == Number(Lk.Uses.is_first(Lk.Labels.at(ls, Lk.Label.cell(h)), k), Lk.Label.cell(h), Lk.Labels.others(ls), k) : U32}:
  {==}

# FACT: a label in use before and after has the same number, whatever hash h a table has for it
def number.same(+x: L.Ops(), +y: L.Ops(), +h: U32, +k: Name(), +e: {Lk.Labels.others(L.Run(x)) == Lk.Labels.others(L.Run(y)) : L.Names()}, ux: Used(x, k), uy: Used(y, k)) -> {Lk.Label.number(h, k, L.Run(x)) == Lk.Label.number(h, k, L.Run(y)) : U32}:
  +c = Lk.Label.cell(h)
  Equal.trans(U32, Lk.Label.number(h, k, L.Run(x)), Number(Lk.Uses.is_first(Lk.Labels.at(L.Run(x), c), k), c, Lk.Labels.others(L.Run(x)), k), Lk.Label.number(h, k, L.Run(y)), number.is(h, k, L.Run(x)),
    (%Equal.sym(L.Names(), Lk.Labels.others(L.Run(x)), Lk.Labels.others(L.Run(y)), e) : {Number(Lk.Uses.is_first(Lk.Labels.at(L.Run(x), c), k), c, _, k) == Lk.Label.number(h, k, L.Run(y)) : U32};
     %Equal.sym(Bool, Lk.Uses.is_first(Lk.Labels.at(L.Run(x), c), k), Lk.Uses.is_first(Lk.Labels.at(L.Run(y), c), k), first.any(U32.is_eq(L.Cell(k), c), x, y, c, k, {==}, e, ux, uy)) : {Number(_, c, Lk.Labels.others(L.Run(y)), k) == Lk.Label.number(h, k, L.Run(y)) : U32};
     Equal.sym(U32, Lk.Label.number(h, k, L.Run(y)), Number(Lk.Uses.is_first(Lk.Labels.at(L.Run(y), c), k), c, Lk.Labels.others(L.Run(y)), k), number.is(h, k, L.Run(y)))))
