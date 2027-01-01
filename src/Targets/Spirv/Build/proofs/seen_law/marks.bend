# The function of a block has no mark
# ===================================
#
# LEMMA block.no: the scan and the slide are functions of the runtime, and no block of a program for lanes has their names

import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Compiler/Select/proofs/find.bend as F
import ../lane_funs.bend as La
import ../lane_named.bend as Nm

def Has(m: Maybe<&2, Fl.Block>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def low.two(a: Bool, b: Bool, +u: Nat, +e: {Nat.is_eq(u, 11n) == a : Bool}, +g: {Nat.is_eq(u, 12n) == b : Bool}, +l: {La.is_low(Nt.Fn.rt{u}) == True{} : Bool}) -> {Bool.or(a, b) == False{} : Bool}:
  match a b:
    case True{} _:
      K.ff({Bool.or(True{}, b) == False{} : Bool}, (%K.eq.nat(u, 11n, e) : {La.is_low(Nt.Fn.rt{_}) == True{} : Bool}; l))
    case False{} True{}:
      K.ff({Bool.or(False{}, True{}) == False{} : Bool}, (%K.eq.nat(u, 12n, g) : {La.is_low(Nt.Fn.rt{_}) == True{} : Bool}; l))
    case False{} False{}:
      {==}

def rt.two(a: Bool, b: Bool, +u: Nat, +e: {Nat.is_eq(u, 11n) == a : Bool}, +g: {Nat.is_eq(u, 12n) == b : Bool}, +l: {Has(Fl.Block.find(F.Prog.rt(), Nt.Fn.rt{u})) == True{} : Bool}) -> {Bool.or(a, b) == False{} : Bool}:
  match a b:
    case True{} _:
      K.ff({Bool.or(True{}, b) == False{} : Bool}, (%K.eq.nat(u, 11n, e) : {Has(Fl.Block.find(F.Prog.rt(), Nt.Fn.rt{_})) == True{} : Bool}; l))
    case False{} True{}:
      K.ff({Bool.or(False{}, True{}) == False{} : Bool}, (%K.eq.nat(u, 12n, g) : {Has(Fl.Block.find(F.Prog.rt(), Nt.Fn.rt{_})) == True{} : Bool}; l))
    case False{} False{}:
      {==}

def low.no(f: Nt.Fn, l: {La.is_low(f) == True{} : Bool}) -> {Ck.Is.bulk(f) == False{} : Bool}:
  match f l:
    case Nt.Fn.def{_, _, _} _:
      {==}
    case Nt.Fn.rt{+u} +l:
      low.two(Nat.is_eq(u, 11n), Nat.is_eq(u, 12n), u, {==}, {==}, l)

def rt.no(f: Nt.Fn, l: {Has(Fl.Block.find(F.Prog.rt(), f)) == True{} : Bool}) -> {Ck.Is.bulk(f) == False{} : Bool}:
  match f l:
    case Nt.Fn.def{_, _, _} _:
      {==}
    case Nt.Fn.rt{+u} +l:
      rt.two(Nat.is_eq(u, 11n), Nat.is_eq(u, 12n), u, {==}, {==}, l)

def found.if(m: Maybe<&2, Fl.Block>, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +named: Nm.Named(st, ps), +few: La.Few(st), +f: Nt.Fn, +x: Fl.Block, +e: {Fl.Block.find(F.Prog.rt(), f) == m : Maybe<&2, Fl.Block>}, +g: {Maybe.or(&2, Fl.Block, m, Fl.Block.find(F.Prog.own(st, ps), f)) == Some{x} : Maybe<&2, Fl.Block>}) ->
  {Ck.Is.bulk(f) == False{} : Bool}:
  match m:
    case Some{+b}:
      rt.no(f, (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(F.Prog.rt(), f), Some{b}, e) : {Has(_) == True{} : Bool}; {==}))
    case None{}:
      low.no(f, Nm.low.found(st, ps, named, few, f, x, g))

# LEMMA
def block.no(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +named: Nm.Named(st, ps), +few: La.Few(st), +f: Nt.Fn, +x: Fl.Block, +g: {Fl.Block.find(La.Blocks(st, ps), f) == Some{x} : Maybe<&2, Fl.Block>}) -> {Ck.Is.bulk(f) == False{} : Bool}:
  found.if(Fl.Block.find(F.Prog.rt(), f), st, ps, named, few, f, x, {==},
    (%F.block.app(F.Prog.rt(), F.Prog.own(st, ps), f) : {_ == Some{x} : Maybe<&2, Fl.Block>};
     %F.prog.blocks(st, ps) : {Fl.Block.find(_, f) == Some{x} : Maybe<&2, Fl.Block>}; g))
