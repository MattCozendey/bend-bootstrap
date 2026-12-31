# A run in words from a place on
# ==============================
#
# The runs of ../../Native/proofs/checked.bend with the rule that no word before 4n+own9 is loaded, stored or made. A collection of a lane is such a run, from the list of watched frames on (../../../Targets/Spirv/Build/proofs/seen_col).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/checked.bend as Ck
import ../../Native/proofs/checked_same.bend as Cs
import ../../Native/proofs/leg.bend as Lg
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_locals.bend as Ll
import ./own_heap.bend as Ow
import ../../Native/proofs/view.bend as Nv
import ../../Select/impl.bend as Sl

def Words() -> Data:
  List<&2, Nt.Wd>

def Lo(+own9: Nat) -> Nat:
  4n+own9

def rule(+own9: Nat) -> Ck.Rule:
  Ck.Rule{Lo(own9), Nil{}, Nil{}, Nil{}, None{}}

def State.next(+s: Nt.State) -> Nat:
  Ck.State.next(s)

# The runs of the rule
# --------------------

def State.exp(+own9: Nat, s: Nt.State, e: Nt.Exp, ls: Words()) -> Maybe<&2, Nt.Wd>:
  Ck.State.exp(rule(own9), s, e, ls)

def State.exps(+own9: Nat, s: Nt.State, es: List<&2, Nt.Exp>, ls: Words()) -> Maybe<&2, Words()>:
  Ck.State.exps(rule(own9), s, es, ls)

def State.test(+own9: Nat, +s: Nt.State, o: Nt.Test, x: Nt.Exp, y: Nt.Exp, +ls: Words()) -> Maybe<&2, Bool>:
  Ck.State.test(rule(own9), s, o, x, y, ls)

def Exp.run(+own9: Nat, e: Nt.Exp, +ls: Words(), +m: Words(), +gs: Words(), +pages: Nat) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.run(rule(own9), e, ls, m, gs, pages)

def Exp.runs(+own9: Nat, es: List<&2, Nt.Exp>, +ls: Words(), +m: Words(), +gs: Words(), +pages: Nat) -> Maybe<&2, Words()>:
  Ck.Exp.runs(rule(own9), es, ls, m, gs, pages)

def Exp.load.run(+own9: Nat, m: Words(), pages: Nat, w: Maybe<&2, Nt.Wd>, i: Nat) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.load.run(rule(own9), m, pages, w, i)

def Exp.field.run(+own9: Nat, m: Words(), pages: Nat, k: List<&2, Word(8n)>, w: Maybe<&2, Nt.Wd>, +i: Nat) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.field.run(rule(own9), m, pages, k, w, i)

def Exp.field.if(+own9: Nat, ok: Bool, m: Words(), pages: Nat, w: Nt.Wd, i: Nat) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.field.if(rule(own9), ok, m, pages, w, i)

def Exp.byte.run(+own9: Nat, m: Words(), pages: Nat, a: Maybe<&2, Nt.Wd>, x: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.byte.run(rule(own9), m, pages, a, x)

def Mem.load(+own9: Nat, +m: Words(), +pages: Nat, +w: Nt.Wd, +i: Nat) -> Maybe<&2, Nt.Wd>:
  Ck.Mem.load(rule(own9), m, pages, w, i)

def Mem.byte(+own9: Nat, m: Words(), pages: Nat, p: Nt.Place) -> Maybe<&2, Nt.Wd>:
  Ck.Mem.byte(rule(own9), m, pages, p)

def Ins.run(+own9: Nat, n: Nat, c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Ck.Ins.run(rule(own9), n, c, ls, s, fs)

def State.store(+own9: Nat, +s: Nt.State, +a: Nat, +w: Nt.Wd) -> Maybe<&2, Nt.State>:
  Ck.State.store(rule(own9), s, a, w)

def State.put(+own9: Nat, +s: Nt.State, p: Nt.Place, b: Word(8n)) -> Maybe<&2, Nt.State>:
  Ck.State.put(rule(own9), s, p, b)

def State.put.of(+own9: Nat, w: Maybe<&2, Nt.Wd>, +s: Nt.State, +a: Nat) -> Maybe<&2, Nt.State>:
  Ck.State.put.of(rule(own9), w, s, a)

def State.cell(+own9: Nat, +s: Nt.State, +t: Nt.Cell, +ws: Words()) -> Nt.Made:
  Ck.State.cell(rule(own9), s, t, ws)

# leg.bend, run
def Leg.run(+own9: Nat, n: Nat, c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Cs.Run(rule(own9), n, c, ls, s, fs)

# FACT: a run in the places of the lane that is not wrong is the run
def leg.same(+own9: Nat, +n: Nat, +c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Cs.Sub(Leg.run(own9, n, c, ls, s, fs), Lg.run(n, c, ls, s, fs)):
  Cs.leg(rule(own9), n, c, ls, s, fs)

# arr_row.bend, State.at
def State.at(+own9: Nat, s: Nt.State, +a: Nat) -> Maybe<&2, Nt.Wd>:
  match s:
    case Nt.State{+m, _, +pages, _, _}:
      Mem.load(own9, m, pages, Nt.Wd.adr{a}, 0n)

# The checks
# ----------

def and.two(a: Bool, +b: Bool, h: {a == True{} : Bool}, g: {b == True{} : Bool}) -> {(a && b) == True{} : Bool}:
  match a:
    case True{}:
      g
    case False{}:
      K.ff({(False{} && b) == True{} : Bool}, h)

def or.one(a: Bool, h: {a == True{} : Bool}) -> {(a || False{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

# a word from there on may be loaded, and stored
def may(+own9: Nat, +x: Nat, +h: Sp.Le(Lo(own9), x)) -> {Ck.Ok(rule(own9), x) == True{} : Bool}:
  or.one(Nat.is_le(Lo(own9), x) && True{}, and.two(Nat.is_le(Lo(own9), x), True{}, h, {==}))

def put(+own9: Nat, +x: Nat, +h: Sp.Le(Lo(own9), x)) -> {Ck.Put.ok(rule(own9), x) == True{} : Bool}:
  and.two(Nat.is_le(Lo(own9), x), True{}, h, {==})

def two(+own9: Nat, +x: Nat, +h: Sp.Le(Lo(own9), x)) -> Sp.Le(2n, x):
  K.le.trans(2n, Lo(own9), x, K.le.of_zero(2n+own9), h)

def four(+own9: Nat, +x: Nat, +h: Sp.Le(Lo(own9), x)) -> Sp.Le(4n, x):
  K.le.trans(4n, Lo(own9), x, K.le.of_zero(own9), h)

# LEMMAS: a load and a store there are those of ../../Native/impl.bend
def load.of(+own9: Nat, +m: Words(), +pages: Nat, +w: Nt.Wd, +i: Nat, +r: Maybe<&2, Nt.Wd>, +h: Sp.Le(Lo(own9), Ck.Adr(w, i)), e: {Nt.Mem.load(m, pages, w, i) == r : Maybe<&2, Nt.Wd>}) -> {Mem.load(own9, m, pages, w, i) == r : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Ck.Ok(rule(own9), Ck.Adr(w, i)), True{}, may(own9, Ck.Adr(w, i), h)) : {Bool.pick(Maybe<&2, Nt.Wd>, _, Nt.Mem.load(m, pages, w, i), None{}) == r : Maybe<&2, Nt.Wd>}
  e

def store.of(+own9: Nat, +s: Nt.State, +a: Nat, +w: Nt.Wd, +r: Maybe<&2, Nt.State>, +h: Sp.Le(Lo(own9), a), e: {Nt.State.store(s, a, w) == r : Maybe<&2, Nt.State>}) -> {State.store(own9, s, a, w) == r : Maybe<&2, Nt.State>}:
  %Equal.sym(Bool, Ck.Put.ok(rule(own9), a), True{}, put(own9, a, h)) : {Bool.pick(Maybe<&2, Nt.State>, _, Nt.State.store(s, a, w), None{}) == r : Maybe<&2, Nt.State>}
  e

# LEMMA: own_heap.bend, locs.run
def locs.run(+own9: Nat, +o: Ow.Own, vs: Words(), +i: Nat, +es: List<&2, Nt.Exp>, +vs2: Words(), +ls: Words(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, h: Ll.Gets(ls, i, vs), +e: {State.exps(own9, Ow.state(o, m, r, g), es, ls) == Some{vs2} : Maybe<&2, Words()>}) ->
  {State.exps(own9, Ow.state(o, m, r, g), Sl.Exp.locs(Nv.Wds.length(vs), i, es), ls) == Some{Ll.app(vs, vs2)} : Maybe<&2, Words()>}:
  match vs h:
    case Nil{} _:
      e
    case Con{+w, +rest} Tuple{a, t}:
      Ll.cons.to(Nt.Wds.get(ls, i), State.exps(own9, Ow.state(o, m, r, g), Sl.Exp.locs(Nv.Wds.length(rest), 1n+i, es), ls), w, Ll.app(rest, vs2), a, locs.run(own9, o, rest, 1n+i, es, vs2, ls, m, r, g, t, e))
