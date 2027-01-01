# The engine: a program has one module
# ====================================
#
# LAW one_module (laws.bend, A). After any turns a program has the module that its homes and its
# runtime have from nothing. The program from nothing is one turn after no turns (Single); so
# both are made by turns, and they are twins (one_facts, one_same). With 2^27 functions or more
# neither of them has a module.

import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_state.bend as Sa
import ../../../Targets/Wasm/Link/proofs/num_first.bend as Fi
import ../../../Targets/Wasm/Link/proofs/num_made.bend as Mk
import ../../../Targets/Wasm/Link/proofs/num_new.bend as Ne
import ../../../Shared/proofs/num.bend as N
import ./turns.bend as Tn
import ./laws.bend as Lw
import ./link_laws.bend as Li
import ./all_homes.bend as Ah
import ./one_facts.bend as Fa
import ./one_same.bend as Sm
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/backend.bend as Be
import ../../../Shared/proofs/nums.bend as Nu
import ../../../Targets/shared/proofs/turns.bend as Tu

# the homes g with the runtime rt, all at once
def Single(+g: G.Reg(Ob.Obj), +rt: Ob.Obj) -> Tn.Turn(Ob.Obj, Ob.Obj):
  Tu.Turn{rt, Nb.Parts.edits(g), Nm.Trie.empty{}, Nil{}}

def turn.is(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> {Tn.Turns.linked(Con{t, ts}) == Lk.Step.linked(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t))) : Lk.Linked}:
  {==}

def none.is() -> {Lk.Linked.empty() == Tn.Turns.linked(Nil{}) : Lk.Linked}:
  {==}

def first.is(+t: Tn.Turn(Ob.Obj, Ob.Obj), +g: G.Reg(Ob.Obj), +rt: Ob.Obj, +er: {rt == Tn.Turn.runtime(Ob.Obj, Ob.Obj, t) : Ob.Obj}, +ee: {Nb.Parts.edits(g) == Tn.Turn.edits(Ob.Obj, Ob.Obj, t) : List<&2, Be.Edit<Ob.Obj>>}) -> {Nb.Parts.linked(rt, g) == Tn.Turns.linked(Con{t, Nil{}}) : Lk.Linked}:
  Equal.trans(Lk.Linked, Nb.Parts.linked(rt, g), Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Nb.Parts.edits(g))), Tn.Turns.linked(Con{t, Nil{}}), Equal.sym(Lk.Linked, Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Nb.Parts.edits(g))), Nb.Parts.linked(rt, g), Mk.parts.same(rt, g)),
    (%Equal.sym(Lk.Linked, Tn.Turns.linked(Con{t, Nil{}}), Lk.Step.linked(Lk.Linked.step(Tn.Turns.linked(Nil{}), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t))), turn.is(t, Nil{})) : {Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Nb.Parts.edits(g))) == _ : Lk.Linked};
     (%none.is() : {Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Nb.Parts.edits(g))) == Lk.Step.linked(Lk.Linked.step(_, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t))) : Lk.Linked}; (%er : {Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Nb.Parts.edits(g))) == Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), _, Tn.Turn.edits(Ob.Obj, Ob.Obj, t))) : Lk.Linked}; (%ee : {Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Nb.Parts.edits(g))) == Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, _)) : Lk.Linked}; {==})))))

# FACT: the program from nothing is one turn
def alone.is(+g: G.Reg(Ob.Obj), +rt: Ob.Obj) -> {Nb.Parts.linked(rt, g) == Tn.Turns.linked(Con{Single(g, rt), Nil{}}) : Lk.Linked}:
  first.is(Single(g, rt), g, rt, {==}, {==})

def single.comes(+g: G.Reg(Ob.Obj), +rt: Ob.Obj, +new: {Nb.Parts.are_new(g, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}) -> Li.Comes(Single(g, rt), Nil{}):
  (Unit{}, Ne.fair(g, Ne.Rt(rt), {==}, new))

def single.homes(+g: G.Reg(Ob.Obj), +rt: Ob.Obj, +order: {Sa.Homes.of(g) == g : G.Reg(Ob.Obj)}) -> {g == Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{Single(g, rt), Nil{}}) : G.Reg(Ob.Obj)}:
  Equal.sym(G.Reg(Ob.Obj), Sa.Homes.of(g), g, order)

# how many functions it has
def alone.count(+g: G.Reg(Ob.Obj), +rt: Ob.Obj, +new: {Nb.Parts.are_new(g, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +order: {Sa.Homes.of(g) == g : G.Reg(Ob.Obj)}) -> {Lk.Linked.count(Nb.Parts.linked(rt, g)) == Sa.Count(g) : Nat}:
  +t = Single(g, rt)
  %Equal.sym(Lk.Linked, Nb.Parts.linked(rt, g), Tn.Turns.linked(Con{Single(g, rt), Nil{}}), alone.is(g, rt)) : {Lk.Linked.count(_) == Sa.Count(g) : Nat}
  Equal.trans(Nat, Lk.Linked.count(Tn.Turns.linked(Con{Single(g, rt), Nil{}})), Sa.Count(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{Single(g, rt), Nil{}})), Sa.Count(g), Li.the_turns_count(Single(g, rt), Nil{}, single.comes(g, rt, new)),
    Equal.cong(G.Reg(Ob.Obj), Nat, x => Sa.Count(x), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{Single(g, rt), Nil{}}), g, Equal.sym(G.Reg(Ob.Obj), g, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{Single(g, rt), Nil{}}), single.homes(g, rt, order))))

def alone.made(+g: G.Reg(Ob.Obj), +rt: Ob.Obj, +new: {Nb.Parts.are_new(g, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +order: {Sa.Homes.of(g) == g : G.Reg(Ob.Obj)}, few: Li.Few(Nb.Parts.linked(rt, g))) -> Fa.Made(Nb.Parts.linked(rt, g), g, rt):
  (Single(g, rt), (Nil{}, (alone.is(g, rt), (single.homes(g, rt, order), ({==}, (single.comes(g, rt, new), few))))))

# The modules
# -----------

def made.one(+l: Lk.Linked, +m: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, a: Fa.Made(l, g, rt), b: Fa.Made(m, g, rt)) -> {Lk.Linked.module(l) == Lk.Linked.module(m) : Maybe<&2, Lw.Bytes()>}:
  +q = {(g, (rt, (a, b))) : Fa.Twins(l, m)}
  Sm.one(l, m, q, Fa.twins.runtime(l, m, q), Fa.twins.count(l, m, q), Fa.twins.pages(l, m, q))

def fits.no(b: Bool, +l: Lk.Linked, +e: {N.fits(Nu.n27(), Lk.Linked.count(l)) == False{} : Bool}, eb: {Lk.Linked.fits(l) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, N.fits(Nu.n27(), Lk.Linked.count(l)), False{}, Equal.sym(Bool, N.fits(Nu.n27(), Lk.Linked.count(l)), True{}, Fi.fits.count(l, eb)), e)
    case False{}:
      {==}

# a program with too many functions has no module
def large(+l: Lk.Linked, +e: {N.fits(Nu.n27(), Lk.Linked.count(l)) == False{} : Bool}) -> {None{} == Lk.Linked.module(l) : Maybe<&2, Lw.Bytes()>}:
  %Equal.sym(Bool, Lk.Linked.fits(l), False{}, fits.no(Lk.Linked.fits(l), l, e, {==})) : {None{} == Lk.Linked.module.if(_, l) : Maybe<&2, Lw.Bytes()>}
  {==}

def count.is(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +co: Li.Comes(t, ts)) -> {Lk.Linked.count(Tn.Turns.linked(Con{t, ts})) == Lk.Linked.count(Nb.Parts.linked(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}))) : Nat}:
  Equal.trans(Nat, Lk.Linked.count(Tn.Turns.linked(Con{t, ts})), Sa.Count(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts})), Lk.Linked.count(Nb.Parts.linked(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}))), Li.the_turns_count(t, ts, co),
    Equal.sym(Nat, Lk.Linked.count(Nb.Parts.linked(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}))), Sa.Count(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts})), alone.count(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Li.the_turns_new(t, ts, co), Li.the_turns_homes(t, ts, co))))

def both(b: Bool, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +co: Li.Comes(t, ts), +eb: {N.fits(Nu.n27(), Lk.Linked.count(Tn.Turns.linked(Con{t, ts}))) == b : Bool}) -> {Lk.Linked.module(Tn.Turns.linked(Con{t, ts})) == Lk.Linked.module(Nb.Parts.linked(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}))) : Maybe<&2, Lw.Bytes()>}:
  match b:
    case True{}:
      made.one(Tn.Turns.linked(Con{t, ts}), Nb.Parts.linked(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts})), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), (t, (ts, ({==}, ({==}, ({==}, (co, eb)))))), alone.made(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Li.the_turns_new(t, ts, co), Li.the_turns_homes(t, ts, co), (%count.is(t, ts, co) : {N.fits(Nu.n27(), _) == True{} : Bool}; eb)))
    case False{}:
      %large(Tn.Turns.linked(Con{t, ts}), eb) : {_ == Lk.Linked.module(Nb.Parts.linked(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}))) : Maybe<&2, Lw.Bytes()>}
      large(Nb.Parts.linked(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts})), (%count.is(t, ts, co) : {N.fits(Nu.n27(), _) == False{} : Bool}; eb))

# LAW: after any turns the module is that of the homes and the runtime alone
def Li.one_module(t, ts, right, fair):
  both(N.fits(Nu.n27(), Lk.Linked.count(Tn.Turns.linked(Con{t, ts}))), t, ts, (right, fair), {==})
