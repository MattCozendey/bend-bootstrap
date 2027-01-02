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
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_state.bend as Sa
import ../../../Compiler/Wasm/Link/proofs/num_first.bend as Fi
import ../../../Compiler/Wasm/Link/proofs/num_made.bend as Mk
import ../../../Compiler/Wasm/Link/proofs/num_new.bend as Ne
import ../../../Shared/proofs/num.bend as N
import ./turns.bend as Tn
import ./laws.bend as Lw
import ./all_homes.bend as Ah
import ./one_facts.bend as Fa
import ./one_same.bend as Sm
import ../../../Shared/proofs/split.bend as By
import ../../../Compiler/Wasm/Link/proofs/terms.bend as Te

# the homes g with the runtime rt, all at once
def Single(+g: G.Reg(), +rt: Ob.Obj) -> Tn.Turn:
  Tn.Turn{rt, Nb.Parts.edits(g), Nm.Trie.empty{}, Nil{}}

# FACT: the program from nothing is one turn
def alone.is(+g: G.Reg(), +rt: Ob.Obj) -> {Nb.Parts.linked(rt, g) == Tn.Turns.linked(Con{Single(g, rt), Nil{}}) : Lk.Linked}:
  -t5 = Tn.Turns.linked(Con{Single(g, rt), Nil{}})
  -t4 = Lk.Linked.empty()
  -t3 = Tn.Turn.runtime(Single(g, rt))
  -t2 = Tn.Turn.edits(Single(g, rt))
  -t1 = Lk.Step.linked(Lk.Linked.step(t4, rt, Nb.Parts.edits(g)))
  %Mk.parts.same(rt, g) : {_ == t5 : Lk.Linked}
  (%Equal.sym(Lk.Linked, t5, Lk.Step.linked(Lk.Linked.step(Tn.Turns.linked(Nil{}), t3, t2)), {==}) : {t1 == _ : Lk.Linked}; (%{{==} : {t4 == Tn.Turns.linked(Nil{}) : Lk.Linked}} : {t1 == Lk.Step.linked(Lk.Linked.step(_, t3, t2)) : Lk.Linked}; (%{{==} : {rt == t3 : Ob.Obj}} : {t1 == Lk.Step.linked(Lk.Linked.step(t4, _, t2)) : Lk.Linked}; (%{{==} : {Nb.Parts.edits(g) == t2 : List<&2, Lk.Edit>}} : {t1 == Lk.Step.linked(Lk.Linked.step(t4, rt, _)) : Lk.Linked}; {==}))))

def single.comes(+g: G.Reg(), +rt: Ob.Obj, +new: {Te.are_new.Part(g, rt) == True{} : Bool}) -> Lw.Comes(Single(g, rt), Nil{}):
  (Unit{}, Ne.fair(g, Ne.Rt(rt), {==}, new))

def single.homes(+g: G.Reg(), +rt: Ob.Obj, +order: {Sa.Homes.of(g) == g : G.Reg()}) -> {g == Tn.Turns.homes(Con{Single(g, rt), Nil{}}) : G.Reg()}:
  Equal.sym(G.Reg(), Sa.Homes.of(g), g, order)

# The modules
# -----------

def made.one(+l: Lk.Linked, +m: Lk.Linked, +g: G.Reg(), +rt: Ob.Obj, a: Fa.Made(l, g, rt), b: Fa.Made(m, g, rt)) -> {Lk.Linked.module(l) == Lk.Linked.module(m) : Maybe<&2, Lw.Bytes()>}:
  +q = {(g, (rt, (a, b))) : Fa.Twins(l, m)}
  Sm.one(l, m, q, Fa.twins.runtime(l, m, q), Fa.twins.count(l, m, q), Fa.twins.pages(l, m, q))

# a program with too many functions has no module
def large(+l: Lk.Linked, +e: {N.fits(27n, Lk.Linked.count(l)) == False{} : Bool}) -> {None{} == Lk.Linked.module(l) : Maybe<&2, Lw.Bytes()>}:
  %Equal.sym(Bool, Lk.Linked.fits(l), False{}, By.bool.of(Lk.Linked.fits(l), b => {b == False{} : Bool}, eb => (%Fi.fits.count(l, eb) : {_ == False{} : Bool}; e), eb => {==})) : {None{} == Lk.Linked.module.if(_, l) : Maybe<&2, Lw.Bytes()>}
  {==}

def count.is(+t: Tn.Turn, +ts: Tn.Turns(), +co: Lw.Comes(t, ts)) -> {Lk.Linked.count(Tn.Turns.linked(Con{t, ts})) == Lk.Linked.count(Nb.Parts.linked(Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, ts}))) : Nat}:
  +t1 = Tn.Turns.homes(Con{t, ts})
  %Equal.sym(Nat, Lk.Linked.count(Nb.Parts.linked(Tn.Turn.runtime(t), t1)), Sa.Count(t1), (-t12 = Tn.Turns.linked(Con{Single(t1, Tn.Turn.runtime(t)), Nil{}}); +t2 = Single(t1, Tn.Turn.runtime(t)); %Equal.sym(Lk.Linked, Nb.Parts.linked(Tn.Turn.runtime(t), t1), t12, alone.is(t1, Tn.Turn.runtime(t))) : {Lk.Linked.count(_) == Sa.Count(t1) : Nat}; %Equal.sym(G.Reg(), t1, Tn.Turns.homes(Con{Single(t1, Tn.Turn.runtime(t)), Nil{}}), single.homes(t1, Tn.Turn.runtime(t), Lw.the_turns_homes(t, ts, co))) : {Lk.Linked.count(t12) == Sa.Count(_) : Nat}; Lw.the_turns_count(Single(t1, Tn.Turn.runtime(t)), Nil{}, single.comes(t1, Tn.Turn.runtime(t), Lw.the_turns_new(t, ts, co))))) : {Lk.Linked.count(Tn.Turns.linked(Con{t, ts})) == _ : Nat}
  Lw.the_turns_count(t, ts, co)

def both(b: Bool, +t: Tn.Turn, +ts: Tn.Turns(), +co: Lw.Comes(t, ts), +eb: {N.fits(27n, Lk.Linked.count(Tn.Turns.linked(Con{t, ts}))) == b : Bool}) -> {Lk.Linked.module(Tn.Turns.linked(Con{t, ts})) == Lk.Linked.module(Nb.Parts.linked(Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, ts}))) : Maybe<&2, Lw.Bytes()>}:
  match b:
    case True{}:
      +t2 = Tn.Turn.runtime(t)
      +t1 = Tn.Turns.homes(Con{t, ts})
      made.one(Tn.Turns.linked(Con{t, ts}), Nb.Parts.linked(t2, t1), t1, t2, (t, (ts, ({==}, ({==}, ({==}, (co, eb)))))),
        (Single(t1, t2), (Nil{}, (alone.is(t1, t2), (single.homes(t1, t2, Lw.the_turns_homes(t, ts, co)), ({==}, (single.comes(t1, t2, Lw.the_turns_new(t, ts, co)), (%count.is(t, ts, co) : {N.fits(27n, _) == b : Bool}; eb))))))))
    case False{}:
      +t3 = Nb.Parts.linked(Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, ts}))
      %large(Tn.Turns.linked(Con{t, ts}), eb) : {_ == Lk.Linked.module(t3) : Maybe<&2, Lw.Bytes()>}
      large(t3, (%count.is(t, ts, co) : {N.fits(27n, _) == b : Bool}; eb))

# LAW: after any turns the module is that of the homes and the runtime alone
def Lw.one_module(t, ts, right, fair):
  both(N.fits(27n, Lk.Linked.count(Tn.Turns.linked(Con{t, ts}))), t, ts, (right, fair), {==})
