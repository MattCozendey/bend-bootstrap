# Drive: the calls of primitives in the whole code
# ================================================
#
# When our solver finds a book, Build compiles it with Cd.Def.whole on each def (Build/proofs/whole.bend). A run of the
# whole code is the whole of the run of the code (W.step.whole, on fine states). The arguments and results of the
# primitives are data of pairs of Q1 (D.K.ctor), which the whole leaves as they are; so K gives for a primitive's call in
# the whole code what it gives in the code (./call_prim.bend's Calls).

import Base
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Code/proofs/whole.bend as W
import ../../Code/proofs/kinds.bend as Kc
import ../../Code/proofs/run.bend as Rc
import ../../Code/proofs/fine.bend as Fi
import ../../Code/proofs/book.bend as Bo
import ../../Naive/spec.bend as Sp
import ./den.bend as D
import ./call_num.bend as Nu

# Values that are whole
# ---------------------

# v has no pair of Q2, also in the code that it holds
def Whole(v: Cd.Val) -> Data:
  {W.Val.all(v) == v : Cd.Val}

def con.whole(+a: Cd.Val, +b: Cd.Val, ha: Whole(a), hb: Whole(b)) -> Whole(Cd.Val.con{a, b}):
  %Equal.sym(Cd.Val, W.Val.all(a), a, ha) : {Cd.Val.con{_, W.Val.all(b)} == Cd.Val.con{a, b} : Cd.Val}
  %Equal.sym(Cd.Val, W.Val.all(b), b, hb) : {Cd.Val.con{a, _} == Cd.Val.con{a, b} : Cd.Val}
  {==}

# The whole code
# --------------

def Def.may(m: Maybe<&2, Cd.Def>) -> Maybe<&2, Cd.Def>:
  match m:
    case Some{d}:
      Some{Cd.Def.whole(d)}
    case None{}:
      None{}

def name.whole(d: Cd.Def) -> {Cd.Def.name(Cd.Def.whole(d)) == Cd.Def.name(d) : List<&2, Word(8n)>}:
  match d:
    case Cd.Def.fun{_, _, _}:
      {==}
    case Cd.Def.run{_, _}:
      {==}

def find.at(b: Bool, +d: Cd.Def, rest: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, rec: {Cd.Def.find(W.Defs.whole(rest), k) == Def.may(Cd.Def.find(rest, k)) : Maybe<&2, Cd.Def>}) ->
  {Cd.Def.find.if(b, Cd.Def.whole(d), u => Cd.Def.find(W.Defs.whole(rest), k)) == Def.may(Cd.Def.find.if(b, d, u => Cd.Def.find(rest, k))) : Maybe<&2, Cd.Def>}:
  match b:
    case True{}:
      {==}
    case False{}:
      rec

# the def k of the whole code is the whole of the def k
def find.whole(kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>) -> {Cd.Def.find(W.Defs.whole(kd), k) == Def.may(Cd.Def.find(kd, k)) : Maybe<&2, Cd.Def>}:
  match kd:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(List<&2, Word(8n)>, Cd.Def.name(Cd.Def.whole(d)), Cd.Def.name(d), name.whole(d)) : {Cd.Def.find.if(Sd.Name.is_eq(_, k), Cd.Def.whole(d), u => Cd.Def.find(W.Defs.whole(rest), k)) == Def.may(Cd.Def.find(Con{d, rest}, k)) : Maybe<&2, Cd.Def>}
      find.at(Sd.Name.is_eq(Cd.Def.name(d), k), d, rest, k, find.whole(rest, k))

# a run of the whole code from the whole of a place whose kinds hold is the whole of the run (Build/proofs/whole.bend's run.go)
def run.whole(n: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step, +p: Kc.Dfs(kd, kd), +w: Kc.Wp(s, kd)) ->
  {Cd.State.run(n, W.Defs.whole(kd), W.Step.whole(s)) == W.Step.whole(Cd.State.run(n, kd, s)) : Cd.Step}:
  match n s:
    case 0n _:
      {==}
    case 1n+m Cd.Step.next{+t}:
      %Equal.sym(Cd.Step, Cd.State.step(W.Defs.whole(kd), W.State.whole(t)), W.Step.whole(Cd.State.step(kd, t)), W.step.whole(kd, t, Fi.ws.fine(kd, t, w))) : {Cd.State.run(m, W.Defs.whole(kd), _) == W.Step.whole(Cd.State.run(m, kd, Cd.State.step(kd, t))) : Cd.Step}
      run.whole(m, kd, Cd.State.step(kd, t), p, Rc.step.wp(kd, t, p, w))
    case 1n+_ Cd.Step.done{_}:
      {==}
    case 1n+_ Cd.Step.stuck{}:
      {==}
    case 1n+_ Cd.Step.wrong{}:
      {==}

def snoc.all(vs: Cd.Val, +v: Cd.Val) -> {W.Val.all(Cd.Val.snoc(vs, v)) == Cd.Val.snoc(W.Val.all(vs), W.Val.all(v)) : Cd.Val}:
  match vs:
    case Cd.Val.con{+a, +b}:
      %Equal.sym(Cd.Val, W.Val.all(Cd.Val.snoc(b, v)), Cd.Val.snoc(W.Val.all(b), W.Val.all(v)), snoc.all(b, v)) : {Cd.Val.con{W.Val.all(a), _} == Cd.Val.con{W.Val.all(a), Cd.Val.snoc(W.Val.all(b), W.Val.all(v))} : Cd.Val}
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}

def lwords.all(b: Cd.Val, +n: Nat, +r: Nat) -> {Sp.List.words(W.Val.all(b), n, r) == Sp.List.words(b, n, r) : Nat}:
  match b:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def ewords.all(a: Cd.Val, +n: Nat, +r: Nat) -> {Sp.Entry.words(W.Val.all(a), n, r) == Sp.Entry.words(a, n, r) : Nat}:
  match a:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

# the whole of a value holds as many words
def vwords.all(v: Cd.Val, +env: Bool) -> {Sp.Val.words(W.Val.all(v), env) == Sp.Val.words(v, env) : Nat}:
  match v env:
    case Cd.Val.tup{_, +a, +b} _:
      %Equal.sym(Nat, Sp.Val.words(W.Val.all(a), False{}), Sp.Val.words(a, False{}), vwords.all(a, False{})) : {2n+Nat.add(_, Sp.Val.words(W.Val.all(b), False{})) == 2n+Nat.add(Sp.Val.words(a, False{}), Sp.Val.words(b, False{})) : Nat}
      %Equal.sym(Nat, Sp.Val.words(W.Val.all(b), False{}), Sp.Val.words(b, False{}), vwords.all(b, False{})) : {2n+Nat.add(Sp.Val.words(a, False{}), _) == 2n+Nat.add(Sp.Val.words(a, False{}), Sp.Val.words(b, False{})) : Nat}
      {==}
    case Cd.Val.fun{_, _, +vs} _:
      %Equal.sym(Nat, Sp.Val.words(W.Val.all(vs), True{}), Sp.Val.words(vs, True{}), vwords.all(vs, True{})) : {Sp.Cell.words(_) == Sp.Cell.words(Sp.Val.words(vs, True{})) : Nat}
      {==}
    case Cd.Val.exp{_, +vs} _:
      %Equal.sym(Nat, Sp.Val.words(W.Val.all(vs), True{}), Sp.Val.words(vs, True{}), vwords.all(vs, True{})) : {Sp.Cell.words(_) == Sp.Cell.words(Sp.Val.words(vs, True{})) : Nat}
      {==}
    case Cd.Val.pap{_, _, +vs} _:
      %Equal.sym(Nat, Sp.Val.words(W.Val.all(vs), False{}), Sp.Val.words(vs, False{}), vwords.all(vs, False{})) : {Sp.List.words(W.Val.all(vs), 0n, _) == Sp.List.words(vs, 0n, Sp.Val.words(vs, False{})) : Nat}
      lwords.all(vs, 0n, Sp.Val.words(vs, False{}))
    case Cd.Val.con{+a, +b} True{}:
      %Equal.sym(Nat, Sp.Val.words(W.Val.all(a), False{}), Sp.Val.words(a, False{}), vwords.all(a, False{})) : {Sp.Entry.words(W.Val.all(a), _, Sp.Val.words(W.Val.all(b), True{})) == Sp.Entry.words(a, Sp.Val.words(a, False{}), Sp.Val.words(b, True{})) : Nat}
      %Equal.sym(Nat, Sp.Val.words(W.Val.all(b), True{}), Sp.Val.words(b, True{}), vwords.all(b, True{})) : {Sp.Entry.words(W.Val.all(a), Sp.Val.words(a, False{}), _) == Sp.Entry.words(a, Sp.Val.words(a, False{}), Sp.Val.words(b, True{})) : Nat}
      ewords.all(a, Sp.Val.words(a, False{}), Sp.Val.words(b, True{}))
    case Cd.Val.con{+a, +b} False{}:
      %Equal.sym(Nat, Sp.Val.words(W.Val.all(a), False{}), Sp.Val.words(a, False{}), vwords.all(a, False{})) : {Sp.List.words(W.Val.all(b), _, Sp.Val.words(W.Val.all(b), False{})) == Sp.List.words(b, Sp.Val.words(a, False{}), Sp.Val.words(b, False{})) : Nat}
      %Equal.sym(Nat, Sp.Val.words(W.Val.all(b), False{}), Sp.Val.words(b, False{}), vwords.all(b, False{})) : {Sp.List.words(W.Val.all(b), Sp.Val.words(a, False{}), _) == Sp.List.words(b, Sp.Val.words(a, False{}), Sp.Val.words(b, False{})) : Nat}
      lwords.all(b, Sp.Val.words(a, False{}), Sp.Val.words(b, False{}))
    case Cd.Val.lab{_} _:
      {==}
    case Cd.Val.rfl{} _:
      {==}
    case Cd.Val.opq{} _:
      {==}
    case Cd.Val.nil{} _:
      {==}

# Calls of primitives
# -------------------
