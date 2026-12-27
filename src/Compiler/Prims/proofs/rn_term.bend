# Prims: a Ren on terms and books
# ===============================
#
# Term.ren goes into each part of a term the same way, so it commutes with what
# Eval builds terms with. Only Book.get looks at names, and there r must be a
# swap.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Shared/shared.bend as Sd
import ../impl.bend as Pm
import ./rn_name.bend as N

# What a Ren does to the parts of Eval
# ------------------------------------

def Env.ren(+r: Pm.Ren, e: List<&2, Bk.Term>) -> List<&2, Bk.Term>:
  match e:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      Con{Pm.Term.ren(r, t), Env.ren(r, rest)}

def Args.ren(+r: Pm.Ren, xs: List<&2, El.Arg>) -> List<&2, El.Arg>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{El.Arg{q, x}, rest}:
      Con{El.Arg{q, Pm.Term.ren(r, x)}, Args.ren(r, rest)}

def Def.ren(+r: Pm.Ren, d: Bk.Def) -> Bk.Def:
  match d:
    case Bk.Def{k, T, v, o}:
      Bk.Def{Pm.Ren.name(r, k), Pm.Term.ren(r, T), Pm.Term.ren(r, v), o}

def Defs.ren(+r: Pm.Ren, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{Def.ren(r, d), Defs.ren(r, rest)}

def Mdef.ren(+r: Pm.Ren, m: Maybe<Bk.Def>) -> Maybe<Bk.Def>:
  match m:
    case Some{d}:
      Some{Def.ren(r, d)}
    case None{}:
      None{}

def Mt.ren(+r: Pm.Ren, m: Maybe<Bk.Term>) -> Maybe<Bk.Term>:
  match m:
    case Some{t}:
      Some{Pm.Term.ren(r, t)}
    case None{}:
      None{}

def Mmt.ren(+r: Pm.Ren, m: Maybe<Maybe<Bk.Term>>) -> Maybe<Maybe<Bk.Term>>:
  match m:
    case Some{n}:
      Some{Mt.ren(r, n)}
    case None{}:
      None{}

# Terms
# -----

# FACT
def shift(+r: Pm.Ren, t: Bk.Term, +d: Nat, +c: Nat) -> {Pm.Term.ren(r, El.Term.shift(t, d, c)) == El.Term.shift(Pm.Term.ren(r, t), d, c) : Bk.Term}:
  ?TODO

# FACT
def sub(+r: Pm.Ren, e: List<&2, Bk.Term>, +i: Nat) -> {Pm.Term.ren(r, El.Env.sub(e, i)) == El.Env.sub(Env.ren(r, e), i) : Bk.Term}:
  ?TODO

# FACT
def subst(+r: Pm.Ren, t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat) -> {Pm.Term.ren(r, El.Term.subst(t, e, d)) == El.Term.subst(Pm.Term.ren(r, t), Env.ren(r, e), d) : Bk.Term}:
  ?TODO

# FACT
def inst(+r: Pm.Ren, f: Bk.Term, +v: Bk.Term) -> {Pm.Term.ren(r, El.Term.inst(f, v)) == El.Term.inst(Pm.Term.ren(r, f), Pm.Term.ren(r, v)) : Bk.Term}:
  ?TODO

# FACT
def head(+r: Pm.Ren, t: Bk.Term) -> {Pm.Term.ren(r, El.Term.head(t)) == El.Term.head(Pm.Term.ren(r, t)) : Bk.Term}:
  ?TODO

# FACT
def args(+r: Pm.Ren, t: Bk.Term, +xs: List<&2, El.Arg>) -> {Args.ren(r, El.Term.args(t, xs)) == El.Term.args(Pm.Term.ren(r, t), Args.ren(r, xs)) : List<&2, El.Arg>}:
  ?TODO

# FACT
def spine(+r: Pm.Ren, xs: List<&2, El.Arg>, +t: Bk.Term) -> {Pm.Term.ren(r, El.Term.spine(xs, t)) == El.Term.spine(Args.ren(r, xs), Pm.Term.ren(r, t)) : Bk.Term}:
  ?TODO

# FACT
def is_data(+r: Pm.Ren, t: Bk.Term) -> {El.Term.is_data(Pm.Term.ren(r, t)) == El.Term.is_data(t) : Bool}:
  ?TODO

# FACT
def is_former(+r: Pm.Ren, t: Bk.Term) -> {El.Term.is_former(Pm.Term.ren(r, t)) == El.Term.is_former(t) : Bool}:
  ?TODO

# FACT
def takes(+r: Pm.Ren, t: Bk.Term) -> {El.Term.takes(Pm.Term.ren(r, t)) == El.Term.takes(t) : Bool}:
  ?TODO

# Books
# -----

# FACT
def get(+r: Pm.Ren, +h: N.Ok(r), ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {El.Book.get(Defs.ren(r, ds), Pm.Ren.name(r, k)) == Mdef.ren(r, El.Book.get(ds, k)) : Maybe<Bk.Def>}:
  ?TODO

# FACT: r undoes itself on a term
def term.inv(+r: Pm.Ren, +h: N.Ok(r), t: Bk.Term) -> {Pm.Term.ren(r, Pm.Term.ren(r, t)) == t : Bk.Term}:
  ?TODO

# FACT: r undoes itself on a book
def defs.inv(+r: Pm.Ren, +h: N.Ok(r), ds: List<&2, Bk.Def>) -> {Defs.ren(r, Defs.ren(r, ds)) == ds : List<&2, Bk.Def>}:
  ?TODO

# Names
# -----

# FACT: the names of the swap of t are the swaps of its names
def names(+r: Pm.Ren, t: Bk.Term, +ns: List<&2, List<&2, Word(8n)>>) -> {Pm.Term.names(Pm.Term.ren(r, t), Pm.Ren.names(r, ns)) == Pm.Ren.names(r, Pm.Term.names(t, ns)) : List<&2, List<&2, Word(8n)>>}:
  ?TODO

def add.if.ren(b: Bool, +r: Pm.Ren, +m: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +n: List<&2, Word(8n)>,
  ih: {Pm.Names.add(Pm.Ren.names(r, rest), Pm.Ren.name(r, n)) == Pm.Ren.names(r, Pm.Names.add(rest, n)) : List<&2, List<&2, Word(8n)>>}) ->
  {Pm.Names.add.if(b, Pm.Ren.name(r, m), Pm.Ren.names(r, rest), u => Pm.Names.add(Pm.Ren.names(r, rest), Pm.Ren.name(r, n))) == Pm.Ren.names(r, Pm.Names.add.if(b, m, rest, u => Pm.Names.add(rest, n))) : List<&2, List<&2, Word(8n)>>}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Names.add(Pm.Ren.names(r, rest), Pm.Ren.name(r, n)), Pm.Ren.names(r, Pm.Names.add(rest, n)), ih) :
        {Con{Pm.Ren.name(r, m), _} == Pm.Ren.names(r, Con{m, Pm.Names.add(rest, n)}) : List<&2, List<&2, Word(8n)>>}
      {==}

# FACT
def add.ren(+r: Pm.Ren, +h: N.Ok(r), ms: List<&2, List<&2, Word(8n)>>, +n: List<&2, Word(8n)>) ->
  {Pm.Names.add(Pm.Ren.names(r, ms), Pm.Ren.name(r, n)) == Pm.Ren.names(r, Pm.Names.add(ms, n)) : List<&2, List<&2, Word(8n)>>}:
  match ms:
    case Nil{}:
      {==}
    case Con{+m, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(Pm.Ren.name(r, m), Pm.Ren.name(r, n)), Sd.Name.is_eq(m, n), N.inj(r, h, m, n)) :
        {Pm.Names.add.if(_, Pm.Ren.name(r, m), Pm.Ren.names(r, rest), u => Pm.Names.add(Pm.Ren.names(r, rest), Pm.Ren.name(r, n))) == Pm.Ren.names(r, Pm.Names.add(Con{m, rest}, n)) : List<&2, List<&2, Word(8n)>>}
      add.if.ren(Sd.Name.is_eq(m, n), r, m, rest, n, add.ren(r, h, rest, n))

# FACT
def join.ren(+r: Pm.Ren, +h: N.Ok(r), ns: List<&2, List<&2, Word(8n)>>, +ms: List<&2, List<&2, Word(8n)>>) ->
  {Pm.Names.join(Pm.Ren.names(r, ns), Pm.Ren.names(r, ms)) == Pm.Ren.names(r, Pm.Names.join(ns, ms)) : List<&2, List<&2, Word(8n)>>}:
  match ns:
    case Nil{}:
      {==}
    case Con{+n, +rest}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Names.add(Pm.Ren.names(r, ms), Pm.Ren.name(r, n)), Pm.Ren.names(r, Pm.Names.add(ms, n)), add.ren(r, h, ms, n)) : {Pm.Names.join(Pm.Ren.names(r, rest), _) == Pm.Ren.names(r, Pm.Names.join(rest, Pm.Names.add(ms, n))) : List<&2, List<&2, Word(8n)>>}
      join.ren(r, h, rest, Pm.Names.add(ms, n))
