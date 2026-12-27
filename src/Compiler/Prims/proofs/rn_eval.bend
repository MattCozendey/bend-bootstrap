# Prims: Eval through a swap of names
# ===================================
#
# Eval looks at a name only to compare it with another, and to read a quantity
# label. A swap tells names apart as they were, and keeps the quantity labels:
# so Eval takes the swap of a term, in the swap of a book, to the swap of what it
# gives.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../impl.bend as Pm
import ./rn_name.bend as N
import ./rn_term.bend as T

# FACT
def walk(+r: Pm.Ren, +h: N.Ok(r), t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>) ->
  {El.Eval.walk(Pm.Term.ren(r, t), T.Env.ren(r, e), T.Args.ren(r, xs)) == T.Mmt.ren(r, El.Eval.walk(t, e, xs)) : Maybe<Maybe<Bk.Term>>}:
  ?TODO

# FACT
def callWalk(+r: Pm.Ren, +h: N.Ok(r), +ds: List<&2, Bk.Def>, t: Bk.Term) ->
  {El.Eval.callWalk(T.Defs.ren(r, ds), Pm.Term.ren(r, t)) == T.Mmt.ren(r, El.Eval.callWalk(ds, t)) : Maybe<Maybe<Bk.Term>>}:
  ?TODO

# FACT
def vals(+r: Pm.Ren, +h: N.Ok(r), +ds: List<&2, Bk.Def>, t: Bk.Term, +as_args: Bool) ->
  {El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, t), as_args) == El.Eval.vals(ds, t, as_args) : Bool}:
  ?TODO

# FACT
def call(+r: Pm.Ren, +h: N.Ok(r), +ds: List<&2, Bk.Def>, +t: Bk.Term) ->
  {El.Eval.call(T.Defs.ren(r, ds), Pm.Term.ren(r, t)) == T.Mt.ren(r, El.Eval.call(ds, t)) : Maybe<Bk.Term>}:
  ?TODO

# FACT
def redex(+r: Pm.Ren, +h: N.Ok(r), +ds: List<&2, Bk.Def>, +q: Bk.Quan, f: Bk.Term, x: Bk.Term) ->
  {El.Eval.redex(T.Defs.ren(r, ds), q, Pm.Term.ren(r, f), Pm.Term.ren(r, x)) == T.Mt.ren(r, El.Eval.redex(ds, q, f, x)) : Maybe<Bk.Term>}:
  ?TODO

# FACT
def meet(+r: Pm.Ren, +h: N.Ok(r), a: Bk.Term, b: Bk.Term) ->
  {El.Eval.meet(Pm.Term.ren(r, a), Pm.Term.ren(r, b)) == T.Mt.ren(r, El.Eval.meet(a, b)) : Maybe<Bk.Term>}:
  ?TODO

# FACT
def step(+r: Pm.Ren, +h: N.Ok(r), +ds: List<&2, Bk.Def>, t: Bk.Term) ->
  {El.Eval.step(T.Defs.ren(r, ds), Pm.Term.ren(r, t)) == T.Mt.ren(r, El.Eval.step(ds, t)) : Maybe<Bk.Term>}:
  ?TODO

# FACT: n steps of the swap are the swap of n steps
def run(n: Nat, +r: Pm.Ren, +h: N.Ok(r), +ds: List<&2, Bk.Def>, x: Maybe<Bk.Term>) ->
  {El.Eval.run(n, T.Defs.ren(r, ds), T.Mt.ren(r, x)) == T.Mt.ren(r, El.Eval.run(n, ds, x)) : Maybe<Bk.Term>}:
  ?TODO
