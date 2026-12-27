# Prims: from the book that Prims reads back to the book
# ======================================================
#
# Prims reads the book ds through a swap r. What a call gives there, on terms of
# numbers, the call of the same def gives in ds: a swap keeps the labels of these
# terms, and undoes itself.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./ctx.bend as C
import ./rn_name.bend as N
import ./rn_term.bend as T
import ./rn_eval.bend as E

# Terms that a swap keeps
# -----------------------

# a plain term whose labels are those of Ren.kept
def kept(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lab{k}:
      Pm.Names.has(Pm.Ren.kept(), k)
    case Bk.Term.Tup{Bk.Quan.Q1{}, a, b}:
      kept(a) && kept(b)
    case _:
      False{}

def Kp(-t: Bk.Term) -> Data:
  {kept(t) == True{} : Bool}

def Args.kept(xs: List<&2, El.Arg>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{El.Arg{_, x}, rest}:
      kept(x) && Args.kept(rest)

# FACT
def kept.pl(t: Bk.Term, +h: Kp(t)) -> C.Pl(t):
  ?TODO

# FACT
def kept.ren(+r: Pm.Ren, +h: N.Ok(r), t: Bk.Term, +hk: Kp(t)) -> {Pm.Term.ren(r, t) == t : Bk.Term}:
  ?TODO

# FACT
def args.ren(+r: Pm.Ren, +h: N.Ok(r), xs: List<&2, El.Arg>, +hk: {Args.kept(xs) == True{} : Bool}) -> {T.Args.ren(r, xs) == xs : List<&2, El.Arg>}:
  ?TODO

# The terms of numbers
# --------------------

# FACT
def nat(n: Nat) -> Kp(Sp.T.nat(n)):
  ?TODO

# FACT
def word(n: Nat, w: Word(n)) -> Kp(Sp.T.word(n, w)):
  ?TODO

# FACT
def bool(b: Bool) -> Kp(Sp.T.bool(b)):
  ?TODO

# FACT
def cmp(c: Cmp) -> Kp(Sp.T.cmp(c)):
  ?TODO

# FACT
def u32(x: U32) -> Kp(Sp.T.u32(x)):
  ?TODO

# FACT
def both(+a: Bk.Term, +b: Bk.Term, ha: Kp(a), hb: Kp(b)) -> Kp(Sp.T.both(a, b)):
  ?TODO

# FACT
def adc() -> Kp(Sp.T.adc()):
  ?TODO

# Back to the book
# ----------------

# FACT: what the def Ren.name(r, k) gives in the book that Prims reads, the def k
# gives in ds
def back(+r: Pm.Ren, +h: N.Ok(r), +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +xs: List<&2, El.Arg>, +v: Bk.Term,
  hx: {Args.kept(xs) == True{} : Bool}, hv: Kp(v), g: Sp.Gives(T.Defs.ren(r, ds), Pm.Ren.name(r, k), xs, v)) -> Sp.Gives(ds, k, xs, v):
  ?TODO
