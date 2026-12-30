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
import ./kit.bend as K
import ./rn_name.bend as N
import ./rn_term.bend as T
import ./rn_eval.bend as E

# Terms that a swap keeps
# -----------------------

# a plain term whose labels are those of Ren.kept
def keeps(k: List<&2, Word(8n)>) -> Bool:
  Pm.Names.has(Pm.Ren.kept(), k)

def kept(t: Bk.Term) -> Bool:
  C.tree(~keeps, t)

def Kp(-t: Bk.Term) -> Data:
  {kept(t) == True{} : Bool}

def Args.kept(xs: List<&2, El.Arg>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{El.Arg{_, x}, rest}:
      kept(x) && Args.kept(rest)

def kept.pl(t: Bk.Term, +h: Kp(t)) -> C.Pl(t):
  C.tree.ind(~keeps, ~Unit, ~(_ => x => C.Pl(x)), ~(+_ => +_ => _ => {==}),
    ~(+_ => +a => +b => x => y => K.and.i(C.plain(a), C.plain(b), x, y)), Unit{}, t, h)

type Swap is Data:
  Swap{r: Pm.Ren, ok: N.Ok(r)}

def Fixed(s: Swap, -t: Bk.Term) -> Data:
  match s:
    case Swap{r, _}:
      {Pm.Term.ren(r, t) == t : Bk.Term}

def kept.label(+s: Swap, +k: List<&2, Word(8n)>, h: {keeps(k) == True{} : Bool}) -> Fixed(s, Bk.Term.Lab{k}):
  match s:
    case Swap{+r, +ok}:
      Equal.cong(List<&2, Word(8n)>, Bk.Term, j => Bk.Term.Lab{j}, Pm.Ren.name(r, k), k, N.kept(r, ok, k, h))

def kept.pair(+s: Swap, +a: Bk.Term, +b: Bk.Term, x: Fixed(s, a), y: Fixed(s, b)) ->
    Fixed(s, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}):
  match s:
    case Swap{+r, _}:
      C.pair.eq(Pm.Term.ren(r, a), a, Pm.Term.ren(r, b), b, x, y)

def kept.ren(+r: Pm.Ren, +h: N.Ok(r), t: Bk.Term, +hk: Kp(t)) -> {Pm.Term.ren(r, t) == t : Bk.Term}:
  C.tree.ind(~keeps, ~Swap, ~(s => u => Fixed(s, u)), ~kept.label, ~kept.pair, Swap{r, h}, t, hk)

# FACT
def args.ren(+r: Pm.Ren, +h: N.Ok(r), xs: List<&2, El.Arg>, +hk: {Args.kept(xs) == True{} : Bool}) -> {T.Args.ren(r, xs) == xs : List<&2, El.Arg>}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, x), x, kept.ren(r, h, x, K.and.l(kept(x), Args.kept(rest), hk))) : {Con{El.Arg{q, _}, T.Args.ren(r, rest)} == Con{El.Arg{q, x}, rest} : List<&2, El.Arg>}
      %Equal.sym(List<&2, El.Arg>, T.Args.ren(r, rest), rest, args.ren(r, h, rest, K.and.r(kept(x), Args.kept(rest), hk))) : {Con{El.Arg{q, x}, _} == Con{El.Arg{q, x}, rest} : List<&2, El.Arg>}
      {==}

# The terms of numbers
# --------------------

# FACT
def bool(b: Bool) -> Kp(Sp.T.bool(b)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# FACT
def nat(n: Nat) -> Kp(Sp.T.nat(n)):
  match n:
    case 0n:
      {==}
    case 1n++p:
      K.and.i(kept(Sp.T.nat(p)), True{}, nat(p), {==})

# FACT
def word(n: Nat, w: Word(n)) -> Kp(Sp.T.word(n, w)):
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{+b, +t}:
          K.and.i(kept(Sp.T.bool(b)), Bool.and(kept(Sp.T.word(p, t)), True{}), bool(b), K.and.i(kept(Sp.T.word(p, t)), True{}, word(p, t), {==}))

# FACT
def cmp(c: Cmp) -> Kp(Sp.T.cmp(c)):
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

# FACT
def u32(x: U32) -> Kp(Sp.T.u32(x)):
  match x:
    case U32{+w}:
      K.and.i(kept(Sp.T.word(32n, w)), True{}, word(32n, w), {==})

# FACT
def both(+a: Bk.Term, +b: Bk.Term, ha: Kp(a), hb: Kp(b)) -> Kp(Sp.T.both(a, b)):
  K.and.i(kept(a), Bool.and(kept(b), True{}), ha, K.and.i(kept(b), True{}, hb, {==}))

# FACT
def adc() -> Kp(Sp.T.adc()):
  {==}

# Back to the book
# ----------------

# the call of the def k on xs, as the swap of the call of Ren.name(r, k)
def back.call(+r: Pm.Ren, +h: N.Ok(r), +k: List<&2, Word(8n)>, +xs: List<&2, El.Arg>, +hx: {Args.kept(xs) == True{} : Bool}) ->
  {T.Mt.ren(r, Some{El.Term.spine(xs, Bk.Term.Ref{Pm.Ren.name(r, k)})}) == Some{El.Term.spine(xs, Bk.Term.Ref{k})} : Maybe<Bk.Term>}:
  %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.spine(xs, Bk.Term.Ref{Pm.Ren.name(r, k)})), El.Term.spine(T.Args.ren(r, xs), Pm.Term.ren(r, Bk.Term.Ref{Pm.Ren.name(r, k)})),
    T.spine(r, xs, Bk.Term.Ref{Pm.Ren.name(r, k)})) : {Some{_} == Some{El.Term.spine(xs, Bk.Term.Ref{k})} : Maybe<Bk.Term>}
  %Equal.sym(List<&2, El.Arg>, T.Args.ren(r, xs), xs, args.ren(r, h, xs, hx)) : {Some{El.Term.spine(_, Bk.Term.Ref{Pm.Ren.name(r, Pm.Ren.name(r, k))})} == Some{El.Term.spine(xs, Bk.Term.Ref{k})} : Maybe<Bk.Term>}
  %Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, Pm.Ren.name(r, k)), k, N.inv(r, h, k)) : {Some{El.Term.spine(xs, Bk.Term.Ref{_})} == Some{El.Term.spine(xs, Bk.Term.Ref{k})} : Maybe<Bk.Term>}
  {==}

# FACT: what the def Ren.name(r, k) gives in the book that Prims reads, the def k
# gives in ds
def back(+r: Pm.Ren, +h: N.Ok(r), +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +xs: List<&2, El.Arg>, +v: Bk.Term,
  hx: {Args.kept(xs) == True{} : Bool}, hv: Kp(v), g: Sp.Gives(T.Defs.ren(r, ds), Pm.Ren.name(r, k), xs, v)) -> Sp.Gives(ds, k, xs, v):
  (+m, e) = g
  (m,
    (%T.defs.inv(r, h, ds) : {El.Eval.run(m, _, Some{El.Term.spine(xs, Bk.Term.Ref{k})}) == Some{v} : Maybe<Bk.Term>};
      %back.call(r, h, k, xs, hx) : {El.Eval.run(m, T.Defs.ren(r, T.Defs.ren(r, ds)), _) == Some{v} : Maybe<Bk.Term>};
      Equal.trans(Maybe<Bk.Term>, El.Eval.run(m, T.Defs.ren(r, T.Defs.ren(r, ds)), T.Mt.ren(r, Some{El.Term.spine(xs, Bk.Term.Ref{Pm.Ren.name(r, k)})})), T.Mt.ren(r, El.Eval.run(m, T.Defs.ren(r, ds), Some{El.Term.spine(xs, Bk.Term.Ref{Pm.Ren.name(r, k)})})), Some{v},
        E.run(m, r, h, T.Defs.ren(r, ds), Some{El.Term.spine(xs, Bk.Term.Ref{Pm.Ren.name(r, k)})}),
        (%Equal.sym(Maybe<Bk.Term>, El.Eval.run(m, T.Defs.ren(r, ds), Some{El.Term.spine(xs, Bk.Term.Ref{Pm.Ren.name(r, k)})}), Some{v}, e) : {T.Mt.ren(r, _) == Some{v} : Maybe<Bk.Term>};
          %Equal.sym(Bk.Term, Pm.Term.ren(r, v), v, kept.ren(r, h, v, hv)) : {Some{_} == Some{v} : Maybe<Bk.Term>};
          {==}))))
