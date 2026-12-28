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
  match t:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      K.and.i(C.plain(a), C.plain(b), kept.pl(a, K.and.l(kept(a), kept(b), h)), kept.pl(b, K.and.r(kept(a), kept(b), h)))
    case Bk.Term.Tup{Bk.Quan.Q0{}, +a, +b}:
      K.ff(C.Pl(Bk.Term.Tup{Bk.Quan.Q0{}, a, b}), h)
    case Bk.Term.Tup{Bk.Quan.Q2{}, +a, +b}:
      K.ff(C.Pl(Bk.Term.Tup{Bk.Quan.Q2{}, a, b}), h)
    case Bk.Term.Var{+a}:
      K.ff(C.Pl(Bk.Term.Var{a}), h)
    case Bk.Term.Ref{+a}:
      K.ff(C.Pl(Bk.Term.Ref{a}), h)
    case Bk.Term.Ann{+a, +b}:
      K.ff(C.Pl(Bk.Term.Ann{a, b}), h)
    case Bk.Term.Let{+a, +b, +c}:
      K.ff(C.Pl(Bk.Term.Let{a, b, c}), h)
    case Bk.Term.Typ{+a}:
      K.ff(C.Pl(Bk.Term.Typ{a}), h)
    case Bk.Term.Min{+a, +b}:
      K.ff(C.Pl(Bk.Term.Min{a, b}), h)
    case Bk.Term.All{+a, +b, +c}:
      K.ff(C.Pl(Bk.Term.All{a, b, c}), h)
    case Bk.Term.Lam{+a, +b}:
      K.ff(C.Pl(Bk.Term.Lam{a, b}), h)
    case Bk.Term.App{+a, +b, +c}:
      K.ff(C.Pl(Bk.Term.App{a, b, c}), h)
    case Bk.Term.Sig{+a, +b, +c}:
      K.ff(C.Pl(Bk.Term.Sig{a, b, c}), h)
    case Bk.Term.Prj{+a}:
      K.ff(C.Pl(Bk.Term.Prj{a}), h)
    case Bk.Term.Enu{+a}:
      K.ff(C.Pl(Bk.Term.Enu{a}), h)
    case Bk.Term.Mat{+a, +b, +c}:
      K.ff(C.Pl(Bk.Term.Mat{a, b, c}), h)
    case Bk.Term.Efq{}:
      K.ff(C.Pl(Bk.Term.Efq{}), h)
    case Bk.Term.Eql{+a, +b, +c}:
      K.ff(C.Pl(Bk.Term.Eql{a, b, c}), h)
    case Bk.Term.Rfl{}:
      K.ff(C.Pl(Bk.Term.Rfl{}), h)
    case Bk.Term.Rwt{+a, +b, +c}:
      K.ff(C.Pl(Bk.Term.Rwt{a, b, c}), h)

# FACT
def kept.ren(+r: Pm.Ren, +h: N.Ok(r), t: Bk.Term, +hk: Kp(t)) -> {Pm.Term.ren(r, t) == t : Bk.Term}:
  match t:
    case Bk.Term.Lab{+k}:
      %Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, k), k, N.kept(r, h, k, hk)) : {Bk.Term.Lab{_} == Bk.Term.Lab{k} : Bk.Term}
      {==}
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, a), a, kept.ren(r, h, a, K.and.l(kept(a), kept(b), hk))) : {Bk.Term.Tup{Bk.Quan.Q1{}, _, Pm.Term.ren(r, b)} == Bk.Term.Tup{Bk.Quan.Q1{}, a, b} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, b), b, kept.ren(r, h, b, K.and.r(kept(a), kept(b), hk))) : {Bk.Term.Tup{Bk.Quan.Q1{}, a, _} == Bk.Term.Tup{Bk.Quan.Q1{}, a, b} : Bk.Term}
      {==}
    case Bk.Term.Tup{Bk.Quan.Q0{}, +a, +b}:
      K.ff({Pm.Term.ren(r, Bk.Term.Tup{Bk.Quan.Q0{}, a, b}) == Bk.Term.Tup{Bk.Quan.Q0{}, a, b} : Bk.Term}, hk)
    case Bk.Term.Tup{Bk.Quan.Q2{}, +a, +b}:
      K.ff({Pm.Term.ren(r, Bk.Term.Tup{Bk.Quan.Q2{}, a, b}) == Bk.Term.Tup{Bk.Quan.Q2{}, a, b} : Bk.Term}, hk)
    case Bk.Term.Var{+a}:
      K.ff({Pm.Term.ren(r, Bk.Term.Var{a}) == Bk.Term.Var{a} : Bk.Term}, hk)
    case Bk.Term.Ref{+a}:
      K.ff({Pm.Term.ren(r, Bk.Term.Ref{a}) == Bk.Term.Ref{a} : Bk.Term}, hk)
    case Bk.Term.Ann{+a, +b}:
      K.ff({Pm.Term.ren(r, Bk.Term.Ann{a, b}) == Bk.Term.Ann{a, b} : Bk.Term}, hk)
    case Bk.Term.Let{+a, +b, +c}:
      K.ff({Pm.Term.ren(r, Bk.Term.Let{a, b, c}) == Bk.Term.Let{a, b, c} : Bk.Term}, hk)
    case Bk.Term.Typ{+a}:
      K.ff({Pm.Term.ren(r, Bk.Term.Typ{a}) == Bk.Term.Typ{a} : Bk.Term}, hk)
    case Bk.Term.Min{+a, +b}:
      K.ff({Pm.Term.ren(r, Bk.Term.Min{a, b}) == Bk.Term.Min{a, b} : Bk.Term}, hk)
    case Bk.Term.All{+a, +b, +c}:
      K.ff({Pm.Term.ren(r, Bk.Term.All{a, b, c}) == Bk.Term.All{a, b, c} : Bk.Term}, hk)
    case Bk.Term.Lam{+a, +b}:
      K.ff({Pm.Term.ren(r, Bk.Term.Lam{a, b}) == Bk.Term.Lam{a, b} : Bk.Term}, hk)
    case Bk.Term.App{+a, +b, +c}:
      K.ff({Pm.Term.ren(r, Bk.Term.App{a, b, c}) == Bk.Term.App{a, b, c} : Bk.Term}, hk)
    case Bk.Term.Sig{+a, +b, +c}:
      K.ff({Pm.Term.ren(r, Bk.Term.Sig{a, b, c}) == Bk.Term.Sig{a, b, c} : Bk.Term}, hk)
    case Bk.Term.Prj{+a}:
      K.ff({Pm.Term.ren(r, Bk.Term.Prj{a}) == Bk.Term.Prj{a} : Bk.Term}, hk)
    case Bk.Term.Enu{+a}:
      K.ff({Pm.Term.ren(r, Bk.Term.Enu{a}) == Bk.Term.Enu{a} : Bk.Term}, hk)
    case Bk.Term.Mat{+a, +b, +c}:
      K.ff({Pm.Term.ren(r, Bk.Term.Mat{a, b, c}) == Bk.Term.Mat{a, b, c} : Bk.Term}, hk)
    case Bk.Term.Efq{}:
      K.ff({Pm.Term.ren(r, Bk.Term.Efq{}) == Bk.Term.Efq{} : Bk.Term}, hk)
    case Bk.Term.Eql{+a, +b, +c}:
      K.ff({Pm.Term.ren(r, Bk.Term.Eql{a, b, c}) == Bk.Term.Eql{a, b, c} : Bk.Term}, hk)
    case Bk.Term.Rfl{}:
      K.ff({Pm.Term.ren(r, Bk.Term.Rfl{}) == Bk.Term.Rfl{} : Bk.Term}, hk)
    case Bk.Term.Rwt{+a, +b, +c}:
      K.ff({Pm.Term.ren(r, Bk.Term.Rwt{a, b, c}) == Bk.Term.Rwt{a, b, c} : Bk.Term}, hk)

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
