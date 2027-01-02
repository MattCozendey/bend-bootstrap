# Naive: a walk with too few arguments
# ====================================
#
# With fewer arguments than Term.arity says, a walk ends at no leaf.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../impl.bend as Nv
import ./walk.bend as W
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as Ki
import ./terms.bend as Te

def is_leaf(w: W.WR) -> Bool:
  match w:
    case W.WR.leaf{_, _, _}:
      True{}
    case _:
      False{}

def no.is_leaf(-t: Bk.Term, -e: List<&2, Bk.Term>, -xs: List<&2, El.Arg>) -> Data:
  Ki.No(is_leaf(W.WP(t, e, xs)))


def is_wait(w: W.WR) -> Bool:
  match w:
    case W.WR.waits{_, _}:
      True{}
    case _:
      False{}

def alen(xs: List<&2, El.Arg>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+alen(rest)

# l arguments are fewer than n, when there is an n
def few(n: Maybe<&2, Nat>, l: Nat) -> Bool:
  match n:
    case Some{m}:
      Nat.is_lt(l, m)
    case None{}:
      True{}

def lt1(-G: Type, l: Nat, h: Ki.Yes(Nat.is_lt(1n+l, 1n))) -> G:
  Ki.lt.zero(G, l, h)

def lt.min(l: Nat, x: Nat, y: Nat, h: Ki.Yes(Nat.is_lt(l, Nat.min(x, y)))) ->
  Ki.P2(Ki.Yes(Nat.is_lt(l, x)), Ki.Yes(Nat.is_lt(l, y))):
  match l x y:
    case +l0 0n +y0:
      Ki.lt.zero(Ki.P2(Ki.Yes(Nat.is_lt(l0, 0n)), Ki.Yes(Nat.is_lt(l0, y0))), l0, h)
    case +l0 1n++x0 0n:
      Ki.lt.zero(Ki.P2(Ki.Yes(Nat.is_lt(l0, 1n+x0)), Ki.Yes(Nat.is_lt(l0, 0n))), l0, h)
    case 0n 1n+_ 1n+_:
      ({==}, {==})
    case 1n+l0 1n+x0 1n+y0:
      lt.min(l0, x0, y0, h)

def few.prj(n: Maybe<&2, Nat>, +l: Nat, h: Ki.Yes(few(Nv.Arity.prj(n), 1n+l))) -> Ki.Yes(few(n, 2n+l)):
  match n:
    case Some{2n+m}:
      h
    case Some{0n}:
      lt1(Ki.Yes(few(n, 2n+l)), l, h)
    case Some{1n}:
      lt1(Ki.Yes(few(n, 2n+l)), l, h)
    case None{}:
      {==}

def few.hit(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>, +l: Nat, h: Ki.Yes(few(Nv.Arity.mat(a, b), 1n+l))) -> Ki.Yes(few(a, l)):
  match a b:
    case Some{+x} Some{0n}:
      lt1(Ki.Yes(Nat.is_lt(l, x)), l, h)
    case Some{+x} Some{1n++y}:
      Ki.p2.fst(Ki.Yes(Nat.is_lt(l, x)), Ki.Yes(Nat.is_lt(l, y)), lt.min(l, x, y, h))
    case Some{_} None{}:
      h
    case None{} b0:
      {==}

def few.miss(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>, +l: Nat, h: Ki.Yes(few(Nv.Arity.mat(a, b), 1n+l))) -> Ki.Yes(few(b, 1n+l)):
  match a b:
    case _ Some{0n}:
      lt1(Ki.Yes(few(b, 1n+l)), l, h)
    case Some{+x} Some{1n++y}:
      Ki.p2.snd(Ki.Yes(Nat.is_lt(l, x)), Ki.Yes(Nat.is_lt(l, y)), lt.min(l, x, y, h))
    case _ None{}:
      {==}
    case None{} Some{1n++y}:
      h
# a term whose head is no node takes no argument
def ar.zero(t: Bk.Term, h: Ki.No(Te.takes.head(t))) -> {Nv.Term.arity(t) == Some{0n} : Maybe<&2, Nat>}:
  match t:
    case Bk.Term.App{_, f, x}:
      match x:
        case Bk.Term.Var{_}:
          %ar.zero(f, h) : {Nv.Arity.app(Nv.Term.arity(f)) == Nv.Arity.app(_) : Maybe<&2, Nat>}
          {==}
        case Bk.Term.Ref{_}:
          {==}
        case Bk.Term.Ann{_, _}:
          {==}
        case Bk.Term.Let{_, _, _}:
          {==}
        case Bk.Term.Typ{_}:
          {==}
        case Bk.Term.Min{_, _}:
          {==}
        case Bk.Term.All{_, _, _}:
          {==}
        case Bk.Term.Lam{_, _}:
          {==}
        case Bk.Term.App{_, _, _}:
          {==}
        case Bk.Term.Sig{_, _, _}:
          {==}
        case Bk.Term.Tup{_, _, _}:
          {==}
        case Bk.Term.Prj{_}:
          {==}
        case Bk.Term.Enu{_}:
          {==}
        case Bk.Term.Lab{_}:
          {==}
        case Bk.Term.Mat{_, _, _}:
          {==}
        case Bk.Term.Efq{}:
          {==}
        case Bk.Term.Eql{_, _, _}:
          {==}
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{_, _, _}:
          {==}
    case Bk.Term.Lam{_, _}:
      Ki.ft({Nv.Term.arity(t) == Some{0n} : Maybe<&2, Nat>}, h)
    case Bk.Term.Prj{_}:
      Ki.ft({Nv.Term.arity(t) == Some{0n} : Maybe<&2, Nat>}, h)
    case Bk.Term.Mat{_, _, _}:
      Ki.ft({Nv.Term.arity(t) == Some{0n} : Maybe<&2, Nat>}, h)
    case Bk.Term.Efq{}:
      Ki.ft({Nv.Term.arity(t) == Some{0n} : Maybe<&2, Nat>}, h)
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def nl.if(b: Bool, r: W.WR, h: Ki.No(is_leaf(r))) -> Ki.No(is_leaf(W.WP.if(b, r))):
  match b:
    case True{}:
      h
    case False{}:
      {==}

def no_leaf(+t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, h: Ki.Yes(few(Nv.Term.arity(t), alen(xs)))) -> no.is_leaf(t, e, xs):
  match t:
    case Bk.Term.Lam{+p, +f}:
      match xs:
        case Nil{}:
          {==}
        case Con{El.Arg{+q, +x}, +rest}:
          nl.if(El.Quan.binds(p, q, x), W.WP(f, Con{x, e}, rest), no_leaf(f, Con{x, e}, rest, By.maybe(Nat, Nv.Term.arity(f), n => @h2: Ki.Yes(few(Nv.Arity.lam(n), 1n+alen(rest))) -> Ki.Yes(few(n, alen(rest))), h2 => {==}, _ => h2 => h2)(h)))
    case Bk.Term.Prj{+g}:
      match xs:
        case Nil{}:
          {==}
        case Con{El.Arg{+q, +x}, +rest}:
          match x:
            case Bk.Term.Tup{+r, +a, +b}:
              +ys = {Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}} : List<&2, El.Arg>}
              nl.if(El.Quan.live(q), W.WP(g, e, ys), no_leaf(g, e, ys, few.prj(Nv.Term.arity(g), alen(rest), h)))
            case Bk.Term.Var{_}:
              {==}
            case Bk.Term.Ref{_}:
              {==}
            case Bk.Term.Ann{_, _}:
              {==}
            case Bk.Term.Let{_, _, _}:
              {==}
            case Bk.Term.Typ{_}:
              {==}
            case Bk.Term.Min{_, _}:
              {==}
            case Bk.Term.All{_, _, _}:
              {==}
            case Bk.Term.Lam{_, _}:
              {==}
            case Bk.Term.App{_, _, _}:
              {==}
            case Bk.Term.Sig{_, _, _}:
              {==}
            case Bk.Term.Prj{_}:
              {==}
            case Bk.Term.Enu{_}:
              {==}
            case Bk.Term.Lab{_}:
              {==}
            case Bk.Term.Mat{_, _, _}:
              {==}
            case Bk.Term.Efq{}:
              {==}
            case Bk.Term.Eql{_, _, _}:
              {==}
            case Bk.Term.Rfl{}:
              {==}
            case Bk.Term.Rwt{_, _, _}:
              {==}
    case Bk.Term.Mat{+k, +a, +m}:
      match xs:
        case Nil{}:
          {==}
        case Con{El.Arg{+q, +x}, +rest}:
          match x:
            case Bk.Term.Lab{+j}:
              +ys = {xs : List<&2, El.Arg>}
              +hf = {h : Ki.Yes(few(Nv.Arity.mat(Nv.Term.arity(a), Nv.Term.arity(m)), 1n+alen(rest)))}
              nl.if(El.Quan.live(q), W.WP.pick(Sd.Name.is_eq(j, k), W.WP(a, e, rest), W.WP(m, e, ys)),
                By.bool(Sd.Name.is_eq(j, k), b2 => Ki.No(is_leaf(W.WP.pick(b2, W.WP(a, e, rest), W.WP(m, e, ys)))), no_leaf(a, e, rest, few.hit(Nv.Term.arity(a), Nv.Term.arity(m), alen(rest), hf)), no_leaf(m, e, ys, few.miss(Nv.Term.arity(a), Nv.Term.arity(m), alen(rest), hf))))
            case Bk.Term.Var{_}:
              {==}
            case Bk.Term.Ref{_}:
              {==}
            case Bk.Term.Ann{_, _}:
              {==}
            case Bk.Term.Let{_, _, _}:
              {==}
            case Bk.Term.Typ{_}:
              {==}
            case Bk.Term.Min{_, _}:
              {==}
            case Bk.Term.All{_, _, _}:
              {==}
            case Bk.Term.Lam{_, _}:
              {==}
            case Bk.Term.App{_, _, _}:
              {==}
            case Bk.Term.Sig{_, _, _}:
              {==}
            case Bk.Term.Tup{_, _, _}:
              {==}
            case Bk.Term.Prj{_}:
              {==}
            case Bk.Term.Enu{_}:
              {==}
            case Bk.Term.Mat{_, _, _}:
              {==}
            case Bk.Term.Efq{}:
              {==}
            case Bk.Term.Eql{_, _, _}:
              {==}
            case Bk.Term.Rfl{}:
              {==}
            case Bk.Term.Rwt{_, _, _}:
              {==}
    case Bk.Term.App{+q, +f, +x}:
      match x:
        case Bk.Term.Var{+v}:
          +ys = {Con{El.Arg{q, El.Env.sub(e, v)}, xs} : List<&2, El.Arg>}
          +hf = {h : Ki.Yes(few(Nv.Arity.app(Nv.Term.arity(f)), alen(xs)))}
          By.bool.of(Te.takes.head(f), b3 => Ki.No(is_leaf(W.WP.app(b3, W.WP(f, e, ys), t, e, xs))), eb => no_leaf(f, e, ys, {\{Some: \{Succ: m2 => h3 => h3; \{Zero: h3 => Ki.lt.zero(Ki.Yes(few(Some{0n}, 1n+alen(xs))), alen(xs), h3); \{}}}; \{None: h3 => {==}; \{}}} : @n2: Maybe<&2, Nat> -> @h3: Ki.Yes(few(Nv.Arity.app(n2), alen(xs))) -> Ki.Yes(few(n2, 1n+alen(xs)))}(Nv.Term.arity(f), hf)), eb => Ki.lt.zero(Ki.No(True{}), alen(xs), (%ar.zero(f, eb) : Ki.Yes(few(Nv.Arity.app(_), alen(xs))); hf : Ki.Yes(few(Some{0n}, alen(xs))))))
        case Bk.Term.Ref{_}:
          Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
        case Bk.Term.Ann{_, _}:
          Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
        case Bk.Term.Let{_, _, _}:
          Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
        case Bk.Term.Typ{_}:
          Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
        case Bk.Term.Min{_, _}:
          Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
        case Bk.Term.All{_, _, _}:
          Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
        case Bk.Term.Lam{_, _}:
          Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
        case Bk.Term.App{_, _, _}:
          Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
        case Bk.Term.Sig{_, _, _}:
          Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
        case Bk.Term.Tup{_, _, _}:
          Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
        case Bk.Term.Prj{_}:
          Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
        case Bk.Term.Enu{_}:
          Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
        case Bk.Term.Lab{_}:
          Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
        case Bk.Term.Mat{_, _, _}:
          Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
        case Bk.Term.Efq{}:
          Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
        case Bk.Term.Eql{_, _, _}:
          Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
        case Bk.Term.Rfl{}:
          Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
        case Bk.Term.Rwt{_, _, _}:
          Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
    case Bk.Term.Efq{}:
      match xs:
        case Nil{}:
          {==}
        case Con{_, _}:
          {==}
    case Bk.Term.Var{_}:
      Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
    case Bk.Term.Ref{_}:
      Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
    case Bk.Term.Ann{_, _}:
      Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
    case Bk.Term.Let{_, _, _}:
      Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
    case Bk.Term.Typ{_}:
      Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
    case Bk.Term.Min{_, _}:
      Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
    case Bk.Term.All{_, _, _}:
      Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
    case Bk.Term.Sig{_, _, _}:
      Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
    case Bk.Term.Tup{_, _, _}:
      Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
    case Bk.Term.Enu{_}:
      Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
    case Bk.Term.Lab{_}:
      Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
    case Bk.Term.Eql{_, _, _}:
      Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
    case Bk.Term.Rfl{}:
      Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
    case Bk.Term.Rwt{_, _, _}:
      Ki.lt.zero(no.is_leaf(t, e, xs), alen(xs), h)
