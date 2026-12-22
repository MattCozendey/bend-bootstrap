# Naive: a walk with too few arguments
# ====================================
#
# With fewer arguments than Term.arity says, a walk ends at no leaf.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../impl.bend as Nv
import ./kit.bend as K
import ./walk.bend as W

def is_leaf(w: W.WR) -> Bool:
  match w:
    case W.WR.leaf{_, _, _}:
      True{}
    case _:
      False{}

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

def lt0(-G: Type, l: Nat, h: {Nat.is_lt(l, 0n) == True{} : Bool}) -> G:
  match l:
    case 0n:
      K.ff(G, h)
    case 1n+_:
      K.ff(G, h)

def lt1(-G: Type, l: Nat, h: {Nat.is_lt(1n+l, 1n) == True{} : Bool}) -> G:
  lt0(G, l, h)

def lt.min(l: Nat, x: Nat, y: Nat, h: {Nat.is_lt(l, Nat.min(x, y)) == True{} : Bool}) ->
  K.P2({Nat.is_lt(l, x) == True{} : Bool}, {Nat.is_lt(l, y) == True{} : Bool}):
  match l x y:
    case +l0 0n +y0:
      lt0(K.P2({Nat.is_lt(l0, 0n) == True{} : Bool}, {Nat.is_lt(l0, y0) == True{} : Bool}), l0, h)
    case +l0 1n++x0 0n:
      lt0(K.P2({Nat.is_lt(l0, 1n+x0) == True{} : Bool}, {Nat.is_lt(l0, 0n) == True{} : Bool}), l0, h)
    case 0n 1n+_ 1n+_:
      ({==}, {==})
    case 1n+l0 1n+x0 1n+y0:
      lt.min(l0, x0, y0, h)

def few.lam(n: Maybe<&2, Nat>, l: Nat, h: {few(Nv.Arity.lam(n), 1n+l) == True{} : Bool}) -> {few(n, l) == True{} : Bool}:
  match n:
    case Some{m}:
      h
    case None{}:
      {==}

def few.prj(n: Maybe<&2, Nat>, +l: Nat, h: {few(Nv.Arity.prj(n), 1n+l) == True{} : Bool}) -> {few(n, 2n+l) == True{} : Bool}:
  match n:
    case Some{2n+m}:
      h
    case Some{0n}:
      lt1({few(Some{0n}, 2n+l) == True{} : Bool}, l, h)
    case Some{1n}:
      lt1({few(Some{1n}, 2n+l) == True{} : Bool}, l, h)
    case None{}:
      {==}

def few.hit(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>, +l: Nat, h: {few(Nv.Arity.mat(a, b), 1n+l) == True{} : Bool}) -> {few(a, l) == True{} : Bool}:
  match a b:
    case Some{+x} Some{0n}:
      lt1({Nat.is_lt(l, x) == True{} : Bool}, l, h)
    case Some{+x} Some{1n++y}:
      K.p2.fst({Nat.is_lt(l, x) == True{} : Bool}, {Nat.is_lt(l, y) == True{} : Bool}, lt.min(l, x, y, h))
    case Some{+x} None{}:
      h
    case None{} b0:
      {==}

def few.miss(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>, +l: Nat, h: {few(Nv.Arity.mat(a, b), 1n+l) == True{} : Bool}) -> {few(b, 1n+l) == True{} : Bool}:
  match a b:
    case Some{+x} Some{0n}:
      lt1({few(Some{0n}, 1n+l) == True{} : Bool}, l, h)
    case Some{+x} Some{1n++y}:
      K.p2.snd({Nat.is_lt(l, x) == True{} : Bool}, {Nat.is_lt(l, y) == True{} : Bool}, lt.min(l, x, y, h))
    case Some{+x} None{}:
      {==}
    case None{} Some{0n}:
      lt1({few(Some{0n}, 1n+l) == True{} : Bool}, l, h)
    case None{} Some{1n++y}:
      h
    case None{} None{}:
      {==}

def few.app(n: Maybe<&2, Nat>, +l: Nat, h: {few(Nv.Arity.app(n), l) == True{} : Bool}) -> {few(n, 1n+l) == True{} : Bool}:
  match n:
    case Some{1n+m}:
      h
    case Some{0n}:
      lt0({few(Some{0n}, 1n+l) == True{} : Bool}, l, h)
    case None{}:
      {==}

# a term whose head is no node takes no argument
def ar.zero(t: Bk.Term, h: {El.Term.takes(El.Term.head(t)) == False{} : Bool}) -> {Nv.Term.arity(t) == Some{0n} : Maybe<&2, Nat>}:
  match t:
    case Bk.Term.App{q, f, x}:
      match x:
        case Bk.Term.Var{v}:
          Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, n => Nv.Arity.app(n), Nv.Term.arity(f), Some{0n}, ar.zero(f, h))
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
    case Bk.Term.Lam{q, b}:
      K.ft({Nv.Term.arity(Bk.Term.Lam{q, b}) == Some{0n} : Maybe<&2, Nat>}, h)
    case Bk.Term.Prj{b}:
      K.ft({Nv.Term.arity(Bk.Term.Prj{b}) == Some{0n} : Maybe<&2, Nat>}, h)
    case Bk.Term.Mat{k, a, b}:
      K.ft({Nv.Term.arity(Bk.Term.Mat{k, a, b}) == Some{0n} : Maybe<&2, Nat>}, h)
    case Bk.Term.Efq{}:
      K.ft({Nv.Term.arity(Bk.Term.Efq{}) == Some{0n} : Maybe<&2, Nat>}, h)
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

def nl.if(b: Bool, r: W.WR, h: {is_leaf(r) == False{} : Bool}) -> {is_leaf(W.WP.if(b, r)) == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def nl.pick(b: Bool, r: W.WR, s: W.WR, h: {is_leaf(r) == False{} : Bool}, g: {is_leaf(s) == False{} : Bool}) -> {is_leaf(W.WP.pick(b, r, s)) == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      g

def nl.app(+b: Bool, -r: W.WR, +f: Bk.Term, -u: Bk.Term, -e: List<&2, Bk.Term>, -ys: List<&2, El.Arg>, +l: Nat,
  eb: {El.Term.takes(El.Term.head(f)) == b : Bool}, h: {is_leaf(r) == False{} : Bool}, hf: {few(Nv.Arity.app(Nv.Term.arity(f)), l) == True{} : Bool}) ->
  {is_leaf(W.WP.app(b, r, u, e, ys)) == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      lt0({True{} == False{} : Bool}, l, (%ar.zero(f, eb) : {few(Nv.Arity.app(_), l) == True{} : Bool}; hf : {few(Some{0n}, l) == True{} : Bool}))

def no_leaf(+t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, h: {few(Nv.Term.arity(t), alen(xs)) == True{} : Bool}) -> {is_leaf(W.WP(t, e, xs)) == False{} : Bool}:
  match t:
    case Bk.Term.Lam{+p, +f}:
      match xs:
        case Nil{}:
          {==}
        case Con{El.Arg{+q, +x}, +rest}:
          nl.if(El.Quan.binds(p, q, x), W.WP(f, Con{x, e}, rest), no_leaf(f, Con{x, e}, rest, few.lam(Nv.Term.arity(f), alen(rest), h)))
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
              +ys = {Con{El.Arg{q, Bk.Term.Lab{j}}, rest} : List<&2, El.Arg>}
              +hf = {h : {few(Nv.Arity.mat(Nv.Term.arity(a), Nv.Term.arity(m)), 1n+alen(rest)) == True{} : Bool}}
              nl.if(El.Quan.live(q), W.WP.pick(Sd.Name.is_eq(j, k), W.WP(a, e, rest), W.WP(m, e, ys)),
                nl.pick(Sd.Name.is_eq(j, k), W.WP(a, e, rest), W.WP(m, e, ys),
                  no_leaf(a, e, rest, few.hit(Nv.Term.arity(a), Nv.Term.arity(m), alen(rest), hf)),
                  no_leaf(m, e, ys, few.miss(Nv.Term.arity(a), Nv.Term.arity(m), alen(rest), hf))))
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
          +hf = {h : {few(Nv.Arity.app(Nv.Term.arity(f)), alen(xs)) == True{} : Bool}}
          nl.app(El.Term.takes(El.Term.head(f)), W.WP(f, e, ys), f, Bk.Term.App{q, f, Bk.Term.Var{v}}, e, xs, alen(xs), {==},
            no_leaf(f, e, ys, few.app(Nv.Term.arity(f), alen(xs), hf)), hf)
        case Bk.Term.Ref{z0}:
          lt0({is_leaf(W.WP(Bk.Term.App{q, f, Bk.Term.Ref{z0}}, e, xs)) == False{} : Bool}, alen(xs), h)
        case Bk.Term.Ann{z0, z1}:
          lt0({is_leaf(W.WP(Bk.Term.App{q, f, Bk.Term.Ann{z0, z1}}, e, xs)) == False{} : Bool}, alen(xs), h)
        case Bk.Term.Let{z0, z1, z2}:
          lt0({is_leaf(W.WP(Bk.Term.App{q, f, Bk.Term.Let{z0, z1, z2}}, e, xs)) == False{} : Bool}, alen(xs), h)
        case Bk.Term.Typ{z0}:
          lt0({is_leaf(W.WP(Bk.Term.App{q, f, Bk.Term.Typ{z0}}, e, xs)) == False{} : Bool}, alen(xs), h)
        case Bk.Term.Min{z0, z1}:
          lt0({is_leaf(W.WP(Bk.Term.App{q, f, Bk.Term.Min{z0, z1}}, e, xs)) == False{} : Bool}, alen(xs), h)
        case Bk.Term.All{z0, z1, z2}:
          lt0({is_leaf(W.WP(Bk.Term.App{q, f, Bk.Term.All{z0, z1, z2}}, e, xs)) == False{} : Bool}, alen(xs), h)
        case Bk.Term.Lam{z0, z1}:
          lt0({is_leaf(W.WP(Bk.Term.App{q, f, Bk.Term.Lam{z0, z1}}, e, xs)) == False{} : Bool}, alen(xs), h)
        case Bk.Term.App{z0, z1, z2}:
          lt0({is_leaf(W.WP(Bk.Term.App{q, f, Bk.Term.App{z0, z1, z2}}, e, xs)) == False{} : Bool}, alen(xs), h)
        case Bk.Term.Sig{z0, z1, z2}:
          lt0({is_leaf(W.WP(Bk.Term.App{q, f, Bk.Term.Sig{z0, z1, z2}}, e, xs)) == False{} : Bool}, alen(xs), h)
        case Bk.Term.Tup{z0, z1, z2}:
          lt0({is_leaf(W.WP(Bk.Term.App{q, f, Bk.Term.Tup{z0, z1, z2}}, e, xs)) == False{} : Bool}, alen(xs), h)
        case Bk.Term.Prj{z0}:
          lt0({is_leaf(W.WP(Bk.Term.App{q, f, Bk.Term.Prj{z0}}, e, xs)) == False{} : Bool}, alen(xs), h)
        case Bk.Term.Enu{z0}:
          lt0({is_leaf(W.WP(Bk.Term.App{q, f, Bk.Term.Enu{z0}}, e, xs)) == False{} : Bool}, alen(xs), h)
        case Bk.Term.Lab{z0}:
          lt0({is_leaf(W.WP(Bk.Term.App{q, f, Bk.Term.Lab{z0}}, e, xs)) == False{} : Bool}, alen(xs), h)
        case Bk.Term.Mat{z0, z1, z2}:
          lt0({is_leaf(W.WP(Bk.Term.App{q, f, Bk.Term.Mat{z0, z1, z2}}, e, xs)) == False{} : Bool}, alen(xs), h)
        case Bk.Term.Efq{}:
          lt0({is_leaf(W.WP(Bk.Term.App{q, f, Bk.Term.Efq{}}, e, xs)) == False{} : Bool}, alen(xs), h)
        case Bk.Term.Eql{z0, z1, z2}:
          lt0({is_leaf(W.WP(Bk.Term.App{q, f, Bk.Term.Eql{z0, z1, z2}}, e, xs)) == False{} : Bool}, alen(xs), h)
        case Bk.Term.Rfl{}:
          lt0({is_leaf(W.WP(Bk.Term.App{q, f, Bk.Term.Rfl{}}, e, xs)) == False{} : Bool}, alen(xs), h)
        case Bk.Term.Rwt{z0, z1, z2}:
          lt0({is_leaf(W.WP(Bk.Term.App{q, f, Bk.Term.Rwt{z0, z1, z2}}, e, xs)) == False{} : Bool}, alen(xs), h)
    case Bk.Term.Efq{}:
      match xs:
        case Nil{}:
          {==}
        case Con{_, _}:
          {==}
    case Bk.Term.Var{z0}:
      lt0({is_leaf(W.WP(Bk.Term.Var{z0}, e, xs)) == False{} : Bool}, alen(xs), h)
    case Bk.Term.Ref{z0}:
      lt0({is_leaf(W.WP(Bk.Term.Ref{z0}, e, xs)) == False{} : Bool}, alen(xs), h)
    case Bk.Term.Ann{z0, z1}:
      lt0({is_leaf(W.WP(Bk.Term.Ann{z0, z1}, e, xs)) == False{} : Bool}, alen(xs), h)
    case Bk.Term.Let{z0, z1, z2}:
      lt0({is_leaf(W.WP(Bk.Term.Let{z0, z1, z2}, e, xs)) == False{} : Bool}, alen(xs), h)
    case Bk.Term.Typ{z0}:
      lt0({is_leaf(W.WP(Bk.Term.Typ{z0}, e, xs)) == False{} : Bool}, alen(xs), h)
    case Bk.Term.Min{z0, z1}:
      lt0({is_leaf(W.WP(Bk.Term.Min{z0, z1}, e, xs)) == False{} : Bool}, alen(xs), h)
    case Bk.Term.All{z0, z1, z2}:
      lt0({is_leaf(W.WP(Bk.Term.All{z0, z1, z2}, e, xs)) == False{} : Bool}, alen(xs), h)
    case Bk.Term.Sig{z0, z1, z2}:
      lt0({is_leaf(W.WP(Bk.Term.Sig{z0, z1, z2}, e, xs)) == False{} : Bool}, alen(xs), h)
    case Bk.Term.Tup{z0, z1, z2}:
      lt0({is_leaf(W.WP(Bk.Term.Tup{z0, z1, z2}, e, xs)) == False{} : Bool}, alen(xs), h)
    case Bk.Term.Enu{z0}:
      lt0({is_leaf(W.WP(Bk.Term.Enu{z0}, e, xs)) == False{} : Bool}, alen(xs), h)
    case Bk.Term.Lab{z0}:
      lt0({is_leaf(W.WP(Bk.Term.Lab{z0}, e, xs)) == False{} : Bool}, alen(xs), h)
    case Bk.Term.Eql{z0, z1, z2}:
      lt0({is_leaf(W.WP(Bk.Term.Eql{z0, z1, z2}, e, xs)) == False{} : Bool}, alen(xs), h)
    case Bk.Term.Rfl{}:
      lt0({is_leaf(W.WP(Bk.Term.Rfl{}, e, xs)) == False{} : Bool}, alen(xs), h)
    case Bk.Term.Rwt{z0, z1, z2}:
      lt0({is_leaf(W.WP(Bk.Term.Rwt{z0, z1, z2}, e, xs)) == False{} : Bool}, alen(xs), h)
