# compiler: layer B6, the proofs of am/spec.bend
# ==============================================
#
# One def per law of am/spec.bend. am.ok splits by AM.move's cases, one
# helper per move; each is a short term argument from Eval's facts (a value
# has no step; a focus with no step that is no value makes its frames' term
# so), canon/spec.bend's laws, and am.walk_eval for the calls.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../canon/spec.bend as C
import ../canon/impl.bend as CP
import ./spec.bend as A

# Kit
# ---

def am.bool.t(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def am.ff(-G: Type, e: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, (%e : am.bool.t(_); Unit{}))

def am.ft(-G: Type, e: {True{} == False{} : Bool}) -> G:
  am.ff(G, Equal.sym(Bool, True{}, False{}, e))

def am.and.l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def am.and.r(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      am.ff({b == True{} : Bool}, h)

def am.and.i(a: Bool, -b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      hb
    case False{}:
      am.ff({Bool.and(False{}, b) == True{} : Bool}, ha)

def am.and.f(a: Bool, -b: Bool, h: {b == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def am.or.l(a: Bool, -b: Bool, ha: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      am.ff({Bool.or(False{}, b) == True{} : Bool}, ha)

def am.or.r(a: Bool, -b: Bool, hb: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      hb

def am.imp.app(a: Bool, -b: Bool, h: {Bool.or(Bool.not(a), b) == True{} : Bool}, ha: {a == True{} : Bool}) ->
  {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      am.ff({b == True{} : Bool}, ha)

def am.opt.tag(r: Maybe<Bk.Term>) -> Bool:
  match r:
    case Some{_}:
      True{}
    case None{}:
      False{}

def am.sm.ne(-u: Bk.Term, e: {Some{u} == None{} : Maybe<Bk.Term>}) -> Empty:
  am.ft(Empty, Equal.cong(Maybe<Bk.Term>, Bool, am.opt.tag, Some{u}, None{}, e))

def am.bool.back(b: Bool, -x: Bool, -y: Bool, eb: {x == b : Bool}, more: {x == False{} : Bool} -> {y == False{} : Bool},
  hy: {y == True{} : Bool}) -> {x == True{} : Bool}:
  match b:
    case True{}:
      eb
    case False{}:
      am.ff({x == True{} : Bool}, Equal.trans(Bool, False{}, y, True{}, Equal.sym(Bool, y, False{}, more(eb)), hy))

# Nat helpers
# -----------

def am.nat.add_zero(+a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 0n), p, am.nat.add_zero(p))

def am.nat.add_succ(+a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 1n+b), 1n+Nat.add(p, b), am.nat.add_succ(p, b))

def am.nat.lt_self(+d: Nat) -> {Nat.is_lt(d, d) == False{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      am.nat.lt_self(p)

def am.nat.lt_zero(+a: Nat) -> {Nat.is_lt(a, 0n) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      {==}

def am.nat.lt_add_r(+a: Nat, +b: Nat, +k: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(a, Nat.add(b, k)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      am.ff({Nat.is_lt(0n, k) == True{} : Bool}, h)
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      am.ff({Nat.is_lt(1n+ap, k) == True{} : Bool}, h)
    case 1n+ap 1n+bp:
      am.nat.lt_add_r(ap, bp, k, h)

def am.nat.lt_add_both(+a: Nat, +b: Nat, +k: Nat) ->
  {Nat.is_lt(Nat.add(a, k), Nat.add(b, k)) == Nat.is_lt(a, b) : Bool}:
  match k:
    case 0n:
      %Equal.sym(Nat, Nat.add(a, 0n), a, am.nat.add_zero(a)) :
        {Nat.is_lt(_, Nat.add(b, 0n)) == Nat.is_lt(a, b) : Bool}
      %Equal.sym(Nat, Nat.add(b, 0n), b, am.nat.add_zero(b)) :
        {Nat.is_lt(a, _) == Nat.is_lt(a, b) : Bool}
      {==}
    case 1n+kp:
      %Equal.sym(Nat, Nat.add(a, 1n+kp), 1n+Nat.add(a, kp), am.nat.add_succ(a, kp)) :
        {Nat.is_lt(_, Nat.add(b, 1n+kp)) == Nat.is_lt(a, b) : Bool}
      %Equal.sym(Nat, Nat.add(b, 1n+kp), 1n+Nat.add(b, kp), am.nat.add_succ(b, kp)) :
        {Nat.is_lt(1n+Nat.add(a, kp), _) == Nat.is_lt(a, b) : Bool}
      am.nat.lt_add_both(a, b, kp)

# List and term projections
# -------------------------

def am.list.is_nil(-A: Data, xs: List<&2, A>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def am.list.head(-A: Data, d: A, xs: List<&2, A>) -> A:
  match xs:
    case Nil{}:
      d
    case Con{x, _}:
      x

def am.list.tail(-A: Data, xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, r}:
      r

def am.list.nil_con(-A: Data, -G: Type, -x: A, -xs: List<&2, A>,
  e: {Nil{} == Con{x, xs} : List<&2, A>}) -> G:
  am.ft(G, Equal.cong(List<&2, A>, Bool, l => am.list.is_nil(A, l), Nil{}, Con{x, xs}, e))

def am.list.con_nil(-A: Data, -G: Type, -x: A, -xs: List<&2, A>,
  e: {Con{x, xs} == Nil{} : List<&2, A>}) -> G:
  am.ff(G, Equal.cong(List<&2, A>, Bool, l => am.list.is_nil(A, l), Con{x, xs}, Nil{}, e))

def am.list.con_hd(-A: Data, +x: A, +y: A, -xr: List<&2, A>, -yr: List<&2, A>,
  e: {Con{x, xr} == Con{y, yr} : List<&2, A>}) -> {x == y : A}:
  Equal.cong(List<&2, A>, A, l => am.list.head(A, x, l), Con{x, xr}, Con{y, yr}, e)

def am.list.con_tl(-A: Data, -x: A, -y: A, -xr: List<&2, A>, -yr: List<&2, A>,
  e: {Con{x, xr} == Con{y, yr} : List<&2, A>}) -> {xr == yr : List<&2, A>}:
  Equal.cong(List<&2, A>, List<&2, A>, l => am.list.tail(A, l), Con{x, xr}, Con{y, yr}, e)

def am.arg.q(a: El.Arg) -> Bk.Quan:
  match a:
    case El.Arg{q, _}:
      q

def am.arg.x(a: El.Arg) -> Bk.Term:
  match a:
    case El.Arg{_, x}:
      x

def am.ag.t(a: A.Ag) -> Bk.Term:
  match a:
    case A.Ag{_, _, t}:
      t

def am.tup.tag(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Tup{_, _, _}:
      True{}
    case _:
      False{}

def am.tup.q(t: Bk.Term) -> Bk.Quan:
  match t:
    case Bk.Term.Tup{q, _, _}:
      q
    case _:
      Bk.Quan.Q0{}

def am.tup.a(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, a, _}:
      a
    case _:
      Bk.Term.Efq{}

def am.tup.b(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, _, b}:
      b
    case _:
      Bk.Term.Efq{}

def am.tup.tag_canon(+t: Bk.Term) -> {am.tup.tag(C.Canon.term(t, 0n)) == am.tup.tag(t) : Bool}:
  match t:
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

def am.lab.tag(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lab{_}:
      True{}
    case _:
      False{}

def am.lab.k(t: Bk.Term) -> List<&2, Word(8n)>:
  match t:
    case Bk.Term.Lab{k}:
      k
    case _:
      Nil{}

def am.lab.tag_canon(+t: Bk.Term) -> {am.lab.tag(C.Canon.term(t, 0n)) == am.lab.tag(t) : Bool}:
  match t:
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

# Law 2: am.walk_eval
# -------------------

def am.env.map(e: List<&2, Bk.Term>) -> List<&2, Bk.Term>:
  match e:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{C.Canon.term(x, 0n), am.env.map(rest)}

def am.args.map(xs: List<&2, El.Arg>) -> List<&2, El.Arg>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{El.Arg{q, x}, rest}:
      Con{El.Arg{q, C.Canon.term(x, 0n)}, am.args.map(rest)}

def am.shift.canon.var(lt: Bool, +i: Nat, +k: Nat, +c: Nat, +e: {Nat.is_lt(i, c) == lt : Bool}) ->
  {C.Canon.var(Nat.is_lt(El.Term.shift.at(lt, i, k), Nat.add(c, k)), El.Term.shift.at(lt, i, k), Nat.add(c, k)) ==
   El.Term.shift.at(Nat.is_lt(C.Canon.var(lt, i, c), c), C.Canon.var(lt, i, c), k) : Nat}:
  match lt:
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(i, Nat.add(c, k)), True{}, am.nat.lt_add_r(i, c, k, e)) :
        {C.Canon.var(_, i, Nat.add(c, k)) == El.Term.shift.at(Nat.is_lt(i, c), i, k) : Nat}
      %Equal.sym(Bool, Nat.is_lt(i, c), True{}, e) :
        {i == El.Term.shift.at(_, i, k) : Nat}
      {==}
    case False{}:
      %Equal.sym(Bool, Nat.is_lt(Nat.add(i, k), Nat.add(c, k)), False{},
        Equal.trans(Bool, Nat.is_lt(Nat.add(i, k), Nat.add(c, k)), Nat.is_lt(i, c), False{},
          am.nat.lt_add_both(i, c, k), e)) :
        {C.Canon.var(_, Nat.add(i, k), Nat.add(c, k)) == El.Term.shift.at(Nat.is_lt(c, c), c, k) : Nat}
      %Equal.sym(Bool, Nat.is_lt(c, c), False{}, am.nat.lt_self(c)) :
        {Nat.add(c, k) == El.Term.shift.at(_, c, k) : Nat}
      {==}

def am.shift.canon(+t: Bk.Term, +k: Nat, +c: Nat) ->
  {C.Canon.term(El.Term.shift(t, k, c), Nat.add(c, k)) == El.Term.shift(C.Canon.term(t, c), k, c) : Bk.Term}:
  match t:
    case Bk.Term.Var{+i}:
      Equal.cong(Nat, Bk.Term, n => Bk.Term.Var{n},
        C.Canon.var(Nat.is_lt(El.Term.shift.at(Nat.is_lt(i, c), i, k), Nat.add(c, k)),
          El.Term.shift.at(Nat.is_lt(i, c), i, k), Nat.add(c, k)),
        El.Term.shift.at(Nat.is_lt(C.Canon.var(Nat.is_lt(i, c), i, c), c), C.Canon.var(Nat.is_lt(i, c), i, c), k),
        am.shift.canon.var(Nat.is_lt(i, c), i, k, c, {==}))
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{x, T}:
      %am.shift.canon(x, k, c) :
        {Bk.Term.Ann{C.Canon.term(El.Term.shift(x, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(T, k, c), Nat.add(c, k))} ==
         Bk.Term.Ann{_, El.Term.shift(C.Canon.term(T, c), k, c)} : Bk.Term}
      %am.shift.canon(T, k, c) :
        {Bk.Term.Ann{C.Canon.term(El.Term.shift(x, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(T, k, c), Nat.add(c, k))} ==
         Bk.Term.Ann{C.Canon.term(El.Term.shift(x, k, c), Nat.add(c, k)), _} : Bk.Term}
      {==}
    case Bk.Term.Let{q, v, f}:
      %am.shift.canon(v, k, c) :
        {Bk.Term.Let{q, C.Canon.term(El.Term.shift(v, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(f, k, 1n+c), 1n+Nat.add(c, k))} ==
         Bk.Term.Let{q, _, El.Term.shift(C.Canon.term(f, 1n+c), k, 1n+c)} : Bk.Term}
      %am.shift.canon(f, k, 1n+c) :
        {Bk.Term.Let{q, C.Canon.term(El.Term.shift(v, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(f, k, 1n+c), 1n+Nat.add(c, k))} ==
         Bk.Term.Let{q, C.Canon.term(El.Term.shift(v, k, c), Nat.add(c, k)), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{q}:
      %am.shift.canon(q, k, c) : {Bk.Term.Typ{C.Canon.term(El.Term.shift(q, k, c), Nat.add(c, k))} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{a, b}:
      %am.shift.canon(a, k, c) :
        {Bk.Term.Min{C.Canon.term(El.Term.shift(a, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(b, k, c), Nat.add(c, k))} ==
         Bk.Term.Min{_, El.Term.shift(C.Canon.term(b, c), k, c)} : Bk.Term}
      %am.shift.canon(b, k, c) :
        {Bk.Term.Min{C.Canon.term(El.Term.shift(a, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(b, k, c), Nat.add(c, k))} ==
         Bk.Term.Min{C.Canon.term(El.Term.shift(a, k, c), Nat.add(c, k)), _} : Bk.Term}
      {==}
    case Bk.Term.All{q, A, B}:
      %am.shift.canon(A, k, c) :
        {Bk.Term.All{q, C.Canon.term(El.Term.shift(A, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(B, k, 1n+c), 1n+Nat.add(c, k))} ==
         Bk.Term.All{q, _, El.Term.shift(C.Canon.term(B, 1n+c), k, 1n+c)} : Bk.Term}
      %am.shift.canon(B, k, 1n+c) :
        {Bk.Term.All{q, C.Canon.term(El.Term.shift(A, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(B, k, 1n+c), 1n+Nat.add(c, k))} ==
         Bk.Term.All{q, C.Canon.term(El.Term.shift(A, k, c), Nat.add(c, k)), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{q, f}:
      %am.shift.canon(f, k, 1n+c) : {Bk.Term.Lam{q, C.Canon.term(El.Term.shift(f, k, 1n+c), 1n+Nat.add(c, k))} == Bk.Term.Lam{q, _} : Bk.Term}
      {==}
    case Bk.Term.App{q, f, x}:
      %am.shift.canon(f, k, c) :
        {Bk.Term.App{q, C.Canon.term(El.Term.shift(f, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(x, k, c), Nat.add(c, k))} ==
         Bk.Term.App{q, _, El.Term.shift(C.Canon.term(x, c), k, c)} : Bk.Term}
      %am.shift.canon(x, k, c) :
        {Bk.Term.App{q, C.Canon.term(El.Term.shift(f, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(x, k, c), Nat.add(c, k))} ==
         Bk.Term.App{q, C.Canon.term(El.Term.shift(f, k, c), Nat.add(c, k)), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{q, A, B}:
      %am.shift.canon(A, k, c) :
        {Bk.Term.Sig{q, C.Canon.term(El.Term.shift(A, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(B, k, 1n+c), 1n+Nat.add(c, k))} ==
         Bk.Term.Sig{q, _, El.Term.shift(C.Canon.term(B, 1n+c), k, 1n+c)} : Bk.Term}
      %am.shift.canon(B, k, 1n+c) :
        {Bk.Term.Sig{q, C.Canon.term(El.Term.shift(A, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(B, k, 1n+c), 1n+Nat.add(c, k))} ==
         Bk.Term.Sig{q, C.Canon.term(El.Term.shift(A, k, c), Nat.add(c, k)), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{q, a, b}:
      %am.shift.canon(a, k, c) :
        {Bk.Term.Tup{q, C.Canon.term(El.Term.shift(a, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(b, k, c), Nat.add(c, k))} ==
         Bk.Term.Tup{q, _, El.Term.shift(C.Canon.term(b, c), k, c)} : Bk.Term}
      %am.shift.canon(b, k, c) :
        {Bk.Term.Tup{q, C.Canon.term(El.Term.shift(a, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(b, k, c), Nat.add(c, k))} ==
         Bk.Term.Tup{q, C.Canon.term(El.Term.shift(a, k, c), Nat.add(c, k)), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{h}:
      %am.shift.canon(h, k, c) : {Bk.Term.Prj{C.Canon.term(El.Term.shift(h, k, c), Nat.add(c, k))} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{r, h, m}:
      %am.shift.canon(h, k, c) :
        {Bk.Term.Mat{r, C.Canon.term(El.Term.shift(h, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(m, k, c), Nat.add(c, k))} ==
         Bk.Term.Mat{r, _, El.Term.shift(C.Canon.term(m, c), k, c)} : Bk.Term}
      %am.shift.canon(m, k, c) :
        {Bk.Term.Mat{r, C.Canon.term(El.Term.shift(h, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(m, k, c), Nat.add(c, k))} ==
         Bk.Term.Mat{r, C.Canon.term(El.Term.shift(h, k, c), Nat.add(c, k)), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a, b, T}:
      %am.shift.canon(a, k, c) :
        {Bk.Term.Eql{C.Canon.term(El.Term.shift(a, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(b, k, c), Nat.add(c, k)),
          C.Canon.term(El.Term.shift(T, k, c), Nat.add(c, k))} ==
         Bk.Term.Eql{_, El.Term.shift(C.Canon.term(b, c), k, c), El.Term.shift(C.Canon.term(T, c), k, c)} : Bk.Term}
      %am.shift.canon(b, k, c) :
        {Bk.Term.Eql{C.Canon.term(El.Term.shift(a, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(b, k, c), Nat.add(c, k)),
          C.Canon.term(El.Term.shift(T, k, c), Nat.add(c, k))} ==
         Bk.Term.Eql{C.Canon.term(El.Term.shift(a, k, c), Nat.add(c, k)), _, El.Term.shift(C.Canon.term(T, c), k, c)} : Bk.Term}
      %am.shift.canon(T, k, c) :
        {Bk.Term.Eql{C.Canon.term(El.Term.shift(a, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(b, k, c), Nat.add(c, k)),
          C.Canon.term(El.Term.shift(T, k, c), Nat.add(c, k))} ==
         Bk.Term.Eql{C.Canon.term(El.Term.shift(a, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(b, k, c), Nat.add(c, k)), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{e, P, f}:
      %am.shift.canon(e, k, c) :
        {Bk.Term.Rwt{C.Canon.term(El.Term.shift(e, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(P, k, 2n+c), 2n+Nat.add(c, k)),
          C.Canon.term(El.Term.shift(f, k, c), Nat.add(c, k))} ==
         Bk.Term.Rwt{_, El.Term.shift(C.Canon.term(P, 2n+c), k, 2n+c), El.Term.shift(C.Canon.term(f, c), k, c)} : Bk.Term}
      %am.shift.canon(P, k, 2n+c) :
        {Bk.Term.Rwt{C.Canon.term(El.Term.shift(e, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(P, k, 2n+c), 2n+Nat.add(c, k)),
          C.Canon.term(El.Term.shift(f, k, c), Nat.add(c, k))} ==
         Bk.Term.Rwt{C.Canon.term(El.Term.shift(e, k, c), Nat.add(c, k)), _, El.Term.shift(C.Canon.term(f, c), k, c)} : Bk.Term}
      %am.shift.canon(f, k, c) :
        {Bk.Term.Rwt{C.Canon.term(El.Term.shift(e, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(P, k, 2n+c), 2n+Nat.add(c, k)),
          C.Canon.term(El.Term.shift(f, k, c), Nat.add(c, k))} ==
         Bk.Term.Rwt{C.Canon.term(El.Term.shift(e, k, c), Nat.add(c, k)), C.Canon.term(El.Term.shift(P, k, 2n+c), 2n+Nat.add(c, k)), _} : Bk.Term}
      {==}

def am.env_sub.rel(+e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +i: Nat,
  he: {am.env.map(e1) == am.env.map(e2) : List<&2, Bk.Term>}) ->
  {C.Canon.term(El.Env.sub(e1, i), 0n) == C.Canon.term(El.Env.sub(e2, i), 0n) : Bk.Term}:
  match e1 e2:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, yr}:
      am.list.nil_con(Bk.Term, {C.Canon.term(El.Env.sub(Nil{}, i), 0n) == C.Canon.term(El.Env.sub(Con{y, yr}, i), 0n) : Bk.Term},
        C.Canon.term(y, 0n), am.env.map(yr), he)
    case Con{x, xr} Nil{}:
      am.list.con_nil(Bk.Term, {C.Canon.term(El.Env.sub(Con{x, xr}, i), 0n) == C.Canon.term(El.Env.sub(Nil{}, i), 0n) : Bk.Term},
        C.Canon.term(x, 0n), am.env.map(xr), he)
    case Con{x, xr} Con{y, yr}:
      match i:
        case 0n:
          am.list.con_hd(Bk.Term, C.Canon.term(x, 0n), C.Canon.term(y, 0n), am.env.map(xr), am.env.map(yr), he)
        case 1n+j:
          am.env_sub.rel(xr, yr, j,
            am.list.con_tl(Bk.Term, C.Canon.term(x, 0n), C.Canon.term(y, 0n), am.env.map(xr), am.env.map(yr), he))

def am.local.canon(+e: List<&2, A.Ag>, +q: Bk.Quan, +v: Nat) ->
  {C.Canon.term(am.ag.t(A.AM.local(e, q, v)), 0n) == C.Canon.term(El.Env.sub(A.Ag.terms(e), v), 0n) : Bk.Term}:
  match e v:
    case Nil{} j:
      %Equal.sym(Bool, Nat.is_lt(j, 0n), False{}, am.nat.lt_zero(j)) :
        {Bk.Term.Var{0n} == Bk.Term.Var{C.Canon.var(_, j, 0n)} : Bk.Term}
      {==}
    case Con{A.Ag{_, _, t}, _} 0n:
      {==}
    case Con{A.Ag{_, _, _}, rest} 1n+j:
      am.local.canon(rest, q, j)

def am.local.arg_cons(+e: List<&2, A.Ag>, +q: Bk.Quan, +v: Nat, +ys: List<&2, A.Ag>) ->
  {A.Ag.args(Con{A.AM.local(e, q, v), ys}) == Con{El.Arg{q, am.ag.t(A.AM.local(e, q, v))}, A.Ag.args(ys)} : List<&2, El.Arg>}:
  match e v:
    case Nil{} _:
      {==}
    case Con{A.Ag{_, _, _}, _} 0n:
      {==}
    case Con{_, rest} 1n+j:
      am.local.arg_cons(rest, q, j, ys)

def am.lift.rel.at(lt: Bool, +k: Nat, +i: Nat, +e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>,
  he: {am.env.map(e1) == am.env.map(e2) : List<&2, Bk.Term>}) ->
  {C.Canon.term(El.Term.lift.at(lt, i, El.Term.shift(El.Env.sub(e1, Nat.sub(i, k)), k, 0n)), k) ==
   C.Canon.term(El.Term.lift.at(lt, i, El.Term.shift(El.Env.sub(e2, Nat.sub(i, k)), k, 0n)), k) : Bk.Term}:
  match lt:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Bk.Term,
        C.Canon.term(El.Term.shift(El.Env.sub(e1, Nat.sub(i, k)), k, 0n), k),
        El.Term.shift(C.Canon.term(El.Env.sub(e1, Nat.sub(i, k)), 0n), k, 0n),
        C.Canon.term(El.Term.shift(El.Env.sub(e2, Nat.sub(i, k)), k, 0n), k),
        am.shift.canon(El.Env.sub(e1, Nat.sub(i, k)), k, 0n),
        Equal.trans(Bk.Term,
          El.Term.shift(C.Canon.term(El.Env.sub(e1, Nat.sub(i, k)), 0n), k, 0n),
          El.Term.shift(C.Canon.term(El.Env.sub(e2, Nat.sub(i, k)), 0n), k, 0n),
          C.Canon.term(El.Term.shift(El.Env.sub(e2, Nat.sub(i, k)), k, 0n), k),
          Equal.cong(Bk.Term, Bk.Term, u => El.Term.shift(u, k, 0n),
            C.Canon.term(El.Env.sub(e1, Nat.sub(i, k)), 0n), C.Canon.term(El.Env.sub(e2, Nat.sub(i, k)), 0n),
            am.env_sub.rel(e1, e2, Nat.sub(i, k), he)),
          Equal.sym(Bk.Term,
            C.Canon.term(El.Term.shift(El.Env.sub(e2, Nat.sub(i, k)), k, 0n), k),
            El.Term.shift(C.Canon.term(El.Env.sub(e2, Nat.sub(i, k)), 0n), k, 0n),
            am.shift.canon(El.Env.sub(e2, Nat.sub(i, k)), k, 0n))))

def am.lift.rel(+k: Nat, +i: Nat, +e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>,
  he: {am.env.map(e1) == am.env.map(e2) : List<&2, Bk.Term>}) ->
  {C.Canon.term(El.Term.lift(e1, k, i), k) == C.Canon.term(El.Term.lift(e2, k, i), k) : Bk.Term}:
  match k:
    case 0n:
      am.env_sub.rel(e1, e2, i, he)
    case 1n+p:
      am.lift.rel.at(Nat.is_lt(i, 1n+p), 1n+p, i, e1, e2, he)

def am.subst.rel(+u: Bk.Term, +e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +k: Nat,
  +he: {am.env.map(e1) == am.env.map(e2) : List<&2, Bk.Term>}) ->
  {C.Canon.term(El.Term.subst(u, e1, k), k) == C.Canon.term(El.Term.subst(u, e2, k), k) : Bk.Term}:
  match u:
    case Bk.Term.Var{i}:
      am.lift.rel(k, i, e1, e2, he)
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{x, T}:
      %am.subst.rel(x, e1, e2, k, he) :
        {Bk.Term.Ann{C.Canon.term(El.Term.subst(x, e1, k), k), C.Canon.term(El.Term.subst(T, e1, k), k)} ==
         Bk.Term.Ann{_, C.Canon.term(El.Term.subst(T, e2, k), k)} : Bk.Term}
      %am.subst.rel(T, e1, e2, k, he) :
        {Bk.Term.Ann{C.Canon.term(El.Term.subst(x, e1, k), k), C.Canon.term(El.Term.subst(T, e1, k), k)} ==
         Bk.Term.Ann{C.Canon.term(El.Term.subst(x, e1, k), k), _} : Bk.Term}
      {==}
    case Bk.Term.Let{q, v, f}:
      %am.subst.rel(v, e1, e2, k, he) :
        {Bk.Term.Let{q, C.Canon.term(El.Term.subst(v, e1, k), k), C.Canon.term(El.Term.subst(f, e1, 1n+k), 1n+k)} ==
         Bk.Term.Let{q, _, C.Canon.term(El.Term.subst(f, e2, 1n+k), 1n+k)} : Bk.Term}
      %am.subst.rel(f, e1, e2, 1n+k, he) :
        {Bk.Term.Let{q, C.Canon.term(El.Term.subst(v, e1, k), k), C.Canon.term(El.Term.subst(f, e1, 1n+k), 1n+k)} ==
         Bk.Term.Let{q, C.Canon.term(El.Term.subst(v, e1, k), k), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{q}:
      %am.subst.rel(q, e1, e2, k, he) : {Bk.Term.Typ{C.Canon.term(El.Term.subst(q, e1, k), k)} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{a, b}:
      %am.subst.rel(a, e1, e2, k, he) :
        {Bk.Term.Min{C.Canon.term(El.Term.subst(a, e1, k), k), C.Canon.term(El.Term.subst(b, e1, k), k)} ==
         Bk.Term.Min{_, C.Canon.term(El.Term.subst(b, e2, k), k)} : Bk.Term}
      %am.subst.rel(b, e1, e2, k, he) :
        {Bk.Term.Min{C.Canon.term(El.Term.subst(a, e1, k), k), C.Canon.term(El.Term.subst(b, e1, k), k)} ==
         Bk.Term.Min{C.Canon.term(El.Term.subst(a, e1, k), k), _} : Bk.Term}
      {==}
    case Bk.Term.All{q, A, B}:
      %am.subst.rel(A, e1, e2, k, he) :
        {Bk.Term.All{q, C.Canon.term(El.Term.subst(A, e1, k), k), C.Canon.term(El.Term.subst(B, e1, 1n+k), 1n+k)} ==
         Bk.Term.All{q, _, C.Canon.term(El.Term.subst(B, e2, 1n+k), 1n+k)} : Bk.Term}
      %am.subst.rel(B, e1, e2, 1n+k, he) :
        {Bk.Term.All{q, C.Canon.term(El.Term.subst(A, e1, k), k), C.Canon.term(El.Term.subst(B, e1, 1n+k), 1n+k)} ==
         Bk.Term.All{q, C.Canon.term(El.Term.subst(A, e1, k), k), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{q, f}:
      %am.subst.rel(f, e1, e2, 1n+k, he) : {Bk.Term.Lam{q, C.Canon.term(El.Term.subst(f, e1, 1n+k), 1n+k)} == Bk.Term.Lam{q, _} : Bk.Term}
      {==}
    case Bk.Term.App{q, f, x}:
      %am.subst.rel(f, e1, e2, k, he) :
        {Bk.Term.App{q, C.Canon.term(El.Term.subst(f, e1, k), k), C.Canon.term(El.Term.subst(x, e1, k), k)} ==
         Bk.Term.App{q, _, C.Canon.term(El.Term.subst(x, e2, k), k)} : Bk.Term}
      %am.subst.rel(x, e1, e2, k, he) :
        {Bk.Term.App{q, C.Canon.term(El.Term.subst(f, e1, k), k), C.Canon.term(El.Term.subst(x, e1, k), k)} ==
         Bk.Term.App{q, C.Canon.term(El.Term.subst(f, e1, k), k), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{q, A, B}:
      %am.subst.rel(A, e1, e2, k, he) :
        {Bk.Term.Sig{q, C.Canon.term(El.Term.subst(A, e1, k), k), C.Canon.term(El.Term.subst(B, e1, 1n+k), 1n+k)} ==
         Bk.Term.Sig{q, _, C.Canon.term(El.Term.subst(B, e2, 1n+k), 1n+k)} : Bk.Term}
      %am.subst.rel(B, e1, e2, 1n+k, he) :
        {Bk.Term.Sig{q, C.Canon.term(El.Term.subst(A, e1, k), k), C.Canon.term(El.Term.subst(B, e1, 1n+k), 1n+k)} ==
         Bk.Term.Sig{q, C.Canon.term(El.Term.subst(A, e1, k), k), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{q, a, b}:
      %am.subst.rel(a, e1, e2, k, he) :
        {Bk.Term.Tup{q, C.Canon.term(El.Term.subst(a, e1, k), k), C.Canon.term(El.Term.subst(b, e1, k), k)} ==
         Bk.Term.Tup{q, _, C.Canon.term(El.Term.subst(b, e2, k), k)} : Bk.Term}
      %am.subst.rel(b, e1, e2, k, he) :
        {Bk.Term.Tup{q, C.Canon.term(El.Term.subst(a, e1, k), k), C.Canon.term(El.Term.subst(b, e1, k), k)} ==
         Bk.Term.Tup{q, C.Canon.term(El.Term.subst(a, e1, k), k), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{h}:
      %am.subst.rel(h, e1, e2, k, he) : {Bk.Term.Prj{C.Canon.term(El.Term.subst(h, e1, k), k)} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{r, h, m}:
      %am.subst.rel(h, e1, e2, k, he) :
        {Bk.Term.Mat{r, C.Canon.term(El.Term.subst(h, e1, k), k), C.Canon.term(El.Term.subst(m, e1, k), k)} ==
         Bk.Term.Mat{r, _, C.Canon.term(El.Term.subst(m, e2, k), k)} : Bk.Term}
      %am.subst.rel(m, e1, e2, k, he) :
        {Bk.Term.Mat{r, C.Canon.term(El.Term.subst(h, e1, k), k), C.Canon.term(El.Term.subst(m, e1, k), k)} ==
         Bk.Term.Mat{r, C.Canon.term(El.Term.subst(h, e1, k), k), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a, b, T}:
      %am.subst.rel(a, e1, e2, k, he) :
        {Bk.Term.Eql{C.Canon.term(El.Term.subst(a, e1, k), k), C.Canon.term(El.Term.subst(b, e1, k), k),
          C.Canon.term(El.Term.subst(T, e1, k), k)} ==
         Bk.Term.Eql{_, C.Canon.term(El.Term.subst(b, e2, k), k), C.Canon.term(El.Term.subst(T, e2, k), k)} : Bk.Term}
      %am.subst.rel(b, e1, e2, k, he) :
        {Bk.Term.Eql{C.Canon.term(El.Term.subst(a, e1, k), k), C.Canon.term(El.Term.subst(b, e1, k), k),
          C.Canon.term(El.Term.subst(T, e1, k), k)} ==
         Bk.Term.Eql{C.Canon.term(El.Term.subst(a, e1, k), k), _, C.Canon.term(El.Term.subst(T, e2, k), k)} : Bk.Term}
      %am.subst.rel(T, e1, e2, k, he) :
        {Bk.Term.Eql{C.Canon.term(El.Term.subst(a, e1, k), k), C.Canon.term(El.Term.subst(b, e1, k), k),
          C.Canon.term(El.Term.subst(T, e1, k), k)} ==
         Bk.Term.Eql{C.Canon.term(El.Term.subst(a, e1, k), k), C.Canon.term(El.Term.subst(b, e1, k), k), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{e, P, f}:
      %am.subst.rel(e, e1, e2, k, he) :
        {Bk.Term.Rwt{C.Canon.term(El.Term.subst(e, e1, k), k), C.Canon.term(El.Term.subst(P, e1, 2n+k), 2n+k),
          C.Canon.term(El.Term.subst(f, e1, k), k)} ==
         Bk.Term.Rwt{_, C.Canon.term(El.Term.subst(P, e2, 2n+k), 2n+k), C.Canon.term(El.Term.subst(f, e2, k), k)} : Bk.Term}
      %am.subst.rel(P, e1, e2, 2n+k, he) :
        {Bk.Term.Rwt{C.Canon.term(El.Term.subst(e, e1, k), k), C.Canon.term(El.Term.subst(P, e1, 2n+k), 2n+k),
          C.Canon.term(El.Term.subst(f, e1, k), k)} ==
         Bk.Term.Rwt{C.Canon.term(El.Term.subst(e, e1, k), k), _, C.Canon.term(El.Term.subst(f, e2, k), k)} : Bk.Term}
      %am.subst.rel(f, e1, e2, k, he) :
        {Bk.Term.Rwt{C.Canon.term(El.Term.subst(e, e1, k), k), C.Canon.term(El.Term.subst(P, e1, 2n+k), 2n+k),
          C.Canon.term(El.Term.subst(f, e1, k), k)} ==
         Bk.Term.Rwt{C.Canon.term(El.Term.subst(e, e1, k), k), C.Canon.term(El.Term.subst(P, e1, 2n+k), 2n+k), _} : Bk.Term}
      {==}

def am.spine.rel(+xs1: List<&2, El.Arg>, +xs2: List<&2, El.Arg>, +t1: Bk.Term, +t2: Bk.Term,
  +hxs: {am.args.map(xs1) == am.args.map(xs2) : List<&2, El.Arg>},
  ht: {C.Canon.term(t1, 0n) == C.Canon.term(t2, 0n) : Bk.Term}) ->
  {C.Canon.term(El.Term.spine(xs1, t1), 0n) == C.Canon.term(El.Term.spine(xs2, t2), 0n) : Bk.Term}:
  match xs1 xs2:
    case Nil{} Nil{}:
      ht
    case Nil{} Con{El.Arg{q2, x2}, r2}:
      am.list.nil_con(El.Arg, {C.Canon.term(t1, 0n) == C.Canon.term(El.Term.spine(Con{El.Arg{q2, x2}, r2}, t2), 0n) : Bk.Term},
        El.Arg{q2, C.Canon.term(x2, 0n)}, am.args.map(r2), hxs)
    case Con{El.Arg{q1, x1}, r1} Nil{}:
      am.list.con_nil(El.Arg, {C.Canon.term(El.Term.spine(Con{El.Arg{q1, x1}, r1}, t1), 0n) == C.Canon.term(t2, 0n) : Bk.Term},
        El.Arg{q1, C.Canon.term(x1, 0n)}, am.args.map(r1), hxs)
    case Con{El.Arg{+q1, +x1}, +r1} Con{El.Arg{+q2, +x2}, +r2}:
      +ha = am.list.con_hd(El.Arg, El.Arg{q1, C.Canon.term(x1, 0n)}, El.Arg{q2, C.Canon.term(x2, 0n)},
        am.args.map(r1), am.args.map(r2), hxs)
      +hq = Equal.cong(El.Arg, Bk.Quan, am.arg.q, El.Arg{q1, C.Canon.term(x1, 0n)}, El.Arg{q2, C.Canon.term(x2, 0n)}, ha)
      +hx = Equal.cong(El.Arg, Bk.Term, am.arg.x, El.Arg{q1, C.Canon.term(x1, 0n)}, El.Arg{q2, C.Canon.term(x2, 0n)}, ha)
      +hr = am.list.con_tl(El.Arg, El.Arg{q1, C.Canon.term(x1, 0n)}, El.Arg{q2, C.Canon.term(x2, 0n)},
        am.args.map(r1), am.args.map(r2), hxs)
      am.spine.rel(r1, r2, Bk.Term.App{q1, t1, x1}, Bk.Term.App{q2, t2, x2}, hr,
        Equal.trans(Bk.Term,
          Bk.Term.App{q1, C.Canon.term(t1, 0n), C.Canon.term(x1, 0n)},
          Bk.Term.App{q2, C.Canon.term(t2, 0n), C.Canon.term(x1, 0n)},
          Bk.Term.App{q2, C.Canon.term(t2, 0n), C.Canon.term(x2, 0n)},
          Equal.trans(Bk.Term,
            Bk.Term.App{q1, C.Canon.term(t1, 0n), C.Canon.term(x1, 0n)},
            Bk.Term.App{q2, C.Canon.term(t1, 0n), C.Canon.term(x1, 0n)},
            Bk.Term.App{q2, C.Canon.term(t2, 0n), C.Canon.term(x1, 0n)},
            Equal.cong(Bk.Quan, Bk.Term, z => Bk.Term.App{z, C.Canon.term(t1, 0n), C.Canon.term(x1, 0n)}, q1, q2, hq),
            Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{q2, z, C.Canon.term(x1, 0n)}, C.Canon.term(t1, 0n), C.Canon.term(t2, 0n), ht)),
          Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{q2, C.Canon.term(t2, 0n), z}, C.Canon.term(x1, 0n), C.Canon.term(x2, 0n), hx)))

def am.walk.if_eq(b1: Bool, b2: Bool, -w: A.AW, -r: Maybe<Maybe<Bk.Term>>,
  eb: {b1 == b2 : Bool}, er: {A.AW.eval(w) == C.Canon.walk(r) : Maybe<Maybe<Bk.Term>>}) ->
  {A.AW.eval(A.AM.walk.if(b1, w)) == C.Canon.walk(El.Eval.walk.if(b2, r)) : Maybe<Maybe<Bk.Term>>}:
  match b1 b2:
    case True{} True{}:
      er
    case False{} False{}:
      {==}
    case True{} False{}:
      am.ft({A.AW.eval(w) == None{} : Maybe<Maybe<Bk.Term>>}, eb)
    case False{} True{}:
      am.ff({None{} == C.Canon.walk(r) : Maybe<Maybe<Bk.Term>>}, eb)

def am.walk.pick_eq(b: Bool, -w1: A.AW, -r1: Maybe<Maybe<Bk.Term>>, -w2: A.AW, -r2: Maybe<Maybe<Bk.Term>>,
  e1: {A.AW.eval(w1) == C.Canon.walk(r1) : Maybe<Maybe<Bk.Term>>},
  e2: {A.AW.eval(w2) == C.Canon.walk(r2) : Maybe<Maybe<Bk.Term>>}) ->
  {A.AW.eval(A.AM.walk.pick(b, w1, w2)) == C.Canon.walk(El.Eval.walk.pick(b, r1, r2)) : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      e1
    case False{}:
      e2

def am.walk.app_eq(node: Bool, -w: A.AW, -r: Maybe<Maybe<Bk.Term>>,
  +u: Bk.Term, +e1: List<&2, A.Ag>, +xs1: List<&2, A.Ag>, +u2: Bk.Term,
  er: {A.AW.eval(w) == C.Canon.walk(r) : Maybe<Maybe<Bk.Term>>},
  eu: {C.Canon.term(El.Term.spine(A.Ag.args(xs1), El.Term.subst(u, A.Ag.terms(e1), 0n)), 0n) == C.Canon.term(u2, 0n) : Bk.Term}) ->
  {A.AW.eval(A.AM.walk.app(node, w, u, e1, xs1)) == C.Canon.walk(El.Eval.walk.app(node, r, u2)) : Maybe<Maybe<Bk.Term>>}:
  match node:
    case True{}:
      er
    case False{}:
      Equal.cong(Bk.Term, Maybe<Maybe<Bk.Term>>, z => Some{Some{z}},
        C.Canon.term(El.Term.spine(A.Ag.args(xs1), El.Term.subst(u, A.Ag.terms(e1), 0n)), 0n), C.Canon.term(u2, 0n), eu)

def am.binds.eq(+p: Bk.Quan, +q1: Bk.Quan, +q2: Bk.Quan, +x1: Bk.Term, +x2: Bk.Term,
  eq: {q1 == q2 : Bk.Quan}, ex: {C.Canon.term(x1, 0n) == C.Canon.term(x2, 0n) : Bk.Term}) ->
  {El.Quan.binds(p, q1, x1) == El.Quan.binds(p, q2, x2) : Bool}:
  match p:
    case Bk.Quan.Q0{}:
      Equal.cong(Bk.Quan, Bool, z => El.Quan.binds(Bk.Quan.Q0{}, z, x1), q1, q2, eq)
    case Bk.Quan.Q1{}:
      Equal.cong(Bk.Quan, Bool, z => El.Quan.binds(Bk.Quan.Q1{}, z, x1), q1, q2, eq)
    case Bk.Quan.Q2{}:
      %eq : {El.Quan.binds(Bk.Quan.Q2{}, q1, x1) == El.Quan.binds(Bk.Quan.Q2{}, _, x2) : Bool}
      +hd = Equal.trans(Bool, El.Term.is_data(x1), El.Term.is_data(C.Canon.term(x1, 0n)), El.Term.is_data(x2),
        Equal.sym(Bool, El.Term.is_data(C.Canon.term(x1, 0n)), El.Term.is_data(x1), C.canon.data(x1, 0n)),
        Equal.trans(Bool, El.Term.is_data(C.Canon.term(x1, 0n)), El.Term.is_data(C.Canon.term(x2, 0n)), El.Term.is_data(x2),
          Equal.cong(Bk.Term, Bool, El.Term.is_data, C.Canon.term(x1, 0n), C.Canon.term(x2, 0n), ex),
          C.canon.data(x2, 0n)))
      Equal.cong(Bool, Bool, z => El.Quan.lives_as(Bk.Quan.Q2{}, q1) && z, El.Term.is_data(x1), El.Term.is_data(x2), hd)

def am.tup.tag_eq(+x1: Bk.Term, +x2: Bk.Term, ex: {C.Canon.term(x1, 0n) == C.Canon.term(x2, 0n) : Bk.Term}) ->
  {am.tup.tag(x1) == am.tup.tag(x2) : Bool}:
  Equal.trans(Bool, am.tup.tag(x1), am.tup.tag(C.Canon.term(x1, 0n)), am.tup.tag(x2),
    Equal.sym(Bool, am.tup.tag(C.Canon.term(x1, 0n)), am.tup.tag(x1), am.tup.tag_canon(x1)),
    Equal.trans(Bool, am.tup.tag(C.Canon.term(x1, 0n)), am.tup.tag(C.Canon.term(x2, 0n)), am.tup.tag(x2),
      Equal.cong(Bk.Term, Bool, am.tup.tag, C.Canon.term(x1, 0n), C.Canon.term(x2, 0n), ex),
      am.tup.tag_canon(x2)))

def am.lab.tag_eq(+x1: Bk.Term, +x2: Bk.Term, ex: {C.Canon.term(x1, 0n) == C.Canon.term(x2, 0n) : Bk.Term}) ->
  {am.lab.tag(x1) == am.lab.tag(x2) : Bool}:
  Equal.trans(Bool, am.lab.tag(x1), am.lab.tag(C.Canon.term(x1, 0n)), am.lab.tag(x2),
    Equal.sym(Bool, am.lab.tag(C.Canon.term(x1, 0n)), am.lab.tag(x1), am.lab.tag_canon(x1)),
    Equal.trans(Bool, am.lab.tag(C.Canon.term(x1, 0n)), am.lab.tag(C.Canon.term(x2, 0n)), am.lab.tag(x2),
      Equal.cong(Bk.Term, Bool, am.lab.tag, C.Canon.term(x1, 0n), C.Canon.term(x2, 0n), ex),
      am.lab.tag_canon(x2)))

def am.walk.prj.other_a(+ds: List<&2, Bk.Def>, +h: Bk.Term, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +x: Bk.Term,
  +r: List<&2, A.Ag>, ht: {am.tup.tag(x) == False{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Prj{h}, e, Con{A.Ag{q, k, x}, r}) == A.AW.none{} : A.AW}:
  match x:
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
    case Bk.Term.Tup{ra, a, b}:
      am.ft({A.AM.walk(ds, Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Bk.Term.Tup{ra, a, b}}, r}) == A.AW.none{} : A.AW}, ht)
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

def am.walk.prj.other_e(+h: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +x: Bk.Term, +r: List<&2, El.Arg>,
  ht: {am.tup.tag(x) == False{} : Bool}) ->
  {El.Eval.walk(Bk.Term.Prj{h}, e, Con{El.Arg{q, x}, r}) == None{} : Maybe<Maybe<Bk.Term>>}:
  match x:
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
    case Bk.Term.Tup{ra, a, b}:
      am.ft({El.Eval.walk(Bk.Term.Prj{h}, e, Con{El.Arg{q, Bk.Term.Tup{ra, a, b}}, r}) == None{} : Maybe<Maybe<Bk.Term>>}, ht)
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

def am.walk.prj.tup2(+ds: List<&2, Bk.Def>, +h: Bk.Term, +e1: List<&2, A.Ag>, +e2: List<&2, Bk.Term>,
  +q1: Bk.Quan, +k1: Bool, +ra1: Bk.Quan, +a1: Bk.Term, +b1: Bk.Term, +r1: List<&2, A.Ag>,
  +q2: Bk.Quan, +x2: Bk.Term, +r2: List<&2, El.Arg>,
  ht2: {am.tup.tag(x2) == True{} : Bool},
  +eq: {q1 == q2 : Bk.Quan},
  +ex: {C.Canon.term(Bk.Term.Tup{ra1, a1, b1}, 0n) == C.Canon.term(x2, 0n) : Bk.Term},
  +er: {am.args.map(A.Ag.args(r1)) == am.args.map(r2) : List<&2, El.Arg>},
  go: @+xs1: List<&2, A.Ag> -> @+xs2: List<&2, El.Arg> ->
    {am.args.map(A.Ag.args(xs1)) == am.args.map(xs2) : List<&2, El.Arg>} ->
    {A.AW.eval(A.AM.walk(ds, h, e1, xs1)) == C.Canon.walk(El.Eval.walk(h, e2, xs2)) : Maybe<Maybe<Bk.Term>>}) ->
  {A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
   C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, x2}, r2})) : Maybe<Maybe<Bk.Term>>}:
  match x2:
    case Bk.Term.Tup{+ra2, +a2, +b2}:
      +era = Equal.cong(Bk.Term, Bk.Quan, am.tup.q, C.Canon.term(Bk.Term.Tup{ra1, a1, b1}, 0n), C.Canon.term(Bk.Term.Tup{ra2, a2, b2}, 0n), ex)
      +ea = Equal.cong(Bk.Term, Bk.Term, am.tup.a, C.Canon.term(Bk.Term.Tup{ra1, a1, b1}, 0n), C.Canon.term(Bk.Term.Tup{ra2, a2, b2}, 0n), ex)
      +eb = Equal.cong(Bk.Term, Bk.Term, am.tup.b, C.Canon.term(Bk.Term.Tup{ra1, a1, b1}, 0n), C.Canon.term(Bk.Term.Tup{ra2, a2, b2}, 0n), ex)
      +efld = Equal.trans(Bk.Quan, El.Quan.fld(ra1, q1), El.Quan.fld(ra2, q1), El.Quan.fld(ra2, q2),
        Equal.cong(Bk.Quan, Bk.Quan, z => El.Quan.fld(z, q1), ra1, ra2, era),
        Equal.cong(Bk.Quan, Bk.Quan, z => El.Quan.fld(ra2, z), q1, q2, eq))
      +h1 = Equal.trans(List<&2, El.Arg>,
        Con{El.Arg{q1, C.Canon.term(b1, 0n)}, am.args.map(A.Ag.args(r1))},
        Con{El.Arg{q2, C.Canon.term(b2, 0n)}, am.args.map(A.Ag.args(r1))},
        Con{El.Arg{q2, C.Canon.term(b2, 0n)}, am.args.map(r2)},
        Equal.cong(El.Arg, List<&2, El.Arg>, z => Con{z, am.args.map(A.Ag.args(r1))},
          El.Arg{q1, C.Canon.term(b1, 0n)}, El.Arg{q2, C.Canon.term(b2, 0n)},
          Equal.trans(El.Arg, El.Arg{q1, C.Canon.term(b1, 0n)}, El.Arg{q2, C.Canon.term(b1, 0n)}, El.Arg{q2, C.Canon.term(b2, 0n)},
            Equal.cong(Bk.Quan, El.Arg, z => El.Arg{z, C.Canon.term(b1, 0n)}, q1, q2, eq),
            Equal.cong(Bk.Term, El.Arg, z => El.Arg{q2, z}, C.Canon.term(b1, 0n), C.Canon.term(b2, 0n), eb))),
        Equal.cong(List<&2, El.Arg>, List<&2, El.Arg>, z => Con{El.Arg{q2, C.Canon.term(b2, 0n)}, z},
          am.args.map(A.Ag.args(r1)), am.args.map(r2), er))
      +h2 = Equal.trans(List<&2, El.Arg>,
        Con{El.Arg{El.Quan.fld(ra1, q1), C.Canon.term(a1, 0n)}, Con{El.Arg{q1, C.Canon.term(b1, 0n)}, am.args.map(A.Ag.args(r1))}},
        Con{El.Arg{El.Quan.fld(ra2, q2), C.Canon.term(a2, 0n)}, Con{El.Arg{q1, C.Canon.term(b1, 0n)}, am.args.map(A.Ag.args(r1))}},
        Con{El.Arg{El.Quan.fld(ra2, q2), C.Canon.term(a2, 0n)}, Con{El.Arg{q2, C.Canon.term(b2, 0n)}, am.args.map(r2)}},
        Equal.cong(El.Arg, List<&2, El.Arg>, z => Con{z, Con{El.Arg{q1, C.Canon.term(b1, 0n)}, am.args.map(A.Ag.args(r1))}},
          El.Arg{El.Quan.fld(ra1, q1), C.Canon.term(a1, 0n)}, El.Arg{El.Quan.fld(ra2, q2), C.Canon.term(a2, 0n)},
          Equal.trans(El.Arg,
            El.Arg{El.Quan.fld(ra1, q1), C.Canon.term(a1, 0n)},
            El.Arg{El.Quan.fld(ra2, q2), C.Canon.term(a1, 0n)},
            El.Arg{El.Quan.fld(ra2, q2), C.Canon.term(a2, 0n)},
            Equal.cong(Bk.Quan, El.Arg, z => El.Arg{z, C.Canon.term(a1, 0n)}, El.Quan.fld(ra1, q1), El.Quan.fld(ra2, q2), efld),
            Equal.cong(Bk.Term, El.Arg, z => El.Arg{El.Quan.fld(ra2, q2), z}, C.Canon.term(a1, 0n), C.Canon.term(a2, 0n), ea))),
        Equal.cong(List<&2, El.Arg>, List<&2, El.Arg>, z => Con{El.Arg{El.Quan.fld(ra2, q2), C.Canon.term(a2, 0n)}, z},
          Con{El.Arg{q1, C.Canon.term(b1, 0n)}, am.args.map(A.Ag.args(r1))}, Con{El.Arg{q2, C.Canon.term(b2, 0n)}, am.args.map(r2)}, h1))
      am.walk.if_eq(El.Quan.live(q1), El.Quan.live(q2),
        A.AM.walk(ds, h, e1, Con{A.Ag{El.Quan.fld(ra1, q1), k1 && El.Quan.live(ra1), a1}, Con{A.Ag{q1, k1, b1}, r1}}),
        El.Eval.walk(h, e2, Con{El.Arg{El.Quan.fld(ra2, q2), a2}, Con{El.Arg{q2, b2}, r2}}),
        Equal.cong(Bk.Quan, Bool, El.Quan.live, q1, q2, eq),
        go(Con{A.Ag{El.Quan.fld(ra1, q1), k1 && El.Quan.live(ra1), a1}, Con{A.Ag{q1, k1, b1}, r1}},
           Con{El.Arg{El.Quan.fld(ra2, q2), a2}, Con{El.Arg{q2, b2}, r2}}, h2))
    case Bk.Term.Var{z0}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Var{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Ref{z0}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Ref{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Ann{z0, z1}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Ann{z0, z1}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Let{z0, z1, z2}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Let{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Typ{z0}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Typ{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Min{z0, z1}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Min{z0, z1}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.All{z0, z1, z2}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.All{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Lam{z0, z1}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Lam{z0, z1}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.App{z0, z1, z2}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.App{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Sig{z0, z1, z2}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Sig{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Prj{z0}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Prj{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Enu{z0}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Enu{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Lab{z0}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Lab{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Mat{z0, z1, z2}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Mat{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Efq{}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Efq{}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Eql{z0, z1, z2}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Eql{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Rfl{}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Rfl{}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Rwt{z0, z1, z2}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Rwt{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)

def am.walk.prj.no(+ds: List<&2, Bk.Def>, +h: Bk.Term, +e1: List<&2, A.Ag>, +e2: List<&2, Bk.Term>,
  +q1: Bk.Quan, +k1: Bool, +y: Bk.Term, +r1: List<&2, A.Ag>,
  +q2: Bk.Quan, +x2: Bk.Term, +r2: List<&2, El.Arg>,
  +ex: {C.Canon.term(y, 0n) == C.Canon.term(x2, 0n) : Bk.Term},
  +hy: {am.tup.tag(y) == False{} : Bool}) ->
  {A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, y}, r1})) ==
   C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, x2}, r2})) : Maybe<Maybe<Bk.Term>>}:
  +hx2 = Equal.trans(Bool, am.tup.tag(x2), am.tup.tag(y), False{},
    Equal.sym(Bool, am.tup.tag(y), am.tup.tag(x2), am.tup.tag_eq(y, x2, ex)), hy)
  Equal.trans(Maybe<Maybe<Bk.Term>>,
    A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, y}, r1})),
    None{},
    C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, x2}, r2})),
    Equal.cong(A.AW, Maybe<Maybe<Bk.Term>>, A.AW.eval,
      A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, y}, r1}), A.AW.none{},
      am.walk.prj.other_a(ds, h, e1, q1, k1, y, r1, hy)),
    Equal.sym(Maybe<Maybe<Bk.Term>>,
      C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, x2}, r2})), None{},
      Equal.cong(Maybe<Maybe<Bk.Term>>, Maybe<Maybe<Bk.Term>>, C.Canon.walk,
        El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, x2}, r2}), None{},
        am.walk.prj.other_e(h, e2, q2, x2, r2, hx2))))

def am.walk.prj(+ds: List<&2, Bk.Def>, +h: Bk.Term, +e1: List<&2, A.Ag>, +e2: List<&2, Bk.Term>,
  +q1: Bk.Quan, +k1: Bool, +x1: Bk.Term, +r1: List<&2, A.Ag>,
  +q2: Bk.Quan, +x2: Bk.Term, +r2: List<&2, El.Arg>,
  +eq: {q1 == q2 : Bk.Quan},
  +ex: {C.Canon.term(x1, 0n) == C.Canon.term(x2, 0n) : Bk.Term},
  +er: {am.args.map(A.Ag.args(r1)) == am.args.map(r2) : List<&2, El.Arg>},
  go: @+xs1: List<&2, A.Ag> -> @+xs2: List<&2, El.Arg> ->
    {am.args.map(A.Ag.args(xs1)) == am.args.map(xs2) : List<&2, El.Arg>} ->
    {A.AW.eval(A.AM.walk(ds, h, e1, xs1)) == C.Canon.walk(El.Eval.walk(h, e2, xs2)) : Maybe<Maybe<Bk.Term>>}) ->
  {A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, x1}, r1})) ==
   C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, x2}, r2})) : Maybe<Maybe<Bk.Term>>}:
  match x1:
    case Bk.Term.Tup{ra1, a1, b1}:
      am.walk.prj.tup2(ds, h, e1, e2, q1, k1, ra1, a1, b1, r1, q2, x2, r2,
        Equal.sym(Bool, True{}, am.tup.tag(x2), am.tup.tag_eq(Bk.Term.Tup{ra1, a1, b1}, x2, ex)),
        eq, ex, er, go)
    case Bk.Term.Var{z0}:
      am.walk.prj.no(ds, h, e1, e2, q1, k1, Bk.Term.Var{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Ref{z0}:
      am.walk.prj.no(ds, h, e1, e2, q1, k1, Bk.Term.Ref{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Ann{z0, z1}:
      am.walk.prj.no(ds, h, e1, e2, q1, k1, Bk.Term.Ann{z0, z1}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Let{z0, z1, z2}:
      am.walk.prj.no(ds, h, e1, e2, q1, k1, Bk.Term.Let{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Typ{z0}:
      am.walk.prj.no(ds, h, e1, e2, q1, k1, Bk.Term.Typ{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Min{z0, z1}:
      am.walk.prj.no(ds, h, e1, e2, q1, k1, Bk.Term.Min{z0, z1}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.All{z0, z1, z2}:
      am.walk.prj.no(ds, h, e1, e2, q1, k1, Bk.Term.All{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Lam{z0, z1}:
      am.walk.prj.no(ds, h, e1, e2, q1, k1, Bk.Term.Lam{z0, z1}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.App{z0, z1, z2}:
      am.walk.prj.no(ds, h, e1, e2, q1, k1, Bk.Term.App{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Sig{z0, z1, z2}:
      am.walk.prj.no(ds, h, e1, e2, q1, k1, Bk.Term.Sig{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Prj{z0}:
      am.walk.prj.no(ds, h, e1, e2, q1, k1, Bk.Term.Prj{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Enu{z0}:
      am.walk.prj.no(ds, h, e1, e2, q1, k1, Bk.Term.Enu{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Lab{z0}:
      am.walk.prj.no(ds, h, e1, e2, q1, k1, Bk.Term.Lab{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Mat{z0, z1, z2}:
      am.walk.prj.no(ds, h, e1, e2, q1, k1, Bk.Term.Mat{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Efq{}:
      am.walk.prj.no(ds, h, e1, e2, q1, k1, Bk.Term.Efq{}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Eql{z0, z1, z2}:
      am.walk.prj.no(ds, h, e1, e2, q1, k1, Bk.Term.Eql{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Rfl{}:
      am.walk.prj.no(ds, h, e1, e2, q1, k1, Bk.Term.Rfl{}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Rwt{z0, z1, z2}:
      am.walk.prj.no(ds, h, e1, e2, q1, k1, Bk.Term.Rwt{z0, z1, z2}, r1, q2, x2, r2, ex, {==})

def am.walk.mat.other_a(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +e: List<&2, A.Ag>,
  +q: Bk.Quan, +kn: Bool, +x: Bk.Term, +r: List<&2, A.Ag>, ht: {am.lab.tag(x) == False{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e, Con{A.Ag{q, kn, x}, r}) == A.AW.none{} : A.AW}:
  match x:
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
    case Bk.Term.Lab{j}:
      am.ft({A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, r}) == A.AW.none{} : A.AW}, ht)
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

def am.walk.mat.other_e(+k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +e: List<&2, Bk.Term>,
  +q: Bk.Quan, +x: Bk.Term, +r: List<&2, El.Arg>, ht: {am.lab.tag(x) == False{} : Bool}) ->
  {El.Eval.walk(Bk.Term.Mat{k, h, m}, e, Con{El.Arg{q, x}, r}) == None{} : Maybe<Maybe<Bk.Term>>}:
  match x:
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
    case Bk.Term.Lab{j}:
      am.ft({El.Eval.walk(Bk.Term.Mat{k, h, m}, e, Con{El.Arg{q, Bk.Term.Lab{j}}, r}) == None{} : Maybe<Maybe<Bk.Term>>}, ht)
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

def am.walk.mat.lab2(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  +e1: List<&2, A.Ag>, +e2: List<&2, Bk.Term>,
  +q1: Bk.Quan, +kn1: Bool, +j1: List<&2, Word(8n)>, +r1: List<&2, A.Ag>,
  +q2: Bk.Quan, +x2: Bk.Term, +r2: List<&2, El.Arg>,
  ht2: {am.lab.tag(x2) == True{} : Bool},
  +eq: {q1 == q2 : Bk.Quan},
  +ex: {Bk.Term.Lab{j1} == C.Canon.term(x2, 0n) : Bk.Term},
  +er: {am.args.map(A.Ag.args(r1)) == am.args.map(r2) : List<&2, El.Arg>},
  goh: {A.AW.eval(A.AM.walk(ds, h, e1, r1)) == C.Canon.walk(El.Eval.walk(h, e2, r2)) : Maybe<Maybe<Bk.Term>>},
  gom: @+xs1: List<&2, A.Ag> -> @+xs2: List<&2, El.Arg> ->
    {am.args.map(A.Ag.args(xs1)) == am.args.map(xs2) : List<&2, El.Arg>} ->
    {A.AW.eval(A.AM.walk(ds, m, e1, xs1)) == C.Canon.walk(El.Eval.walk(m, e2, xs2)) : Maybe<Maybe<Bk.Term>>}) ->
  {A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})) ==
   C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, x2}, r2})) : Maybe<Maybe<Bk.Term>>}:
  match x2:
    case Bk.Term.Lab{+j2}:
      +ej = Equal.cong(Bk.Term, List<&2, Word(8n)>, am.lab.k, Bk.Term.Lab{j1}, Bk.Term.Lab{j2}, ex)
      %ej :
        {A.AW.eval(A.AM.walk.if(El.Quan.live(q1), A.AM.walk.pick(Sd.Name.is_eq(j1, k), A.AM.walk(ds, h, e1, r1),
          A.AM.walk(ds, m, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})))) ==
         C.Canon.walk(El.Eval.walk.if(El.Quan.live(q2), El.Eval.walk.pick(Sd.Name.is_eq(_, k), El.Eval.walk(h, e2, r2),
          El.Eval.walk(m, e2, Con{El.Arg{q2, Bk.Term.Lab{_}}, r2})))) : Maybe<Maybe<Bk.Term>>}
      +hxs = Equal.trans(List<&2, El.Arg>,
        Con{El.Arg{q1, Bk.Term.Lab{j1}}, am.args.map(A.Ag.args(r1))},
        Con{El.Arg{q2, Bk.Term.Lab{j1}}, am.args.map(A.Ag.args(r1))},
        Con{El.Arg{q2, Bk.Term.Lab{j1}}, am.args.map(r2)},
        Equal.cong(Bk.Quan, List<&2, El.Arg>, z => Con{El.Arg{z, Bk.Term.Lab{j1}}, am.args.map(A.Ag.args(r1))}, q1, q2, eq),
        Equal.cong(List<&2, El.Arg>, List<&2, El.Arg>, z => Con{El.Arg{q2, Bk.Term.Lab{j1}}, z},
          am.args.map(A.Ag.args(r1)), am.args.map(r2), er))
      am.walk.if_eq(El.Quan.live(q1), El.Quan.live(q2),
        A.AM.walk.pick(Sd.Name.is_eq(j1, k), A.AM.walk(ds, h, e1, r1), A.AM.walk(ds, m, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})),
        El.Eval.walk.pick(Sd.Name.is_eq(j1, k), El.Eval.walk(h, e2, r2), El.Eval.walk(m, e2, Con{El.Arg{q2, Bk.Term.Lab{j1}}, r2})),
        Equal.cong(Bk.Quan, Bool, El.Quan.live, q1, q2, eq),
        am.walk.pick_eq(Sd.Name.is_eq(j1, k),
          A.AM.walk(ds, h, e1, r1), El.Eval.walk(h, e2, r2),
          A.AM.walk(ds, m, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1}),
          El.Eval.walk(m, e2, Con{El.Arg{q2, Bk.Term.Lab{j1}}, r2}),
          goh,
          gom(Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1}, Con{El.Arg{q2, Bk.Term.Lab{j1}}, r2}, hxs)))
    case Bk.Term.Var{z0}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Var{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Ref{z0}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Ref{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Ann{z0, z1}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Ann{z0, z1}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Let{z0, z1, z2}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Let{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Typ{z0}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Typ{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Min{z0, z1}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Min{z0, z1}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.All{z0, z1, z2}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.All{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Lam{z0, z1}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Lam{z0, z1}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.App{z0, z1, z2}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.App{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Sig{z0, z1, z2}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Sig{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Tup{z0, z1, z2}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Tup{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Prj{z0}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Prj{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Enu{z0}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Enu{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Mat{z0, z1, z2}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Mat{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Efq{}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Efq{}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Eql{z0, z1, z2}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Eql{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Rfl{}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Rfl{}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Rwt{z0, z1, z2}:
      am.ff({A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, Bk.Term.Lab{j1}}, r1})) ==
        C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Rwt{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)

def am.walk.mat.no(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  +e1: List<&2, A.Ag>, +e2: List<&2, Bk.Term>,
  +q1: Bk.Quan, +kn1: Bool, +y: Bk.Term, +r1: List<&2, A.Ag>,
  +q2: Bk.Quan, +x2: Bk.Term, +r2: List<&2, El.Arg>,
  +ex: {C.Canon.term(y, 0n) == C.Canon.term(x2, 0n) : Bk.Term},
  +hy: {am.lab.tag(y) == False{} : Bool}) ->
  {A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, y}, r1})) ==
   C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, x2}, r2})) : Maybe<Maybe<Bk.Term>>}:
  +hx2 = Equal.trans(Bool, am.lab.tag(x2), am.lab.tag(y), False{},
    Equal.sym(Bool, am.lab.tag(y), am.lab.tag(x2), am.lab.tag_eq(y, x2, ex)), hy)
  Equal.trans(Maybe<Maybe<Bk.Term>>,
    A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, y}, r1})),
    None{},
    C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, x2}, r2})),
    Equal.cong(A.AW, Maybe<Maybe<Bk.Term>>, A.AW.eval,
      A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, y}, r1}), A.AW.none{},
      am.walk.mat.other_a(ds, k, h, m, e1, q1, kn1, y, r1, hy)),
    Equal.sym(Maybe<Maybe<Bk.Term>>,
      C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, x2}, r2})), None{},
      Equal.cong(Maybe<Maybe<Bk.Term>>, Maybe<Maybe<Bk.Term>>, C.Canon.walk,
        El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, x2}, r2}), None{},
        am.walk.mat.other_e(k, h, m, e2, q2, x2, r2, hx2))))

def am.walk.mat(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  +e1: List<&2, A.Ag>, +e2: List<&2, Bk.Term>,
  +q1: Bk.Quan, +kn1: Bool, +x1: Bk.Term, +r1: List<&2, A.Ag>,
  +q2: Bk.Quan, +x2: Bk.Term, +r2: List<&2, El.Arg>,
  +eq: {q1 == q2 : Bk.Quan},
  +ex: {C.Canon.term(x1, 0n) == C.Canon.term(x2, 0n) : Bk.Term},
  +er: {am.args.map(A.Ag.args(r1)) == am.args.map(r2) : List<&2, El.Arg>},
  goh: {A.AW.eval(A.AM.walk(ds, h, e1, r1)) == C.Canon.walk(El.Eval.walk(h, e2, r2)) : Maybe<Maybe<Bk.Term>>},
  gom: @+xs1: List<&2, A.Ag> -> @+xs2: List<&2, El.Arg> ->
    {am.args.map(A.Ag.args(xs1)) == am.args.map(xs2) : List<&2, El.Arg>} ->
    {A.AW.eval(A.AM.walk(ds, m, e1, xs1)) == C.Canon.walk(El.Eval.walk(m, e2, xs2)) : Maybe<Maybe<Bk.Term>>}) ->
  {A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, x1}, r1})) ==
   C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, x2}, r2})) : Maybe<Maybe<Bk.Term>>}:
  match x1:
    case Bk.Term.Lab{j1}:
      am.walk.mat.lab2(ds, k, h, m, e1, e2, q1, kn1, j1, r1, q2, x2, r2,
        Equal.sym(Bool, True{}, am.lab.tag(x2), am.lab.tag_eq(Bk.Term.Lab{j1}, x2, ex)),
        eq, ex, er, goh, gom)
    case Bk.Term.Var{z0}:
      am.walk.mat.no(ds, k, h, m, e1, e2, q1, kn1, Bk.Term.Var{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Ref{z0}:
      am.walk.mat.no(ds, k, h, m, e1, e2, q1, kn1, Bk.Term.Ref{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Ann{z0, z1}:
      am.walk.mat.no(ds, k, h, m, e1, e2, q1, kn1, Bk.Term.Ann{z0, z1}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Let{z0, z1, z2}:
      am.walk.mat.no(ds, k, h, m, e1, e2, q1, kn1, Bk.Term.Let{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Typ{z0}:
      am.walk.mat.no(ds, k, h, m, e1, e2, q1, kn1, Bk.Term.Typ{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Min{z0, z1}:
      am.walk.mat.no(ds, k, h, m, e1, e2, q1, kn1, Bk.Term.Min{z0, z1}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.All{z0, z1, z2}:
      am.walk.mat.no(ds, k, h, m, e1, e2, q1, kn1, Bk.Term.All{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Lam{z0, z1}:
      am.walk.mat.no(ds, k, h, m, e1, e2, q1, kn1, Bk.Term.Lam{z0, z1}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.App{z0, z1, z2}:
      am.walk.mat.no(ds, k, h, m, e1, e2, q1, kn1, Bk.Term.App{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Sig{z0, z1, z2}:
      am.walk.mat.no(ds, k, h, m, e1, e2, q1, kn1, Bk.Term.Sig{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Tup{z0, z1, z2}:
      am.walk.mat.no(ds, k, h, m, e1, e2, q1, kn1, Bk.Term.Tup{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Prj{z0}:
      am.walk.mat.no(ds, k, h, m, e1, e2, q1, kn1, Bk.Term.Prj{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Enu{z0}:
      am.walk.mat.no(ds, k, h, m, e1, e2, q1, kn1, Bk.Term.Enu{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Mat{z0, z1, z2}:
      am.walk.mat.no(ds, k, h, m, e1, e2, q1, kn1, Bk.Term.Mat{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Efq{}:
      am.walk.mat.no(ds, k, h, m, e1, e2, q1, kn1, Bk.Term.Efq{}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Eql{z0, z1, z2}:
      am.walk.mat.no(ds, k, h, m, e1, e2, q1, kn1, Bk.Term.Eql{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Rfl{}:
      am.walk.mat.no(ds, k, h, m, e1, e2, q1, kn1, Bk.Term.Rfl{}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Rwt{z0, z1, z2}:
      am.walk.mat.no(ds, k, h, m, e1, e2, q1, kn1, Bk.Term.Rwt{z0, z1, z2}, r1, q2, x2, r2, ex, {==})

def am.walk.leaf_ok(+u: Bk.Term, +e1: List<&2, A.Ag>, +e2: List<&2, Bk.Term>,
  +xs1: List<&2, A.Ag>, +xs2: List<&2, El.Arg>,
  he: {am.env.map(A.Ag.terms(e1)) == am.env.map(e2) : List<&2, Bk.Term>},
  hxs: {am.args.map(A.Ag.args(xs1)) == am.args.map(xs2) : List<&2, El.Arg>}) ->
  {Some{Some{C.Canon.term(El.Term.spine(A.Ag.args(xs1), El.Term.subst(u, A.Ag.terms(e1), 0n)), 0n)}} ==
   Some{Some{C.Canon.term(El.Term.spine(xs2, El.Term.subst(u, e2, 0n)), 0n)}} : Maybe<Maybe<Bk.Term>>}:
  Equal.cong(Bk.Term, Maybe<Maybe<Bk.Term>>, z => Some{Some{z}},
    C.Canon.term(El.Term.spine(A.Ag.args(xs1), El.Term.subst(u, A.Ag.terms(e1), 0n)), 0n),
    C.Canon.term(El.Term.spine(xs2, El.Term.subst(u, e2, 0n)), 0n),
    am.spine.rel(A.Ag.args(xs1), xs2, El.Term.subst(u, A.Ag.terms(e1), 0n), El.Term.subst(u, e2, 0n), hxs,
      am.subst.rel(u, A.Ag.terms(e1), e2, 0n, he)))

def am.walk.rel(+ds: List<&2, Bk.Def>, +t: Bk.Term, +e1: List<&2, A.Ag>, +e2: List<&2, Bk.Term>,
  +xs1: List<&2, A.Ag>, +xs2: List<&2, El.Arg>,
  +he: {am.env.map(A.Ag.terms(e1)) == am.env.map(e2) : List<&2, Bk.Term>},
  +hxs: {am.args.map(A.Ag.args(xs1)) == am.args.map(xs2) : List<&2, El.Arg>}) ->
  {A.AW.eval(A.AM.walk(ds, t, e1, xs1)) == C.Canon.walk(El.Eval.walk(t, e2, xs2)) : Maybe<Maybe<Bk.Term>>}:
  match t:
    case Bk.Term.Var{i}:
      am.walk.leaf_ok(Bk.Term.Var{i}, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Ref{k}:
      am.walk.leaf_ok(Bk.Term.Ref{k}, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Ann{x, T}:
      am.walk.leaf_ok(Bk.Term.Ann{x, T}, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Let{q, v, f}:
      am.walk.leaf_ok(Bk.Term.Let{q, v, f}, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Typ{q}:
      am.walk.leaf_ok(Bk.Term.Typ{q}, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Min{a, b}:
      am.walk.leaf_ok(Bk.Term.Min{a, b}, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.All{q, A, B}:
      am.walk.leaf_ok(Bk.Term.All{q, A, B}, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Lam{p, f}:
      match xs1 xs2:
        case Nil{} Nil{}:
          {==}
        case Nil{} Con{El.Arg{q2, x2}, r2}:
          am.list.nil_con(El.Arg,
            {Some{None{}} == C.Canon.walk(El.Eval.walk(Bk.Term.Lam{p, f}, e2, Con{El.Arg{q2, x2}, r2})) : Maybe<Maybe<Bk.Term>>},
            El.Arg{q2, C.Canon.term(x2, 0n)}, am.args.map(r2), hxs)
        case Con{A.Ag{q1, k1, x1}, r1} Nil{}:
          am.list.con_nil(El.Arg,
            {A.AW.eval(A.AM.walk(ds, Bk.Term.Lam{p, f}, e1, Con{A.Ag{q1, k1, x1}, r1})) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
            El.Arg{q1, C.Canon.term(x1, 0n)}, am.args.map(A.Ag.args(r1)), hxs)
        case Con{A.Ag{+q1, +k1, +x1}, +r1} Con{El.Arg{+q2, +x2}, +r2}:
          +ha = am.list.con_hd(El.Arg, El.Arg{q1, C.Canon.term(x1, 0n)}, El.Arg{q2, C.Canon.term(x2, 0n)},
            am.args.map(A.Ag.args(r1)), am.args.map(r2), hxs)
          +eq = Equal.cong(El.Arg, Bk.Quan, am.arg.q, El.Arg{q1, C.Canon.term(x1, 0n)}, El.Arg{q2, C.Canon.term(x2, 0n)}, ha)
          +ex = Equal.cong(El.Arg, Bk.Term, am.arg.x, El.Arg{q1, C.Canon.term(x1, 0n)}, El.Arg{q2, C.Canon.term(x2, 0n)}, ha)
          +er = am.list.con_tl(El.Arg, El.Arg{q1, C.Canon.term(x1, 0n)}, El.Arg{q2, C.Canon.term(x2, 0n)},
            am.args.map(A.Ag.args(r1)), am.args.map(r2), hxs)
          +he2 = Equal.trans(List<&2, Bk.Term>,
            Con{C.Canon.term(x1, 0n), am.env.map(A.Ag.terms(e1))},
            Con{C.Canon.term(x2, 0n), am.env.map(A.Ag.terms(e1))},
            Con{C.Canon.term(x2, 0n), am.env.map(e2)},
            Equal.cong(Bk.Term, List<&2, Bk.Term>, z => Con{z, am.env.map(A.Ag.terms(e1))}, C.Canon.term(x1, 0n), C.Canon.term(x2, 0n), ex),
            Equal.cong(List<&2, Bk.Term>, List<&2, Bk.Term>, z => Con{C.Canon.term(x2, 0n), z}, am.env.map(A.Ag.terms(e1)), am.env.map(e2), he))
          am.walk.if_eq(El.Quan.binds(p, q1, x1), El.Quan.binds(p, q2, x2),
            A.AM.walk(ds, f, Con{A.Ag{q1, k1, x1}, e1}, r1), El.Eval.walk(f, Con{x2, e2}, r2),
            am.binds.eq(p, q1, q2, x1, x2, eq, ex),
            am.walk.rel(ds, f, Con{A.Ag{q1, k1, x1}, e1}, Con{x2, e2}, r1, r2, he2, er))
    case Bk.Term.App{q, f, x}:
      match x:
        case Bk.Term.Var{v}:
          +hv = Equal.trans(Bk.Term,
            C.Canon.term(am.ag.t(A.AM.local(e1, q, v)), 0n),
            C.Canon.term(El.Env.sub(A.Ag.terms(e1), v), 0n),
            C.Canon.term(El.Env.sub(e2, v), 0n),
            am.local.canon(e1, q, v),
            am.env_sub.rel(A.Ag.terms(e1), e2, v, he))
          +hxs2 = Equal.trans(List<&2, El.Arg>,
            am.args.map(A.Ag.args(Con{A.AM.local(e1, q, v), xs1})),
            Con{El.Arg{q, C.Canon.term(am.ag.t(A.AM.local(e1, q, v)), 0n)}, am.args.map(A.Ag.args(xs1))},
            Con{El.Arg{q, C.Canon.term(El.Env.sub(e2, v), 0n)}, am.args.map(xs2)},
            Equal.cong(List<&2, El.Arg>, List<&2, El.Arg>, am.args.map,
              A.Ag.args(Con{A.AM.local(e1, q, v), xs1}),
              Con{El.Arg{q, am.ag.t(A.AM.local(e1, q, v))}, A.Ag.args(xs1)},
              am.local.arg_cons(e1, q, v, xs1)),
            Equal.trans(List<&2, El.Arg>,
              Con{El.Arg{q, C.Canon.term(am.ag.t(A.AM.local(e1, q, v)), 0n)}, am.args.map(A.Ag.args(xs1))},
              Con{El.Arg{q, C.Canon.term(El.Env.sub(e2, v), 0n)}, am.args.map(A.Ag.args(xs1))},
              Con{El.Arg{q, C.Canon.term(El.Env.sub(e2, v), 0n)}, am.args.map(xs2)},
              Equal.cong(Bk.Term, List<&2, El.Arg>, z => Con{El.Arg{q, z}, am.args.map(A.Ag.args(xs1))},
                C.Canon.term(am.ag.t(A.AM.local(e1, q, v)), 0n), C.Canon.term(El.Env.sub(e2, v), 0n), hv),
              Equal.cong(List<&2, El.Arg>, List<&2, El.Arg>, z => Con{El.Arg{q, C.Canon.term(El.Env.sub(e2, v), 0n)}, z},
                am.args.map(A.Ag.args(xs1)), am.args.map(xs2), hxs)))
          am.walk.app_eq(El.Term.takes(El.Term.head(f)),
            A.AM.walk(ds, f, e1, Con{A.AM.local(e1, q, v), xs1}),
            El.Eval.walk(f, e2, Con{El.Arg{q, El.Env.sub(e2, v)}, xs2}),
            Bk.Term.App{q, f, Bk.Term.Var{v}}, e1, xs1,
            El.Term.spine(xs2, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e2, 0n)),
            am.walk.rel(ds, f, e1, e2, Con{A.AM.local(e1, q, v), xs1}, Con{El.Arg{q, El.Env.sub(e2, v)}, xs2}, he, hxs2),
            am.spine.rel(A.Ag.args(xs1), xs2, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, A.Ag.terms(e1), 0n),
              El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e2, 0n), hxs,
              am.subst.rel(Bk.Term.App{q, f, Bk.Term.Var{v}}, A.Ag.terms(e1), e2, 0n, he)))
        case Bk.Term.Ref{z0}:
          am.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Ref{z0}}, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Ann{z0, z1}:
          am.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Ann{z0, z1}}, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Let{z0, z1, z2}:
          am.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Let{z0, z1, z2}}, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Typ{z0}:
          am.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Typ{z0}}, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Min{z0, z1}:
          am.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Min{z0, z1}}, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.All{z0, z1, z2}:
          am.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.All{z0, z1, z2}}, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Lam{z0, z1}:
          am.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Lam{z0, z1}}, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.App{z0, z1, z2}:
          am.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.App{z0, z1, z2}}, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Sig{z0, z1, z2}:
          am.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Sig{z0, z1, z2}}, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Tup{z0, z1, z2}:
          am.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Tup{z0, z1, z2}}, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Prj{z0}:
          am.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Prj{z0}}, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Enu{z0}:
          am.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Enu{z0}}, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Lab{z0}:
          am.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Lab{z0}}, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Mat{z0, z1, z2}:
          am.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Mat{z0, z1, z2}}, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Efq{}:
          am.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Efq{}}, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Eql{z0, z1, z2}:
          am.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Eql{z0, z1, z2}}, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Rfl{}:
          am.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Rfl{}}, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Rwt{z0, z1, z2}:
          am.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Rwt{z0, z1, z2}}, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Sig{q, A, B}:
      am.walk.leaf_ok(Bk.Term.Sig{q, A, B}, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Tup{q, a, b}:
      am.walk.leaf_ok(Bk.Term.Tup{q, a, b}, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Prj{h}:
      match xs1 xs2:
        case Nil{} Nil{}:
          {==}
        case Nil{} Con{El.Arg{q2, x2}, r2}:
          am.list.nil_con(El.Arg,
            {Some{None{}} == C.Canon.walk(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, x2}, r2})) : Maybe<Maybe<Bk.Term>>},
            El.Arg{q2, C.Canon.term(x2, 0n)}, am.args.map(r2), hxs)
        case Con{A.Ag{q1, k1, x1}, r1} Nil{}:
          am.list.con_nil(El.Arg,
            {A.AW.eval(A.AM.walk(ds, Bk.Term.Prj{h}, e1, Con{A.Ag{q1, k1, x1}, r1})) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
            El.Arg{q1, C.Canon.term(x1, 0n)}, am.args.map(A.Ag.args(r1)), hxs)
        case Con{A.Ag{+q1, +k1, +x1}, +r1} Con{El.Arg{+q2, +x2}, +r2}:
          +ha = am.list.con_hd(El.Arg, El.Arg{q1, C.Canon.term(x1, 0n)}, El.Arg{q2, C.Canon.term(x2, 0n)},
            am.args.map(A.Ag.args(r1)), am.args.map(r2), hxs)
          +eq = Equal.cong(El.Arg, Bk.Quan, am.arg.q, El.Arg{q1, C.Canon.term(x1, 0n)}, El.Arg{q2, C.Canon.term(x2, 0n)}, ha)
          +ex = Equal.cong(El.Arg, Bk.Term, am.arg.x, El.Arg{q1, C.Canon.term(x1, 0n)}, El.Arg{q2, C.Canon.term(x2, 0n)}, ha)
          +er = am.list.con_tl(El.Arg, El.Arg{q1, C.Canon.term(x1, 0n)}, El.Arg{q2, C.Canon.term(x2, 0n)},
            am.args.map(A.Ag.args(r1)), am.args.map(r2), hxs)
          am.walk.prj(ds, h, e1, e2, q1, k1, x1, r1, q2, x2, r2, eq, ex, er,
            ys1 => ys2 => hys => am.walk.rel(ds, h, e1, e2, ys1, ys2, he, hys))
    case Bk.Term.Enu{ks}:
      am.walk.leaf_ok(Bk.Term.Enu{ks}, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Lab{k}:
      am.walk.leaf_ok(Bk.Term.Lab{k}, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Mat{k, h, m}:
      match xs1 xs2:
        case Nil{} Nil{}:
          {==}
        case Nil{} Con{El.Arg{q2, x2}, r2}:
          am.list.nil_con(El.Arg,
            {Some{None{}} == C.Canon.walk(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, x2}, r2})) : Maybe<Maybe<Bk.Term>>},
            El.Arg{q2, C.Canon.term(x2, 0n)}, am.args.map(r2), hxs)
        case Con{A.Ag{q1, kn1, x1}, r1} Nil{}:
          am.list.con_nil(El.Arg,
            {A.AW.eval(A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e1, Con{A.Ag{q1, kn1, x1}, r1})) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
            El.Arg{q1, C.Canon.term(x1, 0n)}, am.args.map(A.Ag.args(r1)), hxs)
        case Con{A.Ag{+q1, +kn1, +x1}, +r1} Con{El.Arg{+q2, +x2}, +r2}:
          +ha = am.list.con_hd(El.Arg, El.Arg{q1, C.Canon.term(x1, 0n)}, El.Arg{q2, C.Canon.term(x2, 0n)},
            am.args.map(A.Ag.args(r1)), am.args.map(r2), hxs)
          +eq = Equal.cong(El.Arg, Bk.Quan, am.arg.q, El.Arg{q1, C.Canon.term(x1, 0n)}, El.Arg{q2, C.Canon.term(x2, 0n)}, ha)
          +ex = Equal.cong(El.Arg, Bk.Term, am.arg.x, El.Arg{q1, C.Canon.term(x1, 0n)}, El.Arg{q2, C.Canon.term(x2, 0n)}, ha)
          +er = am.list.con_tl(El.Arg, El.Arg{q1, C.Canon.term(x1, 0n)}, El.Arg{q2, C.Canon.term(x2, 0n)},
            am.args.map(A.Ag.args(r1)), am.args.map(r2), hxs)
          am.walk.mat(ds, k, h, m, e1, e2, q1, kn1, x1, r1, q2, x2, r2, eq, ex, er,
            am.walk.rel(ds, h, e1, e2, r1, r2, he, er),
            ys1 => ys2 => hys => am.walk.rel(ds, m, e1, e2, ys1, ys2, he, hys))
    case Bk.Term.Efq{}:
      match xs1 xs2:
        case Nil{} Nil{}:
          {==}
        case Nil{} Con{El.Arg{q2, x2}, r2}:
          am.list.nil_con(El.Arg,
            {Some{None{}} == None{} : Maybe<Maybe<Bk.Term>>},
            El.Arg{q2, C.Canon.term(x2, 0n)}, am.args.map(r2), hxs)
        case Con{A.Ag{q1, _, x1}, r1} Nil{}:
          am.list.con_nil(El.Arg,
            {None{} == Some{None{}} : Maybe<Maybe<Bk.Term>>},
            El.Arg{q1, C.Canon.term(x1, 0n)}, am.args.map(A.Ag.args(r1)), hxs)
        case Con{_, _} Con{_, _}:
          {==}
    case Bk.Term.Eql{a, b, T}:
      am.walk.leaf_ok(Bk.Term.Eql{a, b, T}, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Rfl{}:
      am.walk.leaf_ok(Bk.Term.Rfl{}, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Rwt{e, P, f}:
      am.walk.leaf_ok(Bk.Term.Rwt{e, P, f}, e1, e2, xs1, xs2, he, hxs)

def A.am.walk_eval(ds, t, e, xs):
  am.walk.rel(ds, t, e, A.Ag.terms(e), xs, A.Ag.args(xs), {==}, {==})

# Eval facts (ported from eval_facts.bend)
# ----------------------------------------

def am.P2(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

def am.p2.fst(-A: Data, -B: Data, p: am.P2(A, B)) -> A:
  (x, _) = p
  x

def am.p2.snd(-A: Data, -B: Data, p: am.P2(A, B)) -> B:
  (_, y) = p
  y

def am.w.if(b: Bool, -r: Maybe<Maybe<Bk.Term>>, -s: Maybe<Maybe<Bk.Term>>,
  h: {El.Eval.waits(El.Eval.walk.if(b, r)) == False{} : Bool},
  g: {El.Eval.waits(r) == False{} : Bool} -> {El.Eval.waits(s) == False{} : Bool}) ->
  {El.Eval.waits(El.Eval.walk.if(b, s)) == False{} : Bool}:
  match b:
    case True{}:
      g(h)
    case False{}:
      {==}

def am.w.pick(b: Bool, -r1: Maybe<Maybe<Bk.Term>>, -s1: Maybe<Maybe<Bk.Term>>, -r2: Maybe<Maybe<Bk.Term>>, -s2: Maybe<Maybe<Bk.Term>>,
  h: {El.Eval.waits(El.Eval.walk.pick(b, r1, s1)) == False{} : Bool},
  g1: {El.Eval.waits(r1) == False{} : Bool} -> {El.Eval.waits(r2) == False{} : Bool},
  g2: {El.Eval.waits(s1) == False{} : Bool} -> {El.Eval.waits(s2) == False{} : Bool}) ->
  {El.Eval.waits(El.Eval.walk.pick(b, r2, s2)) == False{} : Bool}:
  match b:
    case True{}:
      g1(h)
    case False{}:
      g2(h)

def am.w.app(b: Bool, -r: Maybe<Maybe<Bk.Term>>, -s: Maybe<Maybe<Bk.Term>>, -u: Bk.Term, -v: Bk.Term,
  h: {El.Eval.waits(El.Eval.walk.app(b, r, u)) == False{} : Bool},
  g: {El.Eval.waits(r) == False{} : Bool} -> {El.Eval.waits(s) == False{} : Bool}) ->
  {El.Eval.waits(El.Eval.walk.app(b, s, v)) == False{} : Bool}:
  match b:
    case True{}:
      g(h)
    case False{}:
      {==}

def am.WM(t: Bk.Term, e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, ys: List<&2, El.Arg>) -> Type:
  {El.Eval.waits(El.Eval.walk(t, e, List.append(&2, El.Arg, xs, ys))) == False{} : Bool}

def am.walk.more(t: Bk.Term, +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>,
  h: {El.Eval.waits(El.Eval.walk(t, e, xs)) == False{} : Bool}) -> am.WM(t, e, xs, ys):
  match t:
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
    case Bk.Term.Lam{+z0, +z1}:
      match xs:
        case Nil{}:
          am.ft(am.WM(Bk.Term.Lam{z0, z1}, e, Nil{}, ys), h)
        case Con{El.Arg{+q, +x}, +rest}:
          am.w.if(El.Quan.binds(z0, q, x), El.Eval.walk(z1, Con{x, e}, rest), El.Eval.walk(z1, Con{x, e}, List.append(&2, El.Arg, rest, ys)), h,
            hr => am.walk.more(z1, Con{x, e}, rest, ys, hr))
    case Bk.Term.App{+z0, +z1, +z2}:
      match z2:
        case Bk.Term.Var{+y0}:
          am.w.app(El.Term.takes(El.Term.head(z1)), El.Eval.walk(z1, e, Con{El.Arg{z0, El.Env.sub(e, y0)}, xs}),
            El.Eval.walk(z1, e, Con{El.Arg{z0, El.Env.sub(e, y0)}, List.append(&2, El.Arg, xs, ys)}),
            El.Term.spine(xs, El.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Var{y0}}, e, 0n)),
            El.Term.spine(List.append(&2, El.Arg, xs, ys), El.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Var{y0}}, e, 0n)), h,
            hr => am.walk.more(z1, e, Con{El.Arg{z0, El.Env.sub(e, y0)}, xs}, ys, hr))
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
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{+z0}:
      match xs:
        case Nil{}:
          am.ft(am.WM(Bk.Term.Prj{z0}, e, Nil{}, ys), h)
        case Con{El.Arg{+q, +x}, +rest}:
          match x:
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
            case Bk.Term.Tup{+y0, +y1, +y2}:
              am.w.if(El.Quan.live(q), El.Eval.walk(z0, e, Con{El.Arg{El.Quan.fld(y0, q), y1}, Con{El.Arg{q, y2}, rest}}),
                El.Eval.walk(z0, e, Con{El.Arg{El.Quan.fld(y0, q), y1}, Con{El.Arg{q, y2}, List.append(&2, El.Arg, rest, ys)}}), h,
                hr => am.walk.more(z0, e, Con{El.Arg{El.Quan.fld(y0, q), y1}, Con{El.Arg{q, y2}, rest}}, ys, hr))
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
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      match xs:
        case Nil{}:
          am.ft(am.WM(Bk.Term.Mat{z0, z1, z2}, e, Nil{}, ys), h)
        case Con{El.Arg{+q, +x}, +rest}:
          match x:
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
            case Bk.Term.Lab{+y0}:
              am.w.if(El.Quan.live(q), El.Eval.walk.pick(Sd.Name.is_eq(y0, z0), El.Eval.walk(z1, e, rest), El.Eval.walk(z2, e, Con{El.Arg{q, Bk.Term.Lab{y0}}, rest})),
                El.Eval.walk.pick(Sd.Name.is_eq(y0, z0), El.Eval.walk(z1, e, List.append(&2, El.Arg, rest, ys)), El.Eval.walk(z2, e, Con{El.Arg{q, Bk.Term.Lab{y0}}, List.append(&2, El.Arg, rest, ys)})), h,
                hr => am.w.pick(Sd.Name.is_eq(y0, z0), El.Eval.walk(z1, e, rest), El.Eval.walk(z2, e, Con{El.Arg{q, Bk.Term.Lab{y0}}, rest}),
                  El.Eval.walk(z1, e, List.append(&2, El.Arg, rest, ys)), El.Eval.walk(z2, e, Con{El.Arg{q, Bk.Term.Lab{y0}}, List.append(&2, El.Arg, rest, ys)}), hr,
                  a1 => am.walk.more(z1, e, rest, ys, a1), a2 => am.walk.more(z2, e, Con{El.Arg{q, Bk.Term.Lab{y0}}, rest}, ys, a2)))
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
    case Bk.Term.Efq{}:
      match xs:
        case Nil{}:
          am.ft(am.WM(Bk.Term.Efq{}, e, Nil{}, ys), h)
        case Con{_, _}:
          {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def am.cwd.more(mb: Maybe<Bk.Def>, xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>,
  h: {El.Eval.waits(El.Eval.callWalk.def(mb, xs)) == False{} : Bool}) ->
  {El.Eval.waits(El.Eval.callWalk.def(mb, List.append(&2, El.Arg, xs, ys))) == False{} : Bool}:
  match mb:
    case None{}:
      {==}
    case Some{Bk.Def{_, _, v, _}}:
      am.walk.more(v, Nil{}, xs, ys, h)

def am.cwh.more(+ds: List<&2, Bk.Def>, hd: Bk.Term, xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>,
  h: {El.Eval.waits(El.Eval.callWalk.head(ds, hd, xs)) == False{} : Bool}) ->
  {El.Eval.waits(El.Eval.callWalk.head(ds, hd, List.append(&2, El.Arg, xs, ys))) == False{} : Bool}:
  match hd:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{z0}:
      am.cwd.more(El.Book.get(ds, z0), xs, ys, h)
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

def am.args.app(t: Bk.Term, xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>) ->
  {El.Term.args(t, List.append(&2, El.Arg, xs, ys)) == List.append(&2, El.Arg, El.Term.args(t, xs), ys) : List<&2, El.Arg>}:
  match t:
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
    case Bk.Term.App{z0, z1, z2}:
      am.args.app(z1, Con{El.Arg{z0, z2}, xs}, ys)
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

def am.cw.app(+ds: List<&2, Bk.Def>, +u: Bk.Term, +q: Bk.Quan, +a: Bk.Term,
  h: {El.Eval.waits(El.Eval.callWalk(ds, u)) == False{} : Bool}) ->
  {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, u, a})) == False{} : Bool}:
  %Equal.sym(List<&2, El.Arg>, El.Term.args(u, List.append(&2, El.Arg, Nil{}, [El.Arg{q, a}])),
    List.append(&2, El.Arg, El.Term.args(u, Nil{}), [El.Arg{q, a}]), am.args.app(u, Nil{}, [El.Arg{q, a}])) :
    {El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(u), _)) == False{} : Bool}
  am.cwh.more(ds, El.Term.head(u), El.Term.args(u, Nil{}), [El.Arg{q, a}], h)

def am.cw.acc(+ds: List<&2, Bk.Def>, +f: Bk.Term, +acc: List<&2, El.Arg>,
  hw: {El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(f), El.Term.args(f, acc))) == True{} : Bool}) ->
  {El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(f), List.append(&2, El.Arg, El.Term.args(f, Nil{}), acc))) == True{} : Bool}:
  %am.args.app(f, Nil{}, acc) : {El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(f), _)) == True{} : Bool}
  hw

def am.cw.back(+ds: List<&2, Bk.Def>, +f: Bk.Term, +acc: List<&2, El.Arg>,
  hw: {El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(f), El.Term.args(f, acc))) == True{} : Bool}) ->
  {El.Eval.waits(El.Eval.callWalk(ds, f)) == True{} : Bool}:
  +hw2 = am.cw.acc(ds, f, acc, hw)
  am.bool.back(El.Eval.waits(El.Eval.callWalk(ds, f)), El.Eval.waits(El.Eval.callWalk(ds, f)),
    El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(f), List.append(&2, El.Arg, El.Term.args(f, Nil{}), acc))), {==},
    e => am.cwh.more(ds, El.Term.head(f), El.Term.args(f, Nil{}), acc, e), hw2)

def am.vals.tf(+ds: List<&2, Bk.Def>, u: Bk.Term, ht: {El.Eval.vals(ds, u, True{}) == True{} : Bool}) ->
  {El.Eval.vals(ds, u, False{}) == El.Eval.waits(El.Eval.callWalk(ds, u)) : Bool}:
  match u:
    case Bk.Term.Var{+z0}:
      am.ff({El.Eval.vals(ds, Bk.Term.Var{z0}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Var{z0})) : Bool}, ht)
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      am.ff({El.Eval.vals(ds, Bk.Term.Ann{z0, z1}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Ann{z0, z1})) : Bool}, ht)
    case Bk.Term.Let{+z0, +z1, +z2}:
      am.ff({El.Eval.vals(ds, Bk.Term.Let{z0, z1, z2}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Let{z0, z1, z2})) : Bool}, ht)
    case Bk.Term.Typ{+z0}:
      am.ff({El.Eval.vals(ds, Bk.Term.Typ{z0}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Typ{z0})) : Bool}, ht)
    case Bk.Term.Min{+z0, +z1}:
      am.ff({El.Eval.vals(ds, Bk.Term.Min{z0, z1}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Min{z0, z1})) : Bool}, ht)
    case Bk.Term.All{+z0, +z1, +z2}:
      am.ff({El.Eval.vals(ds, Bk.Term.All{z0, z1, z2}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.All{z0, z1, z2})) : Bool}, ht)
    case Bk.Term.Lam{+z0, +z1}:
      am.ff({El.Eval.vals(ds, Bk.Term.Lam{z0, z1}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Lam{z0, z1})) : Bool}, ht)
    case Bk.Term.App{+z0, +z1, +z2}:
      %Equal.sym(Bool, Bool.and(El.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z2, False{}))), True{}, ht) :
        {Bool.and(_, El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2}))) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2})) : Bool}
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      am.ff({El.Eval.vals(ds, Bk.Term.Sig{z0, z1, z2}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Sig{z0, z1, z2})) : Bool}, ht)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      am.ff({El.Eval.vals(ds, Bk.Term.Tup{z0, z1, z2}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Tup{z0, z1, z2})) : Bool}, ht)
    case Bk.Term.Prj{+z0}:
      am.ff({El.Eval.vals(ds, Bk.Term.Prj{z0}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Prj{z0})) : Bool}, ht)
    case Bk.Term.Enu{+z0}:
      am.ff({El.Eval.vals(ds, Bk.Term.Enu{z0}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Enu{z0})) : Bool}, ht)
    case Bk.Term.Lab{+z0}:
      am.ff({El.Eval.vals(ds, Bk.Term.Lab{z0}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Lab{z0})) : Bool}, ht)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      am.ff({El.Eval.vals(ds, Bk.Term.Mat{z0, z1, z2}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Mat{z0, z1, z2})) : Bool}, ht)
    case Bk.Term.Efq{}:
      am.ff({El.Eval.vals(ds, Bk.Term.Efq{}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Efq{})) : Bool}, ht)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      am.ff({El.Eval.vals(ds, Bk.Term.Eql{z0, z1, z2}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Eql{z0, z1, z2})) : Bool}, ht)
    case Bk.Term.Rfl{}:
      am.ff({El.Eval.vals(ds, Bk.Term.Rfl{}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Rfl{})) : Bool}, ht)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      am.ff({El.Eval.vals(ds, Bk.Term.Rwt{z0, z1, z2}, False{}) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.Rwt{z0, z1, z2})) : Bool}, ht)

def am.call.none(ok: Bool, r: Maybe<Maybe<Bk.Term>>, h: {El.Eval.waits(r) == True{} : Bool}) -> {El.Eval.call.if(ok, r) == None{} : Maybe<Bk.Term>}:
  match ok:
    case True{}:
      match r:
        case None{}:
          am.ff({El.Eval.call.if(True{}, None{}) == None{} : Maybe<Bk.Term>}, h)
        case Some{+s}:
          match s:
            case None{}:
              {==}
            case Some{+u}:
              am.ff({El.Eval.call.if(True{}, Some{Some{u}}) == None{} : Maybe<Bk.Term>}, h)
    case False{}:
      {==}

def am.redex.call(+ds: List<&2, Bk.Def>, g: Bk.Term, +q: Bk.Quan, +x: Bk.Term, ht: {El.Eval.vals(ds, g, True{}) == True{} : Bool}) ->
  {El.Eval.redex(ds, q, g, x) == El.Eval.call(ds, Bk.Term.App{q, g, x}) : Maybe<Bk.Term>}:
  match g:
    case Bk.Term.Var{+z0}:
      am.ff({El.Eval.redex(ds, q, Bk.Term.Var{z0}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Var{z0}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      am.ff({El.Eval.redex(ds, q, Bk.Term.Ann{z0, z1}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Ann{z0, z1}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Let{+z0, +z1, +z2}:
      am.ff({El.Eval.redex(ds, q, Bk.Term.Let{z0, z1, z2}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Let{z0, z1, z2}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Typ{+z0}:
      am.ff({El.Eval.redex(ds, q, Bk.Term.Typ{z0}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Typ{z0}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Min{+z0, +z1}:
      am.ff({El.Eval.redex(ds, q, Bk.Term.Min{z0, z1}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Min{z0, z1}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.All{+z0, +z1, +z2}:
      am.ff({El.Eval.redex(ds, q, Bk.Term.All{z0, z1, z2}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.All{z0, z1, z2}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Lam{+z0, +z1}:
      am.ff({El.Eval.redex(ds, q, Bk.Term.Lam{z0, z1}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Lam{z0, z1}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      am.ff({El.Eval.redex(ds, q, Bk.Term.Sig{z0, z1, z2}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Sig{z0, z1, z2}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      am.ff({El.Eval.redex(ds, q, Bk.Term.Tup{z0, z1, z2}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Tup{z0, z1, z2}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Prj{+z0}:
      am.ff({El.Eval.redex(ds, q, Bk.Term.Prj{z0}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Enu{+z0}:
      am.ff({El.Eval.redex(ds, q, Bk.Term.Enu{z0}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Enu{z0}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Lab{+z0}:
      am.ff({El.Eval.redex(ds, q, Bk.Term.Lab{z0}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Lab{z0}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      am.ff({El.Eval.redex(ds, q, Bk.Term.Mat{z0, z1, z2}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Efq{}:
      am.ff({El.Eval.redex(ds, q, Bk.Term.Efq{}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Efq{}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      am.ff({El.Eval.redex(ds, q, Bk.Term.Eql{z0, z1, z2}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Eql{z0, z1, z2}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Rfl{}:
      am.ff({El.Eval.redex(ds, q, Bk.Term.Rfl{}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Rfl{}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      am.ff({El.Eval.redex(ds, q, Bk.Term.Rwt{z0, z1, z2}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Rwt{z0, z1, z2}, x}) : Maybe<Bk.Term>}, ht)

def am.app.none(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, sf: Maybe<Bk.Term>, vf: Bool, live: Bool, sx: Maybe<Bk.Term>, vx: Bool, -r: Maybe<Bk.Term>,
  esf: {sf == None{} : Maybe<Bk.Term>}, hx: {Bool.or(Bool.not(live), vx) == True{} : Bool},
  esx: {vx == True{} : Bool} -> {sx == None{} : Maybe<Bk.Term>}, er: {r == None{} : Maybe<Bk.Term>}) ->
  {El.Eval.step.app(q, f, x, sf, vf, live, sx, vx, r) == None{} : Maybe<Bk.Term>}:
  match sf:
    case Some{+f2}:
      Empty.absurd({El.Eval.step.app(q, f, x, Some{f2}, vf, live, sx, vx, r) == None{} : Maybe<Bk.Term>}, am.sm.ne(f2, esf))
    case None{}:
      match vf:
        case False{}:
          {==}
        case True{}:
          match live:
            case False{}:
              er
            case True{}:
              match sx:
                case Some{+x2}:
                  Empty.absurd({El.Eval.step.app(q, f, x, None{}, True{}, True{}, Some{x2}, vx, r) == None{} : Maybe<Bk.Term>}, am.sm.ne(x2, esx(hx)))
                case None{}:
                  match vx:
                    case True{}:
                      er
                    case False{}:
                      {==}

def am.tup.none(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, live: Bool, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>,
  +hx: {Bool.or(Bool.not(live), va) == True{} : Bool}, esa: {va == True{} : Bool} -> {sa == None{} : Maybe<Bk.Term>},
  esb: {sb == None{} : Maybe<Bk.Term>}) -> {El.Eval.step.tup(q, a, b, live, sa, va, sb) == None{} : Maybe<Bk.Term>}:
  match live:
    case False{}:
      %Equal.sym(Maybe<Bk.Term>, sb, None{}, esb) : {El.Eval.step.tup_b(q, a, _) == None{} : Maybe<Bk.Term>}
      {==}
    case True{}:
      match sa:
        case Some{+a2}:
          Empty.absurd({El.Eval.step.tup(q, a, b, True{}, Some{a2}, va, sb) == None{} : Maybe<Bk.Term>}, am.sm.ne(a2, esa(hx)))
        case None{}:
          match va:
            case True{}:
              %Equal.sym(Maybe<Bk.Term>, sb, None{}, esb) : {El.Eval.step.tup_b(q, a, _) == None{} : Maybe<Bk.Term>}
              {==}
            case False{}:
              {==}

def am.SH(a: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, +acc: List<&2, El.Arg>) -> Data:
  match a:
    case False{}:
      {El.Eval.vals(ds, t, False{}) == True{} : Bool}
    case True{}:
      am.P2({El.Eval.vals(ds, t, True{}) == True{} : Bool},
        {El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(t), El.Term.args(t, acc))) == True{} : Bool})

def am.stops(t: Bk.Term, a: Bool, +ds: List<&2, Bk.Def>, +acc: List<&2, El.Arg>, +h: am.SH(a, ds, t, acc)) ->
  {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}:
  match t:
    case Bk.Term.Var{+z0}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          am.ff({El.Eval.step(ds, Bk.Term.Var{z0}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Ref{+z0}:
      match a:
        case False{}:
          am.call.none(True{}, El.Eval.callWalk(ds, Bk.Term.Ref{z0}), h)
        case True{}:
          (ht, hw) = h
          am.call.none(True{}, El.Eval.callWalk(ds, Bk.Term.Ref{z0}), am.cw.back(ds, Bk.Term.Ref{z0}, acc, hw))
    case Bk.Term.Ann{+z0, +z1}:
      match a:
        case False{}:
          am.ff({El.Eval.step(ds, Bk.Term.Ann{z0, z1}) == None{} : Maybe<Bk.Term>}, h)
        case True{}:
          (ht, hw) = h
          am.ff({El.Eval.step(ds, Bk.Term.Ann{z0, z1}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Let{+z0, +z1, +z2}:
      match a:
        case False{}:
          am.ff({El.Eval.step(ds, Bk.Term.Let{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, h)
        case True{}:
          (ht, hw) = h
          am.ff({El.Eval.step(ds, Bk.Term.Let{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Typ{+z0}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          am.ff({El.Eval.step(ds, Bk.Term.Typ{z0}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Min{+z0, +z1}:
      match a:
        case False{}:
          am.ff({El.Eval.step(ds, Bk.Term.Min{z0, z1}) == None{} : Maybe<Bk.Term>}, h)
        case True{}:
          (ht, hw) = h
          am.ff({El.Eval.step(ds, Bk.Term.Min{z0, z1}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.All{+z0, +z1, +z2}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          am.ff({El.Eval.step(ds, Bk.Term.All{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Lam{+z0, +z1}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          am.ff({El.Eval.step(ds, Bk.Term.Lam{z0, z1}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.App{+z0, +z1, +z2}:
      match a:
        case False{}:
          +ok = am.and.l(Bool.and(El.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z2, False{}))), El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2})), h)
          +hw = am.and.r(Bool.and(El.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z2, False{}))), El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2})), h)
          +hg = am.and.l(El.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z2, False{})), ok)
          +hx = am.and.r(El.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z2, False{})), ok)
          +er = Equal.trans(Maybe<Bk.Term>, El.Eval.redex(ds, z0, z1, z2), El.Eval.call(ds, Bk.Term.App{z0, z1, z2}), None{},
            am.redex.call(ds, z1, z0, z2, hg),
            am.call.none(El.Eval.vals(ds, Bk.Term.App{z0, z1, z2}, True{}), El.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2}), hw))
          am.app.none(z0, z1, z2, El.Eval.step(ds, z1), El.Eval.vals(ds, z1, False{}), El.Quan.live(z0), El.Eval.step(ds, z2), El.Eval.vals(ds, z2, False{}),
            El.Eval.redex(ds, z0, z1, z2), am.stops(z1, True{}, ds, [El.Arg{z0, z2}], (hg, hw)), hx, e => am.stops(z2, False{}, ds, Nil{}, e), er)
        case True{}:
          (+ht, +hw) = h
          +hg = am.and.l(El.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z2, False{})), ht)
          +hx = am.and.r(El.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z2, False{})), ht)
          +er = Equal.trans(Maybe<Bk.Term>, El.Eval.redex(ds, z0, z1, z2), El.Eval.call(ds, Bk.Term.App{z0, z1, z2}), None{},
            am.redex.call(ds, z1, z0, z2, hg),
            am.call.none(El.Eval.vals(ds, Bk.Term.App{z0, z1, z2}, True{}), El.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2}), am.cw.back(ds, Bk.Term.App{z0, z1, z2}, acc, hw)))
          am.app.none(z0, z1, z2, El.Eval.step(ds, z1), El.Eval.vals(ds, z1, False{}), El.Quan.live(z0), El.Eval.step(ds, z2), El.Eval.vals(ds, z2, False{}),
            El.Eval.redex(ds, z0, z1, z2), am.stops(z1, True{}, ds, Con{El.Arg{z0, z2}, acc}, (hg, hw)), hx, e => am.stops(z2, False{}, ds, Nil{}, e), er)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          am.ff({El.Eval.step(ds, Bk.Term.Sig{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      match a:
        case False{}:
          +hx = am.and.l(Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z1, False{})), El.Eval.vals(ds, z2, False{}), h)
          +hb = am.and.r(Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z1, False{})), El.Eval.vals(ds, z2, False{}), h)
          am.tup.none(z0, z1, z2, El.Quan.live(z0), El.Eval.step(ds, z1), El.Eval.vals(ds, z1, False{}), El.Eval.step(ds, z2), hx,
            e => am.stops(z1, False{}, ds, Nil{}, e), am.stops(z2, False{}, ds, Nil{}, hb))
        case True{}:
          (ht, hw) = h
          am.ff({El.Eval.step(ds, Bk.Term.Tup{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Prj{+z0}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          am.ff({El.Eval.step(ds, Bk.Term.Prj{z0}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Enu{+z0}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          am.ff({El.Eval.step(ds, Bk.Term.Enu{z0}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Lab{+z0}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          am.ff({El.Eval.step(ds, Bk.Term.Lab{z0}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          am.ff({El.Eval.step(ds, Bk.Term.Mat{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Efq{}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          am.ff({El.Eval.step(ds, Bk.Term.Efq{}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          am.ff({El.Eval.step(ds, Bk.Term.Eql{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Rfl{}:
      match a:
        case False{}:
          {==}
        case True{}:
          (ht, hw) = h
          am.ff({El.Eval.step(ds, Bk.Term.Rfl{}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      match a:
        case False{}:
          am.ff({El.Eval.step(ds, Bk.Term.Rwt{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, h)
        case True{}:
          (ht, hw) = h
          am.ff({El.Eval.step(ds, Bk.Term.Rwt{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)

def am.ev.stops(+ds: List<&2, Bk.Def>, +t: Bk.Term, h: {El.Eval.vals(ds, t, False{}) == True{} : Bool}) ->
  {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}:
  am.stops(t, False{}, ds, Nil{}, h)

def am.rwt.none(+e: Bk.Term, +p: Bk.Term, +f: Bk.Term, se: Maybe<Bk.Term>, ve: Bool, ese: {se == None{} : Maybe<Bk.Term>},
  eve: {ve == False{} : Bool}) -> {El.Eval.step.rwt(e, p, f, se, ve) == None{} : Maybe<Bk.Term>}:
  match se:
    case Some{+e2}:
      Empty.absurd({El.Eval.step.rwt(e, p, f, Some{e2}, ve) == None{} : Maybe<Bk.Term>}, am.sm.ne(e2, ese))
    case None{}:
      match ve:
        case True{}:
          am.ft({El.Eval.step.rwt(e, p, f, None{}, True{}) == None{} : Maybe<Bk.Term>}, eve)
        case False{}:
          {==}

def am.min.none(+a: Bk.Term, +b: Bk.Term, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>, +vb: Bool, mt: Maybe<Bk.Term>,
  esa: {sa == None{} : Maybe<Bk.Term>}, eva: {va == False{} : Bool}) -> {El.Eval.step.min(a, b, sa, va, sb, vb, mt) == None{} : Maybe<Bk.Term>}:
  match sa:
    case Some{+a2}:
      Empty.absurd({El.Eval.step.min(a, b, Some{a2}, va, sb, vb, mt) == None{} : Maybe<Bk.Term>}, am.sm.ne(a2, esa))
    case None{}:
      match va:
        case True{}:
          am.ft({El.Eval.step.min(a, b, None{}, True{}, sb, vb, mt) == None{} : Maybe<Bk.Term>}, eva)
        case False{}:
          {==}

def am.min.none2(+a: Bk.Term, +b: Bk.Term, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>, vb: Bool, mt: Maybe<Bk.Term>,
  esa: {sa == None{} : Maybe<Bk.Term>}, eva: {va == True{} : Bool}, esb: {sb == None{} : Maybe<Bk.Term>}, evb: {vb == False{} : Bool}) ->
  {El.Eval.step.min(a, b, sa, va, sb, vb, mt) == None{} : Maybe<Bk.Term>}:
  match sa:
    case Some{+a2}:
      Empty.absurd({El.Eval.step.min(a, b, Some{a2}, va, sb, vb, mt) == None{} : Maybe<Bk.Term>}, am.sm.ne(a2, esa))
    case None{}:
      match va:
        case False{}:
          {==}
        case True{}:
          match sb:
            case Some{+b2}:
              Empty.absurd({El.Eval.step.min(a, b, None{}, True{}, Some{b2}, vb, mt) == None{} : Maybe<Bk.Term>}, am.sm.ne(b2, esb))
            case None{}:
              match vb:
                case True{}:
                  am.ft({El.Eval.step.min(a, b, None{}, True{}, None{}, True{}, mt) == None{} : Maybe<Bk.Term>}, evb)
                case False{}:
                  {==}

def am.let.none(+q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, live: Bool, sv: Maybe<Bk.Term>, vv: Bool, +fits: Bool, el: {live == True{} : Bool},
  esv: {sv == None{} : Maybe<Bk.Term>}, evv: {vv == False{} : Bool}) -> {El.Eval.step.let(q, v, f, live, sv, vv, fits) == None{} : Maybe<Bk.Term>}:
  match live:
    case False{}:
      am.ff({El.Eval.step.let(q, v, f, False{}, sv, vv, fits) == None{} : Maybe<Bk.Term>}, el)
    case True{}:
      match sv:
        case Some{+v2}:
          Empty.absurd({El.Eval.step.let(q, v, f, True{}, Some{v2}, vv, fits) == None{} : Maybe<Bk.Term>}, am.sm.ne(v2, esv))
        case None{}:
          match vv:
            case True{}:
              am.ft({El.Eval.step.let(q, v, f, True{}, None{}, True{}, fits) == None{} : Maybe<Bk.Term>}, evv)
            case False{}:
              {==}

def am.tupb.none(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, live: Bool, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>, el: {live == True{} : Bool},
  esa: {sa == None{} : Maybe<Bk.Term>}, eva: {va == False{} : Bool}) -> {El.Eval.step.tup(q, a, b, live, sa, va, sb) == None{} : Maybe<Bk.Term>}:
  match live:
    case False{}:
      am.ff({El.Eval.step.tup(q, a, b, False{}, sa, va, sb) == None{} : Maybe<Bk.Term>}, el)
    case True{}:
      match sa:
        case Some{+a2}:
          Empty.absurd({El.Eval.step.tup(q, a, b, True{}, Some{a2}, va, sb) == None{} : Maybe<Bk.Term>}, am.sm.ne(a2, esa))
        case None{}:
          match va:
            case True{}:
              am.ft({El.Eval.step.tup(q, a, b, True{}, None{}, True{}, sb) == None{} : Maybe<Bk.Term>}, eva)
            case False{}:
              {==}

def am.appf.none(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, sf: Maybe<Bk.Term>, vf: Bool, +live: Bool, sx: Maybe<Bk.Term>, +vx: Bool, r: Maybe<Bk.Term>,
  esf: {sf == None{} : Maybe<Bk.Term>}, evf: {vf == False{} : Bool}) -> {El.Eval.step.app(q, f, x, sf, vf, live, sx, vx, r) == None{} : Maybe<Bk.Term>}:
  match sf:
    case Some{+f2}:
      Empty.absurd({El.Eval.step.app(q, f, x, Some{f2}, vf, live, sx, vx, r) == None{} : Maybe<Bk.Term>}, am.sm.ne(f2, esf))
    case None{}:
      match vf:
        case True{}:
          am.ft({El.Eval.step.app(q, f, x, None{}, True{}, live, sx, vx, r) == None{} : Maybe<Bk.Term>}, evf)
        case False{}:
          {==}

def am.appx.none(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, sf: Maybe<Bk.Term>, vf: Bool, live: Bool, sx: Maybe<Bk.Term>, vx: Bool, r: Maybe<Bk.Term>,
  el: {live == True{} : Bool}, esf: {sf == None{} : Maybe<Bk.Term>}, esx: {sx == None{} : Maybe<Bk.Term>},
  evx: {vx == False{} : Bool}) -> {El.Eval.step.app(q, f, x, sf, vf, live, sx, vx, r) == None{} : Maybe<Bk.Term>}:
  match sf:
    case Some{+f2}:
      Empty.absurd({El.Eval.step.app(q, f, x, Some{f2}, vf, live, sx, vx, r) == None{} : Maybe<Bk.Term>}, am.sm.ne(f2, esf))
    case None{}:
      match vf:
        case False{}:
          {==}
        case True{}:
          match live:
            case False{}:
              am.ff({El.Eval.step.app(q, f, x, None{}, True{}, False{}, sx, vx, r) == None{} : Maybe<Bk.Term>}, el)
            case True{}:
              match sx:
                case Some{+x2}:
                  Empty.absurd({El.Eval.step.app(q, f, x, None{}, True{}, True{}, Some{x2}, vx, r) == None{} : Maybe<Bk.Term>}, am.sm.ne(x2, esx))
                case None{}:
                  match vx:
                    case True{}:
                      am.ft({El.Eval.step.app(q, f, x, None{}, True{}, True{}, None{}, True{}, r) == None{} : Maybe<Bk.Term>}, evx)
                    case False{}:
                      {==}

def am.Stk(+ds: List<&2, Bk.Def>, t: Bk.Term) -> Data:
  am.P2({El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}, {El.Eval.vals(ds, t, False{}) == False{} : Bool})

def am.vapp.f(b: Bool, +ds: List<&2, Bk.Def>, +q: Bk.Quan, +u: Bk.Term, +a: Bk.Term, +eb: {El.Eval.vals(ds, u, True{}) == b : Bool},
  hv: {El.Eval.vals(ds, u, False{}) == False{} : Bool}) -> {El.Eval.vals(ds, Bk.Term.App{q, u, a}, False{}) == False{} : Bool}:
  match b:
    case False{}:
      %Equal.sym(Bool, El.Eval.vals(ds, u, True{}), False{}, eb) :
        {Bool.and(Bool.and(_, Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, a, False{}))), El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, u, a}))) == False{} : Bool}
      {==}
    case True{}:
      +ew = Equal.trans(Bool, El.Eval.waits(El.Eval.callWalk(ds, u)), El.Eval.vals(ds, u, False{}), False{},
        Equal.sym(Bool, El.Eval.vals(ds, u, False{}), El.Eval.waits(El.Eval.callWalk(ds, u)), am.vals.tf(ds, u, eb)), hv)
      %Equal.sym(Bool, El.Eval.vals(ds, u, True{}), True{}, eb) :
        {Bool.and(Bool.and(_, Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, a, False{}))), El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, u, a}))) == False{} : Bool}
      am.and.f(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, a, False{})), El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, u, a})), am.cw.app(ds, u, q, a, ew))

def am.vfun.f(l: Bool, va: Bool, vu: Bool, +w: Bool, el: {l == True{} : Bool}, ev: {vu == False{} : Bool}) ->
  {Bool.and(Bool.and(va, Bool.or(Bool.not(l), vu)), w) == False{} : Bool}:
  match l:
    case False{}:
      am.ff({Bool.and(Bool.and(va, Bool.or(Bool.not(False{}), vu)), w) == False{} : Bool}, el)
    case True{}:
      match va:
        case True{}:
          match vu:
            case True{}:
              am.ft({Bool.and(Bool.and(True{}, Bool.or(Bool.not(True{}), True{})), w) == False{} : Bool}, ev)
            case False{}:
              {==}
        case False{}:
          {==}

def am.vtup.f(l: Bool, vu: Bool, +vb: Bool, el: {l == True{} : Bool}, ev: {vu == False{} : Bool}) ->
  {Bool.and(Bool.or(Bool.not(l), vu), vb) == False{} : Bool}:
  match l:
    case False{}:
      am.ff({Bool.and(Bool.or(Bool.not(False{}), vu), vb) == False{} : Bool}, el)
    case True{}:
      match vu:
        case True{}:
          am.ft({Bool.and(Bool.or(Bool.not(True{}), True{}), vb) == False{} : Bool}, ev)
        case False{}:
          {==}

def am.stuck1(+ds: List<&2, Bk.Def>, fr: A.AF, +u: Bk.Term, +ok: {A.AF.ok(ds, fr) == True{} : Bool},
  +hs: {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}, +hv: {El.Eval.vals(ds, u, False{}) == False{} : Bool}) ->
  am.Stk(ds, A.AF.plug(fr, u)):
  match fr:
    case A.AF{+kind, +q, +k, +a, +b}:
      match kind:
        case A.FK.arg{}:
          (am.appf.none(q, u, a, El.Eval.step(ds, u), El.Eval.vals(ds, u, False{}), El.Quan.live(q), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}),
            El.Eval.redex(ds, q, u, a), hs, hv),
           am.vapp.f(El.Eval.vals(ds, u, True{}), ds, q, u, a, {==}, hv))
        case A.FK.val{}:
          (am.appf.none(q, u, a, El.Eval.step(ds, u), El.Eval.vals(ds, u, False{}), El.Quan.live(q), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}),
            El.Eval.redex(ds, q, u, a), hs, hv),
           am.vapp.f(El.Eval.vals(ds, u, True{}), ds, q, u, a, {==}, hv))
        case A.FK.fun{}:
          +el = am.and.l(El.Quan.live(q), El.Eval.vals(ds, a, False{}), ok)
          +ea = am.and.r(El.Quan.live(q), El.Eval.vals(ds, a, False{}), ok)
          (am.appx.none(q, a, u, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Quan.live(q), El.Eval.step(ds, u), El.Eval.vals(ds, u, False{}),
            El.Eval.redex(ds, q, a, u), el, am.ev.stops(ds, a, ea), hs, hv),
           am.vfun.f(El.Quan.live(q), El.Eval.vals(ds, a, True{}), El.Eval.vals(ds, u, False{}), El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, a, u})), el, hv))
        case A.FK.let{}:
          (am.let.none(q, u, a, El.Quan.live(q), El.Eval.step(ds, u), El.Eval.vals(ds, u, False{}), El.Quan.fits(q, u), ok, hs, hv), {==})
        case A.FK.tupb{}:
          (am.tupb.none(q, u, a, El.Quan.live(q), El.Eval.step(ds, u), El.Eval.vals(ds, u, False{}), El.Eval.step(ds, a), ok, hs, hv),
           am.vtup.f(El.Quan.live(q), El.Eval.vals(ds, u, False{}), El.Eval.vals(ds, a, False{}), ok, hv))
        case A.FK.tupa{}:
          (am.tup.none(q, a, u, El.Quan.live(q), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, u), ok, e => am.ev.stops(ds, a, e), hs),
           am.and.f(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, a, False{})), El.Eval.vals(ds, u, False{}), hv))
        case A.FK.rwt{}:
          (am.rwt.none(u, a, b, El.Eval.step(ds, u), El.Eval.vals(ds, u, False{}), hs, hv), {==})
        case A.FK.minb{}:
          (am.min.none(u, a, El.Eval.step(ds, u), El.Eval.vals(ds, u, False{}), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.meet(u, a), hs, hv), {==})
        case A.FK.mina{}:
          (am.min.none2(a, u, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, u), El.Eval.vals(ds, u, False{}), El.Eval.meet(a, u),
            am.ev.stops(ds, a, ok), ok, hs, hv), {==})

def am.ev.stuck.go(+ds: List<&2, Bk.Def>, fs: List<&2, A.AF>, +u: Bk.Term, +hfs: {A.AFs.ok(ds, fs) == True{} : Bool}, st: am.Stk(ds, u)) ->
  am.Stk(ds, A.AF.plugs(fs, u)):
  match fs:
    case Nil{}:
      st
    case Con{+fr, +rest}:
      (hs, hv) = st
      +ok = am.and.l(A.AF.ok(ds, fr), A.AFs.ok(ds, rest), hfs)
      +oks = am.and.r(A.AF.ok(ds, fr), A.AFs.ok(ds, rest), hfs)
      am.ev.stuck.go(ds, rest, A.AF.plug(fr, u), oks, am.stuck1(ds, fr, u, ok, hs, hv))

def am.ev.stuck(+ds: List<&2, Bk.Def>, fs: List<&2, A.AF>, +u: Bk.Term, hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  hs: {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}, hv: {El.Eval.vals(ds, u, False{}) == False{} : Bool}) ->
  am.Stk(ds, A.AF.plugs(fs, u)):
  am.ev.stuck.go(ds, fs, u, hfs, (hs, hv))

# Frame steps, canonicality and measures
# --------------------------------------

def am.plug.step.app(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +v: Bk.Term,
  sf: Maybe<Bk.Term>, vf: Bool, live: Bool, sx: Maybe<Bk.Term>, vx: Bool, r: Maybe<Bk.Term>,
  esf: {sf == None{} : Maybe<Bk.Term>}, evf: {vf == True{} : Bool}, el: {live == True{} : Bool},
  esx: {sx == Some{v} : Maybe<Bk.Term>}) ->
  {El.Eval.step.app(q, f, x, sf, vf, live, sx, vx, r) == Some{Bk.Term.App{q, f, v}} : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, sf, None{}, esf) : {El.Eval.step.app(q, f, x, _, vf, live, sx, vx, r) == Some{Bk.Term.App{q, f, v}} : Maybe<Bk.Term>}
  %Equal.sym(Bool, vf, True{}, evf) : {El.Eval.step.app(q, f, x, None{}, _, live, sx, vx, r) == Some{Bk.Term.App{q, f, v}} : Maybe<Bk.Term>}
  %Equal.sym(Bool, live, True{}, el) : {El.Eval.step.app(q, f, x, None{}, True{}, _, sx, vx, r) == Some{Bk.Term.App{q, f, v}} : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, sx, Some{v}, esx) : {El.Eval.step.app(q, f, x, None{}, True{}, True{}, _, vx, r) == Some{Bk.Term.App{q, f, v}} : Maybe<Bk.Term>}
  {==}

def am.plug.step.tupa(+q: Bk.Quan, +a: Bk.Term, +u: Bk.Term, +v: Bk.Term,
  live: Bool, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>,
  +hx: {Bool.or(Bool.not(live), va) == True{} : Bool},
  esa: {va == True{} : Bool} -> {sa == None{} : Maybe<Bk.Term>},
  esb: {sb == Some{v} : Maybe<Bk.Term>}) ->
  {El.Eval.step.tup(q, a, u, live, sa, va, sb) == Some{Bk.Term.Tup{q, a, v}} : Maybe<Bk.Term>}:
  match live:
    case False{}:
      %Equal.sym(Maybe<Bk.Term>, sb, Some{v}, esb) : {El.Eval.step.tup_b(q, a, _) == Some{Bk.Term.Tup{q, a, v}} : Maybe<Bk.Term>}
      {==}
    case True{}:
      %Equal.sym(Maybe<Bk.Term>, sa, None{}, esa(hx)) : {El.Eval.step.tup(q, a, u, True{}, _, va, sb) == Some{Bk.Term.Tup{q, a, v}} : Maybe<Bk.Term>}
      %Equal.sym(Bool, va, True{}, hx) : {El.Eval.step.tup(q, a, u, True{}, None{}, _, sb) == Some{Bk.Term.Tup{q, a, v}} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, sb, Some{v}, esb) : {El.Eval.step.tup_b(q, a, _) == Some{Bk.Term.Tup{q, a, v}} : Maybe<Bk.Term>}
      {==}

def am.plug.step.mina(+a: Bk.Term, +u: Bk.Term, +v: Bk.Term,
  sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>, vb: Bool, m: Maybe<Bk.Term>,
  esa: {sa == None{} : Maybe<Bk.Term>}, eva: {va == True{} : Bool}, esb: {sb == Some{v} : Maybe<Bk.Term>}) ->
  {El.Eval.step.min(a, u, sa, va, sb, vb, m) == Some{Bk.Term.Min{a, v}} : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, sa, None{}, esa) : {El.Eval.step.min(a, u, _, va, sb, vb, m) == Some{Bk.Term.Min{a, v}} : Maybe<Bk.Term>}
  %Equal.sym(Bool, va, True{}, eva) : {El.Eval.step.min(a, u, None{}, _, sb, vb, m) == Some{Bk.Term.Min{a, v}} : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, sb, Some{v}, esb) : {El.Eval.step.min(a, u, None{}, True{}, _, vb, m) == Some{Bk.Term.Min{a, v}} : Maybe<Bk.Term>}
  {==}

def am.plug.step(+ds: List<&2, Bk.Def>, fr: A.AF, +u: Bk.Term, +v: Bk.Term,
  +ok: {A.AF.ok(ds, fr) == True{} : Bool}, +hs: {El.Eval.step(ds, u) == Some{v} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, A.AF.plug(fr, u)) == Some{A.AF.plug(fr, v)} : Maybe<Bk.Term>}:
  match fr:
    case A.AF{+kind, +q, +k, +a, +b}:
      match kind:
        case A.FK.arg{}:
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, u), Some{v}, hs) :
            {El.Eval.step.app(q, u, a, _, El.Eval.vals(ds, u, False{}), El.Quan.live(q), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}),
              El.Eval.redex(ds, q, u, a)) == Some{Bk.Term.App{q, v, a}} : Maybe<Bk.Term>}
          {==}
        case A.FK.val{}:
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, u), Some{v}, hs) :
            {El.Eval.step.app(q, u, a, _, El.Eval.vals(ds, u, False{}), El.Quan.live(q), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}),
              El.Eval.redex(ds, q, u, a)) == Some{Bk.Term.App{q, v, a}} : Maybe<Bk.Term>}
          {==}
        case A.FK.fun{}:
          +el = am.and.l(El.Quan.live(q), El.Eval.vals(ds, a, False{}), ok)
          +ea = am.and.r(El.Quan.live(q), El.Eval.vals(ds, a, False{}), ok)
          am.plug.step.app(q, a, u, v, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Quan.live(q),
            El.Eval.step(ds, u), El.Eval.vals(ds, u, False{}), El.Eval.redex(ds, q, a, u), am.ev.stops(ds, a, ea), ea, el, hs)
        case A.FK.let{}:
          %Equal.sym(Bool, El.Quan.live(q), True{}, ok) :
            {El.Eval.step.let(q, u, a, _, El.Eval.step(ds, u), El.Eval.vals(ds, u, False{}), El.Quan.fits(q, u)) == Some{Bk.Term.Let{q, v, a}} : Maybe<Bk.Term>}
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, u), Some{v}, hs) :
            {El.Eval.step.let(q, u, a, True{}, _, El.Eval.vals(ds, u, False{}), El.Quan.fits(q, u)) == Some{Bk.Term.Let{q, v, a}} : Maybe<Bk.Term>}
          {==}
        case A.FK.tupb{}:
          %Equal.sym(Bool, El.Quan.live(q), True{}, ok) :
            {El.Eval.step.tup(q, u, a, _, El.Eval.step(ds, u), El.Eval.vals(ds, u, False{}), El.Eval.step(ds, a)) == Some{Bk.Term.Tup{q, v, a}} : Maybe<Bk.Term>}
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, u), Some{v}, hs) :
            {El.Eval.step.tup(q, u, a, True{}, _, El.Eval.vals(ds, u, False{}), El.Eval.step(ds, a)) == Some{Bk.Term.Tup{q, v, a}} : Maybe<Bk.Term>}
          {==}
        case A.FK.tupa{}:
          am.plug.step.tupa(q, a, u, v, El.Quan.live(q), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, u),
            ok, e => am.ev.stops(ds, a, e), hs)
        case A.FK.rwt{}:
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, u), Some{v}, hs) :
            {El.Eval.step.rwt(u, a, b, _, El.Eval.vals(ds, u, False{})) == Some{Bk.Term.Rwt{v, a, b}} : Maybe<Bk.Term>}
          {==}
        case A.FK.minb{}:
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, u), Some{v}, hs) :
            {El.Eval.step.min(u, a, _, El.Eval.vals(ds, u, False{}), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.meet(u, a)) ==
             Some{Bk.Term.Min{v, a}} : Maybe<Bk.Term>}
          {==}
        case A.FK.mina{}:
          am.plug.step.mina(a, u, v, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, u), El.Eval.vals(ds, u, False{}),
            El.Eval.meet(a, u), am.ev.stops(ds, a, ok), ok, hs)

def am.plugs.step(+ds: List<&2, Bk.Def>, fs: List<&2, A.AF>, +u: Bk.Term, +v: Bk.Term,
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool}, hs: {El.Eval.step(ds, u) == Some{v} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, A.AF.plugs(fs, u)) == Some{A.AF.plugs(fs, v)} : Maybe<Bk.Term>}:
  match fs:
    case Nil{}:
      hs
    case Con{+fr, +rest}:
      +ok = am.and.l(A.AF.ok(ds, fr), A.AFs.ok(ds, rest), hfs)
      +oks = am.and.r(A.AF.ok(ds, fr), A.AFs.ok(ds, rest), hfs)
      am.plugs.step(ds, rest, A.AF.plug(fr, u), A.AF.plug(fr, v), oks, am.plug.step(ds, fr, u, v, ok, hs))

# Subterm projections for canonicality
def am.app.f(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.App{_, f, _}:
      f
    case _:
      Bk.Term.Efq{}

def am.app.x(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.App{_, _, x}:
      x
    case _:
      Bk.Term.Efq{}

def am.let.v(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Let{_, v, _}:
      v
    case _:
      Bk.Term.Efq{}

def am.let.f(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Let{_, _, f}:
      f
    case _:
      Bk.Term.Efq{}

def am.rwt.e(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Rwt{e, _, _}:
      e
    case _:
      Bk.Term.Efq{}

def am.rwt.p(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Rwt{_, P, _}:
      P
    case _:
      Bk.Term.Efq{}

def am.rwt.f(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Rwt{_, _, f}:
      f
    case _:
      Bk.Term.Efq{}

def am.min.a(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Min{a, _}:
      a
    case _:
      Bk.Term.Efq{}

def am.min.b(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Min{_, b}:
      b
    case _:
      Bk.Term.Efq{}

def am.ann.x(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Ann{x, _}:
      x
    case _:
      Bk.Term.Efq{}

def am.prj.h(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Prj{h}:
      h
    case _:
      Bk.Term.Efq{}

def am.mat.h(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Mat{_, h, _}:
      h
    case _:
      Bk.Term.Efq{}

def am.mat.m(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Mat{_, _, m}:
      m
    case _:
      Bk.Term.Efq{}

def am.plug.canon(fr: A.AF, +u: Bk.Term, +v: Bk.Term, +hc: {C.Canon.term(A.AF.plug(fr, u), 0n) == A.AF.plug(fr, u) : Bk.Term}) ->
  am.P2({C.Canon.term(u, 0n) == u : Bk.Term}, {C.Canon.term(A.AF.plug(fr, v), 0n) == A.AF.plug(fr, C.Canon.term(v, 0n)) : Bk.Term}):
  match fr:
    case A.AF{+kind, +q, +k, +a, +b}:
      match kind:
        case A.FK.arg{}:
          +hu = Equal.cong(Bk.Term, Bk.Term, am.app.f, C.Canon.term(Bk.Term.App{q, u, a}, 0n), Bk.Term.App{q, u, a}, hc)
          +ha = Equal.cong(Bk.Term, Bk.Term, am.app.x, C.Canon.term(Bk.Term.App{q, u, a}, 0n), Bk.Term.App{q, u, a}, hc)
          (hu, Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{q, C.Canon.term(v, 0n), z}, C.Canon.term(a, 0n), a, ha))
        case A.FK.val{}:
          +hu = Equal.cong(Bk.Term, Bk.Term, am.app.f, C.Canon.term(Bk.Term.App{q, u, a}, 0n), Bk.Term.App{q, u, a}, hc)
          +ha = Equal.cong(Bk.Term, Bk.Term, am.app.x, C.Canon.term(Bk.Term.App{q, u, a}, 0n), Bk.Term.App{q, u, a}, hc)
          (hu, Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{q, C.Canon.term(v, 0n), z}, C.Canon.term(a, 0n), a, ha))
        case A.FK.fun{}:
          +ha = Equal.cong(Bk.Term, Bk.Term, am.app.f, C.Canon.term(Bk.Term.App{q, a, u}, 0n), Bk.Term.App{q, a, u}, hc)
          +hu = Equal.cong(Bk.Term, Bk.Term, am.app.x, C.Canon.term(Bk.Term.App{q, a, u}, 0n), Bk.Term.App{q, a, u}, hc)
          (hu, Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{q, z, C.Canon.term(v, 0n)}, C.Canon.term(a, 0n), a, ha))
        case A.FK.let{}:
          +hu = Equal.cong(Bk.Term, Bk.Term, am.let.v, C.Canon.term(Bk.Term.Let{q, u, a}, 0n), Bk.Term.Let{q, u, a}, hc)
          +ha = Equal.cong(Bk.Term, Bk.Term, am.let.f, C.Canon.term(Bk.Term.Let{q, u, a}, 0n), Bk.Term.Let{q, u, a}, hc)
          (hu, Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Let{q, C.Canon.term(v, 0n), z}, C.Canon.term(a, 1n), a, ha))
        case A.FK.tupb{}:
          +hu = Equal.cong(Bk.Term, Bk.Term, am.tup.a, C.Canon.term(Bk.Term.Tup{q, u, a}, 0n), Bk.Term.Tup{q, u, a}, hc)
          +ha = Equal.cong(Bk.Term, Bk.Term, am.tup.b, C.Canon.term(Bk.Term.Tup{q, u, a}, 0n), Bk.Term.Tup{q, u, a}, hc)
          (hu, Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Tup{q, C.Canon.term(v, 0n), z}, C.Canon.term(a, 0n), a, ha))
        case A.FK.tupa{}:
          +ha = Equal.cong(Bk.Term, Bk.Term, am.tup.a, C.Canon.term(Bk.Term.Tup{q, a, u}, 0n), Bk.Term.Tup{q, a, u}, hc)
          +hu = Equal.cong(Bk.Term, Bk.Term, am.tup.b, C.Canon.term(Bk.Term.Tup{q, a, u}, 0n), Bk.Term.Tup{q, a, u}, hc)
          (hu, Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Tup{q, z, C.Canon.term(v, 0n)}, C.Canon.term(a, 0n), a, ha))
        case A.FK.rwt{}:
          +hu = Equal.cong(Bk.Term, Bk.Term, am.rwt.e, C.Canon.term(Bk.Term.Rwt{u, a, b}, 0n), Bk.Term.Rwt{u, a, b}, hc)
          +ha = Equal.cong(Bk.Term, Bk.Term, am.rwt.p, C.Canon.term(Bk.Term.Rwt{u, a, b}, 0n), Bk.Term.Rwt{u, a, b}, hc)
          +hb = Equal.cong(Bk.Term, Bk.Term, am.rwt.f, C.Canon.term(Bk.Term.Rwt{u, a, b}, 0n), Bk.Term.Rwt{u, a, b}, hc)
          (hu, Equal.trans(Bk.Term,
            Bk.Term.Rwt{C.Canon.term(v, 0n), C.Canon.term(a, 2n), C.Canon.term(b, 0n)},
            Bk.Term.Rwt{C.Canon.term(v, 0n), a, C.Canon.term(b, 0n)},
            Bk.Term.Rwt{C.Canon.term(v, 0n), a, b},
            Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Rwt{C.Canon.term(v, 0n), z, C.Canon.term(b, 0n)}, C.Canon.term(a, 2n), a, ha),
            Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Rwt{C.Canon.term(v, 0n), a, z}, C.Canon.term(b, 0n), b, hb)))
        case A.FK.minb{}:
          +hu = Equal.cong(Bk.Term, Bk.Term, am.min.a, C.Canon.term(Bk.Term.Min{u, a}, 0n), Bk.Term.Min{u, a}, hc)
          +ha = Equal.cong(Bk.Term, Bk.Term, am.min.b, C.Canon.term(Bk.Term.Min{u, a}, 0n), Bk.Term.Min{u, a}, hc)
          (hu, Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Min{C.Canon.term(v, 0n), z}, C.Canon.term(a, 0n), a, ha))
        case A.FK.mina{}:
          +ha = Equal.cong(Bk.Term, Bk.Term, am.min.a, C.Canon.term(Bk.Term.Min{a, u}, 0n), Bk.Term.Min{a, u}, hc)
          +hu = Equal.cong(Bk.Term, Bk.Term, am.min.b, C.Canon.term(Bk.Term.Min{a, u}, 0n), Bk.Term.Min{a, u}, hc)
          (hu, Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Min{z, C.Canon.term(v, 0n)}, C.Canon.term(a, 0n), a, ha))

def am.plugs.canon(fs: List<&2, A.AF>, +u: Bk.Term, +v: Bk.Term,
  +hc: {C.Canon.term(A.AF.plugs(fs, u), 0n) == A.AF.plugs(fs, u) : Bk.Term}) ->
  am.P2({C.Canon.term(u, 0n) == u : Bk.Term}, {C.Canon.term(A.AF.plugs(fs, v), 0n) == A.AF.plugs(fs, C.Canon.term(v, 0n)) : Bk.Term}):
  match fs:
    case Nil{}:
      (hc, {==})
    case Con{+fr, +rest}:
      +p1 = am.plugs.canon(rest, A.AF.plug(fr, u), A.AF.plug(fr, v), hc)
      +hc1 = am.p2.fst({C.Canon.term(A.AF.plug(fr, u), 0n) == A.AF.plug(fr, u) : Bk.Term},
        {C.Canon.term(A.AF.plugs(rest, A.AF.plug(fr, v)), 0n) == A.AF.plugs(rest, C.Canon.term(A.AF.plug(fr, v), 0n)) : Bk.Term}, p1)
      +he1 = am.p2.snd({C.Canon.term(A.AF.plug(fr, u), 0n) == A.AF.plug(fr, u) : Bk.Term},
        {C.Canon.term(A.AF.plugs(rest, A.AF.plug(fr, v)), 0n) == A.AF.plugs(rest, C.Canon.term(A.AF.plug(fr, v), 0n)) : Bk.Term}, p1)
      +p2 = am.plug.canon(fr, u, v, hc1)
      +hu = am.p2.fst({C.Canon.term(u, 0n) == u : Bk.Term},
        {C.Canon.term(A.AF.plug(fr, v), 0n) == A.AF.plug(fr, C.Canon.term(v, 0n)) : Bk.Term}, p2)
      +he2 = am.p2.snd({C.Canon.term(u, 0n) == u : Bk.Term},
        {C.Canon.term(A.AF.plug(fr, v), 0n) == A.AF.plug(fr, C.Canon.term(v, 0n)) : Bk.Term}, p2)
      (hu, Equal.trans(Bk.Term,
        C.Canon.term(A.AF.plugs(rest, A.AF.plug(fr, v)), 0n),
        A.AF.plugs(rest, C.Canon.term(A.AF.plug(fr, v), 0n)),
        A.AF.plugs(rest, A.AF.plug(fr, C.Canon.term(v, 0n))),
        he1,
        Equal.cong(Bk.Term, Bk.Term, z => A.AF.plugs(rest, z), C.Canon.term(A.AF.plug(fr, v), 0n), A.AF.plug(fr, C.Canon.term(v, 0n)), he2)))

# Outcome helpers
# ---------------

def am.ok.halt2(+ds: List<&2, Bk.Def>, +s: A.AS,
  hs: {El.Eval.step(ds, A.AS.term(s)) == None{} : Maybe<Bk.Term>},
  hv: {El.Eval.vals(ds, A.AS.term(s), False{}) == False{} : Bool}) ->
  {A.AO.ok(ds, s, A.AO.halt{2, []}) == True{} : Bool}:
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, A.AS.term(s)), None{}, hs) :
    {C.Tm.none(C.Canon.opt(_)) && A.AO.res(2, Pg.Program.result.if(El.Eval.vals(ds, A.AS.term(s), False{}), A.AS.term(s)), []) == True{} : Bool}
  %Equal.sym(Bool, El.Eval.vals(ds, A.AS.term(s), False{}), False{}, hv) :
    {A.AO.res(2, Pg.Program.result.if(_, A.AS.term(s)), []) == True{} : Bool}
  {==}

def am.ok.stuck(+ds: List<&2, Bk.Def>, +s: A.AS, +fs: List<&2, A.AF>, +u: Bk.Term,
  +et: {A.AS.term(s) == A.AF.plugs(fs, u) : Bk.Term},
  hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  hs: {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>},
  hv: {El.Eval.vals(ds, u, False{}) == False{} : Bool}) ->
  {A.AO.ok(ds, s, A.AO.halt{2, []}) == True{} : Bool}:
  +st = am.ev.stuck(ds, fs, u, hfs, hs, hv)
  +hs2 = am.p2.fst({El.Eval.step(ds, A.AF.plugs(fs, u)) == None{} : Maybe<Bk.Term>},
    {El.Eval.vals(ds, A.AF.plugs(fs, u), False{}) == False{} : Bool}, st)
  +hv2 = am.p2.snd({El.Eval.step(ds, A.AF.plugs(fs, u)) == None{} : Maybe<Bk.Term>},
    {El.Eval.vals(ds, A.AF.plugs(fs, u), False{}) == False{} : Bool}, st)
  am.ok.halt2(ds, s,
    Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, A.AS.term(s)), El.Eval.step(ds, A.AF.plugs(fs, u)), None{},
      Equal.cong(Bk.Term, Maybe<Bk.Term>, z => El.Eval.step(ds, z), A.AS.term(s), A.AF.plugs(fs, u), et), hs2),
    Equal.trans(Bool, El.Eval.vals(ds, A.AS.term(s), False{}), El.Eval.vals(ds, A.AF.plugs(fs, u), False{}), False{},
      Equal.cong(Bk.Term, Bool, z => El.Eval.vals(ds, z, False{}), A.AS.term(s), A.AF.plugs(fs, u), et), hv2))

def am.cong.canon_is(+a: Bk.Term, +b: Bk.Term, e: {a == b : Bk.Term}) -> {C.Canon.is(a) == C.Canon.is(b) : Bool}:
  %e : {C.Canon.is(a) == C.Canon.is(_) : Bool}
  {==}

def am.ok.adm(+ds: List<&2, Bk.Def>, +s: A.AS, +s2: A.AS,
  +et: {A.AS.term(s2) == A.AS.term(s) : Bk.Term},
  hw: {Nat.is_lt(A.AS.w(s2), A.AS.w(s)) == True{} : Bool},
  hcan: {C.Canon.is(A.AS.term(s)) == True{} : Bool},
  hfs2: {A.AFs.ok(ds, A.AS.fs(s2)) == True{} : Bool},
  hret2: {Bool.or(Bool.not(A.AS.ret(s2)), El.Eval.vals(ds, A.AS.focus(s2), False{})) == True{} : Bool}) ->
  {A.AO.ok(ds, s, A.AO.next{s2}) == True{} : Bool}:
  +hcan2 = Equal.trans(Bool, C.Canon.is(A.AS.term(s2)), C.Canon.is(A.AS.term(s)), True{},
    am.cong.canon_is(A.AS.term(s2), A.AS.term(s), et), hcan)
  +hok0 = am.and.i(Bool.and(A.AFs.ok(ds, A.AS.fs(s2)), Bool.or(Bool.not(A.AS.ret(s2)), El.Eval.vals(ds, A.AS.focus(s2), False{}))),
    C.Canon.is(A.AS.term(s2)),
    am.and.i(A.AFs.ok(ds, A.AS.fs(s2)), Bool.or(Bool.not(A.AS.ret(s2)), El.Eval.vals(ds, A.AS.focus(s2), False{})), hfs2, hret2),
    hcan2)
  +heq = Equal.trans(Bool, C.Term.is_eq(A.AS.term(s2), A.AS.term(s)), C.Term.is_eq(A.AS.term(s), A.AS.term(s)), True{},
    Equal.cong(Bk.Term, Bool, z => C.Term.is_eq(z, A.AS.term(s)), A.AS.term(s2), A.AS.term(s), et),
    C.term.is_eq_refl(A.AS.term(s)))
  +hadm = am.and.i(C.Term.is_eq(A.AS.term(s2), A.AS.term(s)), Nat.is_lt(A.AS.w(s2), A.AS.w(s)), heq, hw)
  am.and.i(A.AS.ok0(ds, s2), Bool.or(A.AO.adm(s, s2), C.Tm.is(C.CStep(ds, A.AS.term(s)), A.AS.term(s2))),
    hok0, am.or.l(A.AO.adm(s, s2), C.Tm.is(C.CStep(ds, A.AS.term(s)), A.AS.term(s2)), hadm))

def am.ok.step(+ds: List<&2, Bk.Def>, +s: A.AS, +s2: A.AS, +fs: List<&2, A.AF>, +u: Bk.Term, +v: Bk.Term,
  +et1: {A.AS.term(s) == A.AF.plugs(fs, u) : Bk.Term},
  +et2: {A.AS.term(s2) == A.AF.plugs(fs, C.Canon.term(v, 0n)) : Bk.Term},
  +hfs1: {A.AFs.ok(ds, fs) == True{} : Bool},
  +hcan1: {C.Canon.is(A.AS.term(s)) == True{} : Bool},
  +hstep: {El.Eval.step(ds, u) == Some{v} : Maybe<Bk.Term>},
  +hfs2: {A.AFs.ok(ds, A.AS.fs(s2)) == True{} : Bool},
  +hret2: {Bool.or(Bool.not(A.AS.ret(s2)), El.Eval.vals(ds, A.AS.focus(s2), False{})) == True{} : Bool}) ->
  {A.AO.ok(ds, s, A.AO.next{s2}) == True{} : Bool}:
  +hcf = C.term.is_eq_ok(C.Canon.term(A.AF.plugs(fs, u), 0n), A.AF.plugs(fs, u),
    Equal.trans(Bool, C.Canon.is(A.AF.plugs(fs, u)), C.Canon.is(A.AS.term(s)), True{},
      am.cong.canon_is(A.AF.plugs(fs, u), A.AS.term(s), Equal.sym(Bk.Term, A.AS.term(s), A.AF.plugs(fs, u), et1)),
      hcan1))
  +he = am.p2.snd({C.Canon.term(u, 0n) == u : Bk.Term},
    {C.Canon.term(A.AF.plugs(fs, v), 0n) == A.AF.plugs(fs, C.Canon.term(v, 0n)) : Bk.Term},
    am.plugs.canon(fs, u, v, hcf))
  +hcs2 = Equal.trans(Bk.Term, C.Canon.term(A.AF.plugs(fs, v), 0n), A.AF.plugs(fs, C.Canon.term(v, 0n)), A.AS.term(s2),
    he, Equal.sym(Bk.Term, A.AS.term(s2), A.AF.plugs(fs, C.Canon.term(v, 0n)), et2))
  +hc2 = Equal.trans(Bk.Term, C.Canon.term(A.AS.term(s2), 0n), C.Canon.term(C.Canon.term(A.AF.plugs(fs, v), 0n), 0n), A.AS.term(s2),
    Equal.cong(Bk.Term, Bk.Term, z => C.Canon.term(z, 0n), A.AS.term(s2), C.Canon.term(A.AF.plugs(fs, v), 0n),
      Equal.sym(Bk.Term, C.Canon.term(A.AF.plugs(fs, v), 0n), A.AS.term(s2), hcs2)),
    Equal.trans(Bk.Term, C.Canon.term(C.Canon.term(A.AF.plugs(fs, v), 0n), 0n), C.Canon.term(A.AF.plugs(fs, v), 0n), A.AS.term(s2),
      C.canon.idem(A.AF.plugs(fs, v), 0n), hcs2))
  +hcan2 = Equal.trans(Bool, C.Canon.is(A.AS.term(s2)), C.Term.is_eq(A.AS.term(s2), A.AS.term(s2)), True{},
    Equal.cong(Bk.Term, Bool, z => C.Term.is_eq(z, A.AS.term(s2)), C.Canon.term(A.AS.term(s2), 0n), A.AS.term(s2), hc2),
    C.term.is_eq_refl(A.AS.term(s2)))
  +hok0 = am.and.i(Bool.and(A.AFs.ok(ds, A.AS.fs(s2)), Bool.or(Bool.not(A.AS.ret(s2)), El.Eval.vals(ds, A.AS.focus(s2), False{}))),
    C.Canon.is(A.AS.term(s2)),
    am.and.i(A.AFs.ok(ds, A.AS.fs(s2)), Bool.or(Bool.not(A.AS.ret(s2)), El.Eval.vals(ds, A.AS.focus(s2), False{})), hfs2, hret2),
    hcan2)
  +hcs = Equal.trans(Maybe<Bk.Term>, C.CStep(ds, A.AS.term(s)), C.Canon.opt(Some{A.AF.plugs(fs, v)}), Some{A.AS.term(s2)},
    Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, C.Canon.opt,
      El.Eval.step(ds, A.AS.term(s)), Some{A.AF.plugs(fs, v)},
      Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, A.AS.term(s)), El.Eval.step(ds, A.AF.plugs(fs, u)), Some{A.AF.plugs(fs, v)},
        Equal.cong(Bk.Term, Maybe<Bk.Term>, z => El.Eval.step(ds, z), A.AS.term(s), A.AF.plugs(fs, u), et1),
        am.plugs.step(ds, fs, u, v, hfs1, hstep))),
    Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z}, C.Canon.term(A.AF.plugs(fs, v), 0n), A.AS.term(s2), hcs2))
  +htmis = Equal.trans(Bool, C.Tm.is(C.CStep(ds, A.AS.term(s)), A.AS.term(s2)), C.Term.is_eq(A.AS.term(s2), A.AS.term(s2)), True{},
    Equal.cong(Maybe<Bk.Term>, Bool, z => C.Tm.is(z, A.AS.term(s2)), C.CStep(ds, A.AS.term(s)), Some{A.AS.term(s2)}, hcs),
    C.term.is_eq_refl(A.AS.term(s2)))
  am.and.i(A.AS.ok0(ds, s2), Bool.or(A.AO.adm(s, s2), C.Tm.is(C.CStep(ds, A.AS.term(s)), A.AS.term(s2))),
    hok0, am.or.r(A.AO.adm(s, s2), C.Tm.is(C.CStep(ds, A.AS.term(s)), A.AS.term(s2)), htmis))

# Measure arithmetic
# ------------------

def am.nat.add_assoc(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), am.nat.add_assoc(p, b, c))

def am.nat.add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, am.nat.add_zero(b))
    case 1n+p:
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, b), Nat.add(b, p), am.nat.add_comm(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), am.nat.add_succ(b, p)))

def am.nat.lt_add_l(+k: Nat, +a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(k, a), Nat.add(k, b)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+p:
      am.nat.lt_add_l(p, a, b, h)

def am.nat.lt_add_r_both(+a: Nat, +b: Nat, +k: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(a, k), Nat.add(b, k)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(a, k), Nat.add(b, k)), Nat.is_lt(a, b), True{}, am.nat.lt_add_both(a, b, k), h)

def am.nat.lt_succ(+a: Nat) -> {Nat.is_lt(a, 1n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      am.nat.lt_succ(p)

def am.nat.lt_plus_l(+a: Nat, +b: Nat, +k: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(a, Nat.add(k, b)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(k, b), Nat.add(b, k), am.nat.add_comm(k, b)) : {Nat.is_lt(a, _) == True{} : Bool}
  am.nat.lt_add_r(a, b, k, h)

def am.nat.size_pos(t: Bk.Term) -> {Nat.is_lt(0n, Pg.Term.size(t)) == True{} : Bool}:
  match t:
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

def am.w3.pos(+t: Bk.Term) -> {Nat.is_lt(0n, A.AS.w3(t)) == True{} : Bool}:
  am.nat.lt_add_r(0n, Pg.Term.size(t), Nat.add(Pg.Term.size(t), Pg.Term.size(t)), am.nat.size_pos(t))

def am.triple.succ(+x: Nat) -> {Nat.add(1n+x, Nat.add(1n+x, 1n+x)) == 3n+Nat.add(x, Nat.add(x, x)) : Nat}:
  %Equal.sym(Nat, Nat.add(x, 1n+x), 1n+Nat.add(x, x), am.nat.add_succ(x, x)) :
    {1n+Nat.add(x, 1n+_) == 3n+Nat.add(x, Nat.add(x, x)) : Nat}
  %Equal.sym(Nat, Nat.add(x, 2n+Nat.add(x, x)), 2n+Nat.add(x, Nat.add(x, x)),
    Equal.trans(Nat, Nat.add(x, 2n+Nat.add(x, x)), 1n+Nat.add(x, 1n+Nat.add(x, x)), 2n+Nat.add(x, Nat.add(x, x)),
      am.nat.add_succ(x, 1n+Nat.add(x, x)),
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(x, 1n+Nat.add(x, x)), 1n+Nat.add(x, Nat.add(x, x)), am.nat.add_succ(x, Nat.add(x, x))))) :
    {1n+_ == 3n+Nat.add(x, Nat.add(x, x)) : Nat}
  {==}

def am.add4(+a: Nat, +b: Nat, +c: Nat, +d: Nat) ->
  {Nat.add(Nat.add(a, b), Nat.add(c, d)) == Nat.add(Nat.add(a, c), Nat.add(b, d)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.add(c, d)), Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(Nat.add(a, c), Nat.add(b, d)),
    am.nat.add_assoc(a, b, Nat.add(c, d)),
    Equal.trans(Nat, Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(a, Nat.add(c, Nat.add(b, d))), Nat.add(Nat.add(a, c), Nat.add(b, d)),
      Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(b, Nat.add(c, d)), Nat.add(c, Nat.add(b, d)),
        Equal.trans(Nat, Nat.add(b, Nat.add(c, d)), Nat.add(Nat.add(b, c), d), Nat.add(c, Nat.add(b, d)),
          Equal.sym(Nat, Nat.add(Nat.add(b, c), d), Nat.add(b, Nat.add(c, d)), am.nat.add_assoc(b, c, d)),
          Equal.trans(Nat, Nat.add(Nat.add(b, c), d), Nat.add(Nat.add(c, b), d), Nat.add(c, Nat.add(b, d)),
            Equal.cong(Nat, Nat, z => Nat.add(z, d), Nat.add(b, c), Nat.add(c, b), am.nat.add_comm(b, c)),
            am.nat.add_assoc(c, b, d)))),
      Equal.sym(Nat, Nat.add(Nat.add(a, c), Nat.add(b, d)), Nat.add(a, Nat.add(c, Nat.add(b, d))), am.nat.add_assoc(a, c, Nat.add(b, d)))))

def am.triple.add(+x: Nat, +y: Nat) ->
  {Nat.add(Nat.add(x, y), Nat.add(Nat.add(x, y), Nat.add(x, y))) == Nat.add(Nat.add(x, Nat.add(x, x)), Nat.add(y, Nat.add(y, y))) : Nat}:
  Equal.trans(Nat,
    Nat.add(Nat.add(x, y), Nat.add(Nat.add(x, y), Nat.add(x, y))),
    Nat.add(Nat.add(x, y), Nat.add(Nat.add(x, x), Nat.add(y, y))),
    Nat.add(Nat.add(x, Nat.add(x, x)), Nat.add(y, Nat.add(y, y))),
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(x, y), z),
      Nat.add(Nat.add(x, y), Nat.add(x, y)), Nat.add(Nat.add(x, x), Nat.add(y, y)),
      am.add4(x, y, x, y)),
    am.add4(x, y, Nat.add(x, x), Nat.add(y, y)))

def am.w3.bin(+a: Nat, +b: Nat) ->
  {Nat.add(1n+Nat.add(a, b), Nat.add(1n+Nat.add(a, b), 1n+Nat.add(a, b))) ==
   3n+Nat.add(Nat.add(a, Nat.add(a, a)), Nat.add(b, Nat.add(b, b))) : Nat}:
  Equal.trans(Nat,
    Nat.add(1n+Nat.add(a, b), Nat.add(1n+Nat.add(a, b), 1n+Nat.add(a, b))),
    3n+Nat.add(Nat.add(a, b), Nat.add(Nat.add(a, b), Nat.add(a, b))),
    3n+Nat.add(Nat.add(a, Nat.add(a, a)), Nat.add(b, Nat.add(b, b))),
    am.triple.succ(Nat.add(a, b)),
    Equal.cong(Nat, Nat, z => 3n+z,
      Nat.add(Nat.add(a, b), Nat.add(Nat.add(a, b), Nat.add(a, b))),
      Nat.add(Nat.add(a, Nat.add(a, a)), Nat.add(b, Nat.add(b, b))),
      am.triple.add(a, b)))

# Helper: a + (k + (b + w)) < 3 + (a + b) + w when k < 3
def am.w.bin_lt(+a: Nat, +b: Nat, +w: Nat, +k: Nat, hk: {Nat.is_lt(k, 3n) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(a, Nat.add(Nat.add(k, b), w)), Nat.add(3n+Nat.add(a, b), w)) == True{} : Bool}:
  +e1 = Equal.trans(Nat, Nat.add(a, Nat.add(Nat.add(k, b), w)), Nat.add(Nat.add(a, Nat.add(k, b)), w),
    Nat.add(Nat.add(k, Nat.add(a, b)), w),
    Equal.sym(Nat, Nat.add(Nat.add(a, Nat.add(k, b)), w), Nat.add(a, Nat.add(Nat.add(k, b), w)), am.nat.add_assoc(a, Nat.add(k, b), w)),
    Equal.cong(Nat, Nat, z => Nat.add(z, w), Nat.add(a, Nat.add(k, b)), Nat.add(k, Nat.add(a, b)),
      Equal.trans(Nat, Nat.add(a, Nat.add(k, b)), Nat.add(Nat.add(a, k), b), Nat.add(k, Nat.add(a, b)),
        Equal.sym(Nat, Nat.add(Nat.add(a, k), b), Nat.add(a, Nat.add(k, b)), am.nat.add_assoc(a, k, b)),
        Equal.trans(Nat, Nat.add(Nat.add(a, k), b), Nat.add(Nat.add(k, a), b), Nat.add(k, Nat.add(a, b)),
          Equal.cong(Nat, Nat, z => Nat.add(z, b), Nat.add(a, k), Nat.add(k, a), am.nat.add_comm(a, k)),
          am.nat.add_assoc(k, a, b)))))
  %Equal.sym(Nat, Nat.add(a, Nat.add(Nat.add(k, b), w)), Nat.add(Nat.add(k, Nat.add(a, b)), w), e1) :
    {Nat.is_lt(_, Nat.add(3n+Nat.add(a, b), w)) == True{} : Bool}
  am.nat.lt_add_r_both(Nat.add(k, Nat.add(a, b)), Nat.add(3n, Nat.add(a, b)), w,
    am.nat.lt_add_r_both(k, 3n, Nat.add(a, b), hk))

# Helper: a + (k + w) < 3 + (a + b) + w when k < 3
def am.w.bin_drop_r(+a: Nat, +b: Nat, +w: Nat, +k: Nat, hk: {Nat.is_lt(k, 3n) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(a, Nat.add(k, w)), Nat.add(3n+Nat.add(a, b), w)) == True{} : Bool}:
  +e1 = Equal.trans(Nat, Nat.add(a, Nat.add(k, w)), Nat.add(Nat.add(a, k), w), Nat.add(Nat.add(k, a), w),
    Equal.sym(Nat, Nat.add(Nat.add(a, k), w), Nat.add(a, Nat.add(k, w)), am.nat.add_assoc(a, k, w)),
    Equal.cong(Nat, Nat, z => Nat.add(z, w), Nat.add(a, k), Nat.add(k, a), am.nat.add_comm(a, k)))
  %Equal.sym(Nat, Nat.add(a, Nat.add(k, w)), Nat.add(Nat.add(k, a), w), e1) :
    {Nat.is_lt(_, Nat.add(3n+Nat.add(a, b), w)) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(3n, Nat.add(a, b)), Nat.add(Nat.add(3n, a), b),
    Equal.sym(Nat, Nat.add(Nat.add(3n, a), b), Nat.add(3n, Nat.add(a, b)), am.nat.add_assoc(3n, a, b))) :
    {Nat.is_lt(Nat.add(Nat.add(k, a), w), Nat.add(_, w)) == True{} : Bool}
  am.nat.lt_add_r_both(Nat.add(k, a), Nat.add(Nat.add(3n, a), b), w,
    am.nat.lt_add_r(Nat.add(k, a), Nat.add(3n, a), b, am.nat.lt_add_r_both(k, 3n, a, hk)))

# Helper: b + (k + w) < 3 + (a + b) + w when k < 3
def am.w.bin_drop_l(+a: Nat, +b: Nat, +w: Nat, +k: Nat, hk: {Nat.is_lt(k, 3n) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(b, Nat.add(k, w)), Nat.add(3n+Nat.add(a, b), w)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(a, b), Nat.add(b, a), am.nat.add_comm(a, b)) :
    {Nat.is_lt(Nat.add(b, Nat.add(k, w)), Nat.add(3n+_, w)) == True{} : Bool}
  am.w.bin_drop_r(b, a, w, k, hk)

# Helper: a + (k + w) < (k + 1) + a + w
def am.w.swap_lt(+a: Nat, +w: Nat, +k: Nat) ->
  {Nat.is_lt(Nat.add(a, Nat.add(k, w)), Nat.add(1n+Nat.add(k, a), w)) == True{} : Bool}:
  +e1 = Equal.trans(Nat, Nat.add(a, Nat.add(k, w)), Nat.add(Nat.add(a, k), w), Nat.add(Nat.add(k, a), w),
    Equal.sym(Nat, Nat.add(Nat.add(a, k), w), Nat.add(a, Nat.add(k, w)), am.nat.add_assoc(a, k, w)),
    Equal.cong(Nat, Nat, z => Nat.add(z, w), Nat.add(a, k), Nat.add(k, a), am.nat.add_comm(a, k)))
  %Equal.sym(Nat, Nat.add(a, Nat.add(k, w)), Nat.add(Nat.add(k, a), w), e1) :
    {Nat.is_lt(_, Nat.add(1n+Nat.add(k, a), w)) == True{} : Bool}
  am.nat.lt_add_r_both(Nat.add(k, a), 1n+Nat.add(k, a), w, am.nat.lt_succ(Nat.add(k, a)))

# Walk invariants and calls
# -------------------------

def am.ag.ok(+ds: List<&2, Bk.Def>, a: A.Ag) -> Bool:
  match a:
    case A.Ag{_, k, t}:
      Bool.not(k) || El.Eval.vals(ds, t, False{})

def am.ags.ok(+ds: List<&2, Bk.Def>, xs: List<&2, A.Ag>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{a, r}:
      am.ag.ok(ds, a) && am.ags.ok(ds, r)

def am.ags.canon(xs: List<&2, A.Ag>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{A.Ag{_, _, t}, r}:
      C.Canon.is(t) && am.ags.canon(r)

def am.aw.ok(+ds: List<&2, Bk.Def>, w: A.AW) -> Bool:
  match w:
    case A.AW.leaf{_, _, +xs}:
      am.ags.ok(ds, xs) && am.ags.canon(xs)
    case A.AW.waits{}:
      True{}
    case A.AW.none{}:
      True{}

def am.walk.if_ok(+ds: List<&2, Bk.Def>, b: Bool, -w: A.AW, hw: {am.aw.ok(ds, w) == True{} : Bool}) ->
  {am.aw.ok(ds, A.AM.walk.if(b, w)) == True{} : Bool}:
  match b:
    case True{}:
      hw
    case False{}:
      {==}

def am.walk.pick_ok(+ds: List<&2, Bk.Def>, b: Bool, -w1: A.AW, -w2: A.AW,
  h1: {am.aw.ok(ds, w1) == True{} : Bool}, h2: {am.aw.ok(ds, w2) == True{} : Bool}) ->
  {am.aw.ok(ds, A.AM.walk.pick(b, w1, w2)) == True{} : Bool}:
  match b:
    case True{}:
      h1
    case False{}:
      h2

def am.walk.app_ok(+ds: List<&2, Bk.Def>, node: Bool, -w: A.AW, -u: Bk.Term, -e: List<&2, A.Ag>, +xs: List<&2, A.Ag>,
  hw: {am.aw.ok(ds, w) == True{} : Bool}, hxs: {am.ags.ok(ds, xs) && am.ags.canon(xs) == True{} : Bool}) ->
  {am.aw.ok(ds, A.AM.walk.app(node, w, u, e, xs)) == True{} : Bool}:
  match node:
    case True{}:
      hw
    case False{}:
      hxs

def am.prj.ag_a(k: Bool, +r: Bk.Quan, +va: Bool, +vb: Bool,
  h: {Bool.not(k) || ((Bool.not(El.Quan.live(r)) || va) && vb) == True{} : Bool}) ->
  {Bool.not(k && El.Quan.live(r)) || va == True{} : Bool}:
  match k:
    case False{}:
      {==}
    case True{}:
      am.and.l(Bool.not(El.Quan.live(r)) || va, vb, h)

def am.prj.ag_b(k: Bool, +r: Bk.Quan, +va: Bool, +vb: Bool,
  h: {Bool.not(k) || ((Bool.not(El.Quan.live(r)) || va) && vb) == True{} : Bool}) ->
  {Bool.not(k) || vb == True{} : Bool}:
  match k:
    case False{}:
      {==}
    case True{}:
      am.and.r(Bool.not(El.Quan.live(r)) || va, vb, h)

def am.tup.canon_ab(+r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, hc: {C.Canon.is(Bk.Term.Tup{r, a, b}) == True{} : Bool}) ->
  am.P2({C.Canon.is(a) == True{} : Bool}, {C.Canon.is(b) == True{} : Bool}):
  +he = C.term.is_eq_ok(C.Canon.term(Bk.Term.Tup{r, a, b}, 0n), Bk.Term.Tup{r, a, b}, hc)
  +ha = Equal.cong(Bk.Term, Bk.Term, am.tup.a, C.Canon.term(Bk.Term.Tup{r, a, b}, 0n), Bk.Term.Tup{r, a, b}, he)
  +hb = Equal.cong(Bk.Term, Bk.Term, am.tup.b, C.Canon.term(Bk.Term.Tup{r, a, b}, 0n), Bk.Term.Tup{r, a, b}, he)
  (Equal.trans(Bool, C.Term.is_eq(C.Canon.term(a, 0n), a), C.Term.is_eq(a, a), True{},
     Equal.cong(Bk.Term, Bool, z => C.Term.is_eq(z, a), C.Canon.term(a, 0n), a, ha), C.term.is_eq_refl(a)),
   Equal.trans(Bool, C.Term.is_eq(C.Canon.term(b, 0n), b), C.Term.is_eq(b, b), True{},
     Equal.cong(Bk.Term, Bool, z => C.Term.is_eq(z, b), C.Canon.term(b, 0n), b, hb), C.term.is_eq_refl(b)))

def am.local.canon_cons(+ds: List<&2, Bk.Def>, e: List<&2, A.Ag>, +q: Bk.Quan, v: Nat, +xs: List<&2, A.Ag>,
  +he_ok: {am.ags.ok(ds, e) == True{} : Bool}, +he_c: {am.ags.canon(e) == True{} : Bool},
  +hxs_ok: {am.ags.ok(ds, xs) == True{} : Bool}, +hxs_c: {am.ags.canon(xs) == True{} : Bool}) ->
  am.P2({am.ags.ok(ds, Con{A.AM.local(e, q, v), xs}) == True{} : Bool}, {am.ags.canon(Con{A.AM.local(e, q, v), xs}) == True{} : Bool}):
  match e v:
    case Nil{} _:
      (hxs_ok, hxs_c)
    case Con{A.Ag{_, +k, +t}, +rest} 0n:
      (am.and.i(Bool.not(k) || El.Eval.vals(ds, t, False{}), am.ags.ok(ds, xs),
         am.and.l(Bool.not(k) || El.Eval.vals(ds, t, False{}), am.ags.ok(ds, rest), he_ok), hxs_ok),
       am.and.i(C.Canon.is(t), am.ags.canon(xs), am.and.l(C.Canon.is(t), am.ags.canon(rest), he_c), hxs_c))
    case Con{A.Ag{_, +k, +t}, +rest} 1n+j:
      am.local.canon_cons(ds, rest, q, j, xs,
        am.and.r(Bool.not(k) || El.Eval.vals(ds, t, False{}), am.ags.ok(ds, rest), he_ok),
        am.and.r(C.Canon.is(t), am.ags.canon(rest), he_c), hxs_ok, hxs_c)

def am.walk.inv(+ds: List<&2, Bk.Def>, +t: Bk.Term, +e: List<&2, A.Ag>, +xs: List<&2, A.Ag>,
  +he_ok: {am.ags.ok(ds, e) == True{} : Bool}, +hxs_ok: {am.ags.ok(ds, xs) == True{} : Bool},
  +he_c: {am.ags.canon(e) == True{} : Bool}, +hxs_c: {am.ags.canon(xs) == True{} : Bool}) ->
  {am.aw.ok(ds, A.AM.walk(ds, t, e, xs)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{_}:
      am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
    case Bk.Term.Ref{_}:
      am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
    case Bk.Term.Ann{_, _}:
      am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
    case Bk.Term.Let{_, _, _}:
      am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
    case Bk.Term.Typ{_}:
      am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
    case Bk.Term.Min{_, _}:
      am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
    case Bk.Term.All{_, _, _}:
      am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
    case Bk.Term.Lam{p, f}:
      match xs:
        case Nil{}:
          {==}
        case Con{A.Ag{+q, +k, +x}, +rest}:
          +hx_ok = am.and.l(Bool.not(k) || El.Eval.vals(ds, x, False{}), am.ags.ok(ds, rest), hxs_ok)
          +hr_ok = am.and.r(Bool.not(k) || El.Eval.vals(ds, x, False{}), am.ags.ok(ds, rest), hxs_ok)
          +hx_c = am.and.l(C.Canon.is(x), am.ags.canon(rest), hxs_c)
          +hr_c = am.and.r(C.Canon.is(x), am.ags.canon(rest), hxs_c)
          am.walk.if_ok(ds, El.Quan.binds(p, q, x), A.AM.walk(ds, f, Con{A.Ag{q, k, x}, e}, rest),
            am.walk.inv(ds, f, Con{A.Ag{q, k, x}, e}, rest,
              am.and.i(Bool.not(k) || El.Eval.vals(ds, x, False{}), am.ags.ok(ds, e), hx_ok, he_ok), hr_ok,
              am.and.i(C.Canon.is(x), am.ags.canon(e), hx_c, he_c), hr_c))
    case Bk.Term.App{q, f, x}:
      match x:
        case Bk.Term.Var{v}:
          +p2 = am.local.canon_cons(ds, e, q, v, xs, he_ok, he_c, hxs_ok, hxs_c)
          +h2_ok = am.p2.fst({am.ags.ok(ds, Con{A.AM.local(e, q, v), xs}) == True{} : Bool}, {am.ags.canon(Con{A.AM.local(e, q, v), xs}) == True{} : Bool}, p2)
          +h2_c = am.p2.snd({am.ags.ok(ds, Con{A.AM.local(e, q, v), xs}) == True{} : Bool}, {am.ags.canon(Con{A.AM.local(e, q, v), xs}) == True{} : Bool}, p2)
          am.walk.app_ok(ds, El.Term.takes(El.Term.head(f)), A.AM.walk(ds, f, e, Con{A.AM.local(e, q, v), xs}),
            Bk.Term.App{q, f, Bk.Term.Var{v}}, e, xs,
            am.walk.inv(ds, f, e, Con{A.AM.local(e, q, v), xs}, he_ok, h2_ok, he_c, h2_c),
            am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c))
        case Bk.Term.Ref{_}:
          am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
        case Bk.Term.Ann{_, _}:
          am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
        case Bk.Term.Let{_, _, _}:
          am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
        case Bk.Term.Typ{_}:
          am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
        case Bk.Term.Min{_, _}:
          am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
        case Bk.Term.All{_, _, _}:
          am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
        case Bk.Term.Lam{_, _}:
          am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
        case Bk.Term.App{_, _, _}:
          am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
        case Bk.Term.Sig{_, _, _}:
          am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
        case Bk.Term.Tup{_, _, _}:
          am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
        case Bk.Term.Prj{_}:
          am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
        case Bk.Term.Enu{_}:
          am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
        case Bk.Term.Lab{_}:
          am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
        case Bk.Term.Mat{_, _, _}:
          am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
        case Bk.Term.Efq{}:
          am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
        case Bk.Term.Eql{_, _, _}:
          am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
        case Bk.Term.Rfl{}:
          am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
        case Bk.Term.Rwt{_, _, _}:
          am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
    case Bk.Term.Sig{_, _, _}:
      am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
    case Bk.Term.Tup{_, _, _}:
      am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
    case Bk.Term.Prj{h}:
      match xs:
        case Nil{}:
          {==}
        case Con{A.Ag{+q, +k, +x}, +rest}:
          match x:
            case Bk.Term.Tup{+r, +a, +b}:
              +ht_ok = am.and.l(Bool.not(k) || El.Eval.vals(ds, Bk.Term.Tup{r, a, b}, False{}), am.ags.ok(ds, rest), hxs_ok)
              +hr_ok = am.and.r(Bool.not(k) || El.Eval.vals(ds, Bk.Term.Tup{r, a, b}, False{}), am.ags.ok(ds, rest), hxs_ok)
              +ht_c = am.and.l(C.Canon.is(Bk.Term.Tup{r, a, b}), am.ags.canon(rest), hxs_c)
              +hr_c = am.and.r(C.Canon.is(Bk.Term.Tup{r, a, b}), am.ags.canon(rest), hxs_c)
              +pab = am.tup.canon_ab(r, a, b, ht_c)
              +ha_c = am.p2.fst({C.Canon.is(a) == True{} : Bool}, {C.Canon.is(b) == True{} : Bool}, pab)
              +hb_c = am.p2.snd({C.Canon.is(a) == True{} : Bool}, {C.Canon.is(b) == True{} : Bool}, pab)
              +ha_ok = am.prj.ag_a(k, r, El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), ht_ok)
              +hb_ok = am.prj.ag_b(k, r, El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), ht_ok)
              am.walk.if_ok(ds, El.Quan.live(q),
                A.AM.walk(ds, h, e, Con{A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}, Con{A.Ag{q, k, b}, rest}}),
                am.walk.inv(ds, h, e, Con{A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}, Con{A.Ag{q, k, b}, rest}},
                  he_ok,
                  am.and.i(Bool.not(k && El.Quan.live(r)) || El.Eval.vals(ds, a, False{}),
                    (Bool.not(k) || El.Eval.vals(ds, b, False{})) && am.ags.ok(ds, rest),
                    ha_ok, am.and.i(Bool.not(k) || El.Eval.vals(ds, b, False{}), am.ags.ok(ds, rest), hb_ok, hr_ok)),
                  he_c,
                  am.and.i(C.Canon.is(a), C.Canon.is(b) && am.ags.canon(rest), ha_c, am.and.i(C.Canon.is(b), am.ags.canon(rest), hb_c, hr_c))))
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
    case Bk.Term.Enu{_}:
      am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
    case Bk.Term.Lab{_}:
      am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
    case Bk.Term.Mat{k, h, m}:
      match xs:
        case Nil{}:
          {==}
        case Con{A.Ag{+q, +kn, +x}, +rest}:
          match x:
            case Bk.Term.Lab{j}:
              +hr_ok = am.and.r(Bool.not(kn) || True{}, am.ags.ok(ds, rest), hxs_ok)
              +hr_c = am.and.r(C.Canon.is(Bk.Term.Lab{j}), am.ags.canon(rest), hxs_c)
              am.walk.if_ok(ds, El.Quan.live(q),
                A.AM.walk.pick(Sd.Name.is_eq(j, k), A.AM.walk(ds, h, e, rest), A.AM.walk(ds, m, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest})),
                am.walk.pick_ok(ds, Sd.Name.is_eq(j, k), A.AM.walk(ds, h, e, rest), A.AM.walk(ds, m, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}),
                  am.walk.inv(ds, h, e, rest, he_ok, hr_ok, he_c, hr_c),
                  am.walk.inv(ds, m, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}, he_ok, hxs_ok, he_c, hxs_c)))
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
    case Bk.Term.Efq{}:
      match xs:
        case Nil{}:
          {==}
        case Con{_, _}:
          {==}
    case Bk.Term.Eql{_, _, _}:
      am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
    case Bk.Term.Rfl{}:
      am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)
    case Bk.Term.Rwt{_, _, _}:
      am.and.i(am.ags.ok(ds, xs), am.ags.canon(xs), hxs_ok, hxs_c)

def am.frames.ok(+ds: List<&2, Bk.Def>, xs: List<&2, A.Ag>, +fs: List<&2, A.AF>,
  +hxs: {am.ags.ok(ds, xs) == True{} : Bool}, hfs: {A.AFs.ok(ds, fs) == True{} : Bool}) ->
  {A.AFs.ok(ds, A.AM.frames(xs, fs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hfs
    case Con{A.Ag{+q, +k, +t}, +rest}:
      am.and.i(Bool.not(k) || El.Eval.vals(ds, t, False{}), A.AFs.ok(ds, A.AM.frames(rest, fs)),
        am.and.l(Bool.not(k) || El.Eval.vals(ds, t, False{}), am.ags.ok(ds, rest), hxs),
        am.frames.ok(ds, rest, fs, am.and.r(Bool.not(k) || El.Eval.vals(ds, t, False{}), am.ags.ok(ds, rest), hxs), hfs))

def am.frames.plugs(xs: List<&2, A.Ag>, +fs: List<&2, A.AF>, +t: Bk.Term) ->
  {A.AF.plugs(A.AM.frames(xs, fs), t) == A.AF.plugs(fs, El.Term.spine(A.Ag.args(xs), t)) : Bk.Term}:
  match xs:
    case Nil{}:
      {==}
    case Con{A.Ag{q, _, x}, rest}:
      am.frames.plugs(rest, fs, Bk.Term.App{q, t, x})

def am.spine.canon(xs: List<&2, A.Ag>, +t: Bk.Term, +hc: {am.ags.canon(xs) == True{} : Bool}) ->
  {C.Canon.term(El.Term.spine(A.Ag.args(xs), t), 0n) == El.Term.spine(A.Ag.args(xs), C.Canon.term(t, 0n)) : Bk.Term}:
  match xs:
    case Nil{}:
      {==}
    case Con{A.Ag{+q, _, +x}, +rest}:
      +hx = C.term.is_eq_ok(C.Canon.term(x, 0n), x, am.and.l(C.Canon.is(x), am.ags.canon(rest), hc))
      +hr = am.and.r(C.Canon.is(x), am.ags.canon(rest), hc)
      Equal.trans(Bk.Term,
        C.Canon.term(El.Term.spine(A.Ag.args(rest), Bk.Term.App{q, t, x}), 0n),
        El.Term.spine(A.Ag.args(rest), Bk.Term.App{q, C.Canon.term(t, 0n), C.Canon.term(x, 0n)}),
        El.Term.spine(A.Ag.args(rest), Bk.Term.App{q, C.Canon.term(t, 0n), x}),
        am.spine.canon(rest, Bk.Term.App{q, t, x}, hr),
        Equal.cong(Bk.Term, Bk.Term, z => El.Term.spine(A.Ag.args(rest), Bk.Term.App{q, C.Canon.term(t, 0n), z}),
          C.Canon.term(x, 0n), x, hx))

def am.am_args.args(g: Bk.Term, +xs: List<&2, A.Ag>) ->
  {A.Ag.args(A.AM.args(g, xs)) == El.Term.args(g, A.Ag.args(xs)) : List<&2, El.Arg>}:
  match g:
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
    case Bk.Term.App{+q, f, x}:
      am.am_args.args(f, Con{A.Ag{q, El.Quan.live(q), x}, xs})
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

def am.am_args.ok(+ds: List<&2, Bk.Def>, g: Bk.Term, +xs: List<&2, A.Ag>,
  +hvt: {El.Eval.vals(ds, g, True{}) == True{} : Bool},
  +hc: {C.Canon.term(g, 0n) == g : Bk.Term},
  +hxs_ok: {am.ags.ok(ds, xs) == True{} : Bool},
  +hxs_c: {am.ags.canon(xs) == True{} : Bool}) ->
  am.P2({am.ags.ok(ds, A.AM.args(g, xs)) == True{} : Bool}, {am.ags.canon(A.AM.args(g, xs)) == True{} : Bool}):
  match g:
    case Bk.Term.App{+q, +f, +x}:
      +hf_vt = am.and.l(El.Eval.vals(ds, f, True{}), Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}), hvt)
      +hx_ok = am.and.r(El.Eval.vals(ds, f, True{}), Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}), hvt)
      +hf_c = Equal.cong(Bk.Term, Bk.Term, am.app.f, C.Canon.term(Bk.Term.App{q, f, x}, 0n), Bk.Term.App{q, f, x}, hc)
      +hx_c0 = Equal.cong(Bk.Term, Bk.Term, am.app.x, C.Canon.term(Bk.Term.App{q, f, x}, 0n), Bk.Term.App{q, f, x}, hc)
      +hx_c = Equal.trans(Bool, C.Term.is_eq(C.Canon.term(x, 0n), x), C.Term.is_eq(x, x), True{},
        Equal.cong(Bk.Term, Bool, z => C.Term.is_eq(z, x), C.Canon.term(x, 0n), x, hx_c0), C.term.is_eq_refl(x))
      am.am_args.ok(ds, f, Con{A.Ag{q, El.Quan.live(q), x}, xs}, hf_vt, hf_c,
        am.and.i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}), am.ags.ok(ds, xs), hx_ok, hxs_ok),
        am.and.i(C.Canon.is(x), am.ags.canon(xs), hx_c, hxs_c))
    case Bk.Term.Var{_}:
      (hxs_ok, hxs_c)
    case Bk.Term.Ref{_}:
      (hxs_ok, hxs_c)
    case Bk.Term.Ann{_, _}:
      (hxs_ok, hxs_c)
    case Bk.Term.Let{_, _, _}:
      (hxs_ok, hxs_c)
    case Bk.Term.Typ{_}:
      (hxs_ok, hxs_c)
    case Bk.Term.Min{_, _}:
      (hxs_ok, hxs_c)
    case Bk.Term.All{_, _, _}:
      (hxs_ok, hxs_c)
    case Bk.Term.Lam{_, _}:
      (hxs_ok, hxs_c)
    case Bk.Term.Sig{_, _, _}:
      (hxs_ok, hxs_c)
    case Bk.Term.Tup{_, _, _}:
      (hxs_ok, hxs_c)
    case Bk.Term.Prj{_}:
      (hxs_ok, hxs_c)
    case Bk.Term.Enu{_}:
      (hxs_ok, hxs_c)
    case Bk.Term.Lab{_}:
      (hxs_ok, hxs_c)
    case Bk.Term.Mat{_, _, _}:
      (hxs_ok, hxs_c)
    case Bk.Term.Efq{}:
      (hxs_ok, hxs_c)
    case Bk.Term.Eql{_, _, _}:
      (hxs_ok, hxs_c)
    case Bk.Term.Rfl{}:
      (hxs_ok, hxs_c)
    case Bk.Term.Rwt{_, _, _}:
      (hxs_ok, hxs_c)

def am.walk.tag(r: Maybe<Maybe<Bk.Term>>) -> Nat:
  match r:
    case None{}:
      0n
    case Some{None{}}:
      1n
    case Some{Some{_}}:
      2n

def am.walk.val(r: Maybe<Maybe<Bk.Term>>) -> Bk.Term:
  match r:
    case Some{Some{t}}:
      t
    case _:
      Bk.Term.Efq{}

def am.nat.ne01(-G: Type, e: {0n == 1n : Nat}) -> G:
  am.ft(G, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 0n), 0n, 1n, e))

def am.nat.ne02(-G: Type, e: {0n == 2n : Nat}) -> G:
  am.ft(G, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 0n), 0n, 2n, e))

def am.nat.ne12(-G: Type, e: {1n == 2n : Nat}) -> G:
  am.ft(G, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 1n), 1n, 2n, e))

def am.call.leaf(+ds: List<&2, Bk.Def>, +s: A.AS, +fs: List<&2, A.AF>, +u: Bk.Term,
  +lu: Bk.Term, +le: List<&2, A.Ag>, +lxs: List<&2, A.Ag>, r: Maybe<Maybe<Bk.Term>>,
  +et: {A.AS.term(s) == A.AF.plugs(fs, u) : Bk.Term},
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  +hcan: {C.Canon.is(A.AS.term(s)) == True{} : Bool},
  +hvt: {El.Eval.vals(ds, u, True{}) == True{} : Bool},
  +hstep_call: {El.Eval.step(ds, u) == El.Eval.call.if(El.Eval.vals(ds, u, True{}), r) : Maybe<Bk.Term>},
  +hlok: {am.ags.ok(ds, lxs) && am.ags.canon(lxs) == True{} : Bool},
  +er: {Some{Some{C.Canon.term(El.Term.spine(A.Ag.args(lxs), El.Term.subst(lu, A.Ag.terms(le), 0n)), 0n)}} == C.Canon.walk(r) : Maybe<Maybe<Bk.Term>>}) ->
  {A.AO.ok(ds, s, A.AO.next{A.AS{False{}, A.AM.copy(lu, le), A.AM.frames(lxs, fs)}}) == True{} : Bool}:
  match r:
    case None{}:
      am.nat.ne02({A.AO.ok(ds, s, A.AO.next{A.AS{False{}, A.AM.copy(lu, le), A.AM.frames(lxs, fs)}}) == True{} : Bool},
        Equal.sym(Nat, 2n, 0n, Equal.cong(Maybe<Maybe<Bk.Term>>, Nat, am.walk.tag,
          Some{Some{C.Canon.term(El.Term.spine(A.Ag.args(lxs), El.Term.subst(lu, A.Ag.terms(le), 0n)), 0n)}}, None{}, er)))
    case Some{None{}}:
      am.nat.ne12({A.AO.ok(ds, s, A.AO.next{A.AS{False{}, A.AM.copy(lu, le), A.AM.frames(lxs, fs)}}) == True{} : Bool},
        Equal.sym(Nat, 2n, 1n, Equal.cong(Maybe<Maybe<Bk.Term>>, Nat, am.walk.tag,
          Some{Some{C.Canon.term(El.Term.spine(A.Ag.args(lxs), El.Term.subst(lu, A.Ag.terms(le), 0n)), 0n)}}, Some{None{}}, er)))
    case Some{Some{+r0}}:
      +el_ok = am.and.l(am.ags.ok(ds, lxs), am.ags.canon(lxs), hlok)
      +el_c = am.and.r(am.ags.ok(ds, lxs), am.ags.canon(lxs), hlok)
      +er0 = Equal.cong(Maybe<Maybe<Bk.Term>>, Bk.Term, am.walk.val,
        Some{Some{C.Canon.term(El.Term.spine(A.Ag.args(lxs), El.Term.subst(lu, A.Ag.terms(le), 0n)), 0n)}},
        Some{Some{C.Canon.term(r0, 0n)}}, er)
      +hstep = Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, u), El.Eval.call.if(El.Eval.vals(ds, u, True{}), Some{Some{r0}}), Some{r0},
        hstep_call,
        Equal.cong(Bool, Maybe<Bk.Term>, z => El.Eval.call.if(z, Some{Some{r0}}), El.Eval.vals(ds, u, True{}), True{}, hvt))
      +et2 = Equal.trans(Bk.Term,
        A.AF.plugs(A.AM.frames(lxs, fs), A.AM.copy(lu, le)),
        A.AF.plugs(fs, El.Term.spine(A.Ag.args(lxs), A.AM.copy(lu, le))),
        A.AF.plugs(fs, C.Canon.term(r0, 0n)),
        am.frames.plugs(lxs, fs, A.AM.copy(lu, le)),
        Equal.cong(Bk.Term, Bk.Term, z => A.AF.plugs(fs, z),
          El.Term.spine(A.Ag.args(lxs), A.AM.copy(lu, le)), C.Canon.term(r0, 0n),
          Equal.trans(Bk.Term,
            El.Term.spine(A.Ag.args(lxs), C.Canon.term(El.Term.subst(lu, A.Ag.terms(le), 0n), 0n)),
            C.Canon.term(El.Term.spine(A.Ag.args(lxs), El.Term.subst(lu, A.Ag.terms(le), 0n)), 0n),
            C.Canon.term(r0, 0n),
            Equal.sym(Bk.Term,
              C.Canon.term(El.Term.spine(A.Ag.args(lxs), El.Term.subst(lu, A.Ag.terms(le), 0n)), 0n),
              El.Term.spine(A.Ag.args(lxs), C.Canon.term(El.Term.subst(lu, A.Ag.terms(le), 0n), 0n)),
              am.spine.canon(lxs, El.Term.subst(lu, A.Ag.terms(le), 0n), el_c)),
            er0)))
      am.ok.step(ds, s, A.AS{False{}, A.AM.copy(lu, le), A.AM.frames(lxs, fs)}, fs, u, r0,
        et, et2, hfs, hcan, hstep, am.frames.ok(ds, lxs, fs, el_ok, hfs), {==})

def am.call.waits(+ds: List<&2, Bk.Def>, +s: A.AS, +fs: List<&2, A.AF>, +u: Bk.Term, r: Maybe<Maybe<Bk.Term>>,
  +et: {A.AS.term(s) == A.AF.plugs(fs, u) : Bk.Term},
  +hw: {Nat.is_lt(A.AFs.w(fs), A.AS.w(s)) == True{} : Bool},
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  +hcan: {C.Canon.is(A.AS.term(s)) == True{} : Bool},
  +hvt: {El.Eval.vals(ds, u, True{}) == True{} : Bool},
  +hcw: {El.Eval.callWalk(ds, u) == r : Maybe<Maybe<Bk.Term>>},
  +er: {Some{None{}} == C.Canon.walk(r) : Maybe<Maybe<Bk.Term>>}) ->
  {A.AO.ok(ds, s, A.AO.next{A.AS{True{}, u, fs}}) == True{} : Bool}:
  match r:
    case None{}:
      am.nat.ne01({A.AO.ok(ds, s, A.AO.next{A.AS{True{}, u, fs}}) == True{} : Bool},
        Equal.sym(Nat, 1n, 0n, Equal.cong(Maybe<Maybe<Bk.Term>>, Nat, am.walk.tag, Some{None{}}, None{}, er)))
    case Some{Some{r0}}:
      am.nat.ne12({A.AO.ok(ds, s, A.AO.next{A.AS{True{}, u, fs}}) == True{} : Bool},
        Equal.cong(Maybe<Maybe<Bk.Term>>, Nat, am.walk.tag, Some{None{}}, Some{Some{C.Canon.term(r0, 0n)}}, er))
    case Some{None{}}:
      +hv = Equal.trans(Bool, El.Eval.vals(ds, u, False{}), El.Eval.waits(El.Eval.callWalk(ds, u)), True{},
        am.vals.tf(ds, u, hvt),
        Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, El.Eval.waits, El.Eval.callWalk(ds, u), Some{None{}}, hcw))
      am.ok.adm(ds, s, A.AS{True{}, u, fs}, Equal.sym(Bk.Term, A.AS.term(s), A.AF.plugs(fs, u), et), hw, hcan, hfs, hv)

def am.call.none_ok(+ds: List<&2, Bk.Def>, +s: A.AS, +fs: List<&2, A.AF>, +u: Bk.Term, r: Maybe<Maybe<Bk.Term>>,
  +et: {A.AS.term(s) == A.AF.plugs(fs, u) : Bk.Term},
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  +hvt: {El.Eval.vals(ds, u, True{}) == True{} : Bool},
  +hcw: {El.Eval.callWalk(ds, u) == r : Maybe<Maybe<Bk.Term>>},
  +hstep_call: {El.Eval.step(ds, u) == El.Eval.call.if(El.Eval.vals(ds, u, True{}), r) : Maybe<Bk.Term>},
  +er: {None{} == C.Canon.walk(r) : Maybe<Maybe<Bk.Term>>}) ->
  {A.AO.ok(ds, s, A.AO.halt{2, []}) == True{} : Bool}:
  match r:
    case Some{None{}}:
      am.nat.ne01({A.AO.ok(ds, s, A.AO.halt{2, []}) == True{} : Bool},
        Equal.cong(Maybe<Maybe<Bk.Term>>, Nat, am.walk.tag, None{}, Some{None{}}, er))
    case Some{Some{r0}}:
      am.nat.ne02({A.AO.ok(ds, s, A.AO.halt{2, []}) == True{} : Bool},
        Equal.cong(Maybe<Maybe<Bk.Term>>, Nat, am.walk.tag, None{}, Some{Some{C.Canon.term(r0, 0n)}}, er))
    case None{}:
      +hs = Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, u), El.Eval.call.if(El.Eval.vals(ds, u, True{}), None{}), None{},
        hstep_call,
        Equal.cong(Bool, Maybe<Bk.Term>, z => El.Eval.call.if(z, None{}), El.Eval.vals(ds, u, True{}), True{}, hvt))
      +hv = Equal.trans(Bool, El.Eval.vals(ds, u, False{}), El.Eval.waits(El.Eval.callWalk(ds, u)), False{},
        am.vals.tf(ds, u, hvt),
        Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, El.Eval.waits, El.Eval.callWalk(ds, u), None{}, hcw))
      am.ok.stuck(ds, s, fs, u, et, hfs, hs, hv)

def am.call.match(+ds: List<&2, Bk.Def>, +s: A.AS, +fs: List<&2, A.AF>, +u: Bk.Term,
  w: A.AW, r: Maybe<Maybe<Bk.Term>>,
  +et: {A.AS.term(s) == A.AF.plugs(fs, u) : Bk.Term},
  +hw: {Nat.is_lt(A.AFs.w(fs), A.AS.w(s)) == True{} : Bool},
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  +hcan: {C.Canon.is(A.AS.term(s)) == True{} : Bool},
  +hvt: {El.Eval.vals(ds, u, True{}) == True{} : Bool},
  +hcw: {El.Eval.callWalk(ds, u) == r : Maybe<Maybe<Bk.Term>>},
  +hstep_call: {El.Eval.step(ds, u) == El.Eval.call.if(El.Eval.vals(ds, u, True{}), r) : Maybe<Bk.Term>},
  +hwok: {am.aw.ok(ds, w) == True{} : Bool},
  +ew: {A.AW.eval(w) == C.Canon.walk(r) : Maybe<Maybe<Bk.Term>>}) ->
  {A.AO.ok(ds, s, A.AM.call(w, A.AS{True{}, u, fs}, fs)) == True{} : Bool}:
  match w:
    case A.AW.leaf{+lu, +le, +lxs}:
      am.call.leaf(ds, s, fs, u, lu, le, lxs, r, et, hfs, hcan, hvt, hstep_call, hwok, ew)
    case A.AW.waits{}:
      am.call.waits(ds, s, fs, u, r, et, hw, hfs, hcan, hvt, hcw, ew)
    case A.AW.none{}:
      am.call.none_ok(ds, s, fs, u, r, et, hfs, hvt, hcw, hstep_call, ew)

def am.call.body(+ds: List<&2, Bk.Def>, +s: A.AS, +fs: List<&2, A.AF>, +u: Bk.Term, +k: List<&2, Word(8n)>,
  m: Maybe<Bk.Def>, +xs: List<&2, A.Ag>,
  +em: {El.Book.get(ds, k) == m : Maybe<Bk.Def>},
  +et: {A.AS.term(s) == A.AF.plugs(fs, u) : Bk.Term},
  +hw: {Nat.is_lt(A.AFs.w(fs), A.AS.w(s)) == True{} : Bool},
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  +hcan: {C.Canon.is(A.AS.term(s)) == True{} : Bool},
  +hvt: {El.Eval.vals(ds, u, True{}) == True{} : Bool},
  +hhead: {El.Term.head(u) == Bk.Term.Ref{k} : Bk.Term},
  +hargs: {A.Ag.args(xs) == El.Term.args(u, Nil{}) : List<&2, El.Arg>},
  +hxs_ok: {am.ags.ok(ds, xs) == True{} : Bool},
  +hxs_c: {am.ags.canon(xs) == True{} : Bool},
  +hstep_call: {El.Eval.step(ds, u) == El.Eval.call(ds, u) : Maybe<Bk.Term>}) ->
  {A.AO.ok(ds, s, A.AM.body(ds, m, xs, A.AS{True{}, u, fs}, fs)) == True{} : Bool}:
  match m:
    case None{}:
      +hcw = Equal.trans(Maybe<Maybe<Bk.Term>>,
        El.Eval.callWalk(ds, u),
        El.Eval.callWalk.def(El.Book.get(ds, k), El.Term.args(u, Nil{})),
        None{},
        Equal.cong(Bk.Term, Maybe<Maybe<Bk.Term>>, z => El.Eval.callWalk.head(ds, z, El.Term.args(u, Nil{})),
          El.Term.head(u), Bk.Term.Ref{k}, hhead),
        Equal.cong(Maybe<Bk.Def>, Maybe<Maybe<Bk.Term>>, z => El.Eval.callWalk.def(z, El.Term.args(u, Nil{})),
          El.Book.get(ds, k), None{}, em))
      +hs = Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, u), El.Eval.call.if(El.Eval.vals(ds, u, True{}), None{}), None{},
        Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, u), El.Eval.call(ds, u), El.Eval.call.if(El.Eval.vals(ds, u, True{}), None{}),
          hstep_call,
          Equal.cong(Maybe<Maybe<Bk.Term>>, Maybe<Bk.Term>, z => El.Eval.call.if(El.Eval.vals(ds, u, True{}), z),
            El.Eval.callWalk(ds, u), None{}, hcw)),
        Equal.cong(Bool, Maybe<Bk.Term>, z => El.Eval.call.if(z, None{}), El.Eval.vals(ds, u, True{}), True{}, hvt))
      +hv = Equal.trans(Bool, El.Eval.vals(ds, u, False{}), El.Eval.waits(El.Eval.callWalk(ds, u)), False{},
        am.vals.tf(ds, u, hvt),
        Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, El.Eval.waits, El.Eval.callWalk(ds, u), None{}, hcw))
      am.ok.stuck(ds, s, fs, u, et, hfs, hs, hv)
    case Some{Bk.Def{+dn, +dT, +v, +dop}}:
      +hcw = Equal.trans(Maybe<Maybe<Bk.Term>>,
        El.Eval.callWalk(ds, u),
        El.Eval.callWalk.def(El.Book.get(ds, k), El.Term.args(u, Nil{})),
        El.Eval.walk(v, Nil{}, A.Ag.args(xs)),
        Equal.cong(Bk.Term, Maybe<Maybe<Bk.Term>>, z => El.Eval.callWalk.head(ds, z, El.Term.args(u, Nil{})),
          El.Term.head(u), Bk.Term.Ref{k}, hhead),
        Equal.trans(Maybe<Maybe<Bk.Term>>,
          El.Eval.callWalk.def(El.Book.get(ds, k), El.Term.args(u, Nil{})),
          El.Eval.walk(v, Nil{}, El.Term.args(u, Nil{})),
          El.Eval.walk(v, Nil{}, A.Ag.args(xs)),
          Equal.cong(Maybe<Bk.Def>, Maybe<Maybe<Bk.Term>>, z => El.Eval.callWalk.def(z, El.Term.args(u, Nil{})),
            El.Book.get(ds, k), Some{Bk.Def{dn, dT, v, dop}}, em),
          Equal.cong(List<&2, El.Arg>, Maybe<Maybe<Bk.Term>>, z => El.Eval.walk(v, Nil{}, z),
            El.Term.args(u, Nil{}), A.Ag.args(xs), Equal.sym(List<&2, El.Arg>, A.Ag.args(xs), El.Term.args(u, Nil{}), hargs))))
      +hst = Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, u), El.Eval.call(ds, u),
        El.Eval.call.if(El.Eval.vals(ds, u, True{}), El.Eval.walk(v, Nil{}, A.Ag.args(xs))),
        hstep_call,
        Equal.cong(Maybe<Maybe<Bk.Term>>, Maybe<Bk.Term>, z => El.Eval.call.if(El.Eval.vals(ds, u, True{}), z),
          El.Eval.callWalk(ds, u), El.Eval.walk(v, Nil{}, A.Ag.args(xs)), hcw))
      am.call.match(ds, s, fs, u, A.AM.walk(ds, v, Nil{}, xs), El.Eval.walk(v, Nil{}, A.Ag.args(xs)),
        et, hw, hfs, hcan, hvt, hcw, hst,
        am.walk.inv(ds, v, Nil{}, xs, {==}, hxs_ok, {==}, hxs_c),
        A.am.walk_eval(ds, v, Nil{}, xs))

# Mode 0: AM.ev and AM.eval
# -------------------------

def am.former.vals(+ds: List<&2, Bk.Def>, t: Bk.Term, h: {A.AM.former(t) == True{} : Bool}) ->
  {El.Eval.vals(ds, t, False{}) == True{} : Bool}:
  match t:
    case Bk.Term.Var{_}:
      am.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Ref{k}:
      am.ff({El.Eval.vals(ds, Bk.Term.Ref{k}, False{}) == True{} : Bool}, h)
    case Bk.Term.Ann{_, _}:
      am.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Let{_, _, _}:
      am.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      am.ff({False{} == True{} : Bool}, h)
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{q, f, x}:
      am.ff({El.Eval.vals(ds, Bk.Term.App{q, f, x}, False{}) == True{} : Bool}, h)
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{q, a, b}:
      am.ff({El.Eval.vals(ds, Bk.Term.Tup{q, a, b}, False{}) == True{} : Bool}, h)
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
      am.ff({False{} == True{} : Bool}, h)

def am.ev.val_or(+ds: List<&2, Bk.Def>, vb: Bool, +t: Bk.Term,
  hvb: {Bool.not(vb) || El.Eval.vals(ds, t, False{}) == True{} : Bool},
  hor: {vb || A.AM.former(t) == True{} : Bool}) ->
  {El.Eval.vals(ds, t, False{}) == True{} : Bool}:
  match vb:
    case True{}:
      hvb
    case False{}:
      am.former.vals(ds, t, hor)

def am.ev.app_w(live: Bool, +f: Bk.Term, +x: Bk.Term, +w: Nat) ->
  {Nat.is_lt(Nat.add(A.AS.w3(f), Nat.add(Bool.pick(Nat, live, 2n+A.AS.w3(x), 1n), w)),
    Nat.add(3n+Nat.add(A.AS.w3(f), A.AS.w3(x)), w)) == True{} : Bool}:
  match live:
    case True{}:
      am.w.bin_lt(A.AS.w3(f), A.AS.w3(x), w, 2n, {==})
    case False{}:
      am.w.bin_drop_r(A.AS.w3(f), A.AS.w3(x), w, 1n, {==})

def am.ev.ok(+ds: List<&2, Bk.Def>, +t: Bk.Term, +fs: List<&2, A.AF>,
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  +hcan: {C.Canon.is(A.AF.plugs(fs, t)) == True{} : Bool},
  +hnf: {A.AM.former(t) == False{} : Bool}) ->
  {A.AO.ok(ds, A.AS{False{}, t, fs}, A.AM.ev(ds, t, fs)) == True{} : Bool}:
  match t:
    case Bk.Term.App{+q, +f, +x}:
      +hw1 = am.ev.app_w(El.Quan.live(q) && True{}, f, x, A.AFs.w(fs))
      +hw = Equal.trans(Bool,
        Nat.is_lt(A.AS.w(A.AS{False{}, f, Con{A.AF{A.FK.arg{}, q, False{}, x, x}, fs}}), A.AS.w(A.AS{False{}, Bk.Term.App{q, f, x}, fs})),
        Nat.is_lt(Nat.add(A.AS.w3(f), Nat.add(Bool.pick(Nat, El.Quan.live(q) && True{}, 2n+A.AS.w3(x), 1n), A.AFs.w(fs))),
          Nat.add(3n+Nat.add(A.AS.w3(f), A.AS.w3(x)), A.AFs.w(fs))),
        True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(A.AS.w3(f), Nat.add(Bool.pick(Nat, El.Quan.live(q) && True{}, 2n+A.AS.w3(x), 1n), A.AFs.w(fs))), Nat.add(z, A.AFs.w(fs))),
          A.AS.w3(Bk.Term.App{q, f, x}), 3n+Nat.add(A.AS.w3(f), A.AS.w3(x)), am.w3.bin(Pg.Term.size(f), Pg.Term.size(x))),
        hw1)
      am.ok.adm(ds, A.AS{False{}, Bk.Term.App{q, f, x}, fs}, A.AS{False{}, f, Con{A.AF{A.FK.arg{}, q, False{}, x, x}, fs}},
        {==}, hw, hcan, hfs, {==})
    case Bk.Term.Ref{+k}:
      am.call.body(ds, A.AS{False{}, Bk.Term.Ref{k}, fs}, fs, Bk.Term.Ref{k}, k, El.Book.get(ds, k), Nil{},
        {==}, {==}, am.nat.lt_add_r_both(0n, 3n, A.AFs.w(fs), {==}), hfs, hcan, {==}, {==}, {==}, {==}, {==}, {==})
    case Bk.Term.Ann{+x, +T}:
      +hcf = C.term.is_eq_ok(C.Canon.term(A.AF.plugs(fs, Bk.Term.Ann{x, T}), 0n), A.AF.plugs(fs, Bk.Term.Ann{x, T}), hcan)
      +hu = am.p2.fst({C.Canon.term(Bk.Term.Ann{x, T}, 0n) == Bk.Term.Ann{x, T} : Bk.Term},
        {C.Canon.term(A.AF.plugs(fs, x), 0n) == A.AF.plugs(fs, C.Canon.term(x, 0n)) : Bk.Term},
        am.plugs.canon(fs, Bk.Term.Ann{x, T}, x, hcf))
      +hx = Equal.cong(Bk.Term, Bk.Term, am.ann.x, C.Canon.term(Bk.Term.Ann{x, T}, 0n), Bk.Term.Ann{x, T}, hu)
      am.ok.step(ds, A.AS{False{}, Bk.Term.Ann{x, T}, fs}, A.AS{False{}, x, fs}, fs, Bk.Term.Ann{x, T}, x,
        {==}, Equal.cong(Bk.Term, Bk.Term, z => A.AF.plugs(fs, z), x, C.Canon.term(x, 0n), Equal.sym(Bk.Term, C.Canon.term(x, 0n), x, hx)),
        hfs, hcan, {==}, hfs, {==})
    case Bk.Term.Let{+q, +v, +f}:
      match q:
        case Bk.Quan.Q0{}:
          am.ok.step(ds, A.AS{False{}, Bk.Term.Let{Bk.Quan.Q0{}, v, f}, fs},
            A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}, fs,
            Bk.Term.Let{Bk.Quan.Q0{}, v, f}, El.Term.inst(f, v),
            {==}, {==}, hfs, hcan, {==}, hfs, {==})
        case Bk.Quan.Q1{}:
          +hw = Equal.trans(Bool,
            Nat.is_lt(A.AS.w(A.AS{False{}, v, Con{A.AF{A.FK.let{}, Bk.Quan.Q1{}, False{}, f, f}, fs}}), A.AS.w(A.AS{False{}, Bk.Term.Let{Bk.Quan.Q1{}, v, f}, fs})),
            Nat.is_lt(Nat.add(A.AS.w3(v), Nat.add(0n, A.AFs.w(fs))), Nat.add(3n+Nat.add(A.AS.w3(v), A.AS.w3(f)), A.AFs.w(fs))),
            True{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(A.AS.w3(v), A.AFs.w(fs)), Nat.add(z, A.AFs.w(fs))),
              A.AS.w3(Bk.Term.Let{Bk.Quan.Q1{}, v, f}), 3n+Nat.add(A.AS.w3(v), A.AS.w3(f)), am.w3.bin(Pg.Term.size(v), Pg.Term.size(f))),
            am.w.bin_drop_r(A.AS.w3(v), A.AS.w3(f), A.AFs.w(fs), 0n, {==}))
          am.ok.adm(ds, A.AS{False{}, Bk.Term.Let{Bk.Quan.Q1{}, v, f}, fs},
            A.AS{False{}, v, Con{A.AF{A.FK.let{}, Bk.Quan.Q1{}, False{}, f, f}, fs}}, {==}, hw, hcan, hfs, {==})
        case Bk.Quan.Q2{}:
          +hw = Equal.trans(Bool,
            Nat.is_lt(A.AS.w(A.AS{False{}, v, Con{A.AF{A.FK.let{}, Bk.Quan.Q2{}, False{}, f, f}, fs}}), A.AS.w(A.AS{False{}, Bk.Term.Let{Bk.Quan.Q2{}, v, f}, fs})),
            Nat.is_lt(Nat.add(A.AS.w3(v), Nat.add(0n, A.AFs.w(fs))), Nat.add(3n+Nat.add(A.AS.w3(v), A.AS.w3(f)), A.AFs.w(fs))),
            True{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(A.AS.w3(v), A.AFs.w(fs)), Nat.add(z, A.AFs.w(fs))),
              A.AS.w3(Bk.Term.Let{Bk.Quan.Q2{}, v, f}), 3n+Nat.add(A.AS.w3(v), A.AS.w3(f)), am.w3.bin(Pg.Term.size(v), Pg.Term.size(f))),
            am.w.bin_drop_r(A.AS.w3(v), A.AS.w3(f), A.AFs.w(fs), 0n, {==}))
          am.ok.adm(ds, A.AS{False{}, Bk.Term.Let{Bk.Quan.Q2{}, v, f}, fs},
            A.AS{False{}, v, Con{A.AF{A.FK.let{}, Bk.Quan.Q2{}, False{}, f, f}, fs}}, {==}, hw, hcan, hfs, {==})
    case Bk.Term.Tup{+q, +a, +b}:
      match q:
        case Bk.Quan.Q0{}:
          +hw = Equal.trans(Bool,
            Nat.is_lt(A.AS.w(A.AS{False{}, b, Con{A.AF{A.FK.tupa{}, Bk.Quan.Q0{}, False{}, a, a}, fs}}), A.AS.w(A.AS{False{}, Bk.Term.Tup{Bk.Quan.Q0{}, a, b}, fs})),
            Nat.is_lt(Nat.add(A.AS.w3(b), Nat.add(1n, A.AFs.w(fs))), Nat.add(3n+Nat.add(A.AS.w3(a), A.AS.w3(b)), A.AFs.w(fs))),
            True{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(A.AS.w3(b), 1n+A.AFs.w(fs)), Nat.add(z, A.AFs.w(fs))),
              A.AS.w3(Bk.Term.Tup{Bk.Quan.Q0{}, a, b}), 3n+Nat.add(A.AS.w3(a), A.AS.w3(b)), am.w3.bin(Pg.Term.size(a), Pg.Term.size(b))),
            am.w.bin_drop_l(A.AS.w3(a), A.AS.w3(b), A.AFs.w(fs), 1n, {==}))
          am.ok.adm(ds, A.AS{False{}, Bk.Term.Tup{Bk.Quan.Q0{}, a, b}, fs},
            A.AS{False{}, b, Con{A.AF{A.FK.tupa{}, Bk.Quan.Q0{}, False{}, a, a}, fs}}, {==}, hw, hcan, hfs, {==})
        case Bk.Quan.Q1{}:
          +hw = Equal.trans(Bool,
            Nat.is_lt(A.AS.w(A.AS{False{}, a, Con{A.AF{A.FK.tupb{}, Bk.Quan.Q1{}, False{}, b, b}, fs}}), A.AS.w(A.AS{False{}, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, fs})),
            Nat.is_lt(Nat.add(A.AS.w3(a), Nat.add(Nat.add(2n, A.AS.w3(b)), A.AFs.w(fs))), Nat.add(3n+Nat.add(A.AS.w3(a), A.AS.w3(b)), A.AFs.w(fs))),
            True{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(A.AS.w3(a), Nat.add(2n+A.AS.w3(b), A.AFs.w(fs))), Nat.add(z, A.AFs.w(fs))),
              A.AS.w3(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}), 3n+Nat.add(A.AS.w3(a), A.AS.w3(b)), am.w3.bin(Pg.Term.size(a), Pg.Term.size(b))),
            am.w.bin_lt(A.AS.w3(a), A.AS.w3(b), A.AFs.w(fs), 2n, {==}))
          am.ok.adm(ds, A.AS{False{}, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, fs},
            A.AS{False{}, a, Con{A.AF{A.FK.tupb{}, Bk.Quan.Q1{}, False{}, b, b}, fs}}, {==}, hw, hcan, hfs, {==})
        case Bk.Quan.Q2{}:
          +hw = Equal.trans(Bool,
            Nat.is_lt(A.AS.w(A.AS{False{}, a, Con{A.AF{A.FK.tupb{}, Bk.Quan.Q2{}, False{}, b, b}, fs}}), A.AS.w(A.AS{False{}, Bk.Term.Tup{Bk.Quan.Q2{}, a, b}, fs})),
            Nat.is_lt(Nat.add(A.AS.w3(a), Nat.add(Nat.add(2n, A.AS.w3(b)), A.AFs.w(fs))), Nat.add(3n+Nat.add(A.AS.w3(a), A.AS.w3(b)), A.AFs.w(fs))),
            True{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(A.AS.w3(a), Nat.add(2n+A.AS.w3(b), A.AFs.w(fs))), Nat.add(z, A.AFs.w(fs))),
              A.AS.w3(Bk.Term.Tup{Bk.Quan.Q2{}, a, b}), 3n+Nat.add(A.AS.w3(a), A.AS.w3(b)), am.w3.bin(Pg.Term.size(a), Pg.Term.size(b))),
            am.w.bin_lt(A.AS.w3(a), A.AS.w3(b), A.AFs.w(fs), 2n, {==}))
          am.ok.adm(ds, A.AS{False{}, Bk.Term.Tup{Bk.Quan.Q2{}, a, b}, fs},
            A.AS{False{}, a, Con{A.AF{A.FK.tupb{}, Bk.Quan.Q2{}, False{}, b, b}, fs}}, {==}, hw, hcan, hfs, {==})
    case Bk.Term.Rwt{+e, +P, +f}:
      +hw = Equal.trans(Bool,
        Nat.is_lt(A.AS.w(A.AS{False{}, e, Con{A.AF{A.FK.rwt{}, Bk.Quan.Q0{}, False{}, P, f}, fs}}), A.AS.w(A.AS{False{}, Bk.Term.Rwt{e, P, f}, fs})),
        Nat.is_lt(Nat.add(A.AS.w3(e), Nat.add(0n, A.AFs.w(fs))),
          Nat.add(3n+Nat.add(A.AS.w3(e), Nat.add(Nat.add(Pg.Term.size(P), Pg.Term.size(f)), Nat.add(Nat.add(Pg.Term.size(P), Pg.Term.size(f)), Nat.add(Pg.Term.size(P), Pg.Term.size(f))))), A.AFs.w(fs))),
        True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(A.AS.w3(e), A.AFs.w(fs)), Nat.add(z, A.AFs.w(fs))),
          A.AS.w3(Bk.Term.Rwt{e, P, f}),
          3n+Nat.add(A.AS.w3(e), Nat.add(Nat.add(Pg.Term.size(P), Pg.Term.size(f)), Nat.add(Nat.add(Pg.Term.size(P), Pg.Term.size(f)), Nat.add(Pg.Term.size(P), Pg.Term.size(f))))),
          am.w3.bin(Pg.Term.size(e), Nat.add(Pg.Term.size(P), Pg.Term.size(f)))),
        am.w.bin_drop_r(A.AS.w3(e), Nat.add(Nat.add(Pg.Term.size(P), Pg.Term.size(f)), Nat.add(Nat.add(Pg.Term.size(P), Pg.Term.size(f)), Nat.add(Pg.Term.size(P), Pg.Term.size(f)))), A.AFs.w(fs), 0n, {==}))
      am.ok.adm(ds, A.AS{False{}, Bk.Term.Rwt{e, P, f}, fs},
        A.AS{False{}, e, Con{A.AF{A.FK.rwt{}, Bk.Quan.Q0{}, False{}, P, f}, fs}}, {==}, hw, hcan, hfs, {==})
    case Bk.Term.Min{+a, +b}:
      +hw = Equal.trans(Bool,
        Nat.is_lt(A.AS.w(A.AS{False{}, a, Con{A.AF{A.FK.minb{}, Bk.Quan.Q0{}, False{}, b, b}, fs}}), A.AS.w(A.AS{False{}, Bk.Term.Min{a, b}, fs})),
        Nat.is_lt(Nat.add(A.AS.w3(a), Nat.add(Nat.add(1n, A.AS.w3(b)), A.AFs.w(fs))), Nat.add(3n+Nat.add(A.AS.w3(a), A.AS.w3(b)), A.AFs.w(fs))),
        True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(A.AS.w3(a), Nat.add(1n+A.AS.w3(b), A.AFs.w(fs))), Nat.add(z, A.AFs.w(fs))),
          A.AS.w3(Bk.Term.Min{a, b}), 3n+Nat.add(A.AS.w3(a), A.AS.w3(b)), am.w3.bin(Pg.Term.size(a), Pg.Term.size(b))),
        am.w.bin_lt(A.AS.w3(a), A.AS.w3(b), A.AFs.w(fs), 1n, {==}))
      am.ok.adm(ds, A.AS{False{}, Bk.Term.Min{a, b}, fs},
        A.AS{False{}, a, Con{A.AF{A.FK.minb{}, Bk.Quan.Q0{}, False{}, b, b}, fs}}, {==}, hw, hcan, hfs, {==})
    case Bk.Term.Var{i}:
      am.ok.stuck(ds, A.AS{False{}, Bk.Term.Var{i}, fs}, fs, Bk.Term.Var{i}, {==}, hfs, {==}, {==})
    case Bk.Term.Typ{z0}:
      am.ft({A.AO.ok(ds, A.AS{False{}, Bk.Term.Typ{z0}, fs}, A.AO.halt{2, []}) == True{} : Bool}, hnf)
    case Bk.Term.All{z0, z1, z2}:
      am.ft({A.AO.ok(ds, A.AS{False{}, Bk.Term.All{z0, z1, z2}, fs}, A.AO.halt{2, []}) == True{} : Bool}, hnf)
    case Bk.Term.Lam{z0, z1}:
      am.ft({A.AO.ok(ds, A.AS{False{}, Bk.Term.Lam{z0, z1}, fs}, A.AO.halt{2, []}) == True{} : Bool}, hnf)
    case Bk.Term.Sig{z0, z1, z2}:
      am.ft({A.AO.ok(ds, A.AS{False{}, Bk.Term.Sig{z0, z1, z2}, fs}, A.AO.halt{2, []}) == True{} : Bool}, hnf)
    case Bk.Term.Prj{z0}:
      am.ft({A.AO.ok(ds, A.AS{False{}, Bk.Term.Prj{z0}, fs}, A.AO.halt{2, []}) == True{} : Bool}, hnf)
    case Bk.Term.Enu{z0}:
      am.ft({A.AO.ok(ds, A.AS{False{}, Bk.Term.Enu{z0}, fs}, A.AO.halt{2, []}) == True{} : Bool}, hnf)
    case Bk.Term.Lab{z0}:
      am.ft({A.AO.ok(ds, A.AS{False{}, Bk.Term.Lab{z0}, fs}, A.AO.halt{2, []}) == True{} : Bool}, hnf)
    case Bk.Term.Mat{z0, z1, z2}:
      am.ft({A.AO.ok(ds, A.AS{False{}, Bk.Term.Mat{z0, z1, z2}, fs}, A.AO.halt{2, []}) == True{} : Bool}, hnf)
    case Bk.Term.Efq{}:
      am.ft({A.AO.ok(ds, A.AS{False{}, Bk.Term.Efq{}, fs}, A.AO.halt{2, []}) == True{} : Bool}, hnf)
    case Bk.Term.Eql{z0, z1, z2}:
      am.ft({A.AO.ok(ds, A.AS{False{}, Bk.Term.Eql{z0, z1, z2}, fs}, A.AO.halt{2, []}) == True{} : Bool}, hnf)
    case Bk.Term.Rfl{}:
      am.ft({A.AO.ok(ds, A.AS{False{}, Bk.Term.Rfl{}, fs}, A.AO.halt{2, []}) == True{} : Bool}, hnf)

def am.eval.ok(+ds: List<&2, Bk.Def>, val: Bool, +vb: Bool, +t: Bk.Term, +fs: List<&2, A.AF>,
  ev: {vb || A.AM.former(t) == val : Bool},
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  +hcan: {C.Canon.is(A.AF.plugs(fs, t)) == True{} : Bool},
  +hvb: {Bool.not(vb) || El.Eval.vals(ds, t, False{}) == True{} : Bool}) ->
  {A.AO.ok(ds, A.AS{False{}, t, fs}, A.AM.eval(ds, val, t, fs)) == True{} : Bool}:
  match val:
    case True{}:
      am.ok.adm(ds, A.AS{False{}, t, fs}, A.AS{True{}, t, fs}, {==},
        am.nat.lt_add_r_both(0n, A.AS.w3(t), A.AFs.w(fs), am.w3.pos(t)),
        hcan, hfs, am.ev.val_or(ds, vb, t, hvb, ev))
    case False{}:
      match vb:
        case True{}:
          am.ft({A.AO.ok(ds, A.AS{False{}, t, fs}, A.AM.ev(ds, t, fs)) == True{} : Bool}, ev)
        case False{}:
          am.ev.ok(ds, t, fs, hfs, hcan, ev)

# Mode 1: AM.out, AM.redex, AM.ret, AM.back
# -----------------------------------------

def am.out.ok(+ds: List<&2, Bk.Def>, +v: Bk.Term, r: Maybe<&2, List<&2, Word(8n)>>,
  er: {Pg.Program.unbytes(v) == r : Maybe<&2, List<&2, Word(8n)>>},
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool}) ->
  {A.AO.ok(ds, A.AS{True{}, v, Nil{}}, A.AM.out(r)) == True{} : Bool}:
  match r:
    case None{}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), None{}, am.ev.stops(ds, v, hv)) :
        {C.Tm.none(C.Canon.opt(_)) && A.AO.res(2, Pg.Program.result.if(El.Eval.vals(ds, v, False{}), v), []) == True{} : Bool}
      %Equal.sym(Bool, El.Eval.vals(ds, v, False{}), True{}, hv) :
        {A.AO.res(2, Pg.Program.result.if(_, v), []) == True{} : Bool}
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(v), None{}, er) :
        {A.AO.res(2, _, []) == True{} : Bool}
      {==}
    case Some{+bs}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), None{}, am.ev.stops(ds, v, hv)) :
        {C.Tm.none(C.Canon.opt(_)) && A.AO.res(0, Pg.Program.result.if(El.Eval.vals(ds, v, False{}), v), bs) == True{} : Bool}
      %Equal.sym(Bool, El.Eval.vals(ds, v, False{}), True{}, hv) :
        {A.AO.res(0, Pg.Program.result.if(_, v), bs) == True{} : Bool}
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(v), Some{bs}, er) :
        {A.AO.res(0, _, bs) == True{} : Bool}
      CP.canon.name.is_eq.refl(bs)

def am.step.app_redex(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +y: Bk.Term,
  sf: Maybe<Bk.Term>, vf: Bool, live: Bool, sx: Maybe<Bk.Term>, vx: Bool, -r: Maybe<Bk.Term>,
  esf: {sf == None{} : Maybe<Bk.Term>}, evf: {vf == True{} : Bool},
  +hy: {Bool.not(live) || vx == True{} : Bool},
  esx: {vx == True{} : Bool} -> {sx == None{} : Maybe<Bk.Term>}) ->
  {El.Eval.step.app(q, f, y, sf, vf, live, sx, vx, r) == r : Maybe<Bk.Term>}:
  match live:
    case False{}:
      %Equal.sym(Maybe<Bk.Term>, sf, None{}, esf) : {El.Eval.step.app(q, f, y, _, vf, False{}, sx, vx, r) == r : Maybe<Bk.Term>}
      %Equal.sym(Bool, vf, True{}, evf) : {El.Eval.step.app(q, f, y, None{}, _, False{}, sx, vx, r) == r : Maybe<Bk.Term>}
      {==}
    case True{}:
      %Equal.sym(Maybe<Bk.Term>, sf, None{}, esf) : {El.Eval.step.app(q, f, y, _, vf, True{}, sx, vx, r) == r : Maybe<Bk.Term>}
      %Equal.sym(Bool, vf, True{}, evf) : {El.Eval.step.app(q, f, y, None{}, _, True{}, sx, vx, r) == r : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, sx, None{}, esx(hy)) : {El.Eval.step.app(q, f, y, None{}, True{}, True{}, _, vx, r) == r : Maybe<Bk.Term>}
      %Equal.sym(Bool, vx, True{}, hy) : {El.Eval.step.app(q, f, y, None{}, True{}, True{}, None{}, _, r) == r : Maybe<Bk.Term>}
      {==}

def am.app.to_redex(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +y: Bk.Term,
  +hf: {El.Eval.vals(ds, f, False{}) == True{} : Bool},
  +hy: {Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, y, False{}) == True{} : Bool}) ->
  {El.Eval.step(ds, Bk.Term.App{q, f, y}) == El.Eval.redex(ds, q, f, y) : Maybe<Bk.Term>}:
  am.step.app_redex(ds, q, f, y, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q),
    El.Eval.step(ds, y), El.Eval.vals(ds, y, False{}), El.Eval.redex(ds, q, f, y),
    am.ev.stops(ds, f, hf), hf, hy, e => am.ev.stops(ds, y, e))

def am.redex.lam(+ds: List<&2, Bk.Def>, +s: A.AS, +rest: List<&2, A.AF>, +q: Bk.Quan, +p: Bk.Quan, +b: Bk.Term, +y: Bk.Term,
  binds: Bool, eb: {El.Quan.binds(p, q, y) == binds : Bool},
  +et: {A.AS.term(s) == A.AF.plugs(rest, Bk.Term.App{q, Bk.Term.Lam{p, b}, y}) : Bk.Term},
  +hrest: {A.AFs.ok(ds, rest) == True{} : Bool},
  +hcan: {C.Canon.is(A.AS.term(s)) == True{} : Bool},
  +hy: {Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, y, False{}) == True{} : Bool}) ->
  {A.AO.ok(ds, s, A.AM.need(binds, A.AS{False{}, A.AM.copy(b, [A.Ag{Bk.Quan.Q0{}, False{}, y}]), rest})) == True{} : Bool}:
  match binds:
    case True{}:
      +hstep0 = Equal.trans(Maybe<Bk.Term>,
        El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Lam{p, b}, y}),
        El.Eval.redex.if(El.Quan.binds(p, q, y), El.Term.inst(b, y)),
        Some{El.Term.inst(b, y)},
        am.app.to_redex(ds, q, Bk.Term.Lam{p, b}, y, {==}, hy),
        Equal.cong(Bool, Maybe<Bk.Term>, z => El.Eval.redex.if(z, El.Term.inst(b, y)), El.Quan.binds(p, q, y), True{}, eb))
      am.ok.step(ds, s, A.AS{False{}, A.AM.copy(b, [A.Ag{Bk.Quan.Q0{}, False{}, y}]), rest}, rest,
        Bk.Term.App{q, Bk.Term.Lam{p, b}, y}, El.Term.inst(b, y),
        et, {==}, hrest, hcan, hstep0, hrest, {==})
    case False{}:
      +hstep0 = Equal.trans(Maybe<Bk.Term>,
        El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Lam{p, b}, y}),
        El.Eval.redex.if(El.Quan.binds(p, q, y), El.Term.inst(b, y)),
        None{},
        am.app.to_redex(ds, q, Bk.Term.Lam{p, b}, y, {==}, hy),
        Equal.cong(Bool, Maybe<Bk.Term>, z => El.Eval.redex.if(z, El.Term.inst(b, y)), El.Quan.binds(p, q, y), False{}, eb))
      am.ok.stuck(ds, s, rest, Bk.Term.App{q, Bk.Term.Lam{p, b}, y}, et, hrest, hstep0, {==})

def am.redex.prj(+ds: List<&2, Bk.Def>, +s: A.AS, +rest: List<&2, A.AF>, +q: Bk.Quan, +h: Bk.Term, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  live: Bool, +el: {El.Quan.live(q) == live : Bool},
  +et: {A.AS.term(s) == A.AF.plugs(rest, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}) : Bk.Term},
  +hrest: {A.AFs.ok(ds, rest) == True{} : Bool},
  +hcan: {C.Canon.is(A.AS.term(s)) == True{} : Bool},
  +hy: {Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, Bk.Term.Tup{r, a, b}, False{}) == True{} : Bool}) ->
  {A.AO.ok(ds, s, A.AM.need(live, A.AS{False{}, h,
    Con{A.AF{A.FK.val{}, El.Quan.fld(r, q), El.Quan.live(r), a, a}, Con{A.AF{A.FK.val{}, q, True{}, b, b}, rest}}})) == True{} : Bool}:
  match live:
    case True{}:
      +hstep0 = Equal.trans(Maybe<Bk.Term>,
        El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}),
        El.Eval.redex.if(El.Quan.live(q), Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h, a}, b}),
        Some{Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h, a}, b}},
        am.app.to_redex(ds, q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}, {==}, hy),
        Equal.cong(Bool, Maybe<Bk.Term>, z => El.Eval.redex.if(z, Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h, a}, b}), El.Quan.live(q), True{}, el))
      +htup = am.imp.app(El.Quan.live(q), El.Eval.vals(ds, Bk.Term.Tup{r, a, b}, False{}), hy, el)
      +ha = am.and.l(Bool.not(El.Quan.live(r)) || El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), htup)
      +hb = am.and.r(Bool.not(El.Quan.live(r)) || El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), htup)
      +hcf = C.term.is_eq_ok(C.Canon.term(A.AF.plugs(rest, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}), 0n),
        A.AF.plugs(rest, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}),
        Equal.trans(Bool, C.Canon.is(A.AF.plugs(rest, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}})), C.Canon.is(A.AS.term(s)), True{},
          am.cong.canon_is(A.AF.plugs(rest, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}), A.AS.term(s),
            Equal.sym(Bk.Term, A.AS.term(s), A.AF.plugs(rest, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}), et)), hcan))
      +hu = am.p2.fst({C.Canon.term(Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, 0n) == Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}} : Bk.Term},
        {C.Canon.term(A.AF.plugs(rest, Bk.Term.Efq{}), 0n) == A.AF.plugs(rest, C.Canon.term(Bk.Term.Efq{}, 0n)) : Bk.Term},
        am.plugs.canon(rest, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, Bk.Term.Efq{}, hcf))
      +hh = Equal.cong(Bk.Term, Bk.Term, am.prj.h, C.Canon.term(Bk.Term.Prj{h}, 0n), Bk.Term.Prj{h},
        Equal.cong(Bk.Term, Bk.Term, am.app.f, C.Canon.term(Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, 0n),
          Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, hu))
      +hty = Equal.cong(Bk.Term, Bk.Term, am.app.x, C.Canon.term(Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, 0n),
        Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, hu)
      +hca = Equal.cong(Bk.Term, Bk.Term, am.tup.a, C.Canon.term(Bk.Term.Tup{r, a, b}, 0n), Bk.Term.Tup{r, a, b}, hty)
      +hcb = Equal.cong(Bk.Term, Bk.Term, am.tup.b, C.Canon.term(Bk.Term.Tup{r, a, b}, 0n), Bk.Term.Tup{r, a, b}, hty)
      +hc_res = Equal.trans(Bk.Term,
        Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), C.Canon.term(h, 0n), C.Canon.term(a, 0n)}, C.Canon.term(b, 0n)},
        Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h, a}, C.Canon.term(b, 0n)},
        Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h, a}, b},
        Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{q, z, C.Canon.term(b, 0n)},
          Bk.Term.App{El.Quan.fld(r, q), C.Canon.term(h, 0n), C.Canon.term(a, 0n)},
          Bk.Term.App{El.Quan.fld(r, q), h, a},
          Equal.trans(Bk.Term,
            Bk.Term.App{El.Quan.fld(r, q), C.Canon.term(h, 0n), C.Canon.term(a, 0n)},
            Bk.Term.App{El.Quan.fld(r, q), h, C.Canon.term(a, 0n)},
            Bk.Term.App{El.Quan.fld(r, q), h, a},
            Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{El.Quan.fld(r, q), z, C.Canon.term(a, 0n)}, C.Canon.term(h, 0n), h, hh),
            Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{El.Quan.fld(r, q), h, z}, C.Canon.term(a, 0n), a, hca))),
        Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h, a}, z}, C.Canon.term(b, 0n), b, hcb))
      +hfs2 = am.and.i(Bool.not(El.Quan.live(r)) || El.Eval.vals(ds, a, False{}),
        El.Eval.vals(ds, b, False{}) && A.AFs.ok(ds, rest),
        ha, am.and.i(El.Eval.vals(ds, b, False{}), A.AFs.ok(ds, rest), hb, hrest))
      am.ok.step(ds, s,
        A.AS{False{}, h, Con{A.AF{A.FK.val{}, El.Quan.fld(r, q), El.Quan.live(r), a, a}, Con{A.AF{A.FK.val{}, q, True{}, b, b}, rest}}},
        rest, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h, a}, b},
        et,
        Equal.cong(Bk.Term, Bk.Term, z => A.AF.plugs(rest, z),
          Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h, a}, b},
          C.Canon.term(Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h, a}, b}, 0n),
          Equal.sym(Bk.Term, C.Canon.term(Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h, a}, b}, 0n),
            Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h, a}, b}, hc_res)),
        hrest, hcan, hstep0, hfs2, {==})
    case False{}:
      +hstep0 = Equal.trans(Maybe<Bk.Term>,
        El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}),
        El.Eval.redex.if(El.Quan.live(q), Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h, a}, b}),
        None{},
        am.app.to_redex(ds, q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}, {==}, hy),
        Equal.cong(Bool, Maybe<Bk.Term>, z => El.Eval.redex.if(z, Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h, a}, b}), El.Quan.live(q), False{}, el))
      am.ok.stuck(ds, s, rest, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, et, hrest, hstep0, {==})

def am.redex.mat.hit(+ds: List<&2, Bk.Def>, +s: A.AS, +rest: List<&2, A.AF>, +q: Bk.Quan,
  +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +j: List<&2, Word(8n)>,
  hit: Bool, ehit: {Sd.Name.is_eq(j, k) == hit : Bool},
  +et: {A.AS.term(s) == A.AF.plugs(rest, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}) : Bk.Term},
  +hrest: {A.AFs.ok(ds, rest) == True{} : Bool},
  +hcan: {C.Canon.is(A.AS.term(s)) == True{} : Bool},
  +hstep0: {El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}) ==
    Some{El.Eval.redex.pick(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, m, Bk.Term.Lab{j}})} : Maybe<Bk.Term>}) ->
  {A.AO.ok(ds, s, A.AO.next{A.AM.mat(hit, q, j, h, m, rest)}) == True{} : Bool}:
  match hit:
    case True{}:
      +hcf = C.term.is_eq_ok(C.Canon.term(A.AF.plugs(rest, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}), 0n),
        A.AF.plugs(rest, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}),
        Equal.trans(Bool, C.Canon.is(A.AF.plugs(rest, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}})), C.Canon.is(A.AS.term(s)), True{},
          am.cong.canon_is(A.AF.plugs(rest, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}), A.AS.term(s),
            Equal.sym(Bk.Term, A.AS.term(s), A.AF.plugs(rest, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}), et)), hcan))
      +hu = am.p2.fst({C.Canon.term(Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, 0n) == Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}} : Bk.Term},
        {C.Canon.term(A.AF.plugs(rest, Bk.Term.Efq{}), 0n) == A.AF.plugs(rest, C.Canon.term(Bk.Term.Efq{}, 0n)) : Bk.Term},
        am.plugs.canon(rest, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, Bk.Term.Efq{}, hcf))
      +hmat = Equal.cong(Bk.Term, Bk.Term, am.app.f, C.Canon.term(Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, 0n),
        Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, hu)
      +hh = Equal.cong(Bk.Term, Bk.Term, am.mat.h, C.Canon.term(Bk.Term.Mat{k, h, m}, 0n), Bk.Term.Mat{k, h, m}, hmat)
      +hst = Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}),
        Some{El.Eval.redex.pick(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, m, Bk.Term.Lab{j}})},
        Some{h},
        hstep0,
        Equal.cong(Bool, Maybe<Bk.Term>, z => Some{El.Eval.redex.pick(z, h, Bk.Term.App{q, m, Bk.Term.Lab{j}})},
          Sd.Name.is_eq(j, k), True{}, ehit))
      am.ok.step(ds, s, A.AS{False{}, h, rest}, rest, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, h,
        et, Equal.cong(Bk.Term, Bk.Term, z => A.AF.plugs(rest, z), h, C.Canon.term(h, 0n), Equal.sym(Bk.Term, C.Canon.term(h, 0n), h, hh)),
        hrest, hcan, hst, hrest, {==})
    case False{}:
      +hcf = C.term.is_eq_ok(C.Canon.term(A.AF.plugs(rest, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}), 0n),
        A.AF.plugs(rest, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}),
        Equal.trans(Bool, C.Canon.is(A.AF.plugs(rest, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}})), C.Canon.is(A.AS.term(s)), True{},
          am.cong.canon_is(A.AF.plugs(rest, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}), A.AS.term(s),
            Equal.sym(Bk.Term, A.AS.term(s), A.AF.plugs(rest, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}), et)), hcan))
      +hu = am.p2.fst({C.Canon.term(Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, 0n) == Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}} : Bk.Term},
        {C.Canon.term(A.AF.plugs(rest, Bk.Term.Efq{}), 0n) == A.AF.plugs(rest, C.Canon.term(Bk.Term.Efq{}, 0n)) : Bk.Term},
        am.plugs.canon(rest, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, Bk.Term.Efq{}, hcf))
      +hmat = Equal.cong(Bk.Term, Bk.Term, am.app.f, C.Canon.term(Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, 0n),
        Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, hu)
      +hm = Equal.cong(Bk.Term, Bk.Term, am.mat.m, C.Canon.term(Bk.Term.Mat{k, h, m}, 0n), Bk.Term.Mat{k, h, m}, hmat)
      +hst = Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}),
        Some{El.Eval.redex.pick(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, m, Bk.Term.Lab{j}})},
        Some{Bk.Term.App{q, m, Bk.Term.Lab{j}}},
        hstep0,
        Equal.cong(Bool, Maybe<Bk.Term>, z => Some{El.Eval.redex.pick(z, h, Bk.Term.App{q, m, Bk.Term.Lab{j}})},
          Sd.Name.is_eq(j, k), False{}, ehit))
      am.ok.step(ds, s, A.AS{False{}, m, Con{A.AF{A.FK.val{}, q, True{}, Bk.Term.Lab{j}, Bk.Term.Lab{j}}, rest}},
        rest, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, Bk.Term.App{q, m, Bk.Term.Lab{j}},
        et,
        Equal.cong(Bk.Term, Bk.Term, z => A.AF.plugs(rest, Bk.Term.App{q, z, Bk.Term.Lab{j}}), m, C.Canon.term(m, 0n),
          Equal.sym(Bk.Term, C.Canon.term(m, 0n), m, hm)),
        hrest, hcan, hst, hrest, {==})

def am.redex.mat(+ds: List<&2, Bk.Def>, +s: A.AS, +rest: List<&2, A.AF>, +q: Bk.Quan,
  +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +j: List<&2, Word(8n)>,
  live: Bool, +el: {El.Quan.live(q) == live : Bool},
  +et: {A.AS.term(s) == A.AF.plugs(rest, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}) : Bk.Term},
  +hrest: {A.AFs.ok(ds, rest) == True{} : Bool},
  +hcan: {C.Canon.is(A.AS.term(s)) == True{} : Bool},
  +hy: {Bool.not(El.Quan.live(q)) || True{} == True{} : Bool}) ->
  {A.AO.ok(ds, s, A.AM.need(live, A.AM.mat(Sd.Name.is_eq(j, k), q, j, h, m, rest))) == True{} : Bool}:
  match live:
    case True{}:
      +hstep0 = Equal.trans(Maybe<Bk.Term>,
        El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}),
        El.Eval.redex.if(El.Quan.live(q), El.Eval.redex.pick(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, m, Bk.Term.Lab{j}})),
        Some{El.Eval.redex.pick(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, m, Bk.Term.Lab{j}})},
        am.app.to_redex(ds, q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}, {==}, hy),
        Equal.cong(Bool, Maybe<Bk.Term>, z => El.Eval.redex.if(z, El.Eval.redex.pick(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, m, Bk.Term.Lab{j}})),
          El.Quan.live(q), True{}, el))
      am.redex.mat.hit(ds, s, rest, q, k, h, m, j, Sd.Name.is_eq(j, k), {==}, et, hrest, hcan, hstep0)
    case False{}:
      +hstep0 = Equal.trans(Maybe<Bk.Term>,
        El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}),
        El.Eval.redex.if(El.Quan.live(q), El.Eval.redex.pick(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, m, Bk.Term.Lab{j}})),
        None{},
        am.app.to_redex(ds, q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}, {==}, hy),
        Equal.cong(Bool, Maybe<Bk.Term>, z => El.Eval.redex.if(z, El.Eval.redex.pick(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, m, Bk.Term.Lab{j}})),
          El.Quan.live(q), False{}, el))
      am.ok.stuck(ds, s, rest, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, et, hrest, hstep0, {==})

def am.head.ref(+ds: List<&2, Bk.Def>, g: Bk.Term, hvt: {El.Eval.vals(ds, g, True{}) == True{} : Bool}) ->
  Sigma<&2, &2, List<&2, Word(8n)>, k => {El.Term.head(g) == Bk.Term.Ref{k} : Bk.Term}>:
  match g:
    case Bk.Term.Ref{k}:
      (k, {==})
    case Bk.Term.App{+q, +f, +x}:
      am.head.ref(ds, f, am.and.l(El.Eval.vals(ds, f, True{}), Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}), hvt))
    case Bk.Term.Var{z0}:
      am.ff(Sigma<&2, &2, List<&2, Word(8n)>, k => {Bk.Term.Var{z0} == Bk.Term.Ref{k} : Bk.Term}>, hvt)
    case Bk.Term.Ann{z0, z1}:
      am.ff(Sigma<&2, &2, List<&2, Word(8n)>, k => {Bk.Term.Ann{z0, z1} == Bk.Term.Ref{k} : Bk.Term}>, hvt)
    case Bk.Term.Let{z0, z1, z2}:
      am.ff(Sigma<&2, &2, List<&2, Word(8n)>, k => {Bk.Term.Let{z0, z1, z2} == Bk.Term.Ref{k} : Bk.Term}>, hvt)
    case Bk.Term.Typ{z0}:
      am.ff(Sigma<&2, &2, List<&2, Word(8n)>, k => {Bk.Term.Typ{z0} == Bk.Term.Ref{k} : Bk.Term}>, hvt)
    case Bk.Term.Min{z0, z1}:
      am.ff(Sigma<&2, &2, List<&2, Word(8n)>, k => {Bk.Term.Min{z0, z1} == Bk.Term.Ref{k} : Bk.Term}>, hvt)
    case Bk.Term.All{z0, z1, z2}:
      am.ff(Sigma<&2, &2, List<&2, Word(8n)>, k => {Bk.Term.All{z0, z1, z2} == Bk.Term.Ref{k} : Bk.Term}>, hvt)
    case Bk.Term.Lam{z0, z1}:
      am.ff(Sigma<&2, &2, List<&2, Word(8n)>, k => {Bk.Term.Lam{z0, z1} == Bk.Term.Ref{k} : Bk.Term}>, hvt)
    case Bk.Term.Sig{z0, z1, z2}:
      am.ff(Sigma<&2, &2, List<&2, Word(8n)>, k => {Bk.Term.Sig{z0, z1, z2} == Bk.Term.Ref{k} : Bk.Term}>, hvt)
    case Bk.Term.Tup{z0, z1, z2}:
      am.ff(Sigma<&2, &2, List<&2, Word(8n)>, k => {Bk.Term.Tup{z0, z1, z2} == Bk.Term.Ref{k} : Bk.Term}>, hvt)
    case Bk.Term.Prj{z0}:
      am.ff(Sigma<&2, &2, List<&2, Word(8n)>, k => {Bk.Term.Prj{z0} == Bk.Term.Ref{k} : Bk.Term}>, hvt)
    case Bk.Term.Enu{z0}:
      am.ff(Sigma<&2, &2, List<&2, Word(8n)>, k => {Bk.Term.Enu{z0} == Bk.Term.Ref{k} : Bk.Term}>, hvt)
    case Bk.Term.Lab{z0}:
      am.ff(Sigma<&2, &2, List<&2, Word(8n)>, k => {Bk.Term.Lab{z0} == Bk.Term.Ref{k} : Bk.Term}>, hvt)
    case Bk.Term.Mat{z0, z1, z2}:
      am.ff(Sigma<&2, &2, List<&2, Word(8n)>, k => {Bk.Term.Mat{z0, z1, z2} == Bk.Term.Ref{k} : Bk.Term}>, hvt)
    case Bk.Term.Efq{}:
      am.ff(Sigma<&2, &2, List<&2, Word(8n)>, k => {Bk.Term.Efq{} == Bk.Term.Ref{k} : Bk.Term}>, hvt)
    case Bk.Term.Eql{z0, z1, z2}:
      am.ff(Sigma<&2, &2, List<&2, Word(8n)>, k => {Bk.Term.Eql{z0, z1, z2} == Bk.Term.Ref{k} : Bk.Term}>, hvt)
    case Bk.Term.Rfl{}:
      am.ff(Sigma<&2, &2, List<&2, Word(8n)>, k => {Bk.Term.Rfl{} == Bk.Term.Ref{k} : Bk.Term}>, hvt)
    case Bk.Term.Rwt{z0, z1, z2}:
      am.ff(Sigma<&2, &2, List<&2, Word(8n)>, k => {Bk.Term.Rwt{z0, z1, z2} == Bk.Term.Ref{k} : Bk.Term}>, hvt)

def am.head.ref.use(-G: Type, +g: Bk.Term,
  p: Sigma<&2, &2, List<&2, Word(8n)>, k => {El.Term.head(g) == Bk.Term.Ref{k} : Bk.Term}>,
  f: @+k: List<&2, Word(8n)> -> @+hk: {El.Term.head(g) == Bk.Term.Ref{k} : Bk.Term} -> G) -> G:
  (+k, +hk) = p
  f(k, hk)

def am.redex.spine(+ds: List<&2, Bk.Def>, +s: A.AS, +rest: List<&2, A.AF>, +q: Bk.Quan, +g: Bk.Term, +y: Bk.Term,
  +et: {A.AS.term(s) == A.AF.plugs(rest, Bk.Term.App{q, g, y}) : Bk.Term},
  +hw: {Nat.is_lt(A.AFs.w(rest), A.AS.w(s)) == True{} : Bool},
  +hrest: {A.AFs.ok(ds, rest) == True{} : Bool},
  +hcan: {C.Canon.is(A.AS.term(s)) == True{} : Bool},
  +hgf: {El.Eval.vals(ds, g, False{}) == True{} : Bool},
  +hgt: {El.Eval.vals(ds, g, True{}) == True{} : Bool},
  +hy: {Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, y, False{}) == True{} : Bool}) ->
  {A.AO.ok(ds, s, A.AM.head(ds, El.Term.head(g), A.AM.args(g, [A.Ag{q, El.Quan.live(q), y}]), A.AS{True{}, Bk.Term.App{q, g, y}, rest}, rest)) == True{} : Bool}:
  am.head.ref.use(
    {A.AO.ok(ds, s, A.AM.head(ds, El.Term.head(g), A.AM.args(g, [A.Ag{q, El.Quan.live(q), y}]), A.AS{True{}, Bk.Term.App{q, g, y}, rest}, rest)) == True{} : Bool},
    g, am.head.ref(ds, g, hgt),
    k => hk =>
      +hcf = C.term.is_eq_ok(C.Canon.term(A.AF.plugs(rest, Bk.Term.App{q, g, y}), 0n), A.AF.plugs(rest, Bk.Term.App{q, g, y}),
        Equal.trans(Bool, C.Canon.is(A.AF.plugs(rest, Bk.Term.App{q, g, y})), C.Canon.is(A.AS.term(s)), True{},
          am.cong.canon_is(A.AF.plugs(rest, Bk.Term.App{q, g, y}), A.AS.term(s),
            Equal.sym(Bk.Term, A.AS.term(s), A.AF.plugs(rest, Bk.Term.App{q, g, y}), et)), hcan))
      +hu = am.p2.fst({C.Canon.term(Bk.Term.App{q, g, y}, 0n) == Bk.Term.App{q, g, y} : Bk.Term},
        {C.Canon.term(A.AF.plugs(rest, Bk.Term.Efq{}), 0n) == A.AF.plugs(rest, C.Canon.term(Bk.Term.Efq{}, 0n)) : Bk.Term},
        am.plugs.canon(rest, Bk.Term.App{q, g, y}, Bk.Term.Efq{}, hcf))
      +hgc = Equal.cong(Bk.Term, Bk.Term, am.app.f, C.Canon.term(Bk.Term.App{q, g, y}, 0n), Bk.Term.App{q, g, y}, hu)
      +hyc0 = Equal.cong(Bk.Term, Bk.Term, am.app.x, C.Canon.term(Bk.Term.App{q, g, y}, 0n), Bk.Term.App{q, g, y}, hu)
      +hyc = Equal.trans(Bool, C.Term.is_eq(C.Canon.term(y, 0n), y), C.Term.is_eq(y, y), True{},
        Equal.cong(Bk.Term, Bool, z => C.Term.is_eq(z, y), C.Canon.term(y, 0n), y, hyc0), C.term.is_eq_refl(y))
      +pargs = am.am_args.ok(ds, g, [A.Ag{q, El.Quan.live(q), y}], hgt, hgc,
        am.and.i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, y, False{}), True{}, hy, {==}),
        am.and.i(C.Canon.is(y), True{}, hyc, {==}))
      +hxs_ok = am.p2.fst({am.ags.ok(ds, A.AM.args(g, [A.Ag{q, El.Quan.live(q), y}])) == True{} : Bool},
        {am.ags.canon(A.AM.args(g, [A.Ag{q, El.Quan.live(q), y}])) == True{} : Bool}, pargs)
      +hxs_c = am.p2.snd({am.ags.ok(ds, A.AM.args(g, [A.Ag{q, El.Quan.live(q), y}])) == True{} : Bool},
        {am.ags.canon(A.AM.args(g, [A.Ag{q, El.Quan.live(q), y}])) == True{} : Bool}, pargs)
      +hstep_call = Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{q, g, y}), El.Eval.redex(ds, q, g, y),
        El.Eval.call(ds, Bk.Term.App{q, g, y}),
        am.app.to_redex(ds, q, g, y, hgf, hy),
        am.redex.call(ds, g, q, y, hgt))
      %Equal.sym(Bk.Term, El.Term.head(g), Bk.Term.Ref{k}, hk) :
        {A.AO.ok(ds, s, A.AM.head(ds, _, A.AM.args(g, [A.Ag{q, El.Quan.live(q), y}]), A.AS{True{}, Bk.Term.App{q, g, y}, rest}, rest)) == True{} : Bool}
      am.call.body(ds, s, rest, Bk.Term.App{q, g, y}, k, El.Book.get(ds, k), A.AM.args(g, [A.Ag{q, El.Quan.live(q), y}]),
        {==}, et, hw, hrest, hcan,
        am.and.i(El.Eval.vals(ds, g, True{}), Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, y, False{}), hgt, hy),
        hk,
        am.am_args.args(g, [A.Ag{q, El.Quan.live(q), y}]),
        hxs_ok, hxs_c, hstep_call))

def am.redex.halt(+ds: List<&2, Bk.Def>, +s: A.AS, +rest: List<&2, A.AF>, +q: Bk.Quan, +g: Bk.Term, +y: Bk.Term,
  +et: {A.AS.term(s) == A.AF.plugs(rest, Bk.Term.App{q, g, y}) : Bk.Term},
  +hrest: {A.AFs.ok(ds, rest) == True{} : Bool},
  +hgf: {El.Eval.vals(ds, g, False{}) == True{} : Bool},
  +hy: {Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, y, False{}) == True{} : Bool},
  +hrn: {El.Eval.redex(ds, q, g, y) == None{} : Maybe<Bk.Term>},
  +hvn: {El.Eval.vals(ds, Bk.Term.App{q, g, y}, False{}) == False{} : Bool}) ->
  {A.AO.ok(ds, s, A.AO.halt{2, []}) == True{} : Bool}:
  am.ok.stuck(ds, s, rest, Bk.Term.App{q, g, y}, et, hrest,
    Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{q, g, y}), El.Eval.redex(ds, q, g, y), None{},
      am.app.to_redex(ds, q, g, y, hgf, hy), hrn),
    hvn)

def am.redex.ok(+ds: List<&2, Bk.Def>, +s: A.AS, +rest: List<&2, A.AF>, +q: Bk.Quan, +f: Bk.Term, +y: Bk.Term,
  +et: {A.AS.term(s) == A.AF.plugs(rest, Bk.Term.App{q, f, y}) : Bk.Term},
  +hw: {Nat.is_lt(A.AFs.w(rest), A.AS.w(s)) == True{} : Bool},
  +hrest: {A.AFs.ok(ds, rest) == True{} : Bool},
  +hcan: {C.Canon.is(A.AS.term(s)) == True{} : Bool},
  +hf: {El.Eval.vals(ds, f, False{}) == True{} : Bool},
  +hy: {Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, y, False{}) == True{} : Bool}) ->
  {A.AO.ok(ds, s, A.AM.redex(ds, q, f, y, rest)) == True{} : Bool}:
  match f:
    case Bk.Term.Lam{p, b}:
      am.redex.lam(ds, s, rest, q, p, b, y, El.Quan.binds(p, q, y), {==}, et, hrest, hcan, hy)
    case Bk.Term.Prj{h}:
      match y:
        case Bk.Term.Tup{r, a, b}:
          am.redex.prj(ds, s, rest, q, h, r, a, b, El.Quan.live(q), {==}, et, hrest, hcan, hy)
        case Bk.Term.Var{z0}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Prj{h}, Bk.Term.Var{z0}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Ref{z0}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Prj{h}, Bk.Term.Ref{z0}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Ann{z0, z1}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Prj{h}, Bk.Term.Ann{z0, z1}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Let{z0, z1, z2}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Prj{h}, Bk.Term.Let{z0, z1, z2}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Typ{z0}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Prj{h}, Bk.Term.Typ{z0}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Min{z0, z1}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Prj{h}, Bk.Term.Min{z0, z1}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.All{z0, z1, z2}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Prj{h}, Bk.Term.All{z0, z1, z2}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Lam{z0, z1}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Prj{h}, Bk.Term.Lam{z0, z1}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.App{z0, z1, z2}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Prj{h}, Bk.Term.App{z0, z1, z2}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Sig{z0, z1, z2}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Prj{h}, Bk.Term.Sig{z0, z1, z2}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Prj{z0}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Prj{h}, Bk.Term.Prj{z0}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Enu{z0}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Prj{h}, Bk.Term.Enu{z0}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Lab{z0}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Prj{h}, Bk.Term.Lab{z0}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Mat{z0, z1, z2}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Prj{h}, Bk.Term.Mat{z0, z1, z2}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Efq{}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Prj{h}, Bk.Term.Efq{}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Eql{z0, z1, z2}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Prj{h}, Bk.Term.Eql{z0, z1, z2}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Rfl{}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Prj{h}, Bk.Term.Rfl{}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Rwt{z0, z1, z2}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Prj{h}, Bk.Term.Rwt{z0, z1, z2}, et, hrest, {==}, hy, {==}, {==})
    case Bk.Term.Mat{k, h, m}:
      match y:
        case Bk.Term.Lab{j}:
          am.redex.mat(ds, s, rest, q, k, h, m, j, El.Quan.live(q), {==}, et, hrest, hcan, hy)
        case Bk.Term.Var{z0}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Mat{k, h, m}, Bk.Term.Var{z0}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Ref{z0}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Mat{k, h, m}, Bk.Term.Ref{z0}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Ann{z0, z1}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Mat{k, h, m}, Bk.Term.Ann{z0, z1}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Let{z0, z1, z2}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Mat{k, h, m}, Bk.Term.Let{z0, z1, z2}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Typ{z0}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Mat{k, h, m}, Bk.Term.Typ{z0}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Min{z0, z1}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Mat{k, h, m}, Bk.Term.Min{z0, z1}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.All{z0, z1, z2}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Mat{k, h, m}, Bk.Term.All{z0, z1, z2}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Lam{z0, z1}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Mat{k, h, m}, Bk.Term.Lam{z0, z1}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.App{z0, z1, z2}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Mat{k, h, m}, Bk.Term.App{z0, z1, z2}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Sig{z0, z1, z2}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Mat{k, h, m}, Bk.Term.Sig{z0, z1, z2}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Tup{z0, z1, z2}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Mat{k, h, m}, Bk.Term.Tup{z0, z1, z2}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Prj{z0}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Mat{k, h, m}, Bk.Term.Prj{z0}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Enu{z0}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Mat{k, h, m}, Bk.Term.Enu{z0}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Mat{z0, z1, z2}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{z0, z1, z2}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Efq{}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Mat{k, h, m}, Bk.Term.Efq{}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Eql{z0, z1, z2}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Mat{k, h, m}, Bk.Term.Eql{z0, z1, z2}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Rfl{}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Mat{k, h, m}, Bk.Term.Rfl{}, et, hrest, {==}, hy, {==}, {==})
        case Bk.Term.Rwt{z0, z1, z2}:
          am.redex.halt(ds, s, rest, q, Bk.Term.Mat{k, h, m}, Bk.Term.Rwt{z0, z1, z2}, et, hrest, {==}, hy, {==}, {==})
    case Bk.Term.Ref{k}:
      am.redex.spine(ds, s, rest, q, Bk.Term.Ref{k}, y, et, hw, hrest, hcan, hf, {==}, hy)
    case Bk.Term.App{qa, fa, xa}:
      +hgt = am.and.l(El.Eval.vals(ds, Bk.Term.App{qa, fa, xa}, True{}), El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{qa, fa, xa})), hf)
      am.redex.spine(ds, s, rest, q, Bk.Term.App{qa, fa, xa}, y, et, hw, hrest, hcan, hf, hgt, hy)
    case Bk.Term.Var{z0}:
      am.ff({A.AO.ok(ds, s, A.AM.redex(ds, q, Bk.Term.Var{z0}, y, rest)) == True{} : Bool}, hf)
    case Bk.Term.Ann{z0, z1}:
      am.ff({A.AO.ok(ds, s, A.AM.redex(ds, q, Bk.Term.Ann{z0, z1}, y, rest)) == True{} : Bool}, hf)
    case Bk.Term.Let{z0, z1, z2}:
      am.ff({A.AO.ok(ds, s, A.AM.redex(ds, q, Bk.Term.Let{z0, z1, z2}, y, rest)) == True{} : Bool}, hf)
    case Bk.Term.Typ{z0}:
      am.redex.halt(ds, s, rest, q, Bk.Term.Typ{z0}, y, et, hrest, hf, hy, {==}, {==})
    case Bk.Term.Min{z0, z1}:
      am.ff({A.AO.ok(ds, s, A.AM.redex(ds, q, Bk.Term.Min{z0, z1}, y, rest)) == True{} : Bool}, hf)
    case Bk.Term.All{z0, z1, z2}:
      am.redex.halt(ds, s, rest, q, Bk.Term.All{z0, z1, z2}, y, et, hrest, hf, hy, {==}, {==})
    case Bk.Term.Sig{z0, z1, z2}:
      am.redex.halt(ds, s, rest, q, Bk.Term.Sig{z0, z1, z2}, y, et, hrest, hf, hy, {==}, {==})
    case Bk.Term.Tup{z0, z1, z2}:
      am.redex.halt(ds, s, rest, q, Bk.Term.Tup{z0, z1, z2}, y, et, hrest, hf, hy, {==}, {==})
    case Bk.Term.Enu{z0}:
      am.redex.halt(ds, s, rest, q, Bk.Term.Enu{z0}, y, et, hrest, hf, hy, {==}, {==})
    case Bk.Term.Lab{z0}:
      am.redex.halt(ds, s, rest, q, Bk.Term.Lab{z0}, y, et, hrest, hf, hy, {==}, {==})
    case Bk.Term.Efq{}:
      am.redex.halt(ds, s, rest, q, Bk.Term.Efq{}, y, et, hrest, hf, hy, {==}, {==})
    case Bk.Term.Eql{z0, z1, z2}:
      am.redex.halt(ds, s, rest, q, Bk.Term.Eql{z0, z1, z2}, y, et, hrest, hf, hy, {==}, {==})
    case Bk.Term.Rfl{}:
      am.redex.halt(ds, s, rest, q, Bk.Term.Rfl{}, y, et, hrest, hf, hy, {==}, {==})
    case Bk.Term.Rwt{z0, z1, z2}:
      am.ff({A.AO.ok(ds, s, A.AM.redex(ds, q, Bk.Term.Rwt{z0, z1, z2}, y, rest)) == True{} : Bool}, hf)

def am.arg.hy(live: Bool, k: Bool, +va: Bool,
  eh: {live && Bool.not(k) == False{} : Bool},
  hk: {Bool.not(k) || va == True{} : Bool}) ->
  {Bool.not(live) || va == True{} : Bool}:
  match live k:
    case False{} _:
      {==}
    case True{} True{}:
      hk
    case True{} False{}:
      am.ft({va == True{} : Bool}, eh)

def am.arg.ok(+ds: List<&2, Bk.Def>, +s: A.AS, +rest: List<&2, A.AF>,
  swap: Bool, +q: Bk.Quan, +k: Bool, +v: Bk.Term, +a: Bk.Term,
  +esw: {El.Quan.live(q) && Bool.not(k) == swap : Bool},
  +et: {A.AS.term(s) == A.AF.plugs(rest, Bk.Term.App{q, v, a}) : Bk.Term},
  +hws: {A.AS.w(s) == Nat.add(Bool.pick(Nat, swap, 2n+A.AS.w3(a), 1n), A.AFs.w(rest)) : Nat},
  +hk: {Bool.not(k) || El.Eval.vals(ds, a, False{}) == True{} : Bool},
  +hrest: {A.AFs.ok(ds, rest) == True{} : Bool},
  +hcan: {C.Canon.is(A.AS.term(s)) == True{} : Bool},
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool}) ->
  {A.AO.ok(ds, s, A.AM.arg(ds, swap, q, v, a, rest)) == True{} : Bool}:
  match swap:
    case True{}:
      +el = am.and.l(El.Quan.live(q), Bool.not(k), esw)
      +hfs2 = am.and.i(El.Quan.live(q) && El.Eval.vals(ds, v, False{}), A.AFs.ok(ds, rest),
        am.and.i(El.Quan.live(q), El.Eval.vals(ds, v, False{}), el, hv), hrest)
      +hw = Equal.trans(Bool,
        Nat.is_lt(Nat.add(A.AS.w3(a), 1n+A.AFs.w(rest)), A.AS.w(s)),
        Nat.is_lt(Nat.add(A.AS.w3(a), 1n+A.AFs.w(rest)), Nat.add(2n+A.AS.w3(a), A.AFs.w(rest))),
        True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(A.AS.w3(a), 1n+A.AFs.w(rest)), z),
          A.AS.w(s), Nat.add(2n+A.AS.w3(a), A.AFs.w(rest)), hws),
        am.w.swap_lt(A.AS.w3(a), A.AFs.w(rest), 1n))
      am.ok.adm(ds, s, A.AS{False{}, a, Con{A.AF{A.FK.fun{}, q, False{}, v, v}, rest}},
        Equal.sym(Bk.Term, A.AS.term(s), A.AF.plugs(rest, Bk.Term.App{q, v, a}), et),
        hw, hcan, hfs2, {==})
    case False{}:
      +hw = Equal.trans(Bool,
        Nat.is_lt(A.AFs.w(rest), A.AS.w(s)),
        Nat.is_lt(A.AFs.w(rest), 1n+A.AFs.w(rest)),
        True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(A.AFs.w(rest), z), A.AS.w(s), 1n+A.AFs.w(rest), hws),
        am.nat.lt_succ(A.AFs.w(rest)))
      am.redex.ok(ds, s, rest, q, v, a, et, hw, hrest, hcan, hv,
        am.arg.hy(El.Quan.live(q), k, El.Eval.vals(ds, a, False{}), esw, hk))

def am.ret.let.step(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +v: Bk.Term, +a: Bk.Term,
  +fits: Bool, ef: {El.Quan.fits(q, v) == fits : Bool},
  +el: {El.Quan.live(q) == True{} : Bool},
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool}) ->
  {El.Eval.step(ds, Bk.Term.Let{q, v, a}) == El.Eval.step.unlet(fits, a, v) : Maybe<Bk.Term>}:
  %Equal.sym(Bool, El.Quan.live(q), True{}, el) :
    {El.Eval.step.let(q, v, a, _, El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == El.Eval.step.unlet(fits, a, v) : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), None{}, am.ev.stops(ds, v, hv)) :
    {El.Eval.step.let(q, v, a, True{}, _, El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == El.Eval.step.unlet(fits, a, v) : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(ds, v, False{}), True{}, hv) :
    {El.Eval.step.let(q, v, a, True{}, None{}, _, El.Quan.fits(q, v)) == El.Eval.step.unlet(fits, a, v) : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Quan.fits(q, v), fits, ef) :
    {El.Eval.step.unlet(_, a, v) == El.Eval.step.unlet(fits, a, v) : Maybe<Bk.Term>}
  {==}

def am.ret.let(+ds: List<&2, Bk.Def>, +s: A.AS, +rest: List<&2, A.AF>, +q: Bk.Quan, +v: Bk.Term, +a: Bk.Term,
  fits: Bool, ef: {El.Quan.fits(q, v) == fits : Bool},
  +et: {A.AS.term(s) == A.AF.plugs(rest, Bk.Term.Let{q, v, a}) : Bk.Term},
  +el: {El.Quan.live(q) == True{} : Bool},
  +hrest: {A.AFs.ok(ds, rest) == True{} : Bool},
  +hcan: {C.Canon.is(A.AS.term(s)) == True{} : Bool},
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool}) ->
  {A.AO.ok(ds, s, A.AM.need(fits, A.AS{False{}, A.AM.copy(a, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), rest})) == True{} : Bool}:
  match fits:
    case True{}:
      am.ok.step(ds, s, A.AS{False{}, A.AM.copy(a, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), rest}, rest,
        Bk.Term.Let{q, v, a}, El.Term.inst(a, v), et, {==}, hrest, hcan, am.ret.let.step(ds, q, v, a, True{}, ef, el, hv), hrest, {==})
    case False{}:
      am.ok.stuck(ds, s, rest, Bk.Term.Let{q, v, a}, et, hrest, am.ret.let.step(ds, q, v, a, False{}, ef, el, hv), {==})

def am.ret.rwt.step(+ds: List<&2, Bk.Def>, +v: Bk.Term, +a: Bk.Term, +b: Bk.Term,
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool}) ->
  {El.Eval.step(ds, Bk.Term.Rwt{v, a, b}) == El.Eval.step.cast(v, b) : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), None{}, am.ev.stops(ds, v, hv)) :
    {El.Eval.step.rwt(v, a, b, _, El.Eval.vals(ds, v, False{})) == El.Eval.step.cast(v, b) : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(ds, v, False{}), True{}, hv) :
    {El.Eval.step.rwt(v, a, b, None{}, _) == El.Eval.step.cast(v, b) : Maybe<Bk.Term>}
  {==}

def am.ret.rwt(+ds: List<&2, Bk.Def>, +s: A.AS, +rest: List<&2, A.AF>, +v: Bk.Term, +a: Bk.Term, +b: Bk.Term,
  +et: {A.AS.term(s) == A.AF.plugs(rest, Bk.Term.Rwt{v, a, b}) : Bk.Term},
  +hrest: {A.AFs.ok(ds, rest) == True{} : Bool},
  +hcan: {C.Canon.is(A.AS.term(s)) == True{} : Bool},
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool}) ->
  {A.AO.ok(ds, s, A.AM.need(A.AM.is_rfl(v), A.AS{False{}, b, rest})) == True{} : Bool}:
  match v:
    case Bk.Term.Rfl{}:
      +hstep = am.ret.rwt.step(ds, Bk.Term.Rfl{}, a, b, hv)
      +hcf = C.term.is_eq_ok(C.Canon.term(A.AF.plugs(rest, Bk.Term.Rwt{Bk.Term.Rfl{}, a, b}), 0n),
        A.AF.plugs(rest, Bk.Term.Rwt{Bk.Term.Rfl{}, a, b}),
        Equal.trans(Bool, C.Canon.is(A.AF.plugs(rest, Bk.Term.Rwt{Bk.Term.Rfl{}, a, b})), C.Canon.is(A.AS.term(s)), True{},
          am.cong.canon_is(A.AF.plugs(rest, Bk.Term.Rwt{Bk.Term.Rfl{}, a, b}), A.AS.term(s),
            Equal.sym(Bk.Term, A.AS.term(s), A.AF.plugs(rest, Bk.Term.Rwt{Bk.Term.Rfl{}, a, b}), et)), hcan))
      +hu = am.p2.fst({C.Canon.term(Bk.Term.Rwt{Bk.Term.Rfl{}, a, b}, 0n) == Bk.Term.Rwt{Bk.Term.Rfl{}, a, b} : Bk.Term},
        {C.Canon.term(A.AF.plugs(rest, b), 0n) == A.AF.plugs(rest, C.Canon.term(b, 0n)) : Bk.Term},
        am.plugs.canon(rest, Bk.Term.Rwt{Bk.Term.Rfl{}, a, b}, b, hcf))
      +hb = Equal.cong(Bk.Term, Bk.Term, am.rwt.f, C.Canon.term(Bk.Term.Rwt{Bk.Term.Rfl{}, a, b}, 0n), Bk.Term.Rwt{Bk.Term.Rfl{}, a, b}, hu)
      am.ok.step(ds, s, A.AS{False{}, b, rest}, rest, Bk.Term.Rwt{Bk.Term.Rfl{}, a, b}, b,
        et, Equal.cong(Bk.Term, Bk.Term, z => A.AF.plugs(rest, z), b, C.Canon.term(b, 0n), Equal.sym(Bk.Term, C.Canon.term(b, 0n), b, hb)),
        hrest, hcan, hstep, hrest, {==})
    case Bk.Term.Var{z0}:
      am.ok.stuck(ds, s, rest, Bk.Term.Rwt{Bk.Term.Var{z0}, a, b}, et, hrest, am.ret.rwt.step(ds, Bk.Term.Var{z0}, a, b, hv), {==})
    case Bk.Term.Ref{z0}:
      am.ok.stuck(ds, s, rest, Bk.Term.Rwt{Bk.Term.Ref{z0}, a, b}, et, hrest, am.ret.rwt.step(ds, Bk.Term.Ref{z0}, a, b, hv), {==})
    case Bk.Term.Ann{z0, z1}:
      am.ok.stuck(ds, s, rest, Bk.Term.Rwt{Bk.Term.Ann{z0, z1}, a, b}, et, hrest, am.ret.rwt.step(ds, Bk.Term.Ann{z0, z1}, a, b, hv), {==})
    case Bk.Term.Let{z0, z1, z2}:
      am.ok.stuck(ds, s, rest, Bk.Term.Rwt{Bk.Term.Let{z0, z1, z2}, a, b}, et, hrest, am.ret.rwt.step(ds, Bk.Term.Let{z0, z1, z2}, a, b, hv), {==})
    case Bk.Term.Typ{z0}:
      am.ok.stuck(ds, s, rest, Bk.Term.Rwt{Bk.Term.Typ{z0}, a, b}, et, hrest, am.ret.rwt.step(ds, Bk.Term.Typ{z0}, a, b, hv), {==})
    case Bk.Term.Min{z0, z1}:
      am.ok.stuck(ds, s, rest, Bk.Term.Rwt{Bk.Term.Min{z0, z1}, a, b}, et, hrest, am.ret.rwt.step(ds, Bk.Term.Min{z0, z1}, a, b, hv), {==})
    case Bk.Term.All{z0, z1, z2}:
      am.ok.stuck(ds, s, rest, Bk.Term.Rwt{Bk.Term.All{z0, z1, z2}, a, b}, et, hrest, am.ret.rwt.step(ds, Bk.Term.All{z0, z1, z2}, a, b, hv), {==})
    case Bk.Term.Lam{z0, z1}:
      am.ok.stuck(ds, s, rest, Bk.Term.Rwt{Bk.Term.Lam{z0, z1}, a, b}, et, hrest, am.ret.rwt.step(ds, Bk.Term.Lam{z0, z1}, a, b, hv), {==})
    case Bk.Term.App{z0, z1, z2}:
      am.ok.stuck(ds, s, rest, Bk.Term.Rwt{Bk.Term.App{z0, z1, z2}, a, b}, et, hrest, am.ret.rwt.step(ds, Bk.Term.App{z0, z1, z2}, a, b, hv), {==})
    case Bk.Term.Sig{z0, z1, z2}:
      am.ok.stuck(ds, s, rest, Bk.Term.Rwt{Bk.Term.Sig{z0, z1, z2}, a, b}, et, hrest, am.ret.rwt.step(ds, Bk.Term.Sig{z0, z1, z2}, a, b, hv), {==})
    case Bk.Term.Tup{z0, z1, z2}:
      am.ok.stuck(ds, s, rest, Bk.Term.Rwt{Bk.Term.Tup{z0, z1, z2}, a, b}, et, hrest, am.ret.rwt.step(ds, Bk.Term.Tup{z0, z1, z2}, a, b, hv), {==})
    case Bk.Term.Prj{z0}:
      am.ok.stuck(ds, s, rest, Bk.Term.Rwt{Bk.Term.Prj{z0}, a, b}, et, hrest, am.ret.rwt.step(ds, Bk.Term.Prj{z0}, a, b, hv), {==})
    case Bk.Term.Enu{z0}:
      am.ok.stuck(ds, s, rest, Bk.Term.Rwt{Bk.Term.Enu{z0}, a, b}, et, hrest, am.ret.rwt.step(ds, Bk.Term.Enu{z0}, a, b, hv), {==})
    case Bk.Term.Lab{z0}:
      am.ok.stuck(ds, s, rest, Bk.Term.Rwt{Bk.Term.Lab{z0}, a, b}, et, hrest, am.ret.rwt.step(ds, Bk.Term.Lab{z0}, a, b, hv), {==})
    case Bk.Term.Mat{z0, z1, z2}:
      am.ok.stuck(ds, s, rest, Bk.Term.Rwt{Bk.Term.Mat{z0, z1, z2}, a, b}, et, hrest, am.ret.rwt.step(ds, Bk.Term.Mat{z0, z1, z2}, a, b, hv), {==})
    case Bk.Term.Efq{}:
      am.ok.stuck(ds, s, rest, Bk.Term.Rwt{Bk.Term.Efq{}, a, b}, et, hrest, am.ret.rwt.step(ds, Bk.Term.Efq{}, a, b, hv), {==})
    case Bk.Term.Eql{z0, z1, z2}:
      am.ok.stuck(ds, s, rest, Bk.Term.Rwt{Bk.Term.Eql{z0, z1, z2}, a, b}, et, hrest, am.ret.rwt.step(ds, Bk.Term.Eql{z0, z1, z2}, a, b, hv), {==})
    case Bk.Term.Rwt{z0, z1, z2}:
      am.ok.stuck(ds, s, rest, Bk.Term.Rwt{Bk.Term.Rwt{z0, z1, z2}, a, b}, et, hrest, am.ret.rwt.step(ds, Bk.Term.Rwt{z0, z1, z2}, a, b, hv), {==})

def am.opt.val(r: Maybe<Bk.Term>) -> Bk.Term:
  match r:
    case Some{t}:
      t
    case None{}:
      Bk.Term.Efq{}

def am.opt.some_eq(+a: Bk.Term, +b: Bk.Term, e: {Some{a} == Some{b} : Maybe<Bk.Term>}) -> {a == b : Bk.Term}:
  Equal.cong(Maybe<Bk.Term>, Bk.Term, am.opt.val, Some{a}, Some{b}, e)

def am.meet.of.canon(i: Maybe<Bk.Quan>, j: Maybe<Bk.Quan>, +u: Bk.Term,
  h: {El.Eval.meet.of(i, j) == Some{u} : Maybe<Bk.Term>}) ->
  {C.Canon.term(u, 0n) == u : Bk.Term}:
  match i j:
    case Some{p} Some{q}:
      +eu = am.opt.some_eq(Bk.Term.Lab{El.Quan.name(El.Quan.min(p, q))}, u, h)
      %eu : {C.Canon.term(_, 0n) == _ : Bk.Term}
      {==}
    case None{} _:
      Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
    case Some{_} None{}:
      Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))

def am.meet.canon(a: Bk.Term, b: Bk.Term, +u: Bk.Term,
  h: {El.Eval.meet(a, b) == Some{u} : Maybe<Bk.Term>}) ->
  {C.Canon.term(u, 0n) == u : Bk.Term}:
  match a:
    case Bk.Term.Lab{i}:
      match b:
        case Bk.Term.Lab{j}:
          am.meet.of.canon(El.Quan.read(i), El.Quan.read(j), u, h)
        case Bk.Term.Var{_}:
          Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
        case Bk.Term.Ref{_}:
          Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
        case Bk.Term.Ann{_, _}:
          Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
        case Bk.Term.Let{_, _, _}:
          Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
        case Bk.Term.Typ{_}:
          Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
        case Bk.Term.Min{_, _}:
          Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
        case Bk.Term.All{_, _, _}:
          Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
        case Bk.Term.Lam{_, _}:
          Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
        case Bk.Term.App{_, _, _}:
          Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
        case Bk.Term.Sig{_, _, _}:
          Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
        case Bk.Term.Tup{_, _, _}:
          Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
        case Bk.Term.Prj{_}:
          Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
        case Bk.Term.Enu{_}:
          Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
        case Bk.Term.Mat{_, _, _}:
          Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
        case Bk.Term.Efq{}:
          Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
        case Bk.Term.Eql{_, _, _}:
          Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
        case Bk.Term.Rfl{}:
          Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
        case Bk.Term.Rwt{_, _, _}:
          Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
    case Bk.Term.Var{_}:
      Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
    case Bk.Term.Ref{_}:
      Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
    case Bk.Term.Ann{_, _}:
      Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
    case Bk.Term.Let{_, _, _}:
      Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
    case Bk.Term.Typ{_}:
      Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
    case Bk.Term.Min{_, _}:
      Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
    case Bk.Term.All{_, _, _}:
      Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
    case Bk.Term.Lam{_, _}:
      Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
    case Bk.Term.App{_, _, _}:
      Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
    case Bk.Term.Sig{_, _, _}:
      Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
    case Bk.Term.Tup{_, _, _}:
      Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
    case Bk.Term.Prj{_}:
      Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
    case Bk.Term.Enu{_}:
      Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
    case Bk.Term.Mat{_, _, _}:
      Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
    case Bk.Term.Efq{}:
      Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
    case Bk.Term.Eql{_, _, _}:
      Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
    case Bk.Term.Rfl{}:
      Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))
    case Bk.Term.Rwt{_, _, _}:
      Empty.absurd({C.Canon.term(u, 0n) == u : Bk.Term}, am.sm.ne(u, Equal.sym(Maybe<Bk.Term>, None{}, Some{u}, h)))

def am.ret.mina.step(+ds: List<&2, Bk.Def>, +a: Bk.Term, +v: Bk.Term,
  +ha: {El.Eval.vals(ds, a, False{}) == True{} : Bool},
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool}) ->
  {El.Eval.step(ds, Bk.Term.Min{a, v}) == El.Eval.meet(a, v) : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, am.ev.stops(ds, a, ha)) :
    {El.Eval.step.min(a, v, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Eval.meet(a, v)) == El.Eval.meet(a, v) : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, ha) :
    {El.Eval.step.min(a, v, None{}, _, El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Eval.meet(a, v)) == El.Eval.meet(a, v) : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), None{}, am.ev.stops(ds, v, hv)) :
    {El.Eval.step.min(a, v, None{}, True{}, _, El.Eval.vals(ds, v, False{}), El.Eval.meet(a, v)) == El.Eval.meet(a, v) : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(ds, v, False{}), True{}, hv) :
    {El.Eval.step.min(a, v, None{}, True{}, None{}, _, El.Eval.meet(a, v)) == El.Eval.meet(a, v) : Maybe<Bk.Term>}
  {==}

def am.ret.mina(+ds: List<&2, Bk.Def>, +s: A.AS, +rest: List<&2, A.AF>, +a: Bk.Term, +v: Bk.Term,
  m: Maybe<Bk.Term>, +em: {El.Eval.meet(a, v) == m : Maybe<Bk.Term>},
  +et: {A.AS.term(s) == A.AF.plugs(rest, Bk.Term.Min{a, v}) : Bk.Term},
  +hrest: {A.AFs.ok(ds, rest) == True{} : Bool},
  +hcan: {C.Canon.is(A.AS.term(s)) == True{} : Bool},
  +ha: {El.Eval.vals(ds, a, False{}) == True{} : Bool},
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool}) ->
  {A.AO.ok(ds, s, A.AM.meet(m, rest)) == True{} : Bool}:
  match m:
    case Some{+u}:
      +hstep = Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.Min{a, v}), El.Eval.meet(a, v), Some{u},
        am.ret.mina.step(ds, a, v, ha, hv), em)
      +hu = am.meet.canon(a, v, u, em)
      am.ok.step(ds, s, A.AS{False{}, u, rest}, rest, Bk.Term.Min{a, v}, u,
        et, Equal.cong(Bk.Term, Bk.Term, z => A.AF.plugs(rest, z), u, C.Canon.term(u, 0n), Equal.sym(Bk.Term, C.Canon.term(u, 0n), u, hu)),
        hrest, hcan, hstep, hrest, {==})
    case None{}:
      +hstep = Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.Min{a, v}), El.Eval.meet(a, v), None{},
        am.ret.mina.step(ds, a, v, ha, hv), em)
      am.ok.stuck(ds, s, rest, Bk.Term.Min{a, v}, et, hrest, hstep, {==})

def am.ret.ok(+ds: List<&2, Bk.Def>, +v: Bk.Term, fr: A.AF, +rest: List<&2, A.AF>,
  +hfr: {A.AF.ok(ds, fr) == True{} : Bool},
  +hrest: {A.AFs.ok(ds, rest) == True{} : Bool},
  +hcan: {C.Canon.is(A.AF.plugs(rest, A.AF.plug(fr, v))) == True{} : Bool},
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool}) ->
  {A.AO.ok(ds, A.AS{True{}, v, Con{fr, rest}}, A.AM.ret(ds, v, fr, rest)) == True{} : Bool}:
  match fr:
    case A.AF{+kind, +q, +k, +a, +b}:
      match kind:
        case A.FK.arg{}:
          am.arg.ok(ds, A.AS{True{}, v, Con{A.AF{A.FK.arg{}, q, k, a, b}, rest}}, rest,
            El.Quan.live(q) && Bool.not(k), q, k, v, a, {==}, {==}, {==}, hfr, hrest, hcan, hv)
        case A.FK.val{}:
          am.arg.ok(ds, A.AS{True{}, v, Con{A.AF{A.FK.val{}, q, k, a, b}, rest}}, rest,
            El.Quan.live(q) && Bool.not(k), q, k, v, a, {==}, {==}, {==}, hfr, hrest, hcan, hv)
        case A.FK.fun{}:
          +el = am.and.l(El.Quan.live(q), El.Eval.vals(ds, a, False{}), hfr)
          +ha = am.and.r(El.Quan.live(q), El.Eval.vals(ds, a, False{}), hfr)
          am.redex.ok(ds, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, a, b}, rest}}, rest, q, a, v,
            {==}, am.nat.lt_succ(A.AFs.w(rest)), hrest, hcan, ha, am.or.r(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, v, False{}), hv))
        case A.FK.let{}:
          am.ret.let(ds, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, a, b}, rest}}, rest, q, v, a,
            El.Quan.fits(q, v), {==}, {==}, hfr, hrest, hcan, hv)
        case A.FK.tupb{}:
          +hfs2 = am.and.i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, v, False{}), A.AFs.ok(ds, rest),
            am.or.r(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, v, False{}), hv), hrest)
          am.ok.adm(ds, A.AS{True{}, v, Con{A.AF{A.FK.tupb{}, q, k, a, b}, rest}},
            A.AS{False{}, a, Con{A.AF{A.FK.tupa{}, q, False{}, v, v}, rest}},
            {==}, am.w.swap_lt(A.AS.w3(a), A.AFs.w(rest), 1n), hcan, hfs2, {==})
        case A.FK.tupa{}:
          am.ok.adm(ds, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, rest}},
            A.AS{True{}, Bk.Term.Tup{q, a, v}, rest},
            {==}, am.nat.lt_succ(A.AFs.w(rest)), hcan, hrest,
            am.and.i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, v, False{}), hfr, hv))
        case A.FK.rwt{}:
          am.ret.rwt(ds, A.AS{True{}, v, Con{A.AF{A.FK.rwt{}, q, k, a, b}, rest}}, rest, v, a, b, {==}, hrest, hcan, hv)
        case A.FK.minb{}:
          +hfs2 = am.and.i(El.Eval.vals(ds, v, False{}), A.AFs.ok(ds, rest), hv, hrest)
          am.ok.adm(ds, A.AS{True{}, v, Con{A.AF{A.FK.minb{}, q, k, a, b}, rest}},
            A.AS{False{}, a, Con{A.AF{A.FK.mina{}, Bk.Quan.Q0{}, False{}, v, v}, rest}},
            {==}, am.w.swap_lt(A.AS.w3(a), A.AFs.w(rest), 0n), hcan, hfs2, {==})
        case A.FK.mina{}:
          am.ret.mina(ds, A.AS{True{}, v, Con{A.AF{A.FK.mina{}, q, k, a, b}, rest}}, rest, a, v,
            El.Eval.meet(a, v), {==}, {==}, hrest, hcan, hfr, hv)

def am.back.ok(+ds: List<&2, Bk.Def>, +t: Bk.Term, fs: List<&2, A.AF>,
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  +hcan: {C.Canon.is(A.AF.plugs(fs, t)) == True{} : Bool},
  +hv: {El.Eval.vals(ds, t, False{}) == True{} : Bool}) ->
  {A.AO.ok(ds, A.AS{True{}, t, fs}, A.AM.back(ds, t, fs)) == True{} : Bool}:
  match fs:
    case Nil{}:
      am.out.ok(ds, t, Pg.Program.unbytes(t), {==}, hv)
    case Con{+fr, +rest}:
      +hfr = am.and.l(A.AF.ok(ds, fr), A.AFs.ok(ds, rest), hfs)
      +hrest = am.and.r(A.AF.ok(ds, fr), A.AFs.ok(ds, rest), hfs)
      am.ret.ok(ds, t, fr, rest, hfr, hrest, hcan, hv)

def am.split2(a: Bool, -b: Bool, -R: Type, h: {Bool.and(a, b) == True{} : Bool},
  k: @+ha: {a == True{} : Bool} -> @+hb: {b == True{} : Bool} -> R) -> R:
  match a:
    case True{}:
      k({==}, h)
    case False{}:
      am.ff(R, h)

# Law 1: am.ok
# ------------

def A.am.ok(ds, vb, s, ok):
  match s:
    case A.AS{ret, +t, +fs}:
      match ret:
        case False{}:
          am.split2(A.AS.ok0(ds, A.AS{False{}, t, fs}), Bool.not(vb) || El.Eval.vals(ds, t, False{}),
            {A.AO.ok(ds, A.AS{False{}, t, fs}, A.AM.move(ds, vb, A.AS{False{}, t, fs})) == True{} : Bool}, ok,
            hok0 => hvb =>
              +h0 = am.and.l(A.AFs.ok(ds, fs) && True{}, C.Canon.is(A.AF.plugs(fs, t)), hok0)
              +hcan = am.and.r(A.AFs.ok(ds, fs) && True{}, C.Canon.is(A.AF.plugs(fs, t)), hok0)
              +hfs = am.and.l(A.AFs.ok(ds, fs), True{}, h0)
              am.eval.ok(ds, vb || A.AM.former(t), vb, t, fs, {==}, hfs, hcan, hvb))
        case True{}:
          am.split2(A.AS.ok0(ds, A.AS{True{}, t, fs}), Bool.not(vb) || El.Eval.vals(ds, t, False{}),
            {A.AO.ok(ds, A.AS{True{}, t, fs}, A.AM.move(ds, vb, A.AS{True{}, t, fs})) == True{} : Bool}, ok,
            hok0 => hvb =>
              +h0 = am.and.l(A.AFs.ok(ds, fs) && El.Eval.vals(ds, t, False{}), C.Canon.is(A.AF.plugs(fs, t)), hok0)
              +hcan = am.and.r(A.AFs.ok(ds, fs) && El.Eval.vals(ds, t, False{}), C.Canon.is(A.AF.plugs(fs, t)), hok0)
              +hfs = am.and.l(A.AFs.ok(ds, fs), El.Eval.vals(ds, t, False{}), h0)
              +hv = am.and.r(A.AFs.ok(ds, fs), El.Eval.vals(ds, t, False{}), h0)
              am.back.ok(ds, t, fs, hfs, hcan, hv))

# Law 3: am.ok_val
# ----------------

def am.ok_val.lt_succ_r(a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+ap 0n:
      am.ff({Nat.is_lt(1n+ap, 1n) == True{} : Bool}, h)
    case 1n+ap 1n+bp:
      am.ok_val.lt_succ_r(ap, bp, h)

def am.ok_val.lt_add_l(a: Nat, +b: Nat, +c: Nat, h: {Nat.is_lt(Nat.add(a, b), c) == True{} : Bool}) ->
  {Nat.is_lt(b, c) == True{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+ap:
      match c:
        case 0n:
          am.ff({Nat.is_lt(b, 0n) == True{} : Bool}, h)
        case 1n+cp:
          am.ok_val.lt_succ_r(b, cp, am.ok_val.lt_add_l(ap, b, cp, h))

def am.ok_val.mv(adm: Bool, +ds: List<&2, Bk.Def>, +s: A.AS, +v: Bk.Term, +fs: List<&2, A.AF>,
  ea: {A.AO.adm(s, A.AS{False{}, v, fs}) == adm : Bool},
  hmv: {Bool.or(adm, C.Tm.is(C.CStep(ds, A.AS.term(s)), A.AF.plugs(fs, v))) == True{} : Bool}) ->
  {Bool.or(A.AO.adm(s, A.AS{True{}, v, fs}), C.Tm.is(C.CStep(ds, A.AS.term(s)), A.AF.plugs(fs, v))) == True{} : Bool}:
  match adm:
    case True{}:
      am.split2(C.Term.is_eq(A.AF.plugs(fs, v), A.AS.term(s)),
        Nat.is_lt(Nat.add(A.AS.w3(v), A.AFs.w(fs)), A.AS.w(s)),
        {Bool.or(A.AO.adm(s, A.AS{True{}, v, fs}), C.Tm.is(C.CStep(ds, A.AS.term(s)), A.AF.plugs(fs, v))) == True{} : Bool},
        ea,
        heq => hlt =>
          +hlt1 = am.ok_val.lt_add_l(A.AS.w3(v), A.AFs.w(fs), A.AS.w(s), hlt)
          +hadm1 = am.and.i(C.Term.is_eq(A.AF.plugs(fs, v), A.AS.term(s)), Nat.is_lt(A.AFs.w(fs), A.AS.w(s)), heq, hlt1)
          am.or.l(A.AO.adm(s, A.AS{True{}, v, fs}), C.Tm.is(C.CStep(ds, A.AS.term(s)), A.AF.plugs(fs, v)), hadm1))
    case False{}:
      am.or.r(A.AO.adm(s, A.AS{True{}, v, fs}), C.Tm.is(C.CStep(ds, A.AS.term(s)), A.AF.plugs(fs, v)), hmv)

def A.am.ok_val(ds, s, v, fs, ok, hv):
  am.split2(A.AS.ok0(ds, A.AS{False{}, v, fs}),
    A.AO.adm(s, A.AS{False{}, v, fs}) || C.Tm.is(C.CStep(ds, A.AS.term(s)), A.AF.plugs(fs, v)),
    {A.AO.ok(ds, s, A.AO.next{A.AS{True{}, v, fs}}) == True{} : Bool}, ok,
    hok0 => hmv =>
      +h0 = am.and.l(A.AFs.ok(ds, fs) && True{}, C.Canon.is(A.AF.plugs(fs, v)), hok0)
      +hcan = am.and.r(A.AFs.ok(ds, fs) && True{}, C.Canon.is(A.AF.plugs(fs, v)), hok0)
      +hfs = am.and.l(A.AFs.ok(ds, fs), True{}, h0)
      +hok1 = am.and.i(A.AFs.ok(ds, fs) && El.Eval.vals(ds, v, False{}), C.Canon.is(A.AF.plugs(fs, v)),
        am.and.i(A.AFs.ok(ds, fs), El.Eval.vals(ds, v, False{}), hfs, hv), hcan)
      +hmv1 = am.ok_val.mv(A.AO.adm(s, A.AS{False{}, v, fs}), ds, s, v, fs, {==}, hmv)
      am.and.i(A.AS.ok0(ds, A.AS{True{}, v, fs}),
        A.AO.adm(s, A.AS{True{}, v, fs}) || C.Tm.is(C.CStep(ds, A.AS.term(s)), A.AF.plugs(fs, v)), hok1, hmv1))

# Law 4: am.ok_to_multi
# ---------------------

def A.am.ok_to_multi(ds, s, o, ok):
  match o:
    case A.AO.next{+s2}:
      (0n, ok)
    case A.AO.halt{+k, +out}:
      (0n, ok)
