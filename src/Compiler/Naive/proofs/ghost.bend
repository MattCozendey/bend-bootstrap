# Naive: ghosts
# =============
#
# A ghost is a value of the machine with what it means: val is the value, and
# tm the term. An environment list and a list of arguments are ghosts too: te
# gives the terms of the first, and xa the arguments of the second.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./pick.bend as P
import ./nodes.bend as N
import ./nodes4.bend as L
import ./walk.bend as W

type G is Data:
  G.lab{k: List<&2, Word(8n)>}
  G.rfl{}
  # a type
  G.opq{t: Bk.Term}
  G.tup{q: Bk.Quan, a: G, b: G}
  # a variable that has no binder
  G.bad{i: Nat}
  # the def k, of the body v, which is a function
  G.ref{k: List<&2, Word(8n)>, v: Bk.Term}
  # the node u with the environment es
  G.fun{u: Bk.Term, es: G}
  # the def k on the arguments xs, the last one first: its walk waits at u, with
  # the variables e
  G.par{k: List<&2, Word(8n)>, v: Bk.Term, xs: G, u: Bk.Term, e: List<&2, Bk.Term>}
  # the term u, which has to run
  G.thk{u: Bk.Term, es: G}
  G.nil{}
  # an environment; t: the variable is tainted
  G.con{t: Bool, a: G, b: G}
  # arguments
  G.arg{q: Bk.Quan, a: G, b: G}

# Terms
# -----

type TR is Data:
  TR.tm{t: Bk.Term}
  TR.env{ts: List<&2, Bk.Term>}
  TR.args{xs: List<&2, El.Arg>}

def TR.t(r: TR) -> Bk.Term:
  match r:
    case TR.tm{t}:
      t
    case _:
      Bk.Term.Efq{}

def TR.e(r: TR) -> List<&2, Bk.Term>:
  match r:
    case TR.env{ts}:
      ts
    case _:
      Nil{}

def TR.x(r: TR) -> List<&2, El.Arg>:
  match r:
    case TR.args{xs}:
      xs
    case _:
      Nil{}

# the def k on the arguments xs, the last one first
def rt(xs: List<&2, El.Arg>, k: List<&2, Word(8n)>) -> Bk.Term:
  match xs:
    case Nil{}:
      Bk.Term.Ref{k}
    case Con{El.Arg{q, x}, rest}:
      Bk.Term.App{q, rt(rest, k), x}

def tr(g: G) -> TR:
  match g:
    case G.lab{k}:
      TR.tm{Bk.Term.Lab{k}}
    case G.rfl{}:
      TR.tm{Bk.Term.Rfl{}}
    case G.opq{t}:
      TR.tm{t}
    case G.tup{q, a, b}:
      TR.tm{Bk.Term.Tup{q, TR.t(tr(a)), TR.t(tr(b))}}
    case G.bad{i}:
      TR.tm{Bk.Term.Var{i}}
    case G.ref{k, _}:
      TR.tm{Bk.Term.Ref{k}}
    case G.fun{u, es}:
      TR.tm{El.Term.subst(u, TR.e(tr(es)), 0n)}
    case G.par{k, _, xs, _, _}:
      TR.tm{rt(TR.x(tr(xs)), k)}
    case G.thk{u, es}:
      TR.tm{El.Term.subst(u, TR.e(tr(es)), 0n)}
    case G.nil{}:
      TR.env{Nil{}}
    case G.con{_, a, b}:
      TR.env{Con{TR.t(tr(a)), TR.e(tr(b))}}
    case G.arg{q, a, b}:
      TR.args{Con{El.Arg{q, TR.t(tr(a))}, TR.x(tr(b))}}

def tm(g: G) -> Bk.Term:
  TR.t(tr(g))

def te(g: G) -> List<&2, Bk.Term>:
  TR.e(tr(g))

def xa(g: G) -> List<&2, El.Arg>:
  TR.x(tr(g))

# Values
# ------

# the variables that are tainted
def tns(g: G) -> List<&2, Bool>:
  match g:
    case G.con{t, _, b}:
      Con{t, tns(b)}
    case _:
      Nil{}

# the code of the function that the def k of the body v is
def dcode(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, v: Bk.Term) -> Cd.Code:
  Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.loc{0n}, Cd.Atom.loc{0n}], Nv.Out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, L.arg0()))}

# The value of a list of arguments, which no code sees, has them in their order
def un(xs: G, v: Cd.Val) -> Cd.Val:
  match xs v:
    case G.arg{_, _, _} Cd.Val.fun{_, _, l}:
      l
    case _ _:
      Cd.Val.nil{}

def val(+sg: Nm.Trie<Nv.Sig>, g: G) -> Cd.Val:
  match g:
    case G.lab{k}:
      Cd.Val.lab{k}
    case G.rfl{}:
      Cd.Val.rfl{}
    case G.opq{_}:
      Cd.Val.opq{}
    case G.tup{q, a, b}:
      Cd.Val.tup{q, val(sg, a), val(sg, b)}
    case G.bad{_}:
      Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}
    case G.ref{+k, +v}:
      Cd.Val.pap{k, Nv.Term.is_dead_fun(v), Cd.Val.nil{}}
    case G.fun{+u, +es}:
      L.clov(Nv.Term.is_dead_fun(u), Nv.Term.out(sg, u, tns(es), None{}, None{}, L.arg0()), val(sg, es))
    case G.par{k, _, +xs, u, _}:
      Cd.Val.pap{k, Nv.Term.is_dead_fun(u), un(xs, val(sg, xs))}
    case G.thk{+u, +es}:
      +o = Nv.Term.out(sg, u, tns(es), None{}, None{}, Nil{})
      Cd.Val.exp{Nv.Out.code(o), P.en1(P.pick(N.ms(o), val(sg, es)))}
    case G.nil{}:
      Cd.Val.nil{}
    case G.con{_, a, b}:
      Cd.Val.con{val(sg, a), val(sg, b)}
    case G.arg{q, a, +b}:
      Cd.Val.fun{False{}, Cd.Code.stuck{}, Cd.Val.append(un(b, val(sg, b)), N.ar(Cd.Quan.is_dead(q), val(sg, a), Cd.Val.nil{}))}

# the list of the arguments xs, the last one first, in their order
def vl(+sg: Nm.Trie<Nv.Sig>, +xs: G) -> Cd.Val:
  un(xs, val(sg, xs))

# Invariants
# ----------

def Imp(b: Bool, A: Data) -> Data:
  match b:
    case True{}:
      A
    case False{}:
      {True{} == True{} : Bool}

def Tt() -> Data:
  {True{} == True{} : Bool}

# g is a value of Eval; a list, which stands for Efq{}, is one too
def full(g: G) -> Bool:
  match g:
    case G.tup{q, a, b}:
      Bool.or(Cd.Quan.is_dead(q), full(a)) && full(b)
    case G.bad{_}:
      False{}
    case G.thk{_, _}:
      False{}
    case _:
      True{}

# a type
def is_ty(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Typ{_}:
      True{}
    case Bk.Term.All{_, _, _}:
      True{}
    case Bk.Term.Sig{_, _, _}:
      True{}
    case Bk.Term.Enu{_}:
      True{}
    case Bk.Term.Eql{_, _, _}:
      True{}
    case _:
      False{}

# a term that has to run
def runs(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.App{_, _, _}:
      True{}
    case Bk.Term.Ref{_}:
      True{}
    case Bk.Term.Ann{_, _}:
      True{}
    case Bk.Term.Let{_, _, _}:
      True{}
    case Bk.Term.Min{_, _}:
      True{}
    case Bk.Term.Rwt{_, _, _}:
      True{}
    case _:
      False{}

def bod(m: Maybe<Bk.Def>) -> Maybe<Bk.Term>:
  match m:
    case Some{Bk.Def{_, _, v, _}}:
      Some{v}
    case None{}:
      None{}

def rapp(xs: List<&2, El.Arg>, ys: List<&2, El.Arg>) -> List<&2, El.Arg>:
  match xs:
    case Nil{}:
      ys
    case Con{x, rest}:
      rapp(rest, Con{x, ys})

type Md is Data:
  Md.val{}
  Md.env{}
  Md.args{}

# g is a good value, a good environment, or a good list of arguments. A list is
# no value
def wfm(g: G, m: Md, -ds: List<&2, Bk.Def>) -> Data:
  match g m:
    case G.opq{t} Md.val{}:
      {is_ty(t) == True{} : Bool}
    case G.tup{_, a, b} Md.val{}:
      K.P2(wfm(a, Md.val{}, ds), wfm(b, Md.val{}, ds))
    case G.ref{+k, +v} Md.val{}:
      K.P2({bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, {Nv.Term.is_fun(v) == True{} : Bool})
    case G.fun{u, es} Md.val{}:
      K.P2({El.Term.takes(u) == True{} : Bool}, wfm(es, Md.env{}, ds))
    case G.par{+k, +v, +xs, +u, +e} Md.val{}:
      K.P2(K.P2({bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, {Nv.Term.is_fun(v) == True{} : Bool}), K.P2({El.Term.takes(u) == True{} : Bool},
        K.P2({W.WP(v, Nil{}, rapp(xa(xs), Nil{})) == W.WR.waits{u, e} : W.WR}, wfm(xs, Md.args{}, ds))))
    case G.thk{u, es} Md.val{}:
      K.P2({runs(u) == True{} : Bool}, wfm(es, Md.env{}, ds))
    case G.con{t, +a, b} Md.env{}:
      K.P2({Bool.or(t, full(a)) == True{} : Bool}, K.P2(wfm(a, Md.val{}, ds), wfm(b, Md.env{}, ds)))
    case G.arg{q, +a, b} Md.args{}:
      K.P2({Bool.or(Cd.Quan.is_dead(q), full(a)) == True{} : Bool}, K.P2(wfm(a, Md.val{}, ds), wfm(b, Md.args{}, ds)))
    case G.nil{} Md.val{}:
      Empty
    case G.con{_, _, _} Md.val{}:
      Empty
    case G.arg{_, _, _} Md.val{}:
      Empty
    case _ _:
      Tt()

def wf(g: G, -ds: List<&2, Bk.Def>) -> Data:
  wfm(g, Md.val{}, ds)

def we(es: G, -ds: List<&2, Bk.Def>) -> Data:
  wfm(es, Md.env{}, ds)

def wa(xs: G, -ds: List<&2, Bk.Def>) -> Data:
  wfm(xs, Md.args{}, ds)

# Variables
# ---------

# the value of the variable i
def ng(es: G, i: Nat) -> G:
  match es i:
    case G.con{_, a, _} 0n:
      a
    case G.con{_, _, b} 1n+p:
      ng(b, p)
    case _ j:
      G.bad{j}

def ng.tm(es: G, i: Nat) -> {tm(ng(es, i)) == El.Env.sub(te(es), i) : Bk.Term}:
  match es:
    case G.con{+t, +a, +b}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          ng.tm(b, p)
    case G.lab{_}:
      {==}
    case G.rfl{}:
      {==}
    case G.opq{_}:
      {==}
    case G.tup{_, _, _}:
      {==}
    case G.bad{_}:
      {==}
    case G.ref{_, _}:
      {==}
    case G.fun{_, _}:
      {==}
    case G.par{_, _, _, _, _}:
      {==}
    case G.thk{_, _}:
      {==}
    case G.nil{}:
      {==}
    case G.arg{_, _, _}:
      {==}

def nthv.nil(i: Nat) -> {Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}} == P.nthv(i, Cd.Val.nil{}) : Cd.Val}:
  match i:
    case 0n:
      {==}
    case 1n+p:
      nthv.nil(p)

def ng.val(es: G, i: Nat, +sg: Nm.Trie<Nv.Sig>) -> {val(sg, ng(es, i)) == P.nthv(i, val(sg, es)) : Cd.Val}:
  match es:
    case G.con{+t, +a, +b}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          ng.val(b, p, sg)
    case G.lab{_}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          nthv.nil(p)
    case G.rfl{}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          nthv.nil(p)
    case G.opq{_}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          nthv.nil(p)
    case G.tup{_, _, _}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          nthv.nil(p)
    case G.bad{_}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          nthv.nil(p)
    case G.ref{_, _}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          nthv.nil(p)
    case G.fun{_, _}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          nthv.nil(p)
    case G.par{_, _, _, _, _}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          nthv.nil(p)
    case G.thk{_, _}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          nthv.nil(p)
    case G.nil{}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          nthv.nil(p)
    case G.arg{_, _, _}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          nthv.nil(p)

def ng.wf(es: G, i: Nat, -ds: List<&2, Bk.Def>, h: we(es, ds)) -> wf(ng(es, i), ds):
  match es:
    case G.con{+t, +a, +b}:
      match i:
        case 0n:
          (_, ha, _) = h
          ha
        case 1n+p:
          (_, _, hb) = h
          ng.wf(b, p, ds, hb)
    case G.lab{_}:
      {==}
    case G.rfl{}:
      {==}
    case G.opq{_}:
      {==}
    case G.tup{_, _, _}:
      {==}
    case G.bad{_}:
      {==}
    case G.ref{_, _}:
      {==}
    case G.fun{_, _}:
      {==}
    case G.par{_, _, _, _, _}:
      {==}
    case G.thk{_, _}:
      {==}
    case G.nil{}:
      {==}
    case G.arg{_, _, _}:
      {==}

def mb.is(m: Maybe<&2, Bool>) -> Type:
  match m:
    case Some{_}:
      Unit
    case None{}:
      Empty

def mb.no(-X: Type, -b: Bool, e: {None{} == Some{b} : Maybe<&2, Bool>}) -> X:
  Empty.absurd(X, (%Equal.sym(Maybe<&2, Bool>, None{}, Some{b}, e) : mb.is(_); Unit{} : Empty))

def mb.no2(-X: Type, -b: Bool, e: {Some{b} == None{} : Maybe<&2, Bool>}) -> X:
  Empty.absurd(X, (%e : mb.is(_); Unit{} : Empty))

def mb.get(m: Maybe<&2, Bool>) -> Bool:
  match m:
    case Some{b}:
      b
    case None{}:
      True{}

# a variable that is not tainted holds a value of Eval
def ng.full(es: G, i: Nat, -ds: List<&2, Bk.Def>, h: we(es, ds), e: {List.get(&2, Bool, tns(es), i) == Some{False{}} : Maybe<&2, Bool>}) -> {full(ng(es, i)) == True{} : Bool}:
  match es:
    case G.con{+t, +a, +b}:
      match i:
        case 0n:
          (hf, _, _) = h
          (%Equal.cong(Maybe<&2, Bool>, Bool, m => mb.get(m), Some{t}, Some{False{}}, e) : {Bool.or(_, full(a)) == True{} : Bool};
            hf : {Bool.or(False{}, full(a)) == True{} : Bool})
        case 1n+p:
          (_, _, hb) = h
          ng.full(b, p, ds, hb, e)
    case G.lab{+k}:
      mb.no({full(ng(G.lab{k}, i)) == True{} : Bool}, False{}, e)
    case G.rfl{}:
      mb.no({full(ng(G.rfl{}, i)) == True{} : Bool}, False{}, e)
    case G.opq{+t}:
      mb.no({full(ng(G.opq{t}, i)) == True{} : Bool}, False{}, e)
    case G.tup{+q, +a, +b}:
      mb.no({full(ng(G.tup{q, a, b}, i)) == True{} : Bool}, False{}, e)
    case G.bad{+i}:
      mb.no({full(ng(G.bad{i}, i)) == True{} : Bool}, False{}, e)
    case G.ref{+k, +v}:
      mb.no({full(ng(G.ref{k, v}, i)) == True{} : Bool}, False{}, e)
    case G.fun{+u, +es}:
      mb.no({full(ng(G.fun{u, es}, i)) == True{} : Bool}, False{}, e)
    case G.par{+k, +v, +xs, +u, +e2}:
      mb.no({full(ng(G.par{k, v, xs, u, e2}, i)) == True{} : Bool}, False{}, e)
    case G.thk{+u, +es}:
      mb.no({full(ng(G.thk{u, es}, i)) == True{} : Bool}, False{}, e)
    case G.nil{}:
      mb.no({full(ng(G.nil{}, i)) == True{} : Bool}, False{}, e)
    case G.arg{+q, +a, +b}:
      mb.no({full(ng(G.arg{q, a, b}, i)) == True{} : Bool}, False{}, e)

# a variable with no binder
def ng.none(es: G, i: Nat, e: {List.get(&2, Bool, tns(es), i) == None{} : Maybe<&2, Bool>}) -> Sigma<&2, &2, Nat, j => {ng(es, i) == G.bad{j} : G}>:
  match es:
    case G.con{+t, +a, +b}:
      match i:
        case 0n:
          mb.no2(Sigma<&2, &2, Nat, j => {a == G.bad{j} : G}>, t, e)
        case 1n+p:
          ng.none(b, p, e)
    case G.lab{_}:
      (i, {==})
    case G.rfl{}:
      (i, {==})
    case G.opq{_}:
      (i, {==})
    case G.tup{_, _, _}:
      (i, {==})
    case G.bad{_}:
      (i, {==})
    case G.ref{_, _}:
      (i, {==})
    case G.fun{_, _}:
      (i, {==})
    case G.par{_, _, _, _, _}:
      (i, {==})
    case G.thk{_, _}:
      (i, {==})
    case G.nil{}:
      (i, {==})
    case G.arg{_, _, _}:
      (i, {==})
