# Fast: the names of swapped terms
# =================================
#
# A term that Fast swaps names only names that it named, or that the other sides of the rules
# name. So a book that has all names of the source's defs and of the rules has those of the swapped
# defs too (as Facts' R.Agree asks).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Theory/swaps.bend as Sw
import ../../Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../../Theory/proofs/run_reduces.bend as RR
import ../../Facts/proofs/used_names.bend as N
import ../../Facts/proofs/used_run.bend as R
import ../impl.bend as F
import ../proof.bend as FP

def Rule.b(r: Sw.Rule) -> Bk.Term:
  match r:
    case Sw.Rule{_, _, _, _, b, _, _}:
      b

# the other side of each rule of rs names only names of N
def Bs.known(rs: List<&2, Sw.Rule>, +N: List<&2, List<&2, Word(8n)>>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{Sw.Rule{_, _, _, _, b, _, _}, rest}:
      Bool.and(N.known(b, N), Bs.known(rest, N))

def env.known(xs: List<&2, Ev.Arg>, +e: List<&2, Bk.Term>, +N: List<&2, List<&2, Word(8n)>>, +h: {R.args(xs, N) == True{} : Bool}, +g: {R.envs(e, N) == True{} : Bool}) -> {R.envs(Sw.Args.env(xs, e), N) == True{} : Bool}:
  match xs:
    case Nil{}:
      g
    case Con{Ev.Arg{_, +x}, +rest}:
      env.known(rest, Con{x, e}, N, Np.and.r(N.known(x, N), R.args(rest, N), h), N.both(N.known(x, N), R.envs(e, N), Np.and.l(N.known(x, N), R.args(rest, N), h), g))

# the rule at the index i of rs has a known other side
def at.known(rs: List<&2, Sw.Rule>, i: Nat, -r: Sw.Rule, +N: List<&2, List<&2, Word(8n)>>, +h: {Bs.known(rs, N) == True{} : Bool}, e: {Sw.Rules.at(rs, i) == Some{r} : Maybe<&2, Sw.Rule>}) ->
  {N.known(Rule.b(r), N) == True{} : Bool}:
  match rs i:
    case Nil{} _:
      K.none.some(Sw.Rule, {N.known(Rule.b(r), N) == True{} : Bool}, r, e)
    case Con{Sw.Rule{+first, +k, +n, +bs, +b, +A, +R}, +rest} 0n:
      %K.some.inj(Sw.Rule, Sw.Rule{first, k, n, bs, b, A, R}, r, e) : {N.known(Rule.b(_), N) == True{} : Bool}
      Np.and.l(N.known(b, N), Bs.known(rest, N), h)
    case Con{Sw.Rule{+first, +k, +n, +bs, +b, +A, +R}, +rest} 1n+j:
      at.known(rest, j, r, N, Np.and.r(N.known(b, N), Bs.known(rest, N), h), e)

# Terms
# -----

def term.hit.known(+rs: List<&2, Sw.Rule>, +k: List<&2, Word(8n)>, +xs: List<&2, Ev.Arg>, m: Maybe<&2, F.Hit>, ok: FP.Hit.Ok(rs, k, xs, m), -u: Bk.Term, +N: List<&2, List<&2, Word(8n)>>,
  +hb: {Bs.known(rs, N) == True{} : Bool}, +hx: {R.args(xs, N) == True{} : Bool}, eu: {F.Hit.term(m, xs) == Some{u} : Maybe<Bk.Term>}) -> {N.known(u, N) == True{} : Bool}:
  match m:
    case None{}:
      FP.none.some({N.known(u, N) == True{} : Bool}, u, eu)
    case Some{F.Hit{+i, Sw.Rule{+first, +j, +n, +bs, +b, +A, +R}}}:
      (+at, _) = ok
      %Equal.cong(Maybe<Bk.Term>, Bk.Term, x => FP.Term.get(x, Bk.Term.Efq{}), Some{Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n)}, Some{u}, eu) : {N.known(_, N) == True{} : Bool}
      R.subst(b, Sw.Args.env(xs, Nil{}), 0n, N, at.known(rs, i, Sw.Rule{first, j, n, bs, b, A, R}, N, hb, at), env.known(xs, Nil{}, N, hx, {==}))

def call.known(+rs: List<&2, Sw.Rule>, h: Bk.Term, +xs: List<&2, Ev.Arg>, -u: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +hb: {Bs.known(rs, N) == True{} : Bool}, +hx: {R.args(xs, N) == True{} : Bool},
  e: {F.Call.swap(rs, h, xs) == Some{u} : Maybe<Bk.Term>}) -> {N.known(u, N) == True{} : Bool}:
  match h:
    case Bk.Term.Ref{+k}:
      term.hit.known(rs, k, xs, F.Rules.hit(rs, k, xs), FP.hit.ok(rs, k, xs), u, N, hb, hx, e)
    case Bk.Term.Var{+i2}:
      FP.none.some({N.known(u, N) == True{} : Bool}, u, e)
    case Bk.Term.Ann{+x2, +T2}:
      FP.none.some({N.known(u, N) == True{} : Bool}, u, e)
    case Bk.Term.Let{+q2, +v2, +f2}:
      FP.none.some({N.known(u, N) == True{} : Bool}, u, e)
    case Bk.Term.Typ{+q2}:
      FP.none.some({N.known(u, N) == True{} : Bool}, u, e)
    case Bk.Term.Min{+a2, +b2}:
      FP.none.some({N.known(u, N) == True{} : Bool}, u, e)
    case Bk.Term.All{+q2, +A2, +B2}:
      FP.none.some({N.known(u, N) == True{} : Bool}, u, e)
    case Bk.Term.Lam{+q2, +f2}:
      FP.none.some({N.known(u, N) == True{} : Bool}, u, e)
    case Bk.Term.App{+q2, +f2, +x2}:
      FP.none.some({N.known(u, N) == True{} : Bool}, u, e)
    case Bk.Term.Sig{+q2, +A2, +B2}:
      FP.none.some({N.known(u, N) == True{} : Bool}, u, e)
    case Bk.Term.Tup{+q2, +a2, +b2}:
      FP.none.some({N.known(u, N) == True{} : Bool}, u, e)
    case Bk.Term.Prj{+h2}:
      FP.none.some({N.known(u, N) == True{} : Bool}, u, e)
    case Bk.Term.Enu{+ks2}:
      FP.none.some({N.known(u, N) == True{} : Bool}, u, e)
    case Bk.Term.Lab{+k2}:
      FP.none.some({N.known(u, N) == True{} : Bool}, u, e)
    case Bk.Term.Mat{+k2, +h2, +m2}:
      FP.none.some({N.known(u, N) == True{} : Bool}, u, e)
    case Bk.Term.Efq{}:
      FP.none.some({N.known(u, N) == True{} : Bool}, u, e)
    case Bk.Term.Eql{+a2, +b2, +T2}:
      FP.none.some({N.known(u, N) == True{} : Bool}, u, e)
    case Bk.Term.Rfl{}:
      FP.none.some({N.known(u, N) == True{} : Bool}, u, e)
    case Bk.Term.Rwt{+e2, +P2, +f2}:
      FP.none.some({N.known(u, N) == True{} : Bool}, u, e)

def pick.known(m: Maybe<Bk.Term>, -other: Unit -> Bk.Term, +N: List<&2, List<&2, Word(8n)>>, hit: @u: Bk.Term -> @e: {m == Some{u} : Maybe<Bk.Term>} -> {N.known(u, N) == True{} : Bool},
  miss: {N.known(other(Unit{}), N) == True{} : Bool}) -> {N.known(F.Term.pick(m, other), N) == True{} : Bool}:
  match m:
    case Some{+u}:
      hit(u, {==})
    case None{}:
      miss

# FACT: a swapped term names what the term and the rules name
def swap.known(+rs: List<&2, Sw.Rule>, t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +hb: {Bs.known(rs, N) == True{} : Bool}, +h: {N.known(t, N) == True{} : Bool}) -> {N.known(F.Term.swap(rs, t), N) == True{} : Bool}:
  match t:
    case Bk.Term.App{+q, +f, +x}:
      +a = {Bk.Term.App{q, f, x} : Bk.Term}
      pick.known(F.Call.swap(rs, Ev.Term.head(a), Ev.Term.args(a, Nil{})), w => Bk.Term.App{q, F.Term.swap(rs, f), F.Term.swap(rs, x)}, N,
        +u => e => call.known(rs, Ev.Term.head(a), Ev.Term.args(a, Nil{}), u, N, hb, R.spread(a, Nil{}, N, h, {==}), e),
        N.both(N.known(F.Term.swap(rs, f), N), N.known(F.Term.swap(rs, x), N), swap.known(rs, f, N, hb, Np.and.l(N.known(f, N), N.known(x, N), h)), swap.known(rs, x, N, hb, Np.and.r(N.known(f, N), N.known(x, N), h))))
    case Bk.Term.Ref{+k}:
      pick.known(F.Call.swap(rs, Bk.Term.Ref{k}, Nil{}), w => Bk.Term.Ref{k}, N, +u => e => call.known(rs, Bk.Term.Ref{k}, Nil{}, u, N, hb, {==}, e), h)
    case Bk.Term.Ann{+x, +T}:
      N.both(N.known(F.Term.swap(rs, x), N), N.known(T, N), swap.known(rs, x, N, hb, Np.and.l(N.known(x, N), N.known(T, N), h)), Np.and.r(N.known(x, N), N.known(T, N), h))
    case Bk.Term.Let{+q, +v, +f}:
      N.both(N.known(F.Term.swap(rs, v), N), N.known(F.Term.swap(rs, f), N), swap.known(rs, v, N, hb, Np.and.l(N.known(v, N), N.known(f, N), h)), swap.known(rs, f, N, hb, Np.and.r(N.known(v, N), N.known(f, N), h)))
    case Bk.Term.Min{+a, +b}:
      N.both(N.known(F.Term.swap(rs, a), N), N.known(F.Term.swap(rs, b), N), swap.known(rs, a, N, hb, Np.and.l(N.known(a, N), N.known(b, N), h)), swap.known(rs, b, N, hb, Np.and.r(N.known(a, N), N.known(b, N), h)))
    case Bk.Term.Lam{+q, +f}:
      swap.known(rs, f, N, hb, h)
    case Bk.Term.Tup{+q, +a, +b}:
      N.both(N.known(F.Term.swap(rs, a), N), N.known(F.Term.swap(rs, b), N), swap.known(rs, a, N, hb, Np.and.l(N.known(a, N), N.known(b, N), h)), swap.known(rs, b, N, hb, Np.and.r(N.known(a, N), N.known(b, N), h)))
    case Bk.Term.Prj{+h0}:
      swap.known(rs, h0, N, hb, h)
    case Bk.Term.Mat{+k, +h0, +m}:
      N.both(N.known(F.Term.swap(rs, h0), N), N.known(F.Term.swap(rs, m), N), swap.known(rs, h0, N, hb, Np.and.l(N.known(h0, N), N.known(m, N), h)), swap.known(rs, m, N, hb, Np.and.r(N.known(h0, N), N.known(m, N), h)))
    case Bk.Term.Rwt{+e, +P, +f}:
      +he = Np.and.l(N.known(e, N), Bool.and(N.known(P, N), N.known(f, N)), h)
      +hr = Np.and.r(N.known(e, N), Bool.and(N.known(P, N), N.known(f, N)), h)
      N.both(N.known(F.Term.swap(rs, e), N), Bool.and(N.known(P, N), N.known(F.Term.swap(rs, f), N)), swap.known(rs, e, N, hb, he),
        N.both(N.known(P, N), N.known(F.Term.swap(rs, f), N), Np.and.l(N.known(P, N), N.known(f, N), hr), swap.known(rs, f, N, hb, Np.and.r(N.known(P, N), N.known(f, N), hr))))
    case Bk.Term.Var{+i}:
      h
    case Bk.Term.Typ{+q}:
      h
    case Bk.Term.All{+q, +A, +B}:
      h
    case Bk.Term.Sig{+q, +A, +B}:
      h
    case Bk.Term.Enu{+ks}:
      h
    case Bk.Term.Lab{+k}:
      h
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Eql{+a, +b, +T}:
      h
    case Bk.Term.Rfl{}:
      h

# Bodies
# ------

def leaf.if.known(b1: Bool, b2: Bool, -t: Bk.Term, -u: Bk.Term, -N: List<&2, List<&2, Word(8n)>>, ht: {N.known(t, N) == True{} : Bool}, hu: {N.known(u, N) == True{} : Bool}) -> {N.known(F.Leaf.if(b1, b2, t, u), N) == True{} : Bool}:
  match b1 b2:
    case False{} False{}:
      hu
    case False{} True{}:
      ht
    case True{} _:
      ht

def leaf.known(+rs: List<&2, Sw.Rule>, +t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +hb: {Bs.known(rs, N) == True{} : Bool}, +h: {N.known(t, N) == True{} : Bool}) -> {N.known(F.Leaf.swap(rs, t), N) == True{} : Bool}:
  leaf.if.known(Lv.Term.node(t), Lv.Term.node(F.Term.swap(rs, t)), t, F.Term.swap(rs, t), N, h, swap.known(rs, t, N, hb, h))

def keep.known(c: Bool, -t: Bk.Term, -u: Bk.Term, -N: List<&2, List<&2, Word(8n)>>, ht: {N.known(t, N) == True{} : Bool}, hu: {N.known(u, N) == True{} : Bool}) -> {N.known(F.Node.keep(c, t, u), N) == True{} : Bool}:
  match c:
    case True{}:
      hu
    case False{}:
      ht

def node.known(b: Bool, -node: Unit -> Bk.Term, -leaf: Unit -> Bk.Term, -N: List<&2, List<&2, Word(8n)>>, hn: {N.known(node(Unit{}), N) == True{} : Bool}, hl: {N.known(leaf(Unit{}), N) == True{} : Bool}) ->
  {N.known(F.Node.pick(b, node, leaf), N) == True{} : Bool}:
  match b:
    case True{}:
      hn
    case False{}:
      hl

# FACT: a swapped body names what the body and the rules name
def body.known(+rs: List<&2, Sw.Rule>, t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +hb: {Bs.known(rs, N) == True{} : Bool}, +h: {N.known(t, N) == True{} : Bool}) -> {N.known(F.Body.swap(rs, t), N) == True{} : Bool}:
  match t:
    case Bk.Term.Lam{+q, +f}:
      body.known(rs, f, N, hb, h)
    case Bk.Term.Prj{+h0}:
      body.known(rs, h0, N, hb, h)
    case Bk.Term.Mat{+k, +h0, +m}:
      N.both(N.known(F.Body.swap(rs, h0), N), N.known(F.Body.swap(rs, m), N), body.known(rs, h0, N, hb, Np.and.l(N.known(h0, N), N.known(m, N), h)), body.known(rs, m, N, hb, Np.and.r(N.known(h0, N), N.known(m, N), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Var{+i}:
      leaf.known(rs, Bk.Term.Var{i}, N, hb, h)
    case Bk.Term.Ref{+k}:
      leaf.known(rs, Bk.Term.Ref{k}, N, hb, h)
    case Bk.Term.Ann{+x, +T}:
      leaf.known(rs, Bk.Term.Ann{x, T}, N, hb, h)
    case Bk.Term.Let{+q, +v, +f}:
      leaf.known(rs, Bk.Term.Let{q, v, f}, N, hb, h)
    case Bk.Term.Typ{+q}:
      leaf.known(rs, Bk.Term.Typ{q}, N, hb, h)
    case Bk.Term.Min{+a, +b}:
      leaf.known(rs, Bk.Term.Min{a, b}, N, hb, h)
    case Bk.Term.All{+q, +A, +B}:
      leaf.known(rs, Bk.Term.All{q, A, B}, N, hb, h)
    case Bk.Term.App{+q, +f, x}:
      match x:
        case Bk.Term.Var{+v}:
          +a = {Bk.Term.App{q, f, Bk.Term.Var{v}} : Bk.Term}
          +u = {Bk.Term.App{q, F.Body.swap(rs, f), Bk.Term.Var{v}} : Bk.Term}
          node.known(Lv.Term.node(a), w => F.Node.keep(Lv.Term.node(u), a, u), w => F.Leaf.swap(rs, a), N,
            keep.known(Lv.Term.node(u), a, u, N, h, N.both(N.known(F.Body.swap(rs, f), N), True{}, body.known(rs, f, N, hb, Np.and.l(N.known(f, N), True{}, h)), {==})),
            leaf.known(rs, a, N, hb, h))
        case Bk.Term.Ref{+k2}:
          leaf.known(rs, Bk.Term.App{q, f, Bk.Term.Ref{k2}}, N, hb, h)
        case Bk.Term.Ann{+x2, +T2}:
          leaf.known(rs, Bk.Term.App{q, f, Bk.Term.Ann{x2, T2}}, N, hb, h)
        case Bk.Term.Let{+q2, +v2, +f2}:
          leaf.known(rs, Bk.Term.App{q, f, Bk.Term.Let{q2, v2, f2}}, N, hb, h)
        case Bk.Term.Typ{+q2}:
          leaf.known(rs, Bk.Term.App{q, f, Bk.Term.Typ{q2}}, N, hb, h)
        case Bk.Term.Min{+a2, +b2}:
          leaf.known(rs, Bk.Term.App{q, f, Bk.Term.Min{a2, b2}}, N, hb, h)
        case Bk.Term.All{+q2, +A2, +B2}:
          leaf.known(rs, Bk.Term.App{q, f, Bk.Term.All{q2, A2, B2}}, N, hb, h)
        case Bk.Term.Lam{+q2, +f2}:
          leaf.known(rs, Bk.Term.App{q, f, Bk.Term.Lam{q2, f2}}, N, hb, h)
        case Bk.Term.App{+q2, +f2, +x2}:
          leaf.known(rs, Bk.Term.App{q, f, Bk.Term.App{q2, f2, x2}}, N, hb, h)
        case Bk.Term.Sig{+q2, +A2, +B2}:
          leaf.known(rs, Bk.Term.App{q, f, Bk.Term.Sig{q2, A2, B2}}, N, hb, h)
        case Bk.Term.Tup{+q2, +a2, +b2}:
          leaf.known(rs, Bk.Term.App{q, f, Bk.Term.Tup{q2, a2, b2}}, N, hb, h)
        case Bk.Term.Prj{+h2}:
          leaf.known(rs, Bk.Term.App{q, f, Bk.Term.Prj{h2}}, N, hb, h)
        case Bk.Term.Enu{+ks2}:
          leaf.known(rs, Bk.Term.App{q, f, Bk.Term.Enu{ks2}}, N, hb, h)
        case Bk.Term.Lab{+k2}:
          leaf.known(rs, Bk.Term.App{q, f, Bk.Term.Lab{k2}}, N, hb, h)
        case Bk.Term.Mat{+k2, +h2, +m2}:
          leaf.known(rs, Bk.Term.App{q, f, Bk.Term.Mat{k2, h2, m2}}, N, hb, h)
        case Bk.Term.Efq{}:
          leaf.known(rs, Bk.Term.App{q, f, Bk.Term.Efq{}}, N, hb, h)
        case Bk.Term.Eql{+a2, +b2, +T2}:
          leaf.known(rs, Bk.Term.App{q, f, Bk.Term.Eql{a2, b2, T2}}, N, hb, h)
        case Bk.Term.Rfl{}:
          leaf.known(rs, Bk.Term.App{q, f, Bk.Term.Rfl{}}, N, hb, h)
        case Bk.Term.Rwt{+e2, +P2, +f2}:
          leaf.known(rs, Bk.Term.App{q, f, Bk.Term.Rwt{e2, P2, f2}}, N, hb, h)
    case Bk.Term.Sig{+q, +A, +B}:
      leaf.known(rs, Bk.Term.Sig{q, A, B}, N, hb, h)
    case Bk.Term.Tup{+q, +a, +b}:
      leaf.known(rs, Bk.Term.Tup{q, a, b}, N, hb, h)
    case Bk.Term.Enu{+ks}:
      leaf.known(rs, Bk.Term.Enu{ks}, N, hb, h)
    case Bk.Term.Lab{+k}:
      leaf.known(rs, Bk.Term.Lab{k}, N, hb, h)
    case Bk.Term.Eql{+a, +b, +T}:
      leaf.known(rs, Bk.Term.Eql{a, b, T}, N, hb, h)
    case Bk.Term.Rfl{}:
      leaf.known(rs, Bk.Term.Rfl{}, N, hb, h)
    case Bk.Term.Rwt{+e, +P, +f}:
      leaf.known(rs, Bk.Term.Rwt{e, P, f}, N, hb, h)

# Rules
# -----

# the other side of the rule m, if any, names only names of N
def Rb.known(m: Maybe<&2, Sw.Rule>, +N: List<&2, List<&2, Word(8n)>>) -> Bool:
  match m:
    case Some{r}:
      N.known(Rule.b(r), N)
    case None{}:
      True{}

def with.known(+n: List<&2, Word(8n)>, +first: Bool, +k: List<&2, Word(8n)>, +bs: List<&2, Sw.Bind>, s: F.Binders, +b: Bk.Term, +A: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +hb: {N.known(b, N) == True{} : Bool}) ->
  {Rb.known(F.Rule.with(n, first, k, bs, s, b, A), N) == True{} : Bool}:
  match s:
    case F.Binders{_, _, _}:
      hb

def at.rule.known(+n: List<&2, Word(8n)>, +first: Bool, +k: List<&2, Word(8n)>, l: F.Binders, +qs: List<&2, Bk.Quan>, S: Maybe<Bk.Def>, +b: Bk.Term, +A: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +hb: {N.known(b, N) == True{} : Bool}) ->
  {Rb.known(F.Rule.at(n, first, k, l, qs, S, b, A), N) == True{} : Bool}:
  match l S:
    case F.Binders{+rs, +Ds, _} Some{Bk.Def{_, +T, _, _}}:
      with.known(n, first, k, F.Binds.of(rs, qs, Ds), F.Binders.take(List.length(&2, Bk.Term, Ds), T), b, A, N, hb)
    case F.Binders{_, _, _} None{}:
      {==}

def quans.known(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +first: Bool, +k: List<&2, Word(8n)>, +l: F.Binders, m: Maybe<&2, List<&2, Bk.Quan>>, +b: Bk.Term, +A: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +hb: {N.known(b, N) == True{} : Bool}) ->
  {Rb.known(F.Rule.quans(ds, n, first, k, l, m, b, A), N) == True{} : Bool}:
  match m:
    case Some{+qs}:
      at.rule.known(n, first, k, l, qs, Ev.Book.get(ds, k), b, A, N, hb)
    case None{}:
      {==}

def side.known(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +first: Bool, +l: F.Binders, +a: Bk.Term, +b: Bk.Term, +A: Bk.Term, h: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +hb: {N.known(b, N) == True{} : Bool}) ->
  {Rb.known(F.Rule.side(ds, n, first, l, a, b, A, h), N) == True{} : Bool}:
  match h:
    case Bk.Term.Ref{+k}:
      quans.known(ds, n, first, k, l, F.Call.quans(a, k, 0n, Nil{}), b, A, N, hb)
    case Bk.Term.Var{+i2}:
      {==}
    case Bk.Term.Ann{+x2, +T2}:
      {==}
    case Bk.Term.Let{+q2, +v2, +f2}:
      {==}
    case Bk.Term.Typ{+q2}:
      {==}
    case Bk.Term.Min{+a2, +b2}:
      {==}
    case Bk.Term.All{+q2, +A2, +B2}:
      {==}
    case Bk.Term.Lam{+q2, +f2}:
      {==}
    case Bk.Term.App{+q2, +f2, +x2}:
      {==}
    case Bk.Term.Sig{+q2, +A2, +B2}:
      {==}
    case Bk.Term.Tup{+q2, +a2, +b2}:
      {==}
    case Bk.Term.Prj{+h2}:
      {==}
    case Bk.Term.Enu{+ks2}:
      {==}
    case Bk.Term.Lab{+k2}:
      {==}
    case Bk.Term.Mat{+k2, +h2, +m2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a2, +b2, +T2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e2, +P2, +f2}:
      {==}

def or.known(m: Maybe<&2, Sw.Rule>, -other: Unit -> Maybe<&2, Sw.Rule>, +N: List<&2, List<&2, Word(8n)>>, h: {Rb.known(m, N) == True{} : Bool}, g: {Rb.known(other(Unit{}), N) == True{} : Bool}) ->
  {Rb.known(F.Rule.or(m, other), N) == True{} : Bool}:
  match m:
    case Some{_}:
      h
    case None{}:
      g

def eq.known(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +l: F.Binders, E: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +h: {N.known(E, N) == True{} : Bool}) -> {Rb.known(F.Rule.eq(ds, n, l, E), N) == True{} : Bool}:
  match E:
    case Bk.Term.Eql{+a, +b, +A}:
      +ha = Np.and.l(N.known(a, N), Bool.and(N.known(b, N), N.known(A, N)), h)
      +hb = Np.and.l(N.known(b, N), N.known(A, N), Np.and.r(N.known(a, N), Bool.and(N.known(b, N), N.known(A, N)), h))
      or.known(F.Rule.side(ds, n, True{}, l, a, b, A, Ev.Term.head(a)), u => F.Rule.side(ds, n, False{}, l, b, a, A, Ev.Term.head(b)), N,
        side.known(ds, n, True{}, l, a, b, A, Ev.Term.head(a), N, hb), side.known(ds, n, False{}, l, b, a, A, Ev.Term.head(b), N, ha))
    case Bk.Term.Var{+i2}:
      {==}
    case Bk.Term.Ref{+k2}:
      {==}
    case Bk.Term.Ann{+x2, +T2}:
      {==}
    case Bk.Term.Let{+q2, +v2, +f2}:
      {==}
    case Bk.Term.Typ{+q2}:
      {==}
    case Bk.Term.Min{+a2, +b2}:
      {==}
    case Bk.Term.All{+q2, +A2, +B2}:
      {==}
    case Bk.Term.Lam{+q2, +f2}:
      {==}
    case Bk.Term.App{+q2, +f2, +x2}:
      {==}
    case Bk.Term.Sig{+q2, +A2, +B2}:
      {==}
    case Bk.Term.Tup{+q2, +a2, +b2}:
      {==}
    case Bk.Term.Prj{+h2}:
      {==}
    case Bk.Term.Enu{+ks2}:
      {==}
    case Bk.Term.Lab{+k2}:
      {==}
    case Bk.Term.Mat{+k2, +h2, +m2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e2, +P2, +f2}:
      {==}

def Binders.body(l: F.Binders) -> Bk.Term:
  match l:
    case F.Binders{_, _, B}:
      B

def con.body(-q: Bk.Quan, -D: Bk.Term, l: F.Binders) -> {Binders.body(F.Binders.con(q, D, l)) == Binders.body(l) : Bk.Term}:
  match l:
    case F.Binders{_, _, _}:
      {==}

def binders.body(T: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +h: {N.known(T, N) == True{} : Bool}) -> {N.known(Binders.body(F.Binders.of(T)), N) == True{} : Bool}:
  match T:
    case Bk.Term.All{+q, +D, +B}:
      %Equal.sym(Bk.Term, Binders.body(F.Binders.con(q, D, F.Binders.of(B))), Binders.body(F.Binders.of(B)), con.body(q, D, F.Binders.of(B))) : {N.known(_, N) == True{} : Bool}
      binders.body(B, N, Np.and.r(N.known(D, N), N.known(B, N), h))
    case Bk.Term.Var{+i}:
      h
    case Bk.Term.Ref{+k}:
      h
    case Bk.Term.Ann{+x, +T}:
      h
    case Bk.Term.Let{+q, +v, +f}:
      h
    case Bk.Term.Typ{+q}:
      h
    case Bk.Term.Min{+a, +b}:
      h
    case Bk.Term.Lam{+q, +f}:
      h
    case Bk.Term.App{+q, +f, +x}:
      h
    case Bk.Term.Sig{+q, +A, +B}:
      h
    case Bk.Term.Tup{+q, +a, +b}:
      h
    case Bk.Term.Prj{+h0}:
      h
    case Bk.Term.Enu{+ks}:
      h
    case Bk.Term.Lab{+k}:
      h
    case Bk.Term.Mat{+k, +h0, +m}:
      h
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Eql{+a, +b, +T}:
      h
    case Bk.Term.Rfl{}:
      h
    case Bk.Term.Rwt{+e, +P, +f}:
      h

def binders.known(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, l: F.Binders, +N: List<&2, List<&2, Word(8n)>>, +h: {N.known(Binders.body(l), N) == True{} : Bool}) -> {Rb.known(F.Rule.binders(ds, n, l), N) == True{} : Bool}:
  match l:
    case F.Binders{+rs, +Ds, +E}:
      eq.known(ds, n, F.Binders{rs, Ds, E}, E, N, h)

def law.known(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, m: Maybe<Bk.Def>, +N: List<&2, List<&2, Word(8n)>>, +h: {R.defs(m, N) == True{} : Bool}) -> {Rb.known(F.Rule.law(ds, n, m), N) == True{} : Bool}:
  match m:
    case Some{Bk.Def{_, +T, +v, _}}:
      binders.known(ds, n, F.Binders.of(T), N, binders.body(T, N, Np.and.l(N.known(T, N), N.known(v, N), h)))
    case None{}:
      {==}

def rule.keep.known(b: Bool, -r: Sw.Rule, -N: List<&2, List<&2, Word(8n)>>, h: {N.known(Rule.b(r), N) == True{} : Bool}) -> {Rb.known(F.Rule.keep(b, r), N) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def held.known(+ds: List<&2, Bk.Def>, m: Maybe<&2, Sw.Rule>, +N: List<&2, List<&2, Word(8n)>>, h: {Rb.known(m, N) == True{} : Bool}) -> {Rb.known(F.Rule.held(ds, m), N) == True{} : Bool}:
  match m:
    case Some{+r}:
      rule.keep.known(Sw.Rule.is_held(ds, r), r, N, h)
    case None{}:
      {==}

def put.known(m: Maybe<&2, Sw.Rule>, -rs: List<&2, Sw.Rule>, +N: List<&2, List<&2, Word(8n)>>, h: {Rb.known(m, N) == True{} : Bool}, g: {Bs.known(rs, N) == True{} : Bool}) -> {Bs.known(F.Rules.put(m, rs), N) == True{} : Bool}:
  match m:
    case Some{Sw.Rule{_, _, _, _, +b, _, _}}:
      N.both(N.known(b, N), Bs.known(rs, N), h, g)
    case None{}:
      g

# the defs of the laws js name only names of N
def Laws.known(+ds: List<&2, Bk.Def>, js: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{+j, rest}:
      Bool.and(R.defs(Ev.Book.get(ds, j), N), Laws.known(ds, rest, N))

# FACT: the rules of laws that name only names of N have other sides that do
def rules.known(+ds: List<&2, Bk.Def>, js: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, +h: {Laws.known(ds, js, N) == True{} : Bool}) -> {Bs.known(F.Rules.of(ds, js), N) == True{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      +hj = Np.and.l(R.defs(Ev.Book.get(ds, j), N), Laws.known(ds, rest, N), h)
      put.known(F.Rule.of(ds, j), F.Rules.of(ds, rest), N, held.known(ds, F.Rule.law(ds, j, Ev.Book.get(ds, j)), N, law.known(ds, j, Ev.Book.get(ds, j), N, hj)),
        rules.known(ds, rest, N, Np.and.r(R.defs(Ev.Book.get(ds, j), N), Laws.known(ds, rest, N), h)))
