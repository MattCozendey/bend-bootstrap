# Fast: what the swaps are
# ========================
#
# What Fast's Term.swap and Body.swap give is a swap of src/Theory/swaps.bend: Sw.Swap of a term,
# Sw.Tree of a body.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Theory/live.bend as Lv
import ../../Theory/swaps.bend as Sw
import ../../Theory/proofs/run_reduces.bend as RR
import ../Names/proof.bend as Np
import ../../Shared/proofs/kit.bend as K
import ../../Program/impl.bend as Pg
import ../Facts/impl.bend as Fx
import ../Facts/proofs/used_walk.bend as W
import ../Facts/proofs/used_names.bend as N
import ../Facts/proofs/laws.bend as La
import ../../Solver/Core/laws.bend as Lk
import ../../Solver/Core/rest.bend as Y
import ../Facts/proofs/groups.bend as G
import ../Names/impl.bend as Nm
import ./impl.bend as F

# Reflexive
# ---------

# FACT: a term stands for itself
def refl(+rs: List<&2, Sw.Rule>, t: Bk.Term) -> Sw.Swap<rs, t, t>:
  match t:
    case Bk.Term.Var{+i}:
      Sw.Swap.var{i, {==}, {==}}
    case Bk.Term.Ref{+k}:
      Sw.Swap.ref{k, {==}, {==}}
    case Bk.Term.Ann{+x, +T}:
      Sw.Swap.ann{x, x, T, T, refl(rs, x), {==}, {==}}
    case Bk.Term.Let{+q, +v, +f}:
      Sw.Swap.lett{q, v, v, f, f, refl(rs, v), refl(rs, f), {==}, {==}}
    case Bk.Term.Typ{+q}:
      Sw.Swap.type{Bk.Term.Typ{q}, Bk.Term.Typ{q}, {==}, {==}, {==}, {==}}
    case Bk.Term.Min{+a, +b}:
      Sw.Swap.min{a, a, b, b, refl(rs, a), refl(rs, b), {==}, {==}}
    case Bk.Term.All{+q, +A, +B}:
      Sw.Swap.type{Bk.Term.All{q, A, B}, Bk.Term.All{q, A, B}, {==}, {==}, {==}, {==}}
    case Bk.Term.Lam{+q, +f}:
      Sw.Swap.lam{q, f, f, refl(rs, f), {==}, {==}}
    case Bk.Term.App{+q, +f, +x}:
      Sw.Swap.app{q, f, f, x, x, refl(rs, f), refl(rs, x), {==}, {==}}
    case Bk.Term.Sig{+q, +A, +B}:
      Sw.Swap.type{Bk.Term.Sig{q, A, B}, Bk.Term.Sig{q, A, B}, {==}, {==}, {==}, {==}}
    case Bk.Term.Tup{+q, +a, +b}:
      Sw.Swap.tup{q, a, a, b, b, refl(rs, a), refl(rs, b), {==}, {==}}
    case Bk.Term.Prj{+h}:
      Sw.Swap.prj{h, h, refl(rs, h), {==}, {==}}
    case Bk.Term.Enu{+ks}:
      Sw.Swap.type{Bk.Term.Enu{ks}, Bk.Term.Enu{ks}, {==}, {==}, {==}, {==}}
    case Bk.Term.Lab{+k}:
      Sw.Swap.lab{k, {==}, {==}}
    case Bk.Term.Mat{+k, +h, +m}:
      Sw.Swap.mat{k, h, h, m, m, refl(rs, h), refl(rs, m), {==}, {==}}
    case Bk.Term.Efq{}:
      Sw.Swap.efq{{==}, {==}}
    case Bk.Term.Eql{+a, +b, +T}:
      Sw.Swap.type{Bk.Term.Eql{a, b, T}, Bk.Term.Eql{a, b, T}, {==}, {==}, {==}, {==}}
    case Bk.Term.Rfl{}:
      Sw.Swap.rfl{{==}, {==}}
    case Bk.Term.Rwt{+e, +P, +f}:
      Sw.Swap.rwt{e, e, P, P, f, f, refl(rs, e), refl(rs, f), {==}, {==}}

# a case tree that takes the variable v again, at the head f: a node when f's head takes it
def tree.var(b: Bool, +rs: List<&2, Sw.Rule>, +q: Bk.Quan, +f: Bk.Term, +v: Nat, +eb: {Lv.Term.node(Bk.Term.App{q, f, Bk.Term.Var{v}}) == b : Bool}, ih: Sw.Tree<rs, f, f>) -> Sw.Tree<rs, Bk.Term.App{q, f, Bk.Term.Var{v}}, Bk.Term.App{q, f, Bk.Term.Var{v}}>:
  match b:
    case True{}:
      Sw.Tree.app{q, f, f, v, ih, eb, eb, {==}, {==}}
    case False{}:
      Sw.Tree.leaf{eb, eb, refl(rs, Bk.Term.App{q, f, Bk.Term.Var{v}})}

# FACT: a body stands for itself, as a case tree
def tree(+rs: List<&2, Sw.Rule>, t: Bk.Term) -> Sw.Tree<rs, t, t>:
  match t:
    case Bk.Term.Var{+i}:
      Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.Var{i})}
    case Bk.Term.Ref{+k}:
      Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.Ref{k})}
    case Bk.Term.Ann{+x, +T}:
      Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.Ann{x, T})}
    case Bk.Term.Let{+q, +v, +f}:
      Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.Let{q, v, f})}
    case Bk.Term.Typ{+q}:
      Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.Typ{q})}
    case Bk.Term.Min{+a, +b}:
      Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.Min{a, b})}
    case Bk.Term.All{+q, +A, +B}:
      Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.All{q, A, B})}
    case Bk.Term.Lam{+q, +f}:
      Sw.Tree.lam{q, f, f, tree(rs, f), {==}, {==}}
    case Bk.Term.App{+q, +f, x}:
      match x:
        case Bk.Term.Var{+v}:
          tree.var(Lv.Term.node(Bk.Term.App{q, f, Bk.Term.Var{v}}), rs, q, f, v, {==}, tree(rs, f))
        case Bk.Term.Ref{+k2}:
          Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.App{q, f, Bk.Term.Ref{k2}})}
        case Bk.Term.Ann{+x2, +T2}:
          Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.App{q, f, Bk.Term.Ann{x2, T2}})}
        case Bk.Term.Let{+q2, +v2, +f2}:
          Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.App{q, f, Bk.Term.Let{q2, v2, f2}})}
        case Bk.Term.Typ{+q2}:
          Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.App{q, f, Bk.Term.Typ{q2}})}
        case Bk.Term.Min{+a2, +b2}:
          Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.App{q, f, Bk.Term.Min{a2, b2}})}
        case Bk.Term.All{+q2, +A2, +B2}:
          Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.App{q, f, Bk.Term.All{q2, A2, B2}})}
        case Bk.Term.Lam{+q2, +f2}:
          Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.App{q, f, Bk.Term.Lam{q2, f2}})}
        case Bk.Term.App{+q2, +f2, +x2}:
          Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.App{q, f, Bk.Term.App{q2, f2, x2}})}
        case Bk.Term.Sig{+q2, +A2, +B2}:
          Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.App{q, f, Bk.Term.Sig{q2, A2, B2}})}
        case Bk.Term.Tup{+q2, +a2, +b2}:
          Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.App{q, f, Bk.Term.Tup{q2, a2, b2}})}
        case Bk.Term.Prj{+h2}:
          Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.App{q, f, Bk.Term.Prj{h2}})}
        case Bk.Term.Enu{+ks2}:
          Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.App{q, f, Bk.Term.Enu{ks2}})}
        case Bk.Term.Lab{+k2}:
          Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.App{q, f, Bk.Term.Lab{k2}})}
        case Bk.Term.Mat{+k2, +h2, +m2}:
          Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.App{q, f, Bk.Term.Mat{k2, h2, m2}})}
        case Bk.Term.Efq{}:
          Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.App{q, f, Bk.Term.Efq{}})}
        case Bk.Term.Eql{+a2, +b2, +T2}:
          Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.App{q, f, Bk.Term.Eql{a2, b2, T2}})}
        case Bk.Term.Rfl{}:
          Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.App{q, f, Bk.Term.Rfl{}})}
        case Bk.Term.Rwt{+e2, +P2, +f2}:
          Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.App{q, f, Bk.Term.Rwt{e2, P2, f2}})}
    case Bk.Term.Sig{+q, +A, +B}:
      Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.Sig{q, A, B})}
    case Bk.Term.Tup{+q, +a, +b}:
      Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.Tup{q, a, b})}
    case Bk.Term.Prj{+h}:
      Sw.Tree.prj{h, h, tree(rs, h), {==}, {==}}
    case Bk.Term.Enu{+ks}:
      Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.Enu{ks})}
    case Bk.Term.Lab{+k}:
      Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.Lab{k})}
    case Bk.Term.Mat{+k, +h, +m}:
      Sw.Tree.mat{k, h, h, m, m, tree(rs, h), tree(rs, m), {==}, {==}}
    case Bk.Term.Efq{}:
      Sw.Tree.efq{{==}, {==}}
    case Bk.Term.Eql{+a, +b, +T}:
      Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.Eql{a, b, T})}
    case Bk.Term.Rfl{}:
      Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.Rfl{})}
    case Bk.Term.Rwt{+e, +P, +f}:
      Sw.Tree.leaf{{==}, {==}, refl(rs, Bk.Term.Rwt{e, P, f})}

# Hits
# ----

# what the hit m of a call of k on xs says: the rule at its index has k as slow, and takes xs
def Hit.Ok(rs: List<&2, Sw.Rule>, k: List<&2, Word(8n)>, xs: List<&2, Ev.Arg>, m: Maybe<&2, F.Hit>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{F.Hit{i, Sw.Rule{first, j, n, bs, b, A, R}}}:
      Sigma<&2, &2, {Sw.Rules.at(rs, i) == Some{Sw.Rule{first, j, n, bs, b, A, R}} : Maybe<&2, Sw.Rule>}, _ =>
        Sigma<&2, &2, {j == k : List<&2, Word(8n)>}, _ => {Sw.Binds.take(bs, xs) == True{} : Bool}>>

def next.ok(-r: Sw.Rule, -rest: List<&2, Sw.Rule>, -k: List<&2, Word(8n)>, -xs: List<&2, Ev.Arg>, m: Maybe<&2, F.Hit>, h: Hit.Ok(rest, k, xs, m)) -> Hit.Ok(Con{r, rest}, k, xs, F.Hit.next(m)):
  match m:
    case None{}:
      Unit{}
    case Some{F.Hit{_, Sw.Rule{_, _, _, _, _, _, _}}}:
      h

def hit.if(c: Bool, +first: Bool, +j: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +bs: List<&2, Sw.Bind>, +b: Bk.Term, +A: Bk.Term, +R: Bk.Term, +rest: List<&2, Sw.Rule>,
  +k: List<&2, Word(8n)>, +xs: List<&2, Ev.Arg>, +ec: {Bool.and(Sd.Name.is_eq(j, k), Sw.Binds.take(bs, xs)) == c : Bool}, ih: Hit.Ok(rest, k, xs, F.Rules.hit(rest, k, xs))) ->
  Hit.Ok(Con{Sw.Rule{first, j, n, bs, b, A, R}, rest}, k, xs, F.Hit.if(c, Sw.Rule{first, j, n, bs, b, A, R}, u => F.Rules.hit(rest, k, xs))):
  match c:
    case True{}:
      Tuple{{==}, Tuple{Np.name.eq(j, k, Np.and.l(Sd.Name.is_eq(j, k), Sw.Binds.take(bs, xs), ec)), Np.and.r(Sd.Name.is_eq(j, k), Sw.Binds.take(bs, xs), ec)}}
    case False{}:
      next.ok(Sw.Rule{first, j, n, bs, b, A, R}, rest, k, xs, F.Rules.hit(rest, k, xs), ih)

# FACT: a hit says what Hit.Ok says
def hit.ok(rs: List<&2, Sw.Rule>, +k: List<&2, Word(8n)>, +xs: List<&2, Ev.Arg>) -> Hit.Ok(rs, k, xs, F.Rules.hit(rs, k, xs)):
  match rs:
    case Nil{}:
      Unit{}
    case Con{Sw.Rule{+first, +j, +n, +bs, +b, +A, +R}, +rest}:
      hit.if(Bool.and(Sd.Name.is_eq(j, k), Sw.Binds.take(bs, xs)), first, j, n, bs, b, A, R, rest, k, xs, {==}, hit.ok(rest, k, xs))

# Swaps of terms
# --------------

def Term.got(m: Maybe<Bk.Term>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def Term.get(m: Maybe<Bk.Term>, d: Bk.Term) -> Bk.Term:
  match m:
    case Some{u}:
      u
    case None{}:
      d

def none.some(-G: Type, -u: Bk.Term, e: {None{} == Some{u} : Maybe<Bk.Term>}) -> G:
  K.ff(G, Equal.cong(Maybe<Bk.Term>, Bool, m => Term.got(m), None{}, Some{u}, e))

def rule.at(+rs: List<&2, Sw.Rule>, -t: Bk.Term, +xs: List<&2, Ev.Arg>, +k: List<&2, Word(8n)>, +i: Nat, +first: Bool, +j: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +bs: List<&2, Sw.Bind>, +b: Bk.Term, +A: Bk.Term, +R: Bk.Term,
  ok: Hit.Ok(rs, k, xs, Some{F.Hit{i, Sw.Rule{first, j, n, bs, b, A, R}}}), et: {t == Ev.Term.spine(xs, Bk.Term.Ref{k}) : Bk.Term}) -> Sw.Swap<rs, t, Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n)>:
  match ok:
    case Tuple{at, Tuple{ejk, full}}:
      Sw.Swap.rule{i, first, j, n, bs, b, A, R, xs, at, full,
        (%Equal.sym(List<&2, Word(8n)>, j, k, ejk) : {t == Ev.Term.spine(xs, Bk.Term.Ref{_}) : Bk.Term}; et),
        refl(rs, Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n))}

def term.hit(+rs: List<&2, Sw.Rule>, -t: Bk.Term, +k: List<&2, Word(8n)>, +xs: List<&2, Ev.Arg>, m: Maybe<&2, F.Hit>, ok: Hit.Ok(rs, k, xs, m), et: {t == Ev.Term.spine(xs, Bk.Term.Ref{k}) : Bk.Term},
  -u: Bk.Term, eu: {F.Hit.term(m, xs) == Some{u} : Maybe<Bk.Term>}) -> Sw.Swap<rs, t, u>:
  match m:
    case None{}:
      none.some(Sw.Swap<rs, t, u>, u, eu)
    case Some{F.Hit{+i, Sw.Rule{+first, +j, +n, +bs, +b, +A, +R}}}:
      %Equal.cong(Maybe<Bk.Term>, Bk.Term, x => Term.get(x, Bk.Term.Efq{}), Some{Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n)}, Some{u}, eu) : Sw.Swap<rs, t, _>
      rule.at(rs, t, xs, k, i, first, j, n, bs, b, A, R, ok, et)

def call.hit(+rs: List<&2, Sw.Rule>, -t: Bk.Term, h: Bk.Term, +xs: List<&2, Ev.Arg>, -u: Bk.Term, et: {t == Ev.Term.spine(xs, h) : Bk.Term}, e: {F.Call.swap(rs, h, xs) == Some{u} : Maybe<Bk.Term>}) -> Sw.Swap<rs, t, u>:
  match h:
    case Bk.Term.Ref{+k}:
      term.hit(rs, t, k, xs, F.Rules.hit(rs, k, xs), hit.ok(rs, k, xs), et, u, e)
    case Bk.Term.Var{+i}:
      none.some(Sw.Swap<rs, t, u>, u, e)
    case Bk.Term.Ann{+x, +T}:
      none.some(Sw.Swap<rs, t, u>, u, e)
    case Bk.Term.Let{+q, +v, +f}:
      none.some(Sw.Swap<rs, t, u>, u, e)
    case Bk.Term.Typ{+q}:
      none.some(Sw.Swap<rs, t, u>, u, e)
    case Bk.Term.Min{+a, +b}:
      none.some(Sw.Swap<rs, t, u>, u, e)
    case Bk.Term.All{+q, +A, +B}:
      none.some(Sw.Swap<rs, t, u>, u, e)
    case Bk.Term.Lam{+q, +f}:
      none.some(Sw.Swap<rs, t, u>, u, e)
    case Bk.Term.App{+q, +f, +x}:
      none.some(Sw.Swap<rs, t, u>, u, e)
    case Bk.Term.Sig{+q, +A, +B}:
      none.some(Sw.Swap<rs, t, u>, u, e)
    case Bk.Term.Tup{+q, +a, +b}:
      none.some(Sw.Swap<rs, t, u>, u, e)
    case Bk.Term.Prj{+h}:
      none.some(Sw.Swap<rs, t, u>, u, e)
    case Bk.Term.Enu{+ks}:
      none.some(Sw.Swap<rs, t, u>, u, e)
    case Bk.Term.Lab{+k}:
      none.some(Sw.Swap<rs, t, u>, u, e)
    case Bk.Term.Mat{+k, +h, +m}:
      none.some(Sw.Swap<rs, t, u>, u, e)
    case Bk.Term.Efq{}:
      none.some(Sw.Swap<rs, t, u>, u, e)
    case Bk.Term.Eql{+a, +b, +T}:
      none.some(Sw.Swap<rs, t, u>, u, e)
    case Bk.Term.Rfl{}:
      none.some(Sw.Swap<rs, t, u>, u, e)
    case Bk.Term.Rwt{+e2, +P2, +f2}:
      none.some(Sw.Swap<rs, t, u>, u, e)

def pick.sound(-rs: List<&2, Sw.Rule>, -t: Bk.Term, m: Maybe<Bk.Term>, -other: Unit -> Bk.Term, hit: @u: Bk.Term -> @e: {m == Some{u} : Maybe<Bk.Term>} -> Sw.Swap<rs, t, u>, miss: Sw.Swap<rs, t, other(Unit{})>) -> Sw.Swap<rs, t, F.Term.pick(m, other)>:
  match m:
    case Some{+u}:
      hit(u, {==})
    case None{}:
      miss

# FACT: Term.swap swaps
def swap.sound(+rs: List<&2, Sw.Rule>, t: Bk.Term) -> Sw.Swap<rs, t, F.Term.swap(rs, t)>:
  match t:
    case Bk.Term.App{+q, +f, +x}:
      +a = {Bk.Term.App{q, f, x} : Bk.Term}
      pick.sound(rs, a, F.Call.swap(rs, Ev.Term.head(a), Ev.Term.args(a, Nil{})), w => Bk.Term.App{q, F.Term.swap(rs, f), F.Term.swap(rs, x)},
        +u => +e => call.hit(rs, a, Ev.Term.head(a), Ev.Term.args(a, Nil{}), u, Equal.sym(Bk.Term, Ev.Term.spine(Ev.Term.args(a, Nil{}), Ev.Term.head(a)), a, RR.spine_args(a, Nil{})), e),
        Sw.Swap.app{q, f, F.Term.swap(rs, f), x, F.Term.swap(rs, x), swap.sound(rs, f), swap.sound(rs, x), {==}, {==}})
    case Bk.Term.Ref{+k}:
      pick.sound(rs, Bk.Term.Ref{k}, F.Call.swap(rs, Bk.Term.Ref{k}, Nil{}), w => Bk.Term.Ref{k},
        +u => +e => call.hit(rs, Bk.Term.Ref{k}, Bk.Term.Ref{k}, Nil{}, u, {==}, e), Sw.Swap.ref{k, {==}, {==}})
    case Bk.Term.Ann{+x, +T}:
      Sw.Swap.ann{x, F.Term.swap(rs, x), T, T, swap.sound(rs, x), {==}, {==}}
    case Bk.Term.Let{+q, +v, +f}:
      Sw.Swap.lett{q, v, F.Term.swap(rs, v), f, F.Term.swap(rs, f), swap.sound(rs, v), swap.sound(rs, f), {==}, {==}}
    case Bk.Term.Min{+a, +b}:
      Sw.Swap.min{a, F.Term.swap(rs, a), b, F.Term.swap(rs, b), swap.sound(rs, a), swap.sound(rs, b), {==}, {==}}
    case Bk.Term.Lam{+q, +f}:
      Sw.Swap.lam{q, f, F.Term.swap(rs, f), swap.sound(rs, f), {==}, {==}}
    case Bk.Term.Tup{+q, +a, +b}:
      Sw.Swap.tup{q, a, F.Term.swap(rs, a), b, F.Term.swap(rs, b), swap.sound(rs, a), swap.sound(rs, b), {==}, {==}}
    case Bk.Term.Prj{+h}:
      Sw.Swap.prj{h, F.Term.swap(rs, h), swap.sound(rs, h), {==}, {==}}
    case Bk.Term.Mat{+k, +h, +m}:
      Sw.Swap.mat{k, h, F.Term.swap(rs, h), m, F.Term.swap(rs, m), swap.sound(rs, h), swap.sound(rs, m), {==}, {==}}
    case Bk.Term.Rwt{+e, +P, +f}:
      Sw.Swap.rwt{e, F.Term.swap(rs, e), P, P, f, F.Term.swap(rs, f), swap.sound(rs, e), swap.sound(rs, f), {==}, {==}}
    case Bk.Term.Var{+i}:
      refl(rs, Bk.Term.Var{i})
    case Bk.Term.Typ{+q}:
      refl(rs, Bk.Term.Typ{q})
    case Bk.Term.All{+q, +A, +B}:
      refl(rs, Bk.Term.All{q, A, B})
    case Bk.Term.Sig{+q, +A, +B}:
      refl(rs, Bk.Term.Sig{q, A, B})
    case Bk.Term.Enu{+ks}:
      refl(rs, Bk.Term.Enu{ks})
    case Bk.Term.Lab{+k}:
      refl(rs, Bk.Term.Lab{k})
    case Bk.Term.Efq{}:
      refl(rs, Bk.Term.Efq{})
    case Bk.Term.Eql{+a, +b, +T}:
      refl(rs, Bk.Term.Eql{a, b, T})
    case Bk.Term.Rfl{}:
      refl(rs, Bk.Term.Rfl{})

# Swaps of bodies
# ---------------

def leaf.if(bt: Bool, bu: Bool, +rs: List<&2, Sw.Rule>, +t: Bk.Term, -u: Bk.Term, et: {Lv.Term.node(t) == bt : Bool}, eu: {Lv.Term.node(u) == bu : Bool}, s: Sw.Swap<rs, t, u>) -> Sw.Tree<rs, t, F.Leaf.if(bt, bu, t, u)>:
  match bt bu:
    case False{} False{}:
      Sw.Tree.leaf{et, eu, s}
    case False{} True{}:
      tree(rs, t)
    case True{} _:
      tree(rs, t)

def leaf.sound(+rs: List<&2, Sw.Rule>, +t: Bk.Term) -> Sw.Tree<rs, t, F.Leaf.swap(rs, t)>:
  leaf.if(Lv.Term.node(t), Lv.Term.node(F.Term.swap(rs, t)), rs, t, F.Term.swap(rs, t), {==}, {==}, swap.sound(rs, t))

def node.keep(c: Bool, +rs: List<&2, Sw.Rule>, +q: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +v: Nat, eb: {Lv.Term.node(Bk.Term.App{q, f, Bk.Term.Var{v}}) == True{} : Bool},
  ec: {Lv.Term.node(Bk.Term.App{q, f2, Bk.Term.Var{v}}) == c : Bool}, ih: Sw.Tree<rs, f, f2>) -> Sw.Tree<rs, Bk.Term.App{q, f, Bk.Term.Var{v}}, F.Node.keep(c, Bk.Term.App{q, f, Bk.Term.Var{v}}, Bk.Term.App{q, f2, Bk.Term.Var{v}})>:
  match c:
    case True{}:
      Sw.Tree.app{q, f, f2, v, ih, eb, ec, {==}, {==}}
    case False{}:
      tree(rs, Bk.Term.App{q, f, Bk.Term.Var{v}})

def node.pick(b: Bool, +rs: List<&2, Sw.Rule>, +q: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +v: Nat, eb: {Lv.Term.node(Bk.Term.App{q, f, Bk.Term.Var{v}}) == b : Bool}, ih: Sw.Tree<rs, f, f2>) ->
  Sw.Tree<rs, Bk.Term.App{q, f, Bk.Term.Var{v}}, F.Node.pick(b, x => F.Node.keep(Lv.Term.node(Bk.Term.App{q, f2, Bk.Term.Var{v}}), Bk.Term.App{q, f, Bk.Term.Var{v}}, Bk.Term.App{q, f2, Bk.Term.Var{v}}), x => F.Leaf.swap(rs, Bk.Term.App{q, f, Bk.Term.Var{v}}))>:
  match b:
    case True{}:
      node.keep(Lv.Term.node(Bk.Term.App{q, f2, Bk.Term.Var{v}}), rs, q, f, f2, v, eb, {==}, ih)
    case False{}:
      leaf.sound(rs, Bk.Term.App{q, f, Bk.Term.Var{v}})

# FACT: Body.swap swaps the leaves of a case tree
def body.sound(+rs: List<&2, Sw.Rule>, t: Bk.Term) -> Sw.Tree<rs, t, F.Body.swap(rs, t)>:
  match t:
    case Bk.Term.Lam{+q, +f}:
      Sw.Tree.lam{q, f, F.Body.swap(rs, f), body.sound(rs, f), {==}, {==}}
    case Bk.Term.Prj{+h}:
      Sw.Tree.prj{h, F.Body.swap(rs, h), body.sound(rs, h), {==}, {==}}
    case Bk.Term.Mat{+k, +h, +m}:
      Sw.Tree.mat{k, h, F.Body.swap(rs, h), m, F.Body.swap(rs, m), body.sound(rs, h), body.sound(rs, m), {==}, {==}}
    case Bk.Term.Efq{}:
      Sw.Tree.efq{{==}, {==}}
    case Bk.Term.Var{+i}:
      leaf.sound(rs, Bk.Term.Var{i})
    case Bk.Term.Ref{+k}:
      leaf.sound(rs, Bk.Term.Ref{k})
    case Bk.Term.Ann{+x, +T}:
      leaf.sound(rs, Bk.Term.Ann{x, T})
    case Bk.Term.Let{+q, +v, +f}:
      leaf.sound(rs, Bk.Term.Let{q, v, f})
    case Bk.Term.Typ{+q}:
      leaf.sound(rs, Bk.Term.Typ{q})
    case Bk.Term.Min{+a, +b}:
      leaf.sound(rs, Bk.Term.Min{a, b})
    case Bk.Term.All{+q, +A, +B}:
      leaf.sound(rs, Bk.Term.All{q, A, B})
    case Bk.Term.App{+q, +f, x}:
      match x:
        case Bk.Term.Var{+v}:
          node.pick(Lv.Term.node(Bk.Term.App{q, f, Bk.Term.Var{v}}), rs, q, f, F.Body.swap(rs, f), v, {==}, body.sound(rs, f))
        case Bk.Term.Ref{+k2}:
          leaf.sound(rs, Bk.Term.App{q, f, Bk.Term.Ref{k2}})
        case Bk.Term.Ann{+x2, +T2}:
          leaf.sound(rs, Bk.Term.App{q, f, Bk.Term.Ann{x2, T2}})
        case Bk.Term.Let{+q2, +v2, +f2}:
          leaf.sound(rs, Bk.Term.App{q, f, Bk.Term.Let{q2, v2, f2}})
        case Bk.Term.Typ{+q2}:
          leaf.sound(rs, Bk.Term.App{q, f, Bk.Term.Typ{q2}})
        case Bk.Term.Min{+a2, +b2}:
          leaf.sound(rs, Bk.Term.App{q, f, Bk.Term.Min{a2, b2}})
        case Bk.Term.All{+q2, +A2, +B2}:
          leaf.sound(rs, Bk.Term.App{q, f, Bk.Term.All{q2, A2, B2}})
        case Bk.Term.Lam{+q2, +f2}:
          leaf.sound(rs, Bk.Term.App{q, f, Bk.Term.Lam{q2, f2}})
        case Bk.Term.App{+q2, +f2, +x2}:
          leaf.sound(rs, Bk.Term.App{q, f, Bk.Term.App{q2, f2, x2}})
        case Bk.Term.Sig{+q2, +A2, +B2}:
          leaf.sound(rs, Bk.Term.App{q, f, Bk.Term.Sig{q2, A2, B2}})
        case Bk.Term.Tup{+q2, +a2, +b2}:
          leaf.sound(rs, Bk.Term.App{q, f, Bk.Term.Tup{q2, a2, b2}})
        case Bk.Term.Prj{+h2}:
          leaf.sound(rs, Bk.Term.App{q, f, Bk.Term.Prj{h2}})
        case Bk.Term.Enu{+ks2}:
          leaf.sound(rs, Bk.Term.App{q, f, Bk.Term.Enu{ks2}})
        case Bk.Term.Lab{+k2}:
          leaf.sound(rs, Bk.Term.App{q, f, Bk.Term.Lab{k2}})
        case Bk.Term.Mat{+k2, +h2, +m2}:
          leaf.sound(rs, Bk.Term.App{q, f, Bk.Term.Mat{k2, h2, m2}})
        case Bk.Term.Efq{}:
          leaf.sound(rs, Bk.Term.App{q, f, Bk.Term.Efq{}})
        case Bk.Term.Eql{+a2, +b2, +T2}:
          leaf.sound(rs, Bk.Term.App{q, f, Bk.Term.Eql{a2, b2, T2}})
        case Bk.Term.Rfl{}:
          leaf.sound(rs, Bk.Term.App{q, f, Bk.Term.Rfl{}})
        case Bk.Term.Rwt{+e2, +P2, +f2}:
          leaf.sound(rs, Bk.Term.App{q, f, Bk.Term.Rwt{e2, P2, f2}})
    case Bk.Term.Sig{+q, +A, +B}:
      leaf.sound(rs, Bk.Term.Sig{q, A, B})
    case Bk.Term.Tup{+q, +a, +b}:
      leaf.sound(rs, Bk.Term.Tup{q, a, b})
    case Bk.Term.Enu{+ks}:
      leaf.sound(rs, Bk.Term.Enu{ks})
    case Bk.Term.Lab{+k}:
      leaf.sound(rs, Bk.Term.Lab{k})
    case Bk.Term.Eql{+a, +b, +T}:
      leaf.sound(rs, Bk.Term.Eql{a, b, T})
    case Bk.Term.Rfl{}:
      leaf.sound(rs, Bk.Term.Rfl{})
    case Bk.Term.Rwt{+e, +P, +f}:
      leaf.sound(rs, Bk.Term.Rwt{e, P, f})

# Books
# -----

def Def.got(m: Maybe<Bk.Def>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def Def.get(m: Maybe<Bk.Def>, d: Bk.Def) -> Bk.Def:
  match m:
    case Some{x}:
      x
    case None{}:
      d

def Def.sure(m: Maybe<&2, Bk.Def>, d: Bk.Def) -> Bk.Def:
  match m:
    case Some{x}:
      x
    case None{}:
      d

def Nat.sure(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case Some{x}:
      x
    case None{}:
      0n

def Nat.got(m: Maybe<&2, Nat>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def Nat.is_zero(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+_:
      False{}

def Nat.pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

# the body of the def that the rules rs swap, in the book that Book.swap gives
def Def.swapped(+rs: List<&2, Sw.Rule>, m: Maybe<Bk.Def>) -> Maybe<Bk.Def>:
  match m:
    case Some{Bk.Def{k, T, v, o}}:
      Some{Bk.Def{k, T, F.Body.swap(rs, v), o}}
    case None{}:
      None{}

def get.if(b: Bool, +rs: List<&2, Sw.Rule>, -k: List<&2, Word(8n)>, -T: Bk.Term, -v: Bk.Term, -o: Bool, -r: Maybe<Bk.Def>, -r2: Maybe<Bk.Def>, e: {r2 == Def.swapped(rs, r) : Maybe<Bk.Def>}) ->
  {Ev.Book.get.if(b, Bk.Def{k, T, F.Body.swap(rs, v), o}, r2) == Def.swapped(rs, Ev.Book.get.if(b, Bk.Def{k, T, v, o}, r)) : Maybe<Bk.Def>}:
  match b:
    case True{}:
      {==}
    case False{}:
      e

# FACT: the def of a name in the swapped defs is the swapped def of the name
def get.swap(+rs: List<&2, Sw.Rule>, ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>) -> {Ev.Book.get(F.Defs.swap(rs, ds), j) == Def.swapped(rs, Ev.Book.get(ds, j)) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      get.if(Sd.Name.is_eq(k, j), rs, k, T, v, o, Ev.Book.get(rest, j), Ev.Book.get(F.Defs.swap(rs, rest), j), get.swap(rs, rest, j))

# each def of ws is the def of its name in ds
def Gives.all(ws: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{+d, rest}:
      Sigma<&2, &2, {Ev.Book.get(ds, Fx.Def.name(d)) == Some{d} : Maybe<Bk.Def>}, _ => Gives.all(rest, ds)>

def app.if(b: Bool, -d: Bk.Def, -r: Maybe<Bk.Def>, -s: Maybe<Bk.Def>, -k: List<&2, Word(8n)>, -j: List<&2, Word(8n)>, eb: {Sd.Name.is_eq(k, j) == b : Bool},
  hit: @x: {Sd.Name.is_eq(k, j) == True{} : Bool} -> {s == Some{d} : Maybe<Bk.Def>}, ih: {r == s : Maybe<Bk.Def>}) -> {Ev.Book.get.if(b, d, r) == s : Maybe<Bk.Def>}:
  match b:
    case True{}:
      Equal.sym(Maybe<Bk.Def>, s, Some{d}, hit(eb))
    case False{}:
      ih

# FACT: the defs ws, each the def of its name in ds, change no def of a name in front of ds
def get.app(ws: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, g: Gives.all(ws, ds)) -> {Ev.Book.get(List.append(&2, Bk.Def, ws, ds), j) == Ev.Book.get(ds, j) : Maybe<Bk.Def>}:
  match ws:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      (+gd, more) = g
      app.if(Sd.Name.is_eq(n, j), Bk.Def{n, T, v, o}, Ev.Book.get(List.append(&2, Bk.Def, rest, ds), j), Ev.Book.get(ds, j), n, j, {==},
        x => (%Np.name.eq(n, j, x) : {Ev.Book.get(ds, _) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}; gd),
        get.app(rest, ds, j, more))

def wholes.gives(o: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +M: List<&2, List<&2, Word(8n)>>, h: W.Wholes(o, ds, M)) -> Gives.all(o, ds):
  match o:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      ((+g, _), more) = h
      Tuple{W.gives.book(ds, Fx.Def.name(d), d, g), wholes.gives(rest, ds, M, more)}

def back.gives(o: List<&2, Bk.Def>, +acc: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, h: Gives.all(o, ds), g: Gives.all(acc, ds)) -> Gives.all(Fx.Defs.back(o, acc), ds):
  match o:
    case Nil{}:
      g
    case Con{+d, +rest}:
      (+hd, more) = h
      back.gives(rest, Con{d, acc}, ds, more, Tuple{hd, g})

def walk.gives(w: Fx.Walk, +n: Nat, +ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, e: {Fx.Used.walk.from(n, Fx.Defs.of(ds), ks) == w : Fx.Walk}) -> Gives.all(F.Walk.defs(w), ds):
  match w:
    case Fx.Walk{+s, +o, +mo, True{}}:
      back.gives(o, Nil{}, ds, wholes.gives(o, ds, W.names(o), K.p2.snd({N.sub(ks, W.names(o)) == True{} : Bool}, W.Wholes(o, ds, W.names(o)), La.from.used(n, ds, s, o, mo, ks, e))), Unit{})
    case Fx.Walk{_, _, _, False{}}:
      Unit{}

# FACT: in the book in Book.order, a name has the def that it has in fs
def order.get(+js: List<&2, List<&2, Word(8n)>>, +fs: List<&2, Bk.Def>, +j: List<&2, Word(8n)>) -> {Ev.Book.get(F.Book.order(js, fs), j) == Ev.Book.get(fs, j) : Maybe<Bk.Def>}:
  +ks = {Con{Pg.Program.name.main(), js} : List<&2, List<&2, Word(8n)>>}
  +w = Fx.Used.walk.from(Fx.Walk.room(), Fx.Defs.of(fs), ks)
  get.app(F.Walk.defs(w), fs, j, walk.gives(w, Fx.Walk.room(), fs, ks, {==}))

def Def.has(m: Maybe<&2, Bk.Def>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def none.def(-G: Type, -d: Bk.Def, e: {None{} == Some{d} : Maybe<&2, Bk.Def>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, Bk.Def>, Bool, m => Def.has(m), None{}, Some{d}, e))

def none.nat(-G: Type, -j: Nat, e: {None{} == Some{j} : Maybe<&2, Nat>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, Nat>, Bool, m => Nat.got(m), None{}, Some{j}, e))

def zero.succ(-G: Type, -j: Nat, e: {Some{0n} == Some{1n+j} : Maybe<&2, Nat>}) -> G:
  K.ff(G, Equal.sym(Bool, True{}, False{}, Equal.cong(Maybe<&2, Nat>, Bool, m => Nat.is_zero(Nat.sure(m)), Some{0n}, Some{1n+j}, e)))

def idx.step(c: Bool, +j: Nat, -d: Bk.Def, -D: Bk.Def, -r: Maybe<Bk.Def>, m: Maybe<&2, Nat>, gj: {Lv.Book.index.if(c, m) == Some{1n+j} : Maybe<&2, Nat>},
  rec: @h: {m == Some{j} : Maybe<&2, Nat>} -> {r == Some{d} : Maybe<Bk.Def>}) -> {Ev.Book.get.if(c, D, r) == Some{d} : Maybe<Bk.Def>}:
  match c m:
    case True{} _:
      zero.succ({Ev.Book.get.if(True{}, D, r) == Some{d} : Maybe<Bk.Def>}, j, gj)
    case False{} None{}:
      none.nat({r == Some{d} : Maybe<Bk.Def>}, 1n+j, gj)
    case False{} Some{+i}:
      rec(Equal.cong(Nat, Maybe<&2, Nat>, x => Some{x}, i, j, Equal.cong(Maybe<&2, Nat>, Nat, x => Nat.pred(Nat.sure(x)), Some{1n+i}, Some{1n+j}, gj)))

# FACT: a def at the index i, which is that of its name, is the def of its name
def idx.get(ds: List<&2, Bk.Def>, i: Nat, +d: Bk.Def, gi: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, gj: {Lv.Book.index(ds, Lk.Def.name(d)) == Some{i} : Maybe<&2, Nat>}) ->
  {Ev.Book.get(ds, Lk.Def.name(d)) == Some{d} : Maybe<Bk.Def>}:
  match ds i:
    case Nil{} _:
      none.def({Ev.Book.get(Nil{}, Lk.Def.name(d)) == Some{d} : Maybe<Bk.Def>}, d, gi)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest} 0n:
      %Equal.cong(Maybe<&2, Bk.Def>, Bk.Def, x => Def.sure(x, d), Some{Bk.Def{n, T, v, o}}, Some{d}, gi) : {Ev.Book.get(Con{Bk.Def{n, T, v, o}, rest}, Lk.Def.name(_)) == Some{_} : Maybe<Bk.Def>}
      %Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Ev.Book.get.if(_, Bk.Def{n, T, v, o}, Ev.Book.get(rest, n)) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest} 1n++j:
      idx.step(Sd.Name.is_eq(n, Lk.Def.name(d)), j, d, Bk.Def{n, T, v, o}, Ev.Book.get(rest, Lk.Def.name(d)), Lv.Book.index(rest, Lk.Def.name(d)), gj, h => idx.get(rest, j, d, gi, h))

# the defs of es past the first i
def Skip(i: Nat, xs: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match i xs:
    case 0n _:
      xs
    case 1n+_ Nil{}:
      Nil{}
    case 1n+j Con{_, rest}:
      Skip(j, rest)

def Defs.head(es: List<&2, Bk.Def>, d: Bk.Def) -> Bk.Def:
  match es:
    case Con{x, _}:
      x
    case Nil{}:
      d

def Defs.tail(es: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match es:
    case Con{_, rest}:
      rest
    case Nil{}:
      Nil{}

def Defs.has(es: List<&2, Bk.Def>) -> Bool:
  match es:
    case Con{_, _}:
      True{}
    case Nil{}:
      False{}

def nil.con(-G: Type, -d: Bk.Def, -tail: List<&2, Bk.Def>, e: {Nil{} == Con{d, tail} : List<&2, Bk.Def>}) -> G:
  K.ff(G, Equal.cong(List<&2, Bk.Def>, Bool, x => Defs.has(x), Nil{}, Con{d, tail}, e))

# FACT: where es past i begins with d, d is at the index i, and es past 1+i is the rest
def skip.con(i: Nat, xs: List<&2, Bk.Def>, -d: Bk.Def, -tail: List<&2, Bk.Def>, +e: {Skip(i, xs) == Con{d, tail} : List<&2, Bk.Def>}) ->
  K.P2({List.get(&2, Bk.Def, xs, i) == Some{d} : Maybe<&2, Bk.Def>}, {Skip(1n+i, xs) == tail : List<&2, Bk.Def>}):
  match i xs:
    case 0n Nil{}:
      nil.con(K.P2({List.get(&2, Bk.Def, Nil{}, 0n) == Some{d} : Maybe<&2, Bk.Def>}, {Skip(1n, Nil{}) == tail : List<&2, Bk.Def>}), d, tail, e)
    case 0n Con{+x, +rest}:
      (Equal.cong(Bk.Def, Maybe<&2, Bk.Def>, y => Some{y}, x, d, Equal.cong(List<&2, Bk.Def>, Bk.Def, y => Defs.head(y, x), Con{x, rest}, Con{d, tail}, e)),
        Equal.cong(List<&2, Bk.Def>, List<&2, Bk.Def>, y => Defs.tail(y), Con{x, rest}, Con{d, tail}, e))
    case 1n+_ Nil{}:
      nil.con(K.P2({List.get(&2, Bk.Def, Nil{}, i) == Some{d} : Maybe<&2, Bk.Def>}, {Skip(1n+i, Nil{}) == tail : List<&2, Bk.Def>}), d, tail, e)
    case 1n+j Con{_, +rest}:
      skip.con(j, rest, d, tail, e)

# the def of a name of es is that of the def at its index: es has each name once
def at.first(+es: List<&2, Bk.Def>, +h: {Fx.Defs.are_new(es, Nm.Trie.empty{}) == True{} : Bool}, +j: Nat, +d: Bk.Def, +g: {List.get(&2, Bk.Def, es, j) == Some{d} : Maybe<&2, Bk.Def>}) ->
  {Ev.Book.get(es, Lk.Def.name(d)) == Some{d} : Maybe<Bk.Def>}:
  idx.get(es, j, d, g, K.p2.fst({Lv.Book.index(es, Lk.Def.name(d)) == Some{j} : Maybe<&2, Nat>}, {Y.Marks.has(Lk.Def.name(d), Nm.Trie.empty{}) == False{} : Bool}, G.once(es, Nm.Trie.empty{}, j, d, h, g)))

# the def of a name of the book fs that the gate checks
def at.swapped(+r: Sw.Rule, +more: List<&2, Sw.Rule>, +js: List<&2, List<&2, Word(8n)>>, +es: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) ->
  {Ev.Book.get(F.Book.order(js, F.Defs.swap(Con{r, more}, es)), k) == Def.swapped(Con{r, more}, Ev.Book.get(es, k)) : Maybe<Bk.Def>}:
  Equal.trans(Maybe<Bk.Def>, Ev.Book.get(F.Book.order(js, F.Defs.swap(Con{r, more}, es)), k), Ev.Book.get(F.Defs.swap(Con{r, more}, es), k), Def.swapped(Con{r, more}, Ev.Book.get(es, k)),
    order.get(js, F.Defs.swap(Con{r, more}, es), k), get.swap(Con{r, more}, es, k))

def swapped.go(+r: Sw.Rule, +more: List<&2, Sw.Rule>, +js: List<&2, List<&2, Word(8n)>>, +es: List<&2, Bk.Def>, +h: {Fx.Defs.are_new(es, Nm.Trie.empty{}) == True{} : Bool},
  rest: List<&2, Bk.Def>, +i: Nat, +er: {Skip(i, es) == rest : List<&2, Bk.Def>}) -> Sw.Defs.Swapped(Con{r, more}, F.Book.order(js, F.Defs.swap(Con{r, more}, es)), rest):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +tail}:
      +rs = {Con{r, more} : List<&2, Sw.Rule>}
      +sk = skip.con(i, es, Bk.Def{k, T, v, o}, tail, er)
      +g = {K.p2.fst({List.get(&2, Bk.Def, es, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, {Skip(1n+i, es) == tail : List<&2, Bk.Def>}, sk) : {List.get(&2, Bk.Def, es, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}}
      Tuple{Tuple{k, Tuple{T, Tuple{F.Body.swap(rs, v), Tuple{o, Tuple{
        Equal.trans(Maybe<Bk.Def>, Ev.Book.get(F.Book.order(js, F.Defs.swap(rs, es)), k), Def.swapped(rs, Ev.Book.get(es, k)), Some{Bk.Def{k, T, F.Body.swap(rs, v), o}}, at.swapped(r, more, js, es, k),
          Equal.cong(Maybe<Bk.Def>, Maybe<Bk.Def>, x => Def.swapped(rs, x), Ev.Book.get(es, k), Some{Bk.Def{k, T, v, o}}, at.first(es, h, i, Bk.Def{k, T, v, o}, g))),
        body.sound(rs, v)}}}}},
        swapped.go(r, more, js, es, h, tail, 1n+i, K.p2.snd({List.get(&2, Bk.Def, es, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, {Skip(1n+i, es) == tail : List<&2, Bk.Def>}, sk))}

# FACT: the book that the gate checks, Book.order of Book.swap, is es with the calls of rules swapped,
# when es has each name once (as the solver asks of it)
def swapped(+r: Sw.Rule, +more: List<&2, Sw.Rule>, +js: List<&2, List<&2, Word(8n)>>, +es: List<&2, Bk.Def>, +h: {Fx.Defs.are_new(es, Nm.Trie.empty{}) == True{} : Bool}) ->
  Sw.Defs.Swapped(Con{r, more}, F.Book.order(js, F.Book.swap(Con{r, more}, es)), es):
  swapped.go(r, more, js, es, h, es, 0n, {==})

# Rules
# -----

def keep.held(b: Bool, +ds: List<&2, Bk.Def>, +r: Sw.Rule, -rs: List<&2, Sw.Rule>, eb: {Sw.Rule.is_held(ds, r) == b : Bool}, ih: {Sw.Rules.are_held(ds, rs) == True{} : Bool}) ->
  {Sw.Rules.are_held(ds, F.Rules.put(F.Rule.keep(b, r), rs)) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, Sw.Rule.is_held(ds, r), True{}, eb) : {Bool.and(_, Sw.Rules.are_held(ds, rs)) == True{} : Bool}
      %Equal.sym(Bool, Sw.Rules.are_held(ds, rs), True{}, ih) : {Bool.and(True{}, _) == True{} : Bool}
      {==}
    case False{}:
      ih

def held.of(m: Maybe<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, ih: {Sw.Rules.are_held(ds, rs) == True{} : Bool}) -> {Sw.Rules.are_held(ds, F.Rules.put(F.Rule.held(ds, m), rs)) == True{} : Bool}:
  match m:
    case Some{+r}:
      keep.held(Sw.Rule.is_held(ds, r), ds, r, rs, {==}, ih)
    case None{}:
      ih

# FACT: the rules that Rules.of reads pass their test
def rules.held(+ds: List<&2, Bk.Def>, ns: List<&2, List<&2, Word(8n)>>) -> {Sw.Rules.are_held(ds, F.Rules.of(ds, ns)) == True{} : Bool}:
  match ns:
    case Nil{}:
      {==}
    case Con{+n, +rest}:
      held.of(F.Rule.law(ds, n, Ev.Book.get(ds, n)), ds, F.Rules.of(ds, rest), rules.held(ds, rest))
