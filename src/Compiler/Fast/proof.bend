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
import ../shared/wasm/kit.bend as K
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
