import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../../Compiler/Prims/proofs/kit.bend as Pk
import ../impl.bend as Th
import ./par.bend as P
import ./meta_par.bend as MP

# Confluence
# ==========
#
# bend/bend2/bendtt.lean, S2: Takahashi's complete development (dev, triangle), the strip
# lemma, the diamond property and confluence. The book and the terms that a result holds are
# values. The cases of the rules are made by a script from a table of the rules.

# The complete development
# ------------------------

def Dev.if(b: Bool, x: Bk.Term, y: Bk.Term) -> Bk.Term:
  match b:
    case True{}:
      x
    case False{}:
      y

def Dev.ref(m: Maybe<Bk.Def>, k: List<&2, Word(8n)>) -> Bk.Term:
  match m:
    case None{}:
      Bk.Term.Ref{k}
    case Some{Bk.Def{_, _, +v, _}}:
      Dev.if(Th.Term.is_closed(v, 0n), v, Bk.Term.Ref{k})

def Dev.beta(q: Bk.Quan, df: Bk.Term, dx: Bk.Term) -> Bk.Term:
  match df:
    case Bk.Term.Lam{_, g}:
      Ev.Term.inst(g, dx)
    case o:
      Bk.Term.App{q, o, dx}

def Dev.split(+q: Bk.Quan, r: Bk.Quan, df: Bk.Term, da: Bk.Term, db: Bk.Term) -> Bk.Term:
  match df:
    case Bk.Term.Prj{h}:
      Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, da}, db}
    case o:
      Bk.Term.App{q, o, Bk.Term.Tup{r, da, db}}

def Dev.prj(q: Bk.Quan, df: Bk.Term, dx: Bk.Term) -> Bk.Term:
  match dx:
    case Bk.Term.Tup{r, a, b}:
      Dev.split(q, r, df, a, b)
    case o:
      Bk.Term.App{q, df, o}

def Dev.case(q: Bk.Quan, +j: List<&2, Word(8n)>, df: Bk.Term) -> Bk.Term:
  match df:
    case Bk.Term.Mat{k, h, m}:
      Dev.if(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, m, Bk.Term.Lab{j}})
    case o:
      Bk.Term.App{q, o, Bk.Term.Lab{j}}

def Dev.prjx(q: Bk.Quan, df: Bk.Term, x: Bk.Term, dx: Bk.Term) -> Bk.Term:
  match x:
    case Bk.Term.Tup{_, _, _}:
      Dev.prj(q, df, dx)
    case _:
      Bk.Term.App{q, df, dx}

def Dev.mat(q: Bk.Quan, df: Bk.Term, x: Bk.Term, dx: Bk.Term) -> Bk.Term:
  match x:
    case Bk.Term.Lab{j}:
      Dev.case(q, j, df)
    case _:
      Bk.Term.App{q, df, dx}

# the development of an application, from the developments of its parts
def Dev.app(q: Bk.Quan, f: Bk.Term, x: Bk.Term, df: Bk.Term, dx: Bk.Term) -> Bk.Term:
  match f:
    case Bk.Term.Lam{_, _}:
      Dev.beta(q, df, dx)
    case Bk.Term.Prj{_}:
      Dev.prjx(q, df, x, dx)
    case Bk.Term.Mat{_, _, _}:
      Dev.mat(q, df, x, dx)
    case _:
      Bk.Term.App{q, df, dx}

def Dev.rwt(e: Bk.Term, de: Bk.Term, dP: Bk.Term, df: Bk.Term) -> Bk.Term:
  match e:
    case Bk.Term.Rfl{}:
      df
    case _:
      Bk.Term.Rwt{de, dP, df}

# each redex of t, at once (Lean: Term.dev)
def dev(+ds: List<&2, Bk.Def>, t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Var{i}:
      Bk.Term.Var{i}
    case Bk.Term.Ref{+k}:
      Dev.ref(Ev.Book.get(ds, k), k)
    case Bk.Term.Ann{x, _}:
      dev(ds, x)
    case Bk.Term.Let{_, v, f}:
      Ev.Term.inst(dev(ds, f), dev(ds, v))
    case Bk.Term.Typ{q}:
      Bk.Term.Typ{dev(ds, q)}
    case Bk.Term.Min{a, b}:
      Th.Term.qmin(dev(ds, a), dev(ds, b))
    case Bk.Term.All{q, A, B}:
      Bk.Term.All{q, dev(ds, A), dev(ds, B)}
    case Bk.Term.Lam{q, f}:
      Bk.Term.Lam{Th.Quan.lin(q), dev(ds, f)}
    case Bk.Term.App{q, +f, +x}:
      Dev.app(q, f, x, dev(ds, f), dev(ds, x))
    case Bk.Term.Sig{q, A, B}:
      Bk.Term.Sig{q, dev(ds, A), dev(ds, B)}
    case Bk.Term.Tup{q, a, b}:
      Bk.Term.Tup{q, dev(ds, a), dev(ds, b)}
    case Bk.Term.Prj{h}:
      Bk.Term.Prj{dev(ds, h)}
    case Bk.Term.Enu{ks}:
      Bk.Term.Enu{ks}
    case Bk.Term.Lab{k}:
      Bk.Term.Lab{k}
    case Bk.Term.Mat{k, h, m}:
      Bk.Term.Mat{k, dev(ds, h), dev(ds, m)}
    case Bk.Term.Efq{}:
      Bk.Term.Efq{}
    case Bk.Term.Eql{a, b, A}:
      Bk.Term.Eql{dev(ds, a), dev(ds, b), dev(ds, A)}
    case Bk.Term.Rfl{}:
      Bk.Term.Rfl{}
    case Bk.Term.Rwt{+e, P, f}:
      Dev.rwt(e, dev(ds, e), dev(ds, P), dev(ds, f))

# A step from a known form
# ------------------------

def Is.lam(t: Bk.Term) -> Type:
  match t:
    case Bk.Term.Lam{_, _}:
      Unit
    case _:
      Empty

def Is.prj(t: Bk.Term) -> Type:
  match t:
    case Bk.Term.Prj{_}:
      Unit
    case _:
      Empty

def Is.tup(t: Bk.Term) -> Type:
  match t:
    case Bk.Term.Tup{_, _, _}:
      Unit
    case _:
      Empty

def Is.mat(t: Bk.Term) -> Type:
  match t:
    case Bk.Term.Mat{_, _, _}:
      Unit
    case _:
      Empty

def Is.lab(t: Bk.Term) -> Type:
  match t:
    case Bk.Term.Lab{_}:
      Unit
    case _:
      Empty

def Un.lam(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Lam{_, f}:
      f
    case o:
      o

def Un.prj(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Prj{h}:
      h
    case o:
      o

def Un.tup.q(t: Bk.Term) -> Bk.Quan:
  match t:
    case Bk.Term.Tup{q, _, _}:
      q
    case o:
      Bk.Quan.Q0{}

def Un.tup.a(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, a, _}:
      a
    case o:
      o

def Un.tup.b(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, _, b}:
      b
    case o:
      o

def Un.mat.k(t: Bk.Term) -> List<&2, Word(8n)>:
  match t:
    case Bk.Term.Mat{k, _, _}:
      k
    case o:
      Nil{}

def Un.mat.h(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Mat{_, h, _}:
      h
    case o:
      o

def Un.mat.m(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Mat{_, _, m}:
      m
    case o:
      o

def Un.lab(t: Bk.Term) -> List<&2, Word(8n)>:
  match t:
    case Bk.Term.Lab{k}:
      k
    case o:
      Nil{}

type InvLam<-ds: List<&2, Bk.Def>, -g: Bk.Term, -u: Bk.Term> is Type:
  InvLam{p: Bk.Quan, G: Bk.Term, pg: Th.Par<ds, g, G>, e: {u == Bk.Term.Lam{p, G} : Bk.Term}}

type InvPrj<-ds: List<&2, Bk.Def>, -h: Bk.Term, -u: Bk.Term> is Type:
  InvPrj{H: Bk.Term, ph: Th.Par<ds, h, H>, e: {u == Bk.Term.Prj{H} : Bk.Term}}

type InvTup<-ds: List<&2, Bk.Def>, -r: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -u: Bk.Term> is Type:
  InvTup{A: Bk.Term, B: Bk.Term, pa: Th.Par<ds, a, A>, pb: Th.Par<ds, b, B>, e: {u == Bk.Term.Tup{r, A, B} : Bk.Term}}

type InvMat<-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -h: Bk.Term, -m: Bk.Term, -u: Bk.Term> is Type:
  InvMat{H: Bk.Term, M: Bk.Term, ph: Th.Par<ds, h, H>, pm: Th.Par<ds, m, M>, e: {u == Bk.Term.Mat{k, H, M} : Bk.Term}}
