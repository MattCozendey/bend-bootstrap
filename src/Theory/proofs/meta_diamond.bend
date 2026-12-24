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

def Inv.lam(-ds: List<&2, Bk.Def>, -q0: Bk.Quan, -g: Bk.Term, -u: Bk.Term, p: Th.Par<ds, Bk.Term.Lam{q0, g}, u>) -> InvLam<ds, g, u>:
  match p:
    case Th.Par.var{+y_i, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.ref{+y_k, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.ann{+y_x, +y_x2, +y_T, +y_T2, y_px, y_pT, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.lett{+y_q, +y_v, +y_v2, +y_f, +y_f2, y_pv, y_pf, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.typ{+y_q, +y_q2, y_pq, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.min{+y_a, +y_a2, +y_b, +y_b2, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.all{+y_q, +y_A, +y_A2, +y_B, +y_B2, y_pA, y_pB, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.lam{+y_q, +y_p, +y_f, +y_f2, y_pf, +y_ep, +y_et, +y_eu}:
      InvLam{y_p, y_f2, (%Equal.cong(Bk.Term, Bk.Term, s => Un.lam(s), Bk.Term.Lam{y_q, y_f}, Bk.Term.Lam{q0, g}, Equal.sym(Bk.Term, Bk.Term.Lam{q0, g}, Bk.Term.Lam{y_q, y_f}, y_et)) : Th.Par<ds, _, y_f2>; y_pf), y_eu}
    case Th.Par.app{+y_q, +y_f, +y_f2, +y_x, +y_x2, y_pf, y_px, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.sig{+y_q, +y_A, +y_A2, +y_B, +y_B2, y_pA, y_pB, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.tup{+y_q, +y_a, +y_a2, +y_b, +y_b2, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.prj{+y_h, +y_h2, y_ph, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.enu{+y_ks, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.lab{+y_k, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.mat{+y_k, +y_h, +y_h2, +y_m, +y_m2, y_ph, y_pm, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.efq{+y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.eql{+y_a, +y_a2, +y_b, +y_b2, +y_T, +y_T2, y_pa, y_pb, y_pT, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.rfl{+y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.rwt{+y_e, +y_e2, +y_P, +y_P2, +y_f, +y_f2, y_pe, y_pP, y_pf, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.delta{+y_k, +y_n, +y_T, +y_o, +y_eg, +y_ec, +y_et}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.unann{+y_x, +y_T, y_px, +y_et}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.unlet{+y_q, +y_v, +y_v2, +y_f, +y_f2, y_pv, y_pf, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.beta{+y_q, +y_p, +y_f, +y_f2, +y_x, +y_x2, y_pf, y_px, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.split{+y_q, +y_r, +y_h, +y_h2, +y_a, +y_a2, +y_b, +y_b2, y_ph, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.hit{+y_q, +y_k, +y_h, +y_m, y_ph, +y_et}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.miss{+y_q, +y_j, +y_k, +y_h, +y_m, +y_m2, y_pm, +y_ne, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.cast{+y_P, +y_f, y_pf, +y_et}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))
    case Th.Par.meet{+y_a, +y_a2, +y_b, +y_b2, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd(InvLam<ds, g, u>, (%y_et : Is.lam(_); Unit{} : Empty))

def Inv.prj(-ds: List<&2, Bk.Def>, -h: Bk.Term, -u: Bk.Term, p: Th.Par<ds, Bk.Term.Prj{h}, u>) -> InvPrj<ds, h, u>:
  match p:
    case Th.Par.var{+y_i, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.ref{+y_k, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.ann{+y_x, +y_x2, +y_T, +y_T2, y_px, y_pT, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.lett{+y_q, +y_v, +y_v2, +y_f, +y_f2, y_pv, y_pf, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.typ{+y_q, +y_q2, y_pq, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.min{+y_a, +y_a2, +y_b, +y_b2, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.all{+y_q, +y_A, +y_A2, +y_B, +y_B2, y_pA, y_pB, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.lam{+y_q, +y_p, +y_f, +y_f2, y_pf, +y_ep, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.app{+y_q, +y_f, +y_f2, +y_x, +y_x2, y_pf, y_px, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.sig{+y_q, +y_A, +y_A2, +y_B, +y_B2, y_pA, y_pB, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.tup{+y_q, +y_a, +y_a2, +y_b, +y_b2, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.prj{+y_h, +y_h2, y_ph, +y_et, +y_eu}:
      InvPrj{y_h2, (%Equal.cong(Bk.Term, Bk.Term, s => Un.prj(s), Bk.Term.Prj{y_h}, Bk.Term.Prj{h}, Equal.sym(Bk.Term, Bk.Term.Prj{h}, Bk.Term.Prj{y_h}, y_et)) : Th.Par<ds, _, y_h2>; y_ph), y_eu}
    case Th.Par.enu{+y_ks, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.lab{+y_k, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.mat{+y_k, +y_h, +y_h2, +y_m, +y_m2, y_ph, y_pm, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.efq{+y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.eql{+y_a, +y_a2, +y_b, +y_b2, +y_T, +y_T2, y_pa, y_pb, y_pT, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.rfl{+y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.rwt{+y_e, +y_e2, +y_P, +y_P2, +y_f, +y_f2, y_pe, y_pP, y_pf, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.delta{+y_k, +y_n, +y_T, +y_o, +y_eg, +y_ec, +y_et}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.unann{+y_x, +y_T, y_px, +y_et}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.unlet{+y_q, +y_v, +y_v2, +y_f, +y_f2, y_pv, y_pf, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.beta{+y_q, +y_p, +y_f, +y_f2, +y_x, +y_x2, y_pf, y_px, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.split{+y_q, +y_r, +y_h, +y_h2, +y_a, +y_a2, +y_b, +y_b2, y_ph, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.hit{+y_q, +y_k, +y_h, +y_m, y_ph, +y_et}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.miss{+y_q, +y_j, +y_k, +y_h, +y_m, +y_m2, y_pm, +y_ne, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.cast{+y_P, +y_f, y_pf, +y_et}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))
    case Th.Par.meet{+y_a, +y_a2, +y_b, +y_b2, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd(InvPrj<ds, h, u>, (%y_et : Is.prj(_); Unit{} : Empty))

def Inv.tup(-ds: List<&2, Bk.Def>, -r: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -u: Bk.Term, p: Th.Par<ds, Bk.Term.Tup{r, a, b}, u>) -> InvTup<ds, r, a, b, u>:
  match p:
    case Th.Par.var{+y_i, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.ref{+y_k, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.ann{+y_x, +y_x2, +y_T, +y_T2, y_px, y_pT, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.lett{+y_q, +y_v, +y_v2, +y_f, +y_f2, y_pv, y_pf, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.typ{+y_q, +y_q2, y_pq, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.min{+y_a, +y_a2, +y_b, +y_b2, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.all{+y_q, +y_A, +y_A2, +y_B, +y_B2, y_pA, y_pB, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.lam{+y_q, +y_p, +y_f, +y_f2, y_pf, +y_ep, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.app{+y_q, +y_f, +y_f2, +y_x, +y_x2, y_pf, y_px, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.sig{+y_q, +y_A, +y_A2, +y_B, +y_B2, y_pA, y_pB, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.tup{+y_q, +y_a, +y_a2, +y_b, +y_b2, y_pa, y_pb, +y_et, +y_eu}:
      InvTup{y_a2, y_b2, (%Equal.cong(Bk.Term, Bk.Term, s => Un.tup.a(s), Bk.Term.Tup{y_q, y_a, y_b}, Bk.Term.Tup{r, a, b}, Equal.sym(Bk.Term, Bk.Term.Tup{r, a, b}, Bk.Term.Tup{y_q, y_a, y_b}, y_et)) : Th.Par<ds, _, y_a2>; y_pa), (%Equal.cong(Bk.Term, Bk.Term, s => Un.tup.b(s), Bk.Term.Tup{y_q, y_a, y_b}, Bk.Term.Tup{r, a, b}, Equal.sym(Bk.Term, Bk.Term.Tup{r, a, b}, Bk.Term.Tup{y_q, y_a, y_b}, y_et)) : Th.Par<ds, _, y_b2>; y_pb), (%Equal.cong(Bk.Term, Bk.Quan, s => Un.tup.q(s), Bk.Term.Tup{y_q, y_a, y_b}, Bk.Term.Tup{r, a, b}, Equal.sym(Bk.Term, Bk.Term.Tup{r, a, b}, Bk.Term.Tup{y_q, y_a, y_b}, y_et)) : {u == Bk.Term.Tup{_, y_a2, y_b2} : Bk.Term}; y_eu)}
    case Th.Par.prj{+y_h, +y_h2, y_ph, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.enu{+y_ks, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.lab{+y_k, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.mat{+y_k, +y_h, +y_h2, +y_m, +y_m2, y_ph, y_pm, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.efq{+y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.eql{+y_a, +y_a2, +y_b, +y_b2, +y_T, +y_T2, y_pa, y_pb, y_pT, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.rfl{+y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.rwt{+y_e, +y_e2, +y_P, +y_P2, +y_f, +y_f2, y_pe, y_pP, y_pf, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.delta{+y_k, +y_n, +y_T, +y_o, +y_eg, +y_ec, +y_et}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.unann{+y_x, +y_T, y_px, +y_et}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.unlet{+y_q, +y_v, +y_v2, +y_f, +y_f2, y_pv, y_pf, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.beta{+y_q, +y_p, +y_f, +y_f2, +y_x, +y_x2, y_pf, y_px, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.split{+y_q, +y_r, +y_h, +y_h2, +y_a, +y_a2, +y_b, +y_b2, y_ph, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.hit{+y_q, +y_k, +y_h, +y_m, y_ph, +y_et}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.miss{+y_q, +y_j, +y_k, +y_h, +y_m, +y_m2, y_pm, +y_ne, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.cast{+y_P, +y_f, y_pf, +y_et}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))
    case Th.Par.meet{+y_a, +y_a2, +y_b, +y_b2, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd(InvTup<ds, r, a, b, u>, (%y_et : Is.tup(_); Unit{} : Empty))

def Inv.mat(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -h: Bk.Term, -m: Bk.Term, -u: Bk.Term, p: Th.Par<ds, Bk.Term.Mat{k, h, m}, u>) -> InvMat<ds, k, h, m, u>:
  match p:
    case Th.Par.var{+y_i, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.ref{+y_k, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.ann{+y_x, +y_x2, +y_T, +y_T2, y_px, y_pT, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.lett{+y_q, +y_v, +y_v2, +y_f, +y_f2, y_pv, y_pf, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.typ{+y_q, +y_q2, y_pq, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.min{+y_a, +y_a2, +y_b, +y_b2, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.all{+y_q, +y_A, +y_A2, +y_B, +y_B2, y_pA, y_pB, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.lam{+y_q, +y_p, +y_f, +y_f2, y_pf, +y_ep, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.app{+y_q, +y_f, +y_f2, +y_x, +y_x2, y_pf, y_px, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.sig{+y_q, +y_A, +y_A2, +y_B, +y_B2, y_pA, y_pB, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.tup{+y_q, +y_a, +y_a2, +y_b, +y_b2, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.prj{+y_h, +y_h2, y_ph, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.enu{+y_ks, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.lab{+y_k, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.mat{+y_k, +y_h, +y_h2, +y_m, +y_m2, y_ph, y_pm, +y_et, +y_eu}:
      InvMat{y_h2, y_m2, (%Equal.cong(Bk.Term, Bk.Term, s => Un.mat.h(s), Bk.Term.Mat{y_k, y_h, y_m}, Bk.Term.Mat{k, h, m}, Equal.sym(Bk.Term, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{y_k, y_h, y_m}, y_et)) : Th.Par<ds, _, y_h2>; y_ph), (%Equal.cong(Bk.Term, Bk.Term, s => Un.mat.m(s), Bk.Term.Mat{y_k, y_h, y_m}, Bk.Term.Mat{k, h, m}, Equal.sym(Bk.Term, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{y_k, y_h, y_m}, y_et)) : Th.Par<ds, _, y_m2>; y_pm), (%Equal.cong(Bk.Term, List<&2, Word(8n)>, s => Un.mat.k(s), Bk.Term.Mat{y_k, y_h, y_m}, Bk.Term.Mat{k, h, m}, Equal.sym(Bk.Term, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{y_k, y_h, y_m}, y_et)) : {u == Bk.Term.Mat{_, y_h2, y_m2} : Bk.Term}; y_eu)}
    case Th.Par.efq{+y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.eql{+y_a, +y_a2, +y_b, +y_b2, +y_T, +y_T2, y_pa, y_pb, y_pT, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.rfl{+y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.rwt{+y_e, +y_e2, +y_P, +y_P2, +y_f, +y_f2, y_pe, y_pP, y_pf, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.delta{+y_k, +y_n, +y_T, +y_o, +y_eg, +y_ec, +y_et}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.unann{+y_x, +y_T, y_px, +y_et}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.unlet{+y_q, +y_v, +y_v2, +y_f, +y_f2, y_pv, y_pf, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.beta{+y_q, +y_p, +y_f, +y_f2, +y_x, +y_x2, y_pf, y_px, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.split{+y_q, +y_r, +y_h, +y_h2, +y_a, +y_a2, +y_b, +y_b2, y_ph, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.hit{+y_q, +y_k, +y_h, +y_m, y_ph, +y_et}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.miss{+y_q, +y_j, +y_k, +y_h, +y_m, +y_m2, y_pm, +y_ne, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.cast{+y_P, +y_f, y_pf, +y_et}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))
    case Th.Par.meet{+y_a, +y_a2, +y_b, +y_b2, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd(InvMat<ds, k, h, m, u>, (%y_et : Is.mat(_); Unit{} : Empty))

def Inv.lab(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -u: Bk.Term, p: Th.Par<ds, Bk.Term.Lab{k}, u>) -> {u == Bk.Term.Lab{k} : Bk.Term}:
  match p:
    case Th.Par.var{+y_i, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.ref{+y_k, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.ann{+y_x, +y_x2, +y_T, +y_T2, y_px, y_pT, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.lett{+y_q, +y_v, +y_v2, +y_f, +y_f2, y_pv, y_pf, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.typ{+y_q, +y_q2, y_pq, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.min{+y_a, +y_a2, +y_b, +y_b2, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.all{+y_q, +y_A, +y_A2, +y_B, +y_B2, y_pA, y_pB, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.lam{+y_q, +y_p, +y_f, +y_f2, y_pf, +y_ep, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.app{+y_q, +y_f, +y_f2, +y_x, +y_x2, y_pf, y_px, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.sig{+y_q, +y_A, +y_A2, +y_B, +y_B2, y_pA, y_pB, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.tup{+y_q, +y_a, +y_a2, +y_b, +y_b2, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.prj{+y_h, +y_h2, y_ph, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.enu{+y_ks, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.lab{+y_k, +y_et, +y_eu}:
      (%Equal.cong(Bk.Term, List<&2, Word(8n)>, s => Un.lab(s), Bk.Term.Lab{y_k}, Bk.Term.Lab{k}, Equal.sym(Bk.Term, Bk.Term.Lab{k}, Bk.Term.Lab{y_k}, y_et)) : {u == Bk.Term.Lab{_} : Bk.Term}; y_eu)
    case Th.Par.mat{+y_k, +y_h, +y_h2, +y_m, +y_m2, y_ph, y_pm, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.efq{+y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.eql{+y_a, +y_a2, +y_b, +y_b2, +y_T, +y_T2, y_pa, y_pb, y_pT, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.rfl{+y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.rwt{+y_e, +y_e2, +y_P, +y_P2, +y_f, +y_f2, y_pe, y_pP, y_pf, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.delta{+y_k, +y_n, +y_T, +y_o, +y_eg, +y_ec, +y_et}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.unann{+y_x, +y_T, y_px, +y_et}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.unlet{+y_q, +y_v, +y_v2, +y_f, +y_f2, y_pv, y_pf, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.beta{+y_q, +y_p, +y_f, +y_f2, +y_x, +y_x2, y_pf, y_px, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.split{+y_q, +y_r, +y_h, +y_h2, +y_a, +y_a2, +y_b, +y_b2, y_ph, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.hit{+y_q, +y_k, +y_h, +y_m, y_ph, +y_et}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.miss{+y_q, +y_j, +y_k, +y_h, +y_m, +y_m2, y_pm, +y_ne, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.cast{+y_P, +y_f, y_pf, +y_et}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))
    case Th.Par.meet{+y_a, +y_a2, +y_b, +y_b2, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Lab{k} : Bk.Term}, (%y_et : Is.lab(_); Unit{} : Empty))


# The triangle
# ------------

def Tri.beta(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +p: Bk.Quan, +g2: Bk.Term, +x2: Bk.Term, -DF: Bk.Term, +DX: Bk.Term, i: InvLam<ds, g2, DF>, ihx: Th.Par<ds, x2, DX>) -> Th.Par<ds, Bk.Term.App{q, Bk.Term.Lam{p, g2}, x2}, Dev.beta(q, DF, DX)>:
  match i:
    case InvLam{+p2, +G, pg, e}:
      %Equal.sym(Bk.Term, DF, Bk.Term.Lam{p2, G}, e) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Lam{p, g2}, x2}, Dev.beta(q, _, DX)>
      Th.Par.beta{q, p, g2, G, x2, DX, pg, ihx, {==}, {==}}

def Tri.split(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +r: Bk.Quan, +h2: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, -DF: Bk.Term, -DX: Bk.Term, i1: InvPrj<ds, h2, DF>, i2: InvTup<ds, r, a2, b2, DX>) -> Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, Bk.Term.Tup{r, a2, b2}}, Dev.prj(q, DF, DX)>:
  match i1 i2:
    case InvPrj{+H, ph, e1} InvTup{+A, +B, pa, pb, e2}:
      %Equal.sym(Bk.Term, DF, Bk.Term.Prj{H}, e1) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, Bk.Term.Tup{r, a2, b2}}, Dev.prj(q, _, DX)>
      %Equal.sym(Bk.Term, DX, Bk.Term.Tup{r, A, B}, e2) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, Bk.Term.Tup{r, a2, b2}}, Dev.prj(q, Bk.Term.Prj{H}, _)>
      Th.Par.split{q, r, h2, H, a2, A, b2, B, ph, pa, pb, {==}, {==}}

def Tri.case.if(b: Bool, -ds: List<&2, Bk.Def>, +q: Bk.Quan, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h2: Bk.Term, +m2: Bk.Term, +H: Bk.Term, +M: Bk.Term, ph: Th.Par<ds, h2, H>, pm: Th.Par<ds, m2, M>, +hb: {b == Sd.Name.is_eq(j, k) : Bool}) -> Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, Bk.Term.Lab{j}}, Dev.if(b, H, Bk.Term.App{q, M, Bk.Term.Lab{j}})>:
  match b:
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, j, k, Pk.name.eq(j, k, Equal.sym(Bool, True{}, Sd.Name.is_eq(j, k), hb))) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, Bk.Term.Lab{_}}, H>
      Th.Par.hit{q, k, h2, m2, ph, {==}}
    case False{}:
      Th.Par.miss{q, j, k, h2, m2, M, pm, Equal.sym(Bool, False{}, Sd.Name.is_eq(j, k), hb), {==}, {==}}

def Tri.case(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h2: Bk.Term, +m2: Bk.Term, -DF: Bk.Term, i: InvMat<ds, k, h2, m2, DF>) -> Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, Bk.Term.Lab{j}}, Dev.case(q, j, DF)>:
  match i:
    case InvMat{+H, +M, ph, pm, e}:
      %Equal.sym(Bk.Term, DF, Bk.Term.Mat{k, H, M}, e) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, Bk.Term.Lab{j}}, Dev.case(q, j, _)>
      Tri.case.if(Sd.Name.is_eq(j, k), ds, q, j, k, h2, m2, H, M, ph, pm, {==})

def Tri.ref.if(b: Bool, -ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, e: {Some{Bk.Def{n, T, v, o}} == Ev.Book.get(ds, k) : Maybe<Bk.Def>}, hb: {b == Th.Term.is_closed(v, 0n) : Bool}) -> Th.Par<ds, Bk.Term.Ref{k}, Dev.if(b, v, Bk.Term.Ref{k})>:
  match b:
    case True{}:
      Th.Par.delta{k, n, T, o, Equal.sym(Maybe<Bk.Def>, Some{Bk.Def{n, T, v, o}}, Ev.Book.get(ds, k), e), Equal.sym(Bool, True{}, Th.Term.is_closed(v, 0n), hb), {==}}
    case False{}:
      Th.Par.ref{k, {==}, {==}}

def Tri.ref(-ds: List<&2, Bk.Def>, m: Maybe<Bk.Def>, +k: List<&2, Word(8n)>, e: {m == Ev.Book.get(ds, k) : Maybe<Bk.Def>}) -> Th.Par<ds, Bk.Term.Ref{k}, Dev.ref(m, k)>:
  match m:
    case None{}:
      Th.Par.ref{k, {==}, {==}}
    case Some{Bk.Def{+n, +T, +v, +o}}:
      Tri.ref.if(Th.Term.is_closed(v, 0n), ds, k, n, T, v, o, e, {==})

def Tri.same(-ds: List<&2, Bk.Def>, -u: Bk.Term, g: MP.Got<u>) -> Th.Par<ds, u, u>:
  match g:
    case MP.Got{+v, e}:
      %e : Th.Par<ds, _, _>
      P.refl(ds, v)

def Tri.lams(p: Bk.Quan, q: Bk.Quan, ep: {Th.Quan.lams_as(p, q) == True{} : Bool}) -> {Th.Quan.lams_as(Th.Quan.lin(q), p) == True{} : Bool}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.ff({Th.Quan.lams_as(Th.Quan.lin(Bk.Quan.Q1{}), Bk.Quan.Q0{}) == True{} : Bool}, ep)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.ff({Th.Quan.lams_as(Th.Quan.lin(Bk.Quan.Q2{}), Bk.Quan.Q0{}) == True{} : Bool}, ep)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.ff({Th.Quan.lams_as(Th.Quan.lin(Bk.Quan.Q0{}), Bk.Quan.Q1{}) == True{} : Bool}, ep)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.ff({Th.Quan.lams_as(Th.Quan.lin(Bk.Quan.Q0{}), Bk.Quan.Q2{}) == True{} : Bool}, ep)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K.ff({Th.Quan.lams_as(Th.Quan.lin(Bk.Quan.Q1{}), Bk.Quan.Q2{}) == True{} : Bool}, ep)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

# the meets of two steps make a step (Lean: qmin_par)
def qmin_par(-ds: List<&2, Bk.Def>, +a: Bk.Term, +A: Bk.Term, +b: Bk.Term, +B: Bk.Term, pa: Th.Par<ds, a, A>, pb: Th.Par<ds, b, B>, v: MP.QV<a, b>) -> Th.Par<ds, Th.Term.qmin(a, b), Th.Term.qmin(A, B)>:
  match v:
    case MP.QV.l2{+ea}:
      %ea : Th.Par<ds, Th.Term.qmin(_, b), Th.Term.qmin(A, B)>
      %Equal.sym(Bk.Term, A, Th.Term.quan(Bk.Quan.Q2{}), Inv.lab(ds, Ev.Quan.name(Bk.Quan.Q2{}), A, (%Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q2{}), a, ea) : Th.Par<ds, _, A>; pa))) : Th.Par<ds, b, Th.Term.qmin(_, B)>
      pb
    case MP.QV.r2{+eb}:
      %eb : Th.Par<ds, Th.Term.qmin(a, _), Th.Term.qmin(A, B)>
      %Equal.sym(Bk.Term, B, Th.Term.quan(Bk.Quan.Q2{}), Inv.lab(ds, Ev.Quan.name(Bk.Quan.Q2{}), B, (%Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q2{}), b, eb) : Th.Par<ds, _, B>; pb))) : Th.Par<ds, Th.Term.qmin(a, Th.Term.quan(Bk.Quan.Q2{})), Th.Term.qmin(A, _)>
      %MP.qmin_r2(a) : Th.Par<ds, _, Th.Term.qmin(A, Th.Term.quan(Bk.Quan.Q2{}))>
      %MP.qmin_r2(A) : Th.Par<ds, a, _>
      pa
    case MP.QV.l0{+ea}:
      %ea : Th.Par<ds, Th.Term.qmin(_, b), Th.Term.qmin(A, B)>
      %Equal.sym(Bk.Term, A, Th.Term.quan(Bk.Quan.Q0{}), Inv.lab(ds, Ev.Quan.name(Bk.Quan.Q0{}), A, (%Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q0{}), a, ea) : Th.Par<ds, _, A>; pa))) : Th.Par<ds, Th.Term.qmin(Th.Term.quan(Bk.Quan.Q0{}), b), Th.Term.qmin(_, B)>
      %MP.qmin_l0(b) : Th.Par<ds, _, Th.Term.qmin(Th.Term.quan(Bk.Quan.Q0{}), B)>
      %MP.qmin_l0(B) : Th.Par<ds, Th.Term.quan(Bk.Quan.Q0{}), _>
      Th.Par.lab{Ev.Quan.name(Bk.Quan.Q0{}), {==}, {==}}
    case MP.QV.r0{+eb}:
      %eb : Th.Par<ds, Th.Term.qmin(a, _), Th.Term.qmin(A, B)>
      %Equal.sym(Bk.Term, B, Th.Term.quan(Bk.Quan.Q0{}), Inv.lab(ds, Ev.Quan.name(Bk.Quan.Q0{}), B, (%Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q0{}), b, eb) : Th.Par<ds, _, B>; pb))) : Th.Par<ds, Th.Term.qmin(a, Th.Term.quan(Bk.Quan.Q0{})), Th.Term.qmin(A, _)>
      %MP.qmin_r0(a) : Th.Par<ds, _, Th.Term.qmin(A, Th.Term.quan(Bk.Quan.Q0{}))>
      %MP.qmin_r0(A) : Th.Par<ds, Th.Term.quan(Bk.Quan.Q0{}), _>
      Th.Par.lab{Ev.Quan.name(Bk.Quan.Q0{}), {==}, {==}}
    case MP.QV.b1{+ea, +eb}:
      %ea : Th.Par<ds, Th.Term.qmin(_, b), Th.Term.qmin(A, B)>
      %eb : Th.Par<ds, Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), _), Th.Term.qmin(A, B)>
      %Equal.sym(Bk.Term, A, Th.Term.quan(Bk.Quan.Q1{}), Inv.lab(ds, Ev.Quan.name(Bk.Quan.Q1{}), A, (%Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q1{}), a, ea) : Th.Par<ds, _, A>; pa))) : Th.Par<ds, Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), Th.Term.quan(Bk.Quan.Q1{})), Th.Term.qmin(_, B)>
      %Equal.sym(Bk.Term, B, Th.Term.quan(Bk.Quan.Q1{}), Inv.lab(ds, Ev.Quan.name(Bk.Quan.Q1{}), B, (%Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q1{}), b, eb) : Th.Par<ds, _, B>; pb))) : Th.Par<ds, Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), Th.Term.quan(Bk.Quan.Q1{})), Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), _)>
      Th.Par.lab{Ev.Quan.name(Bk.Quan.Q1{}), {==}, {==}}
    case MP.QV.min{e}:
      %e : Th.Par<ds, _, Th.Term.qmin(A, B)>
      Th.Par.meet{a, A, b, B, pa, pb, {==}, {==}}

def Tri.prj(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +h2: Bk.Term, -x: Bk.Term, +x2: Bk.Term, +DF: Bk.Term, +DX: Bk.Term, px: MP.Step<ds, x, x2>, ihf: Th.Par<ds, Bk.Term.Prj{h2}, DF>, ihx: Th.Par<ds, x2, DX>) -> Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, x, DX)>:
  match px:
    case MP.Step.var{+z_i, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Var{z_i}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.ref{+z_k, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Ref{z_k}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.ann{+z_x, +z_x2, +z_T, +z_T2, +z_px, +z_pT, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Ann{z_x, z_T}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.lett{+z_q, +z_v, +z_v2, +z_f, +z_f2, +z_pv, +z_pf, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Let{z_q, z_v, z_f}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.typ{+z_q, +z_q2, +z_pq, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Typ{z_q}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.min{+z_a, +z_a2, +z_b, +z_b2, +z_pa, +z_pb, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Min{z_a, z_b}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.all{+z_q, +z_A, +z_A2, +z_B, +z_B2, +z_pA, +z_pB, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.All{z_q, z_A, z_B}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.lam{+z_q, +z_p, +z_f, +z_f2, +z_pf, +z_ep, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Lam{z_q, z_f}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.app{+z_q, +z_f, +z_f2, +z_x, +z_x2, +z_pf, +z_px, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.App{z_q, z_f, z_x}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.sig{+z_q, +z_A, +z_A2, +z_B, +z_B2, +z_pA, +z_pB, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Sig{z_q, z_A, z_B}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.tup{+z_q, +z_a, +z_a2, +z_b, +z_b2, +z_pa, +z_pb, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Tup{z_q, z_a, z_b}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      %Equal.sym(Bk.Term, x2, Bk.Term.Tup{z_q, z_a2, z_b2}, z_eu) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, _}, Dev.prj(q, DF, DX)>
      Tri.split(ds, q, z_q, h2, z_a2, z_b2, DF, DX, Inv.prj(ds, h2, DF, ihf), Inv.tup(ds, z_q, z_a2, z_b2, DX, (%z_eu : Th.Par<ds, _, DX>; ihx)))
    case MP.Step.prj{+z_h, +z_h2, +z_ph, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Prj{z_h}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.enu{+z_ks, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Enu{z_ks}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.lab{+z_k, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Lab{z_k}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.mat{+z_k, +z_h, +z_h2, +z_m, +z_m2, +z_ph, +z_pm, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Mat{z_k, z_h, z_m}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.efq{+z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Efq{}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.eql{+z_a, +z_a2, +z_b, +z_b2, +z_T, +z_T2, +z_pa, +z_pb, +z_pT, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Eql{z_a, z_b, z_T}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.rfl{+z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Rfl{}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.rwt{+z_e, +z_e2, +z_P, +z_P2, +z_f, +z_f2, +z_pe, +z_pP, +z_pf, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Rwt{z_e, z_P, z_f}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.delta{+z_k, +z_n, +z_T, +z_o, +z_eg, +z_ec, +z_et}:
      %Equal.sym(Bk.Term, x, Bk.Term.Ref{z_k}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.unann{+z_x, +z_T, +z_px, +z_et}:
      %Equal.sym(Bk.Term, x, Bk.Term.Ann{z_x, z_T}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.unlet{+z_q, +z_v, +z_v2, +z_f, +z_f2, +z_pv, +z_pf, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Let{z_q, z_v, z_f}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.beta{+z_q, +z_p, +z_f, +z_f2, +z_x, +z_x2, +z_pf, +z_px, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.App{z_q, Bk.Term.Lam{z_p, z_f}, z_x}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.split{+z_q, +z_r, +z_h, +z_h2, +z_a, +z_a2, +z_b, +z_b2, +z_ph, +z_pa, +z_pb, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.App{z_q, Bk.Term.Prj{z_h}, Bk.Term.Tup{z_r, z_a, z_b}}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.hit{+z_q, +z_k, +z_h, +z_m, +z_ph, +z_et}:
      %Equal.sym(Bk.Term, x, Bk.Term.App{z_q, Bk.Term.Mat{z_k, z_h, z_m}, Bk.Term.Lab{z_k}}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.miss{+z_q, +z_j, +z_k, +z_h, +z_m, +z_m2, +z_pm, +z_ne, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.App{z_q, Bk.Term.Mat{z_k, z_h, z_m}, Bk.Term.Lab{z_j}}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.cast{+z_P, +z_f, +z_pf, +z_et}:
      %Equal.sym(Bk.Term, x, Bk.Term.Rwt{Bk.Term.Rfl{}, z_P, z_f}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.meet{+z_a, +z_a2, +z_b, +z_b2, +z_pa, +z_pb, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Min{z_a, z_b}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}

def Tri.mat(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +k: List<&2, Word(8n)>, +h2: Bk.Term, +m2: Bk.Term, -x: Bk.Term, +x2: Bk.Term, +DF: Bk.Term, +DX: Bk.Term, px: MP.Step<ds, x, x2>, ihf: Th.Par<ds, Bk.Term.Mat{k, h2, m2}, DF>, ihx: Th.Par<ds, x2, DX>) -> Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, x, DX)>:
  match px:
    case MP.Step.var{+z_i, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Var{z_i}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.ref{+z_k, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Ref{z_k}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.ann{+z_x, +z_x2, +z_T, +z_T2, +z_px, +z_pT, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Ann{z_x, z_T}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.lett{+z_q, +z_v, +z_v2, +z_f, +z_f2, +z_pv, +z_pf, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Let{z_q, z_v, z_f}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.typ{+z_q, +z_q2, +z_pq, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Typ{z_q}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.min{+z_a, +z_a2, +z_b, +z_b2, +z_pa, +z_pb, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Min{z_a, z_b}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.all{+z_q, +z_A, +z_A2, +z_B, +z_B2, +z_pA, +z_pB, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.All{z_q, z_A, z_B}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.lam{+z_q, +z_p, +z_f, +z_f2, +z_pf, +z_ep, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Lam{z_q, z_f}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.app{+z_q, +z_f, +z_f2, +z_x, +z_x2, +z_pf, +z_px, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.App{z_q, z_f, z_x}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.sig{+z_q, +z_A, +z_A2, +z_B, +z_B2, +z_pA, +z_pB, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Sig{z_q, z_A, z_B}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.tup{+z_q, +z_a, +z_a2, +z_b, +z_b2, +z_pa, +z_pb, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Tup{z_q, z_a, z_b}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.prj{+z_h, +z_h2, +z_ph, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Prj{z_h}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.enu{+z_ks, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Enu{z_ks}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.lab{+z_k, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Lab{z_k}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      %Equal.sym(Bk.Term, x2, Bk.Term.Lab{z_k}, z_eu) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, _}, Dev.case(q, z_k, DF)>
      Tri.case(ds, q, z_k, k, h2, m2, DF, Inv.mat(ds, k, h2, m2, DF, ihf))
    case MP.Step.mat{+z_k, +z_h, +z_h2, +z_m, +z_m2, +z_ph, +z_pm, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Mat{z_k, z_h, z_m}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.efq{+z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Efq{}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.eql{+z_a, +z_a2, +z_b, +z_b2, +z_T, +z_T2, +z_pa, +z_pb, +z_pT, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Eql{z_a, z_b, z_T}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.rfl{+z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Rfl{}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.rwt{+z_e, +z_e2, +z_P, +z_P2, +z_f, +z_f2, +z_pe, +z_pP, +z_pf, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Rwt{z_e, z_P, z_f}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.delta{+z_k, +z_n, +z_T, +z_o, +z_eg, +z_ec, +z_et}:
      %Equal.sym(Bk.Term, x, Bk.Term.Ref{z_k}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.unann{+z_x, +z_T, +z_px, +z_et}:
      %Equal.sym(Bk.Term, x, Bk.Term.Ann{z_x, z_T}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.unlet{+z_q, +z_v, +z_v2, +z_f, +z_f2, +z_pv, +z_pf, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Let{z_q, z_v, z_f}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.beta{+z_q, +z_p, +z_f, +z_f2, +z_x, +z_x2, +z_pf, +z_px, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.App{z_q, Bk.Term.Lam{z_p, z_f}, z_x}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.split{+z_q, +z_r, +z_h, +z_h2, +z_a, +z_a2, +z_b, +z_b2, +z_ph, +z_pa, +z_pb, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.App{z_q, Bk.Term.Prj{z_h}, Bk.Term.Tup{z_r, z_a, z_b}}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.hit{+z_q, +z_k, +z_h, +z_m, +z_ph, +z_et}:
      %Equal.sym(Bk.Term, x, Bk.Term.App{z_q, Bk.Term.Mat{z_k, z_h, z_m}, Bk.Term.Lab{z_k}}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.miss{+z_q, +z_j, +z_k, +z_h, +z_m, +z_m2, +z_pm, +z_ne, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.App{z_q, Bk.Term.Mat{z_k, z_h, z_m}, Bk.Term.Lab{z_j}}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.cast{+z_P, +z_f, +z_pf, +z_et}:
      %Equal.sym(Bk.Term, x, Bk.Term.Rwt{Bk.Term.Rfl{}, z_P, z_f}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.meet{+z_a, +z_a2, +z_b, +z_b2, +z_pa, +z_pb, +z_et, +z_eu}:
      %Equal.sym(Bk.Term, x, Bk.Term.Min{z_a, z_b}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>
      Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}

def Tri.app(+ds: List<&2, Bk.Def>, +q: Bk.Quan, -f: Bk.Term, +f2: Bk.Term, -x: Bk.Term, +x2: Bk.Term, +DF: Bk.Term, +DX: Bk.Term, pf: MP.Step<ds, f, f2>, px: MP.Step<ds, x, x2>, ihf: Th.Par<ds, f2, DF>, ihx: Th.Par<ds, x2, DX>) -> Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, f, x, DF, DX)>:
  match pf:
    case MP.Step.var{+y_i, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.Var{y_i}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.ref{+y_k, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.Ref{y_k}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.ann{+y_x, +y_x2, +y_T, +y_T2, +y_px, +y_pT, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.Ann{y_x, y_T}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.lett{+y_q, +y_v, +y_v2, +y_f, +y_f2, +y_pv, +y_pf, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.Let{y_q, y_v, y_f}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.typ{+y_q, +y_q2, +y_pq, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.Typ{y_q}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.min{+y_a, +y_a2, +y_b, +y_b2, +y_pa, +y_pb, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.Min{y_a, y_b}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.all{+y_q, +y_A, +y_A2, +y_B, +y_B2, +y_pA, +y_pB, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.All{y_q, y_A, y_B}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.lam{+y_q, +y_p, +y_f, +y_f2, +y_pf, +y_ep, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.Lam{y_q, y_f}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      %Equal.sym(Bk.Term, f2, Bk.Term.Lam{y_p, y_f2}, y_eu) : Th.Par<ds, Bk.Term.App{q, _, x2}, Dev.beta(q, DF, DX)>
      Tri.beta(ds, q, y_p, y_f2, x2, DF, DX, Inv.lam(ds, y_p, y_f2, DF, (%y_eu : Th.Par<ds, _, DF>; ihf)), ihx)
    case MP.Step.app{+y_q, +y_f, +y_f2, +y_x, +y_x2, +y_pf, +y_px, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.App{y_q, y_f, y_x}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.sig{+y_q, +y_A, +y_A2, +y_B, +y_B2, +y_pA, +y_pB, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.Sig{y_q, y_A, y_B}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.tup{+y_q, +y_a, +y_a2, +y_b, +y_b2, +y_pa, +y_pb, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.Tup{y_q, y_a, y_b}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.prj{+y_h, +y_h2, +y_ph, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.Prj{y_h}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      %Equal.sym(Bk.Term, f2, Bk.Term.Prj{y_h2}, y_eu) : Th.Par<ds, Bk.Term.App{q, _, x2}, Dev.prjx(q, DF, x, DX)>
      Tri.prj(ds, q, y_h2, x, x2, DF, DX, px, (%y_eu : Th.Par<ds, _, DF>; ihf), ihx)
    case MP.Step.enu{+y_ks, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.Enu{y_ks}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.lab{+y_k, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.Lab{y_k}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.mat{+y_k, +y_h, +y_h2, +y_m, +y_m2, +y_ph, +y_pm, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.Mat{y_k, y_h, y_m}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      %Equal.sym(Bk.Term, f2, Bk.Term.Mat{y_k, y_h2, y_m2}, y_eu) : Th.Par<ds, Bk.Term.App{q, _, x2}, Dev.mat(q, DF, x, DX)>
      Tri.mat(ds, q, y_k, y_h2, y_m2, x, x2, DF, DX, px, (%y_eu : Th.Par<ds, _, DF>; ihf), ihx)
    case MP.Step.efq{+y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.Efq{}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.eql{+y_a, +y_a2, +y_b, +y_b2, +y_T, +y_T2, +y_pa, +y_pb, +y_pT, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.Eql{y_a, y_b, y_T}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.rfl{+y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.Rfl{}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.rwt{+y_e, +y_e2, +y_P, +y_P2, +y_f, +y_f2, +y_pe, +y_pP, +y_pf, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.Rwt{y_e, y_P, y_f}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.delta{+y_k, +y_n, +y_T, +y_o, +y_eg, +y_ec, +y_et}:
      %Equal.sym(Bk.Term, f, Bk.Term.Ref{y_k}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.unann{+y_x, +y_T, +y_px, +y_et}:
      %Equal.sym(Bk.Term, f, Bk.Term.Ann{y_x, y_T}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.unlet{+y_q, +y_v, +y_v2, +y_f, +y_f2, +y_pv, +y_pf, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.Let{y_q, y_v, y_f}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.beta{+y_q, +y_p, +y_f, +y_f2, +y_x, +y_x2, +y_pf, +y_px, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.App{y_q, Bk.Term.Lam{y_p, y_f}, y_x}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.split{+y_q, +y_r, +y_h, +y_h2, +y_a, +y_a2, +y_b, +y_b2, +y_ph, +y_pa, +y_pb, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.App{y_q, Bk.Term.Prj{y_h}, Bk.Term.Tup{y_r, y_a, y_b}}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.hit{+y_q, +y_k, +y_h, +y_m, +y_ph, +y_et}:
      %Equal.sym(Bk.Term, f, Bk.Term.App{y_q, Bk.Term.Mat{y_k, y_h, y_m}, Bk.Term.Lab{y_k}}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.miss{+y_q, +y_j, +y_k, +y_h, +y_m, +y_m2, +y_pm, +y_ne, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.App{y_q, Bk.Term.Mat{y_k, y_h, y_m}, Bk.Term.Lab{y_j}}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.cast{+y_P, +y_f, +y_pf, +y_et}:
      %Equal.sym(Bk.Term, f, Bk.Term.Rwt{Bk.Term.Rfl{}, y_P, y_f}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case MP.Step.meet{+y_a, +y_a2, +y_b, +y_b2, +y_pa, +y_pb, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, f, Bk.Term.Min{y_a, y_b}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>
      Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}

def Tri.rwt(+ds: List<&2, Bk.Def>, -e: Bk.Term, +e2: Bk.Term, +P2: Bk.Term, +f2: Bk.Term, +De: Bk.Term, +DP: Bk.Term, +Df: Bk.Term, pe: MP.Step<ds, e, e2>, ihe: Th.Par<ds, e2, De>, ihP: Th.Par<ds, P2, DP>, ihf: Th.Par<ds, f2, Df>) -> Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(e, De, DP, Df)>:
  match pe:
    case MP.Step.var{+y_i, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.Var{y_i}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.ref{+y_k, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.Ref{y_k}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.ann{+y_x, +y_x2, +y_T, +y_T2, +y_px, +y_pT, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.Ann{y_x, y_T}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.lett{+y_q, +y_v, +y_v2, +y_f, +y_f2, +y_pv, +y_pf, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.Let{y_q, y_v, y_f}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.typ{+y_q, +y_q2, +y_pq, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.Typ{y_q}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.min{+y_a, +y_a2, +y_b, +y_b2, +y_pa, +y_pb, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.Min{y_a, y_b}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.all{+y_q, +y_A, +y_A2, +y_B, +y_B2, +y_pA, +y_pB, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.All{y_q, y_A, y_B}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.lam{+y_q, +y_p, +y_f, +y_f2, +y_pf, +y_ep, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.Lam{y_q, y_f}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.app{+y_q, +y_f, +y_f2, +y_x, +y_x2, +y_pf, +y_px, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.App{y_q, y_f, y_x}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.sig{+y_q, +y_A, +y_A2, +y_B, +y_B2, +y_pA, +y_pB, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.Sig{y_q, y_A, y_B}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.tup{+y_q, +y_a, +y_a2, +y_b, +y_b2, +y_pa, +y_pb, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.Tup{y_q, y_a, y_b}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.prj{+y_h, +y_h2, +y_ph, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.Prj{y_h}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.enu{+y_ks, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.Enu{y_ks}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.lab{+y_k, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.Lab{y_k}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.mat{+y_k, +y_h, +y_h2, +y_m, +y_m2, +y_ph, +y_pm, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.Mat{y_k, y_h, y_m}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.efq{+y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.Efq{}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.eql{+y_a, +y_a2, +y_b, +y_b2, +y_T, +y_T2, +y_pa, +y_pb, +y_pT, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.Eql{y_a, y_b, y_T}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.rfl{+y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.Rfl{}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      %Equal.sym(Bk.Term, e2, Bk.Term.Rfl{}, y_eu) : Th.Par<ds, Bk.Term.Rwt{_, P2, f2}, Df>
      Th.Par.cast{P2, f2, ihf, {==}}
    case MP.Step.rwt{+y_e, +y_e2, +y_P, +y_P2, +y_f, +y_f2, +y_pe, +y_pP, +y_pf, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.Rwt{y_e, y_P, y_f}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.delta{+y_k, +y_n, +y_T, +y_o, +y_eg, +y_ec, +y_et}:
      %Equal.sym(Bk.Term, e, Bk.Term.Ref{y_k}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.unann{+y_x, +y_T, +y_px, +y_et}:
      %Equal.sym(Bk.Term, e, Bk.Term.Ann{y_x, y_T}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.unlet{+y_q, +y_v, +y_v2, +y_f, +y_f2, +y_pv, +y_pf, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.Let{y_q, y_v, y_f}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.beta{+y_q, +y_p, +y_f, +y_f2, +y_x, +y_x2, +y_pf, +y_px, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.App{y_q, Bk.Term.Lam{y_p, y_f}, y_x}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.split{+y_q, +y_r, +y_h, +y_h2, +y_a, +y_a2, +y_b, +y_b2, +y_ph, +y_pa, +y_pb, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.App{y_q, Bk.Term.Prj{y_h}, Bk.Term.Tup{y_r, y_a, y_b}}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.hit{+y_q, +y_k, +y_h, +y_m, +y_ph, +y_et}:
      %Equal.sym(Bk.Term, e, Bk.Term.App{y_q, Bk.Term.Mat{y_k, y_h, y_m}, Bk.Term.Lab{y_k}}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.miss{+y_q, +y_j, +y_k, +y_h, +y_m, +y_m2, +y_pm, +y_ne, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.App{y_q, Bk.Term.Mat{y_k, y_h, y_m}, Bk.Term.Lab{y_j}}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.cast{+y_P, +y_f, +y_pf, +y_et}:
      %Equal.sym(Bk.Term, e, Bk.Term.Rwt{Bk.Term.Rfl{}, y_P, y_f}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case MP.Step.meet{+y_a, +y_a2, +y_b, +y_b2, +y_pa, +y_pb, +y_et, +y_eu}:
      %Equal.sym(Bk.Term, e, Bk.Term.Min{y_a, y_b}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>
      Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}

# Takahashi: the development of t is a step from each term that t steps to (Lean: triangle)
def tri(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, s: MP.Step<ds, t, u>) -> Th.Par<ds, u, dev(ds, t)>:
  match s:
    case MP.Step.var{+i, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Var{i}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.Var{i}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Var{i})>
      Th.Par.var{i, {==}, {==}}
    case MP.Step.ref{+k, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.Ref{k}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Ref{k})>
      Tri.ref(ds, Ev.Book.get(ds, k), k, {==})
    case MP.Step.ann{+x, +x2, +T, +T2, +px, +pT, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ann{x, T}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.Ann{x2, T2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Ann{x, T})>
      Th.Par.unann{x2, T2, tri(ds, x, x2, px), {==}}
    case MP.Step.lett{+q, +v, +v2, +f, +f2, +pv, +pf, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Let{q, v, f}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.Let{q, v2, f2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Let{q, v, f})>
      Th.Par.unlet{q, v2, dev(ds, v), f2, dev(ds, f), tri(ds, v, v2, pv), tri(ds, f, f2, pf), {==}, {==}}
    case MP.Step.typ{+q, +q2, +pq, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Typ{q}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.Typ{q2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Typ{q})>
      Th.Par.typ{q2, dev(ds, q), tri(ds, q, q2, pq), {==}, {==}}
    case MP.Step.min{+a, +a2, +b, +b2, +pa, +pb, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.Min{a2, b2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Min{a, b})>
      Th.Par.meet{a2, dev(ds, a), b2, dev(ds, b), tri(ds, a, a2, pa), tri(ds, b, b2, pb), {==}, {==}}
    case MP.Step.all{+q, +A, +A2, +B, +B2, +pA, +pB, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.All{q, A, B}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.All{q, A2, B2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.All{q, A, B})>
      Th.Par.all{q, A2, dev(ds, A), B2, dev(ds, B), tri(ds, A, A2, pA), tri(ds, B, B2, pB), {==}, {==}}
    case MP.Step.lam{+q, +p, +f, +f2, +pf, +ep, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Lam{q, f}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.Lam{p, f2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Lam{q, f})>
      Th.Par.lam{p, Th.Quan.lin(q), f2, dev(ds, f), tri(ds, f, f2, pf), Tri.lams(p, q, ep), {==}, {==}}
    case MP.Step.app{+q, +f, +f2, +x, +x2, +pf, +px, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, f, x}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, f2, x2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.App{q, f, x})>
      Tri.app(ds, q, f, f2, x, x2, dev(ds, f), dev(ds, x), pf, px, tri(ds, f, f2, pf), tri(ds, x, x2, px))
    case MP.Step.sig{+q, +A, +A2, +B, +B2, +pA, +pB, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Sig{q, A, B}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.Sig{q, A2, B2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Sig{q, A, B})>
      Th.Par.sig{q, A2, dev(ds, A), B2, dev(ds, B), tri(ds, A, A2, pA), tri(ds, B, B2, pB), {==}, {==}}
    case MP.Step.tup{+q, +a, +a2, +b, +b2, +pa, +pb, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a, b}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, a2, b2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Tup{q, a, b})>
      Th.Par.tup{q, a2, dev(ds, a), b2, dev(ds, b), tri(ds, a, a2, pa), tri(ds, b, b2, pb), {==}, {==}}
    case MP.Step.prj{+h, +h2, +ph, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Prj{h}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.Prj{h2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Prj{h})>
      Th.Par.prj{h2, dev(ds, h), tri(ds, h, h2, ph), {==}, {==}}
    case MP.Step.enu{+ks, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Enu{ks}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.Enu{ks}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Enu{ks})>
      Th.Par.enu{ks, {==}, {==}}
    case MP.Step.lab{+k, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Lab{k}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.Lab{k}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Lab{k})>
      Th.Par.lab{k, {==}, {==}}
    case MP.Step.mat{+k, +h, +h2, +m, +m2, +ph, +pm, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.Mat{k, h2, m2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Mat{k, h, m})>
      Th.Par.mat{k, h2, dev(ds, h), m2, dev(ds, m), tri(ds, h, h2, ph), tri(ds, m, m2, pm), {==}, {==}}
    case MP.Step.efq{+et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Efq{}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.Efq{}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Efq{})>
      Th.Par.efq{{==}, {==}}
    case MP.Step.eql{+a, +a2, +b, +b2, +T, +T2, +pa, +pb, +pT, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Eql{a, b, T}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.Eql{a2, b2, T2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Eql{a, b, T})>
      Th.Par.eql{a2, dev(ds, a), b2, dev(ds, b), T2, dev(ds, T), tri(ds, a, a2, pa), tri(ds, b, b2, pb), tri(ds, T, T2, pT), {==}, {==}}
    case MP.Step.rfl{+et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rfl{}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.Rfl{}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Rfl{})>
      Th.Par.rfl{{==}, {==}}
    case MP.Step.rwt{+e, +e2, +P, +P2, +f, +f2, +pe, +pP, +pf, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rwt{e, P, f}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.Rwt{e2, P2, f2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Rwt{e, P, f})>
      Tri.rwt(ds, e, e2, P2, f2, dev(ds, e), dev(ds, P), dev(ds, f), pe, tri(ds, e, e2, pe), tri(ds, P, P2, pP), tri(ds, f, f2, pf))
    case MP.Step.delta{+k, +n, +T, +o, +eg, +ec, +et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds, k), Some{Bk.Def{n, T, u, o}}, eg) : Th.Par<ds, u, Dev.ref(_, k)>
      %Equal.sym(Bool, Th.Term.is_closed(u, 0n), True{}, ec) : Th.Par<ds, u, Dev.if(_, u, Bk.Term.Ref{k})>
      Tri.same(ds, u, MP.Got.of(u, Ev.Book.get(ds, k), n, T, o, eg))
    case MP.Step.unann{+x, +T, +px, +et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ann{x, T}, et) : Th.Par<ds, u, dev(ds, _)>
      tri(ds, x, u, px)
    case MP.Step.unlet{+q, +v, +v2, +f, +f2, +pv, +pf, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Let{q, v, f}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f2, v2), eu) : Th.Par<ds, _, dev(ds, Bk.Term.Let{q, v, f})>
      MP.par_inst(ds, f2, dev(ds, f), v2, dev(ds, v), tri(ds, f, f2, pf), tri(ds, v, v2, pv))
    case MP.Step.beta{+q, +p, +f, +f2, +x, +x2, +pf, +px, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f2, x2), eu) : Th.Par<ds, _, dev(ds, Bk.Term.App{q, Bk.Term.Lam{p, f}, x})>
      MP.par_inst(ds, f2, dev(ds, f), x2, dev(ds, x), tri(ds, f, f2, pf), tri(ds, x, x2, px))
    case MP.Step.split{+q, +r, +h, +h2, +a, +a2, +b, +b2, +ph, +pa, +pb, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}})>
      Th.Par.app{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, Bk.Term.App{Ev.Quan.fld(r, q), dev(ds, h), dev(ds, a)}, b2, dev(ds, b), Th.Par.app{Ev.Quan.fld(r, q), h2, dev(ds, h), a2, dev(ds, a), tri(ds, h, h2, ph), tri(ds, a, a2, pa), {==}, {==}}, tri(ds, b, b2, pb), {==}, {==}}
    case MP.Step.hit{+q, +k, +h, +m, +ph, +et}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Pk.name.refl(k)) : Th.Par<ds, u, Dev.if(_, dev(ds, h), Bk.Term.App{q, dev(ds, m), Bk.Term.Lab{k}})>
      tri(ds, h, u, ph)
    case MP.Step.miss{+q, +j, +k, +h, +m, +m2, +pm, +ne, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, m2, Bk.Term.Lab{j}}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}})>
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, ne) : Th.Par<ds, Bk.Term.App{q, m2, Bk.Term.Lab{j}}, Dev.if(_, dev(ds, h), Bk.Term.App{q, dev(ds, m), Bk.Term.Lab{j}})>
      Th.Par.app{q, m2, dev(ds, m), Bk.Term.Lab{j}, Bk.Term.Lab{j}, tri(ds, m, m2, pm), Th.Par.lab{j, {==}, {==}}, {==}, {==}}
    case MP.Step.cast{+P, +f, +pf, +et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, et) : Th.Par<ds, u, dev(ds, _)>
      tri(ds, f, u, pf)
    case MP.Step.meet{+a, +a2, +b, +b2, +pa, +pb, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : Th.Par<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Th.Term.qmin(a2, b2), eu) : Th.Par<ds, _, dev(ds, Bk.Term.Min{a, b})>
      qmin_par(ds, a2, dev(ds, a), b2, dev(ds, b), tri(ds, a, a2, pa), tri(ds, b, b2, pb), MP.QV.of(a2, b2))


# The diamond property, and confluence
# ------------------------------------

# a term that b and c both reach in one step
type Dia<-ds: List<&2, Bk.Def>, -b: Bk.Term, -c: Bk.Term> is Type:
  Dia{d: Bk.Term, pb: Th.Par<ds, b, d>, pc: Th.Par<ds, c, d>}

# the diamond property: two steps from one term meet in one step each
def diamond(+ds: List<&2, Bk.Def>, +a: Bk.Term, -b: Bk.Term, -c: Bk.Term, p: Th.Par<ds, a, b>, q: Th.Par<ds, a, c>) -> Dia<ds, b, c>:
  Dia{dev(ds, a), tri(ds, a, b, MP.Step.of(ds, a, b, p)), tri(ds, a, c, MP.Step.of(ds, a, c, q))}

# a term that b reaches in a run of steps and c in one step
type Strip<-ds: List<&2, Bk.Def>, -b: Bk.Term, -c: Bk.Term> is Type:
  Strip{d: Bk.Term, pb: Th.Pars<ds, b, d>, pc: Th.Par<ds, c, d>}

def Strip.pre(-ds: List<&2, Bk.Def>, -b: Bk.Term, -c: Bk.Term, +m: Bk.Term, p: Th.Par<ds, b, m>, r: Strip<ds, m, c>) -> Strip<ds, b, c>:
  match r:
    case Strip{d, pb, pc}:
      Strip{d, Th.Pars.step{m, p, pb}, pc}

# the strip lemma (Lean: strip); a1 and b1 are a and b as values
def strip(+ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -c: Bk.Term, ps: Th.Pars<ds, a, c>, h: Th.Par<ds, a, b>, +a1: Bk.Term, +b1: Bk.Term, +ea: {a == a1 : Bk.Term}, +eb: {b1 == b : Bk.Term}) -> Strip<ds, b, c>:
  match ps:
    case Th.Pars.refl{e}:
      Strip{b1, Th.Pars.refl{Equal.sym(Bk.Term, b1, b, eb)}, (%Equal.sym(Bk.Term, b1, b, eb) : Th.Par<ds, c, _>; %e : Th.Par<ds, _, b>; h)}
    case Th.Pars.step{+m, s, rest}:
      Strip.pre(ds, b, c, dev(ds, a1), (%Equal.cong(Bk.Term, Bk.Term, x => dev(ds, x), a, a1, ea) : Th.Par<ds, b, _>; tri(ds, a, b, MP.Step.of(ds, a, b, h))), (%Equal.cong(Bk.Term, Bk.Term, x => dev(ds, x), a, a1, ea) : Strip<ds, _, c>; strip(ds, m, dev(ds, a), c, rest, tri(ds, a, m, MP.Step.of(ds, a, m, s)), m, dev(ds, a1), {==}, Equal.sym(Bk.Term, dev(ds, a), dev(ds, a1), Equal.cong(Bk.Term, Bk.Term, x => dev(ds, x), a, a1, ea)))))

# a term that b and c both reach
type Join<-ds: List<&2, Bk.Def>, -b: Bk.Term, -c: Bk.Term> is Type:
  Join{d: Bk.Term, pb: Th.Pars<ds, b, d>, pc: Th.Pars<ds, c, d>}

def Join.of(-ds: List<&2, Bk.Def>, -m: Bk.Term, +d: Bk.Term, -c: Bk.Term, st: Strip<ds, m, d>, h2: Th.Pars<ds, c, d>) -> Join<ds, m, c>:
  match st:
    case Strip{+d2, pb, pc}:
      Join{d2, pb, P.trans(ds, c, d, d2, h2, P.one(ds, d, d2, pc))}

def Join.go(+ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -c: Bk.Term, p: Th.Pars<ds, a, b>, w: Join<ds, a, c>, +a1: Bk.Term, +ea: {a == a1 : Bk.Term}) -> Join<ds, b, c>:
  match p w:
    case Th.Pars.refl{e} Join{d, h1, h2}:
      Join{d, (%e : Th.Pars<ds, _, d>; h1), h2}
    case Th.Pars.step{+m, s, rest} Join{+d, h1, h2}:
      Join.go(ds, m, b, c, rest, Join.of(ds, m, d, c, strip(ds, a, m, d, h1, s, a1, m, ea, {==}), h2), m, {==})

# confluence (Lean: confluent): two runs of steps from one term reach one term
def confluent(+ds: List<&2, Bk.Def>, +a: Bk.Term, -b: Bk.Term, +c: Bk.Term, p: Th.Pars<ds, a, b>, q: Th.Pars<ds, a, c>) -> Join<ds, b, c>:
  Join.go(ds, a, b, c, p, Join{c, q, Th.Pars.refl{{==}}}, a, {==})

def conv_trans.of(-ds: List<&2, Bk.Def>, -a: Bk.Term, -c: Bk.Term, -m1: Bk.Term, -m2: Bk.Term, j: Join<ds, m1, m2>, h1: Th.Pars<ds, a, m1>, h4: Th.Pars<ds, c, m2>) -> Th.Conv<ds, a, c>:
  match j:
    case Join{+d, h5, h6}:
      Th.Conv{d, P.trans(ds, a, m1, d, h1, h5), P.trans(ds, c, m2, d, h4, h6)}

# conversion is transitive (Lean: conv_trans)
def conv_trans(+ds: List<&2, Bk.Def>, -a: Bk.Term, +b: Bk.Term, -c: Bk.Term, x: Th.Conv<ds, a, b>, y: Th.Conv<ds, b, c>) -> Th.Conv<ds, a, c>:
  match x y:
    case Th.Conv{m1, h1, h2} Th.Conv{+m2, h3, h4}:
      conv_trans.of(ds, a, c, m1, m2, confluent(ds, b, m1, m2, h2, h3), h1, h4)
