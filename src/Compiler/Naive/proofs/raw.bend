# Naive: raw values, and closures
# ===============================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./nodes4.bend as L
import ./ghost.bend as Gh
import ./pend.bend as Pd
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as Ki

# The raw value of a term
# -----------------------

def ff.KV(-kd: List<&2, Cd.Def>, -sg: Nm.Trie<Nv.Sig>, -u: Bk.Term, -es: Gh.G, -kf: List<&2, Cd.Frame>, h: {False{} == True{} : Bool}) -> K.KV(kd, Pd.stE(sg, u, es, kf), Pd.clo(sg, u, es), kf):
  Ki.ff(K.KV(kd, Pd.stE(sg, u, es, kf), Pd.clo(sg, u, es), kf), h)

def rawf(tk: Bool, v: Bk.Term, +k: List<&2, Word(8n)>, es: Gh.G) -> Gh.G:
  match tk:
    case True{}:
      Gh.G.ref{k, v}
    case False{}:
      Gh.G.thk{Bk.Term.Ref{k}, es}

def rawr(m: Maybe<Bk.Term>, +k: List<&2, Word(8n)>, es: Gh.G) -> Gh.G:
  match m:
    case Some{+v}:
      rawf(Nv.Term.is_fun(v), v, k, es)
    case None{}:
      Gh.G.thk{Bk.Term.Ref{k}, es}

def RAW(+ds: List<&2, Bk.Def>, u: Bk.Term, +es: Gh.G) -> Gh.G:
  match u:
    case Bk.Term.Var{i}:
      Gh.ng(es, i)
    case Bk.Term.Ref{+k}:
      rawr(Gh.bod(El.Book.get(ds, k)), k, es)
    case Bk.Term.Tup{q, a, b}:
      Gh.G.tup{q, RAW(ds, a, es), RAW(ds, b, es)}
    case Bk.Term.Lab{k}:
      Gh.G.lab{k}
    case Bk.Term.Rfl{}:
      Gh.G.rfl{}
    case Bk.Term.Lam{_, _}:
      Gh.G.fun{u, es}
    case Bk.Term.Prj{_}:
      Gh.G.fun{u, es}
    case Bk.Term.Mat{_, _, _}:
      Gh.G.fun{u, es}
    case Bk.Term.Efq{}:
      Gh.G.fun{u, es}
    case Bk.Term.App{_, _, _}:
      Gh.G.thk{u, es}
    case Bk.Term.Ann{_, T}:
      Gh.G.thk{u, es}
    case Bk.Term.Let{_, _, _}:
      Gh.G.thk{u, es}
    case Bk.Term.Min{_, _}:
      Gh.G.thk{u, es}
    case Bk.Term.Rwt{_, P, _}:
      Gh.G.thk{u, es}
    case Bk.Term.Typ{_}:
      Gh.G.opq{Gh.subst.te(u, es)}
    case Bk.Term.All{_, A, B}:
      Gh.G.opq{Gh.subst.te(u, es)}
    case Bk.Term.Sig{_, A, B}:
      Gh.G.opq{Gh.subst.te(u, es)}
    case Bk.Term.Enu{_}:
      Gh.G.opq{u}
    case Bk.Term.Eql{_, _, T}:
      Gh.G.opq{Gh.subst.te(u, es)}

def raw.tm(u: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G) -> {Gh.tm(RAW(ds, u, es)) == Gh.subst.te(u, es) : Bk.Term}:
  match u:
    case Bk.Term.Var{i}:
      Gh.ng.tm(es, i)
    case Bk.Term.Ref{+k}:
      {\{Some: +v => By.bool(Nv.Term.is_fun(v), tk => {Gh.tm(rawf(tk, v, k, es)) == Bk.Term.Ref{k} : Bk.Term}, {==}, {==}); \{None: {==}; \{}}} : @m2: Maybe<Bk.Term> -> {Gh.tm(rawr(m2, k, es)) == Bk.Term.Ref{k} : Bk.Term}}(Gh.bod(El.Book.get(ds, k)))
    case Bk.Term.Tup{+q, +a, +b}:
      -t1: Bk.Term = Bk.Term.Tup{q, Gh.tm(RAW(ds, a, es)), Gh.tm(RAW(ds, b, es))}
      %raw.tm(a, ds, es) : {t1 == Bk.Term.Tup{q, _, Gh.subst.te(b, es)} : Bk.Term}
      %raw.tm(b, ds, es) : {t1 == Bk.Term.Tup{q, Gh.tm(RAW(ds, a, es)), _} : Bk.Term}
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

def raw.wf(u: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +h: Gh.we(es, ds)) -> Gh.wf(RAW(ds, u, es), ds):
  match u:
    case Bk.Term.Var{i}:
      Gh.ng.wf(es, i, ds, h)
    case Bk.Term.Ref{+k}:
      {\{Some: +v => e2 => By.bool.of(Nv.Term.is_fun(v), tk => Gh.wf(rawf(tk, v, k, es), ds), g => (e2, g), g => ({==}, h)); \{None: e2 => ({==}, h); \{}}} : @m2: Maybe<Bk.Term> -> @e2: {Gh.bod(El.Book.get(ds, k)) == m2 : Maybe<Bk.Term>} -> Gh.wf(rawr(m2, k, es), ds)}(Gh.bod(El.Book.get(ds, k)), {==})
    case Bk.Term.Tup{_, +a, +b}:
      (raw.wf(a, ds, es, h), raw.wf(b, ds, es, h))
    case Bk.Term.Lam{_, _}:
      ({==}, h)
    case Bk.Term.Prj{_}:
      ({==}, h)
    case Bk.Term.Mat{_, _, _}:
      ({==}, h)
    case Bk.Term.Efq{}:
      ({==}, h)
    case Bk.Term.App{_, _, _}:
      ({==}, h)
    case Bk.Term.Ann{_, _}:
      ({==}, h)
    case Bk.Term.Let{_, _, _}:
      ({==}, h)
    case Bk.Term.Min{_, _}:
      ({==}, h)
    case Bk.Term.Rwt{_, _, _}:
      ({==}, h)
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

# Closures
# --------

# a node with no argument gives its closure
def clo.run(u: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +es: Gh.G, -kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>, h: Ki.Yes(El.Term.takes(u))) ->
  K.KV(kd, Pd.stE(sg, u, es, kf), Pd.clo(sg, u, es), kf):
  match u:
    case Bk.Term.Lam{+q, +b}:
      +a0 = L.arg0()
      L.clo.lam(q, Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), a0), Gh.tns(es)}, None{}, None{}, Nv.Lam.rest(a0)), kd, Gh.val(sg, es), kf)
    case Bk.Term.Prj{+f}:
      L.clo.prj(Nv.Term.out(sg, f, Gh.tns(es), None{}, None{}, Nv.Prj.rest(L.arg0())), kd, Gh.val(sg, es), kf)
    case Bk.Term.Mat{+k, +a, +m}:
      +o = Nv.Mat.mode(L.arg0(), Nv.Mat.fields(a))
      L.clo.mat(o, k, Nv.Term.out(sg, a, Gh.tns(es), None{}, None{}, Nv.Mat.hit(o, L.arg0())), Nv.Term.out(sg, m, Gh.tns(es), None{}, None{}, Nv.Mat.miss(o, L.arg0())), kd, Gh.val(sg, es), kf)
    case Bk.Term.Efq{}:
      (1n, {==})
    case Bk.Term.Var{_}:
      ff.KV(kd, sg, u, es, kf, h)
    case Bk.Term.Ref{_}:
      ff.KV(kd, sg, u, es, kf, h)
    case Bk.Term.Ann{_, _}:
      ff.KV(kd, sg, u, es, kf, h)
    case Bk.Term.Let{_, _, _}:
      ff.KV(kd, sg, u, es, kf, h)
    case Bk.Term.Typ{_}:
      ff.KV(kd, sg, u, es, kf, h)
    case Bk.Term.Min{_, _}:
      ff.KV(kd, sg, u, es, kf, h)
    case Bk.Term.All{_, _, _}:
      ff.KV(kd, sg, u, es, kf, h)
    case Bk.Term.App{_, _, _}:
      ff.KV(kd, sg, u, es, kf, h)
    case Bk.Term.Sig{_, _, _}:
      ff.KV(kd, sg, u, es, kf, h)
    case Bk.Term.Tup{_, _, _}:
      ff.KV(kd, sg, u, es, kf, h)
    case Bk.Term.Enu{_}:
      ff.KV(kd, sg, u, es, kf, h)
    case Bk.Term.Lab{_}:
      ff.KV(kd, sg, u, es, kf, h)
    case Bk.Term.Eql{_, _, _}:
      ff.KV(kd, sg, u, es, kf, h)
    case Bk.Term.Rfl{}:
      ff.KV(kd, sg, u, es, kf, h)
    case Bk.Term.Rwt{_, _, _}:
      ff.KV(kd, sg, u, es, kf, h)

