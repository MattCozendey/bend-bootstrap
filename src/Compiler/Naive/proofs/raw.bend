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

# The raw value of a term
# -----------------------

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
      Gh.G.opq{El.Term.subst(u, Gh.te(es), 0n)}
    case Bk.Term.All{_, A, B}:
      Gh.G.opq{El.Term.subst(u, Gh.te(es), 0n)}
    case Bk.Term.Sig{_, A, B}:
      Gh.G.opq{El.Term.subst(u, Gh.te(es), 0n)}
    case Bk.Term.Enu{_}:
      Gh.G.opq{u}
    case Bk.Term.Eql{_, _, T}:
      Gh.G.opq{El.Term.subst(u, Gh.te(es), 0n)}

def rawf.tm(tk: Bool, -v: Bk.Term, -k: List<&2, Word(8n)>, -es: Gh.G) -> {Gh.tm(rawf(tk, v, k, es)) == Bk.Term.Ref{k} : Bk.Term}:
  match tk:
    case True{}:
      {==}
    case False{}:
      {==}

def rawr.tm(m: Maybe<Bk.Term>, -k: List<&2, Word(8n)>, -es: Gh.G) -> {Gh.tm(rawr(m, k, es)) == Bk.Term.Ref{k} : Bk.Term}:
  match m:
    case Some{+v}:
      rawf.tm(Nv.Term.is_fun(v), v, k, es)
    case None{}:
      {==}

def raw.tm(u: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G) -> {Gh.tm(RAW(ds, u, es)) == El.Term.subst(u, Gh.te(es), 0n) : Bk.Term}:
  match u:
    case Bk.Term.Var{i}:
      Gh.ng.tm(es, i)
    case Bk.Term.Ref{+k}:
      rawr.tm(Gh.bod(El.Book.get(ds, k)), k, es)
    case Bk.Term.Tup{+q, +a, +b}:
      %raw.tm(a, ds, es) : {Bk.Term.Tup{q, Gh.tm(RAW(ds, a, es)), Gh.tm(RAW(ds, b, es))} == Bk.Term.Tup{q, _, El.Term.subst(b, Gh.te(es), 0n)} : Bk.Term}
      %raw.tm(b, ds, es) : {Bk.Term.Tup{q, Gh.tm(RAW(ds, a, es)), Gh.tm(RAW(ds, b, es))} == Bk.Term.Tup{q, Gh.tm(RAW(ds, a, es)), _} : Bk.Term}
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

def rawf.wf(tk: Bool, -v: Bk.Term, -k: List<&2, Word(8n)>, -es: Gh.G, -ds: List<&2, Bk.Def>, h: Gh.we(es, ds), e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, g: {Nv.Term.is_fun(v) == tk : Bool}) ->
  Gh.wf(rawf(tk, v, k, es), ds):
  match tk:
    case True{}:
      (e, g)
    case False{}:
      ({==}, h)

def rawr.wf(m: Maybe<Bk.Term>, -k: List<&2, Word(8n)>, -es: Gh.G, -ds: List<&2, Bk.Def>, h: Gh.we(es, ds), e: {Gh.bod(El.Book.get(ds, k)) == m : Maybe<Bk.Term>}) -> Gh.wf(rawr(m, k, es), ds):
  match m:
    case Some{+v}:
      rawf.wf(Nv.Term.is_fun(v), v, k, es, ds, h, e, {==})
    case None{}:
      ({==}, h)

def raw.wf(u: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +h: Gh.we(es, ds)) -> Gh.wf(RAW(ds, u, es), ds):
  match u:
    case Bk.Term.Var{i}:
      Gh.ng.wf(es, i, ds, h)
    case Bk.Term.Ref{+k}:
      rawr.wf(Gh.bod(El.Book.get(ds, k)), k, es, ds, h, {==})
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
def clo.run(u: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +es: Gh.G, -kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>, h: {El.Term.takes(u) == True{} : Bool}) ->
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
      K.ff(K.KV(kd, Pd.stE(sg, u, es, kf), Pd.clo(sg, u, es), kf), h)
    case Bk.Term.Ref{_}:
      K.ff(K.KV(kd, Pd.stE(sg, u, es, kf), Pd.clo(sg, u, es), kf), h)
    case Bk.Term.Ann{_, _}:
      K.ff(K.KV(kd, Pd.stE(sg, u, es, kf), Pd.clo(sg, u, es), kf), h)
    case Bk.Term.Let{_, _, _}:
      K.ff(K.KV(kd, Pd.stE(sg, u, es, kf), Pd.clo(sg, u, es), kf), h)
    case Bk.Term.Typ{_}:
      K.ff(K.KV(kd, Pd.stE(sg, u, es, kf), Pd.clo(sg, u, es), kf), h)
    case Bk.Term.Min{_, _}:
      K.ff(K.KV(kd, Pd.stE(sg, u, es, kf), Pd.clo(sg, u, es), kf), h)
    case Bk.Term.All{_, _, _}:
      K.ff(K.KV(kd, Pd.stE(sg, u, es, kf), Pd.clo(sg, u, es), kf), h)
    case Bk.Term.App{_, _, _}:
      K.ff(K.KV(kd, Pd.stE(sg, u, es, kf), Pd.clo(sg, u, es), kf), h)
    case Bk.Term.Sig{_, _, _}:
      K.ff(K.KV(kd, Pd.stE(sg, u, es, kf), Pd.clo(sg, u, es), kf), h)
    case Bk.Term.Tup{_, _, _}:
      K.ff(K.KV(kd, Pd.stE(sg, u, es, kf), Pd.clo(sg, u, es), kf), h)
    case Bk.Term.Enu{_}:
      K.ff(K.KV(kd, Pd.stE(sg, u, es, kf), Pd.clo(sg, u, es), kf), h)
    case Bk.Term.Lab{_}:
      K.ff(K.KV(kd, Pd.stE(sg, u, es, kf), Pd.clo(sg, u, es), kf), h)
    case Bk.Term.Eql{_, _, _}:
      K.ff(K.KV(kd, Pd.stE(sg, u, es, kf), Pd.clo(sg, u, es), kf), h)
    case Bk.Term.Rfl{}:
      K.ff(K.KV(kd, Pd.stE(sg, u, es, kf), Pd.clo(sg, u, es), kf), h)
    case Bk.Term.Rwt{_, _, _}:
      K.ff(K.KV(kd, Pd.stE(sg, u, es, kf), Pd.clo(sg, u, es), kf), h)

