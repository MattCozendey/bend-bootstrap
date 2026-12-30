# Naive: raw values, and closures
# ===============================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Book/proofs/view_term.bend as Vt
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
    case Bk.Term.Lam{q, b}:
      Gh.G.fun{Bk.Term.Lam{q, b}, es}
    case Bk.Term.Prj{h}:
      Gh.G.fun{Bk.Term.Prj{h}, es}
    case Bk.Term.Mat{k, h, m}:
      Gh.G.fun{Bk.Term.Mat{k, h, m}, es}
    case Bk.Term.Efq{}:
      Gh.G.fun{Bk.Term.Efq{}, es}
    case Bk.Term.App{q, f, x}:
      Gh.G.thk{Bk.Term.App{q, f, x}, es}
    case Bk.Term.Ann{x, T}:
      Gh.G.thk{Bk.Term.Ann{x, T}, es}
    case Bk.Term.Let{q, v, f}:
      Gh.G.thk{Bk.Term.Let{q, v, f}, es}
    case Bk.Term.Min{a, b}:
      Gh.G.thk{Bk.Term.Min{a, b}, es}
    case Bk.Term.Rwt{e, P, f}:
      Gh.G.thk{Bk.Term.Rwt{e, P, f}, es}
    case Bk.Term.Typ{q}:
      Gh.G.opq{El.Term.subst(Bk.Term.Typ{q}, Gh.te(es), 0n)}
    case Bk.Term.All{q, A, B}:
      Gh.G.opq{El.Term.subst(Bk.Term.All{q, A, B}, Gh.te(es), 0n)}
    case Bk.Term.Sig{q, A, B}:
      Gh.G.opq{El.Term.subst(Bk.Term.Sig{q, A, B}, Gh.te(es), 0n)}
    case Bk.Term.Enu{ks}:
      Gh.G.opq{Bk.Term.Enu{ks}}
    case Bk.Term.Eql{a, b, T}:
      Gh.G.opq{El.Term.subst(Bk.Term.Eql{a, b, T}, Gh.te(es), 0n)}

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

def raw.tm.nt(+ds: List<&2, Bk.Def>, +es: Gh.G, u: Bk.Term) -> Bk.Term:
  Vt.term.mask_f(10n, Bk.Term, v => Gh.tm(RAW(ds, v, es)), v => El.Term.subst(v, Gh.te(es), 0n))(u)

def raw.tm.tup(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G,
  ha: {Gh.tm(RAW(ds, a, es)) == El.Term.subst(a, Gh.te(es), 0n) : Bk.Term},
  hb: {Gh.tm(RAW(ds, b, es)) == El.Term.subst(b, Gh.te(es), 0n) : Bk.Term}) ->
  {Bk.Term.Tup{q, Gh.tm(RAW(ds, a, es)), Gh.tm(RAW(ds, b, es))} == Bk.Term.Tup{q, El.Term.subst(a, Gh.te(es), 0n), El.Term.subst(b, Gh.te(es), 0n)} : Bk.Term}:
  %ha : {Bk.Term.Tup{q, Gh.tm(RAW(ds, a, es)), Gh.tm(RAW(ds, b, es))} == Bk.Term.Tup{q, _, El.Term.subst(b, Gh.te(es), 0n)} : Bk.Term}
  %hb : {Bk.Term.Tup{q, Gh.tm(RAW(ds, a, es)), Gh.tm(RAW(ds, b, es))} == Bk.Term.Tup{q, Gh.tm(RAW(ds, a, es)), _} : Bk.Term}
  {==}

def raw.tm(u: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G) -> {Gh.tm(RAW(ds, u, es)) == El.Term.subst(u, Gh.te(es), 0n) : Bk.Term}:
  Vt.term.tup.ind(~(v => @+ds0: List<&2, Bk.Def> -> @+es0: Gh.G -> {Gh.tm(RAW(ds0, v, es0)) == El.Term.subst(v, Gh.te(es0), 0n) : Bk.Term}),
    ~(+v => sub => +ds0 => +es0 => Vt.term.at.f(10n, Bk.Term, v, x => Gh.tm(RAW(ds0, x, es0)), x => raw.tm.nt(ds0, es0, x),
      x => r => Vt.Tup.Sub(~(y => @+d1: List<&2, Bk.Def> -> @+e1: Gh.G -> {Gh.tm(RAW(d1, y, e1)) == El.Term.subst(y, Gh.te(e1), 0n) : Bk.Term}), x) -> {r == El.Term.subst(x, Gh.te(es0), 0n) : Bk.Term},
      +x => _ => Vt.term.at.f2(0n, 1n, Bk.Term, x, w => raw.tm.nt(ds0, es0, w), w => El.Term.subst(w, Gh.te(es0), 0n),
        w => r => {r == El.Term.subst(w, Gh.te(es0), 0n) : Bk.Term},
        _ => {==}, {==},
        +i => Gh.ng.tm(es0, i),
        +k => rawr.tm(Gh.bod(El.Book.get(ds0, k)), k, es0)),
      {==},
      +q => +a => +b => s => s({Bk.Term.Tup{q, Gh.tm(RAW(ds0, a, es0)), Gh.tm(RAW(ds0, b, es0))} == Bk.Term.Tup{q, El.Term.subst(a, Gh.te(es0), 0n), El.Term.subst(b, Gh.te(es0), 0n)} : Bk.Term}, iha => ihb => raw.tm.tup(q, a, b, ds0, es0, iha(ds0, es0), ihb(ds0, es0))))(sub)),
    u)(ds, es)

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
    case Bk.Term.Tup{+q, +a, +b}:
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

def takes.rest(u: Bk.Term) -> Bool:
  Vt.term.mask_f2(7n, 11n, Bool, El.Term.takes, _ => False{})(u)

# a node with no argument gives its closure
def clo.run(u: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +es: Gh.G, -kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>, h: {El.Term.takes(u) == True{} : Bool}) ->
  K.KV(kd, Pd.stE(sg, u, es, kf), Pd.clo(sg, u, es), kf):
  Vt.term.at.f2(7n, 11n, Bool, u, El.Term.takes, takes.rest,
    v => fl => {fl == True{} : Bool} -> K.KV(kd, Pd.stE(sg, v, es, kf), Pd.clo(sg, v, es), kf),
    +v => Vt.term.at.f2(14n, 15n, Bool, v, takes.rest, _ => False{},
      w => fl => {fl == True{} : Bool} -> K.KV(kd, Pd.stE(sg, w, es, kf), Pd.clo(sg, w, es), kf),
      +w => h0 => K.ff(K.KV(kd, Pd.stE(sg, w, es, kf), Pd.clo(sg, w, es), kf), h0), {==},
      +k => +a => +m => _ =>
        (+o = Nv.Mat.mode(L.arg0(), Nv.Mat.fields(a));
         L.clo.mat(o, k, Nv.Term.out(sg, a, Gh.tns(es), None{}, None{}, Nv.Mat.hit(o, L.arg0())), Nv.Term.out(sg, m, Gh.tns(es), None{}, None{}, Nv.Mat.miss(o, L.arg0())), kd, Gh.val(sg, es), kf)),
      _ => (1n, {==})),
    {==},
    +q => +b => _ =>
      (+a0 = L.arg0();
       L.clo.lam(q, Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), a0), Gh.tns(es)}, None{}, None{}, Nv.Lam.rest(a0)), kd, Gh.val(sg, es), kf)),
    +f => _ => L.clo.prj(Nv.Term.out(sg, f, Gh.tns(es), None{}, None{}, Nv.Prj.rest(L.arg0())), kd, Gh.val(sg, es), kf))(h)
