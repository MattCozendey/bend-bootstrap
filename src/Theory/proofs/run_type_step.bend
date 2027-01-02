import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../impl.bend as Th
import ./act.bend as At
import ./meta_par.bend as MP
import ./terms.bend as Te

# A step, read from the term it starts at
# =======================================
#
# From(ds, t, u) says how a parallel step goes from t to u, by the former of t (Lean: cases on Par).
# The cases are made by a script from the rules of ../impl.bend.

type FromVar<-ds: List<&2, Bk.Def>, -i: Nat, -u: Bk.Term> is Data:
  FromVar.same{eu: {u == Bk.Term.Var{i} : Bk.Term}}

type FromRef<-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -u: Bk.Term> is Data:
  FromRef.same{eu: {u == Bk.Term.Ref{k} : Bk.Term}}
  FromRef.delta{n: List<&2, Word(8n)>, D: Bk.Term, o: Bool, eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, D, u, o}} : Maybe<Bk.Def>}, ec: {Th.Term.is_closed(u, 0n) == True{} : Bool}}

type FromAnn<-ds: List<&2, Bk.Def>, -x: Bk.Term, -T: Bk.Term, -u: Bk.Term> is Data:
  FromAnn.same{x2: Bk.Term, T2: Bk.Term, px: MP.Step<ds, x, x2>, pT: MP.Step<ds, T, T2>, eu: {u == Bk.Term.Ann{x2, T2} : Bk.Term}}
  FromAnn.un{px: MP.Step<ds, x, u>}

type FromLet<-ds: List<&2, Bk.Def>, -q: Bk.Quan, -v: Bk.Term, -f: Bk.Term, -u: Bk.Term> is Data:
  FromLet.same{v2: Bk.Term, f2: Bk.Term, pv: MP.Step<ds, v, v2>, pf: MP.Step<ds, f, f2>, eu: {u == Bk.Term.Let{q, v2, f2} : Bk.Term}}
  FromLet.un{v2: Bk.Term, f2: Bk.Term, pv: MP.Step<ds, v, v2>, pf: MP.Step<ds, f, f2>, eu: {u == Ev.Term.inst(f2, v2) : Bk.Term}}

type FromTyp<-ds: List<&2, Bk.Def>, -g: Bk.Term, -u: Bk.Term> is Data:
  FromTyp.same{g2: Bk.Term, pg: MP.Step<ds, g, g2>, eu: {u == Bk.Term.Typ{g2} : Bk.Term}}

type FromMin<-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -u: Bk.Term> is Data:
  FromMin.same{a2: Bk.Term, b2: Bk.Term, pa: MP.Step<ds, a, a2>, pb: MP.Step<ds, b, b2>, eu: {u == Bk.Term.Min{a2, b2} : Bk.Term}}
  FromMin.meet{a2: Bk.Term, b2: Bk.Term, pa: MP.Step<ds, a, a2>, pb: MP.Step<ds, b, b2>, eu: {u == Th.Term.qmin(a2, b2) : Bk.Term}}

type FromAll<-ds: List<&2, Bk.Def>, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term, -u: Bk.Term> is Data:
  FromAll.same{A2: Bk.Term, B2: Bk.Term, pA: MP.Step<ds, A, A2>, pB: MP.Step<ds, B, B2>, eu: {u == Bk.Term.All{q, A2, B2} : Bk.Term}}

type FromLam<-ds: List<&2, Bk.Def>, -q: Bk.Quan, -f: Bk.Term, -u: Bk.Term> is Data:
  FromLam.same{p: Bk.Quan, f2: Bk.Term, pf: MP.Step<ds, f, f2>, ep: {Th.Quan.lams_as(p, q) == True{} : Bool}, eu: {u == Bk.Term.Lam{p, f2} : Bk.Term}}

type FromApp<-ds: List<&2, Bk.Def>, -q: Bk.Quan, -f: Bk.Term, -x: Bk.Term, -u: Bk.Term> is Data:
  FromApp.same{f2: Bk.Term, x2: Bk.Term, pf: MP.Step<ds, f, f2>, px: MP.Step<ds, x, x2>, eu: {u == Bk.Term.App{q, f2, x2} : Bk.Term}}
  FromApp.beta{p: Bk.Quan, g: Bk.Term, g2: Bk.Term, x2: Bk.Term, pg: MP.Step<ds, g, g2>, px: MP.Step<ds, x, x2>, ef: {f == Bk.Term.Lam{p, g} : Bk.Term}, eu: {u == Ev.Term.inst(g2, x2) : Bk.Term}}
  FromApp.split{r: Bk.Quan, h: Bk.Term, h2: Bk.Term, a: Bk.Term, a2: Bk.Term, b: Bk.Term, b2: Bk.Term, ph: MP.Step<ds, h, h2>, pa: MP.Step<ds, a, a2>, pb: MP.Step<ds, b, b2>, ef: {f == Bk.Term.Prj{h} : Bk.Term}, ex: {x == Bk.Term.Tup{r, a, b} : Bk.Term}, eu: {u == Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2} : Bk.Term}}
  FromApp.hit{k: List<&2, Word(8n)>, h: Bk.Term, m: Bk.Term, ph: MP.Step<ds, h, u>, ef: {f == Bk.Term.Mat{k, h, m} : Bk.Term}, ex: {x == Bk.Term.Lab{k} : Bk.Term}}
  FromApp.miss{j: List<&2, Word(8n)>, k: List<&2, Word(8n)>, h: Bk.Term, m: Bk.Term, m2: Bk.Term, pm: MP.Step<ds, m, m2>, ne: {Sd.Name.is_eq(j, k) == False{} : Bool}, ef: {f == Bk.Term.Mat{k, h, m} : Bk.Term}, ex: {x == Bk.Term.Lab{j} : Bk.Term}, eu: {u == Bk.Term.App{q, m2, Bk.Term.Lab{j}} : Bk.Term}}

type FromSig<-ds: List<&2, Bk.Def>, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term, -u: Bk.Term> is Data:
  FromSig.same{A2: Bk.Term, B2: Bk.Term, pA: MP.Step<ds, A, A2>, pB: MP.Step<ds, B, B2>, eu: {u == Bk.Term.Sig{q, A2, B2} : Bk.Term}}

type FromTup<-ds: List<&2, Bk.Def>, -q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -u: Bk.Term> is Data:
  FromTup.same{a2: Bk.Term, b2: Bk.Term, pa: MP.Step<ds, a, a2>, pb: MP.Step<ds, b, b2>, eu: {u == Bk.Term.Tup{q, a2, b2} : Bk.Term}}

type FromPrj<-ds: List<&2, Bk.Def>, -h: Bk.Term, -u: Bk.Term> is Data:
  FromPrj.same{h2: Bk.Term, ph: MP.Step<ds, h, h2>, eu: {u == Bk.Term.Prj{h2} : Bk.Term}}

type FromEnu<-ds: List<&2, Bk.Def>, -ks: List<&2, List<&2, Word(8n)>>, -u: Bk.Term> is Data:
  FromEnu.same{eu: {u == Bk.Term.Enu{ks} : Bk.Term}}

type FromLab<-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -u: Bk.Term> is Data:
  FromLab.same{eu: {u == Bk.Term.Lab{k} : Bk.Term}}

type FromMat<-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -h: Bk.Term, -m: Bk.Term, -u: Bk.Term> is Data:
  FromMat.same{h2: Bk.Term, m2: Bk.Term, ph: MP.Step<ds, h, h2>, pm: MP.Step<ds, m, m2>, eu: {u == Bk.Term.Mat{k, h2, m2} : Bk.Term}}

type FromEfq<-ds: List<&2, Bk.Def>, -u: Bk.Term> is Data:
  FromEfq.same{eu: {u == Bk.Term.Efq{} : Bk.Term}}

type FromEql<-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -T: Bk.Term, -u: Bk.Term> is Data:
  FromEql.same{a2: Bk.Term, b2: Bk.Term, T2: Bk.Term, pa: MP.Step<ds, a, a2>, pb: MP.Step<ds, b, b2>, pT: MP.Step<ds, T, T2>, eu: {u == Bk.Term.Eql{a2, b2, T2} : Bk.Term}}

type FromRfl<-ds: List<&2, Bk.Def>, -u: Bk.Term> is Data:
  FromRfl.same{eu: {u == Bk.Term.Rfl{} : Bk.Term}}

type FromRwt<-ds: List<&2, Bk.Def>, -e: Bk.Term, -P: Bk.Term, -f: Bk.Term, -u: Bk.Term> is Data:
  FromRwt.same{e2: Bk.Term, P2: Bk.Term, f2: Bk.Term, pe: MP.Step<ds, e, e2>, pP: MP.Step<ds, P, P2>, pf: MP.Step<ds, f, f2>, eu: {u == Bk.Term.Rwt{e2, P2, f2} : Bk.Term}}
  FromRwt.cast{pf: MP.Step<ds, f, u>, ee: {e == Bk.Term.Rfl{} : Bk.Term}}

def From(-ds: List<&2, Bk.Def>, t: Bk.Term, -u: Bk.Term) -> Data:
  match t:
    case Bk.Term.Var{i}:
      FromVar<ds, i, u>
    case Bk.Term.Ref{k}:
      FromRef<ds, k, u>
    case Bk.Term.Ann{x, T}:
      FromAnn<ds, x, T, u>
    case Bk.Term.Let{q, v, f}:
      FromLet<ds, q, v, f, u>
    case Bk.Term.Typ{g}:
      FromTyp<ds, g, u>
    case Bk.Term.Min{a, b}:
      FromMin<ds, a, b, u>
    case Bk.Term.All{q, A, B}:
      FromAll<ds, q, A, B, u>
    case Bk.Term.Lam{q, f}:
      FromLam<ds, q, f, u>
    case Bk.Term.App{q, f, x}:
      FromApp<ds, q, f, x, u>
    case Bk.Term.Sig{q, A, B}:
      FromSig<ds, q, A, B, u>
    case Bk.Term.Tup{q, a, b}:
      FromTup<ds, q, a, b, u>
    case Bk.Term.Prj{h}:
      FromPrj<ds, h, u>
    case Bk.Term.Enu{ks}:
      FromEnu<ds, ks, u>
    case Bk.Term.Lab{k}:
      FromLab<ds, k, u>
    case Bk.Term.Mat{k, h, m}:
      FromMat<ds, k, h, m, u>
    case Bk.Term.Efq{}:
      FromEfq<ds, u>
    case Bk.Term.Eql{a, b, T}:
      FromEql<ds, a, b, T, u>
    case Bk.Term.Rfl{}:
      FromRfl<ds, u>
    case Bk.Term.Rwt{e, P, f}:
      FromRwt<ds, e, P, f, u>

def from(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, p: MP.Step<ds, t, u>) -> From(ds, t, u):
  match p:
    case MP.Step.leaf{At.Leaf.var{+i}, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Var{i}, et) : From(ds, _, u)
      FromVar.same{eu}
    case MP.Step.leaf{At.Leaf.ref{+k}, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : From(ds, _, u)
      FromRef.same{eu}
    case MP.Step.two{MP.R2.same{At.F2.ann{}}, +x, +x2, +T, +T2, +px, +pT, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ann{x, T}, et) : From(ds, _, u)
      FromAnn.same{x2, T2, px, pT, eu}
    case MP.Step.two{MP.R2.same{At.F2.let{+q}}, +v, +v2, +f, +f2, +pv, +pf, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Let{q, v, f}, et) : From(ds, _, u)
      FromLet.same{v2, f2, pv, pf, eu}
    case MP.Step.one{MP.R1.typ{}, +q, +q2, +pq, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Typ{q}, et) : From(ds, _, u)
      FromTyp.same{q2, pq, eu}
    case MP.Step.two{MP.R2.same{At.F2.min{}}, +a, +a2, +b, +b2, +pa, +pb, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : From(ds, _, u)
      FromMin.same{a2, b2, pa, pb, eu}
    case MP.Step.two{MP.R2.same{At.F2.all{+q}}, +A, +A2, +B, +B2, +pA, +pB, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.All{q, A, B}, et) : From(ds, _, u)
      FromAll.same{A2, B2, pA, pB, eu}
    case MP.Step.one{MP.R1.lam{+q, +p, +ep}, +f, +f2, +pf, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Lam{q, f}, et) : From(ds, _, u)
      FromLam.same{p, f2, pf, ep, eu}
    case MP.Step.two{MP.R2.same{At.F2.app{+q}}, +f, +f2, +x, +x2, +pf, +px, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, f, x}, et) : From(ds, _, u)
      FromApp.same{f2, x2, pf, px, eu}
    case MP.Step.two{MP.R2.same{At.F2.sig{+q}}, +A, +A2, +B, +B2, +pA, +pB, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Sig{q, A, B}, et) : From(ds, _, u)
      FromSig.same{A2, B2, pA, pB, eu}
    case MP.Step.two{MP.R2.same{At.F2.tup{+q}}, +a, +a2, +b, +b2, +pa, +pb, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a, b}, et) : From(ds, _, u)
      FromTup.same{a2, b2, pa, pb, eu}
    case MP.Step.one{MP.R1.prj{}, +h, +h2, +ph, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Prj{h}, et) : From(ds, _, u)
      FromPrj.same{h2, ph, eu}
    case MP.Step.form{At.F0.enu{+ks}, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Enu{ks}, et) : From(ds, _, u)
      FromEnu.same{eu}
    case MP.Step.form{At.F0.lab{+k}, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Lab{k}, et) : From(ds, _, u)
      FromLab.same{eu}
    case MP.Step.two{MP.R2.same{At.F2.mat{+k}}, +h, +h2, +m, +m2, +ph, +pm, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, et) : From(ds, _, u)
      FromMat.same{h2, m2, ph, pm, eu}
    case MP.Step.form{At.F0.efq{}, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Efq{}, et) : From(ds, _, u)
      FromEfq.same{eu}
    case MP.Step.three{MP.R3.same{At.F3.eql{}}, +a, +a2, +b, +b2, +T, +T2, +pa, +pb, +pT, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Eql{a, b, T}, et) : From(ds, _, u)
      FromEql.same{a2, b2, T2, pa, pb, pT, eu}
    case MP.Step.form{At.F0.rfl{}, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rfl{}, et) : From(ds, _, u)
      FromRfl.same{eu}
    case MP.Step.three{MP.R3.same{At.F3.rwt{}}, +e, +e2, +P, +P2, +f, +f2, +pe, +pP, +pf, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rwt{e, P, f}, et) : From(ds, _, u)
      FromRwt.same{e2, P2, f2, pe, pP, pf, eu}
    case MP.Step.delta{+k, +n, +T, +o, +eg, +ec, +et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : From(ds, _, u)
      FromRef.delta{n, T, o, eg, ec}
    case MP.Step.to{MP.R0.unann{+T}, +x, +px, +et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ann{x, T}, et) : From(ds, _, u)
      FromAnn.un{px}
    case MP.Step.two{MP.R2.unlet{+q}, +v, +v2, +f, +f2, +pv, +pf, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Let{q, v, f}, et) : From(ds, _, u)
      FromLet.un{v2, f2, pv, pf, eu}
    case MP.Step.two{MP.R2.beta{+q, +p}, +x, +x2, +f, +f2, +px, +pf, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, et) : From(ds, _, u)
      FromApp.beta{p, f, f2, x2, pf, px, {==}, eu}
    case MP.Step.three{MP.R3.split{+q, +r}, +h, +h2, +a, +a2, +b, +b2, +ph, +pa, +pb, +et, +eu}:
      %Equal.sym(Bk.Term, t, Te.App.Prj(q, h, r, a, b), et) : From(ds, _, u)
      FromApp.split{r, h, h2, a, a2, b, b2, ph, pa, pb, {==}, {==}, eu}
    case MP.Step.to{MP.R0.hit{+q, +k, +m}, +h, +ph, +et}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, et) : From(ds, _, u)
      FromApp.hit{k, h, m, ph, {==}, {==}}
    case MP.Step.one{MP.R1.miss{+q, +j, +k, +h, +ne}, +m, +m2, +pm, +et, +eu}:
      %Equal.sym(Bk.Term, t, Te.App.Mat(q, k, h, m, j), et) : From(ds, _, u)
      FromApp.miss{j, k, h, m, m2, pm, ne, {==}, {==}, eu}
    case MP.Step.to{MP.R0.cast{+P}, +f, +pf, +et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, et) : From(ds, _, u)
      FromRwt.cast{pf, {==}}
    case MP.Step.two{MP.R2.meet{}, +a, +a2, +b, +b2, +pa, +pb, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : From(ds, _, u)
      FromMin.meet{a2, b2, pa, pb, eu}

# a label steps to itself
def lab(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -u: Bk.Term, s: MP.Step<ds, Bk.Term.Lab{k}, u>) -> {u == Bk.Term.Lab{k} : Bk.Term}:
  {\{FromLab.same: eu => eu; \{}} : @f: FromLab<ds, k, u> -> {u == Bk.Term.Lab{k} : Bk.Term}}(from(ds, Bk.Term.Lab{k}, u, s))
