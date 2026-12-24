import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../../Compiler/Prims/proofs/kit.bend as Pk
import ../impl.bend as Th
import ./par.bend as P
import ./meta_subst.bend as MS

# Reduction under shift and substitution
# ======================================
#
# bend/bend2/bendtt.lean, S2: par_ren, par_sub, par_inst, and so for runs of steps. The book
# is a value (+ds), since the case of δ reads the body of the def to see that it is closed. A
# step is not Data, so the steps between two environments are kept as Step, a copy of Th.Par
# that is Data. The cases of the rules are made by a script from a table of the rules.

# The body of a def
# -----------------

# a term that is u
type Got<-u: Bk.Term> is Data:
  Got{v: Bk.Term, e: {v == u : Bk.Term}}

def Got.body(m: Maybe<Bk.Def>) -> Bk.Term:
  match m:
    case None{}:
      Bk.Term.Efq{}
    case Some{Bk.Def{_, _, v, _}}:
      v

def Got.none(m: Maybe<Bk.Def>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

# the body of a def that the book has, as a value
def Got.of(-u: Bk.Term, m: Maybe<Bk.Def>, -n: List<&2, Word(8n)>, -T: Bk.Term, -o: Bool, e: {m == Some{Bk.Def{n, T, u, o}} : Maybe<Bk.Def>}) -> Got<u>:
  match m:
    case None{}:
      Empty.absurd(Got<u>, (%e : Got.none(_); Unit{} : Empty))
    case Some{+d}:
      Got{Got.body(Some{d}), Equal.cong(Maybe<Bk.Def>, Bk.Term, x => Got.body(x), Some{d}, Some{Bk.Def{n, T, u, o}}, e)}

def Got.shift(-u: Bk.Term, g: Got<u>, +d: Nat, +c: Nat, ec: {Th.Term.is_closed(u, 0n) == True{} : Bool}) -> {u == Ev.Term.shift(u, d, c) : Bk.Term}:
  match g:
    case Got{+v, +e}:
      %e : {_ == Ev.Term.shift(_, d, c) : Bk.Term}
      MS.closed_up(v, d, c, (%Equal.sym(Bk.Term, v, u, e) : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ec))

def Got.subst(-u: Bk.Term, g: Got<u>, +e2: List<&2, Bk.Term>, +d: Nat, ec: {Th.Term.is_closed(u, 0n) == True{} : Bool}) -> {u == Ev.Term.subst(u, e2, d) : Bk.Term}:
  match g:
    case Got{+v, +e}:
      %e : {_ == Ev.Term.subst(_, e2, d) : Bk.Term}
      MS.closed_any(v, e2, d, (%Equal.sym(Bk.Term, v, u, e) : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ec))

# Steps as Data
# -------------

# a parallel step that can be used more than once: Th.Par, rule for rule, as Data
type Step<-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term> is Data:
  Step.var{i: Nat, et: {t == Bk.Term.Var{i} : Bk.Term}, eu: {u == Bk.Term.Var{i} : Bk.Term}}
  Step.ref{k: List<&2, Word(8n)>, et: {t == Bk.Term.Ref{k} : Bk.Term}, eu: {u == Bk.Term.Ref{k} : Bk.Term}}
  Step.ann{x: Bk.Term, x2: Bk.Term, T: Bk.Term, T2: Bk.Term, px: Step<ds, x, x2>, pT: Step<ds, T, T2>, et: {t == Bk.Term.Ann{x, T} : Bk.Term}, eu: {u == Bk.Term.Ann{x2, T2} : Bk.Term}}
  Step.lett{q: Bk.Quan, v: Bk.Term, v2: Bk.Term, f: Bk.Term, f2: Bk.Term, pv: Step<ds, v, v2>, pf: Step<ds, f, f2>, et: {t == Bk.Term.Let{q, v, f} : Bk.Term}, eu: {u == Bk.Term.Let{q, v2, f2} : Bk.Term}}
  Step.typ{q: Bk.Term, q2: Bk.Term, pq: Step<ds, q, q2>, et: {t == Bk.Term.Typ{q} : Bk.Term}, eu: {u == Bk.Term.Typ{q2} : Bk.Term}}
  Step.min{a: Bk.Term, a2: Bk.Term, b: Bk.Term, b2: Bk.Term, pa: Step<ds, a, a2>, pb: Step<ds, b, b2>, et: {t == Bk.Term.Min{a, b} : Bk.Term}, eu: {u == Bk.Term.Min{a2, b2} : Bk.Term}}
  Step.all{q: Bk.Quan, A: Bk.Term, A2: Bk.Term, B: Bk.Term, B2: Bk.Term, pA: Step<ds, A, A2>, pB: Step<ds, B, B2>, et: {t == Bk.Term.All{q, A, B} : Bk.Term}, eu: {u == Bk.Term.All{q, A2, B2} : Bk.Term}}
  Step.lam{q: Bk.Quan, p: Bk.Quan, f: Bk.Term, f2: Bk.Term, pf: Step<ds, f, f2>, ep: {Th.Quan.lams_as(p, q) == True{} : Bool}, et: {t == Bk.Term.Lam{q, f} : Bk.Term}, eu: {u == Bk.Term.Lam{p, f2} : Bk.Term}}
  Step.app{q: Bk.Quan, f: Bk.Term, f2: Bk.Term, x: Bk.Term, x2: Bk.Term, pf: Step<ds, f, f2>, px: Step<ds, x, x2>, et: {t == Bk.Term.App{q, f, x} : Bk.Term}, eu: {u == Bk.Term.App{q, f2, x2} : Bk.Term}}
  Step.sig{q: Bk.Quan, A: Bk.Term, A2: Bk.Term, B: Bk.Term, B2: Bk.Term, pA: Step<ds, A, A2>, pB: Step<ds, B, B2>, et: {t == Bk.Term.Sig{q, A, B} : Bk.Term}, eu: {u == Bk.Term.Sig{q, A2, B2} : Bk.Term}}
  Step.tup{q: Bk.Quan, a: Bk.Term, a2: Bk.Term, b: Bk.Term, b2: Bk.Term, pa: Step<ds, a, a2>, pb: Step<ds, b, b2>, et: {t == Bk.Term.Tup{q, a, b} : Bk.Term}, eu: {u == Bk.Term.Tup{q, a2, b2} : Bk.Term}}
  Step.prj{h: Bk.Term, h2: Bk.Term, ph: Step<ds, h, h2>, et: {t == Bk.Term.Prj{h} : Bk.Term}, eu: {u == Bk.Term.Prj{h2} : Bk.Term}}
  Step.enu{ks: List<&2, List<&2, Word(8n)>>, et: {t == Bk.Term.Enu{ks} : Bk.Term}, eu: {u == Bk.Term.Enu{ks} : Bk.Term}}
  Step.lab{k: List<&2, Word(8n)>, et: {t == Bk.Term.Lab{k} : Bk.Term}, eu: {u == Bk.Term.Lab{k} : Bk.Term}}
  Step.mat{k: List<&2, Word(8n)>, h: Bk.Term, h2: Bk.Term, m: Bk.Term, m2: Bk.Term, ph: Step<ds, h, h2>, pm: Step<ds, m, m2>, et: {t == Bk.Term.Mat{k, h, m} : Bk.Term}, eu: {u == Bk.Term.Mat{k, h2, m2} : Bk.Term}}
  Step.efq{et: {t == Bk.Term.Efq{} : Bk.Term}, eu: {u == Bk.Term.Efq{} : Bk.Term}}
  Step.eql{a: Bk.Term, a2: Bk.Term, b: Bk.Term, b2: Bk.Term, T: Bk.Term, T2: Bk.Term, pa: Step<ds, a, a2>, pb: Step<ds, b, b2>, pT: Step<ds, T, T2>, et: {t == Bk.Term.Eql{a, b, T} : Bk.Term}, eu: {u == Bk.Term.Eql{a2, b2, T2} : Bk.Term}}
  Step.rfl{et: {t == Bk.Term.Rfl{} : Bk.Term}, eu: {u == Bk.Term.Rfl{} : Bk.Term}}
  Step.rwt{e: Bk.Term, e2: Bk.Term, P: Bk.Term, P2: Bk.Term, f: Bk.Term, f2: Bk.Term, pe: Step<ds, e, e2>, pP: Step<ds, P, P2>, pf: Step<ds, f, f2>, et: {t == Bk.Term.Rwt{e, P, f} : Bk.Term}, eu: {u == Bk.Term.Rwt{e2, P2, f2} : Bk.Term}}
  Step.delta{k: List<&2, Word(8n)>, n: List<&2, Word(8n)>, T: Bk.Term, o: Bool, eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, u, o}} : Maybe<Bk.Def>}, ec: {Th.Term.is_closed(u, 0n) == True{} : Bool}, et: {t == Bk.Term.Ref{k} : Bk.Term}}
  Step.unann{x: Bk.Term, T: Bk.Term, px: Step<ds, x, u>, et: {t == Bk.Term.Ann{x, T} : Bk.Term}}
  Step.unlet{q: Bk.Quan, v: Bk.Term, v2: Bk.Term, f: Bk.Term, f2: Bk.Term, pv: Step<ds, v, v2>, pf: Step<ds, f, f2>, et: {t == Bk.Term.Let{q, v, f} : Bk.Term}, eu: {u == Ev.Term.inst(f2, v2) : Bk.Term}}
  Step.beta{q: Bk.Quan, p: Bk.Quan, f: Bk.Term, f2: Bk.Term, x: Bk.Term, x2: Bk.Term, pf: Step<ds, f, f2>, px: Step<ds, x, x2>, et: {t == Bk.Term.App{q, Bk.Term.Lam{p, f}, x} : Bk.Term}, eu: {u == Ev.Term.inst(f2, x2) : Bk.Term}}
  Step.split{q: Bk.Quan, r: Bk.Quan, h: Bk.Term, h2: Bk.Term, a: Bk.Term, a2: Bk.Term, b: Bk.Term, b2: Bk.Term, ph: Step<ds, h, h2>, pa: Step<ds, a, a2>, pb: Step<ds, b, b2>, et: {t == Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}} : Bk.Term}, eu: {u == Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2} : Bk.Term}}
  Step.hit{q: Bk.Quan, k: List<&2, Word(8n)>, h: Bk.Term, m: Bk.Term, ph: Step<ds, h, u>, et: {t == Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}} : Bk.Term}}
  Step.miss{q: Bk.Quan, j: List<&2, Word(8n)>, k: List<&2, Word(8n)>, h: Bk.Term, m: Bk.Term, m2: Bk.Term, pm: Step<ds, m, m2>, ne: {Sd.Name.is_eq(j, k) == False{} : Bool}, et: {t == Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}} : Bk.Term}, eu: {u == Bk.Term.App{q, m2, Bk.Term.Lab{j}} : Bk.Term}}
  Step.cast{P: Bk.Term, f: Bk.Term, pf: Step<ds, f, u>, et: {t == Bk.Term.Rwt{Bk.Term.Rfl{}, P, f} : Bk.Term}}
  Step.meet{a: Bk.Term, a2: Bk.Term, b: Bk.Term, b2: Bk.Term, pa: Step<ds, a, a2>, pb: Step<ds, b, b2>, et: {t == Bk.Term.Min{a, b} : Bk.Term}, eu: {u == Th.Term.qmin(a2, b2) : Bk.Term}}

# a step, kept
def Step.of(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, p: Th.Par<ds, t, u>) -> Step<ds, t, u>:
  match p:
    case Th.Par.var{i, et, eu}:
      Step.var{i, et, eu}
    case Th.Par.ref{k, et, eu}:
      Step.ref{k, et, eu}
    case Th.Par.ann{x, x2, T, T2, px, pT, et, eu}:
      Step.ann{x, x2, T, T2, Step.of(ds, x, x2, px), Step.of(ds, T, T2, pT), et, eu}
    case Th.Par.lett{q, v, v2, f, f2, pv, pf, et, eu}:
      Step.lett{q, v, v2, f, f2, Step.of(ds, v, v2, pv), Step.of(ds, f, f2, pf), et, eu}
    case Th.Par.typ{q, q2, pq, et, eu}:
      Step.typ{q, q2, Step.of(ds, q, q2, pq), et, eu}
    case Th.Par.min{a, a2, b, b2, pa, pb, et, eu}:
      Step.min{a, a2, b, b2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), et, eu}
    case Th.Par.all{q, A, A2, B, B2, pA, pB, et, eu}:
      Step.all{q, A, A2, B, B2, Step.of(ds, A, A2, pA), Step.of(ds, B, B2, pB), et, eu}
    case Th.Par.lam{q, p, f, f2, pf, ep, et, eu}:
      Step.lam{q, p, f, f2, Step.of(ds, f, f2, pf), ep, et, eu}
    case Th.Par.app{q, f, f2, x, x2, pf, px, et, eu}:
      Step.app{q, f, f2, x, x2, Step.of(ds, f, f2, pf), Step.of(ds, x, x2, px), et, eu}
    case Th.Par.sig{q, A, A2, B, B2, pA, pB, et, eu}:
      Step.sig{q, A, A2, B, B2, Step.of(ds, A, A2, pA), Step.of(ds, B, B2, pB), et, eu}
    case Th.Par.tup{q, a, a2, b, b2, pa, pb, et, eu}:
      Step.tup{q, a, a2, b, b2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), et, eu}
    case Th.Par.prj{h, h2, ph, et, eu}:
      Step.prj{h, h2, Step.of(ds, h, h2, ph), et, eu}
    case Th.Par.enu{ks, et, eu}:
      Step.enu{ks, et, eu}
    case Th.Par.lab{k, et, eu}:
      Step.lab{k, et, eu}
    case Th.Par.mat{k, h, h2, m, m2, ph, pm, et, eu}:
      Step.mat{k, h, h2, m, m2, Step.of(ds, h, h2, ph), Step.of(ds, m, m2, pm), et, eu}
    case Th.Par.efq{et, eu}:
      Step.efq{et, eu}
    case Th.Par.eql{a, a2, b, b2, T, T2, pa, pb, pT, et, eu}:
      Step.eql{a, a2, b, b2, T, T2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), Step.of(ds, T, T2, pT), et, eu}
    case Th.Par.rfl{et, eu}:
      Step.rfl{et, eu}
    case Th.Par.rwt{e, e2, P, P2, f, f2, pe, pP, pf, et, eu}:
      Step.rwt{e, e2, P, P2, f, f2, Step.of(ds, e, e2, pe), Step.of(ds, P, P2, pP), Step.of(ds, f, f2, pf), et, eu}
    case Th.Par.delta{k, n, T, o, eg, ec, et}:
      Step.delta{k, n, T, o, eg, ec, et}
    case Th.Par.unann{x, T, px, et}:
      Step.unann{x, T, Step.of(ds, x, u, px), et}
    case Th.Par.unlet{q, v, v2, f, f2, pv, pf, et, eu}:
      Step.unlet{q, v, v2, f, f2, Step.of(ds, v, v2, pv), Step.of(ds, f, f2, pf), et, eu}
    case Th.Par.beta{q, p, f, f2, x, x2, pf, px, et, eu}:
      Step.beta{q, p, f, f2, x, x2, Step.of(ds, f, f2, pf), Step.of(ds, x, x2, px), et, eu}
    case Th.Par.split{q, r, h, h2, a, a2, b, b2, ph, pa, pb, et, eu}:
      Step.split{q, r, h, h2, a, a2, b, b2, Step.of(ds, h, h2, ph), Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), et, eu}
    case Th.Par.hit{q, k, h, m, ph, et}:
      Step.hit{q, k, h, m, Step.of(ds, h, u, ph), et}
    case Th.Par.miss{q, j, k, h, m, m2, pm, ne, et, eu}:
      Step.miss{q, j, k, h, m, m2, Step.of(ds, m, m2, pm), ne, et, eu}
    case Th.Par.cast{P, f, pf, et}:
      Step.cast{P, f, Step.of(ds, f, u, pf), et}
    case Th.Par.meet{a, a2, b, b2, pa, pb, et, eu}:
      Step.meet{a, a2, b, b2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), et, eu}

# a kept step, as a step
def Step.par(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, s: Step<ds, t, u>) -> Th.Par<ds, t, u>:
  match s:
    case Step.var{i, et, eu}:
      Th.Par.var{i, et, eu}
    case Step.ref{k, et, eu}:
      Th.Par.ref{k, et, eu}
    case Step.ann{x, x2, T, T2, px, pT, et, eu}:
      Th.Par.ann{x, x2, T, T2, Step.par(ds, x, x2, px), Step.par(ds, T, T2, pT), et, eu}
    case Step.lett{q, v, v2, f, f2, pv, pf, et, eu}:
      Th.Par.lett{q, v, v2, f, f2, Step.par(ds, v, v2, pv), Step.par(ds, f, f2, pf), et, eu}
    case Step.typ{q, q2, pq, et, eu}:
      Th.Par.typ{q, q2, Step.par(ds, q, q2, pq), et, eu}
    case Step.min{a, a2, b, b2, pa, pb, et, eu}:
      Th.Par.min{a, a2, b, b2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), et, eu}
    case Step.all{q, A, A2, B, B2, pA, pB, et, eu}:
      Th.Par.all{q, A, A2, B, B2, Step.par(ds, A, A2, pA), Step.par(ds, B, B2, pB), et, eu}
    case Step.lam{q, p, f, f2, pf, ep, et, eu}:
      Th.Par.lam{q, p, f, f2, Step.par(ds, f, f2, pf), ep, et, eu}
    case Step.app{q, f, f2, x, x2, pf, px, et, eu}:
      Th.Par.app{q, f, f2, x, x2, Step.par(ds, f, f2, pf), Step.par(ds, x, x2, px), et, eu}
    case Step.sig{q, A, A2, B, B2, pA, pB, et, eu}:
      Th.Par.sig{q, A, A2, B, B2, Step.par(ds, A, A2, pA), Step.par(ds, B, B2, pB), et, eu}
    case Step.tup{q, a, a2, b, b2, pa, pb, et, eu}:
      Th.Par.tup{q, a, a2, b, b2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), et, eu}
    case Step.prj{h, h2, ph, et, eu}:
      Th.Par.prj{h, h2, Step.par(ds, h, h2, ph), et, eu}
    case Step.enu{ks, et, eu}:
      Th.Par.enu{ks, et, eu}
    case Step.lab{k, et, eu}:
      Th.Par.lab{k, et, eu}
    case Step.mat{k, h, h2, m, m2, ph, pm, et, eu}:
      Th.Par.mat{k, h, h2, m, m2, Step.par(ds, h, h2, ph), Step.par(ds, m, m2, pm), et, eu}
    case Step.efq{et, eu}:
      Th.Par.efq{et, eu}
    case Step.eql{a, a2, b, b2, T, T2, pa, pb, pT, et, eu}:
      Th.Par.eql{a, a2, b, b2, T, T2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), Step.par(ds, T, T2, pT), et, eu}
    case Step.rfl{et, eu}:
      Th.Par.rfl{et, eu}
    case Step.rwt{e, e2, P, P2, f, f2, pe, pP, pf, et, eu}:
      Th.Par.rwt{e, e2, P, P2, f, f2, Step.par(ds, e, e2, pe), Step.par(ds, P, P2, pP), Step.par(ds, f, f2, pf), et, eu}
    case Step.delta{k, n, T, o, eg, ec, et}:
      Th.Par.delta{k, n, T, o, eg, ec, et}
    case Step.unann{x, T, px, et}:
      Th.Par.unann{x, T, Step.par(ds, x, u, px), et}
    case Step.unlet{q, v, v2, f, f2, pv, pf, et, eu}:
      Th.Par.unlet{q, v, v2, f, f2, Step.par(ds, v, v2, pv), Step.par(ds, f, f2, pf), et, eu}
    case Step.beta{q, p, f, f2, x, x2, pf, px, et, eu}:
      Th.Par.beta{q, p, f, f2, x, x2, Step.par(ds, f, f2, pf), Step.par(ds, x, x2, px), et, eu}
    case Step.split{q, r, h, h2, a, a2, b, b2, ph, pa, pb, et, eu}:
      Th.Par.split{q, r, h, h2, a, a2, b, b2, Step.par(ds, h, h2, ph), Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), et, eu}
    case Step.hit{q, k, h, m, ph, et}:
      Th.Par.hit{q, k, h, m, Step.par(ds, h, u, ph), et}
    case Step.miss{q, j, k, h, m, m2, pm, ne, et, eu}:
      Th.Par.miss{q, j, k, h, m, m2, Step.par(ds, m, m2, pm), ne, et, eu}
    case Step.cast{P, f, pf, et}:
      Th.Par.cast{P, f, Step.par(ds, f, u, pf), et}
    case Step.meet{a, a2, b, b2, pa, pb, et, eu}:
      Th.Par.meet{a, a2, b, b2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), et, eu}

# The meet of two quantities
# -------------------------

# a term that passes the test of a quantity is its label
def is_quan_lab(+t: Bk.Term, +q: Bk.Quan, +h: {True{} == Th.Term.is_quan(t, q) : Bool}) -> {Th.Term.quan(q) == t : Bk.Term}:
  match t:
    case Bk.Term.Var{p0}:
      K.ft({Th.Term.quan(q) == Bk.Term.Var{p0} : Bk.Term}, h)
    case Bk.Term.Ref{p0}:
      K.ft({Th.Term.quan(q) == Bk.Term.Ref{p0} : Bk.Term}, h)
    case Bk.Term.Ann{p0, p1}:
      K.ft({Th.Term.quan(q) == Bk.Term.Ann{p0, p1} : Bk.Term}, h)
    case Bk.Term.Let{p0, p1, p2}:
      K.ft({Th.Term.quan(q) == Bk.Term.Let{p0, p1, p2} : Bk.Term}, h)
    case Bk.Term.Typ{p0}:
      K.ft({Th.Term.quan(q) == Bk.Term.Typ{p0} : Bk.Term}, h)
    case Bk.Term.Min{p0, p1}:
      K.ft({Th.Term.quan(q) == Bk.Term.Min{p0, p1} : Bk.Term}, h)
    case Bk.Term.All{p0, p1, p2}:
      K.ft({Th.Term.quan(q) == Bk.Term.All{p0, p1, p2} : Bk.Term}, h)
    case Bk.Term.Lam{p0, p1}:
      K.ft({Th.Term.quan(q) == Bk.Term.Lam{p0, p1} : Bk.Term}, h)
    case Bk.Term.App{p0, p1, p2}:
      K.ft({Th.Term.quan(q) == Bk.Term.App{p0, p1, p2} : Bk.Term}, h)
    case Bk.Term.Sig{p0, p1, p2}:
      K.ft({Th.Term.quan(q) == Bk.Term.Sig{p0, p1, p2} : Bk.Term}, h)
    case Bk.Term.Tup{p0, p1, p2}:
      K.ft({Th.Term.quan(q) == Bk.Term.Tup{p0, p1, p2} : Bk.Term}, h)
    case Bk.Term.Prj{p0}:
      K.ft({Th.Term.quan(q) == Bk.Term.Prj{p0} : Bk.Term}, h)
    case Bk.Term.Enu{p0}:
      K.ft({Th.Term.quan(q) == Bk.Term.Enu{p0} : Bk.Term}, h)
    case Bk.Term.Mat{p0, p1, p2}:
      K.ft({Th.Term.quan(q) == Bk.Term.Mat{p0, p1, p2} : Bk.Term}, h)
    case Bk.Term.Efq{}:
      K.ft({Th.Term.quan(q) == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Eql{p0, p1, p2}:
      K.ft({Th.Term.quan(q) == Bk.Term.Eql{p0, p1, p2} : Bk.Term}, h)
    case Bk.Term.Rfl{}:
      K.ft({Th.Term.quan(q) == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Rwt{p0, p1, p2}:
      K.ft({Th.Term.quan(q) == Bk.Term.Rwt{p0, p1, p2} : Bk.Term}, h)
    case Bk.Term.Lab{k}:
      Equal.cong(List<&2, Word(8n)>, Bk.Term, n => Bk.Term.Lab{n}, Ev.Quan.name(q), k, Equal.sym(List<&2, Word(8n)>, k, Ev.Quan.name(q), Pk.name.eq(k, Ev.Quan.name(q), Equal.sym(Bool, True{}, Sd.Name.is_eq(k, Ev.Quan.name(q)), h))))

# how the meet of a and b comes (Lean: qmin_view)
type QV<-a: Bk.Term, -b: Bk.Term> is Data:
  QV.l2{ea: {Th.Term.quan(Bk.Quan.Q2{}) == a : Bk.Term}}
  QV.r2{eb: {Th.Term.quan(Bk.Quan.Q2{}) == b : Bk.Term}}
  QV.l0{ea: {Th.Term.quan(Bk.Quan.Q0{}) == a : Bk.Term}}
  QV.r0{eb: {Th.Term.quan(Bk.Quan.Q0{}) == b : Bk.Term}}
  QV.b1{ea: {Th.Term.quan(Bk.Quan.Q1{}) == a : Bk.Term}, eb: {Th.Term.quan(Bk.Quan.Q1{}) == b : Bk.Term}}
  QV.min{e: {Bk.Term.Min{a, b} == Th.Term.qmin(a, b) : Bk.Term}}

def QV.go(b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, +a: Bk.Term, +b: Bk.Term, +h1: {b1 == Th.Term.is_quan(a, Bk.Quan.Q2{}) : Bool}, +h2: {b2 == Th.Term.is_quan(b, Bk.Quan.Q2{}) : Bool}, +h3: {b3 == Th.Term.is_quan(a, Bk.Quan.Q0{}) : Bool}, +h4: {b4 == Th.Term.is_quan(b, Bk.Quan.Q0{}) : Bool}, +h5: {b5 == Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{})) : Bool}) -> QV<a, b>:
  match b1 b2 b3 b4 b5:
    case True{} _ _ _ _:
      QV.l2{is_quan_lab(a, Bk.Quan.Q2{}, h1)}
    case False{} True{} _ _ _:
      QV.r2{is_quan_lab(b, Bk.Quan.Q2{}, h2)}
    case False{} False{} True{} _ _:
      QV.l0{is_quan_lab(a, Bk.Quan.Q0{}, h3)}
    case False{} False{} False{} True{} _:
      QV.r0{is_quan_lab(b, Bk.Quan.Q0{}, h4)}
    case False{} False{} False{} False{} True{}:
      QV.b1{is_quan_lab(a, Bk.Quan.Q1{}, Equal.sym(Bool, Th.Term.is_quan(a, Bk.Quan.Q1{}), True{}, K.and.l(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{}), Equal.sym(Bool, True{}, Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{})), h5)))), is_quan_lab(b, Bk.Quan.Q1{}, Equal.sym(Bool, Th.Term.is_quan(b, Bk.Quan.Q1{}), True{}, K.and.r(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{}), Equal.sym(Bool, True{}, Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{})), h5))))}
    case False{} False{} False{} False{} False{}:
      QV.min{(
      %h1 : {Bk.Term.Min{a, b} == Th.Term.qmin.pick(_, Th.Term.is_quan(b, Bk.Quan.Q2{}), Th.Term.is_quan(a, Bk.Quan.Q0{}), Th.Term.is_quan(b, Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{})), a, b) : Bk.Term}
      %h2 : {Bk.Term.Min{a, b} == Th.Term.qmin.pick(False{}, _, Th.Term.is_quan(a, Bk.Quan.Q0{}), Th.Term.is_quan(b, Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{})), a, b) : Bk.Term}
      %h3 : {Bk.Term.Min{a, b} == Th.Term.qmin.pick(False{}, False{}, _, Th.Term.is_quan(b, Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{})), a, b) : Bk.Term}
      %h4 : {Bk.Term.Min{a, b} == Th.Term.qmin.pick(False{}, False{}, False{}, _, Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{})), a, b) : Bk.Term}
      %h5 : {Bk.Term.Min{a, b} == Th.Term.qmin.pick(False{}, False{}, False{}, False{}, _, a, b) : Bk.Term}
      {==})}

def QV.of(+a: Bk.Term, +b: Bk.Term) -> QV<a, b>:
  QV.go(Th.Term.is_quan(a, Bk.Quan.Q2{}), Th.Term.is_quan(b, Bk.Quan.Q2{}), Th.Term.is_quan(a, Bk.Quan.Q0{}), Th.Term.is_quan(b, Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{})), a, b, {==}, {==}, {==}, {==}, {==})

def qmin_r2.if(bx: Bool, +x: Bk.Term, +h: {bx == Th.Term.is_quan(x, Bk.Quan.Q2{}) : Bool}) -> {x == Th.Term.qmin.pick(bx, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q2{}), Bk.Quan.Q2{}), Th.Term.is_quan(x, Bk.Quan.Q0{}), Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q2{}), Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(x, Bk.Quan.Q1{}), Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q2{}), Bk.Quan.Q1{})), x, Th.Term.quan(Bk.Quan.Q2{})) : Bk.Term}:
  match bx:
    case True{}:
      Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q2{}), x, is_quan_lab(x, Bk.Quan.Q2{}, h))
    case False{}:
      {==}

# the meet with the label of 2 on the right (Lean: qmin_eq)
def qmin_r2(+x: Bk.Term) -> {x == Th.Term.qmin(x, Th.Term.quan(Bk.Quan.Q2{})) : Bk.Term}:
  qmin_r2.if(Th.Term.is_quan(x, Bk.Quan.Q2{}), x, {==})

def qmin_l0.if(bx: Bool, -x: Bk.Term) -> {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin.pick(Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q2{}), bx, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q0{}), Th.Term.is_quan(x, Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q1{}), Th.Term.is_quan(x, Bk.Quan.Q1{})), Th.Term.quan(Bk.Quan.Q0{}), x) : Bk.Term}:
  match bx:
    case True{}:
      {==}
    case False{}:
      {==}

# the meet with the label of 0 on the left (Lean: qmin_eq)
def qmin_l0(+x: Bk.Term) -> {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin(Th.Term.quan(Bk.Quan.Q0{}), x) : Bk.Term}:
  qmin_l0.if(Th.Term.is_quan(x, Bk.Quan.Q2{}), x)

def qmin_r0.if(bx: Bool, by: Bool, -x: Bk.Term) -> {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin.pick(bx, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q2{}), by, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(x, Bk.Quan.Q1{}), Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q1{})), x, Th.Term.quan(Bk.Quan.Q0{})) : Bk.Term}:
  match bx by:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# the meet with the label of 0 on the right (Lean: qmin_eq)
def qmin_r0(+x: Bk.Term) -> {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin(x, Th.Term.quan(Bk.Quan.Q0{})) : Bk.Term}:
  qmin_r0.if(Th.Term.is_quan(x, Bk.Quan.Q2{}), Th.Term.is_quan(x, Bk.Quan.Q0{}), x)

# Shift
# -----

def meet.shift(-ds: List<&2, Bk.Def>, +A: Bk.Term, +B: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, +d: Nat, +c: Nat, pa: Th.Par<ds, A, Ev.Term.shift(a2, d, c)>, pb: Th.Par<ds, B, Ev.Term.shift(b2, d, c)>, v: QV<a2, b2>) -> Th.Par<ds, Bk.Term.Min{A, B}, Ev.Term.shift(Th.Term.qmin(a2, b2), d, c)>:
  match v:
    case QV.l2{ea}:
      Th.Par.meet{A, Ev.Term.shift(a2, d, c), B, Ev.Term.shift(b2, d, c), pa, pb, {==}, (%ea : {Ev.Term.shift(Th.Term.qmin(_, b2), d, c) == Th.Term.qmin(Ev.Term.shift(_, d, c), Ev.Term.shift(b2, d, c)) : Bk.Term}; {==})}
    case QV.r2{eb}:
      Th.Par.meet{A, Ev.Term.shift(a2, d, c), B, Ev.Term.shift(b2, d, c), pa, pb, {==}, (%eb : {Ev.Term.shift(Th.Term.qmin(a2, _), d, c) == Th.Term.qmin(Ev.Term.shift(a2, d, c), Ev.Term.shift(_, d, c)) : Bk.Term}; %qmin_r2(a2) : {Ev.Term.shift(_, d, c) == Th.Term.qmin(Ev.Term.shift(a2, d, c), Th.Term.quan(Bk.Quan.Q2{})) : Bk.Term}; qmin_r2(Ev.Term.shift(a2, d, c)))}
    case QV.l0{ea}:
      Th.Par.meet{A, Ev.Term.shift(a2, d, c), B, Ev.Term.shift(b2, d, c), pa, pb, {==}, (%ea : {Ev.Term.shift(Th.Term.qmin(_, b2), d, c) == Th.Term.qmin(Ev.Term.shift(_, d, c), Ev.Term.shift(b2, d, c)) : Bk.Term}; %qmin_l0(b2) : {Ev.Term.shift(_, d, c) == Th.Term.qmin(Th.Term.quan(Bk.Quan.Q0{}), Ev.Term.shift(b2, d, c)) : Bk.Term}; qmin_l0(Ev.Term.shift(b2, d, c)))}
    case QV.r0{eb}:
      Th.Par.meet{A, Ev.Term.shift(a2, d, c), B, Ev.Term.shift(b2, d, c), pa, pb, {==}, (%eb : {Ev.Term.shift(Th.Term.qmin(a2, _), d, c) == Th.Term.qmin(Ev.Term.shift(a2, d, c), Ev.Term.shift(_, d, c)) : Bk.Term}; %qmin_r0(a2) : {Ev.Term.shift(_, d, c) == Th.Term.qmin(Ev.Term.shift(a2, d, c), Th.Term.quan(Bk.Quan.Q0{})) : Bk.Term}; qmin_r0(Ev.Term.shift(a2, d, c)))}
    case QV.b1{ea, eb}:
      Th.Par.meet{A, Ev.Term.shift(a2, d, c), B, Ev.Term.shift(b2, d, c), pa, pb, {==}, (%ea : {Ev.Term.shift(Th.Term.qmin(_, b2), d, c) == Th.Term.qmin(Ev.Term.shift(_, d, c), Ev.Term.shift(b2, d, c)) : Bk.Term}; %eb : {Ev.Term.shift(Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), _), d, c) == Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), Ev.Term.shift(_, d, c)) : Bk.Term}; {==})}
    case QV.min{e}:
      %e : Th.Par<ds, Bk.Term.Min{A, B}, Ev.Term.shift(_, d, c)>
      Th.Par.min{A, Ev.Term.shift(a2, d, c), B, Ev.Term.shift(b2, d, c), pa, pb, {==}, {==}}

# a step of two terms is a step of their shifts (Lean: par_ren)
def par_shift(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, p: Th.Par<ds, t, u>, +d: Nat, +c: Nat) -> Th.Par<ds, Ev.Term.shift(t, d, c), Ev.Term.shift(u, d, c)>:
  match p:
    case Th.Par.var{+i, +et, +eu}:
      Th.Par.var{Ev.Term.shift.at(Nat.is_lt(i, c), i, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Var{i}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.Var{i}, eu)}
    case Th.Par.ref{+k, +et, +eu}:
      Th.Par.ref{k, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Ref{k}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.Ref{k}, eu)}
    case Th.Par.ann{+x, +x2, +T, +T2, px, pT, +et, +eu}:
      Th.Par.ann{Ev.Term.shift(x, d, c), Ev.Term.shift(x2, d, c), Ev.Term.shift(T, d, c), Ev.Term.shift(T2, d, c), par_shift(ds, x, x2, px, d, c), par_shift(ds, T, T2, pT, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Ann{x, T}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.Ann{x2, T2}, eu)}
    case Th.Par.lett{+q, +v, +v2, +f, +f2, pv, pf, +et, +eu}:
      Th.Par.lett{q, Ev.Term.shift(v, d, c), Ev.Term.shift(v2, d, c), Ev.Term.shift(f, d, 1n+c), Ev.Term.shift(f2, d, 1n+c), par_shift(ds, v, v2, pv, d, c), par_shift(ds, f, f2, pf, d, 1n+c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Let{q, v, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.Let{q, v2, f2}, eu)}
    case Th.Par.typ{+q, +q2, pq, +et, +eu}:
      Th.Par.typ{Ev.Term.shift(q, d, c), Ev.Term.shift(q2, d, c), par_shift(ds, q, q2, pq, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Typ{q}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.Typ{q2}, eu)}
    case Th.Par.min{+a, +a2, +b, +b2, pa, pb, +et, +eu}:
      Th.Par.min{Ev.Term.shift(a, d, c), Ev.Term.shift(a2, d, c), Ev.Term.shift(b, d, c), Ev.Term.shift(b2, d, c), par_shift(ds, a, a2, pa, d, c), par_shift(ds, b, b2, pb, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Min{a, b}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.Min{a2, b2}, eu)}
    case Th.Par.all{+q, +A, +A2, +B, +B2, pA, pB, +et, +eu}:
      Th.Par.all{q, Ev.Term.shift(A, d, c), Ev.Term.shift(A2, d, c), Ev.Term.shift(B, d, 1n+c), Ev.Term.shift(B2, d, 1n+c), par_shift(ds, A, A2, pA, d, c), par_shift(ds, B, B2, pB, d, 1n+c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.All{q, A, B}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.All{q, A2, B2}, eu)}
    case Th.Par.lam{+q, +p, +f, +f2, pf, +ep, +et, +eu}:
      Th.Par.lam{q, p, Ev.Term.shift(f, d, 1n+c), Ev.Term.shift(f2, d, 1n+c), par_shift(ds, f, f2, pf, d, 1n+c), ep, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Lam{q, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.Lam{p, f2}, eu)}
    case Th.Par.app{+q, +f, +f2, +x, +x2, pf, px, +et, +eu}:
      Th.Par.app{q, Ev.Term.shift(f, d, c), Ev.Term.shift(f2, d, c), Ev.Term.shift(x, d, c), Ev.Term.shift(x2, d, c), par_shift(ds, f, f2, pf, d, c), par_shift(ds, x, x2, px, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.App{q, f, x}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.App{q, f2, x2}, eu)}
    case Th.Par.sig{+q, +A, +A2, +B, +B2, pA, pB, +et, +eu}:
      Th.Par.sig{q, Ev.Term.shift(A, d, c), Ev.Term.shift(A2, d, c), Ev.Term.shift(B, d, 1n+c), Ev.Term.shift(B2, d, 1n+c), par_shift(ds, A, A2, pA, d, c), par_shift(ds, B, B2, pB, d, 1n+c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Sig{q, A, B}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.Sig{q, A2, B2}, eu)}
    case Th.Par.tup{+q, +a, +a2, +b, +b2, pa, pb, +et, +eu}:
      Th.Par.tup{q, Ev.Term.shift(a, d, c), Ev.Term.shift(a2, d, c), Ev.Term.shift(b, d, c), Ev.Term.shift(b2, d, c), par_shift(ds, a, a2, pa, d, c), par_shift(ds, b, b2, pb, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Tup{q, a, b}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.Tup{q, a2, b2}, eu)}
    case Th.Par.prj{+h, +h2, ph, +et, +eu}:
      Th.Par.prj{Ev.Term.shift(h, d, c), Ev.Term.shift(h2, d, c), par_shift(ds, h, h2, ph, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Prj{h}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.Prj{h2}, eu)}
    case Th.Par.enu{+ks, +et, +eu}:
      Th.Par.enu{ks, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Enu{ks}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.Enu{ks}, eu)}
    case Th.Par.lab{+k, +et, +eu}:
      Th.Par.lab{k, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Lab{k}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.Lab{k}, eu)}
    case Th.Par.mat{+k, +h, +h2, +m, +m2, ph, pm, +et, +eu}:
      Th.Par.mat{k, Ev.Term.shift(h, d, c), Ev.Term.shift(h2, d, c), Ev.Term.shift(m, d, c), Ev.Term.shift(m2, d, c), par_shift(ds, h, h2, ph, d, c), par_shift(ds, m, m2, pm, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Mat{k, h, m}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.Mat{k, h2, m2}, eu)}
    case Th.Par.efq{+et, +eu}:
      Th.Par.efq{Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Efq{}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.Efq{}, eu)}
    case Th.Par.eql{+a, +a2, +b, +b2, +T, +T2, pa, pb, pT, +et, +eu}:
      Th.Par.eql{Ev.Term.shift(a, d, c), Ev.Term.shift(a2, d, c), Ev.Term.shift(b, d, c), Ev.Term.shift(b2, d, c), Ev.Term.shift(T, d, c), Ev.Term.shift(T2, d, c), par_shift(ds, a, a2, pa, d, c), par_shift(ds, b, b2, pb, d, c), par_shift(ds, T, T2, pT, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Eql{a, b, T}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.Eql{a2, b2, T2}, eu)}
    case Th.Par.rfl{+et, +eu}:
      Th.Par.rfl{Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Rfl{}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.Rfl{}, eu)}
    case Th.Par.rwt{+e, +e2, +P, +P2, +f, +f2, pe, pP, pf, +et, +eu}:
      Th.Par.rwt{Ev.Term.shift(e, d, c), Ev.Term.shift(e2, d, c), Ev.Term.shift(P, d, 2n+c), Ev.Term.shift(P2, d, 2n+c), Ev.Term.shift(f, d, c), Ev.Term.shift(f2, d, c), par_shift(ds, e, e2, pe, d, c), par_shift(ds, P, P2, pP, d, 2n+c), par_shift(ds, f, f2, pf, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Rwt{e, P, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.Rwt{e2, P2, f2}, eu)}
    case Th.Par.delta{+k, +n, +T, +o, +eg, +ec, +et}:
      %Got.shift(u, Got.of(u, Ev.Book.get(ds, k), n, T, o, eg), d, c, ec) : Th.Par<ds, Ev.Term.shift(t, d, c), _>
      Th.Par.delta{k, n, T, o, eg, ec, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Ref{k}, et)}
    case Th.Par.unann{+x, +T, px, +et}:
      Th.Par.unann{Ev.Term.shift(x, d, c), Ev.Term.shift(T, d, c), par_shift(ds, x, u, px, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Ann{x, T}, et)}
    case Th.Par.unlet{+q, +v, +v2, +f, +f2, pv, pf, +et, +eu}:
      Th.Par.unlet{q, Ev.Term.shift(v, d, c), Ev.Term.shift(v2, d, c), Ev.Term.shift(f, d, 1n+c), Ev.Term.shift(f2, d, 1n+c), par_shift(ds, v, v2, pv, d, c), par_shift(ds, f, f2, pf, d, 1n+c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Let{q, v, f}, et), Equal.trans(Bk.Term, Ev.Term.shift(u, d, c), Ev.Term.shift(Ev.Term.inst(f2, v2), d, c), Ev.Term.inst(Ev.Term.shift(f2, d, 1n+c), Ev.Term.shift(v2, d, c)), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Ev.Term.inst(f2, v2), eu), MS.shift_inst(f2, v2, d, c))}
    case Th.Par.beta{+q, +p, +f, +f2, +x, +x2, pf, px, +et, +eu}:
      Th.Par.beta{q, p, Ev.Term.shift(f, d, 1n+c), Ev.Term.shift(f2, d, 1n+c), Ev.Term.shift(x, d, c), Ev.Term.shift(x2, d, c), par_shift(ds, f, f2, pf, d, 1n+c), par_shift(ds, x, x2, px, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, et), Equal.trans(Bk.Term, Ev.Term.shift(u, d, c), Ev.Term.shift(Ev.Term.inst(f2, x2), d, c), Ev.Term.inst(Ev.Term.shift(f2, d, 1n+c), Ev.Term.shift(x2, d, c)), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Ev.Term.inst(f2, x2), eu), MS.shift_inst(f2, x2, d, c))}
    case Th.Par.split{+q, +r, +h, +h2, +a, +a2, +b, +b2, ph, pa, pb, +et, +eu}:
      Th.Par.split{q, r, Ev.Term.shift(h, d, c), Ev.Term.shift(h2, d, c), Ev.Term.shift(a, d, c), Ev.Term.shift(a2, d, c), Ev.Term.shift(b, d, c), Ev.Term.shift(b2, d, c), par_shift(ds, h, h2, ph, d, c), par_shift(ds, a, a2, pa, d, c), par_shift(ds, b, b2, pb, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2}, eu)}
    case Th.Par.hit{+q, +k, +h, +m, ph, +et}:
      Th.Par.hit{q, k, Ev.Term.shift(h, d, c), Ev.Term.shift(m, d, c), par_shift(ds, h, u, ph, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, et)}
    case Th.Par.miss{+q, +j, +k, +h, +m, +m2, pm, +ne, +et, +eu}:
      Th.Par.miss{q, j, k, Ev.Term.shift(h, d, c), Ev.Term.shift(m, d, c), Ev.Term.shift(m2, d, c), par_shift(ds, m, m2, pm, d, c), ne, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.App{q, m2, Bk.Term.Lab{j}}, eu)}
    case Th.Par.cast{+P, +f, pf, +et}:
      Th.Par.cast{Ev.Term.shift(P, d, 2n+c), Ev.Term.shift(f, d, c), par_shift(ds, f, u, pf, d, c), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, et)}
    case Th.Par.meet{+a, +a2, +b, +b2, pa, pb, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : Th.Par<ds, Ev.Term.shift(_, d, c), Ev.Term.shift(u, d, c)>
      %Equal.sym(Bk.Term, u, Th.Term.qmin(a2, b2), eu) : Th.Par<ds, Ev.Term.shift(Bk.Term.Min{a, b}, d, c), Ev.Term.shift(_, d, c)>
      meet.shift(ds, Ev.Term.shift(a, d, c), Ev.Term.shift(b, d, c), a2, b2, d, c, par_shift(ds, a, a2, pa, d, c), par_shift(ds, b, b2, pb, d, c), QV.of(a2, b2))

# Substitution
# ------------

# a step from each term of e to its term of e2
type Steps<-ds: List<&2, Bk.Def>, -e: List<&2, Bk.Term>, -e2: List<&2, Bk.Term>> is Data:
  Steps.nil{ee: {e == Nil{} : List<&2, Bk.Term>}, ee2: {e2 == Nil{} : List<&2, Bk.Term>}}
  Steps.con{x: Bk.Term, x2: Bk.Term, r: List<&2, Bk.Term>, r2: List<&2, Bk.Term>, px: Step<ds, x, x2>, pr: Steps<ds, r, r2>, ee: {e == Con{x, r} : List<&2, Bk.Term>}, ee2: {e2 == Con{x2, r2} : List<&2, Bk.Term>}}

def Steps.get(-ds: List<&2, Bk.Def>, -e: List<&2, Bk.Term>, -e2: List<&2, Bk.Term>, pe: Steps<ds, e, e2>, i: Nat) -> Th.Par<ds, Ev.Env.sub(e, i), Ev.Env.sub(e2, i)>:
  match pe i:
    case Steps.nil{ee, ee2} j:
      %Equal.sym(List<&2, Bk.Term>, e, Nil{}, ee) : Th.Par<ds, Ev.Env.sub(_, j), Ev.Env.sub(e2, j)>
      %Equal.sym(List<&2, Bk.Term>, e2, Nil{}, ee2) : Th.Par<ds, Ev.Env.sub(Nil{}, j), Ev.Env.sub(_, j)>
      Th.Par.var{j, {==}, {==}}
    case Steps.con{x, x2, r, r2, px, pr, ee, ee2} 0n:
      %Equal.sym(List<&2, Bk.Term>, e, Con{x, r}, ee) : Th.Par<ds, Ev.Env.sub(_, 0n), Ev.Env.sub(e2, 0n)>
      %Equal.sym(List<&2, Bk.Term>, e2, Con{x2, r2}, ee2) : Th.Par<ds, Ev.Env.sub(Con{x, r}, 0n), Ev.Env.sub(_, 0n)>
      Step.par(ds, x, x2, px)
    case Steps.con{x, x2, r, r2, px, pr, ee, ee2} 1n+j:
      %Equal.sym(List<&2, Bk.Term>, e, Con{x, r}, ee) : Th.Par<ds, Ev.Env.sub(_, 1n+j), Ev.Env.sub(e2, 1n+j)>
      %Equal.sym(List<&2, Bk.Term>, e2, Con{x2, r2}, ee2) : Th.Par<ds, Ev.Env.sub(Con{x, r}, 1n+j), Ev.Env.sub(_, 1n+j)>
      Steps.get(ds, r, r2, pr, j)

def Steps.lift.at(lt: Bool, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, pe: Steps<ds, e, e2>, +p: Nat, +i: Nat) -> Th.Par<ds, Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n)), Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(e2, Nat.sub(i, 1n+p)), 1n+p, 0n))>:
  match lt:
    case True{}:
      Th.Par.var{i, {==}, {==}}
    case False{}:
      par_shift(ds, Ev.Env.sub(e, Nat.sub(i, 1n+p)), Ev.Env.sub(e2, Nat.sub(i, 1n+p)), Steps.get(ds, e, e2, pe, Nat.sub(i, 1n+p)), 1n+p, 0n)

def Steps.lift(+ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, pe: Steps<ds, e, e2>, d: Nat, +i: Nat) -> Th.Par<ds, Ev.Term.lift(e, d, i), Ev.Term.lift(e2, d, i)>:
  match d:
    case 0n:
      Steps.get(ds, e, e2, pe, i)
    case 1n++p:
      Steps.lift.at(Nat.is_lt(i, 1n+p), ds, e, e2, pe, p, i)

def meet.subst(-ds: List<&2, Bk.Def>, +A: Bk.Term, +B: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, +en2: List<&2, Bk.Term>, +d: Nat, pa: Th.Par<ds, A, Ev.Term.subst(a2, en2, d)>, pb: Th.Par<ds, B, Ev.Term.subst(b2, en2, d)>, v: QV<a2, b2>) -> Th.Par<ds, Bk.Term.Min{A, B}, Ev.Term.subst(Th.Term.qmin(a2, b2), en2, d)>:
  match v:
    case QV.l2{ea}:
      Th.Par.meet{A, Ev.Term.subst(a2, en2, d), B, Ev.Term.subst(b2, en2, d), pa, pb, {==}, (%ea : {Ev.Term.subst(Th.Term.qmin(_, b2), en2, d) == Th.Term.qmin(Ev.Term.subst(_, en2, d), Ev.Term.subst(b2, en2, d)) : Bk.Term}; {==})}
    case QV.r2{eb}:
      Th.Par.meet{A, Ev.Term.subst(a2, en2, d), B, Ev.Term.subst(b2, en2, d), pa, pb, {==}, (%eb : {Ev.Term.subst(Th.Term.qmin(a2, _), en2, d) == Th.Term.qmin(Ev.Term.subst(a2, en2, d), Ev.Term.subst(_, en2, d)) : Bk.Term}; %qmin_r2(a2) : {Ev.Term.subst(_, en2, d) == Th.Term.qmin(Ev.Term.subst(a2, en2, d), Th.Term.quan(Bk.Quan.Q2{})) : Bk.Term}; qmin_r2(Ev.Term.subst(a2, en2, d)))}
    case QV.l0{ea}:
      Th.Par.meet{A, Ev.Term.subst(a2, en2, d), B, Ev.Term.subst(b2, en2, d), pa, pb, {==}, (%ea : {Ev.Term.subst(Th.Term.qmin(_, b2), en2, d) == Th.Term.qmin(Ev.Term.subst(_, en2, d), Ev.Term.subst(b2, en2, d)) : Bk.Term}; %qmin_l0(b2) : {Ev.Term.subst(_, en2, d) == Th.Term.qmin(Th.Term.quan(Bk.Quan.Q0{}), Ev.Term.subst(b2, en2, d)) : Bk.Term}; qmin_l0(Ev.Term.subst(b2, en2, d)))}
    case QV.r0{eb}:
      Th.Par.meet{A, Ev.Term.subst(a2, en2, d), B, Ev.Term.subst(b2, en2, d), pa, pb, {==}, (%eb : {Ev.Term.subst(Th.Term.qmin(a2, _), en2, d) == Th.Term.qmin(Ev.Term.subst(a2, en2, d), Ev.Term.subst(_, en2, d)) : Bk.Term}; %qmin_r0(a2) : {Ev.Term.subst(_, en2, d) == Th.Term.qmin(Ev.Term.subst(a2, en2, d), Th.Term.quan(Bk.Quan.Q0{})) : Bk.Term}; qmin_r0(Ev.Term.subst(a2, en2, d)))}
    case QV.b1{ea, eb}:
      Th.Par.meet{A, Ev.Term.subst(a2, en2, d), B, Ev.Term.subst(b2, en2, d), pa, pb, {==}, (%ea : {Ev.Term.subst(Th.Term.qmin(_, b2), en2, d) == Th.Term.qmin(Ev.Term.subst(_, en2, d), Ev.Term.subst(b2, en2, d)) : Bk.Term}; %eb : {Ev.Term.subst(Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), _), en2, d) == Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), Ev.Term.subst(_, en2, d)) : Bk.Term}; {==})}
    case QV.min{e}:
      %e : Th.Par<ds, Bk.Term.Min{A, B}, Ev.Term.subst(_, en2, d)>
      Th.Par.min{A, Ev.Term.subst(a2, en2, d), B, Ev.Term.subst(b2, en2, d), pa, pb, {==}, {==}}

# a step of two terms, and a step from each term of e to its term of e2, is a step of the substitutions (Lean: par_sub)
def par_subst(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, p: Th.Par<ds, t, u>, +en: List<&2, Bk.Term>, +en2: List<&2, Bk.Term>, +pn: Steps<ds, en, en2>, +d: Nat) -> Th.Par<ds, Ev.Term.subst(t, en, d), Ev.Term.subst(u, en2, d)>:
  match p:
    case Th.Par.var{+i, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Var{i}, et) : Th.Par<ds, Ev.Term.subst(_, en, d), Ev.Term.subst(u, en2, d)>
      %Equal.sym(Bk.Term, u, Bk.Term.Var{i}, eu) : Th.Par<ds, Ev.Term.lift(en, d, i), Ev.Term.subst(_, en2, d)>
      Steps.lift(ds, en, en2, pn, d, i)
    case Th.Par.ref{+k, +et, +eu}:
      Th.Par.ref{k, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.Ref{k}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Bk.Term.Ref{k}, eu)}
    case Th.Par.ann{+x, +x2, +T, +T2, px, pT, +et, +eu}:
      Th.Par.ann{Ev.Term.subst(x, en, d), Ev.Term.subst(x2, en2, d), Ev.Term.subst(T, en, d), Ev.Term.subst(T2, en2, d), par_subst(ds, x, x2, px, en, en2, pn, d), par_subst(ds, T, T2, pT, en, en2, pn, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.Ann{x, T}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Bk.Term.Ann{x2, T2}, eu)}
    case Th.Par.lett{+q, +v, +v2, +f, +f2, pv, pf, +et, +eu}:
      Th.Par.lett{q, Ev.Term.subst(v, en, d), Ev.Term.subst(v2, en2, d), Ev.Term.subst(f, en, 1n+d), Ev.Term.subst(f2, en2, 1n+d), par_subst(ds, v, v2, pv, en, en2, pn, d), par_subst(ds, f, f2, pf, en, en2, pn, 1n+d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.Let{q, v, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Bk.Term.Let{q, v2, f2}, eu)}
    case Th.Par.typ{+q, +q2, pq, +et, +eu}:
      Th.Par.typ{Ev.Term.subst(q, en, d), Ev.Term.subst(q2, en2, d), par_subst(ds, q, q2, pq, en, en2, pn, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.Typ{q}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Bk.Term.Typ{q2}, eu)}
    case Th.Par.min{+a, +a2, +b, +b2, pa, pb, +et, +eu}:
      Th.Par.min{Ev.Term.subst(a, en, d), Ev.Term.subst(a2, en2, d), Ev.Term.subst(b, en, d), Ev.Term.subst(b2, en2, d), par_subst(ds, a, a2, pa, en, en2, pn, d), par_subst(ds, b, b2, pb, en, en2, pn, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.Min{a, b}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Bk.Term.Min{a2, b2}, eu)}
    case Th.Par.all{+q, +A, +A2, +B, +B2, pA, pB, +et, +eu}:
      Th.Par.all{q, Ev.Term.subst(A, en, d), Ev.Term.subst(A2, en2, d), Ev.Term.subst(B, en, 1n+d), Ev.Term.subst(B2, en2, 1n+d), par_subst(ds, A, A2, pA, en, en2, pn, d), par_subst(ds, B, B2, pB, en, en2, pn, 1n+d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.All{q, A, B}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Bk.Term.All{q, A2, B2}, eu)}
    case Th.Par.lam{+q, +p, +f, +f2, pf, +ep, +et, +eu}:
      Th.Par.lam{q, p, Ev.Term.subst(f, en, 1n+d), Ev.Term.subst(f2, en2, 1n+d), par_subst(ds, f, f2, pf, en, en2, pn, 1n+d), ep, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.Lam{q, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Bk.Term.Lam{p, f2}, eu)}
    case Th.Par.app{+q, +f, +f2, +x, +x2, pf, px, +et, +eu}:
      Th.Par.app{q, Ev.Term.subst(f, en, d), Ev.Term.subst(f2, en2, d), Ev.Term.subst(x, en, d), Ev.Term.subst(x2, en2, d), par_subst(ds, f, f2, pf, en, en2, pn, d), par_subst(ds, x, x2, px, en, en2, pn, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.App{q, f, x}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Bk.Term.App{q, f2, x2}, eu)}
    case Th.Par.sig{+q, +A, +A2, +B, +B2, pA, pB, +et, +eu}:
      Th.Par.sig{q, Ev.Term.subst(A, en, d), Ev.Term.subst(A2, en2, d), Ev.Term.subst(B, en, 1n+d), Ev.Term.subst(B2, en2, 1n+d), par_subst(ds, A, A2, pA, en, en2, pn, d), par_subst(ds, B, B2, pB, en, en2, pn, 1n+d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.Sig{q, A, B}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Bk.Term.Sig{q, A2, B2}, eu)}
    case Th.Par.tup{+q, +a, +a2, +b, +b2, pa, pb, +et, +eu}:
      Th.Par.tup{q, Ev.Term.subst(a, en, d), Ev.Term.subst(a2, en2, d), Ev.Term.subst(b, en, d), Ev.Term.subst(b2, en2, d), par_subst(ds, a, a2, pa, en, en2, pn, d), par_subst(ds, b, b2, pb, en, en2, pn, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.Tup{q, a, b}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Bk.Term.Tup{q, a2, b2}, eu)}
    case Th.Par.prj{+h, +h2, ph, +et, +eu}:
      Th.Par.prj{Ev.Term.subst(h, en, d), Ev.Term.subst(h2, en2, d), par_subst(ds, h, h2, ph, en, en2, pn, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.Prj{h}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Bk.Term.Prj{h2}, eu)}
    case Th.Par.enu{+ks, +et, +eu}:
      Th.Par.enu{ks, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.Enu{ks}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Bk.Term.Enu{ks}, eu)}
    case Th.Par.lab{+k, +et, +eu}:
      Th.Par.lab{k, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.Lab{k}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Bk.Term.Lab{k}, eu)}
    case Th.Par.mat{+k, +h, +h2, +m, +m2, ph, pm, +et, +eu}:
      Th.Par.mat{k, Ev.Term.subst(h, en, d), Ev.Term.subst(h2, en2, d), Ev.Term.subst(m, en, d), Ev.Term.subst(m2, en2, d), par_subst(ds, h, h2, ph, en, en2, pn, d), par_subst(ds, m, m2, pm, en, en2, pn, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.Mat{k, h, m}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Bk.Term.Mat{k, h2, m2}, eu)}
    case Th.Par.efq{+et, +eu}:
      Th.Par.efq{Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.Efq{}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Bk.Term.Efq{}, eu)}
    case Th.Par.eql{+a, +a2, +b, +b2, +T, +T2, pa, pb, pT, +et, +eu}:
      Th.Par.eql{Ev.Term.subst(a, en, d), Ev.Term.subst(a2, en2, d), Ev.Term.subst(b, en, d), Ev.Term.subst(b2, en2, d), Ev.Term.subst(T, en, d), Ev.Term.subst(T2, en2, d), par_subst(ds, a, a2, pa, en, en2, pn, d), par_subst(ds, b, b2, pb, en, en2, pn, d), par_subst(ds, T, T2, pT, en, en2, pn, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.Eql{a, b, T}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Bk.Term.Eql{a2, b2, T2}, eu)}
    case Th.Par.rfl{+et, +eu}:
      Th.Par.rfl{Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.Rfl{}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Bk.Term.Rfl{}, eu)}
    case Th.Par.rwt{+e, +e2, +P, +P2, +f, +f2, pe, pP, pf, +et, +eu}:
      Th.Par.rwt{Ev.Term.subst(e, en, d), Ev.Term.subst(e2, en2, d), Ev.Term.subst(P, en, 2n+d), Ev.Term.subst(P2, en2, 2n+d), Ev.Term.subst(f, en, d), Ev.Term.subst(f2, en2, d), par_subst(ds, e, e2, pe, en, en2, pn, d), par_subst(ds, P, P2, pP, en, en2, pn, 2n+d), par_subst(ds, f, f2, pf, en, en2, pn, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.Rwt{e, P, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Bk.Term.Rwt{e2, P2, f2}, eu)}
    case Th.Par.delta{+k, +n, +T, +o, +eg, +ec, +et}:
      %Got.subst(u, Got.of(u, Ev.Book.get(ds, k), n, T, o, eg), en2, d, ec) : Th.Par<ds, Ev.Term.subst(t, en, d), _>
      Th.Par.delta{k, n, T, o, eg, ec, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.Ref{k}, et)}
    case Th.Par.unann{+x, +T, px, +et}:
      Th.Par.unann{Ev.Term.subst(x, en, d), Ev.Term.subst(T, en, d), par_subst(ds, x, u, px, en, en2, pn, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.Ann{x, T}, et)}
    case Th.Par.unlet{+q, +v, +v2, +f, +f2, pv, pf, +et, +eu}:
      Th.Par.unlet{q, Ev.Term.subst(v, en, d), Ev.Term.subst(v2, en2, d), Ev.Term.subst(f, en, 1n+d), Ev.Term.subst(f2, en2, 1n+d), par_subst(ds, v, v2, pv, en, en2, pn, d), par_subst(ds, f, f2, pf, en, en2, pn, 1n+d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.Let{q, v, f}, et), Equal.trans(Bk.Term, Ev.Term.subst(u, en2, d), Ev.Term.subst(Ev.Term.inst(f2, v2), en2, d), Ev.Term.inst(Ev.Term.subst(f2, en2, 1n+d), Ev.Term.subst(v2, en2, d)), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Ev.Term.inst(f2, v2), eu), MS.inst_subst(f2, v2, en2, d))}
    case Th.Par.beta{+q, +p, +f, +f2, +x, +x2, pf, px, +et, +eu}:
      Th.Par.beta{q, p, Ev.Term.subst(f, en, 1n+d), Ev.Term.subst(f2, en2, 1n+d), Ev.Term.subst(x, en, d), Ev.Term.subst(x2, en2, d), par_subst(ds, f, f2, pf, en, en2, pn, 1n+d), par_subst(ds, x, x2, px, en, en2, pn, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, et), Equal.trans(Bk.Term, Ev.Term.subst(u, en2, d), Ev.Term.subst(Ev.Term.inst(f2, x2), en2, d), Ev.Term.inst(Ev.Term.subst(f2, en2, 1n+d), Ev.Term.subst(x2, en2, d)), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Ev.Term.inst(f2, x2), eu), MS.inst_subst(f2, x2, en2, d))}
    case Th.Par.split{+q, +r, +h, +h2, +a, +a2, +b, +b2, ph, pa, pb, +et, +eu}:
      Th.Par.split{q, r, Ev.Term.subst(h, en, d), Ev.Term.subst(h2, en2, d), Ev.Term.subst(a, en, d), Ev.Term.subst(a2, en2, d), Ev.Term.subst(b, en, d), Ev.Term.subst(b2, en2, d), par_subst(ds, h, h2, ph, en, en2, pn, d), par_subst(ds, a, a2, pa, en, en2, pn, d), par_subst(ds, b, b2, pb, en, en2, pn, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2}, eu)}
    case Th.Par.hit{+q, +k, +h, +m, ph, +et}:
      Th.Par.hit{q, k, Ev.Term.subst(h, en, d), Ev.Term.subst(m, en, d), par_subst(ds, h, u, ph, en, en2, pn, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, et)}
    case Th.Par.miss{+q, +j, +k, +h, +m, +m2, pm, +ne, +et, +eu}:
      Th.Par.miss{q, j, k, Ev.Term.subst(h, en, d), Ev.Term.subst(m, en, d), Ev.Term.subst(m2, en2, d), par_subst(ds, m, m2, pm, en, en2, pn, d), ne, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en2, d), u, Bk.Term.App{q, m2, Bk.Term.Lab{j}}, eu)}
    case Th.Par.cast{+P, +f, pf, +et}:
      Th.Par.cast{Ev.Term.subst(P, en, 2n+d), Ev.Term.subst(f, en, d), par_subst(ds, f, u, pf, en, en2, pn, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, en, d), t, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, et)}
    case Th.Par.meet{+a, +a2, +b, +b2, pa, pb, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : Th.Par<ds, Ev.Term.subst(_, en, d), Ev.Term.subst(u, en2, d)>
      %Equal.sym(Bk.Term, u, Th.Term.qmin(a2, b2), eu) : Th.Par<ds, Ev.Term.subst(Bk.Term.Min{a, b}, en, d), Ev.Term.subst(_, en2, d)>
      meet.subst(ds, Ev.Term.subst(a, en, d), Ev.Term.subst(b, en, d), a2, b2, en2, d, par_subst(ds, a, a2, pa, en, en2, pn, d), par_subst(ds, b, b2, pb, en, en2, pn, d), QV.of(a2, b2))

# each term of e steps to itself
def Steps.refl(-ds: List<&2, Bk.Def>, e: List<&2, Bk.Term>) -> Steps<ds, e, e>:
  match e:
    case Nil{}:
      Steps.nil{{==}, {==}}
    case Con{+x, +r}:
      Steps.con{x, x, r, r, Step.of(ds, x, x, P.refl(ds, x)), Steps.refl(ds, r), {==}, {==}}

def Steps.one(-ds: List<&2, Bk.Def>, +v: Bk.Term, +v2: Bk.Term, pv: Th.Par<ds, v, v2>) -> Steps<ds, Con{v, Nil{}}, Con{v2, Nil{}}>:
  Steps.con{v, v2, Nil{}, Nil{}, Step.of(ds, v, v2, pv), Steps.nil{{==}, {==}}, {==}, {==}}

# a step of two bodies and a step of two values is a step of the instances (Lean: par_inst)
def par_inst(+ds: List<&2, Bk.Def>, -f: Bk.Term, -f2: Bk.Term, +v: Bk.Term, +v2: Bk.Term, pf: Th.Par<ds, f, f2>, pv: Th.Par<ds, v, v2>) -> Th.Par<ds, Ev.Term.inst(f, v), Ev.Term.inst(f2, v2)>:
  par_subst(ds, f, f2, pf, Con{v, Nil{}}, Con{v2, Nil{}}, Steps.one(ds, v, v2, pv), 0n)

# Runs of steps
# -------------

# a run of steps of two terms is a run of steps of their shifts
def pars_shift(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, ps: Th.Pars<ds, t, u>, +d: Nat, +c: Nat) -> Th.Pars<ds, Ev.Term.shift(t, d, c), Ev.Term.shift(u, d, c)>:
  match ps:
    case Th.Pars.refl{e}:
      Th.Pars.refl{Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, u, e)}
    case Th.Pars.step{+m, p, rest}:
      Th.Pars.step{Ev.Term.shift(m, d, c), par_shift(ds, t, m, p, d, c), pars_shift(ds, m, u, rest, d, c)}

# a run of steps of two terms is a run of steps of their substitutions (Lean: conv_sub's use of
# pars_map and par_sub)
def pars_subst(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, ps: Th.Pars<ds, t, u>, +e: List<&2, Bk.Term>, +d: Nat) -> Th.Pars<ds, Ev.Term.subst(t, e, d), Ev.Term.subst(u, e, d)>:
  match ps:
    case Th.Pars.refl{eq}:
      Th.Pars.refl{Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, e, d), t, u, eq)}
    case Th.Pars.step{+m, p, rest}:
      Th.Pars.step{Ev.Term.subst(m, e, d), par_subst(ds, t, m, p, e, e, Steps.refl(ds, e), d), pars_subst(ds, m, u, rest, e, d)}
