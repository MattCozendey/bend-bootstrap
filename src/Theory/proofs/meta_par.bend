import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Book/proofs/view_term.bend as Vt
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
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
    case None{}: Bk.Term.Efq{}
    case Some{Bk.Def{_, _, v, _}}: v

def Got.none(m: Maybe<Bk.Def>) -> Type:
  match m:
    case None{}: Unit
    case Some{_}: Empty

# the body of a def that the book has, as a value
def Got.of(-u: Bk.Term, m: Maybe<Bk.Def>, -n: List<&2, Word(8n)>, -T: Bk.Term, -o: Bool, e: {m == Some{Bk.Def{n, T, u, o}} : Maybe<Bk.Def>}) -> Got<u>:
  match m:
    case None{}: Empty.absurd(Got<u>, (%e : Got.none(_); Unit{} : Empty))
    case Some{+d}: Got{Got.body(Some{d}), Equal.cong(Maybe<Bk.Def>, Bk.Term, x => Got.body(x), Some{d}, Some{Bk.Def{n, T, u, o}}, e)}

def Got.shift(-u: Bk.Term, g: Got<u>, +d: Nat, +c: Nat, ec: {Th.Term.is_closed(u, 0n) == True{} : Bool}) -> {u == Ev.Term.shift(u, d, c) : Bk.Term}:
  match g:
    case Got{+v, +e}: (%e : {_ == Ev.Term.shift(_, d, c) : Bk.Term}; MS.closed_up(v, d, c, (%Equal.sym(Bk.Term, v, u, e) : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ec)))

def Got.subst(-u: Bk.Term, g: Got<u>, +e2: List<&2, Bk.Term>, +d: Nat, ec: {Th.Term.is_closed(u, 0n) == True{} : Bool}) -> {u == Ev.Term.subst(u, e2, d) : Bk.Term}:
  match g:
    case Got{+v, +e}: (%e : {_ == Ev.Term.subst(_, e2, d) : Bk.Term}; MS.closed_any(v, e2, d, (%Equal.sym(Bk.Term, v, u, e) : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ec)))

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
    case Th.Par.var{i, et, eu}: Step.var{i, et, eu}
    case Th.Par.ref{k, et, eu}: Step.ref{k, et, eu}
    case Th.Par.ann{x, x2, T, T2, px, pT, et, eu}: Step.ann{x, x2, T, T2, Step.of(ds, x, x2, px), Step.of(ds, T, T2, pT), et, eu}
    case Th.Par.lett{q, v, v2, f, f2, pv, pf, et, eu}: Step.lett{q, v, v2, f, f2, Step.of(ds, v, v2, pv), Step.of(ds, f, f2, pf), et, eu}
    case Th.Par.typ{q, q2, pq, et, eu}: Step.typ{q, q2, Step.of(ds, q, q2, pq), et, eu}
    case Th.Par.min{a, a2, b, b2, pa, pb, et, eu}: Step.min{a, a2, b, b2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), et, eu}
    case Th.Par.all{q, A, A2, B, B2, pA, pB, et, eu}: Step.all{q, A, A2, B, B2, Step.of(ds, A, A2, pA), Step.of(ds, B, B2, pB), et, eu}
    case Th.Par.lam{q, p, f, f2, pf, ep, et, eu}: Step.lam{q, p, f, f2, Step.of(ds, f, f2, pf), ep, et, eu}
    case Th.Par.app{q, f, f2, x, x2, pf, px, et, eu}: Step.app{q, f, f2, x, x2, Step.of(ds, f, f2, pf), Step.of(ds, x, x2, px), et, eu}
    case Th.Par.sig{q, A, A2, B, B2, pA, pB, et, eu}: Step.sig{q, A, A2, B, B2, Step.of(ds, A, A2, pA), Step.of(ds, B, B2, pB), et, eu}
    case Th.Par.tup{q, a, a2, b, b2, pa, pb, et, eu}: Step.tup{q, a, a2, b, b2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), et, eu}
    case Th.Par.prj{h, h2, ph, et, eu}: Step.prj{h, h2, Step.of(ds, h, h2, ph), et, eu}
    case Th.Par.enu{ks, et, eu}: Step.enu{ks, et, eu}
    case Th.Par.lab{k, et, eu}: Step.lab{k, et, eu}
    case Th.Par.mat{k, h, h2, m, m2, ph, pm, et, eu}: Step.mat{k, h, h2, m, m2, Step.of(ds, h, h2, ph), Step.of(ds, m, m2, pm), et, eu}
    case Th.Par.efq{et, eu}: Step.efq{et, eu}
    case Th.Par.eql{a, a2, b, b2, T, T2, pa, pb, pT, et, eu}: Step.eql{a, a2, b, b2, T, T2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), Step.of(ds, T, T2, pT), et, eu}
    case Th.Par.rfl{et, eu}: Step.rfl{et, eu}
    case Th.Par.rwt{e, e2, P, P2, f, f2, pe, pP, pf, et, eu}: Step.rwt{e, e2, P, P2, f, f2, Step.of(ds, e, e2, pe), Step.of(ds, P, P2, pP), Step.of(ds, f, f2, pf), et, eu}
    case Th.Par.delta{k, n, T, o, eg, ec, et}: Step.delta{k, n, T, o, eg, ec, et}
    case Th.Par.unann{x, T, px, et}: Step.unann{x, T, Step.of(ds, x, u, px), et}
    case Th.Par.unlet{q, v, v2, f, f2, pv, pf, et, eu}: Step.unlet{q, v, v2, f, f2, Step.of(ds, v, v2, pv), Step.of(ds, f, f2, pf), et, eu}
    case Th.Par.beta{q, p, f, f2, x, x2, pf, px, et, eu}: Step.beta{q, p, f, f2, x, x2, Step.of(ds, f, f2, pf), Step.of(ds, x, x2, px), et, eu}
    case Th.Par.split{q, r, h, h2, a, a2, b, b2, ph, pa, pb, et, eu}: Step.split{q, r, h, h2, a, a2, b, b2, Step.of(ds, h, h2, ph), Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), et, eu}
    case Th.Par.hit{q, k, h, m, ph, et}: Step.hit{q, k, h, m, Step.of(ds, h, u, ph), et}
    case Th.Par.miss{q, j, k, h, m, m2, pm, ne, et, eu}: Step.miss{q, j, k, h, m, m2, Step.of(ds, m, m2, pm), ne, et, eu}
    case Th.Par.cast{P, f, pf, et}: Step.cast{P, f, Step.of(ds, f, u, pf), et}
    case Th.Par.meet{a, a2, b, b2, pa, pb, et, eu}: Step.meet{a, a2, b, b2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), et, eu}

# a kept step, as a step
def Step.par(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, s: Step<ds, t, u>) -> Th.Par<ds, t, u>:
  match s:
    case Step.var{i, et, eu}: Th.Par.var{i, et, eu}
    case Step.ref{k, et, eu}: Th.Par.ref{k, et, eu}
    case Step.ann{x, x2, T, T2, px, pT, et, eu}: Th.Par.ann{x, x2, T, T2, Step.par(ds, x, x2, px), Step.par(ds, T, T2, pT), et, eu}
    case Step.lett{q, v, v2, f, f2, pv, pf, et, eu}: Th.Par.lett{q, v, v2, f, f2, Step.par(ds, v, v2, pv), Step.par(ds, f, f2, pf), et, eu}
    case Step.typ{q, q2, pq, et, eu}: Th.Par.typ{q, q2, Step.par(ds, q, q2, pq), et, eu}
    case Step.min{a, a2, b, b2, pa, pb, et, eu}: Th.Par.min{a, a2, b, b2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), et, eu}
    case Step.all{q, A, A2, B, B2, pA, pB, et, eu}: Th.Par.all{q, A, A2, B, B2, Step.par(ds, A, A2, pA), Step.par(ds, B, B2, pB), et, eu}
    case Step.lam{q, p, f, f2, pf, ep, et, eu}: Th.Par.lam{q, p, f, f2, Step.par(ds, f, f2, pf), ep, et, eu}
    case Step.app{q, f, f2, x, x2, pf, px, et, eu}: Th.Par.app{q, f, f2, x, x2, Step.par(ds, f, f2, pf), Step.par(ds, x, x2, px), et, eu}
    case Step.sig{q, A, A2, B, B2, pA, pB, et, eu}: Th.Par.sig{q, A, A2, B, B2, Step.par(ds, A, A2, pA), Step.par(ds, B, B2, pB), et, eu}
    case Step.tup{q, a, a2, b, b2, pa, pb, et, eu}: Th.Par.tup{q, a, a2, b, b2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), et, eu}
    case Step.prj{h, h2, ph, et, eu}: Th.Par.prj{h, h2, Step.par(ds, h, h2, ph), et, eu}
    case Step.enu{ks, et, eu}: Th.Par.enu{ks, et, eu}
    case Step.lab{k, et, eu}: Th.Par.lab{k, et, eu}
    case Step.mat{k, h, h2, m, m2, ph, pm, et, eu}: Th.Par.mat{k, h, h2, m, m2, Step.par(ds, h, h2, ph), Step.par(ds, m, m2, pm), et, eu}
    case Step.efq{et, eu}: Th.Par.efq{et, eu}
    case Step.eql{a, a2, b, b2, T, T2, pa, pb, pT, et, eu}: Th.Par.eql{a, a2, b, b2, T, T2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), Step.par(ds, T, T2, pT), et, eu}
    case Step.rfl{et, eu}: Th.Par.rfl{et, eu}
    case Step.rwt{e, e2, P, P2, f, f2, pe, pP, pf, et, eu}: Th.Par.rwt{e, e2, P, P2, f, f2, Step.par(ds, e, e2, pe), Step.par(ds, P, P2, pP), Step.par(ds, f, f2, pf), et, eu}
    case Step.delta{k, n, T, o, eg, ec, et}: Th.Par.delta{k, n, T, o, eg, ec, et}
    case Step.unann{x, T, px, et}: Th.Par.unann{x, T, Step.par(ds, x, u, px), et}
    case Step.unlet{q, v, v2, f, f2, pv, pf, et, eu}: Th.Par.unlet{q, v, v2, f, f2, Step.par(ds, v, v2, pv), Step.par(ds, f, f2, pf), et, eu}
    case Step.beta{q, p, f, f2, x, x2, pf, px, et, eu}: Th.Par.beta{q, p, f, f2, x, x2, Step.par(ds, f, f2, pf), Step.par(ds, x, x2, px), et, eu}
    case Step.split{q, r, h, h2, a, a2, b, b2, ph, pa, pb, et, eu}: Th.Par.split{q, r, h, h2, a, a2, b, b2, Step.par(ds, h, h2, ph), Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), et, eu}
    case Step.hit{q, k, h, m, ph, et}: Th.Par.hit{q, k, h, m, Step.par(ds, h, u, ph), et}
    case Step.miss{q, j, k, h, m, m2, pm, ne, et, eu}: Th.Par.miss{q, j, k, h, m, m2, Step.par(ds, m, m2, pm), ne, et, eu}
    case Step.cast{P, f, pf, et}: Th.Par.cast{P, f, Step.par(ds, f, u, pf), et}
    case Step.meet{a, a2, b, b2, pa, pb, et, eu}: Th.Par.meet{a, a2, b, b2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), et, eu}

# The meet of two quantities
# -------------------------

# a term that passes the test of a quantity is its label
def is_quan_lab(+t: Bk.Term, +q: Bk.Quan, +h: {True{} == Th.Term.is_quan(t, q) : Bool}) -> {Th.Term.quan(q) == t : Bk.Term}:
  Vt.term.at.f(13n, Bool, t, u => Th.Term.is_quan(u, q), _ => False{}, u => b => {True{} == b : Bool} -> {Th.Term.quan(q) == u : Bk.Term}, u => h0 => K.ft({Th.Term.quan(q) == u : Bk.Term}, h0), {==}, k => h0 => Equal.cong(List<&2, Word(8n)>, Bk.Term, n => Bk.Term.Lab{n}, Ev.Quan.name(q), k, Equal.sym(List<&2, Word(8n)>, k, Ev.Quan.name(q), Pk.name.eq(k, Ev.Quan.name(q), Equal.sym(Bool, True{}, Sd.Name.is_eq(k, Ev.Quan.name(q)), h0)))))(h)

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
    case True{} _ _ _ _: QV.l2{is_quan_lab(a, Bk.Quan.Q2{}, h1)}
    case False{} True{} _ _ _: QV.r2{is_quan_lab(b, Bk.Quan.Q2{}, h2)}
    case False{} False{} True{} _ _: QV.l0{is_quan_lab(a, Bk.Quan.Q0{}, h3)}
    case False{} False{} False{} True{} _: QV.r0{is_quan_lab(b, Bk.Quan.Q0{}, h4)}
    case False{} False{} False{} False{} True{}: QV.b1{is_quan_lab(a, Bk.Quan.Q1{}, Equal.sym(Bool, Th.Term.is_quan(a, Bk.Quan.Q1{}), True{}, K.and.l(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{}), Equal.sym(Bool, True{}, Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{})), h5)))), is_quan_lab(b, Bk.Quan.Q1{}, Equal.sym(Bool, Th.Term.is_quan(b, Bk.Quan.Q1{}), True{}, K.and.r(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{}), Equal.sym(Bool, True{}, Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{})), h5))))}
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
    case True{}: Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q2{}), x, is_quan_lab(x, Bk.Quan.Q2{}, h))
    case False{}: {==}

# the meet with the label of 2 on the right (Lean: qmin_eq)
def qmin_r2(+x: Bk.Term) -> {x == Th.Term.qmin(x, Th.Term.quan(Bk.Quan.Q2{})) : Bk.Term}:
  qmin_r2.if(Th.Term.is_quan(x, Bk.Quan.Q2{}), x, {==})

def qmin_l0.if(bx: Bool, -x: Bk.Term) -> {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin.pick(Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q2{}), bx, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q0{}), Th.Term.is_quan(x, Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q1{}), Th.Term.is_quan(x, Bk.Quan.Q1{})), Th.Term.quan(Bk.Quan.Q0{}), x) : Bk.Term}:
  match bx:
    case True{}: {==}
    case False{}: {==}

# the meet with the label of 0 on the left (Lean: qmin_eq)
def qmin_l0(+x: Bk.Term) -> {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin(Th.Term.quan(Bk.Quan.Q0{}), x) : Bk.Term}:
  qmin_l0.if(Th.Term.is_quan(x, Bk.Quan.Q2{}), x)

def qmin_r0.if(bx: Bool, by: Bool, -x: Bk.Term) -> {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin.pick(bx, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q2{}), by, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(x, Bk.Quan.Q1{}), Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q1{})), x, Th.Term.quan(Bk.Quan.Q0{})) : Bk.Term}:
  match bx by:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

# the meet with the label of 0 on the right (Lean: qmin_eq)
def qmin_r0(+x: Bk.Term) -> {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin(x, Th.Term.quan(Bk.Quan.Q0{})) : Bk.Term}:
  qmin_r0.if(Th.Term.is_quan(x, Bk.Quan.Q2{}), Th.Term.is_quan(x, Bk.Quan.Q0{}), x)

# Map over a step
# ---------------

# The traversal context stays fixed under binders. Specialize its equation at this depth.
def eq_map(-F: @+z: Nat -> Bk.Term -> Bk.Term, -S: @+z: Nat -> Bk.Term -> Bk.Term,
  -d: Nat, -t: Bk.Term, +s: Bk.Term, et: {t == s : Bk.Term},
  eF: {Vt.Steps(Nat, Bk.Term, (+z => Vt.term.def_f(Bk.Term, F(z)))) == Vt.Steps(Nat, Bk.Term, S) : @+z: Nat -> Bk.Term -> Bk.Term -> Type}) -> {F(d, t) == S(d, s) : Bk.Term}:
  Equal.trans(Bk.Term, F(d, t), Vt.term.def_f(Bk.Term, F(d), s), S(d, s),
    Equal.trans(Bk.Term, F(d, t), F(d, s), Vt.term.def_f(Bk.Term, F(d), s),
      Equal.cong(Bk.Term, Bk.Term, F(d), t, s, et),
      Vt.term.at.f(0n, Bk.Term, s, u => Vt.term.def_f(Bk.Term, F(d), u), F(d), u => r => {F(d, u) == r : Bk.Term}, _ => {==}, {==}, _ => {==})),
    Vt.step.at(Nat, Bk.Term, d, s, +z => Vt.term.def_f(Bk.Term, F(z)), S, eF))

def meet.map(~C: Data, ~F: C -> Nat -> Bk.Term -> Bk.Term,
  -ds: List<&2, Bk.Def>, +c: C, +d: Nat, +A: Bk.Term, +B: Bk.Term, +a2: Bk.Term, +b2: Bk.Term,
  pa: Th.Par<ds, A, F(c, d, a2)>, pb: Th.Par<ds, B, F(c, d, b2)>, v: QV<a2, b2>,
  elab: @+k: List<&2, Word(8n)> -> {F(c, d, Bk.Term.Lab{k}) == Bk.Term.Lab{k} : Bk.Term},
  emin: {F(c, d, Bk.Term.Min{a2, b2}) == Bk.Term.Min{F(c, d, a2), F(c, d, b2)} : Bk.Term}) -> Th.Par<ds, Bk.Term.Min{A, B}, F(c, d, Th.Term.qmin(a2, b2))>:
  match v:
    case QV.l2{ea}: Th.Par.meet{A, F(c, d, a2), B, F(c, d, b2), pa, pb, {==}, (%ea : {F(c, d, Th.Term.qmin(_, b2)) == Th.Term.qmin(F(c, d, _), F(c, d, b2)) : Bk.Term}; %Equal.sym(Bk.Term, F(c, d, Th.Term.quan(Bk.Quan.Q2{})), Th.Term.quan(Bk.Quan.Q2{}), elab(Ev.Quan.name(Bk.Quan.Q2{}))) : {F(c, d, b2) == Th.Term.qmin(_, F(c, d, b2)) : Bk.Term}; {==})}
    case QV.r2{eb}: Th.Par.meet{A, F(c, d, a2), B, F(c, d, b2), pa, pb, {==}, (%eb : {F(c, d, Th.Term.qmin(a2, _)) == Th.Term.qmin(F(c, d, a2), F(c, d, _)) : Bk.Term}; %qmin_r2(a2) : {F(c, d, _) == Th.Term.qmin(F(c, d, a2), F(c, d, Th.Term.quan(Bk.Quan.Q2{}))) : Bk.Term}; %Equal.sym(Bk.Term, F(c, d, Th.Term.quan(Bk.Quan.Q2{})), Th.Term.quan(Bk.Quan.Q2{}), elab(Ev.Quan.name(Bk.Quan.Q2{}))) : {F(c, d, a2) == Th.Term.qmin(F(c, d, a2), _) : Bk.Term}; qmin_r2(F(c, d, a2)))}
    case QV.l0{ea}: Th.Par.meet{A, F(c, d, a2), B, F(c, d, b2), pa, pb, {==}, (%ea : {F(c, d, Th.Term.qmin(_, b2)) == Th.Term.qmin(F(c, d, _), F(c, d, b2)) : Bk.Term}; %qmin_l0(b2) : {F(c, d, _) == Th.Term.qmin(F(c, d, Th.Term.quan(Bk.Quan.Q0{})), F(c, d, b2)) : Bk.Term}; %Equal.sym(Bk.Term, F(c, d, Th.Term.quan(Bk.Quan.Q0{})), Th.Term.quan(Bk.Quan.Q0{}), elab(Ev.Quan.name(Bk.Quan.Q0{}))) : {_ == Th.Term.qmin(_, F(c, d, b2)) : Bk.Term}; qmin_l0(F(c, d, b2)))}
    case QV.r0{eb}: Th.Par.meet{A, F(c, d, a2), B, F(c, d, b2), pa, pb, {==}, (%eb : {F(c, d, Th.Term.qmin(a2, _)) == Th.Term.qmin(F(c, d, a2), F(c, d, _)) : Bk.Term}; %qmin_r0(a2) : {F(c, d, _) == Th.Term.qmin(F(c, d, a2), F(c, d, Th.Term.quan(Bk.Quan.Q0{}))) : Bk.Term}; %Equal.sym(Bk.Term, F(c, d, Th.Term.quan(Bk.Quan.Q0{})), Th.Term.quan(Bk.Quan.Q0{}), elab(Ev.Quan.name(Bk.Quan.Q0{}))) : {_ == Th.Term.qmin(F(c, d, a2), _) : Bk.Term}; qmin_r0(F(c, d, a2)))}
    case QV.b1{ea, eb}: Th.Par.meet{A, F(c, d, a2), B, F(c, d, b2), pa, pb, {==}, (%ea : {F(c, d, Th.Term.qmin(_, b2)) == Th.Term.qmin(F(c, d, _), F(c, d, b2)) : Bk.Term}; %eb : {F(c, d, Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), _)) == Th.Term.qmin(F(c, d, Th.Term.quan(Bk.Quan.Q1{})), F(c, d, _)) : Bk.Term}; %Equal.sym(Bk.Term, F(c, d, Th.Term.quan(Bk.Quan.Q1{})), Th.Term.quan(Bk.Quan.Q1{}), elab(Ev.Quan.name(Bk.Quan.Q1{}))) : {_ == Th.Term.qmin(_, _) : Bk.Term}; {==})}
    case QV.min{e}: (%e : Th.Par<ds, Bk.Term.Min{A, B}, F(c, d, _)>; Th.Par.min{A, F(c, d, a2), B, F(c, d, b2), pa, pb, {==}, emin})

def par_map(
  ~C: Data, ~W: List<&2, Bk.Def> -> C -> Data,
  ~F1: C -> Nat -> Bk.Term -> Bk.Term, ~F2: C -> Nat -> Bk.Term -> Bk.Term,
  ~fv1: C -> Nat -> Nat -> Bk.Term, ~fr1: C -> Nat -> List<&2, Word(8n)> -> Bk.Term,
  ~fv2: C -> Nat -> Nat -> Bk.Term, ~fr2: C -> Nat -> List<&2, Word(8n)> -> Bk.Term,
  ~hvar: @+ds0: List<&2, Bk.Def> -> @+c0: C -> @+w0: W(ds0, c0) -> @+d0: Nat -> @+i: Nat -> Th.Par<ds0, F1(c0, d0, Bk.Term.Var{i}), F2(c0, d0, Bk.Term.Var{i})>,
  ~href: @+ds0: List<&2, Bk.Def> -> @+c0: C -> @+w0: W(ds0, c0) -> @+d0: Nat -> @+k: List<&2, Word(8n)> -> Th.Par<ds0, F1(c0, d0, Bk.Term.Ref{k}), F2(c0, d0, Bk.Term.Ref{k})>,
  ~hdelta: @+ds0: List<&2, Bk.Def> -> @+c0: C -> @+w0: W(ds0, c0) -> @+d0: Nat -> @+k: List<&2, Word(8n)> -> @+n: List<&2, Word(8n)> -> @+T: Bk.Term -> @-u0: Bk.Term -> @+o: Bool ->
    @+eg: {Ev.Book.get(ds0, k) == Some{Bk.Def{n, T, u0, o}} : Maybe<Bk.Def>} -> @+ec: {Th.Term.is_closed(u0, 0n) == True{} : Bool} -> Th.Par<ds0, F1(c0, d0, Bk.Term.Ref{k}), F2(c0, d0, u0)>,
  ~hinst: @+c0: C -> @+d0: Nat -> @+f2: Bk.Term -> @+v2: Bk.Term -> {F2(c0, d0, Ev.Term.inst(f2, v2)) == Ev.Term.inst(F2(c0, 1n+d0, f2), F2(c0, d0, v2)) : Bk.Term},
  +ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, p: Th.Par<ds, t, u>, +c: C, +w: W(ds, c), +d: Nat,
  +eF1: {Vt.Steps(Nat, Bk.Term, (+z => Vt.term.def_f(Bk.Term, F1(c, z)))) == Vt.Steps(Nat, Bk.Term, (+z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z))) : @+z: Nat -> Bk.Term -> Bk.Term -> Type},
  +eF2: {Vt.Steps(Nat, Bk.Term, (+z => Vt.term.def_f(Bk.Term, F2(c, z)))) == Vt.Steps(Nat, Bk.Term, (+z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z))) : @+z: Nat -> Bk.Term -> Bk.Term -> Type}) -> Th.Par<ds, F1(c, d, t), F2(c, d, u)>:
  match p:
    case Th.Par.var{+i, +et, +eu}: (%Equal.sym(Bk.Term, t, Bk.Term.Var{i}, et) : Th.Par<ds, F1(c, d, _), F2(c, d, u)>; %Equal.sym(Bk.Term, u, Bk.Term.Var{i}, eu) : Th.Par<ds, F1(c, d, Bk.Term.Var{i}), F2(c, d, _)>; hvar(ds, c, w, d, i))
    case Th.Par.ref{+k, +et, +eu}: (%Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : Th.Par<ds, F1(c, d, _), F2(c, d, u)>; %Equal.sym(Bk.Term, u, Bk.Term.Ref{k}, eu) : Th.Par<ds, F1(c, d, Bk.Term.Ref{k}), F2(c, d, _)>; href(ds, c, w, d, k))
    case Th.Par.ann{+x, +x2, +T, +T2, px, pT, +et, +eu}: Th.Par.ann{F1(c, d, x), F2(c, d, x2), F1(c, d, T), F2(c, d, T2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, x, x2, px, c, w, d, eF1, eF2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, T, T2, pT, c, w, d, eF1, eF2), eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.Ann{x, T}, et, eF1), eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, u, Bk.Term.Ann{x2, T2}, eu, eF2)}
    case Th.Par.lett{+q, +v, +v2, +f, +f2, pv, pf, +et, +eu}: Th.Par.lett{q, F1(c, d, v), F2(c, d, v2), F1(c, 1n+d, f), F2(c, 1n+d, f2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, v, v2, pv, c, w, d, eF1, eF2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, f, f2, pf, c, w, 1n+d, eF1, eF2), eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.Let{q, v, f}, et, eF1), eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, u, Bk.Term.Let{q, v2, f2}, eu, eF2)}
    case Th.Par.typ{+q, +q2, pq, +et, +eu}: Th.Par.typ{F1(c, d, q), F2(c, d, q2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, q, q2, pq, c, w, d, eF1, eF2), eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.Typ{q}, et, eF1), eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, u, Bk.Term.Typ{q2}, eu, eF2)}
    case Th.Par.min{+a, +a2, +b, +b2, pa, pb, +et, +eu}: Th.Par.min{F1(c, d, a), F2(c, d, a2), F1(c, d, b), F2(c, d, b2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, a, a2, pa, c, w, d, eF1, eF2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, b, b2, pb, c, w, d, eF1, eF2), eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.Min{a, b}, et, eF1), eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, u, Bk.Term.Min{a2, b2}, eu, eF2)}
    case Th.Par.all{+q, +A, +A2, +B, +B2, pA, pB, +et, +eu}: Th.Par.all{q, F1(c, d, A), F2(c, d, A2), F1(c, 1n+d, B), F2(c, 1n+d, B2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, A, A2, pA, c, w, d, eF1, eF2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, B, B2, pB, c, w, 1n+d, eF1, eF2), eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.All{q, A, B}, et, eF1), eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, u, Bk.Term.All{q, A2, B2}, eu, eF2)}
    case Th.Par.lam{+q, +p, +f, +f2, pf, +ep, +et, +eu}: Th.Par.lam{q, p, F1(c, 1n+d, f), F2(c, 1n+d, f2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, f, f2, pf, c, w, 1n+d, eF1, eF2), ep, eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.Lam{q, f}, et, eF1), eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, u, Bk.Term.Lam{p, f2}, eu, eF2)}
    case Th.Par.app{+q, +f, +f2, +x, +x2, pf, px, +et, +eu}: Th.Par.app{q, F1(c, d, f), F2(c, d, f2), F1(c, d, x), F2(c, d, x2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, f, f2, pf, c, w, d, eF1, eF2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, x, x2, px, c, w, d, eF1, eF2), eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.App{q, f, x}, et, eF1), eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, u, Bk.Term.App{q, f2, x2}, eu, eF2)}
    case Th.Par.sig{+q, +A, +A2, +B, +B2, pA, pB, +et, +eu}: Th.Par.sig{q, F1(c, d, A), F2(c, d, A2), F1(c, 1n+d, B), F2(c, 1n+d, B2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, A, A2, pA, c, w, d, eF1, eF2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, B, B2, pB, c, w, 1n+d, eF1, eF2), eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.Sig{q, A, B}, et, eF1), eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, u, Bk.Term.Sig{q, A2, B2}, eu, eF2)}
    case Th.Par.tup{+q, +a, +a2, +b, +b2, pa, pb, +et, +eu}: Th.Par.tup{q, F1(c, d, a), F2(c, d, a2), F1(c, d, b), F2(c, d, b2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, a, a2, pa, c, w, d, eF1, eF2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, b, b2, pb, c, w, d, eF1, eF2), eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.Tup{q, a, b}, et, eF1), eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, u, Bk.Term.Tup{q, a2, b2}, eu, eF2)}
    case Th.Par.prj{+h, +h2, ph, +et, +eu}: Th.Par.prj{F1(c, d, h), F2(c, d, h2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, h, h2, ph, c, w, d, eF1, eF2), eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.Prj{h}, et, eF1), eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, u, Bk.Term.Prj{h2}, eu, eF2)}
    case Th.Par.enu{+ks, +et, +eu}: Th.Par.enu{ks, eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.Enu{ks}, et, eF1), eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, u, Bk.Term.Enu{ks}, eu, eF2)}
    case Th.Par.lab{+k, +et, +eu}: Th.Par.lab{k, eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.Lab{k}, et, eF1), eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, u, Bk.Term.Lab{k}, eu, eF2)}
    case Th.Par.mat{+k, +h, +h2, +m, +m2, ph, pm, +et, +eu}: Th.Par.mat{k, F1(c, d, h), F2(c, d, h2), F1(c, d, m), F2(c, d, m2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, h, h2, ph, c, w, d, eF1, eF2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, m, m2, pm, c, w, d, eF1, eF2), eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.Mat{k, h, m}, et, eF1), eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, u, Bk.Term.Mat{k, h2, m2}, eu, eF2)}
    case Th.Par.efq{+et, +eu}: Th.Par.efq{eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.Efq{}, et, eF1), eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, u, Bk.Term.Efq{}, eu, eF2)}
    case Th.Par.eql{+a, +a2, +b, +b2, +T, +T2, pa, pb, pT, +et, +eu}: Th.Par.eql{F1(c, d, a), F2(c, d, a2), F1(c, d, b), F2(c, d, b2), F1(c, d, T), F2(c, d, T2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, a, a2, pa, c, w, d, eF1, eF2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, b, b2, pb, c, w, d, eF1, eF2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, T, T2, pT, c, w, d, eF1, eF2), eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.Eql{a, b, T}, et, eF1), eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, u, Bk.Term.Eql{a2, b2, T2}, eu, eF2)}
    case Th.Par.rfl{+et, +eu}: Th.Par.rfl{eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.Rfl{}, et, eF1), eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, u, Bk.Term.Rfl{}, eu, eF2)}
    case Th.Par.rwt{+e, +e2, +P, +P2, +f, +f2, pe, pP, pf, +et, +eu}: Th.Par.rwt{F1(c, d, e), F2(c, d, e2), F1(c, 2n+d, P), F2(c, 2n+d, P2), F1(c, d, f), F2(c, d, f2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, e, e2, pe, c, w, d, eF1, eF2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, P, P2, pP, c, w, 2n+d, eF1, eF2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, f, f2, pf, c, w, d, eF1, eF2), eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.Rwt{e, P, f}, et, eF1), eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, u, Bk.Term.Rwt{e2, P2, f2}, eu, eF2)}
    case Th.Par.delta{+k, +n, +T, +o, +eg, +ec, +et}: (%Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : Th.Par<ds, F1(c, d, _), F2(c, d, u)>; hdelta(ds, c, w, d, k, n, T, u, o, eg, ec))
    case Th.Par.unann{+x, +T, px, +et}: Th.Par.unann{F1(c, d, x), F1(c, d, T), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, x, u, px, c, w, d, eF1, eF2), eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.Ann{x, T}, et, eF1)}
    case Th.Par.unlet{+q, +v, +v2, +f, +f2, pv, pf, +et, +eu}: Th.Par.unlet{q, F1(c, d, v), F2(c, d, v2), F1(c, 1n+d, f), F2(c, 1n+d, f2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, v, v2, pv, c, w, d, eF1, eF2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, f, f2, pf, c, w, 1n+d, eF1, eF2), eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.Let{q, v, f}, et, eF1), Equal.trans(Bk.Term, F2(c, d, u), F2(c, d, Ev.Term.inst(f2, v2)), Ev.Term.inst(F2(c, 1n+d, f2), F2(c, d, v2)), Equal.cong(Bk.Term, Bk.Term, s => F2(c, d, s), u, Ev.Term.inst(f2, v2), eu), hinst(c, d, f2, v2))}
    case Th.Par.beta{+q, +p, +f, +f2, +x, +x2, pf, px, +et, +eu}: Th.Par.beta{q, p, F1(c, 1n+d, f), F2(c, 1n+d, f2), F1(c, d, x), F2(c, d, x2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, f, f2, pf, c, w, 1n+d, eF1, eF2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, x, x2, px, c, w, d, eF1, eF2), Equal.trans(Bk.Term, F1(c, d, t), Bk.Term.App{q, F1(c, d, Bk.Term.Lam{p, f}), F1(c, d, x)}, Bk.Term.App{q, Bk.Term.Lam{p, F1(c, 1n+d, f)}, F1(c, d, x)}, eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, et, eF1), Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{q, z, F1(c, d, x)}, F1(c, d, Bk.Term.Lam{p, f}), Bk.Term.Lam{p, F1(c, 1n+d, f)}, eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, Bk.Term.Lam{p, f}, Bk.Term.Lam{p, f}, {==}, eF1))), Equal.trans(Bk.Term, F2(c, d, u), F2(c, d, Ev.Term.inst(f2, x2)), Ev.Term.inst(F2(c, 1n+d, f2), F2(c, d, x2)), Equal.cong(Bk.Term, Bk.Term, s => F2(c, d, s), u, Ev.Term.inst(f2, x2), eu), hinst(c, d, f2, x2))}
    case Th.Par.split{+q, +r, +h, +h2, +a, +a2, +b, +b2, ph, pa, pb, +et, +eu}: Th.Par.split{q, r, F1(c, d, h), F2(c, d, h2), F1(c, d, a), F2(c, d, a2), F1(c, d, b), F2(c, d, b2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, h, h2, ph, c, w, d, eF1, eF2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, a, a2, pa, c, w, d, eF1, eF2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, b, b2, pb, c, w, d, eF1, eF2), Equal.trans(Bk.Term, F1(c, d, t), Bk.Term.App{q, F1(c, d, Bk.Term.Prj{h}), F1(c, d, Bk.Term.Tup{r, a, b})}, Bk.Term.App{q, Bk.Term.Prj{F1(c, d, h)}, Bk.Term.Tup{r, F1(c, d, a), F1(c, d, b)}}, eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, et, eF1), Vt.cg2(y => z => Bk.Term.App{q, y, z}, F1(c, d, Bk.Term.Prj{h}), Bk.Term.Prj{F1(c, d, h)}, F1(c, d, Bk.Term.Tup{r, a, b}), Bk.Term.Tup{r, F1(c, d, a), F1(c, d, b)}, eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, Bk.Term.Prj{h}, Bk.Term.Prj{h}, {==}, eF1), eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, Bk.Term.Tup{r, a, b}, Bk.Term.Tup{r, a, b}, {==}, eF1))), Equal.trans(Bk.Term, F2(c, d, u), Bk.Term.App{q, F2(c, d, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}), F2(c, d, b2)}, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), F2(c, d, h2), F2(c, d, a2)}, F2(c, d, b2)}, eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, u, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2}, eu, eF2), Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{q, z, F2(c, d, b2)}, F2(c, d, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}), Bk.Term.App{Ev.Quan.fld(r, q), F2(c, d, h2), F2(c, d, a2)}, eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, {==}, eF2)))}
    case Th.Par.hit{+q, +k, +h, +m, ph, +et}: Th.Par.hit{q, k, F1(c, d, h), F1(c, d, m), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, h, u, ph, c, w, d, eF1, eF2), Equal.trans(Bk.Term, F1(c, d, t), Bk.Term.App{q, F1(c, d, Bk.Term.Mat{k, h, m}), F1(c, d, Bk.Term.Lab{k})}, Bk.Term.App{q, Bk.Term.Mat{k, F1(c, d, h), F1(c, d, m)}, Bk.Term.Lab{k}}, eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, et, eF1), Vt.cg2(y => z => Bk.Term.App{q, y, z}, F1(c, d, Bk.Term.Mat{k, h, m}), Bk.Term.Mat{k, F1(c, d, h), F1(c, d, m)}, F1(c, d, Bk.Term.Lab{k}), Bk.Term.Lab{k}, eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{k, h, m}, {==}, eF1), eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, Bk.Term.Lab{k}, Bk.Term.Lab{k}, {==}, eF1)))}
    case Th.Par.miss{+q, +j, +k, +h, +m, +m2, pm, +ne, +et, +eu}: Th.Par.miss{q, j, k, F1(c, d, h), F1(c, d, m), F2(c, d, m2), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, m, m2, pm, c, w, d, eF1, eF2), ne, Equal.trans(Bk.Term, F1(c, d, t), Bk.Term.App{q, F1(c, d, Bk.Term.Mat{k, h, m}), F1(c, d, Bk.Term.Lab{j})}, Bk.Term.App{q, Bk.Term.Mat{k, F1(c, d, h), F1(c, d, m)}, Bk.Term.Lab{j}}, eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, et, eF1), Vt.cg2(y => z => Bk.Term.App{q, y, z}, F1(c, d, Bk.Term.Mat{k, h, m}), Bk.Term.Mat{k, F1(c, d, h), F1(c, d, m)}, F1(c, d, Bk.Term.Lab{j}), Bk.Term.Lab{j}, eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{k, h, m}, {==}, eF1), eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, Bk.Term.Lab{j}, Bk.Term.Lab{j}, {==}, eF1))), Equal.trans(Bk.Term, F2(c, d, u), Bk.Term.App{q, F2(c, d, m2), F2(c, d, Bk.Term.Lab{j})}, Bk.Term.App{q, F2(c, d, m2), Bk.Term.Lab{j}}, eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, u, Bk.Term.App{q, m2, Bk.Term.Lab{j}}, eu, eF2), Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{q, F2(c, d, m2), z}, F2(c, d, Bk.Term.Lab{j}), Bk.Term.Lab{j}, eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, Bk.Term.Lab{j}, Bk.Term.Lab{j}, {==}, eF2)))}
    case Th.Par.cast{+P, +f, pf, +et}: Th.Par.cast{F1(c, 2n+d, P), F1(c, d, f), par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, f, u, pf, c, w, d, eF1, eF2), Equal.trans(Bk.Term, F1(c, d, t), Bk.Term.Rwt{F1(c, d, Bk.Term.Rfl{}), F1(c, 2n+d, P), F1(c, d, f)}, Bk.Term.Rwt{Bk.Term.Rfl{}, F1(c, 2n+d, P), F1(c, d, f)}, eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, et, eF1), Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Rwt{z, F1(c, 2n+d, P), F1(c, d, f)}, F1(c, d, Bk.Term.Rfl{}), Bk.Term.Rfl{}, eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, Bk.Term.Rfl{}, Bk.Term.Rfl{}, {==}, eF1)))}
    case Th.Par.meet{+a, +a2, +b, +b2, pa, pb, +et, +eu}:
      %Equal.sym(Bk.Term, F1(c, d, t), Bk.Term.Min{F1(c, d, a), F1(c, d, b)}, eq_map(+z => F1(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv1, ~fr1, ~(q => q), ~F1, c, z), d, t, Bk.Term.Min{a, b}, et, eF1)) : Th.Par<ds, _, F2(c, d, u)>
      %Equal.sym(Bk.Term, u, Th.Term.qmin(a2, b2), eu) : Th.Par<ds, Bk.Term.Min{F1(c, d, a), F1(c, d, b)}, F2(c, d, _)>
      meet.map(~C, ~F2, ds, c, d, F1(c, d, a), F1(c, d, b), a2, b2,
        par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, a, a2, pa, c, w, d, eF1, eF2),
        par_map(~C, ~W, ~F1, ~F2, ~fv1, ~fr1, ~fv2, ~fr2, ~hvar, ~href, ~hdelta, ~hinst, ds, b, b2, pb, c, w, d, eF1, eF2),
        QV.of(a2, b2),
        +k => eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, Bk.Term.Lab{k}, Bk.Term.Lab{k}, {==}, eF2),
        eq_map(+z => F2(c, z), +z => Vt.term.step(~C, ~Nat, ~Nat.add, ~fv2, ~fr2, ~(q => q), ~F2, c, z), d, Bk.Term.Min{a2, b2}, Bk.Term.Min{a2, b2}, {==}, eF2))

# Shift
# -----

# a step of two terms is a step of their shifts (Lean: par_ren)
def par_shift(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, p: Th.Par<ds, t, u>, +d: Nat, +c: Nat) -> Th.Par<ds, Ev.Term.shift(t, d, c), Ev.Term.shift(u, d, c)>:
  par_map(~Nat,
    ~(_ => _ => Unit),
    ~(d0 => c0 => s => Ev.Term.shift(s, d0, c0)),
    ~(d0 => c0 => s => Ev.Term.shift(s, d0, c0)),
    ~(d0 => c0 => i => Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, c0), i, d0)}),
    ~(_ => _ => k => Bk.Term.Ref{k}),
    ~(d0 => c0 => i => Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, c0), i, d0)}),
    ~(_ => _ => k => Bk.Term.Ref{k}),
    ~(_ => d0 => _ => c0 => i => Th.Par.var{Ev.Term.shift.at(Nat.is_lt(i, c0), i, d0), {==}, {==}}),
    ~(_ => _ => _ => _ => k => Th.Par.ref{k, {==}, {==}}),
    ~(ds0 => d0 => _ => c0 => k => n => T => u0 => o => eg => ec => (%Got.shift(u0, Got.of(u0, Ev.Book.get(ds0, k), n, T, o, eg), d0, c0, ec) : Th.Par<ds0, Bk.Term.Ref{k}, _>; Th.Par.delta{k, n, T, o, eg, ec, {==}})),
    ~(d0 => c0 => f2 => v2 => MS.shift_inst(f2, v2, d0, c0)),
    ds, t, u, p, d, Unit{}, c, {==}, {==})

# Substitution
# ------------

# a step from each term of e to its term of e2
type Steps<-ds: List<&2, Bk.Def>, -e: List<&2, Bk.Term>, -e2: List<&2, Bk.Term>> is Data:
  Steps.nil{ee: {e == Nil{} : List<&2, Bk.Term>}, ee2: {e2 == Nil{} : List<&2, Bk.Term>}}
  Steps.con{x: Bk.Term, x2: Bk.Term, r: List<&2, Bk.Term>, r2: List<&2, Bk.Term>, px: Step<ds, x, x2>, pr: Steps<ds, r, r2>, ee: {e == Con{x, r} : List<&2, Bk.Term>}, ee2: {e2 == Con{x2, r2} : List<&2, Bk.Term>}}

def Steps.get(-ds: List<&2, Bk.Def>, -e: List<&2, Bk.Term>, -e2: List<&2, Bk.Term>, pe: Steps<ds, e, e2>, i: Nat) -> Th.Par<ds, Ev.Env.sub(e, i), Ev.Env.sub(e2, i)>:
  match pe i:
    case Steps.nil{ee, ee2} j: (%Equal.sym(List<&2, Bk.Term>, e, Nil{}, ee) : Th.Par<ds, Ev.Env.sub(_, j), Ev.Env.sub(e2, j)>; %Equal.sym(List<&2, Bk.Term>, e2, Nil{}, ee2) : Th.Par<ds, Ev.Env.sub(Nil{}, j), Ev.Env.sub(_, j)>; Th.Par.var{j, {==}, {==}})
    case Steps.con{x, x2, r, r2, px, pr, ee, ee2} 0n: (%Equal.sym(List<&2, Bk.Term>, e, Con{x, r}, ee) : Th.Par<ds, Ev.Env.sub(_, 0n), Ev.Env.sub(e2, 0n)>; %Equal.sym(List<&2, Bk.Term>, e2, Con{x2, r2}, ee2) : Th.Par<ds, Ev.Env.sub(Con{x, r}, 0n), Ev.Env.sub(_, 0n)>; Step.par(ds, x, x2, px))
    case Steps.con{x, x2, r, r2, px, pr, ee, ee2} 1n+j: (%Equal.sym(List<&2, Bk.Term>, e, Con{x, r}, ee) : Th.Par<ds, Ev.Env.sub(_, 1n+j), Ev.Env.sub(e2, 1n+j)>; %Equal.sym(List<&2, Bk.Term>, e2, Con{x2, r2}, ee2) : Th.Par<ds, Ev.Env.sub(Con{x, r}, 1n+j), Ev.Env.sub(_, 1n+j)>; Steps.get(ds, r, r2, pr, j))

def Steps.lift.at(lt: Bool, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, pe: Steps<ds, e, e2>, +p: Nat, +i: Nat) -> Th.Par<ds, Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n)), Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(e2, Nat.sub(i, 1n+p)), 1n+p, 0n))>:
  match lt:
    case True{}: Th.Par.var{i, {==}, {==}}
    case False{}: par_shift(ds, Ev.Env.sub(e, Nat.sub(i, 1n+p)), Ev.Env.sub(e2, Nat.sub(i, 1n+p)), Steps.get(ds, e, e2, pe, Nat.sub(i, 1n+p)), 1n+p, 0n)

def Steps.lift(+ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, pe: Steps<ds, e, e2>, d: Nat, +i: Nat) -> Th.Par<ds, Ev.Term.lift(e, d, i), Ev.Term.lift(e2, d, i)>:
  match d:
    case 0n: Steps.get(ds, e, e2, pe, i)
    case 1n++p: Steps.lift.at(Nat.is_lt(i, 1n+p), ds, e, e2, pe, p, i)

# a step of two terms, and a step from each term of e to its term of e2, is a step of the substitutions (Lean: par_sub)
def par_subst(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, p: Th.Par<ds, t, u>, +en: List<&2, Bk.Term>, +en2: List<&2, Bk.Term>, +pn: Steps<ds, en, en2>, +d: Nat) -> Th.Par<ds, Ev.Term.subst(t, en, d), Ev.Term.subst(u, en2, d)>:
  par_map(~K.P2(List<&2, Bk.Term>, List<&2, Bk.Term>),
    ~(ds0 => c0 => Steps<ds0, K.p2.fst(List<&2, Bk.Term>, List<&2, Bk.Term>, c0), K.p2.snd(List<&2, Bk.Term>, List<&2, Bk.Term>, c0)>),
    ~(c0 => d0 => s => Ev.Term.subst(s, K.p2.fst(List<&2, Bk.Term>, List<&2, Bk.Term>, c0), d0)),
    ~(c0 => d0 => s => Ev.Term.subst(s, K.p2.snd(List<&2, Bk.Term>, List<&2, Bk.Term>, c0), d0)),
    ~(c0 => d0 => i => Ev.Term.lift(K.p2.fst(List<&2, Bk.Term>, List<&2, Bk.Term>, c0), d0, i)),
    ~(_ => _ => k => Bk.Term.Ref{k}),
    ~(c0 => d0 => i => Ev.Term.lift(K.p2.snd(List<&2, Bk.Term>, List<&2, Bk.Term>, c0), d0, i)),
    ~(_ => _ => k => Bk.Term.Ref{k}),
    ~(ds0 => c0 => w0 => d0 => i => Steps.lift(ds0, K.p2.fst(List<&2, Bk.Term>, List<&2, Bk.Term>, c0), K.p2.snd(List<&2, Bk.Term>, List<&2, Bk.Term>, c0), w0, d0, i)),
    ~(_ => _ => _ => _ => k => Th.Par.ref{k, {==}, {==}}),
    ~(ds0 => c0 => _ => d0 => k => n => T => u0 => o => eg => ec => (%Got.subst(u0, Got.of(u0, Ev.Book.get(ds0, k), n, T, o, eg), K.p2.snd(List<&2, Bk.Term>, List<&2, Bk.Term>, c0), d0, ec) : Th.Par<ds0, Bk.Term.Ref{k}, _>; Th.Par.delta{k, n, T, o, eg, ec, {==}})),
    ~(c0 => d0 => f2 => v2 => MS.inst_subst(f2, v2, K.p2.snd(List<&2, Bk.Term>, List<&2, Bk.Term>, c0), d0)),
    ds, t, u, p, (en, en2), pn, d, {==}, {==})

# each term of e steps to itself
def Steps.refl(-ds: List<&2, Bk.Def>, e: List<&2, Bk.Term>) -> Steps<ds, e, e>:
  match e:
    case Nil{}: Steps.nil{{==}, {==}}
    case Con{+x, +r}: Steps.con{x, x, r, r, Step.of(ds, x, x, P.refl(ds, x)), Steps.refl(ds, r), {==}, {==}}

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
    case Th.Pars.refl{e}: Th.Pars.refl{Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, u, e)}
    case Th.Pars.step{+m, p, rest}: Th.Pars.step{Ev.Term.shift(m, d, c), par_shift(ds, t, m, p, d, c), pars_shift(ds, m, u, rest, d, c)}

# a run of steps of two terms is a run of steps of their substitutions (Lean: conv_sub's use of
# pars_map and par_sub)
def pars_subst(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, ps: Th.Pars<ds, t, u>, +e: List<&2, Bk.Term>, +d: Nat) -> Th.Pars<ds, Ev.Term.subst(t, e, d), Ev.Term.subst(u, e, d)>:
  match ps:
    case Th.Pars.refl{eq}: Th.Pars.refl{Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, e, d), t, u, eq)}
    case Th.Pars.step{+m, p, rest}: Th.Pars.step{Ev.Term.subst(m, e, d), par_subst(ds, t, m, p, e, e, Steps.refl(ds, e), d), pars_subst(ds, m, u, rest, e, d)}
