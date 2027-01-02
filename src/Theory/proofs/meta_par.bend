import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../../Compiler/Prims/proofs/kit.bend as Pk
import ../impl.bend as Th
import ./par.bend as P
import ./meta_subst.bend as MS
import ./act.bend as At
import ../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# Reduction under shift and substitution
# ======================================
#
# bend/bend2/bendtt.lean, S2: par_ren, par_sub, par_inst, and so for runs of steps. The book is a value (+ds), since the
# case of δ reads the body of the def to see that it is closed.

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
      Got{Got.body(m), (%e : {Got.body(m) == Got.body(_) : Bk.Term}; {==})}

# Steps as Data
# -------------
#
# A step is a rule with the steps of the parts of the term. A rule says what the term is, from its parts, and what it gives,
# from what the parts step to (Lhs, Rhs). So what an act, a condition or another book does to a step asks one thing of
# each rule, and walks over the number of parts.

# the step gives what the one part steps to
type R0 is Data:
  R0.unann{T: Bk.Term}
  R0.hit{q: Bk.Quan, k: List<&2, Word(8n)>, m: Bk.Term}
  R0.cast{P: Bk.Term}

# one part
type R1 is Data:
  R1.typ{}
  R1.prj{}
  R1.lam{q: Bk.Quan, p: Bk.Quan, ep: K.Yes(Th.Quan.lams_as(p, q))}
  R1.miss{q: Bk.Quan, j: List<&2, Word(8n)>, k: List<&2, Word(8n)>, h: Bk.Term, ne: K.No(Sd.Name.is_eq(j, k))}

# two parts, the one under a binder last
type R2 is Data:
  R2.same{f: At.F2}
  R2.unlet{q: Bk.Quan}
  R2.beta{q: Bk.Quan, p: Bk.Quan}
  R2.meet{}

type R3 is Data:
  R3.same{f: At.F3}
  R3.split{q: Bk.Quan, r: Bk.Quan}

def Lhs0(r: R0, a: Bk.Term) -> Bk.Term:
  match r:
    case R0.unann{T}:
      Bk.Term.Ann{a, T}
    case R0.hit{q, +k, m}:
      Bk.Term.App{q, Bk.Term.Mat{k, a, m}, Bk.Term.Lab{k}}
    case R0.cast{P}:
      Bk.Term.Rwt{Bk.Term.Rfl{}, P, a}

def Lhs1(r: R1, a: Bk.Term) -> Bk.Term:
  match r:
    case R1.typ{}:
      Bk.Term.Typ{a}
    case R1.prj{}:
      Bk.Term.Prj{a}
    case R1.lam{q, _, _}:
      Bk.Term.Lam{q, a}
    case R1.miss{q, j, k, h, _}:
      Te.App.Mat(q, k, h, a, j)

def Rhs1(r: R1, a: Bk.Term) -> Bk.Term:
  match r:
    case R1.typ{}:
      Bk.Term.Typ{a}
    case R1.prj{}:
      Bk.Term.Prj{a}
    case R1.lam{_, p, _}:
      Bk.Term.Lam{p, a}
    case R1.miss{q, j, _, _, _}:
      Te.App.Lab(q, a, j)

def Lhs2(r: R2, a: Bk.Term, b: Bk.Term) -> Bk.Term:
  match r:
    case R2.same{f}:
      At.of2(f, a, b)
    case R2.unlet{q}:
      Bk.Term.Let{q, a, b}
    case R2.beta{q, p}:
      Bk.Term.App{q, Bk.Term.Lam{p, b}, a}
    case R2.meet{}:
      Bk.Term.Min{a, b}

def Rhs2(r: R2, +a: Bk.Term, +b: Bk.Term) -> Bk.Term:
  match r:
    case R2.same{f}:
      At.of2(f, a, b)
    case R2.unlet{_}:
      Ev.Term.inst(b, a)
    case R2.beta{_, _}:
      Ev.Term.inst(b, a)
    case R2.meet{}:
      Th.Term.qmin(a, b)

def Lhs3(r: R3, a: Bk.Term, b: Bk.Term, c: Bk.Term) -> Bk.Term:
  match r:
    case R3.same{f}:
      At.of3(f, a, b, c)
    case R3.split{q, r}:
      Te.App.Prj(q, a, r, b, c)

def Rhs3(r: R3, a: Bk.Term, b: Bk.Term, c: Bk.Term) -> Bk.Term:
  match r:
    case R3.same{f}:
      At.of3(f, a, b, c)
    case R3.split{+q, r}:
      Te.App.App(q, r, a, b, c)

# a parallel step that can be used more than once: Th.Par, as Data
type Step<-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term> is Data:
  Step.leaf{l: At.Leaf, et: {t == At.Leaf.tm(l) : Bk.Term}, eu: {u == At.Leaf.tm(l) : Bk.Term}}
  Step.form{f: At.F0, et: {t == At.of0(f) : Bk.Term}, eu: {u == At.of0(f) : Bk.Term}}
  Step.delta{k: List<&2, Word(8n)>, n: List<&2, Word(8n)>, T: Bk.Term, o: Bool, eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, u, o}} : Maybe<Bk.Def>}, ec: K.Yes(Th.Term.is_closed(u, 0n)), et: {t == Bk.Term.Ref{k} : Bk.Term}}
  Step.to{r: R0, a: Bk.Term, pa: Step<ds, a, u>, et: {t == Lhs0(r, a) : Bk.Term}}
  Step.one{r: R1, a: Bk.Term, a2: Bk.Term, pa: Step<ds, a, a2>, et: {t == Lhs1(r, a) : Bk.Term}, eu: {u == Rhs1(r, a2) : Bk.Term}}
  Step.two{r: R2, a: Bk.Term, a2: Bk.Term, b: Bk.Term, b2: Bk.Term, pa: Step<ds, a, a2>, pb: Step<ds, b, b2>, et: {t == Lhs2(r, a, b) : Bk.Term}, eu: {u == Rhs2(r, a2, b2) : Bk.Term}}
  Step.three{r: R3, a: Bk.Term, a2: Bk.Term, b: Bk.Term, b2: Bk.Term, c: Bk.Term, c2: Bk.Term, pa: Step<ds, a, a2>, pb: Step<ds, b, b2>, pc: Step<ds, c, c2>, et: {t == Lhs3(r, a, b, c) : Bk.Term}, eu: {u == Rhs3(r, a2, b2, c2) : Bk.Term}}

# a step, kept
def Step.of(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, p: Th.Par<ds, t, u>) -> Step<ds, t, u>:
  match p:
    case Th.Par.var{i, et, eu}:
      Step.leaf{At.Leaf.var{i}, et, eu}
    case Th.Par.ref{k, et, eu}:
      Step.leaf{At.Leaf.ref{k}, et, eu}
    case Th.Par.enu{ks, et, eu}:
      Step.form{At.F0.enu{ks}, et, eu}
    case Th.Par.lab{k, et, eu}:
      Step.form{At.F0.lab{k}, et, eu}
    case Th.Par.efq{et, eu}:
      Step.form{At.F0.efq{}, et, eu}
    case Th.Par.rfl{et, eu}:
      Step.form{At.F0.rfl{}, et, eu}
    case Th.Par.delta{k, n, T, o, eg, ec, et}:
      Step.delta{k, n, T, o, eg, ec, et}
    case Th.Par.unann{a, T, pa, et}:
      Step.to{R0.unann{T}, a, Step.of(ds, a, u, pa), et}
    case Th.Par.hit{q, k, a, m, pa, et}:
      Step.to{R0.hit{q, k, m}, a, Step.of(ds, a, u, pa), et}
    case Th.Par.cast{P, a, pa, et}:
      Step.to{R0.cast{P}, a, Step.of(ds, a, u, pa), et}
    case Th.Par.typ{a, a2, pa, et, eu}:
      Step.one{R1.typ{}, a, a2, Step.of(ds, a, a2, pa), et, eu}
    case Th.Par.prj{a, a2, pa, et, eu}:
      Step.one{R1.prj{}, a, a2, Step.of(ds, a, a2, pa), et, eu}
    case Th.Par.lam{q, p, a, a2, pa, ep, et, eu}:
      Step.one{R1.lam{q, p, ep}, a, a2, Step.of(ds, a, a2, pa), et, eu}
    case Th.Par.miss{q, j, k, h, a, a2, pa, ne, et, eu}:
      Step.one{R1.miss{q, j, k, h, ne}, a, a2, Step.of(ds, a, a2, pa), et, eu}
    case Th.Par.ann{a, a2, b, b2, pa, pb, et, eu}:
      Step.two{R2.same{At.F2.ann{}}, a, a2, b, b2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), et, eu}
    case Th.Par.lett{q, a, a2, b, b2, pa, pb, et, eu}:
      Step.two{R2.same{At.F2.let{q}}, a, a2, b, b2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), et, eu}
    case Th.Par.min{a, a2, b, b2, pa, pb, et, eu}:
      Step.two{R2.same{At.F2.min{}}, a, a2, b, b2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), et, eu}
    case Th.Par.all{q, a, a2, b, b2, pa, pb, et, eu}:
      Step.two{R2.same{At.F2.all{q}}, a, a2, b, b2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), et, eu}
    case Th.Par.app{q, a, a2, b, b2, pa, pb, et, eu}:
      Step.two{R2.same{At.F2.app{q}}, a, a2, b, b2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), et, eu}
    case Th.Par.sig{q, a, a2, b, b2, pa, pb, et, eu}:
      Step.two{R2.same{At.F2.sig{q}}, a, a2, b, b2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), et, eu}
    case Th.Par.tup{q, a, a2, b, b2, pa, pb, et, eu}:
      Step.two{R2.same{At.F2.tup{q}}, a, a2, b, b2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), et, eu}
    case Th.Par.mat{k, a, a2, b, b2, pa, pb, et, eu}:
      Step.two{R2.same{At.F2.mat{k}}, a, a2, b, b2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), et, eu}
    case Th.Par.unlet{q, a, a2, b, b2, pa, pb, et, eu}:
      Step.two{R2.unlet{q}, a, a2, b, b2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), et, eu}
    case Th.Par.beta{q, p, b, b2, a, a2, pb, pa, et, eu}:
      Step.two{R2.beta{q, p}, a, a2, b, b2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), et, eu}
    case Th.Par.meet{a, a2, b, b2, pa, pb, et, eu}:
      Step.two{R2.meet{}, a, a2, b, b2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), et, eu}
    case Th.Par.eql{a, a2, b, b2, c, c2, pa, pb, pc, et, eu}:
      Step.three{R3.same{At.F3.eql{}}, a, a2, b, b2, c, c2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), Step.of(ds, c, c2, pc), et, eu}
    case Th.Par.rwt{a, a2, b, b2, c, c2, pa, pb, pc, et, eu}:
      Step.three{R3.same{At.F3.rwt{}}, a, a2, b, b2, c, c2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), Step.of(ds, c, c2, pc), et, eu}
    case Th.Par.split{q, r, a, a2, b, b2, c, c2, pa, pb, pc, et, eu}:
      Step.three{R3.split{q, r}, a, a2, b, b2, c, c2, Step.of(ds, a, a2, pa), Step.of(ds, b, b2, pb), Step.of(ds, c, c2, pc), et, eu}

# a kept step, as a step
def Step.par(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, s: Step<ds, t, u>) -> Th.Par<ds, t, u>:
  match s:
    case Step.leaf{At.Leaf.var{i}, et, eu}:
      Th.Par.var{i, et, eu}
    case Step.leaf{At.Leaf.ref{k}, et, eu}:
      Th.Par.ref{k, et, eu}
    case Step.form{At.F0.enu{ks}, et, eu}:
      Th.Par.enu{ks, et, eu}
    case Step.form{At.F0.lab{k}, et, eu}:
      Th.Par.lab{k, et, eu}
    case Step.form{At.F0.efq{}, et, eu}:
      Th.Par.efq{et, eu}
    case Step.form{At.F0.rfl{}, et, eu}:
      Th.Par.rfl{et, eu}
    case Step.delta{k, n, T, o, eg, ec, et}:
      Th.Par.delta{k, n, T, o, eg, ec, et}
    case Step.to{R0.unann{T}, a, pa, et}:
      Th.Par.unann{a, T, Step.par(ds, a, u, pa), et}
    case Step.to{R0.hit{q, k, m}, a, pa, et}:
      Th.Par.hit{q, k, a, m, Step.par(ds, a, u, pa), et}
    case Step.to{R0.cast{P}, a, pa, et}:
      Th.Par.cast{P, a, Step.par(ds, a, u, pa), et}
    case Step.one{R1.typ{}, a, a2, pa, et, eu}:
      Th.Par.typ{a, a2, Step.par(ds, a, a2, pa), et, eu}
    case Step.one{R1.prj{}, a, a2, pa, et, eu}:
      Th.Par.prj{a, a2, Step.par(ds, a, a2, pa), et, eu}
    case Step.one{R1.lam{q, p, ep}, a, a2, pa, et, eu}:
      Th.Par.lam{q, p, a, a2, Step.par(ds, a, a2, pa), ep, et, eu}
    case Step.one{R1.miss{q, j, k, h, ne}, a, a2, pa, et, eu}:
      Th.Par.miss{q, j, k, h, a, a2, Step.par(ds, a, a2, pa), ne, et, eu}
    case Step.two{R2.same{At.F2.ann{}}, a, a2, b, b2, pa, pb, et, eu}:
      Th.Par.ann{a, a2, b, b2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), et, eu}
    case Step.two{R2.same{At.F2.let{q}}, a, a2, b, b2, pa, pb, et, eu}:
      Th.Par.lett{q, a, a2, b, b2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), et, eu}
    case Step.two{R2.same{At.F2.min{}}, a, a2, b, b2, pa, pb, et, eu}:
      Th.Par.min{a, a2, b, b2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), et, eu}
    case Step.two{R2.same{At.F2.all{q}}, a, a2, b, b2, pa, pb, et, eu}:
      Th.Par.all{q, a, a2, b, b2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), et, eu}
    case Step.two{R2.same{At.F2.app{q}}, a, a2, b, b2, pa, pb, et, eu}:
      Th.Par.app{q, a, a2, b, b2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), et, eu}
    case Step.two{R2.same{At.F2.sig{q}}, a, a2, b, b2, pa, pb, et, eu}:
      Th.Par.sig{q, a, a2, b, b2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), et, eu}
    case Step.two{R2.same{At.F2.tup{q}}, a, a2, b, b2, pa, pb, et, eu}:
      Th.Par.tup{q, a, a2, b, b2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), et, eu}
    case Step.two{R2.same{At.F2.mat{k}}, a, a2, b, b2, pa, pb, et, eu}:
      Th.Par.mat{k, a, a2, b, b2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), et, eu}
    case Step.two{R2.unlet{q}, a, a2, b, b2, pa, pb, et, eu}:
      Th.Par.unlet{q, a, a2, b, b2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), et, eu}
    case Step.two{R2.beta{q, p}, a, a2, b, b2, pa, pb, et, eu}:
      Th.Par.beta{q, p, b, b2, a, a2, Step.par(ds, b, b2, pb), Step.par(ds, a, a2, pa), et, eu}
    case Step.two{R2.meet{}, a, a2, b, b2, pa, pb, et, eu}:
      Th.Par.meet{a, a2, b, b2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), et, eu}
    case Step.three{R3.same{At.F3.eql{}}, a, a2, b, b2, c, c2, pa, pb, pc, et, eu}:
      Th.Par.eql{a, a2, b, b2, c, c2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), Step.par(ds, c, c2, pc), et, eu}
    case Step.three{R3.same{At.F3.rwt{}}, a, a2, b, b2, c, c2, pa, pb, pc, et, eu}:
      Th.Par.rwt{a, a2, b, b2, c, c2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), Step.par(ds, c, c2, pc), et, eu}
    case Step.three{R3.split{q, r}, a, a2, b, b2, c, c2, pa, pb, pc, et, eu}:
      Th.Par.split{q, r, a, a2, b, b2, c, c2, Step.par(ds, a, a2, pa), Step.par(ds, b, b2, pb), Step.par(ds, c, c2, pc), et, eu}

# The meet of two quantities
# -------------------------

# a term that passes the test of a quantity is its label
def is_quan_lab(+t: Bk.Term, +q: Bk.Quan, +h: {True{} == Th.Term.is_quan(t, q) : Bool}) -> {Th.Term.quan(q) == t : Bk.Term}:
  match t:
    case Bk.Term.Var{_}:
      K.ft({Th.Term.quan(q) == t : Bk.Term}, h)
    case Bk.Term.Ref{_}:
      K.ft({Th.Term.quan(q) == t : Bk.Term}, h)
    case Bk.Term.Ann{_, _}:
      K.ft({Th.Term.quan(q) == t : Bk.Term}, h)
    case Bk.Term.Let{_, _, _}:
      K.ft({Th.Term.quan(q) == t : Bk.Term}, h)
    case Bk.Term.Typ{_}:
      K.ft({Th.Term.quan(q) == t : Bk.Term}, h)
    case Bk.Term.Min{_, _}:
      K.ft({Th.Term.quan(q) == t : Bk.Term}, h)
    case Bk.Term.All{_, _, _}:
      K.ft({Th.Term.quan(q) == t : Bk.Term}, h)
    case Bk.Term.Lam{_, _}:
      K.ft({Th.Term.quan(q) == t : Bk.Term}, h)
    case Bk.Term.App{_, _, _}:
      K.ft({Th.Term.quan(q) == t : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _}:
      K.ft({Th.Term.quan(q) == t : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _}:
      K.ft({Th.Term.quan(q) == t : Bk.Term}, h)
    case Bk.Term.Prj{_}:
      K.ft({Th.Term.quan(q) == t : Bk.Term}, h)
    case Bk.Term.Enu{_}:
      K.ft({Th.Term.quan(q) == t : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _}:
      K.ft({Th.Term.quan(q) == t : Bk.Term}, h)
    case Bk.Term.Efq{}:
      K.ft({Th.Term.quan(q) == t : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _}:
      K.ft({Th.Term.quan(q) == t : Bk.Term}, h)
    case Bk.Term.Rfl{}:
      K.ft({Th.Term.quan(q) == t : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _}:
      K.ft({Th.Term.quan(q) == t : Bk.Term}, h)
    case Bk.Term.Lab{k}:
      %Equal.sym(List<&2, Word(8n)>, k, Ev.Quan.name(q), Pk.name.eq(k, Ev.Quan.name(q), Equal.sym(Bool, True{}, Sd.Name.is_eq(k, Ev.Quan.name(q)), h))) : {Bk.Term.Lab{Ev.Quan.name(q)} == Bk.Term.Lab{_} : Bk.Term}
      {==}

# how the meet of a and b comes (Lean: qmin_view)
type QV<-a: Bk.Term, -b: Bk.Term> is Data:
  QV.l2{ea: {Th.Term.quan(Bk.Quan.Q2{}) == a : Bk.Term}}
  QV.r2{eb: {Th.Term.quan(Bk.Quan.Q2{}) == b : Bk.Term}}
  QV.l0{ea: {Th.Term.quan(Bk.Quan.Q0{}) == a : Bk.Term}}
  QV.r0{eb: {Th.Term.quan(Bk.Quan.Q0{}) == b : Bk.Term}}
  QV.b1{ea: {Th.Term.quan(Bk.Quan.Q1{}) == a : Bk.Term}, eb: {Th.Term.quan(Bk.Quan.Q1{}) == b : Bk.Term}}
  QV.min{e: {Bk.Term.Min{a, b} == Th.Term.qmin(a, b) : Bk.Term}}

def QV.go(b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, +a: Bk.Term, +b: Bk.Term, +h1: {b1 == Te.is_quan.Q2(a) : Bool}, +h2: {b2 == Te.is_quan.Q2(b) : Bool}, +h3: {b3 == Te.is_quan.Q0(a) : Bool}, +h4: {b4 == Te.is_quan.Q0(b) : Bool}, +h5: {b5 == Bool.and(Te.is_quan.Q1(a), Te.is_quan.Q1(b)) : Bool}) -> QV<a, b>:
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
      -t2 = Te.is_quan.Q1(b)
      +t1 = Te.is_quan.Q1(a)
      QV.b1{is_quan_lab(a, Bk.Quan.Q1{}, Equal.sym(Bool, t1, b5, K.and.l(t1, t2, Equal.sym(Bool, b5, Bool.and(t1, t2), h5)))), is_quan_lab(b, Bk.Quan.Q1{}, Equal.sym(Bool, t2, b5, K.and.r(t1, t2, Equal.sym(Bool, b5, Bool.and(t1, t2), h5))))}
    case False{} False{} False{} False{} False{}:
      -t4: Bk.Term = Bk.Term.Min{a, b}
      -t3 = Bool.and(Te.is_quan.Q1(a), Te.is_quan.Q1(b))
      QV.min{(
      %h1 : {t4 == Th.Term.qmin.pick(_, Te.is_quan.Q2(b), Te.is_quan.Q0(a), Te.is_quan.Q0(b), t3, a, b) : Bk.Term}
      %h2 : {t4 == Th.Term.qmin.pick(b1, _, Te.is_quan.Q0(a), Te.is_quan.Q0(b), t3, a, b) : Bk.Term}
      %h3 : {t4 == Th.Term.qmin.pick(b1, b1, _, Te.is_quan.Q0(b), t3, a, b) : Bk.Term}
      %h4 : {t4 == Th.Term.qmin.pick(b1, b1, b1, _, t3, a, b) : Bk.Term}
      %h5 : {t4 == Th.Term.qmin.pick(b1, b1, b1, b1, _, a, b) : Bk.Term}
      {==})}

def QV.of(+a: Bk.Term, +b: Bk.Term) -> QV<a, b>:
  QV.go(Te.is_quan.Q2(a), Te.is_quan.Q2(b), Te.is_quan.Q0(a), Te.is_quan.Q0(b), Bool.and(Te.is_quan.Q1(a), Te.is_quan.Q1(b)), a, b, {==}, {==}, {==}, {==}, {==})

# the meet with the label of 2 on the right (Lean: qmin_eq)
def qmin_r2(+x: Bk.Term) -> {x == Th.Term.qmin(x, Th.Term.quan(Bk.Quan.Q2{})) : Bk.Term}:
  -t1 = Th.Term.quan(Bk.Quan.Q2{})
  By.bool(Te.is_quan.Q2(x), bx => @+h: {bx == Te.is_quan.Q2(x) : Bool} -> {x == Th.Term.qmin.pick(bx, Th.Term.is_quan(t1, Bk.Quan.Q2{}), Te.is_quan.Q0(x), Th.Term.is_quan(t1, Bk.Quan.Q0{}), Bool.and(Te.is_quan.Q1(x), Th.Term.is_quan(t1, Bk.Quan.Q1{})), x, t1) : Bk.Term}, +h => Equal.sym(Bk.Term, t1, x, is_quan_lab(x, Bk.Quan.Q2{}, h)), h => {==})({==})

# the meet with the label of 0 on the left (Lean: qmin_eq)
def qmin_l0(+x: Bk.Term) -> {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin(Th.Term.quan(Bk.Quan.Q0{}), x) : Bk.Term}:
  -t1 = Th.Term.quan(Bk.Quan.Q0{})
  By.bool(Te.is_quan.Q2(x), bx => {t1 == Th.Term.qmin.pick(Th.Term.is_quan(t1, Bk.Quan.Q2{}), bx, Th.Term.is_quan(t1, Bk.Quan.Q0{}), Te.is_quan.Q0(x), Bool.and(Th.Term.is_quan(t1, Bk.Quan.Q1{}), Te.is_quan.Q1(x)), t1, x) : Bk.Term}, {==}, {==})

# the meet with the label of 0 on the right (Lean: qmin_eq)
def qmin_r0(+x: Bk.Term) -> {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin(x, Th.Term.quan(Bk.Quan.Q0{})) : Bk.Term}:
  -t1 = Th.Term.quan(Bk.Quan.Q0{})
  {\{True: _ => {==}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @bx2: Bool -> @by2: Bool -> {t1 == Th.Term.qmin.pick(bx2, Th.Term.is_quan(t1, Bk.Quan.Q2{}), by2, Th.Term.is_quan(t1, Bk.Quan.Q0{}), Bool.and(Te.is_quan.Q1(x), Th.Term.is_quan(t1, Bk.Quan.Q1{})), x, t1) : Bk.Term}}(Te.is_quan.Q2(x), Te.is_quan.Q0(x))

# The meet with what an act does
# ------------------------------

# an act leaves the label of a quantity alone
def go_quan(b: At.Act, +q: Bk.Quan, -c: Nat) -> {Th.Term.quan(q) == At.go(b, Th.Term.quan(q), c) : Bk.Term}:
  +b = b
  Equal.sym(Bk.Term, At.go(b, Th.Term.quan(q), c), Th.Term.quan(q), At.go0(b, At.F0.lab{Ev.Quan.name(q)}, c))

def go_meet(-ds: List<&2, Bk.Def>, +b: At.Act, +c: Nat, +A: Bk.Term, +B: Bk.Term, +x: Bk.Term, +y: Bk.Term, pa: Step<ds, A, At.go(b, x, c)>, pb: Step<ds, B, At.go(b, y, c)>, v: QV<x, y>) -> Step<ds, Bk.Term.Min{A, B}, At.go(b, Th.Term.qmin(x, y), c)>:
  match v:
    case QV.l2{ea}:
      Step.two{R2.meet{}, A, At.go(b, x, c), B, At.go(b, y, c), pa, pb, {==}, (%ea : {At.go(b, Th.Term.qmin(_, y), c) == Th.Term.qmin(At.go(b, _, c), At.go(b, y, c)) : Bk.Term}; %go_quan(b, Bk.Quan.Q2{}, c) : {At.go(b, y, c) == Th.Term.qmin(_, At.go(b, y, c)) : Bk.Term}; {==})}
    case QV.r2{eb}:
      +t1 = At.go(b, x, c)
      Step.two{R2.meet{}, A, t1, B, At.go(b, y, c), pa, pb, {==}, (%eb : {At.go(b, Th.Term.qmin(x, _), c) == Th.Term.qmin(t1, At.go(b, _, c)) : Bk.Term}; %go_quan(b, Bk.Quan.Q2{}, c) : {At.go(b, Th.Term.qmin(x, Th.Term.quan(Bk.Quan.Q2{})), c) == Th.Term.qmin(t1, _) : Bk.Term}; %qmin_r2(x) : {At.go(b, _, c) == Th.Term.qmin(t1, Th.Term.quan(Bk.Quan.Q2{})) : Bk.Term}; qmin_r2(t1))}
    case QV.l0{ea}:
      +t2 = At.go(b, y, c)
      Step.two{R2.meet{}, A, At.go(b, x, c), B, t2, pa, pb, {==}, (%ea : {At.go(b, Th.Term.qmin(_, y), c) == Th.Term.qmin(At.go(b, _, c), t2) : Bk.Term}; %qmin_l0(y) : {At.go(b, _, c) == Th.Term.qmin(At.go(b, Th.Term.quan(Bk.Quan.Q0{}), c), t2) : Bk.Term}; %go_quan(b, Bk.Quan.Q0{}, c) : {_ == Th.Term.qmin(_, t2) : Bk.Term}; qmin_l0(t2))}
    case QV.r0{eb}:
      +t3 = At.go(b, x, c)
      Step.two{R2.meet{}, A, t3, B, At.go(b, y, c), pa, pb, {==}, (%eb : {At.go(b, Th.Term.qmin(x, _), c) == Th.Term.qmin(t3, At.go(b, _, c)) : Bk.Term}; %qmin_r0(x) : {At.go(b, _, c) == Th.Term.qmin(t3, At.go(b, Th.Term.quan(Bk.Quan.Q0{}), c)) : Bk.Term}; %go_quan(b, Bk.Quan.Q0{}, c) : {_ == Th.Term.qmin(t3, _) : Bk.Term}; qmin_r0(t3))}
    case QV.b1{ea, eb}:
      Step.two{R2.meet{}, A, At.go(b, x, c), B, At.go(b, y, c), pa, pb, {==}, (%ea : {At.go(b, Th.Term.qmin(_, y), c) == Th.Term.qmin(At.go(b, _, c), At.go(b, y, c)) : Bk.Term}; %eb : {At.go(b, Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), _), c) == Th.Term.qmin(At.go(b, Th.Term.quan(Bk.Quan.Q1{}), c), At.go(b, _, c)) : Bk.Term}; %go_quan(b, Bk.Quan.Q1{}, c) : {_ == Th.Term.qmin(_, _) : Bk.Term}; {==})}
    case QV.min{e}:
      %e : Step<ds, Bk.Term.Min{A, B}, At.go(b, _, c)>
      Step.two{R2.same{At.F2.min{}}, A, At.go(b, x, c), B, At.go(b, y, c), pa, pb, {==}, At.go2(b, At.F2.min{}, x, y, c)}

# Rules and acts
# --------------

# the binders around the part, with c of them around the term
def in1(r: R1, c: Nat) -> Nat:
  match r:
    case R1.lam{_, _, _}:
      1n+c
    case _:
      c

def in2(r: R2, c: Nat) -> Nat:
  match r:
    case R2.same{f}:
      At.up2(f, c)
    case R2.unlet{_}:
      1n+c
    case R2.beta{_, _}:
      1n+c
    case R2.meet{}:
      c

def in3(r: R3, c: Nat) -> Nat:
  match r:
    case R3.same{f}:
      At.up3(f, c)
    case R3.split{_, _}:
      c

# the rule, with the act done to the terms that it drops
def R0.go(r: R0, a: At.Act, +c: Nat) -> R0:
  match r:
    case R0.unann{+T}:
      R0.unann{At.go(a, T, c)}
    case R0.hit{q, k, +m}:
      R0.hit{q, k, At.go(a, m, c)}
    case R0.cast{+P}:
      R0.cast{At.go(a, P, 2n+c)}

def R1.go(r: R1, a: At.Act, +c: Nat) -> R1:
  match r:
    case R1.miss{q, j, k, +h, ne}:
      R1.miss{q, j, k, At.go(a, h, c), ne}
    case o:
      o

def go_lhs0(a: At.Act, r: R0, -x: Bk.Term, -c: Nat) -> {At.go(a, Lhs0(r, x), c) == Lhs0(R0.go(r, a, c), At.go(a, x, c)) : Bk.Term}:
  match a r:
    case At.Act.shift{_, _} R0.unann{_}:
      {==}
    case _ R0.hit{_, _, _}:
      {==}
    case _ R0.cast{_}:
      {==}
    case At.Act.subst{_, _} R0.unann{_}:
      {==}
    case At.Act.bound{_, _, _} R0.unann{_}:
      {==}
def go_lhs1(a: At.Act, r: R1, -x: Bk.Term, -c: Nat) -> {At.go(a, Lhs1(r, x), c) == Lhs1(R1.go(r, a, c), At.go(a, x, in1(r, c))) : Bk.Term}:
  match a r:
    case At.Act.shift{_, _} R1.typ{}:
      {==}
    case _ R1.prj{}:
      {==}
    case _ R1.lam{_, _, _}:
      {==}
    case _ R1.miss{_, _, _, _, _}:
      {==}
    case At.Act.subst{_, _} R1.typ{}:
      {==}
    case At.Act.bound{_, _, _} R1.typ{}:
      {==}
def go_rhs1(b: At.Act, r: R1, -a: At.Act, -x: Bk.Term, -c: Nat) -> {At.go(b, Rhs1(r, x), c) == Rhs1(R1.go(r, a, c), At.go(b, x, in1(r, c))) : Bk.Term}:
  match b r:
    case At.Act.shift{_, _} R1.typ{}:
      {==}
    case _ R1.prj{}:
      {==}
    case _ R1.lam{_, _, _}:
      {==}
    case _ R1.miss{_, _, _, _, _}:
      {==}
    case At.Act.subst{_, _} R1.typ{}:
      {==}
    case At.Act.bound{_, _, _} R1.typ{}:
      {==}
def go_lhs2(a: At.Act, r: R2, -x: Bk.Term, -y: Bk.Term, -c: Nat) -> {At.go(a, Lhs2(r, x, y), c) == Lhs2(r, At.go(a, x, c), At.go(a, y, in2(r, c))) : Bk.Term}:
  match a r:
    case a R2.same{f}:
      At.go2(a, f, x, y, c)
    case At.Act.shift{_, _} R2.unlet{_}:
      {==}
    case _ R2.beta{_, _}:
      {==}
    case _ R2.meet{}:
      {==}
    case At.Act.subst{_, _} R2.unlet{_}:
      {==}
    case At.Act.bound{_, _, _} R2.unlet{_}:
      {==}
def go_rhs2(-ds: List<&2, Bk.Def>, +b: At.Act, r: R2, +c: Nat, +A: Bk.Term, +B: Bk.Term, +x: Bk.Term, +y: Bk.Term, pa: Step<ds, A, At.go(b, x, c)>, pb: Step<ds, B, At.go(b, y, in2(r, c))>) -> Step<ds, Lhs2(r, A, B), At.go(b, Rhs2(r, x, y), c)>:
  match r:
    case R2.same{+f}:
      Step.two{R2.same{f}, A, At.go(b, x, c), B, At.go(b, y, At.up2(f, c)), pa, pb, {==}, At.go2(b, f, x, y, c)}
    case R2.unlet{+q}:
      Step.two{R2.unlet{q}, A, At.go(b, x, c), B, At.go(b, y, 1n+c), pa, pb, {==}, MS.go_inst(b, y, x, c)}
    case R2.beta{+q, +p}:
      Step.two{R2.beta{q, p}, A, At.go(b, x, c), B, At.go(b, y, 1n+c), pa, pb, {==}, MS.go_inst(b, y, x, c)}
    case R2.meet{}:
      go_meet(ds, b, c, A, B, x, y, pa, pb, QV.of(x, y))

def go_lhs3(a: At.Act, r: R3, -x: Bk.Term, -y: Bk.Term, -z: Bk.Term, -c: Nat) -> {At.go(a, Lhs3(r, x, y, z), c) == Lhs3(r, At.go(a, x, c), At.go(a, y, in3(r, c)), At.go(a, z, c)) : Bk.Term}:
  match a r:
    case a R3.same{f}:
      At.go3(a, f, x, y, z, c)
    case At.Act.shift{_, _} R3.split{_, _}:
      {==}
    case At.Act.subst{_, _} R3.split{_, _}:
      {==}
    case At.Act.bound{_, _, _} R3.split{_, _}:
      {==}

def go_rhs3(a: At.Act, r: R3, -x: Bk.Term, -y: Bk.Term, -z: Bk.Term, -c: Nat) -> {At.go(a, Rhs3(r, x, y, z), c) == Rhs3(r, At.go(a, x, c), At.go(a, y, in3(r, c)), At.go(a, z, c)) : Bk.Term}:
  match a r:
    case a R3.same{f}:
      At.go3(a, f, x, y, z, c)
    case At.Act.shift{_, _} R3.split{_, _}:
      {==}
    case At.Act.subst{_, _} R3.split{_, _}:
      {==}
    case At.Act.bound{_, _, _} R3.split{_, _}:
      {==}

# The step from a def to its body
# -------------------------------

type Body<-ds: List<&2, Bk.Def>, -u: Bk.Term> is Data:
  Body{k: List<&2, Word(8n)>, n: List<&2, Word(8n)>, T: Bk.Term, o: Bool, eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, u, o}} : Maybe<Bk.Def>}, ec: K.Yes(Th.Term.is_closed(u, 0n))}

def Body.ref(-ds: List<&2, Bk.Def>, -u: Bk.Term, s: Body<ds, u>) -> Bk.Term:
  match s:
    case Body{k, _, _, _, _, _}:
      Bk.Term.Ref{k}
# what holds of each closed term holds of the body
def Body.closed(+ds: List<&2, Bk.Def>, -u: Bk.Term, s: Body<ds, u>, -P: Bk.Term -> Type, f: @+v: Bk.Term -> @+hv: K.Yes(Th.Term.is_closed(v, 0n)) -> P(v)) -> P(u):
  match s:
    case Body{k, n, T, o, eg, ec}:
      {\{Got: +v => +e => (%e : P(_); f(v, (%Equal.sym(Bk.Term, v, u, e) : K.Yes(Th.Term.is_closed(_, 0n)); ec))); \{}} : @g: Got<u> -> P(u)}(Got.of(u, Ev.Book.get(ds, k), n, T, o, eg))

# A step under two acts
# ---------------------
#
# When the act l and the act r give a step from each leaf to itself and from each def to its body, they give one from each
# step: l on the left, r on the right.

def step_go(~X: List<&2, Bk.Def> -> Data, ~l: @-ds: List<&2, Bk.Def> -> @x: X(ds) -> At.Act, ~r: @-ds: List<&2, Bk.Def> -> @x: X(ds) -> At.Act, ~leaf: @+ds: List<&2, Bk.Def> -> @+x: X(ds) -> @+w: At.Leaf -> @+c: Nat -> Step<ds, At.go(l(ds, x), At.Leaf.tm(w), c), At.go(r(ds, x), At.Leaf.tm(w), c)>, ~body: @+ds: List<&2, Bk.Def> -> @+x: X(ds) -> @-u: Bk.Term -> @s: Body<ds, u> -> @+c: Nat -> Step<ds, At.go(l(ds, x), Body.ref(ds, u, s), c), At.go(r(ds, x), u, c)>, +ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, s: Step<ds, t, u>, +x: X(ds), +c: Nat) -> Step<ds, At.go(l(ds, x), t, c), At.go(r(ds, x), u, c)>:
  match s:
    case Step.leaf{+w, et, eu}:
      %Equal.sym(Bk.Term, t, At.Leaf.tm(w), et) : Step<ds, At.go(l(ds, x), _, c), At.go(r(ds, x), u, c)>
      %Equal.sym(Bk.Term, u, At.Leaf.tm(w), eu) : Step<ds, At.go(l(ds, x), At.Leaf.tm(w), c), At.go(r(ds, x), _, c)>
      leaf(ds, x, w, c)
    case Step.form{+f, et, eu}:
      %Equal.sym(Bk.Term, t, At.of0(f), et) : Step<ds, At.go(l(ds, x), _, c), At.go(r(ds, x), u, c)>
      %Equal.sym(Bk.Term, u, At.of0(f), eu) : Step<ds, At.go(l(ds, x), At.of0(f), c), At.go(r(ds, x), _, c)>
      Step.form{f, At.go0(l(ds, x), f, c), At.go0(r(ds, x), f, c)}
    case Step.delta{+k, +n, +T, +o, eg, ec, et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : Step<ds, At.go(l(ds, x), _, c), At.go(r(ds, x), u, c)>
      body(ds, x, u, Body{k, n, T, o, eg, ec}, c)
    case Step.to{+q, +a, pa, et}:
      %Equal.sym(Bk.Term, t, Lhs0(q, a), et) : Step<ds, At.go(l(ds, x), _, c), At.go(r(ds, x), u, c)>
      Step.to{R0.go(q, l(ds, x), c), At.go(l(ds, x), a, c), step_go(~X, ~l, ~r, ~leaf, ~body, ds, a, u, pa, x, c), go_lhs0(l(ds, x), q, a, c)}
    case Step.one{+q, +a, +a2, pa, et, eu}:
      %Equal.sym(Bk.Term, t, Lhs1(q, a), et) : Step<ds, At.go(l(ds, x), _, c), At.go(r(ds, x), u, c)>
      %Equal.sym(Bk.Term, u, Rhs1(q, a2), eu) : Step<ds, At.go(l(ds, x), Lhs1(q, a), c), At.go(r(ds, x), _, c)>
      Step.one{R1.go(q, l(ds, x), c), At.go(l(ds, x), a, in1(q, c)), At.go(r(ds, x), a2, in1(q, c)), step_go(~X, ~l, ~r, ~leaf, ~body, ds, a, a2, pa, x, in1(q, c)), go_lhs1(l(ds, x), q, a, c), go_rhs1(r(ds, x), q, l(ds, x), a2, c)}
    case Step.two{+q, +a, +a2, +b, +b2, pa, pb, et, eu}:
      %Equal.sym(Bk.Term, t, Lhs2(q, a, b), et) : Step<ds, At.go(l(ds, x), _, c), At.go(r(ds, x), u, c)>
      %Equal.sym(Bk.Term, u, Rhs2(q, a2, b2), eu) : Step<ds, At.go(l(ds, x), Lhs2(q, a, b), c), At.go(r(ds, x), _, c)>
      %Equal.sym(Bk.Term, At.go(l(ds, x), Lhs2(q, a, b), c), Lhs2(q, At.go(l(ds, x), a, c), At.go(l(ds, x), b, in2(q, c))), go_lhs2(l(ds, x), q, a, b, c)) : Step<ds, _, At.go(r(ds, x), Rhs2(q, a2, b2), c)>
      go_rhs2(ds, r(ds, x), q, c, At.go(l(ds, x), a, c), At.go(l(ds, x), b, in2(q, c)), a2, b2, step_go(~X, ~l, ~r, ~leaf, ~body, ds, a, a2, pa, x, c), step_go(~X, ~l, ~r, ~leaf, ~body, ds, b, b2, pb, x, in2(q, c)))
    case Step.three{+q, +a, +a2, +b, +b2, +d, +d2, pa, pb, pd, et, eu}:
      %Equal.sym(Bk.Term, t, Lhs3(q, a, b, d), et) : Step<ds, At.go(l(ds, x), _, c), At.go(r(ds, x), u, c)>
      %Equal.sym(Bk.Term, u, Rhs3(q, a2, b2, d2), eu) : Step<ds, At.go(l(ds, x), Lhs3(q, a, b, d), c), At.go(r(ds, x), _, c)>
      Step.three{q, At.go(l(ds, x), a, c), At.go(r(ds, x), a2, c), At.go(l(ds, x), b, in3(q, c)), At.go(r(ds, x), b2, in3(q, c)), At.go(l(ds, x), d, c), At.go(r(ds, x), d2, c), step_go(~X, ~l, ~r, ~leaf, ~body, ds, a, a2, pa, x, c), step_go(~X, ~l, ~r, ~leaf, ~body, ds, b, b2, pb, x, in3(q, c)), step_go(~X, ~l, ~r, ~leaf, ~body, ds, d, d2, pd, x, c), go_lhs3(l(ds, x), q, a, b, d, c), go_rhs3(r(ds, x), q, a2, b2, d2, c)}

# Shift and substitution
# ----------------------

def Shift(ds: List<&2, Bk.Def>) -> Data:
  Nat

def Shift.act(-ds: List<&2, Bk.Def>, d: Shift(ds)) -> At.Act:
  At.Act.shift{d, Nil{}}

def Shift.leaf(+ds: List<&2, Bk.Def>, +d: Shift(ds), +w: At.Leaf, +c: Nat) -> Step<ds, At.go(Shift.act(ds, d), At.Leaf.tm(w), c), At.go(Shift.act(ds, d), At.Leaf.tm(w), c)>:
  match w:
    case At.Leaf.var{+i}:
      Step.leaf{At.Leaf.var{Ev.Term.shift.at(Nat.is_lt(i, c), i, d)}, {==}, {==}}
    case At.Leaf.ref{+k}:
      Step.leaf{At.Leaf.ref{k}, {==}, {==}}

def Shift.body(+ds: List<&2, Bk.Def>, +d: Shift(ds), -u: Bk.Term, s: Body<ds, u>, +c: Nat) -> Step<ds, At.go(Shift.act(ds, d), Body.ref(ds, u, s), c), At.go(Shift.act(ds, d), u, c)>:
  match s:
    case Body{+k, +n, +T, +o, +eg, +ec}:
      %Body.closed(ds, u, Body{k, n, T, o, eg, ec}, v => {v == Ev.Term.shift(v, d, c) : Bk.Term}, v => hv => MS.closed_up(v, d, c, hv)) : Step<ds, Bk.Term.Ref{k}, _>
      Step.delta{k, n, T, o, eg, ec, {==}}

def step_shift(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, s: Step<ds, t, u>, +d: Nat, +c: Nat) -> Step<ds, Ev.Term.shift(t, d, c), Ev.Term.shift(u, d, c)>:
  step_go(~Shift, ~Shift.act, ~Shift.act, ~Shift.leaf, ~Shift.body, ds, t, u, s, d, c)

# a step of two terms is a step of their shifts (Lean: par_ren)
def par_shift(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, p: Th.Par<ds, t, u>, +d: Nat, +c: Nat) -> Th.Par<ds, Ev.Term.shift(t, d, c), Ev.Term.shift(u, d, c)>:
  Step.par(ds, Ev.Term.shift(t, d, c), Ev.Term.shift(u, d, c), step_shift(ds, t, u, Step.of(ds, t, u, p), d, c))

# a step from each term of e to its term of e2
type Steps<-ds: List<&2, Bk.Def>, -e: List<&2, Bk.Term>, -e2: List<&2, Bk.Term>> is Data:
  Steps.nil{ee: {e == Nil{} : List<&2, Bk.Term>}, ee2: {e2 == Nil{} : List<&2, Bk.Term>}}
  Steps.con{x: Bk.Term, x2: Bk.Term, r: List<&2, Bk.Term>, r2: List<&2, Bk.Term>, px: Step<ds, x, x2>, pr: Steps<ds, r, r2>, ee: {e == Con{x, r} : List<&2, Bk.Term>}, ee2: {e2 == Con{x2, r2} : List<&2, Bk.Term>}}

def Steps.get(-ds: List<&2, Bk.Def>, -e: List<&2, Bk.Term>, -e2: List<&2, Bk.Term>, pe: Steps<ds, e, e2>, i: Nat) -> Step<ds, Ev.Env.sub(e, i), Ev.Env.sub(e2, i)>:
  match pe i:
    case Steps.nil{ee, ee2} j:
      %Equal.sym(List<&2, Bk.Term>, e, Nil{}, ee) : Step<ds, Ev.Env.sub(_, j), Ev.Env.sub(e2, j)>
      %Equal.sym(List<&2, Bk.Term>, e2, Nil{}, ee2) : Step<ds, Ev.Env.sub(Nil{}, j), Ev.Env.sub(_, j)>
      Step.leaf{At.Leaf.var{j}, {==}, {==}}
    case Steps.con{x, x2, r, r2, px, _, ee, ee2} 0n:
      %Equal.sym(List<&2, Bk.Term>, e, Con{x, r}, ee) : Step<ds, Ev.Env.sub(_, 0n), Ev.Env.sub(e2, 0n)>
      %Equal.sym(List<&2, Bk.Term>, e2, Con{x2, r2}, ee2) : Step<ds, Ev.Env.sub(Con{x, r}, 0n), Ev.Env.sub(_, 0n)>
      px
    case Steps.con{x, x2, r, r2, _, pr, ee, ee2} 1n+j:
      %Equal.sym(List<&2, Bk.Term>, e, Con{x, r}, ee) : Step<ds, Ev.Env.sub(_, 1n+j), Ev.Env.sub(e2, 1n+j)>
      %Equal.sym(List<&2, Bk.Term>, e2, Con{x2, r2}, ee2) : Step<ds, Ev.Env.sub(Con{x, r}, 1n+j), Ev.Env.sub(_, 1n+j)>
      Steps.get(ds, r, r2, pr, j)

type Ends<-ds: List<&2, Bk.Def>> is Data:
  Ends{e: List<&2, Bk.Term>, e2: List<&2, Bk.Term>, pe: Steps<ds, e, e2>}

def Subst(ds: List<&2, Bk.Def>) -> Data:
  Ends<ds>

def Subst.l(-ds: List<&2, Bk.Def>, x: Subst(ds)) -> At.Act:
  match x:
    case Ends{e, _, _}:
      At.Act.subst{e, Nil{}}

def Subst.r(-ds: List<&2, Bk.Def>, x: Subst(ds)) -> At.Act:
  match x:
    case Ends{_, e2, _}:
      At.Act.subst{e2, Nil{}}

def Subst.leaf(+ds: List<&2, Bk.Def>, +x: Subst(ds), +w: At.Leaf, +c: Nat) -> Step<ds, At.go(Subst.l(ds, x), At.Leaf.tm(w), c), At.go(Subst.r(ds, x), At.Leaf.tm(w), c)>:
  match x w:
    case Ends{+e, +e2, +pe} At.Leaf.var{+i}:
      By.nat(c, d => Step<ds, Ev.Term.lift(e, d, i), Ev.Term.lift(e2, d, i)>, Steps.get(ds, e, e2, pe, i), +p => By.bool(Nat.is_lt(i, 1n+p), lt => Step<ds, Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n)), Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(e2, Nat.sub(i, 1n+p)), 1n+p, 0n))>, Step.leaf{At.Leaf.var{i}, {==}, {==}}, step_shift(ds, Ev.Env.sub(e, Nat.sub(i, 1n+p)), Ev.Env.sub(e2, Nat.sub(i, 1n+p)), Steps.get(ds, e, e2, pe, Nat.sub(i, 1n+p)), 1n+p, 0n)))
    case Ends{_, _, _} At.Leaf.ref{+k}:
      Step.leaf{At.Leaf.ref{k}, {==}, {==}}

def Subst.body(+ds: List<&2, Bk.Def>, +x: Subst(ds), -u: Bk.Term, s: Body<ds, u>, +c: Nat) -> Step<ds, At.go(Subst.l(ds, x), Body.ref(ds, u, s), c), At.go(Subst.r(ds, x), u, c)>:
  match x s:
    case Ends{_, +e2, _} Body{+k, +n, +T, +o, +eg, +ec}:
      %Body.closed(ds, u, Body{k, n, T, o, eg, ec}, v => {v == Ev.Term.subst(v, e2, c) : Bk.Term}, v => hv => MS.closed_any(v, e2, c, hv)) : Step<ds, Bk.Term.Ref{k}, _>
      Step.delta{k, n, T, o, eg, ec, {==}}

# a step of two terms, and a step from each term of e to its term of e2, is a step of the substitutions (Lean: par_sub)
def step_subst(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, s: Step<ds, t, u>, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +pe: Steps<ds, e, e2>, +c: Nat) -> Step<ds, Ev.Term.subst(t, e, c), Ev.Term.subst(u, e2, c)>:
  step_go(~Subst, ~Subst.l, ~Subst.r, ~Subst.leaf, ~Subst.body, ds, t, u, s, Ends{e, e2, pe}, c)

# each term of e steps to itself
def Steps.refl(-ds: List<&2, Bk.Def>, e: List<&2, Bk.Term>) -> Steps<ds, e, e>:
  match e:
    case Nil{}:
      Steps.nil{{==}, {==}}
    case Con{+x, +r}:
      Steps.con{x, x, r, r, Step.of(ds, x, x, P.refl(ds, x)), Steps.refl(ds, r), {==}, {==}}

# a step of two bodies and a step of two values is a step of the instances (Lean: par_inst)
def step_inst(+ds: List<&2, Bk.Def>, -f: Bk.Term, -f2: Bk.Term, +v: Bk.Term, +v2: Bk.Term, pf: Step<ds, f, f2>, pv: Step<ds, v, v2>) -> Step<ds, Ev.Term.inst(f, v), Ev.Term.inst(f2, v2)>:
  step_subst(ds, f, f2, pf, Con{v, Nil{}}, Con{v2, Nil{}}, Steps.con{v, v2, Nil{}, Nil{}, pv, Steps.nil{{==}, {==}}, {==}, {==}}, 0n)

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
      Th.Pars.step{Ev.Term.subst(m, e, d), Step.par(ds, Ev.Term.subst(t, e, d), Ev.Term.subst(m, e, d), step_subst(ds, t, m, Step.of(ds, t, m, p), e, e, Steps.refl(ds, e), d)), pars_subst(ds, m, u, rest, e, d)}
