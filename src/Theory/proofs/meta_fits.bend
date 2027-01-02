import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../impl.bend as Th
import ./par.bend as P
import ./pars.bend as Ps
import ./meta_par.bend as MP
import ./meta_diamond.bend as MD
import ./meta_conv.bend as MC

# The order of quantities that fitting two kinds asks
# ===================================================
#
# Th.Fits.typ asks of two quantities g and h: with any terms put in, g converts with the
# label of Q2 where h does. That is Above(ds, g, h). It holds when g and h convert, when g is
# the label of Q2, when h is the label of Q0 or Q1, for a meet on the left when it holds for
# both sides, and for a meet on the right when it holds for one side. A hypothesis is used
# once, so a run of steps that two parts need is kept as Run, a copy of Th.Pars that is Data.
# The cases of the rules are made by a script from a table of the rules.

# Runs as Data
# ------------

# a run of steps that can be used more than once: Th.Pars, as Data
type Run<-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term> is Data:
  Run.refl{e: {t == u : Bk.Term}}
  Run.step{m: Bk.Term, p: MP.Step<ds, t, m>, rest: Run<ds, m, u>}

def Run.of(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, ps: Th.Pars<ds, t, u>) -> Run<ds, t, u>:
  match ps:
    case Th.Pars.refl{e}:
      Run.refl{e}
    case Th.Pars.step{m, p, rest}:
      Run.step{m, MP.Step.of(ds, t, m, p), Run.of(ds, m, u, rest)}

def Run.pars(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: Run<ds, t, u>) -> Th.Pars<ds, t, u>:
  match r:
    case Run.refl{e}:
      Th.Pars.refl{e}
    case Run.step{m, p, rest}:
      Th.Pars.step{m, MP.Step.par(ds, t, m, p), Run.pars(ds, m, u, rest)}

# Labels
# ------

# a run of steps from a label ends at the label
def pars_lab(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, ps: Th.Pars<ds, t, u>, -k: List<&2, Word(8n)>, e: {t == Bk.Term.Lab{k} : Bk.Term}) -> {u == Bk.Term.Lab{k} : Bk.Term}:
  match ps:
    case Th.Pars.refl{eq}:
      %eq : {_ == Bk.Term.Lab{k} : Bk.Term}
      e
    case Th.Pars.step{m, p, rest}:
      pars_lab(ds, m, u, rest, k, MD.Inv.lab(ds, k, m, (%e : Th.Par<ds, _, m>; p)))

# a term that converts with a label reduces to it
def conv_lab(-ds: List<&2, Bk.Def>, -a: Bk.Term, -k: List<&2, Word(8n)>, c: Th.Conv<ds, a, Bk.Term.Lab{k}>) -> Th.Pars<ds, a, Bk.Term.Lab{k}>:
  match c:
    case Th.Conv{m, pa, pb}:
      %pars_lab(ds, Bk.Term.Lab{k}, m, pb, k, {==}) : Th.Pars<ds, a, _>
      pa

# The steps of a meet
# -------------------

def Is.min(t: Bk.Term) -> Type:
  match t:
    case Bk.Term.Min{_, _}:
      Unit
    case _:
      Empty

def Un.min.a(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Min{a, _}:
      a
    case o:
      o

def Un.min.b(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Min{_, b}:
      b
    case o:
      o

# what a step from the meet of a and b gives: the meet of what a and b step to, as it stands
# or as far as the two quantities are known
type InvMin<-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -u: Bk.Term> is Type:
  InvMin.min{A: Bk.Term, B: Bk.Term, pa: Th.Par<ds, a, A>, pb: Th.Par<ds, b, B>, e: {u == Bk.Term.Min{A, B} : Bk.Term}}
  InvMin.meet{A: Bk.Term, B: Bk.Term, pa: Th.Par<ds, a, A>, pb: Th.Par<ds, b, B>, e: {u == Th.Term.qmin(A, B) : Bk.Term}}

# both a and b reduce to the label of Q2
type Both<-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term> is Type:
  Both{pa: Th.Pars<ds, a, Th.Term.quan(Bk.Quan.Q2{})>, pb: Th.Pars<ds, b, Th.Term.quan(Bk.Quan.Q2{})>}

def Both.pre(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, pa: Th.Par<ds, a, a2>, pb: Th.Par<ds, b, b2>, r: Both<ds, a2, b2>) -> Both<ds, a, b>:
  match r:
    case Both{ra, rb}:
      Both{Th.Pars.step{a2, pa, ra}, Th.Pars.step{b2, pb, rb}}

# a meet that reduces to the label of Q2: both of its sides do
def min_q2(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: Run<ds, t, u>, -a: Bk.Term, -b: Bk.Term, +et: {t == Bk.Term.Min{a, b} : Bk.Term}, +eu: {u == Th.Term.quan(Bk.Quan.Q2{}) : Bk.Term}) -> Both<ds, a, b>:
  match r:
    case Run.refl{e}:
      Empty.absurd(Both<ds, a, b>, (%Equal.trans(Bk.Term, Bk.Term.Min{a, b}, t, Th.Term.quan(Bk.Quan.Q2{}), Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et), Equal.trans(Bk.Term, t, u, Th.Term.quan(Bk.Quan.Q2{}), e, eu)) : Is.min(_); Unit{} : Empty))
    case Run.step{m, p, +rest}:
      {\{InvMin.min: +a22 => +b22 => pa => pb => em2 => Both.pre(ds, a, b, a22, b22, pa, pb, min_q2(ds, m, u, rest, a22, b22, em2, eu)); \{InvMin.meet: +a22 => +b22 => pa => pb => em2 => {\{MP.QV.l2: +ea => Both{Th.Pars.step{a22, pa, Th.Pars.refl{Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q2{}), a22, ea)}}, Th.Pars.step{b22, pb, (%eu : Th.Pars<ds, b22, _>; %Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q2{}), a22, ea) : Th.Pars<ds, Th.Term.qmin(_, b22), u>; %em2 : Th.Pars<ds, _, u>; Run.pars(ds, m, u, rest))}}; \{MP.QV.r2: +eb => Both{Th.Pars.step{a22, pa, (%eu : Th.Pars<ds, a22, _>; %Equal.sym(Bk.Term, a22, Th.Term.qmin(a22, Th.Term.quan(Bk.Quan.Q2{})), MP.qmin_r2(a22)) : Th.Pars<ds, _, u>; %Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q2{}), b22, eb) : Th.Pars<ds, Th.Term.qmin(a22, _), u>; %em2 : Th.Pars<ds, _, u>; Run.pars(ds, m, u, rest))}, Th.Pars.step{b22, pb, Th.Pars.refl{Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q2{}), b22, eb)}}}; \{MP.QV.l0: ea => Empty.absurd(Both<ds, a, b>, (%pars_lab(ds, Th.Term.quan(Bk.Quan.Q0{}), Th.Term.quan(Bk.Quan.Q2{}), (%eu : Th.Pars<ds, Th.Term.quan(Bk.Quan.Q0{}), _>; %Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q0{}), Th.Term.qmin(Th.Term.quan(Bk.Quan.Q0{}), b22), MP.qmin_l0(b22)) : Th.Pars<ds, _, u>; %Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q0{}), a22, ea) : Th.Pars<ds, Th.Term.qmin(_, b22), u>; %em2 : Th.Pars<ds, _, u>; Run.pars(ds, m, u, rest)), Ev.Quan.name(Bk.Quan.Q0{}), {==}) : K.is_t(Th.Term.is_quan(_, Bk.Quan.Q2{})); Unit{} : Empty)); \{MP.QV.r0: eb => Empty.absurd(Both<ds, a, b>, (%pars_lab(ds, Th.Term.quan(Bk.Quan.Q0{}), Th.Term.quan(Bk.Quan.Q2{}), (%eu : Th.Pars<ds, Th.Term.quan(Bk.Quan.Q0{}), _>; %Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q0{}), Th.Term.qmin(a22, Th.Term.quan(Bk.Quan.Q0{})), MP.qmin_r0(a22)) : Th.Pars<ds, _, u>; %Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q0{}), b22, eb) : Th.Pars<ds, Th.Term.qmin(a22, _), u>; %em2 : Th.Pars<ds, _, u>; Run.pars(ds, m, u, rest)), Ev.Quan.name(Bk.Quan.Q0{}), {==}) : K.is_t(Th.Term.is_quan(_, Bk.Quan.Q2{})); Unit{} : Empty)); \{MP.QV.b1: ea => eb => Empty.absurd(Both<ds, a, b>, (%pars_lab(ds, Th.Term.quan(Bk.Quan.Q1{}), Th.Term.quan(Bk.Quan.Q2{}), (%eu : Th.Pars<ds, Th.Term.quan(Bk.Quan.Q1{}), _>; %Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q1{}), a22, ea) : Th.Pars<ds, Th.Term.qmin(_, Th.Term.quan(Bk.Quan.Q1{})), u>; %Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q1{}), b22, eb) : Th.Pars<ds, Th.Term.qmin(a22, _), u>; %em2 : Th.Pars<ds, _, u>; Run.pars(ds, m, u, rest)), Ev.Quan.name(Bk.Quan.Q1{}), {==}) : K.is_t(Th.Term.is_quan(_, Bk.Quan.Q2{})); Unit{} : Empty)); \{MP.QV.min: e2 => Both.pre(ds, a, b, a22, b22, pa, pb, min_q2(ds, m, u, rest, a22, b22, Equal.trans(Bk.Term, m, Th.Term.qmin(a22, b22), Bk.Term.Min{a22, b22}, em2, Equal.sym(Bk.Term, Bk.Term.Min{a22, b22}, Th.Term.qmin(a22, b22), e2)), eu)); \{}}}}}}} : @v2: MP.QV<a22, b22> -> Both<ds, a, b>}(MP.QV.of(a22, b22)); \{}}} : @i2: InvMin<ds, a, b, m> -> Both<ds, a, b>}({\{Th.Par.var: _ => +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.ref: _ => +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.ann: _ => _ => _ => _ => _ => _ => +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.lett: _ => _ => _ => _ => _ => _ => _ => +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.typ: _ => _ => _ => +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.min: +y_a => +y_a2 => +y_b => +y_b2 => y_pa => y_pb => +y_et => +y_eu => InvMin.min{y_a2, y_b2, (%Equal.cong(Bk.Term, Bk.Term, s => Un.min.a(s), Bk.Term.Min{y_a, y_b}, Bk.Term.Min{a, b}, Equal.sym(Bk.Term, Bk.Term.Min{a, b}, Bk.Term.Min{y_a, y_b}, y_et)) : Th.Par<ds, _, y_a2>; y_pa), (%Equal.cong(Bk.Term, Bk.Term, s => Un.min.b(s), Bk.Term.Min{y_a, y_b}, Bk.Term.Min{a, b}, Equal.sym(Bk.Term, Bk.Term.Min{a, b}, Bk.Term.Min{y_a, y_b}, y_et)) : Th.Par<ds, _, y_b2>; y_pb), y_eu}; \{Th.Par.all: _ => _ => _ => _ => _ => _ => _ => +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.lam: _ => _ => _ => _ => _ => _ => +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.app: _ => _ => _ => _ => _ => _ => _ => +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.sig: _ => _ => _ => _ => _ => _ => _ => +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.tup: _ => _ => _ => _ => _ => _ => _ => +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.prj: _ => _ => _ => +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.enu: _ => +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.lab: _ => +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.mat: _ => _ => _ => _ => _ => _ => _ => +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.efq: +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.eql: _ => _ => _ => _ => _ => _ => _ => _ => _ => +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.rfl: +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.rwt: _ => _ => _ => _ => _ => _ => _ => _ => _ => +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.delta: _ => _ => _ => _ => _ => _ => +y_et => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.unann: _ => _ => _ => +y_et => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.unlet: _ => _ => _ => _ => _ => _ => _ => +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.beta: _ => _ => _ => _ => _ => _ => _ => _ => +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.split: _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.hit: _ => _ => _ => _ => _ => +y_et => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.miss: _ => _ => _ => _ => _ => _ => _ => _ => +y_et => _ => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.cast: _ => _ => _ => +y_et => Empty.absurd(InvMin<ds, a, b, m>, (%y_et : Is.min(_); Unit{} : Empty)); \{Th.Par.meet: +y_a => +y_a2 => +y_b => +y_b2 => y_pa => y_pb => +y_et => +y_eu => InvMin.meet{y_a2, y_b2, (%Equal.cong(Bk.Term, Bk.Term, s => Un.min.a(s), Bk.Term.Min{y_a, y_b}, Bk.Term.Min{a, b}, Equal.sym(Bk.Term, Bk.Term.Min{a, b}, Bk.Term.Min{y_a, y_b}, y_et)) : Th.Par<ds, _, y_a2>; y_pa), (%Equal.cong(Bk.Term, Bk.Term, s => Un.min.b(s), Bk.Term.Min{y_a, y_b}, Bk.Term.Min{a, b}, Equal.sym(Bk.Term, Bk.Term.Min{a, b}, Bk.Term.Min{y_a, y_b}, y_et)) : Th.Par<ds, _, y_b2>; y_pb), y_eu}; \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : @p2: Th.Par<ds, Bk.Term.Min{a, b}, m> -> InvMin<ds, a, b, m>}((%et : Th.Par<ds, _, m>; MP.Step.par(ds, t, m, p))))

# The order
# ---------

# with any terms put in, g converts with the label of Q2 where h does
def Above(ds: List<&2, Bk.Def>, g: Bk.Term, h: Bk.Term) -> Type:
  @e: List<&2, Bk.Term> -> Th.Conv<ds, Ev.Term.subst(h, e, 0n), Th.Term.quan(Bk.Quan.Q2{})> -> Th.Conv<ds, Ev.Term.subst(g, e, 0n), Th.Term.quan(Bk.Quan.Q2{})>

# two quantities that convert
def above_conv(+ds: List<&2, Bk.Def>, +g: Bk.Term, +h: Bk.Term, c: Th.Conv<ds, g, h>) -> Above(ds, g, h):
  e0 => c2 => (+e = e0; MD.conv_trans(ds, Ev.Term.subst(g, e, 0n), Ev.Term.subst(h, e, 0n), Th.Term.quan(Bk.Quan.Q2{}), MC.conv_subst(ds, g, h, c, e, 0n), c2))

# the label of Q2 is above each quantity
def above_q2(-ds: List<&2, Bk.Def>, -h: Bk.Term) -> Above(ds, Th.Term.quan(Bk.Quan.Q2{}), h):
  e => c => P.conv_refl(ds, Th.Term.quan(Bk.Quan.Q2{}))

# each quantity is above the labels of Q0 and Q1
def above_low(-ds: List<&2, Bk.Def>, -g: Bk.Term, q: Bk.Quan, lo: {Th.Quan.is_eq(q, Bk.Quan.Q2{}) == False{} : Bool}) -> Above(ds, g, Th.Term.quan(q)):
  e => c => Empty.absurd(Th.Conv<ds, Ev.Term.subst(g, e, 0n), Th.Term.quan(Bk.Quan.Q2{})>, {\{Bk.Quan.Q0: lo2 => c2 => (%pars_lab(ds, Th.Term.quan(Bk.Quan.Q0{}), Th.Term.quan(Bk.Quan.Q2{}), conv_lab(ds, Th.Term.quan(Bk.Quan.Q0{}), Ev.Quan.name(Bk.Quan.Q2{}), c2), Ev.Quan.name(Bk.Quan.Q0{}), {==}) : K.is_t(Th.Term.is_quan(_, Bk.Quan.Q2{})); Unit{}); \{Bk.Quan.Q1: lo2 => c2 => (%pars_lab(ds, Th.Term.quan(Bk.Quan.Q1{}), Th.Term.quan(Bk.Quan.Q2{}), conv_lab(ds, Th.Term.quan(Bk.Quan.Q1{}), Ev.Quan.name(Bk.Quan.Q2{}), c2), Ev.Quan.name(Bk.Quan.Q1{}), {==}) : K.is_t(Th.Term.is_quan(_, Bk.Quan.Q2{})); Unit{}); \{Bk.Quan.Q2: lo2 => c2 => K.ft(Empty, lo2); \{}}}} : @q2: Bk.Quan -> @lo2: {Th.Quan.is_eq(q2, Bk.Quan.Q2{}) == False{} : Bool} -> @c2: Th.Conv<ds, Th.Term.quan(q2), Th.Term.quan(Bk.Quan.Q2{})> -> Empty}(q, lo, c))

# a meet is above what both of its sides are above
def above_min(-ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, -h: Bk.Term, fa: Above(ds, a, h), fb: Above(ds, b, h)) -> Above(ds, Bk.Term.Min{a, b}, h):
  e0 => c => (+e = e0; +r = Run.of(ds, Ev.Term.subst(h, e, 0n), Th.Term.quan(Bk.Quan.Q2{}), conv_lab(ds, Ev.Term.subst(h, e, 0n), Ev.Quan.name(Bk.Quan.Q2{}), c)); Th.Conv{Th.Term.quan(Bk.Quan.Q2{}), P.trans(ds, Bk.Term.Min{Ev.Term.subst(a, e, 0n), Ev.Term.subst(b, e, 0n)}, Bk.Term.Min{Th.Term.quan(Bk.Quan.Q2{}), Th.Term.quan(Bk.Quan.Q2{})}, Th.Term.quan(Bk.Quan.Q2{}), P.trans(ds, Bk.Term.Min{Ev.Term.subst(a, e, 0n), Ev.Term.subst(b, e, 0n)}, Bk.Term.Min{Th.Term.quan(Bk.Quan.Q2{}), Ev.Term.subst(b, e, 0n)}, Bk.Term.Min{Th.Term.quan(Bk.Quan.Q2{}), Th.Term.quan(Bk.Quan.Q2{})}, Ps.min_a(ds, Ev.Term.subst(b, e, 0n), Ev.Term.subst(a, e, 0n), Th.Term.quan(Bk.Quan.Q2{}), conv_lab(ds, Ev.Term.subst(a, e, 0n), Ev.Quan.name(Bk.Quan.Q2{}), fa(e, Th.Conv{Th.Term.quan(Bk.Quan.Q2{}), Run.pars(ds, Ev.Term.subst(h, e, 0n), Th.Term.quan(Bk.Quan.Q2{}), r), Th.Pars.refl{{==}}})), Ev.Term.subst(a, e, 0n), {==}), Ps.min_b(ds, Th.Term.quan(Bk.Quan.Q2{}), Ev.Term.subst(b, e, 0n), Th.Term.quan(Bk.Quan.Q2{}), conv_lab(ds, Ev.Term.subst(b, e, 0n), Ev.Quan.name(Bk.Quan.Q2{}), fb(e, Th.Conv{Th.Term.quan(Bk.Quan.Q2{}), Run.pars(ds, Ev.Term.subst(h, e, 0n), Th.Term.quan(Bk.Quan.Q2{}), r), Th.Pars.refl{{==}}})), Ev.Term.subst(b, e, 0n), {==})), P.one(ds, Bk.Term.Min{Th.Term.quan(Bk.Quan.Q2{}), Th.Term.quan(Bk.Quan.Q2{})}, Th.Term.quan(Bk.Quan.Q2{}), Th.Par.meet{Th.Term.quan(Bk.Quan.Q2{}), Th.Term.quan(Bk.Quan.Q2{}), Th.Term.quan(Bk.Quan.Q2{}), Th.Term.quan(Bk.Quan.Q2{}), P.refl(ds, Th.Term.quan(Bk.Quan.Q2{})), P.refl(ds, Th.Term.quan(Bk.Quan.Q2{})), {==}, {==}})), Th.Pars.refl{{==}}})

# what is above one side of a meet is above the meet
def above_min_a(-ds: List<&2, Bk.Def>, -g: Bk.Term, -a: Bk.Term, -b: Bk.Term, f: Above(ds, g, a)) -> Above(ds, g, Bk.Term.Min{a, b}):
  e => c => f(e, Th.Conv{Th.Term.quan(Bk.Quan.Q2{}), {\{Both: pa => _ => pa; \{}} : @x2: Both<ds, Ev.Term.subst(a, e, 0n), Ev.Term.subst(b, e, 0n)> -> Th.Pars<ds, Ev.Term.subst(a, e, 0n), Th.Term.quan(Bk.Quan.Q2{})>}(min_q2(ds, Bk.Term.Min{Ev.Term.subst(a, e, 0n), Ev.Term.subst(b, e, 0n)}, Th.Term.quan(Bk.Quan.Q2{}), Run.of(ds, Bk.Term.Min{Ev.Term.subst(a, e, 0n), Ev.Term.subst(b, e, 0n)}, Th.Term.quan(Bk.Quan.Q2{}), conv_lab(ds, Bk.Term.Min{Ev.Term.subst(a, e, 0n), Ev.Term.subst(b, e, 0n)}, Ev.Quan.name(Bk.Quan.Q2{}), c)), Ev.Term.subst(a, e, 0n), Ev.Term.subst(b, e, 0n), {==}, {==})), Th.Pars.refl{{==}}})

def above_min_b(-ds: List<&2, Bk.Def>, -g: Bk.Term, -a: Bk.Term, -b: Bk.Term, f: Above(ds, g, b)) -> Above(ds, g, Bk.Term.Min{a, b}):
  e => c => f(e, Th.Conv{Th.Term.quan(Bk.Quan.Q2{}), {\{Both: _ => pb => pb; \{}} : @x2: Both<ds, Ev.Term.subst(a, e, 0n), Ev.Term.subst(b, e, 0n)> -> Th.Pars<ds, Ev.Term.subst(b, e, 0n), Th.Term.quan(Bk.Quan.Q2{})>}(min_q2(ds, Bk.Term.Min{Ev.Term.subst(a, e, 0n), Ev.Term.subst(b, e, 0n)}, Th.Term.quan(Bk.Quan.Q2{}), Run.of(ds, Bk.Term.Min{Ev.Term.subst(a, e, 0n), Ev.Term.subst(b, e, 0n)}, Th.Term.quan(Bk.Quan.Q2{}), conv_lab(ds, Bk.Term.Min{Ev.Term.subst(a, e, 0n), Ev.Term.subst(b, e, 0n)}, Ev.Quan.name(Bk.Quan.Q2{}), c)), Ev.Term.subst(a, e, 0n), Ev.Term.subst(b, e, 0n), {==}, {==})), Th.Pars.refl{{==}}})

# what holds of two quantities that g and h reduce to holds of g and h
def above_pre(+ds: List<&2, Bk.Def>, +g: Bk.Term, +g2: Bk.Term, +h: Bk.Term, +h2: Bk.Term, pg: Th.Pars<ds, g, g2>, ph: Th.Pars<ds, h, h2>, f: Above(ds, g2, h2)) -> Above(ds, g, h):
  e0 => c => (+e = e0; {\{Th.Conv: m => px => py => Th.Conv{m, P.trans(ds, Ev.Term.subst(g, e, 0n), Ev.Term.subst(g2, e, 0n), m, MP.pars_subst(ds, g, g2, pg, e, 0n), px), py}; \{}} : @c2: Th.Conv<ds, Ev.Term.subst(g2, e, 0n), Th.Term.quan(Bk.Quan.Q2{})> -> Th.Conv<ds, Ev.Term.subst(g, e, 0n), Th.Term.quan(Bk.Quan.Q2{})>}(f(e, MD.conv_trans(ds, Ev.Term.subst(h2, e, 0n), Ev.Term.subst(h, e, 0n), Th.Term.quan(Bk.Quan.Q2{}), Th.Conv{Ev.Term.subst(h2, e, 0n), Th.Pars.refl{{==}}, MP.pars_subst(ds, h, h2, ph, e, 0n)}, c))))
