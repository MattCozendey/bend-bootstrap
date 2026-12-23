# Writes src/Theory/proofs/meta_fits.bend: the whole file is generated here.
from rules import RULES, fields
PATH = "/home/user/bend-bootstrap/src/Theory/proofs/meta_fits.bend"
Q = lambda n: f"Th.Term.quan(Bk.Quan.Q{n}{{}})"
Q2, Q1, Q0 = Q(2), Q(1), Q(0)
N2 = "Ev.Quan.name(Bk.Quan.Q2{})"
S = lambda t: f"Ev.Term.subst({t}, e, 0n)"
def ypat(r):
    return ", ".join(("" if ty.startswith("Th.Par<") else "+") + "y_" + nm for nm, ty in fields(r, "Th.Par"))
inv = []
G = "InvMin<ds, a, b, u>"
for r in RULES:
    name = r[0]
    if name in ("min", "meet"):
        un = lambda f, x: f"(%Equal.cong(Bk.Term, Bk.Term, s => Un.min.{f}(s), Bk.Term.Min{{y_a, y_b}}, Bk.Term.Min{{a, b}}, Equal.sym(Bk.Term, Bk.Term.Min{{a, b}}, Bk.Term.Min{{y_a, y_b}}, y_et)) : Th.Par<ds, _, y_{x}2>; y_p{x})"
        body = f"InvMin.{name}{{y_a2, y_b2, {un('a', 'a')}, {un('b', 'b')}, y_eu}}"
    else:
        body = f"Empty.absurd({G}, (%y_et : Is.min(_); Unit{{}} : Empty))"
    inv.append(f"    case Th.Par.{name}{{{ypat(r)}}}:\n      {body}")
def low(q, pre):
    # the rewrites pre turn rest into a run from the label of q to the label of Q2
    return f"""      Empty.absurd(Both<ds, a, b>, (%pars_lab(ds, {q}, {Q2}, (%eu : Th.Pars<ds, {q}, _>; {pre}%em : Th.Pars<ds, _, u>; rest), Ev.Quan.name(Bk.Quan.Q{q[-4]}{{}}), {{==}}) : K.is_t(Th.Term.is_quan(_, Bk.Quan.Q2{{}})); Unit{{}} : Empty))"""
sym = lambda a, b, e: f"Equal.sym(Bk.Term, {a}, {b}, {e})"
SRC = f"""import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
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
  Run.refl{{e: {{t == u : Bk.Term}}}}
  Run.step{{m: Bk.Term, p: MP.Step<ds, t, m>, rest: Run<ds, m, u>}}

def Run.of(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, ps: Th.Pars<ds, t, u>) -> Run<ds, t, u>:
  match ps:
    case Th.Pars.refl{{e}}:
      Run.refl{{e}}
    case Th.Pars.step{{m, p, rest}}:
      Run.step{{m, MP.Step.of(ds, t, m, p), Run.of(ds, m, u, rest)}}

def Run.pars(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: Run<ds, t, u>) -> Th.Pars<ds, t, u>:
  match r:
    case Run.refl{{e}}:
      Th.Pars.refl{{e}}
    case Run.step{{m, p, rest}}:
      Th.Pars.step{{m, MP.Step.par(ds, t, m, p), Run.pars(ds, m, u, rest)}}

# Labels
# ------

# a run of steps from a label ends at the label
def pars_lab(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, ps: Th.Pars<ds, t, u>, -k: List<&2, Word(8n)>, e: {{t == Bk.Term.Lab{{k}} : Bk.Term}}) -> {{u == Bk.Term.Lab{{k}} : Bk.Term}}:
  match ps:
    case Th.Pars.refl{{eq}}:
      %eq : {{_ == Bk.Term.Lab{{k}} : Bk.Term}}
      e
    case Th.Pars.step{{m, p, rest}}:
      pars_lab(ds, m, u, rest, k, MD.Inv.lab(ds, k, m, (%e : Th.Par<ds, _, m>; p)))

# a term that converts with a label reduces to it
def conv_lab(-ds: List<&2, Bk.Def>, -a: Bk.Term, -k: List<&2, Word(8n)>, c: Th.Conv<ds, a, Bk.Term.Lab{{k}}>) -> Th.Pars<ds, a, Bk.Term.Lab{{k}}>:
  match c:
    case Th.Conv{{m, pa, pb}}:
      %pars_lab(ds, Bk.Term.Lab{{k}}, m, pb, k, {{==}}) : Th.Pars<ds, a, _>
      pa

# The steps of a meet
# -------------------

def Is.min(t: Bk.Term) -> Type:
  match t:
    case Bk.Term.Min{{_, _}}:
      Unit
    case _:
      Empty

def Un.min.a(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Min{{a, _}}:
      a
    case o:
      o

def Un.min.b(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Min{{_, b}}:
      b
    case o:
      o

# what a step from the meet of a and b gives: the meet of what a and b step to, as it stands
# or as far as the two quantities are known
type InvMin<-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -u: Bk.Term> is Type:
  InvMin.min{{A: Bk.Term, B: Bk.Term, pa: Th.Par<ds, a, A>, pb: Th.Par<ds, b, B>, e: {{u == Bk.Term.Min{{A, B}} : Bk.Term}}}}
  InvMin.meet{{A: Bk.Term, B: Bk.Term, pa: Th.Par<ds, a, A>, pb: Th.Par<ds, b, B>, e: {{u == Th.Term.qmin(A, B) : Bk.Term}}}}

def Inv.min(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -u: Bk.Term, p: Th.Par<ds, Bk.Term.Min{{a, b}}, u>) -> {G}:
  match p:
{chr(10).join(inv)}

# both a and b reduce to the label of Q2
type Both<-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term> is Type:
  Both{{pa: Th.Pars<ds, a, {Q2}>, pb: Th.Pars<ds, b, {Q2}>}}

def Both.a(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, x: Both<ds, a, b>) -> Th.Pars<ds, a, {Q2}>:
  match x:
    case Both{{pa, _}}:
      pa

def Both.b(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, x: Both<ds, a, b>) -> Th.Pars<ds, b, {Q2}>:
  match x:
    case Both{{_, pb}}:
      pb

def Both.pre(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, pa: Th.Par<ds, a, a2>, pb: Th.Par<ds, b, b2>, r: Both<ds, a2, b2>) -> Both<ds, a, b>:
  match r:
    case Both{{ra, rb}}:
      Both{{Th.Pars.step{{a2, pa, ra}}, Th.Pars.step{{b2, pb, rb}}}}

# a meet that took the step of the two quantities a2 and b2, as far as they are known, to m,
# and m reduces to the label of Q2: by how the meet of a2 and b2 comes
def min_q2.meet(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, -m: Bk.Term, -u: Bk.Term, pa: Th.Par<ds, a, a2>, pb: Th.Par<ds, b, b2>, v: MP.QV<a2, b2>, em: {{m == Th.Term.qmin(a2, b2) : Bk.Term}}, rest: Th.Pars<ds, m, u>, eu: {{u == {Q2} : Bk.Term}}, rec: {{m == Bk.Term.Min{{a2, b2}} : Bk.Term}} -> Both<ds, a2, b2>) -> Both<ds, a, b>:
  match v:
    case MP.QV.l2{{+ea}}:
      Both{{Th.Pars.step{{a2, pa, Th.Pars.refl{{{sym(Q2, 'a2', 'ea')}}}}}, Th.Pars.step{{b2, pb, (%eu : Th.Pars<ds, b2, _>; %{sym(Q2, 'a2', 'ea')} : Th.Pars<ds, Th.Term.qmin(_, b2), u>; %em : Th.Pars<ds, _, u>; rest)}}}}
    case MP.QV.r2{{+eb}}:
      Both{{Th.Pars.step{{a2, pa, (%eu : Th.Pars<ds, a2, _>; %{sym('a2', f'Th.Term.qmin(a2, {Q2})', 'MP.qmin_r2(a2)')} : Th.Pars<ds, _, u>; %{sym(Q2, 'b2', 'eb')} : Th.Pars<ds, Th.Term.qmin(a2, _), u>; %em : Th.Pars<ds, _, u>; rest)}}, Th.Pars.step{{b2, pb, Th.Pars.refl{{{sym(Q2, 'b2', 'eb')}}}}}}}
    case MP.QV.l0{{ea}}:
{low(Q0, f"%{sym(Q0, f'Th.Term.qmin({Q0}, b2)', 'MP.qmin_l0(b2)')} : Th.Pars<ds, _, u>; %{sym(Q0, 'a2', 'ea')} : Th.Pars<ds, Th.Term.qmin(_, b2), u>; ")}
    case MP.QV.r0{{eb}}:
{low(Q0, f"%{sym(Q0, f'Th.Term.qmin(a2, {Q0})', 'MP.qmin_r0(a2)')} : Th.Pars<ds, _, u>; %{sym(Q0, 'b2', 'eb')} : Th.Pars<ds, Th.Term.qmin(a2, _), u>; ")}
    case MP.QV.b1{{ea, eb}}:
{low(Q1, f"%{sym(Q1, 'a2', 'ea')} : Th.Pars<ds, Th.Term.qmin(_, {Q1}), u>; %{sym(Q1, 'b2', 'eb')} : Th.Pars<ds, Th.Term.qmin(a2, _), u>; ")}
    case MP.QV.min{{e}}:
      Both.pre(ds, a, b, a2, b2, pa, pb, rec(Equal.trans(Bk.Term, m, Th.Term.qmin(a2, b2), Bk.Term.Min{{a2, b2}}, em, {sym('Bk.Term.Min{a2, b2}', 'Th.Term.qmin(a2, b2)', 'e')})))

def min_q2.at(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -m: Bk.Term, -u: Bk.Term, i: InvMin<ds, a, b, m>, rest: Th.Pars<ds, m, u>, eu: {{u == {Q2} : Bk.Term}}, rec: @a2: Bk.Term -> @b2: Bk.Term -> {{m == Bk.Term.Min{{a2, b2}} : Bk.Term}} -> Both<ds, a2, b2>) -> Both<ds, a, b>:
  match i:
    case InvMin.min{{+a2, +b2, pa, pb, em}}:
      Both.pre(ds, a, b, a2, b2, pa, pb, rec(a2, b2, em))
    case InvMin.meet{{+a2, +b2, pa, pb, em}}:
      min_q2.meet(ds, a, b, a2, b2, m, u, pa, pb, MP.QV.of(a2, b2), em, rest, eu, rec(a2, b2))

# a meet that reduces to the label of Q2: both of its sides do
def min_q2(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: Run<ds, t, u>, -a: Bk.Term, -b: Bk.Term, +et: {{t == Bk.Term.Min{{a, b}} : Bk.Term}}, +eu: {{u == {Q2} : Bk.Term}}) -> Both<ds, a, b>:
  match r:
    case Run.refl{{e}}:
      Empty.absurd(Both<ds, a, b>, (%Equal.trans(Bk.Term, Bk.Term.Min{{a, b}}, t, {Q2}, {sym('t', 'Bk.Term.Min{a, b}', 'et')}, Equal.trans(Bk.Term, t, u, {Q2}, e, eu)) : Is.min(_); Unit{{}} : Empty))
    case Run.step{{m, p, +rest}}:
      min_q2.at(ds, a, b, m, u, Inv.min(ds, a, b, m, (%et : Th.Par<ds, _, m>; MP.Step.par(ds, t, m, p))), Run.pars(ds, m, u, rest), eu, a2 => b2 => em => min_q2(ds, m, u, rest, a2, b2, em, eu))

# The order
# ---------

# with any terms put in, g converts with the label of Q2 where h does
def Above(ds: List<&2, Bk.Def>, g: Bk.Term, h: Bk.Term) -> Type:
  @e: List<&2, Bk.Term> -> Th.Conv<ds, {S('h')}, {Q2}> -> Th.Conv<ds, {S('g')}, {Q2}>

# two quantities that convert
def above_conv(+ds: List<&2, Bk.Def>, +g: Bk.Term, +h: Bk.Term, c: Th.Conv<ds, g, h>) -> Above(ds, g, h):
  e0 => c2 => (+e = e0; MD.conv_trans(ds, {S('g')}, {S('h')}, {Q2}, MC.conv_subst(ds, g, h, c, e, 0n), c2))

# the label of Q2 is above each quantity
def above_q2(-ds: List<&2, Bk.Def>, -h: Bk.Term) -> Above(ds, {Q2}, h):
  e => c => P.conv_refl(ds, {Q2})

# the labels of Q0 and Q1 do not convert with the label of Q2
def low_absurd(-ds: List<&2, Bk.Def>, q: Bk.Quan, lo: {{Th.Quan.is_eq(q, Bk.Quan.Q2{{}}) == False{{}} : Bool}}, c: Th.Conv<ds, Th.Term.quan(q), {Q2}>) -> Empty:
  match q:
    case Bk.Quan.Q0{{}}:
      %pars_lab(ds, {Q0}, {Q2}, conv_lab(ds, {Q0}, {N2}, c), Ev.Quan.name(Bk.Quan.Q0{{}}), {{==}}) : K.is_t(Th.Term.is_quan(_, Bk.Quan.Q2{{}}))
      Unit{{}}
    case Bk.Quan.Q1{{}}:
      %pars_lab(ds, {Q1}, {Q2}, conv_lab(ds, {Q1}, {N2}, c), Ev.Quan.name(Bk.Quan.Q1{{}}), {{==}}) : K.is_t(Th.Term.is_quan(_, Bk.Quan.Q2{{}}))
      Unit{{}}
    case Bk.Quan.Q2{{}}:
      K.ft(Empty, lo)

# each quantity is above the labels of Q0 and Q1
def above_low(-ds: List<&2, Bk.Def>, -g: Bk.Term, q: Bk.Quan, lo: {{Th.Quan.is_eq(q, Bk.Quan.Q2{{}}) == False{{}} : Bool}}) -> Above(ds, g, Th.Term.quan(q)):
  e => c => Empty.absurd(Th.Conv<ds, {S('g')}, {Q2}>, low_absurd(ds, q, lo, c))

def pars_min(-ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, pa: Th.Pars<ds, a, a2>, pb: Th.Pars<ds, b, b2>) -> Th.Pars<ds, Bk.Term.Min{{a, b}}, Bk.Term.Min{{a2, b2}}>:
  P.trans(ds, Bk.Term.Min{{a, b}}, Bk.Term.Min{{a2, b}}, Bk.Term.Min{{a2, b2}}, Ps.min_a(ds, b, a, a2, pa, a, {{==}}), Ps.min_b(ds, a2, b, b2, pb, b, {{==}}))

# the meet of two terms that convert with the label of Q2 converts with it
def meet_q2(-ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, ca: Th.Conv<ds, a, {Q2}>, cb: Th.Conv<ds, b, {Q2}>) -> Th.Conv<ds, Bk.Term.Min{{a, b}}, {Q2}>:
  Th.Conv{{{Q2}, P.trans(ds, Bk.Term.Min{{a, b}}, Bk.Term.Min{{{Q2}, {Q2}}}, {Q2}, pars_min(ds, a, b, {Q2}, {Q2}, conv_lab(ds, a, {N2}, ca), conv_lab(ds, b, {N2}, cb)), P.one(ds, Bk.Term.Min{{{Q2}, {Q2}}}, {Q2}, Th.Par.meet{{{Q2}, {Q2}, {Q2}, {Q2}, P.refl(ds, {Q2}), P.refl(ds, {Q2}), {{==}}, {{==}}}})), Th.Pars.refl{{{{==}}}}}}

# a meet is above what both of its sides are above
def above_min(-ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, -h: Bk.Term, fa: Above(ds, a, h), fb: Above(ds, b, h)) -> Above(ds, Bk.Term.Min{{a, b}}, h):
  e0 => c => (+e = e0; +r = Run.of(ds, {S('h')}, {Q2}, conv_lab(ds, {S('h')}, {N2}, c)); meet_q2(ds, {S('a')}, {S('b')}, fa(e, Th.Conv{{{Q2}, Run.pars(ds, {S('h')}, {Q2}, r), Th.Pars.refl{{{{==}}}}}}), fb(e, Th.Conv{{{Q2}, Run.pars(ds, {S('h')}, {Q2}, r), Th.Pars.refl{{{{==}}}}}})))

# what is above one side of a meet is above the meet
def above_min_a(-ds: List<&2, Bk.Def>, -g: Bk.Term, -a: Bk.Term, -b: Bk.Term, f: Above(ds, g, a)) -> Above(ds, g, Bk.Term.Min{{a, b}}):
  e => c => f(e, Th.Conv{{{Q2}, Both.a(ds, {S('a')}, {S('b')}, min_q2(ds, Bk.Term.Min{{{S('a')}, {S('b')}}}, {Q2}, Run.of(ds, Bk.Term.Min{{{S('a')}, {S('b')}}}, {Q2}, conv_lab(ds, Bk.Term.Min{{{S('a')}, {S('b')}}}, {N2}, c)), {S('a')}, {S('b')}, {{==}}, {{==}})), Th.Pars.refl{{{{==}}}}}})

def above_min_b(-ds: List<&2, Bk.Def>, -g: Bk.Term, -a: Bk.Term, -b: Bk.Term, f: Above(ds, g, b)) -> Above(ds, g, Bk.Term.Min{{a, b}}):
  e => c => f(e, Th.Conv{{{Q2}, Both.b(ds, {S('a')}, {S('b')}, min_q2(ds, Bk.Term.Min{{{S('a')}, {S('b')}}}, {Q2}, Run.of(ds, Bk.Term.Min{{{S('a')}, {S('b')}}}, {Q2}, conv_lab(ds, Bk.Term.Min{{{S('a')}, {S('b')}}}, {N2}, c)), {S('a')}, {S('b')}, {{==}}, {{==}})), Th.Pars.refl{{{{==}}}}}})

def above_pre.of(-ds: List<&2, Bk.Def>, -a: Bk.Term, -x: Bk.Term, pa: Th.Pars<ds, a, x>, c: Th.Conv<ds, x, {Q2}>) -> Th.Conv<ds, a, {Q2}>:
  match c:
    case Th.Conv{{m, px, py}}:
      Th.Conv{{m, P.trans(ds, a, x, m, pa, px), py}}

# what holds of two quantities that g and h reduce to holds of g and h
def above_pre(+ds: List<&2, Bk.Def>, +g: Bk.Term, +g2: Bk.Term, +h: Bk.Term, +h2: Bk.Term, pg: Th.Pars<ds, g, g2>, ph: Th.Pars<ds, h, h2>, f: Above(ds, g2, h2)) -> Above(ds, g, h):
  e0 => c => (+e = e0; above_pre.of(ds, {S('g')}, {S('g2')}, MP.pars_subst(ds, g, g2, pg, e, 0n), f(e, MD.conv_trans(ds, {S('h2')}, {S('h')}, {Q2}, Th.Conv{{{S('h2')}, Th.Pars.refl{{{{==}}}}, MP.pars_subst(ds, h, h2, ph, e, 0n)}}, c))))

# two kinds fit when the quantity of the first is above the quantity of the second
def fits_typ(-ds: List<&2, Bk.Def>, g: Bk.Term, h: Bk.Term, f: Above(ds, g, h)) -> Th.Fits<ds, Bk.Term.Typ{{g}}, Bk.Term.Typ{{h}}>:
  Th.Fits.typ{{g, h, f, {{==}}, {{==}}}}
"""
open(PATH, "w").write(SRC)
