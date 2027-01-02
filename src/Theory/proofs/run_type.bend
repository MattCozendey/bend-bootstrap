import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../../Compiler/Prims/proofs/kit.bend as Pk
import ../impl.bend as Th
import ../claims.bend as Cl
import ./par.bend as P
import ./meta_par.bend as MP
import ./meta_fits.bend as MF
import ./typed_data.bend as TD
import ./typed_open.bend as TO
import ./run_type_step.bend as RS
import ./run_type_conv.bend as RC
import ./run_type_fits.bend as RF
import ./run_type_gen.bend as RG
import ../../Shared/proofs/split.bend as By

# A step keeps the type
# =====================
#
# Claim.keeps_type (Lean: sr), by induction on the typing: the step is read by RS.from, and the
# parts of a redex by RG.gen.

# Steps
# -----

def step_refl(-ds: List<&2, Bk.Def>, +t: Bk.Term) -> MP.Step<ds, t, t>:
  MP.Step.of(ds, t, t, P.refl(ds, t))

def step_inst(+ds: List<&2, Bk.Def>, -f: Bk.Term, -f2: Bk.Term, +v: Bk.Term, +v2: Bk.Term, pf: MP.Step<ds, f, f2>, pv: MP.Step<ds, v, v2>) -> MP.Step<ds, Ev.Term.inst(f, v), Ev.Term.inst(f2, v2)>:
  MP.Step.of(ds, Ev.Term.inst(f, v), Ev.Term.inst(f2, v2), MP.par_inst(ds, f, f2, v, v2, MP.Step.par(ds, f, f2, pf), MP.Step.par(ds, v, v2, pv)))

def run_inst(+ds: List<&2, Bk.Def>, +f: Bk.Term, -a: Bk.Term, -b: Bk.Term, r: MF.Run<ds, a, b>, +a1: Bk.Term, +ea: {a == a1 : Bk.Term}) -> MF.Run<ds, Ev.Term.inst(f, a1), Ev.Term.inst(f, b)>:
  match r:
    case MF.Run.refl{e}:
      %e : MF.Run<ds, Ev.Term.inst(f, a1), Ev.Term.inst(f, _)>
      %Equal.sym(Bk.Term, a, a1, ea) : MF.Run<ds, Ev.Term.inst(f, a1), Ev.Term.inst(f, _)>
      MF.Run.refl{{==}}
    case MF.Run.step{+m, p, rest}:
      MF.Run.step{Ev.Term.inst(f, m), step_inst(ds, f, f, a1, m, step_refl(ds, f), (%ea : MP.Step<ds, _, m>; p)), run_inst(ds, f, m, b, rest, m, {==})}

def conv_inst(+ds: List<&2, Bk.Def>, +f: Bk.Term, +a: Bk.Term, +b: Bk.Term, c: TD.ConvD<ds, a, b>) -> TD.ConvD<ds, Ev.Term.inst(f, a), Ev.Term.inst(f, b)>:
  match c:
    case TD.ConvD{+m, pa, pb}:
      TD.ConvD{Ev.Term.inst(f, m), run_inst(ds, f, a, m, pa, a, {==}), run_inst(ds, f, b, m, pb, b, {==})}

# f with a step's end put in for the step's start
def inst_back(+ds: List<&2, Bk.Def>, +f: Bk.Term, +a: Bk.Term, +b: Bk.Term, p: MP.Step<ds, a, b>) -> TD.ConvD<ds, Ev.Term.inst(f, b), Ev.Term.inst(f, a)>:
  RC.step_back(ds, Ev.Term.inst(f, a), Ev.Term.inst(f, b), step_inst(ds, f, f, a, b, step_refl(ds, f), p))

# The book
# --------

type Both<-ds: List<&2, Bk.Def>, -T: Bk.Term, -v: Bk.Term> is Data:
  Both{pT: TD.TypedD<ds, Nil{}, T, Th.Term.T1()>, pv: TD.TypedD<ds, Nil{}, v, T>}

def Def.type(d: Bk.Def) -> Bk.Term:
  match d:
    case Bk.Def{_, T, _, _}:
      T

def Def.body(d: Bk.Def) -> Bk.Term:
  match d:
    case Bk.Def{_, _, v, _}:
      v

def Def.or(m: Maybe<Bk.Def>, d: Bk.Def) -> Bk.Def:
  match m:
    case None{}:
      d
    case Some{e}:
      e

def looked(-ds: List<&2, Bk.Def>, rest: List<&2, Bk.Def>, book: Cl.Defs.Typed(ds, rest), +k: List<&2, Word(8n)>, +d: Bk.Def, e: {Ev.Book.get(rest, k) == Some{d} : Maybe<Bk.Def>}) -> Both<ds, Def.type(d), Def.body(d)>:
  match rest:
    case Nil{}:
      K.ff(Both<ds, Def.type(d), Def.body(d)>, Equal.cong(Maybe<Bk.Def>, Bool, m => {\{None: False{}; \{Some: _ => True{}; \{}}} : @m3: Maybe<Bk.Def> -> Bool}(m), None{}, Some{d}, e))
    case Con{Bk.Def{+n, +T, +v, +o}, +tail}:
      match book:
        case (pT, more):
          match more:
            case (pv, others):
              By.bool(Sd.Name.is_eq(n, k), b => @e2: {Ev.Book.get.if(b, Bk.Def{n, T, v, o}, Ev.Book.get(tail, k)) == Some{d} : Maybe<Bk.Def>} -> Both<ds, Def.type(d), Def.body(d)>, e2 => (%Equal.cong(Maybe<Bk.Def>, Bk.Def, m2 => Def.or(m2, d), Some{Bk.Def{n, T, v, o}}, Some{d}, e2) : Both<ds, Def.type(_), Def.body(_)>; Both{pT, pv}), e2 => looked(ds, tail, others, k, d, e2))(e)

def quan_typed(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, q: Bk.Quan) -> TD.TypedD<ds, G, Th.Term.quan(q), Bk.Term.Enu{Th.Names.quans()}>:
  match q:
    case Bk.Quan.Q0{}:
      TD.TypedD.lab{Ev.Quan.name(q), Th.Names.quans(), {==}, {==}, {==}}
    case Bk.Quan.Q1{}:
      TD.TypedD.lab{Ev.Quan.name(q), Th.Names.quans(), {==}, {==}, {==}}
    case Bk.Quan.Q2{}:
      TD.TypedD.lab{Ev.Quan.name(q), Th.Names.quans(), {==}, {==}, {==}}

def rfl_sides.gen(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, +A: Bk.Term, g: RG.Typed<ds, G, Bk.Term.Rfl{}, Bk.Term.Eql{a, b, A}>) -> TD.ConvD<ds, a, b>:
  match g:
    case RG.Typed{+U, h, fit}:
      match h:
        case RG.GenRfl{+a0, +b0, +A0, c, +eU}:
          {\{RC.SameEql: ca => cb => _ => RC.conv(ds, a, a0, b, ca, RC.conv(ds, a0, b0, b, c, TD.ConvD.sym(ds, b, b0, cb))); \{}} : @s2: RC.SameEql<ds, a, b, A, a0, b0, A0> -> TD.ConvD<ds, a, b>}(RC.same_eql(ds, a, b, A, a0, b0, A0, RF.fits_same(ds, U, Bk.Term.Eql{a, b, A}, fit, Bk.Term.Eql{a0, b0, A0}, eU, Bk.Term.Eql{a0, b0, A0}, 4n, TD.ConvD.refl(ds, Bk.Term.Eql{a0, b0, A0}), {==}, {==})))

# Labels
# ------

def lab_in.gen(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +k: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, g: RG.Typed<ds, G, Bk.Term.Lab{k}, Bk.Term.Enu{ks}>) -> {Th.Names.has(ks, k) == True{} : Bool}:
  match g:
    case RG.Typed{+U, h, fit}:
      match h:
        case RG.GenLab{+js, ek, eU}:
          RF.has_within(js, ks, k, RF.fits_enu(ds, js, ks, (%eU : TD.FitsD<ds, _, Bk.Term.Enu{ks}>; fit)), ek)

# The cases
# ---------

# what the induction gives for t: each step keeps the type T
def Keeps(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term) -> Type:
  @+u: Bk.Term -> MP.Step<ds, t, u> -> TD.TypedD<ds, G, u, T>

def keep_ref(+ds: List<&2, Bk.Def>, book: Cl.Defs.Typed(ds, ds), -G: List<&2, Bk.Term>, +u: Bk.Term, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +D: Bk.Term, +v: Bk.Term, +o: Bool, +eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, D, v, o}} : Maybe<Bk.Def>}, ec: {Th.Term.is_closed(D, 0n) == True{} : Bool}, s: RS.FromRef<ds, k, u>) -> TD.TypedD<ds, G, u, D>:
  match s:
    case RS.FromRef.same{eu}:
      TD.TypedD.ref{k, n, D, v, o, eg, ec, eu, {==}}
    case RS.FromRef.delta{+n2, +D2, +o2, +eg2, _}:
      {\{Both: _ => pv => TO.typed_closed(ds, G, u, D, (%Equal.cong(Maybe<Bk.Def>, Bk.Term, m => Def.type(Def.or(m, Bk.Def{Nil{}, D, u, False{}})), Some{Bk.Def{n2, D2, u, o2}}, Some{Bk.Def{n, D, v, o}}, Equal.trans(Maybe<Bk.Def>, Some{Bk.Def{n2, D2, u, o2}}, Ev.Book.get(ds, k), Some{Bk.Def{n, D, v, o}}, Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds, k), Some{Bk.Def{n2, D2, u, o2}}, eg2), eg)) : TD.TypedD<ds, Nil{}, u, _>; pv)); \{}} : @b2: Both<ds, D2, u> -> TD.TypedD<ds, G, u, D>}(looked(ds, ds, book, k, Bk.Def{n2, D2, u, o2}, eg2))

def keep_ann(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +u: Bk.Term, +x: Bk.Term, +T: Bk.Term, iT: Keeps(ds, G, T, Th.Term.T1()), ix: Keeps(ds, G, x, T), s: RS.FromAnn<ds, x, T, u>) -> TD.TypedD<ds, G, u, T>:
  match s:
    case RS.FromAnn.same{+x2, +T2, px, +pT, eu}:
      TD.TypedD.conv{T2, TD.TypedD.ann{x2, iT(T2, pT), TD.TypedD.conv{T, ix(x2, px), TD.FitsD.conv{RC.step_conv(ds, T, T2, pT)}}, eu}, TD.FitsD.conv{RC.step_back(ds, T, T2, pT)}}
    case RS.FromAnn.un{px}:
      ix(u, px)

def keep_let(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -T: Bk.Term, +u: Bk.Term, +q: Bk.Quan, +v: Bk.Term, +V: Bk.Term, +f: Bk.Term, pd: TD.TypedD.data(ds, G, q, V), iv: Keeps(ds, G, v, V), iF: Keeps(ds, G, Ev.Term.inst(f, v), T), s: RS.FromLet<ds, q, v, f, u>) -> TD.TypedD<ds, G, u, T>:
  match s:
    case RS.FromLet.same{+v2, +f2, +pv, pf, eu}:
      TD.TypedD.lett{q, v2, V, f2, iv(v2, pv), pd, iF(Ev.Term.inst(f2, v2), step_inst(ds, f, f2, v, v2, pf, pv)), eu}
    case RS.FromLet.un{+v2, +f2, pv, pf, eu}:
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f2, v2), eu) : TD.TypedD<ds, G, _, T>
      iF(Ev.Term.inst(f2, v2), step_inst(ds, f, f2, v, v2, pf, pv))

def keep_typ(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -u: Bk.Term, -g: Bk.Term, ig: Keeps(ds, G, g, Bk.Term.Enu{Th.Names.quans()}), s: RS.FromTyp<ds, g, u>) -> TD.TypedD<ds, G, u, Th.Term.T1()>:
  match s:
    case RS.FromTyp.same{+g2, pg, eu}:
      TD.TypedD.typ{g2, ig(g2, pg), eu, {==}}

def keep_min(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -u: Bk.Term, -a: Bk.Term, -b: Bk.Term, ia: Keeps(ds, G, a, Bk.Term.Enu{Th.Names.quans()}), ib: Keeps(ds, G, b, Bk.Term.Enu{Th.Names.quans()}), s: RS.FromMin<ds, a, b, u>) -> TD.TypedD<ds, G, u, Bk.Term.Enu{Th.Names.quans()}>:
  match s:
    case RS.FromMin.same{+a2, +b2, pa, pb, eu}:
      TD.TypedD.min{a2, b2, ia(a2, pa), ib(b2, pb), eu, {==}}
    case RS.FromMin.meet{+a2, +b2, pa, pb, eu}:
      %Equal.sym(Bk.Term, u, Th.Term.qmin(a2, b2), eu) : TD.TypedD<ds, G, _, Bk.Term.Enu{Th.Names.quans()}>
      {\{MP.QV.l2: ea => (%ea : TD.TypedD<ds, G, Th.Term.qmin(_, b2), Bk.Term.Enu{Th.Names.quans()}>; ib(b2, pb)); \{MP.QV.r2: eb => (%eb : TD.TypedD<ds, G, Th.Term.qmin(a2, _), Bk.Term.Enu{Th.Names.quans()}>; %MP.qmin_r2(a2) : TD.TypedD<ds, G, _, Bk.Term.Enu{Th.Names.quans()}>; ia(a2, pa)); \{MP.QV.l0: ea => (%ea : TD.TypedD<ds, G, Th.Term.qmin(_, b2), Bk.Term.Enu{Th.Names.quans()}>; %MP.qmin_l0(b2) : TD.TypedD<ds, G, _, Bk.Term.Enu{Th.Names.quans()}>; quan_typed(ds, G, Bk.Quan.Q0{})); \{MP.QV.r0: eb => (%eb : TD.TypedD<ds, G, Th.Term.qmin(a2, _), Bk.Term.Enu{Th.Names.quans()}>; %MP.qmin_r0(a2) : TD.TypedD<ds, G, _, Bk.Term.Enu{Th.Names.quans()}>; quan_typed(ds, G, Bk.Quan.Q0{})); \{MP.QV.b1: ea => eb => (%ea : TD.TypedD<ds, G, Th.Term.qmin(_, b2), Bk.Term.Enu{Th.Names.quans()}>; %eb : TD.TypedD<ds, G, Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), _), Bk.Term.Enu{Th.Names.quans()}>; quan_typed(ds, G, Bk.Quan.Q1{})); \{MP.QV.min: e => (%e : TD.TypedD<ds, G, _, Bk.Term.Enu{Th.Names.quans()}>; TD.TypedD.min{a2, b2, ia(a2, pa), ib(b2, pb), {==}, {==}}); \{}}}}}}} : @v2: MP.QV<a2, b2> -> TD.TypedD<ds, G, Th.Term.qmin(a2, b2), Bk.Term.Enu{Th.Names.quans()}>}(MP.QV.of(a2, b2))

def keep_all(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -u: Bk.Term, +q: Bk.Quan, +A: Bk.Term, -B: Bk.Term, iA: Keeps(ds, G, A, Th.Term.kindof(q, Th.Term.T1())), iB: Keeps(ds, Con{A, G}, B, Th.Term.T1()), s: RS.FromAll<ds, q, A, B, u>) -> TD.TypedD<ds, G, u, Th.Term.T1()>:
  match s:
    case RS.FromAll.same{+A2, +B2, +pA, pB, eu}:
      TD.TypedD.all{q, A2, B2, iA(A2, pA), TO.typed_ctx_pars(ds, G, A, A2, B2, Th.Term.T1(), iB(B2, pB), P.one(ds, A, A2, MP.Step.par(ds, A, A2, pA))), eu, {==}}

def keep_sig(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -u: Bk.Term, +q: Bk.Quan, +A: Bk.Term, -B: Bk.Term, +g: Bk.Term, iA: Keeps(ds, G, A, Th.Term.kindof(q, Bk.Term.Typ{g})), iB: Keeps(ds, Con{A, G}, B, Bk.Term.Typ{Th.Term.up(g)}), s: RS.FromSig<ds, q, A, B, u>) -> TD.TypedD<ds, G, u, Bk.Term.Typ{g}>:
  match s:
    case RS.FromSig.same{+A2, +B2, +pA, pB, eu}:
      TD.TypedD.sig{q, A2, B2, g, iA(A2, pA), TO.typed_ctx_pars(ds, G, A, A2, B2, Bk.Term.Typ{Th.Term.up(g)}, iB(B2, pB), P.one(ds, A, A2, MP.Step.par(ds, A, A2, pA))), eu, {==}}

def keep_lam(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -u: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +A: Bk.Term, +B: Bk.Term, -f: Bk.Term, el: {Ev.Quan.lives_as(r, q) == True{} : Bool}, pd: TD.TypedD.data(ds, G, q, A), iF: Keeps(ds, Con{A, G}, f, B), s: RS.FromLam<ds, q, f, u>) -> TD.TypedD<ds, G, u, Bk.Term.All{r, A, B}>:
  match s:
    case RS.FromLam.same{+p, +f2, pf, +ep, eu}:
      TD.TypedD.lam{p, r, A, B, f2, {\{Bk.Quan.Q0: \{Bk.Quan.Q0: \{Bk.Quan.Q0: el2 => ep2 => {==}; \{Bk.Quan.Q1: el2 => ep2 => K.ff({Ev.Quan.lives_as(Bk.Quan.Q0{}, Bk.Quan.Q1{}) == True{} : Bool}, ep2); \{Bk.Quan.Q2: el2 => ep2 => K.ff({Ev.Quan.lives_as(Bk.Quan.Q0{}, Bk.Quan.Q2{}) == True{} : Bool}, ep2); \{}}}}; \{Bk.Quan.Q1: \{Bk.Quan.Q0: el2 => ep2 => {==}; \{Bk.Quan.Q1: el2 => ep2 => K.ff({Ev.Quan.lives_as(Bk.Quan.Q0{}, Bk.Quan.Q1{}) == True{} : Bool}, el2); \{Bk.Quan.Q2: el2 => ep2 => K.ff({Ev.Quan.lives_as(Bk.Quan.Q0{}, Bk.Quan.Q2{}) == True{} : Bool}, el2); \{}}}}; \{Bk.Quan.Q2: \{Bk.Quan.Q0: el2 => ep2 => {==}; \{Bk.Quan.Q1: el2 => ep2 => K.ff({Ev.Quan.lives_as(Bk.Quan.Q0{}, Bk.Quan.Q1{}) == True{} : Bool}, el2); \{Bk.Quan.Q2: el2 => ep2 => K.ff({Ev.Quan.lives_as(Bk.Quan.Q0{}, Bk.Quan.Q2{}) == True{} : Bool}, el2); \{}}}}; \{}}}}; \{Bk.Quan.Q1: \{Bk.Quan.Q0: \{Bk.Quan.Q0: el2 => ep2 => K.ff({Ev.Quan.lives_as(Bk.Quan.Q1{}, Bk.Quan.Q0{}) == True{} : Bool}, el2); \{Bk.Quan.Q1: el2 => ep2 => {==}; \{Bk.Quan.Q2: el2 => ep2 => {==}; \{}}}}; \{Bk.Quan.Q1: \{Bk.Quan.Q0: el2 => ep2 => K.ff({Ev.Quan.lives_as(Bk.Quan.Q1{}, Bk.Quan.Q0{}) == True{} : Bool}, ep2); \{Bk.Quan.Q1: el2 => ep2 => {==}; \{Bk.Quan.Q2: el2 => ep2 => {==}; \{}}}}; \{Bk.Quan.Q2: \{Bk.Quan.Q0: el2 => ep2 => K.ff({Ev.Quan.lives_as(Bk.Quan.Q1{}, Bk.Quan.Q0{}) == True{} : Bool}, ep2); \{Bk.Quan.Q1: el2 => ep2 => {==}; \{Bk.Quan.Q2: el2 => ep2 => {==}; \{}}}}; \{}}}}; \{Bk.Quan.Q2: \{Bk.Quan.Q0: \{Bk.Quan.Q0: el2 => ep2 => K.ff({Ev.Quan.lives_as(Bk.Quan.Q2{}, Bk.Quan.Q0{}) == True{} : Bool}, el2); \{Bk.Quan.Q1: el2 => ep2 => {==}; \{Bk.Quan.Q2: el2 => ep2 => {==}; \{}}}}; \{Bk.Quan.Q1: \{Bk.Quan.Q0: el2 => ep2 => K.ff({Ev.Quan.lives_as(Bk.Quan.Q2{}, Bk.Quan.Q0{}) == True{} : Bool}, ep2); \{Bk.Quan.Q1: el2 => ep2 => {==}; \{Bk.Quan.Q2: el2 => ep2 => {==}; \{}}}}; \{Bk.Quan.Q2: \{Bk.Quan.Q0: el2 => ep2 => K.ff({Ev.Quan.lives_as(Bk.Quan.Q2{}, Bk.Quan.Q0{}) == True{} : Bool}, ep2); \{Bk.Quan.Q1: el2 => ep2 => {==}; \{Bk.Quan.Q2: el2 => ep2 => {==}; \{}}}}; \{}}}}; \{}}}} : @r2: Bk.Quan -> @q2: Bk.Quan -> @p2: Bk.Quan -> @el2: {Ev.Quan.lives_as(r2, q2) == True{} : Bool} -> @ep2: {Th.Quan.lams_as(p2, q2) == True{} : Bool} -> {Ev.Quan.lives_as(r2, p2) == True{} : Bool}}(r, q, p, el, ep), {\{Bk.Quan.Q0: \{Bk.Quan.Q0: ep3 => pd2 => Unit{}; \{Bk.Quan.Q1: ep3 => pd2 => Unit{}; \{Bk.Quan.Q2: ep3 => pd2 => K.ff(TD.TypedD.data(ds, G, Bk.Quan.Q2{}, A), ep3); \{}}}}; \{Bk.Quan.Q1: \{Bk.Quan.Q0: ep3 => pd2 => Unit{}; \{Bk.Quan.Q1: ep3 => pd2 => Unit{}; \{Bk.Quan.Q2: ep3 => pd2 => K.ff(TD.TypedD.data(ds, G, Bk.Quan.Q2{}, A), ep3); \{}}}}; \{Bk.Quan.Q2: \{Bk.Quan.Q0: ep3 => pd2 => Unit{}; \{Bk.Quan.Q1: ep3 => pd2 => Unit{}; \{Bk.Quan.Q2: ep3 => pd2 => pd2; \{}}}}; \{}}}} : @q3: Bk.Quan -> @p3: Bk.Quan -> @ep3: {Th.Quan.lams_as(p3, q3) == True{} : Bool} -> @pd2: TD.TypedD.data(ds, G, q3, A) -> TD.TypedD.data(ds, G, p3, A)}(q, p, ep, pd), iF(f2, pf), eu, {==}}

def keep_tup(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -u: Bk.Term, +q: Bk.Quan, +a: Bk.Term, -b: Bk.Term, +A: Bk.Term, +B: Bk.Term, ia: Keeps(ds, G, a, A), ib: Keeps(ds, G, b, Ev.Term.inst(B, a)), s: RS.FromTup<ds, q, a, b, u>) -> TD.TypedD<ds, G, u, Bk.Term.Sig{q, A, B}>:
  match s:
    case RS.FromTup.same{+a2, +b2, +pa, pb, eu}:
      TD.TypedD.tup{q, a2, b2, A, B, ia(a2, pa), TD.TypedD.conv{Ev.Term.inst(B, a), ib(b2, pb), TD.FitsD.conv{TD.ConvD.sym(ds, Ev.Term.inst(B, a2), Ev.Term.inst(B, a), inst_back(ds, B, a, a2, pa))}}, eu, {==}}

def keep_prj(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -u: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, -h: Bk.Term, +A: Bk.Term, +B: Bk.Term, +Q: Bk.Term, el: {Ev.Quan.live(q) == True{} : Bool}, ih: Keeps(ds, G, h, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Th.Term.at_pair(r, Q)}}), s: RS.FromPrj<ds, h, u>) -> TD.TypedD<ds, G, u, Bk.Term.All{q, Bk.Term.Sig{r, A, B}, Q}>:
  match s:
    case RS.FromPrj.same{+h2, ph, eu}:
      TD.TypedD.prj{q, r, h2, A, B, Q, el, ih(h2, ph), eu, {==}}

def keep_mat(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -u: Bk.Term, +q: Bk.Quan, +k: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, -h: Bk.Term, -m: Bk.Term, +Q: Bk.Term, el: {Ev.Quan.live(q) == True{} : Bool}, ek: {Th.Names.has(ks, k) == True{} : Bool}, ih: Keeps(ds, G, h, Ev.Term.inst(Q, Bk.Term.Lab{k})), im: Keeps(ds, G, m, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, k)}, Q}), s: RS.FromMat<ds, k, h, m, u>) -> TD.TypedD<ds, G, u, Bk.Term.All{q, Bk.Term.Enu{ks}, Q}>:
  match s:
    case RS.FromMat.same{+h2, +m2, ph, pm, eu}:
      TD.TypedD.mat{q, k, ks, h2, m2, Q, el, ek, ih(h2, ph), im(m2, pm), eu, {==}}

def keep_eql(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -u: Bk.Term, -a: Bk.Term, -b: Bk.Term, +A: Bk.Term, iA: Keeps(ds, G, A, Th.Term.T1()), ia: Keeps(ds, G, a, A), ib: Keeps(ds, G, b, A), s: RS.FromEql<ds, a, b, A, u>) -> TD.TypedD<ds, G, u, Th.Term.T2()>:
  match s:
    case RS.FromEql.same{+a2, +b2, +A2, pa, pb, +pA, eu}:
      TD.TypedD.eql{a2, b2, A2, iA(A2, pA), TD.TypedD.conv{A, ia(a2, pa), TD.FitsD.conv{RC.step_conv(ds, A, A2, pA)}}, TD.TypedD.conv{A, ib(b2, pb), TD.FitsD.conv{RC.step_conv(ds, A, A2, pA)}}, eu, {==}}

def keep_rwt(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -T: Bk.Term, +u: Bk.Term, +e: Bk.Term, +Q: Bk.Term, -f: Bk.Term, +a: Bk.Term, +b: Bk.Term, +A: Bk.Term, pe: TD.TypedD<ds, G, e, Bk.Term.Eql{a, b, A}>, pt: TD.FitsD<ds, Ev.Term.inst(Ev.Term.inst(Q, Th.Term.up(e)), b), T>, ie: Keeps(ds, G, e, Bk.Term.Eql{a, b, A}), iQ: Keeps(ds, Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}}, Q, Th.Term.T1()), iF: Keeps(ds, G, f, Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), a)), s: RS.FromRwt<ds, e, Q, f, u>) -> TD.TypedD<ds, G, u, T>:
  match s:
    case RS.FromRwt.same{+e2, +Q2, +f2, +qe, +qQ, qf, eu}:
      TD.TypedD.rwt{e2, Q2, f2, a, b, A, ie(e2, qe), iQ(Q2, qQ), TD.FitsD.trans{Ev.Term.inst(Ev.Term.inst(Q, Th.Term.up(e)), b), TD.FitsD.conv{RC.step_back(ds, Ev.Term.inst(Ev.Term.inst(Q, Th.Term.up(e)), b), Ev.Term.inst(Ev.Term.inst(Q2, Th.Term.up(e2)), b), step_inst(ds, Ev.Term.inst(Q, Th.Term.up(e)), Ev.Term.inst(Q2, Th.Term.up(e2)), b, b, step_inst(ds, Q, Q2, Th.Term.up(e), Th.Term.up(e2), qQ, MP.Step.of(ds, Th.Term.up(e), Th.Term.up(e2), MP.par_shift(ds, e, e2, MP.Step.par(ds, e, e2, qe), 1n, 0n))), step_refl(ds, b)))}, pt}, TD.TypedD.conv{Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), a), iF(f2, qf), TD.FitsD.conv{RC.step_conv(ds, Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), a), Ev.Term.inst(Ev.Term.inst(Q2, Bk.Term.Rfl{}), a), step_inst(ds, Ev.Term.inst(Q, Bk.Term.Rfl{}), Ev.Term.inst(Q2, Bk.Term.Rfl{}), a, a, step_inst(ds, Q, Q2, Bk.Term.Rfl{}, Bk.Term.Rfl{}, qQ, step_refl(ds, Bk.Term.Rfl{})), step_refl(ds, a)))}}, eu}
    case RS.FromRwt.cast{qf, +ee}:
      TD.TypedD.conv{Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), a), iF(u, qf), TD.FitsD.trans{Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), b), TD.FitsD.conv{conv_inst(ds, Ev.Term.inst(Q, Bk.Term.Rfl{}), a, b, rfl_sides.gen(ds, G, a, b, A, RG.gen(ds, G, Bk.Term.Rfl{}, Bk.Term.Eql{a, b, A}, (%ee : TD.TypedD<ds, G, _, Bk.Term.Eql{a, b, A}>; pe), Bk.Term.Eql{a, b, A}, {==})))}, (%ee : TD.FitsD<ds, Ev.Term.inst(Ev.Term.inst(Q, Th.Term.up(_)), b), T>; pt)}}

# Calls
# -----

# the type of a redex's result: B at the argument after its step, as B at the argument
def at_arg(+ds: List<&2, Bk.Def>, +B0: Bk.Term, +B: Bk.Term, +x: Bk.Term, +x2: Bk.Term, f: TD.FitsD<ds, B0, B>, p: MP.Step<ds, x, x2>) -> TD.FitsD<ds, Ev.Term.inst(B0, x2), Ev.Term.inst(B, x)>:
  TD.FitsD.trans{Ev.Term.inst(B, x2), TD.FitsD.subst(ds, B0, B, f, Con{x2, Nil{}}, 0n), TD.FitsD.conv{inst_back(ds, B, x, x2, p)}}

def beta.gen(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +q: Bk.Quan, -p0: Bk.Quan, +g: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +A: Bk.Term, +B: Bk.Term, px: TD.TypedD<ds, G, x2, A>, p: MP.Step<ds, x, x2>, y: RG.Typed<ds, G, Bk.Term.Lam{p0, g}, Bk.Term.All{q, A, B}>) -> TD.TypedD<ds, G, Ev.Term.inst(g, x2), Ev.Term.inst(B, x)>:
  match y:
    case RG.Typed{+U, h, fit}:
      match h:
        case RG.GenLam{+r, +A0, +B0, _, _, pg, eU}:
          {\{RF.AllFits: _ => pA => pB => TD.TypedD.conv{Ev.Term.inst(B0, x2), TO.typed_inst(ds, G, A0, x2, g, B0, pg, TD.TypedD.conv{A, px, pA}), at_arg(ds, B0, B, x, x2, pB, p)}; \{}} : @y2: RF.AllFits<ds, r, A0, B0, q, A, B> -> TD.TypedD<ds, G, Ev.Term.inst(g, x2), Ev.Term.inst(B, x)>}(RF.fits_all(ds, r, A0, B0, q, A, B, (%eU : TD.FitsD<ds, _, Bk.Term.All{q, A, B}>; fit)))

def hit.gen(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -u: Bk.Term, +k: List<&2, Word(8n)>, -m: Bk.Term, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, y: RG.Typed<ds, G, Bk.Term.Mat{k, u, m}, Bk.Term.All{q, A, B}>) -> TD.TypedD<ds, G, u, Ev.Term.inst(B, Bk.Term.Lab{k})>:
  match y:
    case RG.Typed{+U, h, fit}:
      match h:
        case RG.GenMat{+r, +ks, +B0, _, _, ph, _, eU}:
          {\{RF.AllFits: _ => _ => pB => TD.TypedD.conv{Ev.Term.inst(B0, Bk.Term.Lab{k}), ph, TD.FitsD.subst(ds, B0, B, pB, Con{Bk.Term.Lab{k}, Nil{}}, 0n)}; \{}} : @y2: RF.AllFits<ds, r, Bk.Term.Enu{ks}, B0, q, A, B> -> TD.TypedD<ds, G, u, Ev.Term.inst(B, Bk.Term.Lab{k})>}(RF.fits_all(ds, r, Bk.Term.Enu{ks}, B0, q, A, B, (%eU : TD.FitsD<ds, _, Bk.Term.All{q, A, B}>; fit)))

def miss.gen(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -h0: Bk.Term, +m: Bk.Term, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, ne: {Sd.Name.is_eq(j, k) == False{} : Bool}, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, px: TD.TypedD<ds, G, Bk.Term.Lab{j}, A>, y: RG.Typed<ds, G, Bk.Term.Mat{k, h0, m}, Bk.Term.All{q, A, B}>) -> TD.TypedD<ds, G, Bk.Term.App{q, m, Bk.Term.Lab{j}}, Ev.Term.inst(B, Bk.Term.Lab{j})>:
  match y:
    case RG.Typed{+U, h, fit}:
      match h:
        case RG.GenMat{+r, +ks, +B0, _, _, _, pm, eU}:
          {\{RF.AllFits: e => pA => pB => TD.TypedD.conv{Ev.Term.inst(B0, Bk.Term.Lab{j}), TD.TypedD.app{q, m, Bk.Term.Lab{j}, Bk.Term.Enu{Th.Names.erase(ks, k)}, B0, (%e : TD.TypedD<ds, G, m, Bk.Term.All{_, Bk.Term.Enu{Th.Names.erase(ks, k)}, B0}>; pm), TD.TypedD.lab{j, Th.Names.erase(ks, k), RF.has_erase(ks, j, k, ne, lab_in.gen(ds, G, j, ks, RG.gen(ds, G, Bk.Term.Lab{j}, Bk.Term.Enu{ks}, TD.TypedD.conv{A, px, pA}, Bk.Term.Enu{ks}, {==}))), {==}, {==}}, {==}, {==}}, TD.FitsD.subst(ds, B0, B, pB, Con{Bk.Term.Lab{j}, Nil{}}, 0n)}; \{}} : @y2: RF.AllFits<ds, r, Bk.Term.Enu{ks}, B0, q, A, B> -> TD.TypedD<ds, G, Bk.Term.App{q, m, Bk.Term.Lab{j}}, Ev.Term.inst(B, Bk.Term.Lab{j})>}(RF.fits_all(ds, r, Bk.Term.Enu{ks}, B0, q, A, B, (%eU : TD.FitsD<ds, _, Bk.Term.All{q, A, B}>; fit)))

# a pair at a pair type: its parts have the types of that pair type
type Parts<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -r: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -r0: Bk.Quan, -A0: Bk.Term, -B0: Bk.Term> is Data:
  Parts{e: {r == r0 : Bk.Quan}, pa: TD.TypedD<ds, G, a, A0>, pb: TD.TypedD<ds, G, b, Ev.Term.inst(B0, a)>}

def parts.gen(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +r: Bk.Quan, +a: Bk.Term, -b: Bk.Term, +r0: Bk.Quan, +A0: Bk.Term, +B0: Bk.Term, y: RG.Typed<ds, G, Bk.Term.Tup{r, a, b}, Bk.Term.Sig{r0, A0, B0}>) -> Parts<ds, G, r, a, b, r0, A0, B0>:
  match y:
    case RG.Typed{+U, h, fit}:
      match h:
        case RG.GenTup{+A1, +B1, pa, pb, +eU}:
          {\{RC.SameSig: e => cA => cB => Parts{e, TD.TypedD.conv{A1, pa, TD.FitsD.conv{cA}}, TD.TypedD.conv{Ev.Term.inst(B1, a), pb, TD.FitsD.conv{TD.ConvD.subst(ds, B1, B0, cB, Con{a, Nil{}}, 0n)}}}; \{}} : @s2: RC.SameSig<ds, r, A1, B1, r0, A0, B0> -> Parts<ds, G, r, a, b, r0, A0, B0>}(RC.same_sig(ds, r, A1, B1, r0, A0, B0, TD.ConvD.sym(ds, Bk.Term.Sig{r0, A0, B0}, Bk.Term.Sig{r, A1, B1}, RF.fits_same(ds, U, Bk.Term.Sig{r0, A0, B0}, fit, Bk.Term.Sig{r, A1, B1}, eU, Bk.Term.Sig{r, A1, B1}, 2n, TD.ConvD.refl(ds, Bk.Term.Sig{r, A1, B1}), {==}, {==}))))

def parts(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +r: Bk.Quan, +a: Bk.Term, -b: Bk.Term, +r0: Bk.Quan, +A0: Bk.Term, +B0: Bk.Term, p: TD.TypedD<ds, G, Bk.Term.Tup{r, a, b}, Bk.Term.Sig{r0, A0, B0}>) -> Parts<ds, G, r, a, b, r0, A0, B0>:
  parts.gen(ds, G, r, a, b, r0, A0, B0, RG.gen(ds, G, Bk.Term.Tup{r, a, b}, Bk.Term.Sig{r0, A0, B0}, p, Bk.Term.Sig{r0, A0, B0}, {==}))

def split.gen(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +h: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +x: Bk.Term, +A: Bk.Term, +B: Bk.Term, px: TD.TypedD<ds, G, Bk.Term.Tup{r, a, b}, A>, p: MP.Step<ds, x, Bk.Term.Tup{r, a, b}>, y: RG.Typed<ds, G, Bk.Term.Prj{h}, Bk.Term.All{q, A, B}>) -> TD.TypedD<ds, G, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b}, Ev.Term.inst(B, x)>:
  match y:
    case RG.Typed{+U, g, fit}:
      match g:
        case RG.GenPrj{+p0, +r0, +A0, +B0, +Q0, _, ph, eU}:
          {\{RF.AllFits: e => pA => pB => TD.TypedD.conv{Ev.Term.inst(Q0, Bk.Term.Tup{r, a, b}), {\{Parts: +e2 => pa => pb => (%Equal.sym(Bk.Quan, r, r0, e2) : TD.TypedD<ds, G, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(_, q), h, a}, b}, Ev.Term.inst(Q0, Bk.Term.Tup{_, a, b})>; %TO.split_inst(r0, Q0, a, b) : TD.TypedD<ds, G, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r0, q), h, a}, b}, _>; TD.TypedD.app{q, Bk.Term.App{Ev.Quan.fld(r0, q), h, a}, b, Ev.Term.inst(B0, a), Ev.Term.subst(Th.Term.at_pair(r0, Q0), [a], 1n), TD.TypedD.app{Ev.Quan.fld(r0, q), h, a, A0, Bk.Term.All{q, B0, Th.Term.at_pair(r0, Q0)}, (%e : TD.TypedD<ds, G, h, Bk.Term.All{Ev.Quan.fld(r0, _), A0, Bk.Term.All{_, B0, Th.Term.at_pair(r0, Q0)}}>; ph), pa, {==}, {==}}, pb, {==}, {==}}); \{}} : @y2: Parts<ds, G, r, a, b, r0, A0, B0> -> TD.TypedD<ds, G, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b}, Ev.Term.inst(Q0, Bk.Term.Tup{r, a, b})>}(parts(ds, G, r, a, b, r0, A0, B0, TD.TypedD.conv{A, px, pA})), at_arg(ds, Q0, B, x, Bk.Term.Tup{r, a, b}, pB, p)}; \{}} : @y3: RF.AllFits<ds, p0, Bk.Term.Sig{r0, A0, B0}, Q0, q, A, B> -> TD.TypedD<ds, G, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b}, Ev.Term.inst(B, x)>}(RF.fits_all(ds, p0, Bk.Term.Sig{r0, A0, B0}, Q0, q, A, B, (%eU : TD.FitsD<ds, _, Bk.Term.All{q, A, B}>; fit)))

def keep_app(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +u: Bk.Term, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +A: Bk.Term, +B: Bk.Term, px: TD.TypedD<ds, G, x, A>, iF: Keeps(ds, G, f, Bk.Term.All{q, A, B}), ix: Keeps(ds, G, x, A), s: RS.FromApp<ds, q, f, x, u>) -> TD.TypedD<ds, G, u, Ev.Term.inst(B, x)>:
  match s:
    case RS.FromApp.same{+f2, +x2, qf, +qx, eu}:
      TD.TypedD.conv{Ev.Term.inst(B, x2), TD.TypedD.app{q, f2, x2, A, B, iF(f2, qf), ix(x2, qx), eu, {==}}, TD.FitsD.conv{inst_back(ds, B, x, x2, qx)}}
    case RS.FromApp.beta{+p, +g, +g2, +x2, pg, +qx, ef, eu}:
      %Equal.sym(Bk.Term, u, Ev.Term.inst(g2, x2), eu) : TD.TypedD<ds, G, _, Ev.Term.inst(B, x)>
      beta.gen(ds, G, q, p, g2, x, x2, A, B, ix(x2, qx), qx, RG.gen(ds, G, Bk.Term.Lam{p, g2}, Bk.Term.All{q, A, B}, iF(Bk.Term.Lam{p, g2}, MP.Step.lam{p, p, g, g2, pg, {\{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: {==}; \{Bk.Quan.Q2: {==}; \{}}}} : @q2: Bk.Quan -> {Th.Quan.lams_as(q2, q2) == True{} : Bool}}(p), ef, {==}}), Bk.Term.All{q, A, B}, {==}))
    case RS.FromApp.split{+r, +h, +h2, +a, +a2, +b, +b2, ph, +pa, +pb, ef, +ex, eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2}, eu) : TD.TypedD<ds, G, _, Ev.Term.inst(B, x)>
      split.gen(ds, G, h2, q, r, a2, b2, x, A, B, ix(Bk.Term.Tup{r, a2, b2}, MP.Step.tup{r, a, a2, b, b2, pa, pb, ex, {==}}), MP.Step.tup{r, a, a2, b, b2, pa, pb, ex, {==}}, RG.gen(ds, G, Bk.Term.Prj{h2}, Bk.Term.All{q, A, B}, iF(Bk.Term.Prj{h2}, MP.Step.prj{h, h2, ph, ef, {==}}), Bk.Term.All{q, A, B}, {==}))
    case RS.FromApp.hit{+k, +h, +m, ph, ef, ex}:
      %Equal.sym(Bk.Term, x, Bk.Term.Lab{k}, ex) : TD.TypedD<ds, G, u, Ev.Term.inst(B, _)>
      hit.gen(ds, G, u, k, m, q, A, B, RG.gen(ds, G, Bk.Term.Mat{k, u, m}, Bk.Term.All{q, A, B}, iF(Bk.Term.Mat{k, u, m}, MP.Step.mat{k, h, u, m, m, ph, step_refl(ds, m), ef, {==}}), Bk.Term.All{q, A, B}, {==}))
    case RS.FromApp.miss{+j, +k, +h, +m, +m2, pm, ne, ef, +ex, eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, m2, Bk.Term.Lab{j}}, eu) : TD.TypedD<ds, G, _, Ev.Term.inst(B, x)>
      %Equal.sym(Bk.Term, x, Bk.Term.Lab{j}, ex) : TD.TypedD<ds, G, Bk.Term.App{q, m2, Bk.Term.Lab{j}}, Ev.Term.inst(B, _)>
      miss.gen(ds, G, h, m2, j, k, ne, q, A, B, (%ex : TD.TypedD<ds, G, _, A>; px), RG.gen(ds, G, Bk.Term.Mat{k, h, m2}, Bk.Term.All{q, A, B}, iF(Bk.Term.Mat{k, h, m2}, MP.Step.mat{k, h, h, m, m2, step_refl(ds, h), pm, ef, {==}}), Bk.Term.All{q, A, B}, {==}))

# The induction
# -------------

def keep(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, T>, +T1: Bk.Term, +t1: {T == T1 : Bk.Term}, +u: Bk.Term, s: MP.Step<ds, t, u>) -> TD.TypedD<ds, G, u, T1>:
  match p:
    case TD.TypedD.var{+i, +A, +eg, +et, +eT}:
      {\{RS.FromVar.same: eu => TD.TypedD.var{i, A, eg, eu, Equal.trans(Bk.Term, T1, T, Ev.Term.shift(A, 1n+i, 0n), Equal.sym(Bk.Term, T, T1, t1), eT)}; \{}} : @s3: RS.FromVar<ds, i, u> -> TD.TypedD<ds, G, u, T1>}(RS.from(ds, Bk.Term.Var{i}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.ref{+k, +n, +D, +v, +o, +eg, +ec, +et, +eT}:
      %t1 : TD.TypedD<ds, G, u, _>
      %Equal.sym(Bk.Term, T, D, eT) : TD.TypedD<ds, G, u, _>
      keep_ref(ds, book, G, u, k, n, D, v, o, eg, ec, RS.from(ds, Bk.Term.Ref{k}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.ann{+x, +pT, +px, +et}:
      keep_ann(ds, G, u, x, T1, (u2 => s2 => keep(ds, book, G, T, Th.Term.T1(), pT, Th.Term.T1(), {==}, u2, (%Equal.sym(Bk.Term, T, T1, t1) : MP.Step<ds, _, u2>; s2))), (u2 => s2 => keep(ds, book, G, x, T, px, T1, t1, u2, s2)), RS.from(ds, Bk.Term.Ann{x, T1}, u, (%t1 : MP.Step<ds, Bk.Term.Ann{x, _}, u>; %et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.lett{+q, +v, +V, +f, +pv, +pd, +pf, +et}:
      keep_let(ds, G, T1, u, q, v, V, f, pd, (u2 => s2 => keep(ds, book, G, v, V, pv, V, {==}, u2, s2)), (u2 => s2 => keep(ds, book, G, Ev.Term.inst(f, v), T, pf, T1, t1, u2, s2)), RS.from(ds, Bk.Term.Let{q, v, f}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.typ{+g, +pg, +et, +eT}:
      %t1 : TD.TypedD<ds, G, u, _>
      %Equal.sym(Bk.Term, T, Th.Term.T1(), eT) : TD.TypedD<ds, G, u, _>
      keep_typ(ds, G, u, g, (u2 => s2 => keep(ds, book, G, g, Bk.Term.Enu{Th.Names.quans()}, pg, Bk.Term.Enu{Th.Names.quans()}, {==}, u2, s2)), RS.from(ds, Bk.Term.Typ{g}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.min{+a, +b, +pa, +pb, +et, +eT}:
      %t1 : TD.TypedD<ds, G, u, _>
      %Equal.sym(Bk.Term, T, Bk.Term.Enu{Th.Names.quans()}, eT) : TD.TypedD<ds, G, u, _>
      keep_min(ds, G, u, a, b, (u2 => s2 => keep(ds, book, G, a, Bk.Term.Enu{Th.Names.quans()}, pa, Bk.Term.Enu{Th.Names.quans()}, {==}, u2, s2)), (u2 => s2 => keep(ds, book, G, b, Bk.Term.Enu{Th.Names.quans()}, pb, Bk.Term.Enu{Th.Names.quans()}, {==}, u2, s2)), RS.from(ds, Bk.Term.Min{a, b}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.all{+q, +A, +B, +pA, +pB, +et, +eT}:
      %t1 : TD.TypedD<ds, G, u, _>
      %Equal.sym(Bk.Term, T, Th.Term.T1(), eT) : TD.TypedD<ds, G, u, _>
      keep_all(ds, G, u, q, A, B, (u2 => s2 => keep(ds, book, G, A, Th.Term.kindof(q, Th.Term.T1()), pA, Th.Term.kindof(q, Th.Term.T1()), {==}, u2, s2)), (u2 => s2 => keep(ds, book, Con{A, G}, B, Th.Term.T1(), pB, Th.Term.T1(), {==}, u2, s2)), RS.from(ds, Bk.Term.All{q, A, B}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.lam{+q, +r, +A, +B, +f, +el, +pd, +pf, +et, +eT}:
      %t1 : TD.TypedD<ds, G, u, _>
      %Equal.sym(Bk.Term, T, Bk.Term.All{r, A, B}, eT) : TD.TypedD<ds, G, u, _>
      keep_lam(ds, G, u, q, r, A, B, f, el, pd, (u2 => s2 => keep(ds, book, Con{A, G}, f, B, pf, B, {==}, u2, s2)), RS.from(ds, Bk.Term.Lam{q, f}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.app{+q, +f, +x, +A, +B, +pf, +px, +et, +eT}:
      %t1 : TD.TypedD<ds, G, u, _>
      %Equal.sym(Bk.Term, T, Ev.Term.inst(B, x), eT) : TD.TypedD<ds, G, u, _>
      keep_app(ds, G, u, q, f, x, A, B, px, (u2 => s2 => keep(ds, book, G, f, Bk.Term.All{q, A, B}, pf, Bk.Term.All{q, A, B}, {==}, u2, s2)), (u2 => s2 => keep(ds, book, G, x, A, px, A, {==}, u2, s2)), RS.from(ds, Bk.Term.App{q, f, x}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.sig{+q, +A, +B, +g, +pA, +pB, +et, +eT}:
      %t1 : TD.TypedD<ds, G, u, _>
      %Equal.sym(Bk.Term, T, Bk.Term.Typ{g}, eT) : TD.TypedD<ds, G, u, _>
      keep_sig(ds, G, u, q, A, B, g, (u2 => s2 => keep(ds, book, G, A, Th.Term.kindof(q, Bk.Term.Typ{g}), pA, Th.Term.kindof(q, Bk.Term.Typ{g}), {==}, u2, s2)), (u2 => s2 => keep(ds, book, Con{A, G}, B, Bk.Term.Typ{Th.Term.up(g)}, pB, Bk.Term.Typ{Th.Term.up(g)}, {==}, u2, s2)), RS.from(ds, Bk.Term.Sig{q, A, B}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.tup{+q, +a, +b, +A, +B, +pa, +pb, +et, +eT}:
      %t1 : TD.TypedD<ds, G, u, _>
      %Equal.sym(Bk.Term, T, Bk.Term.Sig{q, A, B}, eT) : TD.TypedD<ds, G, u, _>
      keep_tup(ds, G, u, q, a, b, A, B, (u2 => s2 => keep(ds, book, G, a, A, pa, A, {==}, u2, s2)), (u2 => s2 => keep(ds, book, G, b, Ev.Term.inst(B, a), pb, Ev.Term.inst(B, a), {==}, u2, s2)), RS.from(ds, Bk.Term.Tup{q, a, b}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.prj{+q, +r, +h, +A, +B, +Q, +el, +ph, +et, +eT}:
      %t1 : TD.TypedD<ds, G, u, _>
      %Equal.sym(Bk.Term, T, Bk.Term.All{q, Bk.Term.Sig{r, A, B}, Q}, eT) : TD.TypedD<ds, G, u, _>
      keep_prj(ds, G, u, q, r, h, A, B, Q, el, (u2 => s2 => keep(ds, book, G, h, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Th.Term.at_pair(r, Q)}}, ph, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Th.Term.at_pair(r, Q)}}, {==}, u2, s2)), RS.from(ds, Bk.Term.Prj{h}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.enu{+ks, +et, +eT}:
      %t1 : TD.TypedD<ds, G, u, _>
      %Equal.sym(Bk.Term, T, Th.Term.T2(), eT) : TD.TypedD<ds, G, u, _>
      {\{RS.FromEnu.same: eu2 => TD.TypedD.enu{ks, eu2, {==}}; \{}} : @s4: RS.FromEnu<ds, ks, u> -> TD.TypedD<ds, G, u, Th.Term.T2()>}(RS.from(ds, Bk.Term.Enu{ks}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.lab{+k, +ks, +ek, +et, +eT}:
      %t1 : TD.TypedD<ds, G, u, _>
      %Equal.sym(Bk.Term, T, Bk.Term.Enu{ks}, eT) : TD.TypedD<ds, G, u, _>
      {\{RS.FromLab.same: eu3 => TD.TypedD.lab{k, ks, ek, eu3, {==}}; \{}} : @s5: RS.FromLab<ds, k, u> -> TD.TypedD<ds, G, u, Bk.Term.Enu{ks}>}(RS.from(ds, Bk.Term.Lab{k}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.mat{+q, +k, +ks, +h, +m, +Q, +el, +ek, +ph, +pm, +et, +eT}:
      %t1 : TD.TypedD<ds, G, u, _>
      %Equal.sym(Bk.Term, T, Bk.Term.All{q, Bk.Term.Enu{ks}, Q}, eT) : TD.TypedD<ds, G, u, _>
      keep_mat(ds, G, u, q, k, ks, h, m, Q, el, ek, (u2 => s2 => keep(ds, book, G, h, Ev.Term.inst(Q, Bk.Term.Lab{k}), ph, Ev.Term.inst(Q, Bk.Term.Lab{k}), {==}, u2, s2)), (u2 => s2 => keep(ds, book, G, m, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, k)}, Q}, pm, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, k)}, Q}, {==}, u2, s2)), RS.from(ds, Bk.Term.Mat{k, h, m}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.efq{+q, +Q, +el, +et, +eT}:
      %t1 : TD.TypedD<ds, G, u, _>
      %Equal.sym(Bk.Term, T, Bk.Term.All{q, Bk.Term.Enu{Nil{}}, Q}, eT) : TD.TypedD<ds, G, u, _>
      {\{RS.FromEfq.same: eu4 => TD.TypedD.efq{q, Q, el, eu4, {==}}; \{}} : @s6: RS.FromEfq<ds, u> -> TD.TypedD<ds, G, u, Bk.Term.All{q, Bk.Term.Enu{Nil{}}, Q}>}(RS.from(ds, Bk.Term.Efq{}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.eql{+a, +b, +A, +pA, +pa, +pb, +et, +eT}:
      %t1 : TD.TypedD<ds, G, u, _>
      %Equal.sym(Bk.Term, T, Th.Term.T2(), eT) : TD.TypedD<ds, G, u, _>
      keep_eql(ds, G, u, a, b, A, (u2 => s2 => keep(ds, book, G, A, Th.Term.T1(), pA, Th.Term.T1(), {==}, u2, s2)), (u2 => s2 => keep(ds, book, G, a, A, pa, A, {==}, u2, s2)), (u2 => s2 => keep(ds, book, G, b, A, pb, A, {==}, u2, s2)), RS.from(ds, Bk.Term.Eql{a, b, A}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.rfl{+a, +b, +A, +c, +et, +eT}:
      %t1 : TD.TypedD<ds, G, u, _>
      %Equal.sym(Bk.Term, T, Bk.Term.Eql{a, b, A}, eT) : TD.TypedD<ds, G, u, _>
      {\{RS.FromRfl.same: eu5 => TD.TypedD.rfl{a, b, A, c, eu5, {==}}; \{}} : @s7: RS.FromRfl<ds, u> -> TD.TypedD<ds, G, u, Bk.Term.Eql{a, b, A}>}(RS.from(ds, Bk.Term.Rfl{}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.rwt{+e, +Q, +f, +a, +b, +A, +pe, +pQ, +pt, +pf, +et}:
      keep_rwt(ds, G, T1, u, e, Q, f, a, b, A, pe, (%t1 : TD.FitsD<ds, Ev.Term.inst(Ev.Term.inst(Q, Th.Term.up(e)), b), _>; pt), (u2 => s2 => keep(ds, book, G, e, Bk.Term.Eql{a, b, A}, pe, Bk.Term.Eql{a, b, A}, {==}, u2, s2)), (u2 => s2 => keep(ds, book, Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}}, Q, Th.Term.T1(), pQ, Th.Term.T1(), {==}, u2, s2)), (u2 => s2 => keep(ds, book, G, f, Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), a), pf, Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), a), {==}, u2, s2)), RS.from(ds, Bk.Term.Rwt{e, Q, f}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.conv{+U, +q, +c}:
      TD.TypedD.conv{U, keep(ds, book, G, t, U, q, U, {==}, u, s), (%t1 : TD.FitsD<ds, U, _>; c)}

# (Lean: Claim.sr)
def keeps_type() -> Cl.Claim.keeps_type():
  ds => book => G => t => u => T0 => typed => p => (+T = T0; keep(ds, book, G, t, T, typed, T, {==}, u, MP.Step.of(ds, t, u, p)))
