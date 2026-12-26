import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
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

def step_up(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, p: MP.Step<ds, t, u>) -> MP.Step<ds, Th.Term.up(t), Th.Term.up(u)>:
  MP.Step.of(ds, Th.Term.up(t), Th.Term.up(u), MP.par_shift(ds, t, u, MP.Step.par(ds, t, u, p), 1n, 0n))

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

def Def.is(m: Maybe<Bk.Def>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def looked.if(b: Bool, -ds: List<&2, Bk.Def>, +n0: List<&2, Word(8n)>, +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, -r: Maybe<Bk.Def>, +d: Bk.Def, pT: TD.TypedD<ds, Nil{}, T0, Th.Term.T1()>, pv: TD.TypedD<ds, Nil{}, v0, T0>, e: {Ev.Book.get.if(b, Bk.Def{n0, T0, v0, o0}, r) == Some{d} : Maybe<Bk.Def>}, rec: {r == Some{d} : Maybe<Bk.Def>} -> Both<ds, Def.type(d), Def.body(d)>) -> Both<ds, Def.type(d), Def.body(d)>:
  match b:
    case True{}:
      %Equal.cong(Maybe<Bk.Def>, Bk.Def, m => Def.or(m, d), Some{Bk.Def{n0, T0, v0, o0}}, Some{d}, e) : Both<ds, Def.type(_), Def.body(_)>
      Both{pT, pv}
    case False{}:
      rec(e)

def looked(-ds: List<&2, Bk.Def>, rest: List<&2, Bk.Def>, book: Cl.Defs.Typed(ds, rest), +k: List<&2, Word(8n)>, +d: Bk.Def, e: {Ev.Book.get(rest, k) == Some{d} : Maybe<Bk.Def>}) -> Both<ds, Def.type(d), Def.body(d)>:
  match rest:
    case Nil{}:
      K.ff(Both<ds, Def.type(d), Def.body(d)>, Equal.cong(Maybe<Bk.Def>, Bool, m => Def.is(m), None{}, Some{d}, e))
    case Con{Bk.Def{+n, +T, +v, +o}, +tail}:
      match book:
        case (pT, more):
          match more:
            case (pv, others):
              looked.if(Sd.Name.is_eq(n, k), ds, n, T, v, o, Ev.Book.get(tail, k), d, pT, pv, e, i => looked(ds, tail, others, k, d, i))

# the type of a def's body, where the name k has two readings
def body_typed(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +D: Bk.Term, +u: Bk.Term, -n: List<&2, Word(8n)>, -v: Bk.Term, -o: Bool, -n2: List<&2, Word(8n)>, -D2: Bk.Term, -o2: Bool, -r: Maybe<Bk.Def>, eg: {r == Some{Bk.Def{n, D, v, o}} : Maybe<Bk.Def>}, eg2: {r == Some{Bk.Def{n2, D2, u, o2}} : Maybe<Bk.Def>}, b: Both<ds, D2, u>) -> TD.TypedD<ds, G, u, D>:
  match b:
    case Both{pT, pv}:
      TO.typed_closed(ds, G, u, D, (%Equal.cong(Maybe<Bk.Def>, Bk.Term, m => Def.type(Def.or(m, Bk.Def{Nil{}, D, u, False{}})), Some{Bk.Def{n2, D2, u, o2}}, Some{Bk.Def{n, D, v, o}}, Equal.trans(Maybe<Bk.Def>, Some{Bk.Def{n2, D2, u, o2}}, r, Some{Bk.Def{n, D, v, o}}, Equal.sym(Maybe<Bk.Def>, r, Some{Bk.Def{n2, D2, u, o2}}, eg2), eg)) : TD.TypedD<ds, Nil{}, u, _>; pv))

# Quantities
# ----------

def lam_live(r: Bk.Quan, q: Bk.Quan, p: Bk.Quan, el: {Ev.Quan.lives_as(r, q) == True{} : Bool}, ep: {Th.Quan.lams_as(p, q) == True{} : Bool}) -> {Ev.Quan.lives_as(r, p) == True{} : Bool}:
  match r q p:
    case Bk.Quan.Q0{} Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.ff({Ev.Quan.lives_as(Bk.Quan.Q0{}, Bk.Quan.Q1{}) == True{} : Bool}, ep)
    case Bk.Quan.Q0{} Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.ff({Ev.Quan.lives_as(Bk.Quan.Q0{}, Bk.Quan.Q2{}) == True{} : Bool}, ep)
    case Bk.Quan.Q0{} Bk.Quan.Q1{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{} Bk.Quan.Q1{}:
      K.ff({Ev.Quan.lives_as(Bk.Quan.Q0{}, Bk.Quan.Q1{}) == True{} : Bool}, el)
    case Bk.Quan.Q0{} Bk.Quan.Q1{} Bk.Quan.Q2{}:
      K.ff({Ev.Quan.lives_as(Bk.Quan.Q0{}, Bk.Quan.Q2{}) == True{} : Bool}, el)
    case Bk.Quan.Q0{} Bk.Quan.Q2{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K.ff({Ev.Quan.lives_as(Bk.Quan.Q0{}, Bk.Quan.Q1{}) == True{} : Bool}, el)
    case Bk.Quan.Q0{} Bk.Quan.Q2{} Bk.Quan.Q2{}:
      K.ff({Ev.Quan.lives_as(Bk.Quan.Q0{}, Bk.Quan.Q2{}) == True{} : Bool}, el)
    case Bk.Quan.Q1{} Bk.Quan.Q0{} Bk.Quan.Q0{}:
      K.ff({Ev.Quan.lives_as(Bk.Quan.Q1{}, Bk.Quan.Q0{}) == True{} : Bool}, el)
    case Bk.Quan.Q1{} Bk.Quan.Q0{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.ff({Ev.Quan.lives_as(Bk.Quan.Q1{}, Bk.Quan.Q0{}) == True{} : Bool}, ep)
    case Bk.Quan.Q1{} Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.ff({Ev.Quan.lives_as(Bk.Quan.Q1{}, Bk.Quan.Q0{}) == True{} : Bool}, ep)
    case Bk.Quan.Q1{} Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{} Bk.Quan.Q0{}:
      K.ff({Ev.Quan.lives_as(Bk.Quan.Q2{}, Bk.Quan.Q0{}) == True{} : Bool}, el)
    case Bk.Quan.Q2{} Bk.Quan.Q0{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.ff({Ev.Quan.lives_as(Bk.Quan.Q2{}, Bk.Quan.Q0{}) == True{} : Bool}, ep)
    case Bk.Quan.Q2{} Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.ff({Ev.Quan.lives_as(Bk.Quan.Q2{}, Bk.Quan.Q0{}) == True{} : Bool}, ep)
    case Bk.Quan.Q2{} Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def lam_data(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -A: Bk.Term, q: Bk.Quan, p: Bk.Quan, ep: {Th.Quan.lams_as(p, q) == True{} : Bool}, pd: TD.TypedD.data(ds, G, q, A)) -> TD.TypedD.data(ds, G, p, A):
  match q p:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      Unit{}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      Unit{}
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.ff(TD.TypedD.data(ds, G, Bk.Quan.Q2{}, A), ep)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      Unit{}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      Unit{}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      K.ff(TD.TypedD.data(ds, G, Bk.Quan.Q2{}, A), ep)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      Unit{}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      Unit{}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      pd

def lams_refl(q: Bk.Quan) -> {Th.Quan.lams_as(q, q) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def quan_typed(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, q: Bk.Quan) -> TD.TypedD<ds, G, Th.Term.quan(q), Bk.Term.Enu{Th.Names.quans()}>:
  match q:
    case Bk.Quan.Q0{}:
      TD.TypedD.lab{Ev.Quan.name(Bk.Quan.Q0{}), Th.Names.quans(), {==}, {==}, {==}}
    case Bk.Quan.Q1{}:
      TD.TypedD.lab{Ev.Quan.name(Bk.Quan.Q1{}), Th.Names.quans(), {==}, {==}, {==}}
    case Bk.Quan.Q2{}:
      TD.TypedD.lab{Ev.Quan.name(Bk.Quan.Q2{}), Th.Names.quans(), {==}, {==}, {==}}

# Equations
# ---------

def rfl_sides.same(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, -A: Bk.Term, +a0: Bk.Term, +b0: Bk.Term, -A0: Bk.Term, c: TD.ConvD<ds, a0, b0>, s: RC.SameEql<ds, a, b, A, a0, b0, A0>) -> TD.ConvD<ds, a, b>:
  match s:
    case RC.SameEql{ca, cb, cT}:
      RC.conv(ds, a, a0, b, ca, RC.conv(ds, a0, b0, b, c, TD.ConvD.sym(ds, b, b0, cb)))

def rfl_sides.gen(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, +A: Bk.Term, g: RG.Typed<ds, G, Bk.Term.Rfl{}, Bk.Term.Eql{a, b, A}>) -> TD.ConvD<ds, a, b>:
  match g:
    case RG.Typed{+U, h, fit}:
      match h:
        case RG.GenRfl{+a0, +b0, +A0, c, +eU}:
          rfl_sides.same(ds, a, b, A, a0, b0, A0, c, RC.same_eql(ds, a, b, A, a0, b0, A0, RF.fits_same(ds, U, Bk.Term.Eql{a, b, A}, fit, Bk.Term.Eql{a0, b0, A0}, eU, Bk.Term.Eql{a0, b0, A0}, 4n, TD.ConvD.refl(ds, Bk.Term.Eql{a0, b0, A0}), {==}, {==})))

# {==} at an equation has sides that convert (Lean: rfl_conv)
def rfl_sides(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, +A: Bk.Term, p: TD.TypedD<ds, G, Bk.Term.Rfl{}, Bk.Term.Eql{a, b, A}>) -> TD.ConvD<ds, a, b>:
  rfl_sides.gen(ds, G, a, b, A, RG.gen(ds, G, Bk.Term.Rfl{}, Bk.Term.Eql{a, b, A}, p, Bk.Term.Eql{a, b, A}, {==}))

# Labels
# ------

def lab_in.gen(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +k: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, g: RG.Typed<ds, G, Bk.Term.Lab{k}, Bk.Term.Enu{ks}>) -> {Th.Names.has(ks, k) == True{} : Bool}:
  match g:
    case RG.Typed{+U, h, fit}:
      match h:
        case RG.GenLab{+js, ek, eU}:
          RF.has_within(js, ks, k, RF.fits_enu(ds, js, ks, (%eU : TD.FitsD<ds, _, Bk.Term.Enu{ks}>; fit)), ek)

# (Lean: lab_in)
def lab_in(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +k: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, p: TD.TypedD<ds, G, Bk.Term.Lab{k}, Bk.Term.Enu{ks}>) -> {Th.Names.has(ks, k) == True{} : Bool}:
  lab_in.gen(ds, G, k, ks, RG.gen(ds, G, Bk.Term.Lab{k}, Bk.Term.Enu{ks}, p, Bk.Term.Enu{ks}, {==}))

# The cases
# ---------

# what the induction gives for t: each step keeps the type T
def Keeps(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term) -> Type:
  @+u: Bk.Term -> MP.Step<ds, t, u> -> TD.TypedD<ds, G, u, T>

def keep_var(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -T: Bk.Term, -u: Bk.Term, +i: Nat, +A: Bk.Term, eg: {Th.Ctx.get(G, i) == Some{A} : Maybe<Bk.Term>}, eT: {T == Ev.Term.shift(A, 1n+i, 0n) : Bk.Term}, s: RS.FromVar<ds, i, u>) -> TD.TypedD<ds, G, u, T>:
  match s:
    case RS.FromVar.same{eu}:
      TD.TypedD.var{i, A, eg, eu, eT}

def keep_ref(+ds: List<&2, Bk.Def>, book: Cl.Defs.Typed(ds, ds), -G: List<&2, Bk.Term>, +u: Bk.Term, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +D: Bk.Term, +v: Bk.Term, +o: Bool, +eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, D, v, o}} : Maybe<Bk.Def>}, ec: {Th.Term.is_closed(D, 0n) == True{} : Bool}, s: RS.FromRef<ds, k, u>) -> TD.TypedD<ds, G, u, D>:
  match s:
    case RS.FromRef.same{eu}:
      TD.TypedD.ref{k, n, D, v, o, eg, ec, eu, {==}}
    case RS.FromRef.delta{+n2, +D2, +o2, +eg2, ec2}:
      body_typed(ds, G, D, u, n, v, o, n2, D2, o2, Ev.Book.get(ds, k), eg, eg2, looked(ds, ds, book, k, Bk.Def{n2, D2, u, o2}, eg2))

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

def keep_meet(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, pa: TD.TypedD<ds, G, a, Bk.Term.Enu{Th.Names.quans()}>, pb: TD.TypedD<ds, G, b, Bk.Term.Enu{Th.Names.quans()}>, v: MP.QV<a, b>) -> TD.TypedD<ds, G, Th.Term.qmin(a, b), Bk.Term.Enu{Th.Names.quans()}>:
  match v:
    case MP.QV.l2{ea}:
      %ea : TD.TypedD<ds, G, Th.Term.qmin(_, b), Bk.Term.Enu{Th.Names.quans()}>
      pb
    case MP.QV.r2{eb}:
      %eb : TD.TypedD<ds, G, Th.Term.qmin(a, _), Bk.Term.Enu{Th.Names.quans()}>
      %MP.qmin_r2(a) : TD.TypedD<ds, G, _, Bk.Term.Enu{Th.Names.quans()}>
      pa
    case MP.QV.l0{ea}:
      %ea : TD.TypedD<ds, G, Th.Term.qmin(_, b), Bk.Term.Enu{Th.Names.quans()}>
      %MP.qmin_l0(b) : TD.TypedD<ds, G, _, Bk.Term.Enu{Th.Names.quans()}>
      quan_typed(ds, G, Bk.Quan.Q0{})
    case MP.QV.r0{eb}:
      %eb : TD.TypedD<ds, G, Th.Term.qmin(a, _), Bk.Term.Enu{Th.Names.quans()}>
      %MP.qmin_r0(a) : TD.TypedD<ds, G, _, Bk.Term.Enu{Th.Names.quans()}>
      quan_typed(ds, G, Bk.Quan.Q0{})
    case MP.QV.b1{ea, eb}:
      %ea : TD.TypedD<ds, G, Th.Term.qmin(_, b), Bk.Term.Enu{Th.Names.quans()}>
      %eb : TD.TypedD<ds, G, Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), _), Bk.Term.Enu{Th.Names.quans()}>
      quan_typed(ds, G, Bk.Quan.Q1{})
    case MP.QV.min{e}:
      %e : TD.TypedD<ds, G, _, Bk.Term.Enu{Th.Names.quans()}>
      TD.TypedD.min{a, b, pa, pb, {==}, {==}}

def keep_min(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -u: Bk.Term, -a: Bk.Term, -b: Bk.Term, ia: Keeps(ds, G, a, Bk.Term.Enu{Th.Names.quans()}), ib: Keeps(ds, G, b, Bk.Term.Enu{Th.Names.quans()}), s: RS.FromMin<ds, a, b, u>) -> TD.TypedD<ds, G, u, Bk.Term.Enu{Th.Names.quans()}>:
  match s:
    case RS.FromMin.same{+a2, +b2, pa, pb, eu}:
      TD.TypedD.min{a2, b2, ia(a2, pa), ib(b2, pb), eu, {==}}
    case RS.FromMin.meet{+a2, +b2, pa, pb, eu}:
      %Equal.sym(Bk.Term, u, Th.Term.qmin(a2, b2), eu) : TD.TypedD<ds, G, _, Bk.Term.Enu{Th.Names.quans()}>
      keep_meet(ds, G, a2, b2, ia(a2, pa), ib(b2, pb), MP.QV.of(a2, b2))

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
      TD.TypedD.lam{p, r, A, B, f2, lam_live(r, q, p, el, ep), lam_data(ds, G, A, q, p, ep, pd), iF(f2, pf), eu, {==}}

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

def keep_enu(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -u: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, s: RS.FromEnu<ds, ks, u>) -> TD.TypedD<ds, G, u, Th.Term.T2()>:
  match s:
    case RS.FromEnu.same{eu}:
      TD.TypedD.enu{ks, eu, {==}}

def keep_lab(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -u: Bk.Term, +k: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, ek: {Th.Names.has(ks, k) == True{} : Bool}, s: RS.FromLab<ds, k, u>) -> TD.TypedD<ds, G, u, Bk.Term.Enu{ks}>:
  match s:
    case RS.FromLab.same{eu}:
      TD.TypedD.lab{k, ks, ek, eu, {==}}

def keep_efq(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -u: Bk.Term, +q: Bk.Quan, +Q: Bk.Term, el: {Ev.Quan.live(q) == True{} : Bool}, s: RS.FromEfq<ds, u>) -> TD.TypedD<ds, G, u, Bk.Term.All{q, Bk.Term.Enu{Nil{}}, Q}>:
  match s:
    case RS.FromEfq.same{eu}:
      TD.TypedD.efq{q, Q, el, eu, {==}}

def keep_eql(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -u: Bk.Term, -a: Bk.Term, -b: Bk.Term, +A: Bk.Term, iA: Keeps(ds, G, A, Th.Term.T1()), ia: Keeps(ds, G, a, A), ib: Keeps(ds, G, b, A), s: RS.FromEql<ds, a, b, A, u>) -> TD.TypedD<ds, G, u, Th.Term.T2()>:
  match s:
    case RS.FromEql.same{+a2, +b2, +A2, pa, pb, +pA, eu}:
      TD.TypedD.eql{a2, b2, A2, iA(A2, pA), TD.TypedD.conv{A, ia(a2, pa), TD.FitsD.conv{RC.step_conv(ds, A, A2, pA)}}, TD.TypedD.conv{A, ib(b2, pb), TD.FitsD.conv{RC.step_conv(ds, A, A2, pA)}}, eu, {==}}

def keep_rfl(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -u: Bk.Term, +a: Bk.Term, +b: Bk.Term, +A: Bk.Term, c: TD.ConvD<ds, a, b>, s: RS.FromRfl<ds, u>) -> TD.TypedD<ds, G, u, Bk.Term.Eql{a, b, A}>:
  match s:
    case RS.FromRfl.same{eu}:
      TD.TypedD.rfl{a, b, A, c, eu, {==}}

def keep_rwt(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -T: Bk.Term, +u: Bk.Term, +e: Bk.Term, +Q: Bk.Term, -f: Bk.Term, +a: Bk.Term, +b: Bk.Term, +A: Bk.Term, pe: TD.TypedD<ds, G, e, Bk.Term.Eql{a, b, A}>, pt: TD.FitsD<ds, Ev.Term.inst(Ev.Term.inst(Q, Th.Term.up(e)), b), T>, ie: Keeps(ds, G, e, Bk.Term.Eql{a, b, A}), iQ: Keeps(ds, Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}}, Q, Th.Term.T1()), iF: Keeps(ds, G, f, Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), a)), s: RS.FromRwt<ds, e, Q, f, u>) -> TD.TypedD<ds, G, u, T>:
  match s:
    case RS.FromRwt.same{+e2, +Q2, +f2, +qe, +qQ, qf, eu}:
      TD.TypedD.rwt{e2, Q2, f2, a, b, A, ie(e2, qe), iQ(Q2, qQ), TD.FitsD.trans{Ev.Term.inst(Ev.Term.inst(Q, Th.Term.up(e)), b), TD.FitsD.conv{RC.step_back(ds, Ev.Term.inst(Ev.Term.inst(Q, Th.Term.up(e)), b), Ev.Term.inst(Ev.Term.inst(Q2, Th.Term.up(e2)), b), step_inst(ds, Ev.Term.inst(Q, Th.Term.up(e)), Ev.Term.inst(Q2, Th.Term.up(e2)), b, b, step_inst(ds, Q, Q2, Th.Term.up(e), Th.Term.up(e2), qQ, step_up(ds, e, e2, qe)), step_refl(ds, b)))}, pt}, TD.TypedD.conv{Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), a), iF(f2, qf), TD.FitsD.conv{RC.step_conv(ds, Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), a), Ev.Term.inst(Ev.Term.inst(Q2, Bk.Term.Rfl{}), a), step_inst(ds, Ev.Term.inst(Q, Bk.Term.Rfl{}), Ev.Term.inst(Q2, Bk.Term.Rfl{}), a, a, step_inst(ds, Q, Q2, Bk.Term.Rfl{}, Bk.Term.Rfl{}, qQ, step_refl(ds, Bk.Term.Rfl{})), step_refl(ds, a)))}}, eu}
    case RS.FromRwt.cast{qf, +ee}:
      TD.TypedD.conv{Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), a), iF(u, qf), TD.FitsD.trans{Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), b), TD.FitsD.conv{conv_inst(ds, Ev.Term.inst(Q, Bk.Term.Rfl{}), a, b, rfl_sides(ds, G, a, b, A, (%ee : TD.TypedD<ds, G, _, Bk.Term.Eql{a, b, A}>; pe)))}, (%ee : TD.FitsD<ds, Ev.Term.inst(Ev.Term.inst(Q, Th.Term.up(_)), b), T>; pt)}}

# Calls
# -----

# the type of a redex's result: B at the argument after its step, as B at the argument
def at_arg(+ds: List<&2, Bk.Def>, +B0: Bk.Term, +B: Bk.Term, +x: Bk.Term, +x2: Bk.Term, f: TD.FitsD<ds, B0, B>, p: MP.Step<ds, x, x2>) -> TD.FitsD<ds, Ev.Term.inst(B0, x2), Ev.Term.inst(B, x)>:
  TD.FitsD.trans{Ev.Term.inst(B, x2), TD.FitsD.subst(ds, B0, B, f, Con{x2, Nil{}}, 0n), TD.FitsD.conv{inst_back(ds, B, x, x2, p)}}

def beta.fits(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +q: Bk.Quan, +g: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +A: Bk.Term, +B: Bk.Term, -r: Bk.Quan, +A0: Bk.Term, +B0: Bk.Term, pg: TD.TypedD<ds, Con{A0, G}, g, B0>, px: TD.TypedD<ds, G, x2, A>, p: MP.Step<ds, x, x2>, y: RF.AllFits<ds, r, A0, B0, q, A, B>) -> TD.TypedD<ds, G, Ev.Term.inst(g, x2), Ev.Term.inst(B, x)>:
  match y:
    case RF.AllFits{e, pA, pB}:
      TD.TypedD.conv{Ev.Term.inst(B0, x2), TO.typed_inst(ds, G, A0, x2, g, B0, pg, TD.TypedD.conv{A, px, pA}), at_arg(ds, B0, B, x, x2, pB, p)}

def beta.gen(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +q: Bk.Quan, -p0: Bk.Quan, +g: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +A: Bk.Term, +B: Bk.Term, px: TD.TypedD<ds, G, x2, A>, p: MP.Step<ds, x, x2>, y: RG.Typed<ds, G, Bk.Term.Lam{p0, g}, Bk.Term.All{q, A, B}>) -> TD.TypedD<ds, G, Ev.Term.inst(g, x2), Ev.Term.inst(B, x)>:
  match y:
    case RG.Typed{+U, h, fit}:
      match h:
        case RG.GenLam{+r, +A0, +B0, el, pd, pg, eU}:
          beta.fits(ds, G, q, g, x, x2, A, B, r, A0, B0, pg, px, p, RF.fits_all(ds, r, A0, B0, q, A, B, (%eU : TD.FitsD<ds, _, Bk.Term.All{q, A, B}>; fit)))

def hit.fits(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -u: Bk.Term, +k: List<&2, Word(8n)>, -q: Bk.Quan, -A: Bk.Term, +B: Bk.Term, -r: Bk.Quan, -A0: Bk.Term, +B0: Bk.Term, ph: TD.TypedD<ds, G, u, Ev.Term.inst(B0, Bk.Term.Lab{k})>, y: RF.AllFits<ds, r, A0, B0, q, A, B>) -> TD.TypedD<ds, G, u, Ev.Term.inst(B, Bk.Term.Lab{k})>:
  match y:
    case RF.AllFits{e, pA, pB}:
      TD.TypedD.conv{Ev.Term.inst(B0, Bk.Term.Lab{k}), ph, TD.FitsD.subst(ds, B0, B, pB, Con{Bk.Term.Lab{k}, Nil{}}, 0n)}

def hit.gen(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -u: Bk.Term, +k: List<&2, Word(8n)>, -m: Bk.Term, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, y: RG.Typed<ds, G, Bk.Term.Mat{k, u, m}, Bk.Term.All{q, A, B}>) -> TD.TypedD<ds, G, u, Ev.Term.inst(B, Bk.Term.Lab{k})>:
  match y:
    case RG.Typed{+U, h, fit}:
      match h:
        case RG.GenMat{+r, +ks, +B0, el, ek, ph, pm, eU}:
          hit.fits(ds, G, u, k, q, A, B, r, Bk.Term.Enu{ks}, B0, ph, RF.fits_all(ds, r, Bk.Term.Enu{ks}, B0, q, A, B, (%eU : TD.FitsD<ds, _, Bk.Term.All{q, A, B}>; fit)))

def miss.fits(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +m: Bk.Term, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, ne: {Sd.Name.is_eq(j, k) == False{} : Bool}, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, +r: Bk.Quan, +ks: List<&2, List<&2, Word(8n)>>, +B0: Bk.Term, pm: TD.TypedD<ds, G, m, Bk.Term.All{r, Bk.Term.Enu{Th.Names.erase(ks, k)}, B0}>, px: TD.TypedD<ds, G, Bk.Term.Lab{j}, A>, y: RF.AllFits<ds, r, Bk.Term.Enu{ks}, B0, q, A, B>) -> TD.TypedD<ds, G, Bk.Term.App{q, m, Bk.Term.Lab{j}}, Ev.Term.inst(B, Bk.Term.Lab{j})>:
  match y:
    case RF.AllFits{e, pA, pB}:
      TD.TypedD.conv{Ev.Term.inst(B0, Bk.Term.Lab{j}), TD.TypedD.app{q, m, Bk.Term.Lab{j}, Bk.Term.Enu{Th.Names.erase(ks, k)}, B0, (%e : TD.TypedD<ds, G, m, Bk.Term.All{_, Bk.Term.Enu{Th.Names.erase(ks, k)}, B0}>; pm), TD.TypedD.lab{j, Th.Names.erase(ks, k), RF.has_erase(ks, j, k, ne, lab_in(ds, G, j, ks, TD.TypedD.conv{A, px, pA})), {==}, {==}}, {==}, {==}}, TD.FitsD.subst(ds, B0, B, pB, Con{Bk.Term.Lab{j}, Nil{}}, 0n)}

def miss.gen(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -h0: Bk.Term, +m: Bk.Term, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, ne: {Sd.Name.is_eq(j, k) == False{} : Bool}, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, px: TD.TypedD<ds, G, Bk.Term.Lab{j}, A>, y: RG.Typed<ds, G, Bk.Term.Mat{k, h0, m}, Bk.Term.All{q, A, B}>) -> TD.TypedD<ds, G, Bk.Term.App{q, m, Bk.Term.Lab{j}}, Ev.Term.inst(B, Bk.Term.Lab{j})>:
  match y:
    case RG.Typed{+U, h, fit}:
      match h:
        case RG.GenMat{+r, +ks, +B0, el, ek, ph, pm, eU}:
          miss.fits(ds, G, m, j, k, ne, q, A, B, r, ks, B0, pm, px, RF.fits_all(ds, r, Bk.Term.Enu{ks}, B0, q, A, B, (%eU : TD.FitsD<ds, _, Bk.Term.All{q, A, B}>; fit)))

# a pair at a pair type: its parts have the types of that pair type
type Parts<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -r: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -r0: Bk.Quan, -A0: Bk.Term, -B0: Bk.Term> is Data:
  Parts{e: {r == r0 : Bk.Quan}, pa: TD.TypedD<ds, G, a, A0>, pb: TD.TypedD<ds, G, b, Ev.Term.inst(B0, a)>}

def parts.same(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -r: Bk.Quan, +a: Bk.Term, -b: Bk.Term, -r0: Bk.Quan, +A0: Bk.Term, +B0: Bk.Term, +A1: Bk.Term, +B1: Bk.Term, pa: TD.TypedD<ds, G, a, A1>, pb: TD.TypedD<ds, G, b, Ev.Term.inst(B1, a)>, s: RC.SameSig<ds, r, A1, B1, r0, A0, B0>) -> Parts<ds, G, r, a, b, r0, A0, B0>:
  match s:
    case RC.SameSig{e, cA, cB}:
      Parts{e, TD.TypedD.conv{A1, pa, TD.FitsD.conv{cA}}, TD.TypedD.conv{Ev.Term.inst(B1, a), pb, TD.FitsD.conv{TD.ConvD.subst(ds, B1, B0, cB, Con{a, Nil{}}, 0n)}}}

def parts.gen(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +r: Bk.Quan, +a: Bk.Term, -b: Bk.Term, +r0: Bk.Quan, +A0: Bk.Term, +B0: Bk.Term, y: RG.Typed<ds, G, Bk.Term.Tup{r, a, b}, Bk.Term.Sig{r0, A0, B0}>) -> Parts<ds, G, r, a, b, r0, A0, B0>:
  match y:
    case RG.Typed{+U, h, fit}:
      match h:
        case RG.GenTup{+A1, +B1, pa, pb, +eU}:
          parts.same(ds, G, r, a, b, r0, A0, B0, A1, B1, pa, pb, RC.same_sig(ds, r, A1, B1, r0, A0, B0, TD.ConvD.sym(ds, Bk.Term.Sig{r0, A0, B0}, Bk.Term.Sig{r, A1, B1}, RF.fits_same(ds, U, Bk.Term.Sig{r0, A0, B0}, fit, Bk.Term.Sig{r, A1, B1}, eU, Bk.Term.Sig{r, A1, B1}, 2n, TD.ConvD.refl(ds, Bk.Term.Sig{r, A1, B1}), {==}, {==}))))

def parts(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +r: Bk.Quan, +a: Bk.Term, -b: Bk.Term, +r0: Bk.Quan, +A0: Bk.Term, +B0: Bk.Term, p: TD.TypedD<ds, G, Bk.Term.Tup{r, a, b}, Bk.Term.Sig{r0, A0, B0}>) -> Parts<ds, G, r, a, b, r0, A0, B0>:
  parts.gen(ds, G, r, a, b, r0, A0, B0, RG.gen(ds, G, Bk.Term.Tup{r, a, b}, Bk.Term.Sig{r0, A0, B0}, p, Bk.Term.Sig{r0, A0, B0}, {==}))

def split.of(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +h: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +A0: Bk.Term, +B0: Bk.Term, +Q0: Bk.Term, +r0: Bk.Quan, ph: TD.TypedD<ds, G, h, Bk.Term.All{Ev.Quan.fld(r0, q), A0, Bk.Term.All{q, B0, Th.Term.at_pair(r0, Q0)}}>, y: Parts<ds, G, r, a, b, r0, A0, B0>) -> TD.TypedD<ds, G, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b}, Ev.Term.inst(Q0, Bk.Term.Tup{r, a, b})>:
  match y:
    case Parts{+e, pa, pb}:
      %Equal.sym(Bk.Quan, r, r0, e) : TD.TypedD<ds, G, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(_, q), h, a}, b}, Ev.Term.inst(Q0, Bk.Term.Tup{_, a, b})>
      %TO.split_inst(r0, Q0, a, b) : TD.TypedD<ds, G, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r0, q), h, a}, b}, _>
      TD.TypedD.app{q, Bk.Term.App{Ev.Quan.fld(r0, q), h, a}, b, Ev.Term.inst(B0, a), Ev.Term.subst(Th.Term.at_pair(r0, Q0), [a], 1n), TD.TypedD.app{Ev.Quan.fld(r0, q), h, a, A0, Bk.Term.All{q, B0, Th.Term.at_pair(r0, Q0)}, ph, pa, {==}, {==}}, pb, {==}, {==}}

def split.fits(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +h: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +x: Bk.Term, +A: Bk.Term, +B: Bk.Term, +p0: Bk.Quan, +r0: Bk.Quan, +A0: Bk.Term, +B0: Bk.Term, +Q0: Bk.Term, ph: TD.TypedD<ds, G, h, Bk.Term.All{Ev.Quan.fld(r0, p0), A0, Bk.Term.All{p0, B0, Th.Term.at_pair(r0, Q0)}}>, px: TD.TypedD<ds, G, Bk.Term.Tup{r, a, b}, A>, p: MP.Step<ds, x, Bk.Term.Tup{r, a, b}>, y: RF.AllFits<ds, p0, Bk.Term.Sig{r0, A0, B0}, Q0, q, A, B>) -> TD.TypedD<ds, G, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b}, Ev.Term.inst(B, x)>:
  match y:
    case RF.AllFits{e, pA, pB}:
      TD.TypedD.conv{Ev.Term.inst(Q0, Bk.Term.Tup{r, a, b}), split.of(ds, G, h, q, r, a, b, A0, B0, Q0, r0, (%e : TD.TypedD<ds, G, h, Bk.Term.All{Ev.Quan.fld(r0, _), A0, Bk.Term.All{_, B0, Th.Term.at_pair(r0, Q0)}}>; ph), parts(ds, G, r, a, b, r0, A0, B0, TD.TypedD.conv{A, px, pA})), at_arg(ds, Q0, B, x, Bk.Term.Tup{r, a, b}, pB, p)}

def split.gen(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +h: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +x: Bk.Term, +A: Bk.Term, +B: Bk.Term, px: TD.TypedD<ds, G, Bk.Term.Tup{r, a, b}, A>, p: MP.Step<ds, x, Bk.Term.Tup{r, a, b}>, y: RG.Typed<ds, G, Bk.Term.Prj{h}, Bk.Term.All{q, A, B}>) -> TD.TypedD<ds, G, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b}, Ev.Term.inst(B, x)>:
  match y:
    case RG.Typed{+U, g, fit}:
      match g:
        case RG.GenPrj{+p0, +r0, +A0, +B0, +Q0, el, ph, eU}:
          split.fits(ds, G, h, q, r, a, b, x, A, B, p0, r0, A0, B0, Q0, ph, px, p, RF.fits_all(ds, p0, Bk.Term.Sig{r0, A0, B0}, Q0, q, A, B, (%eU : TD.FitsD<ds, _, Bk.Term.All{q, A, B}>; fit)))

def keep_app(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +u: Bk.Term, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +A: Bk.Term, +B: Bk.Term, px: TD.TypedD<ds, G, x, A>, iF: Keeps(ds, G, f, Bk.Term.All{q, A, B}), ix: Keeps(ds, G, x, A), s: RS.FromApp<ds, q, f, x, u>) -> TD.TypedD<ds, G, u, Ev.Term.inst(B, x)>:
  match s:
    case RS.FromApp.same{+f2, +x2, qf, +qx, eu}:
      TD.TypedD.conv{Ev.Term.inst(B, x2), TD.TypedD.app{q, f2, x2, A, B, iF(f2, qf), ix(x2, qx), eu, {==}}, TD.FitsD.conv{inst_back(ds, B, x, x2, qx)}}
    case RS.FromApp.beta{+p, +g, +g2, +x2, pg, +qx, ef, eu}:
      %Equal.sym(Bk.Term, u, Ev.Term.inst(g2, x2), eu) : TD.TypedD<ds, G, _, Ev.Term.inst(B, x)>
      beta.gen(ds, G, q, p, g2, x, x2, A, B, ix(x2, qx), qx, RG.gen(ds, G, Bk.Term.Lam{p, g2}, Bk.Term.All{q, A, B}, iF(Bk.Term.Lam{p, g2}, MP.Step.lam{p, p, g, g2, pg, lams_refl(p), ef, {==}}), Bk.Term.All{q, A, B}, {==}))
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
      keep_var(ds, G, T1, u, i, A, eg, Equal.trans(Bk.Term, T1, T, Ev.Term.shift(A, 1n+i, 0n), Equal.sym(Bk.Term, T, T1, t1), eT), RS.from(ds, Bk.Term.Var{i}, u, (%et : MP.Step<ds, _, u>; s)))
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
      keep_enu(ds, G, u, ks, RS.from(ds, Bk.Term.Enu{ks}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.lab{+k, +ks, +ek, +et, +eT}:
      %t1 : TD.TypedD<ds, G, u, _>
      %Equal.sym(Bk.Term, T, Bk.Term.Enu{ks}, eT) : TD.TypedD<ds, G, u, _>
      keep_lab(ds, G, u, k, ks, ek, RS.from(ds, Bk.Term.Lab{k}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.mat{+q, +k, +ks, +h, +m, +Q, +el, +ek, +ph, +pm, +et, +eT}:
      %t1 : TD.TypedD<ds, G, u, _>
      %Equal.sym(Bk.Term, T, Bk.Term.All{q, Bk.Term.Enu{ks}, Q}, eT) : TD.TypedD<ds, G, u, _>
      keep_mat(ds, G, u, q, k, ks, h, m, Q, el, ek, (u2 => s2 => keep(ds, book, G, h, Ev.Term.inst(Q, Bk.Term.Lab{k}), ph, Ev.Term.inst(Q, Bk.Term.Lab{k}), {==}, u2, s2)), (u2 => s2 => keep(ds, book, G, m, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, k)}, Q}, pm, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, k)}, Q}, {==}, u2, s2)), RS.from(ds, Bk.Term.Mat{k, h, m}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.efq{+q, +Q, +el, +et, +eT}:
      %t1 : TD.TypedD<ds, G, u, _>
      %Equal.sym(Bk.Term, T, Bk.Term.All{q, Bk.Term.Enu{Nil{}}, Q}, eT) : TD.TypedD<ds, G, u, _>
      keep_efq(ds, G, u, q, Q, el, RS.from(ds, Bk.Term.Efq{}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.eql{+a, +b, +A, +pA, +pa, +pb, +et, +eT}:
      %t1 : TD.TypedD<ds, G, u, _>
      %Equal.sym(Bk.Term, T, Th.Term.T2(), eT) : TD.TypedD<ds, G, u, _>
      keep_eql(ds, G, u, a, b, A, (u2 => s2 => keep(ds, book, G, A, Th.Term.T1(), pA, Th.Term.T1(), {==}, u2, s2)), (u2 => s2 => keep(ds, book, G, a, A, pa, A, {==}, u2, s2)), (u2 => s2 => keep(ds, book, G, b, A, pb, A, {==}, u2, s2)), RS.from(ds, Bk.Term.Eql{a, b, A}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.rfl{+a, +b, +A, +c, +et, +eT}:
      %t1 : TD.TypedD<ds, G, u, _>
      %Equal.sym(Bk.Term, T, Bk.Term.Eql{a, b, A}, eT) : TD.TypedD<ds, G, u, _>
      keep_rfl(ds, G, u, a, b, A, c, RS.from(ds, Bk.Term.Rfl{}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.rwt{+e, +Q, +f, +a, +b, +A, +pe, +pQ, +pt, +pf, +et}:
      keep_rwt(ds, G, T1, u, e, Q, f, a, b, A, pe, (%t1 : TD.FitsD<ds, Ev.Term.inst(Ev.Term.inst(Q, Th.Term.up(e)), b), _>; pt), (u2 => s2 => keep(ds, book, G, e, Bk.Term.Eql{a, b, A}, pe, Bk.Term.Eql{a, b, A}, {==}, u2, s2)), (u2 => s2 => keep(ds, book, Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}}, Q, Th.Term.T1(), pQ, Th.Term.T1(), {==}, u2, s2)), (u2 => s2 => keep(ds, book, G, f, Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), a), pf, Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), a), {==}, u2, s2)), RS.from(ds, Bk.Term.Rwt{e, Q, f}, u, (%et : MP.Step<ds, _, u>; s)))
    case TD.TypedD.conv{+U, +q, +c}:
      TD.TypedD.conv{U, keep(ds, book, G, t, U, q, U, {==}, u, s), (%t1 : TD.FitsD<ds, U, _>; c)}

# (Lean: Claim.sr)
def keeps_type() -> Cl.Claim.keeps_type():
  ds => book => G => t => u => T0 => typed => p => (+T = T0; keep(ds, book, G, t, T, typed, T, {==}, u, MP.Step.of(ds, t, u, p)))
