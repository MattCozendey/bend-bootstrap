import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Solver/spec.bend as Sv
import ../../Compiler/shared/wasm/kit.bend as K
import ../../Compiler/Prims/proofs/kit.bend as Pk
import ../impl.bend as Th
import ../live.bend as Lv
import ../claims.bend as Cl
import ../ends.bend as En
import ../rewrites.bend as Rw
import ./typed_data.bend as TD
import ./typed_open.bend as TO
import ./meta_fits.bend as MF
import ./meta_par.bend as MP
import ./meta_subst.bend as MS
import ./subst.bend as S
import ./par.bend as P
import ./run_live_alive.bend as Al
import ./run_live_steps.bend as LS
import ./run_live.bend as RL
import ./run_type_step.bend as RS
import ./run_type_conv.bend as RC
import ./run_type_fits.bend as RF
import ./run_type_gen.bend as RG
import ./run_type.bend as RT
import ./run_reduces.bend as RR
import ./run_value_form.bend as VF
import ./run_value.bend as V

# A proven equation gives one result
# ==================================
#
# Claim.one_result. The proof of the equation, at closed arguments, runs to a value, which is
# {==}; so the sides convert (Claim.equation). A side that ends does so at a value, and a value
# that converts with a plain one of its type is that one.

# Labels and pairs that convert
# -----------------------------

def Tup.q(t: Bk.Term) -> Bk.Quan:
  match t:
    case Bk.Term.Tup{q, _, _}:
      q
    case _:
      Bk.Quan.Q0{}

def Tup.a(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, a, _}:
      a
    case _:
      Bk.Term.Rfl{}

def Tup.b(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, _, b}:
      b
    case _:
      Bk.Term.Rfl{}

def Lab.k(t: Bk.Term) -> List<&2, Word(8n)>:
  match t:
    case Bk.Term.Lab{k}:
      k
    case _:
      Nil{}

type RunTup<-ds: List<&2, Bk.Def>, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term, -u: Bk.Term> is Data:
  RunTup{A2: Bk.Term, B2: Bk.Term, rA: MF.Run<ds, A, A2>, rB: MF.Run<ds, B, B2>, eu: {u == Bk.Term.Tup{q, A2, B2} : Bk.Term}}

def RunTup.next(-ds: List<&2, Bk.Def>, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term, +A2: Bk.Term, +B2: Bk.Term, -u: Bk.Term, pA: MP.Step<ds, A, A2>, pB: MP.Step<ds, B, B2>, r: RunTup<ds, q, A2, B2, u>) -> RunTup<ds, q, A, B, u>:
  match r:
    case RunTup{A3, B3, rA, rB, eu}:
      RunTup{A3, B3, MF.Run.step{A2, pA, rA}, MF.Run.step{B2, pB, rB}, eu}

def RunTup.pre(-ds: List<&2, Bk.Def>, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term, -m: Bk.Term, -u: Bk.Term, s: RS.FromTup<ds, q, A, B, m>, rec: @A2: Bk.Term -> @B2: Bk.Term -> {m == Bk.Term.Tup{q, A2, B2} : Bk.Term} -> RunTup<ds, q, A2, B2, u>) -> RunTup<ds, q, A, B, u>:
  match s:
    case RS.FromTup.same{+A2, +B2, pA, pB, eu}:
      RunTup.next(ds, q, A, B, A2, B2, u, pA, pB, rec(A2, B2, eu))

def run_tup(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, +et: {t == Bk.Term.Tup{q, A, B} : Bk.Term}) -> RunTup<ds, q, A, B, u>:
  match r:
    case MF.Run.refl{e}:
      RunTup{A, B, MF.Run.refl{{==}}, MF.Run.refl{{==}}, Equal.trans(Bk.Term, u, t, Bk.Term.Tup{q, A, B}, Equal.sym(Bk.Term, t, u, e), et)}
    case MF.Run.step{+m, p, +rest}:
      RunTup.pre(ds, q, A, B, m, u, RS.from(ds, Bk.Term.Tup{q, A, B}, m, (%et : MP.Step<ds, _, m>; p)), A2 => B2 => em => run_tup(ds, m, u, rest, q, A2, B2, em))

type SameTup<-ds: List<&2, Bk.Def>, -q1: Bk.Quan, -A1: Bk.Term, -B1: Bk.Term, -q2: Bk.Quan, -A2: Bk.Term, -B2: Bk.Term> is Data:
  SameTup{eq: {q1 == q2 : Bk.Quan}, cA: TD.ConvD<ds, A1, A2>, cB: TD.ConvD<ds, B1, B2>}

def same_tup.of(-ds: List<&2, Bk.Def>, -q1: Bk.Quan, -A1: Bk.Term, -B1: Bk.Term, -q2: Bk.Quan, -A2: Bk.Term, -B2: Bk.Term, -m: Bk.Term, x: RunTup<ds, q1, A1, B1, m>, y: RunTup<ds, q2, A2, B2, m>) -> SameTup<ds, q1, A1, B1, q2, A2, B2>:
  match x y:
    case RunTup{+A3, +B3, rA1, rB1, +e1} RunTup{+A4, +B4, rA2, rB2, +e2}:
      +e = {Equal.trans(Bk.Term, Bk.Term.Tup{q1, A3, B3}, m, Bk.Term.Tup{q2, A4, B4}, Equal.sym(Bk.Term, m, Bk.Term.Tup{q1, A3, B3}, e1), e2) : {Bk.Term.Tup{q1, A3, B3} == Bk.Term.Tup{q2, A4, B4} : Bk.Term}}
      SameTup{Equal.cong(Bk.Term, Bk.Quan, s => Tup.q(s), Bk.Term.Tup{q1, A3, B3}, Bk.Term.Tup{q2, A4, B4}, e),
        TD.ConvD{A4, (%Equal.cong(Bk.Term, Bk.Term, s => Tup.a(s), Bk.Term.Tup{q1, A3, B3}, Bk.Term.Tup{q2, A4, B4}, e) : MF.Run<ds, A1, _>; rA1), rA2},
        TD.ConvD{B4, (%Equal.cong(Bk.Term, Bk.Term, s => Tup.b(s), Bk.Term.Tup{q1, A3, B3}, Bk.Term.Tup{q2, A4, B4}, e) : MF.Run<ds, B1, _>; rB1), rB2}}

def same_tup(+ds: List<&2, Bk.Def>, +q1: Bk.Quan, +A1: Bk.Term, +B1: Bk.Term, +q2: Bk.Quan, +A2: Bk.Term, +B2: Bk.Term, c: TD.ConvD<ds, Bk.Term.Tup{q1, A1, B1}, Bk.Term.Tup{q2, A2, B2}>) -> SameTup<ds, q1, A1, B1, q2, A2, B2>:
  match c:
    case TD.ConvD{+m, pa, pb}:
      same_tup.of(ds, q1, A1, B1, q2, A2, B2, m, run_tup(ds, Bk.Term.Tup{q1, A1, B1}, m, pa, q1, A1, B1, {==}), run_tup(ds, Bk.Term.Tup{q2, A2, B2}, m, pb, q2, A2, B2, {==}))

def same_lab(-ds: List<&2, Bk.Def>, -j: List<&2, Word(8n)>, -k: List<&2, Word(8n)>, c: TD.ConvD<ds, Bk.Term.Lab{j}, Bk.Term.Lab{k}>) -> {Bk.Term.Lab{j} == Bk.Term.Lab{k} : Bk.Term}:
  match c:
    case TD.ConvD{m, pa, pb}:
      Equal.trans(Bk.Term, Bk.Term.Lab{j}, m, Bk.Term.Lab{k}, Equal.sym(Bk.Term, m, Bk.Term.Lab{j}, MF.pars_lab(ds, Bk.Term.Lab{j}, m, MF.Run.pars(ds, Bk.Term.Lab{j}, m, pa), j, {==})), MF.pars_lab(ds, Bk.Term.Lab{k}, m, MF.Run.pars(ds, Bk.Term.Lab{k}, m, pb), k, {==}))

# A value that converts with plain data
# -------------------------------------

def at_conv(-ds: List<&2, Bk.Def>, -t: Bk.Term, +T: Bk.Term, -U: Bk.Term, p: TD.TypedD<ds, Nil{}, t, T>, c: TD.ConvD<ds, T, U>) -> TD.TypedD<ds, Nil{}, t, U>:
  TD.TypedD.conv{T, p, TD.FitsD.conv{c}}

def eq_conv(-ds: List<&2, Bk.Def>, -U: Bk.Term, +X: Bk.Term, e: {U == X : Bk.Term}) -> TD.ConvD<ds, U, X>:
  %Equal.sym(Bk.Term, U, X, e) : TD.ConvD<ds, _, X>
  TD.ConvD.refl(ds, X)

# the type of a plain term, as its own form gives it
type LabAt<-ds: List<&2, Bk.Def>, -T: Bk.Term> is Data:
  LabAt{ks: List<&2, List<&2, Word(8n)>>, c: TD.ConvD<ds, T, Bk.Term.Enu{ks}>}

def lab_at.fit(-ds: List<&2, Bk.Def>, -T: Bk.Term, -ks: List<&2, List<&2, Word(8n)>>, x: RF.FitEnu<ds, T, ks>) -> LabAt<ds, T>:
  match x:
    case RF.FitEnu{js, c, w}:
      LabAt{js, c}

def lab_at(+ds: List<&2, Bk.Def>, -T: Bk.Term, -k: List<&2, Word(8n)>, x: RG.Typed<ds, Nil{}, Bk.Term.Lab{k}, T>) -> LabAt<ds, T>:
  match x:
    case RG.Typed{+U, g, fit}:
      match g:
        case RG.GenLab{+ks, ek, eU}:
          lab_at.fit(ds, T, ks, RF.fit_enu(ds, U, T, fit, U, {==}, ks, eq_conv(ds, U, Bk.Term.Enu{ks}, eU)))

type RflAt<-ds: List<&2, Bk.Def>, -T: Bk.Term> is Data:
  RflAt{a: Bk.Term, b: Bk.Term, A: Bk.Term, c: TD.ConvD<ds, T, Bk.Term.Eql{a, b, A}>}

def rfl_at(+ds: List<&2, Bk.Def>, -T: Bk.Term, x: RG.Typed<ds, Nil{}, Bk.Term.Rfl{}, T>) -> RflAt<ds, T>:
  match x:
    case RG.Typed{+U, g, fit}:
      match g:
        case RG.GenRfl{+a, +b, +A, c, eU}:
          RflAt{a, b, A, RF.fits_same(ds, U, T, fit, U, {==}, Bk.Term.Eql{a, b, A}, 4n, eq_conv(ds, U, Bk.Term.Eql{a, b, A}, eU), {==}, {==})}

type TupAt<-ds: List<&2, Bk.Def>, -q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -T: Bk.Term> is Data:
  TupAt{A: Bk.Term, B: Bk.Term, pa: TD.TypedD<ds, Nil{}, a, A>, pb: TD.TypedD<ds, Nil{}, b, Ev.Term.inst(B, a)>, c: TD.ConvD<ds, T, Bk.Term.Sig{q, A, B}>}

def tup_at(+ds: List<&2, Bk.Def>, -T: Bk.Term, +q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, x: RG.Typed<ds, Nil{}, Bk.Term.Tup{q, a, b}, T>) -> TupAt<ds, q, a, b, T>:
  match x:
    case RG.Typed{+U, g, fit}:
      match g:
        case RG.GenTup{+A, +B, pa, pb, eU}:
          TupAt{A, B, pa, pb, RF.fits_same(ds, U, T, fit, U, {==}, Bk.Term.Sig{q, A, B}, 2n, eq_conv(ds, U, Bk.Term.Sig{q, A, B}, eU), {==}, {==})}

def Canon(-ds: List<&2, Bk.Def>, -u: Bk.Term) -> Type:
  @+w: Bk.Term -> @+T: Bk.Term -> @pu: TD.TypedD<ds, Nil{}, u, T> -> @+pw: TD.TypedD<ds, Nil{}, w, T> -> @+vw: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool} -> @c: TD.ConvD<ds, w, u> -> {w == u : Bk.Term}

def canon_lab.of(-ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -w: Bk.Term, -ks: List<&2, List<&2, Word(8n)>>, c: TD.ConvD<ds, w, Bk.Term.Lab{k}>, y: VF.IsLab<w, ks>) -> {w == Bk.Term.Lab{k} : Bk.Term}:
  match y:
    case VF.IsLab{+j, h, +e}:
      Equal.trans(Bk.Term, w, Bk.Term.Lab{j}, Bk.Term.Lab{k}, e, same_lab(ds, j, k, (%e : TD.ConvD<ds, _, Bk.Term.Lab{k}>; c)))

def canon_lab(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +k: List<&2, Word(8n)>, +w: Bk.Term, +T: Bk.Term, +pw: TD.TypedD<ds, Nil{}, w, T>, vw: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, c: TD.ConvD<ds, w, Bk.Term.Lab{k}>, x: LabAt<ds, T>) -> {w == Bk.Term.Lab{k} : Bk.Term}:
  match x:
    case LabAt{+ks, cT}:
      canon_lab.of(ds, k, w, ks, c, VF.is_lab(ds, book, live, w, ks, at_conv(ds, w, T, Bk.Term.Enu{ks}, pw, cT), vw))

def canon_rfl(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +w: Bk.Term, +T: Bk.Term, +pw: TD.TypedD<ds, Nil{}, w, T>, vw: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, x: RflAt<ds, T>) -> {w == Bk.Term.Rfl{} : Bk.Term}:
  match x:
    case RflAt{+a, +b, +A, cT}:
      VF.is_rfl(ds, book, live, w, a, b, A, at_conv(ds, w, T, Bk.Term.Eql{a, b, A}, pw, cT), vw)

def live_val(+q: Bk.Quan, -v: Bool, l: {Ev.Quan.live(q) == True{} : Bool}, h: {Bool.or(Bool.not(Ev.Quan.live(q)), v) == True{} : Bool}) -> {v == True{} : Bool}:
  V.flag_on(Ev.Quan.live(q), v, l, h)

# the parts of the pair w = (d, e), at the types of the parts of the plain one
type Parts<-ds: List<&2, Bk.Def>, -d: Bk.Term, -e: Bk.Term, -A: Bk.Term, -B: Bk.Term> is Data:
  Parts{pd: TD.TypedD<ds, Nil{}, d, A>, pe: TD.TypedD<ds, Nil{}, e, Ev.Term.inst(B, d)>}

def parts.at(+ds: List<&2, Bk.Def>, +d: Bk.Term, -e: Bk.Term, +A: Bk.Term, +B: Bk.Term, +A1: Bk.Term, +B1: Bk.Term, -r: Bk.Quan, -q: Bk.Quan, pd: TD.TypedD<ds, Nil{}, d, A1>, pe: TD.TypedD<ds, Nil{}, e, Ev.Term.inst(B1, d)>, s: RC.SameSig<ds, r, A1, B1, q, A, B>) -> Parts<ds, d, e, A, B>:
  match s:
    case RC.SameSig{eq, cA, cB}:
      Parts{at_conv(ds, d, A1, A, pd, cA), at_conv(ds, e, Ev.Term.inst(B1, d), Ev.Term.inst(B, d), pe, TD.ConvD.subst(ds, B1, B, cB, Con{d, Nil{}}, 0n))}

def parts(+ds: List<&2, Bk.Def>, +r: Bk.Quan, +d: Bk.Term, -e: Bk.Term, +T: Bk.Term, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, cT: TD.ConvD<ds, T, Bk.Term.Sig{q, A, B}>, x: TupAt<ds, r, d, e, T>) -> Parts<ds, d, e, A, B>:
  match x:
    case TupAt{+A1, +B1, pd, pe, c1}:
      parts.at(ds, d, e, A, B, A1, B1, r, q, pd, pe, RC.same_sig(ds, r, A1, B1, q, A, B, RC.conv(ds, Bk.Term.Sig{r, A1, B1}, T, Bk.Term.Sig{q, A, B}, TD.ConvD.sym(ds, T, Bk.Term.Sig{r, A1, B1}, c1), cT)))

def canon_tup.at(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +r: Bk.Quan, +d: Bk.Term, +e: Bk.Term, +A: Bk.Term, +B: Bk.Term, pa: TD.TypedD<ds, Nil{}, a, A>, pb: TD.TypedD<ds, Nil{}, b, Ev.Term.inst(B, a)>, +lq: {Ev.Quan.live(q) == True{} : Bool}, +vw: {Ev.Eval.vals(ds, Bk.Term.Tup{r, d, e}, False{}) == True{} : Bool}, x: Parts<ds, d, e, A, B>, s: SameTup<ds, r, d, e, q, a, b>, iha: Canon(ds, a), ihb: Canon(ds, b)) -> {Bk.Term.Tup{r, d, e} == Bk.Term.Tup{q, a, b} : Bk.Term}:
  match x s:
    case Parts{pd, pe} SameTup{+eq, ca, cb}:
      +vd = {live_val(r, Ev.Eval.vals(ds, d, False{}), (%Equal.sym(Bk.Quan, r, q, eq) : {Ev.Quan.live(_) == True{} : Bool}; lq), K.and.l(Bool.or(Bool.not(Ev.Quan.live(r)), Ev.Eval.vals(ds, d, False{})), Ev.Eval.vals(ds, e, False{}), vw)) : {Ev.Eval.vals(ds, d, False{}) == True{} : Bool}}
      +ed = {iha(d, A, pa, pd, vd, ca) : {d == a : Bk.Term}}
      +ee = {ihb(e, Ev.Term.inst(B, a), pb, (%ed : TD.TypedD<ds, Nil{}, e, Ev.Term.inst(B, _)>; pe), K.and.r(Bool.or(Bool.not(Ev.Quan.live(r)), Ev.Eval.vals(ds, d, False{})), Ev.Eval.vals(ds, e, False{}), vw), cb) : {e == b : Bk.Term}}
      %eq : {Bk.Term.Tup{r, d, e} == Bk.Term.Tup{_, a, b} : Bk.Term}
      %ed : {Bk.Term.Tup{r, d, e} == Bk.Term.Tup{r, _, b} : Bk.Term}
      %ee : {Bk.Term.Tup{r, d, e} == Bk.Term.Tup{r, d, _} : Bk.Term}
      {==}

def canon_tup.is(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +w: Bk.Term, +T: Bk.Term, +A: Bk.Term, +B: Bk.Term, pa: TD.TypedD<ds, Nil{}, a, A>, pb: TD.TypedD<ds, Nil{}, b, Ev.Term.inst(B, a)>, cT: TD.ConvD<ds, T, Bk.Term.Sig{q, A, B}>, lq: {Ev.Quan.live(q) == True{} : Bool}, pw: TD.TypedD<ds, Nil{}, w, T>, vw: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, c: TD.ConvD<ds, w, Bk.Term.Tup{q, a, b}>, y: VF.IsTup<w>, iha: Canon(ds, a), ihb: Canon(ds, b)) -> {w == Bk.Term.Tup{q, a, b} : Bk.Term}:
  match y:
    case VF.IsTup{+r, +d, +e, +ew}:
      %Equal.sym(Bk.Term, w, Bk.Term.Tup{r, d, e}, ew) : {_ == Bk.Term.Tup{q, a, b} : Bk.Term}
      canon_tup.at(ds, book, live, q, a, b, r, d, e, A, B, pa, pb, lq, (%ew : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}; vw),
        parts(ds, r, d, e, T, q, A, B, cT, tup_at(ds, T, r, d, e, RG.gen(ds, Nil{}, Bk.Term.Tup{r, d, e}, T, (%ew : TD.TypedD<ds, Nil{}, _, T>; pw), T, {==}))),
        same_tup(ds, r, d, e, q, a, b, (%ew : TD.ConvD<ds, _, Bk.Term.Tup{q, a, b}>; c)), iha, ihb)

def canon_tup(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +w: Bk.Term, +T: Bk.Term, lq: {Ev.Quan.live(q) == True{} : Bool}, +pw: TD.TypedD<ds, Nil{}, w, T>, +vw: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, c: TD.ConvD<ds, w, Bk.Term.Tup{q, a, b}>, x: TupAt<ds, q, a, b, T>, iha: Canon(ds, a), ihb: Canon(ds, b)) -> {w == Bk.Term.Tup{q, a, b} : Bk.Term}:
  match x:
    case TupAt{+A, +B, pa, pb, +cT}:
      canon_tup.is(ds, book, live, q, a, b, w, T, A, B, pa, pb, cT, lq, pw, vw, c, VF.is_tup(ds, book, live, w, q, A, B, at_conv(ds, w, T, Bk.Term.Sig{q, A, B}, pw, cT), vw), iha, ihb)

# a value that converts with a plain term of its type is that term (Lean: readback)
def canon(+u: Bk.Term, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +hu: {Sv.Term.is_plain(u) == True{} : Bool}) -> Canon(ds, u):
  match u:
    case Bk.Term.Lab{+k}:
      w => T => pu => pw => vw => c => canon_lab(ds, book, live, k, w, T, pw, vw, c, lab_at(ds, T, k, RG.gen(ds, Nil{}, Bk.Term.Lab{k}, T, pu, T, {==})))
    case Bk.Term.Rfl{}:
      w => T => pu => pw => vw => c => canon_rfl(ds, book, live, w, T, pw, vw, rfl_at(ds, T, RG.gen(ds, Nil{}, Bk.Term.Rfl{}, T, pu, T, {==})))
    case Bk.Term.Tup{+q, +a, +b}:
      +lq = Ev.Quan.live(q)
      +ha = Sv.Term.is_plain(a)
      +hb = Sv.Term.is_plain(b)
      w => T => pu => pw => vw => c => canon_tup(ds, book, live, q, a, b, w, T, K.and.l(lq, ha, K.and.l(lq && ha, hb, hu)), pw, vw, c, tup_at(ds, T, q, a, b, RG.gen(ds, Nil{}, Bk.Term.Tup{q, a, b}, T, pu, T, {==})),
        canon(a, ds, book, live, K.and.r(lq, ha, K.and.l(lq && ha, hb, hu))), canon(b, ds, book, live, K.and.r(lq && ha, hb, hu)))
    case Bk.Term.Var{+z0}:
      K.ff(Canon(ds, Bk.Term.Var{z0}), hu)
    case Bk.Term.Ref{+z0}:
      K.ff(Canon(ds, Bk.Term.Ref{z0}), hu)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(Canon(ds, Bk.Term.Ann{z0, z1}), hu)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(Canon(ds, Bk.Term.Let{z0, z1, z2}), hu)
    case Bk.Term.Typ{+z0}:
      K.ff(Canon(ds, Bk.Term.Typ{z0}), hu)
    case Bk.Term.Min{+z0, +z1}:
      K.ff(Canon(ds, Bk.Term.Min{z0, z1}), hu)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff(Canon(ds, Bk.Term.All{z0, z1, z2}), hu)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff(Canon(ds, Bk.Term.Lam{z0, z1}), hu)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(Canon(ds, Bk.Term.App{z0, z1, z2}), hu)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff(Canon(ds, Bk.Term.Sig{z0, z1, z2}), hu)
    case Bk.Term.Prj{+z0}:
      K.ff(Canon(ds, Bk.Term.Prj{z0}), hu)
    case Bk.Term.Enu{+z0}:
      K.ff(Canon(ds, Bk.Term.Enu{z0}), hu)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff(Canon(ds, Bk.Term.Mat{z0, z1, z2}), hu)
    case Bk.Term.Efq{}:
      K.ff(Canon(ds, Bk.Term.Efq{}), hu)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff(Canon(ds, Bk.Term.Eql{z0, z1, z2}), hu)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(Canon(ds, Bk.Term.Rwt{z0, z1, z2}), hu)

# A term that is closed under n binders once v is put in is closed under one more
# --------------------------------------------------------------------------------

def open_shut.var(+v: Bk.Term, +k: Nat, +d: Nat, +i: Nat, w: MS.Tri<i, k>, h: {Th.Term.is_closed(Ev.Term.lift(Con{v, Nil{}}, k, i), Nat.add(k, d)) == True{} : Bool}) -> {Nat.is_lt(i, 1n+Nat.add(k, d)) == True{} : Bool}:
  match w:
    case MS.Tri.lt{+l}:
      K.lt.succ(i, Nat.add(k, d), Equal.sym(Bool, True{}, Nat.is_lt(i, Nat.add(k, d)), S.lt_add(i, k, d, l)))
    case MS.Tri.eq{e}:
      %e : {Nat.is_lt(_, 1n+Nat.add(k, d)) == True{} : Bool}
      Equal.sym(Bool, True{}, Nat.is_lt(k, 1n+Nat.add(k, d)), MS.lt_self_add(k, d))
    case MS.Tri.gt{+j, +e, +l}:
      %e : {Nat.is_lt(_, 1n+Nat.add(k, d)) == True{} : Bool}
      %Equal.sym(Bk.Term, Bk.Term.Var{j}, Ev.Term.lift(Con{v, Nil{}}, k, 1n+j), S.lift_gt(v, k, j, l)) : {Th.Term.is_closed(_, Nat.add(k, d)) == True{} : Bool}
      %Equal.sym(Nat, 1n+j, i, e) : {Th.Term.is_closed(Ev.Term.lift(Con{v, Nil{}}, k, _), Nat.add(k, d)) == True{} : Bool}
      h

def open_shut(+t: Bk.Term, +v: Bk.Term, +k: Nat, +d: Nat, +h: {Th.Term.is_closed(Ev.Term.subst(t, Con{v, Nil{}}, k), Nat.add(k, d)) == True{} : Bool}) -> {Th.Term.is_closed(t, 1n+Nat.add(k, d)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+z0}:
      open_shut.var(v, k, d, z0, MS.Tri.of(z0, k), h)
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      K.and.i(Th.Term.is_closed(z0, 1n+Nat.add(k, d)), Th.Term.is_closed(z1, 1n+Nat.add(k, d)), open_shut(z0, v, k, d, K.and.l(Th.Term.is_closed(Ev.Term.subst(z0, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d)), h)), open_shut(z1, v, k, d, K.and.r(Th.Term.is_closed(Ev.Term.subst(z0, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d)), h)))
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.and.i(Th.Term.is_closed(z1, 1n+Nat.add(k, d)), Th.Term.is_closed(z2, 1n+Nat.add(1n+k, d)), open_shut(z1, v, k, d, K.and.l(Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z2, Con{v, Nil{}}, 1n+k), Nat.add(1n+k, d)), h)), open_shut(z2, v, 1n+k, d, K.and.r(Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z2, Con{v, Nil{}}, 1n+k), Nat.add(1n+k, d)), h)))
    case Bk.Term.Typ{+z0}:
      open_shut(z0, v, k, d, h)
    case Bk.Term.Min{+z0, +z1}:
      K.and.i(Th.Term.is_closed(z0, 1n+Nat.add(k, d)), Th.Term.is_closed(z1, 1n+Nat.add(k, d)), open_shut(z0, v, k, d, K.and.l(Th.Term.is_closed(Ev.Term.subst(z0, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d)), h)), open_shut(z1, v, k, d, K.and.r(Th.Term.is_closed(Ev.Term.subst(z0, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d)), h)))
    case Bk.Term.All{+z0, +z1, +z2}:
      K.and.i(Th.Term.is_closed(z1, 1n+Nat.add(k, d)), Th.Term.is_closed(z2, 1n+Nat.add(1n+k, d)), open_shut(z1, v, k, d, K.and.l(Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z2, Con{v, Nil{}}, 1n+k), Nat.add(1n+k, d)), h)), open_shut(z2, v, 1n+k, d, K.and.r(Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z2, Con{v, Nil{}}, 1n+k), Nat.add(1n+k, d)), h)))
    case Bk.Term.Lam{+z0, +z1}:
      open_shut(z1, v, 1n+k, d, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.and.i(Th.Term.is_closed(z1, 1n+Nat.add(k, d)), Th.Term.is_closed(z2, 1n+Nat.add(k, d)), open_shut(z1, v, k, d, K.and.l(Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z2, Con{v, Nil{}}, k), Nat.add(k, d)), h)), open_shut(z2, v, k, d, K.and.r(Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z2, Con{v, Nil{}}, k), Nat.add(k, d)), h)))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.and.i(Th.Term.is_closed(z1, 1n+Nat.add(k, d)), Th.Term.is_closed(z2, 1n+Nat.add(1n+k, d)), open_shut(z1, v, k, d, K.and.l(Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z2, Con{v, Nil{}}, 1n+k), Nat.add(1n+k, d)), h)), open_shut(z2, v, 1n+k, d, K.and.r(Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z2, Con{v, Nil{}}, 1n+k), Nat.add(1n+k, d)), h)))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.and.i(Th.Term.is_closed(z1, 1n+Nat.add(k, d)), Th.Term.is_closed(z2, 1n+Nat.add(k, d)), open_shut(z1, v, k, d, K.and.l(Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z2, Con{v, Nil{}}, k), Nat.add(k, d)), h)), open_shut(z2, v, k, d, K.and.r(Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z2, Con{v, Nil{}}, k), Nat.add(k, d)), h)))
    case Bk.Term.Prj{+z0}:
      open_shut(z0, v, k, d, h)
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.and.i(Th.Term.is_closed(z1, 1n+Nat.add(k, d)), Th.Term.is_closed(z2, 1n+Nat.add(k, d)), open_shut(z1, v, k, d, K.and.l(Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z2, Con{v, Nil{}}, k), Nat.add(k, d)), h)), open_shut(z2, v, k, d, K.and.r(Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z2, Con{v, Nil{}}, k), Nat.add(k, d)), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.and.i(Bool.and(Th.Term.is_closed(z0, 1n+Nat.add(k, d)), Th.Term.is_closed(z1, 1n+Nat.add(k, d))), Th.Term.is_closed(z2, 1n+Nat.add(k, d)), K.and.i(Th.Term.is_closed(z0, 1n+Nat.add(k, d)), Th.Term.is_closed(z1, 1n+Nat.add(k, d)), open_shut(z0, v, k, d, K.and.l(Th.Term.is_closed(Ev.Term.subst(z0, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d)), K.and.l(Bool.and(Th.Term.is_closed(Ev.Term.subst(z0, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d))), Th.Term.is_closed(Ev.Term.subst(z2, Con{v, Nil{}}, k), Nat.add(k, d)), h))), open_shut(z1, v, k, d, K.and.r(Th.Term.is_closed(Ev.Term.subst(z0, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d)), K.and.l(Bool.and(Th.Term.is_closed(Ev.Term.subst(z0, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d))), Th.Term.is_closed(Ev.Term.subst(z2, Con{v, Nil{}}, k), Nat.add(k, d)), h)))), open_shut(z2, v, k, d, K.and.r(Bool.and(Th.Term.is_closed(Ev.Term.subst(z0, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, k), Nat.add(k, d))), Th.Term.is_closed(Ev.Term.subst(z2, Con{v, Nil{}}, k), Nat.add(k, d)), h)))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.and.i(Bool.and(Th.Term.is_closed(z0, 1n+Nat.add(k, d)), Th.Term.is_closed(z1, 1n+Nat.add(2n+k, d))), Th.Term.is_closed(z2, 1n+Nat.add(k, d)), K.and.i(Th.Term.is_closed(z0, 1n+Nat.add(k, d)), Th.Term.is_closed(z1, 1n+Nat.add(2n+k, d)), open_shut(z0, v, k, d, K.and.l(Th.Term.is_closed(Ev.Term.subst(z0, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, 2n+k), Nat.add(2n+k, d)), K.and.l(Bool.and(Th.Term.is_closed(Ev.Term.subst(z0, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, 2n+k), Nat.add(2n+k, d))), Th.Term.is_closed(Ev.Term.subst(z2, Con{v, Nil{}}, k), Nat.add(k, d)), h))), open_shut(z1, v, 2n+k, d, K.and.r(Th.Term.is_closed(Ev.Term.subst(z0, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, 2n+k), Nat.add(2n+k, d)), K.and.l(Bool.and(Th.Term.is_closed(Ev.Term.subst(z0, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, 2n+k), Nat.add(2n+k, d))), Th.Term.is_closed(Ev.Term.subst(z2, Con{v, Nil{}}, k), Nat.add(k, d)), h)))), open_shut(z2, v, k, d, K.and.r(Bool.and(Th.Term.is_closed(Ev.Term.subst(z0, Con{v, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(z1, Con{v, Nil{}}, 2n+k), Nat.add(2n+k, d))), Th.Term.is_closed(Ev.Term.subst(z2, Con{v, Nil{}}, k), Nat.add(k, d)), h)))

# A typed term is closed under its context
# ----------------------------------------

def get_lt(G: List<&2, Bk.Term>, i: Nat, -A: Bk.Term, h: {Th.Ctx.get(G, i) == Some{A} : Maybe<Bk.Term>}) -> {Nat.is_lt(i, List.length(&2, Bk.Term, G)) == True{} : Bool}:
  match G i:
    case Nil{} i:
      LS.no_step({Nat.is_lt(i, 0n) == True{} : Bool}, A, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+j:
      get_lt(rest, j, A, h)

def shut(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, T>, +t1: Bk.Term, +e1: {t == t1 : Bk.Term}, +H: List<&2, Bk.Term>, +eH: {G == H : List<&2, Bk.Term>}, +Y: Bk.Term, +eY: {T == Y : Bk.Term}) -> {Th.Term.is_closed(t1, List.length(&2, Bk.Term, H)) == True{} : Bool}:
  match p:
    case TD.TypedD.var{+i, +A, +eg, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Var{i}, Equal.trans(Bk.Term, t1, t, Bk.Term.Var{i}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Th.Term.is_closed(_, List.length(&2, Bk.Term, H)) == True{} : Bool}
      get_lt(H, i, A, (%eH : {Th.Ctx.get(_, i) == Some{A} : Maybe<Bk.Term>}; eg))
    case TD.TypedD.conv{+U, +q, +c}:
      shut(ds, G, t, U, q, t1, e1, H, eH, U, {==})
    case TD.TypedD.ref{+k, +n, +D, +v, +o, +eg, +ec, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Ref{k}, Equal.trans(Bk.Term, t1, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Th.Term.is_closed(_, List.length(&2, Bk.Term, H)) == True{} : Bool}
      {==}
    case TD.TypedD.ann{+x, +pT, +px, +et}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Ann{x, Y}, Equal.trans(Bk.Term, t1, t, Bk.Term.Ann{x, Y}, Equal.sym(Bk.Term, t, t1, e1), (%eY : {t == Bk.Term.Ann{x, _} : Bk.Term}; et))) : {Th.Term.is_closed(_, List.length(&2, Bk.Term, H)) == True{} : Bool}
      K.and.i(Th.Term.is_closed(x, List.length(&2, Bk.Term, H)), Th.Term.is_closed(Y, List.length(&2, Bk.Term, H)), shut(ds, G, x, T, px, x, {==}, H, eH, Y, eY), shut(ds, G, T, Th.Term.T1(), pT, Y, eY, H, eH, Th.Term.T1(), {==}))
    case TD.TypedD.lett{+q, +v, +V, +f, +pv, +pd, +pf, +et}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Let{q, v, f}, Equal.trans(Bk.Term, t1, t, Bk.Term.Let{q, v, f}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Th.Term.is_closed(_, List.length(&2, Bk.Term, H)) == True{} : Bool}
      K.and.i(Th.Term.is_closed(v, List.length(&2, Bk.Term, H)), Th.Term.is_closed(f, 1n+List.length(&2, Bk.Term, H)), shut(ds, G, v, V, pv, v, {==}, H, eH, V, {==}), open_shut(f, v, 0n, List.length(&2, Bk.Term, H), shut(ds, G, Ev.Term.inst(f, v), T, pf, Ev.Term.inst(f, v), {==}, H, eH, Y, eY)))
    case TD.TypedD.typ{+g, +pg, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Typ{g}, Equal.trans(Bk.Term, t1, t, Bk.Term.Typ{g}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Th.Term.is_closed(_, List.length(&2, Bk.Term, H)) == True{} : Bool}
      shut(ds, G, g, Bk.Term.Enu{Th.Names.quans()}, pg, g, {==}, H, eH, Bk.Term.Enu{Th.Names.quans()}, {==})
    case TD.TypedD.min{+a, +b, +pa, +pb, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Min{a, b}, Equal.trans(Bk.Term, t1, t, Bk.Term.Min{a, b}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Th.Term.is_closed(_, List.length(&2, Bk.Term, H)) == True{} : Bool}
      K.and.i(Th.Term.is_closed(a, List.length(&2, Bk.Term, H)), Th.Term.is_closed(b, List.length(&2, Bk.Term, H)), shut(ds, G, a, Bk.Term.Enu{Th.Names.quans()}, pa, a, {==}, H, eH, Bk.Term.Enu{Th.Names.quans()}, {==}), shut(ds, G, b, Bk.Term.Enu{Th.Names.quans()}, pb, b, {==}, H, eH, Bk.Term.Enu{Th.Names.quans()}, {==}))
    case TD.TypedD.all{+q, +A, +B, +pA, +pB, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, t1, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Th.Term.is_closed(_, List.length(&2, Bk.Term, H)) == True{} : Bool}
      K.and.i(Th.Term.is_closed(A, List.length(&2, Bk.Term, H)), Th.Term.is_closed(B, List.length(&2, Bk.Term, Con{A, H})), shut(ds, G, A, Th.Term.kindof(q, Th.Term.T1()), pA, A, {==}, H, eH, Th.Term.kindof(q, Th.Term.T1()), {==}), shut(ds, Con{A, G}, B, Th.Term.T1(), pB, B, {==}, Con{A, H}, (%eH : {Con{A, G} == Con{A, _} : List<&2, Bk.Term>}; {==}), Th.Term.T1(), {==}))
    case TD.TypedD.lam{+q, +r, +A, +B, +f, +el, +pd, +pf, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Lam{q, f}, Equal.trans(Bk.Term, t1, t, Bk.Term.Lam{q, f}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Th.Term.is_closed(_, List.length(&2, Bk.Term, H)) == True{} : Bool}
      shut(ds, Con{A, G}, f, B, pf, f, {==}, Con{A, H}, (%eH : {Con{A, G} == Con{A, _} : List<&2, Bk.Term>}; {==}), B, {==})
    case TD.TypedD.app{+q, +f, +x, +A, +B, +pf, +px, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.App{q, f, x}, Equal.trans(Bk.Term, t1, t, Bk.Term.App{q, f, x}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Th.Term.is_closed(_, List.length(&2, Bk.Term, H)) == True{} : Bool}
      K.and.i(Th.Term.is_closed(f, List.length(&2, Bk.Term, H)), Th.Term.is_closed(x, List.length(&2, Bk.Term, H)), shut(ds, G, f, Bk.Term.All{q, A, B}, pf, f, {==}, H, eH, Bk.Term.All{q, A, B}, {==}), shut(ds, G, x, A, px, x, {==}, H, eH, A, {==}))
    case TD.TypedD.sig{+q, +A, +B, +g, +pA, +pB, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Sig{q, A, B}, Equal.trans(Bk.Term, t1, t, Bk.Term.Sig{q, A, B}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Th.Term.is_closed(_, List.length(&2, Bk.Term, H)) == True{} : Bool}
      K.and.i(Th.Term.is_closed(A, List.length(&2, Bk.Term, H)), Th.Term.is_closed(B, List.length(&2, Bk.Term, Con{A, H})), shut(ds, G, A, Th.Term.kindof(q, Bk.Term.Typ{g}), pA, A, {==}, H, eH, Th.Term.kindof(q, Bk.Term.Typ{g}), {==}), shut(ds, Con{A, G}, B, Bk.Term.Typ{Th.Term.up(g)}, pB, B, {==}, Con{A, H}, (%eH : {Con{A, G} == Con{A, _} : List<&2, Bk.Term>}; {==}), Bk.Term.Typ{Th.Term.up(g)}, {==}))
    case TD.TypedD.tup{+q, +a, +b, +A, +B, +pa, +pb, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Tup{q, a, b}, Equal.trans(Bk.Term, t1, t, Bk.Term.Tup{q, a, b}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Th.Term.is_closed(_, List.length(&2, Bk.Term, H)) == True{} : Bool}
      K.and.i(Th.Term.is_closed(a, List.length(&2, Bk.Term, H)), Th.Term.is_closed(b, List.length(&2, Bk.Term, H)), shut(ds, G, a, A, pa, a, {==}, H, eH, A, {==}), shut(ds, G, b, Ev.Term.inst(B, a), pb, b, {==}, H, eH, Ev.Term.inst(B, a), {==}))
    case TD.TypedD.prj{+q, +r, +h, +A, +B, +Q, +el, +ph, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Prj{h}, Equal.trans(Bk.Term, t1, t, Bk.Term.Prj{h}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Th.Term.is_closed(_, List.length(&2, Bk.Term, H)) == True{} : Bool}
      shut(ds, G, h, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Th.Term.at_pair(r, Q)}}, ph, h, {==}, H, eH, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Th.Term.at_pair(r, Q)}}, {==})
    case TD.TypedD.enu{+ks, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Enu{ks}, Equal.trans(Bk.Term, t1, t, Bk.Term.Enu{ks}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Th.Term.is_closed(_, List.length(&2, Bk.Term, H)) == True{} : Bool}
      {==}
    case TD.TypedD.lab{+k, +ks, +ek, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Lab{k}, Equal.trans(Bk.Term, t1, t, Bk.Term.Lab{k}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Th.Term.is_closed(_, List.length(&2, Bk.Term, H)) == True{} : Bool}
      {==}
    case TD.TypedD.mat{+q, +k, +ks, +h, +m, +Q, +el, +ek, +ph, +pm, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Mat{k, h, m}, Equal.trans(Bk.Term, t1, t, Bk.Term.Mat{k, h, m}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Th.Term.is_closed(_, List.length(&2, Bk.Term, H)) == True{} : Bool}
      K.and.i(Th.Term.is_closed(h, List.length(&2, Bk.Term, H)), Th.Term.is_closed(m, List.length(&2, Bk.Term, H)), shut(ds, G, h, Ev.Term.inst(Q, Bk.Term.Lab{k}), ph, h, {==}, H, eH, Ev.Term.inst(Q, Bk.Term.Lab{k}), {==}), shut(ds, G, m, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, k)}, Q}, pm, m, {==}, H, eH, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, k)}, Q}, {==}))
    case TD.TypedD.efq{+q, +Q, +el, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Efq{}, Equal.trans(Bk.Term, t1, t, Bk.Term.Efq{}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Th.Term.is_closed(_, List.length(&2, Bk.Term, H)) == True{} : Bool}
      {==}
    case TD.TypedD.eql{+a, +b, +A, +pA, +pa, +pb, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Eql{a, b, A}, Equal.trans(Bk.Term, t1, t, Bk.Term.Eql{a, b, A}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Th.Term.is_closed(_, List.length(&2, Bk.Term, H)) == True{} : Bool}
      K.and.i(Bool.and(Th.Term.is_closed(a, List.length(&2, Bk.Term, H)), Th.Term.is_closed(b, List.length(&2, Bk.Term, H))), Th.Term.is_closed(A, List.length(&2, Bk.Term, H)), K.and.i(Th.Term.is_closed(a, List.length(&2, Bk.Term, H)), Th.Term.is_closed(b, List.length(&2, Bk.Term, H)), shut(ds, G, a, A, pa, a, {==}, H, eH, A, {==}), shut(ds, G, b, A, pb, b, {==}, H, eH, A, {==})), shut(ds, G, A, Th.Term.T1(), pA, A, {==}, H, eH, Th.Term.T1(), {==}))
    case TD.TypedD.rfl{+a, +b, +A, +c, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Rfl{}, Equal.trans(Bk.Term, t1, t, Bk.Term.Rfl{}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Th.Term.is_closed(_, List.length(&2, Bk.Term, H)) == True{} : Bool}
      {==}
    case TD.TypedD.rwt{+e, +Q, +f, +a, +b, +A, +pe, +pQ, +pt, +pf, +et}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Rwt{e, Q, f}, Equal.trans(Bk.Term, t1, t, Bk.Term.Rwt{e, Q, f}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Th.Term.is_closed(_, List.length(&2, Bk.Term, H)) == True{} : Bool}
      K.and.i(Bool.and(Th.Term.is_closed(e, List.length(&2, Bk.Term, H)), Th.Term.is_closed(Q, List.length(&2, Bk.Term, Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, H}}))), Th.Term.is_closed(f, List.length(&2, Bk.Term, H)), K.and.i(Th.Term.is_closed(e, List.length(&2, Bk.Term, H)), Th.Term.is_closed(Q, List.length(&2, Bk.Term, Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, H}})), shut(ds, G, e, Bk.Term.Eql{a, b, A}, pe, e, {==}, H, eH, Bk.Term.Eql{a, b, A}, {==}), shut(ds, Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}}, Q, Th.Term.T1(), pQ, Q, {==}, Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, H}}, (%eH : {Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}} == Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, _}} : List<&2, Bk.Term>}; {==}), Th.Term.T1(), {==})), shut(ds, G, f, Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), a), pf, f, {==}, H, eH, Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), a), {==}))

# The sides of an equation
# ------------------------

type Sides<-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -A: Bk.Term> is Data:
  Sides{pa: TD.TypedD<ds, Nil{}, a, A>, pb: TD.TypedD<ds, Nil{}, b, A>}

def kinds_apart(-G: Type, -t: Bk.Term, -X: Bk.Term, -Y: Bk.Term, ex: {t == X : Bk.Term}, ey: {t == Y : Bk.Term}, h: {Nat.is_eq(RC.kind(X), RC.kind(Y)) == False{} : Bool}, r: {Nat.is_eq(RC.kind(Y), RC.kind(Y)) == True{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Nat.is_eq(RC.kind(X), RC.kind(Y)), False{}, (%ex : {True{} == Nat.is_eq(RC.kind(_), RC.kind(Y)) : Bool}; %Equal.sym(Bk.Term, t, Y, ey) : {True{} == Nat.is_eq(RC.kind(_), RC.kind(Y)) : Bool}; Equal.sym(Bool, Nat.is_eq(RC.kind(Y), RC.kind(Y)), True{}, r)), h))

# the parts of an equation have its type
def sides(-ds: List<&2, Bk.Def>, +t: Bk.Term, -U: Bk.Term, p: TD.TypedD<ds, Nil{}, t, U>, +a: Bk.Term, +b: Bk.Term, +A: Bk.Term, +e: {t == Bk.Term.Eql{a, b, A} : Bk.Term}) -> Sides<ds, a, b, A>:
  match p:
    case TD.TypedD.var{+j, +A1, +eg, +et, +eT}:
      V.nil_get(Sides<ds, a, b, A>, j, A1, eg)
    case TD.TypedD.ref{+rk, +rn, +rD, +rv, +ro, +reg, +rec, +ret, +reT}:
      kinds_apart(Sides<ds, a, b, A>, t, Bk.Term.Ref{rk}, Bk.Term.Eql{a, b, A}, ret, e, {==}, {==})
    case TD.TypedD.ann{+rx, +rpT, +rpx, +ret}:
      kinds_apart(Sides<ds, a, b, A>, t, Bk.Term.Ann{rx, U}, Bk.Term.Eql{a, b, A}, ret, e, {==}, {==})
    case TD.TypedD.lett{+rq, +rv, +rV, +rf, +rpv, +rpd, +rpf, +ret}:
      kinds_apart(Sides<ds, a, b, A>, t, Bk.Term.Let{rq, rv, rf}, Bk.Term.Eql{a, b, A}, ret, e, {==}, {==})
    case TD.TypedD.typ{+rg, +rpg, +ret, +reT}:
      kinds_apart(Sides<ds, a, b, A>, t, Bk.Term.Typ{rg}, Bk.Term.Eql{a, b, A}, ret, e, {==}, {==})
    case TD.TypedD.min{+ra, +rb, +rpa, +rpb, +ret, +reT}:
      kinds_apart(Sides<ds, a, b, A>, t, Bk.Term.Min{ra, rb}, Bk.Term.Eql{a, b, A}, ret, e, {==}, {==})
    case TD.TypedD.all{+rq, +rA, +rB, +rpA, +rpB, +ret, +reT}:
      kinds_apart(Sides<ds, a, b, A>, t, Bk.Term.All{rq, rA, rB}, Bk.Term.Eql{a, b, A}, ret, e, {==}, {==})
    case TD.TypedD.lam{+rq, +rr, +rA, +rB, +rf, +rel, +rpd, +rpf, +ret, +reT}:
      kinds_apart(Sides<ds, a, b, A>, t, Bk.Term.Lam{rq, rf}, Bk.Term.Eql{a, b, A}, ret, e, {==}, {==})
    case TD.TypedD.app{+rq, +rf, +rx, +rA, +rB, +rpf, +rpx, +ret, +reT}:
      kinds_apart(Sides<ds, a, b, A>, t, Bk.Term.App{rq, rf, rx}, Bk.Term.Eql{a, b, A}, ret, e, {==}, {==})
    case TD.TypedD.sig{+rq, +rA, +rB, +rg, +rpA, +rpB, +ret, +reT}:
      kinds_apart(Sides<ds, a, b, A>, t, Bk.Term.Sig{rq, rA, rB}, Bk.Term.Eql{a, b, A}, ret, e, {==}, {==})
    case TD.TypedD.tup{+rq, +ra, +rb, +rA, +rB, +rpa, +rpb, +ret, +reT}:
      kinds_apart(Sides<ds, a, b, A>, t, Bk.Term.Tup{rq, ra, rb}, Bk.Term.Eql{a, b, A}, ret, e, {==}, {==})
    case TD.TypedD.prj{+rq, +rr, +rh, +rA, +rB, +rQ, +rel, +rph, +ret, +reT}:
      kinds_apart(Sides<ds, a, b, A>, t, Bk.Term.Prj{rh}, Bk.Term.Eql{a, b, A}, ret, e, {==}, {==})
    case TD.TypedD.enu{+rks, +ret, +reT}:
      kinds_apart(Sides<ds, a, b, A>, t, Bk.Term.Enu{rks}, Bk.Term.Eql{a, b, A}, ret, e, {==}, {==})
    case TD.TypedD.lab{+rk, +rks, +rek, +ret, +reT}:
      kinds_apart(Sides<ds, a, b, A>, t, Bk.Term.Lab{rk}, Bk.Term.Eql{a, b, A}, ret, e, {==}, {==})
    case TD.TypedD.mat{+rq, +rk, +rks, +rh, +rm, +rQ, +rel, +rek, +rph, +rpm, +ret, +reT}:
      kinds_apart(Sides<ds, a, b, A>, t, Bk.Term.Mat{rk, rh, rm}, Bk.Term.Eql{a, b, A}, ret, e, {==}, {==})
    case TD.TypedD.efq{+rq, +rQ, +rel, +ret, +reT}:
      kinds_apart(Sides<ds, a, b, A>, t, Bk.Term.Efq{}, Bk.Term.Eql{a, b, A}, ret, e, {==}, {==})
    case TD.TypedD.eql{+ra, +rb, +rA, +rpA, +rpa, +rpb, +ret, +reT}:
      +q = {Equal.trans(Bk.Term, Bk.Term.Eql{ra, rb, rA}, t, Bk.Term.Eql{a, b, A}, Equal.sym(Bk.Term, t, Bk.Term.Eql{ra, rb, rA}, ret), e) : {Bk.Term.Eql{ra, rb, rA} == Bk.Term.Eql{a, b, A} : Bk.Term}}
      %Equal.cong(Bk.Term, Bk.Term, s => RC.Eql.a(s), Bk.Term.Eql{ra, rb, rA}, Bk.Term.Eql{a, b, A}, q) : Sides<ds, _, b, A>
      %Equal.cong(Bk.Term, Bk.Term, s => RC.Eql.b(s), Bk.Term.Eql{ra, rb, rA}, Bk.Term.Eql{a, b, A}, q) : Sides<ds, ra, _, A>
      %Equal.cong(Bk.Term, Bk.Term, s => RC.Eql.T(s), Bk.Term.Eql{ra, rb, rA}, Bk.Term.Eql{a, b, A}, q) : Sides<ds, ra, rb, _>
      Sides{rpa, rpb}
    case TD.TypedD.rfl{+ra, +rb, +rA, +rc, +ret, +reT}:
      kinds_apart(Sides<ds, a, b, A>, t, Bk.Term.Rfl{}, Bk.Term.Eql{a, b, A}, ret, e, {==}, {==})
    case TD.TypedD.rwt{+re, +rQ, +rf, +ra, +rb, +rA, +rpe, +rpQ, +rpt, +rpf, +ret}:
      kinds_apart(Sides<ds, a, b, A>, t, Bk.Term.Rwt{re, rQ, rf}, Bk.Term.Eql{a, b, A}, ret, e, {==}, {==})
    case TD.TypedD.conv{+U1, +p1, +c1}:
      sides(ds, t, U1, p1, a, b, A, e)

# the codomain of a function type is a type
def codomain(-ds: List<&2, Bk.Def>, +t: Bk.Term, -U: Bk.Term, p: TD.TypedD<ds, Nil{}, t, U>, +q: Bk.Quan, +D: Bk.Term, +C: Bk.Term, +e: {t == Bk.Term.All{q, D, C} : Bk.Term}) -> TD.TypedD<ds, Con{D, Nil{}}, C, Th.Term.T1()>:
  match p:
    case TD.TypedD.var{+j, +A1, +eg, +et, +eT}:
      V.nil_get(TD.TypedD<ds, Con{D, Nil{}}, C, Th.Term.T1()>, j, A1, eg)
    case TD.TypedD.ref{+rk, +rn, +rD, +rv, +ro, +reg, +rec, +ret, +reT}:
      kinds_apart(TD.TypedD<ds, Con{D, Nil{}}, C, Th.Term.T1()>, t, Bk.Term.Ref{rk}, Bk.Term.All{q, D, C}, ret, e, {==}, {==})
    case TD.TypedD.ann{+rx, +rpT, +rpx, +ret}:
      kinds_apart(TD.TypedD<ds, Con{D, Nil{}}, C, Th.Term.T1()>, t, Bk.Term.Ann{rx, U}, Bk.Term.All{q, D, C}, ret, e, {==}, {==})
    case TD.TypedD.lett{+rq, +rv, +rV, +rf, +rpv, +rpd, +rpf, +ret}:
      kinds_apart(TD.TypedD<ds, Con{D, Nil{}}, C, Th.Term.T1()>, t, Bk.Term.Let{rq, rv, rf}, Bk.Term.All{q, D, C}, ret, e, {==}, {==})
    case TD.TypedD.typ{+rg, +rpg, +ret, +reT}:
      kinds_apart(TD.TypedD<ds, Con{D, Nil{}}, C, Th.Term.T1()>, t, Bk.Term.Typ{rg}, Bk.Term.All{q, D, C}, ret, e, {==}, {==})
    case TD.TypedD.min{+ra, +rb, +rpa, +rpb, +ret, +reT}:
      kinds_apart(TD.TypedD<ds, Con{D, Nil{}}, C, Th.Term.T1()>, t, Bk.Term.Min{ra, rb}, Bk.Term.All{q, D, C}, ret, e, {==}, {==})
    case TD.TypedD.all{+rq, +rA, +rB, +rpA, +rpB, +ret, +reT}:
      +i = {Equal.trans(Bk.Term, Bk.Term.All{rq, rA, rB}, t, Bk.Term.All{q, D, C}, Equal.sym(Bk.Term, t, Bk.Term.All{rq, rA, rB}, ret), e) : {Bk.Term.All{rq, rA, rB} == Bk.Term.All{q, D, C} : Bk.Term}}
      %Equal.cong(Bk.Term, Bk.Term, s => RC.All.A(s), Bk.Term.All{rq, rA, rB}, Bk.Term.All{q, D, C}, i) : TD.TypedD<ds, Con{_, Nil{}}, C, Th.Term.T1()>
      %Equal.cong(Bk.Term, Bk.Term, s => RC.All.B(s), Bk.Term.All{rq, rA, rB}, Bk.Term.All{q, D, C}, i) : TD.TypedD<ds, Con{rA, Nil{}}, _, Th.Term.T1()>
      rpB
    case TD.TypedD.lam{+rq, +rr, +rA, +rB, +rf, +rel, +rpd, +rpf, +ret, +reT}:
      kinds_apart(TD.TypedD<ds, Con{D, Nil{}}, C, Th.Term.T1()>, t, Bk.Term.Lam{rq, rf}, Bk.Term.All{q, D, C}, ret, e, {==}, {==})
    case TD.TypedD.app{+rq, +rf, +rx, +rA, +rB, +rpf, +rpx, +ret, +reT}:
      kinds_apart(TD.TypedD<ds, Con{D, Nil{}}, C, Th.Term.T1()>, t, Bk.Term.App{rq, rf, rx}, Bk.Term.All{q, D, C}, ret, e, {==}, {==})
    case TD.TypedD.sig{+rq, +rA, +rB, +rg, +rpA, +rpB, +ret, +reT}:
      kinds_apart(TD.TypedD<ds, Con{D, Nil{}}, C, Th.Term.T1()>, t, Bk.Term.Sig{rq, rA, rB}, Bk.Term.All{q, D, C}, ret, e, {==}, {==})
    case TD.TypedD.tup{+rq, +ra, +rb, +rA, +rB, +rpa, +rpb, +ret, +reT}:
      kinds_apart(TD.TypedD<ds, Con{D, Nil{}}, C, Th.Term.T1()>, t, Bk.Term.Tup{rq, ra, rb}, Bk.Term.All{q, D, C}, ret, e, {==}, {==})
    case TD.TypedD.prj{+rq, +rr, +rh, +rA, +rB, +rQ, +rel, +rph, +ret, +reT}:
      kinds_apart(TD.TypedD<ds, Con{D, Nil{}}, C, Th.Term.T1()>, t, Bk.Term.Prj{rh}, Bk.Term.All{q, D, C}, ret, e, {==}, {==})
    case TD.TypedD.enu{+rks, +ret, +reT}:
      kinds_apart(TD.TypedD<ds, Con{D, Nil{}}, C, Th.Term.T1()>, t, Bk.Term.Enu{rks}, Bk.Term.All{q, D, C}, ret, e, {==}, {==})
    case TD.TypedD.lab{+rk, +rks, +rek, +ret, +reT}:
      kinds_apart(TD.TypedD<ds, Con{D, Nil{}}, C, Th.Term.T1()>, t, Bk.Term.Lab{rk}, Bk.Term.All{q, D, C}, ret, e, {==}, {==})
    case TD.TypedD.mat{+rq, +rk, +rks, +rh, +rm, +rQ, +rel, +rek, +rph, +rpm, +ret, +reT}:
      kinds_apart(TD.TypedD<ds, Con{D, Nil{}}, C, Th.Term.T1()>, t, Bk.Term.Mat{rk, rh, rm}, Bk.Term.All{q, D, C}, ret, e, {==}, {==})
    case TD.TypedD.efq{+rq, +rQ, +rel, +ret, +reT}:
      kinds_apart(TD.TypedD<ds, Con{D, Nil{}}, C, Th.Term.T1()>, t, Bk.Term.Efq{}, Bk.Term.All{q, D, C}, ret, e, {==}, {==})
    case TD.TypedD.eql{+ra, +rb, +rA, +rpA, +rpa, +rpb, +ret, +reT}:
      kinds_apart(TD.TypedD<ds, Con{D, Nil{}}, C, Th.Term.T1()>, t, Bk.Term.Eql{ra, rb, rA}, Bk.Term.All{q, D, C}, ret, e, {==}, {==})
    case TD.TypedD.rfl{+ra, +rb, +rA, +rc, +ret, +reT}:
      kinds_apart(TD.TypedD<ds, Con{D, Nil{}}, C, Th.Term.T1()>, t, Bk.Term.Rfl{}, Bk.Term.All{q, D, C}, ret, e, {==}, {==})
    case TD.TypedD.rwt{+re, +rQ, +rf, +ra, +rb, +rA, +rpe, +rpQ, +rpt, +rpf, +ret}:
      kinds_apart(TD.TypedD<ds, Con{D, Nil{}}, C, Th.Term.T1()>, t, Bk.Term.Rwt{re, rQ, rf}, Bk.Term.All{q, D, C}, ret, e, {==}, {==})
    case TD.TypedD.conv{+U1, +p1, +c1}:
      codomain(ds, t, U1, p1, q, D, C, e)

# the proof of the equation at the arguments, and the sides
type Shown<-ds: List<&2, Bk.Def>, -t: Bk.Term, -a: Bk.Term, -b: Bk.Term, -A: Bk.Term> is Data:
  Shown{p: TD.TypedD<ds, Nil{}, t, Bk.Term.Eql{a, b, A}>, s: Sides<ds, a, b, A>}

def shown(+ds: List<&2, Bk.Def>, xs: List<&2, Ev.Arg>, +t: Bk.Term, +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, t, T>, +pT: TD.TypedD<ds, Nil{}, T, Th.Term.T1()>, +a: Bk.Term, +b: Bk.Term, +A: Bk.Term, at: Rw.Equation.At(ds, xs, T, a, b, A)) -> Shown<ds, Ev.Term.spine(xs, t), a, b, A>:
  match xs:
    case Nil{}:
      +e = at
      Shown{(%e : TD.TypedD<ds, Nil{}, t, _>; p), sides(ds, T, Th.Term.T1(), pT, a, b, A, e)}
    case Con{Ev.Arg{+q, +x}, +rest}:
      match at:
        case (+D, at1):
          match at1:
            case (+C, at2):
              match at2:
                case (+e, at3):
                  match at3:
                    case (+px, more):
                      shown(ds, rest, Bk.Term.App{q, t, x}, Ev.Term.inst(C, x), TD.TypedD.app{q, t, x, D, C, (%e : TD.TypedD<ds, Nil{}, t, _>; p), px, {==}, {==}},
        TO.typed_inst(ds, Nil{}, D, x, C, Th.Term.T1(), codomain(ds, T, Th.Term.T1(), pT, q, D, C, e), px), a, b, A, more)

def arg_good(q: Bk.Quan, +ds: List<&2, Bk.Def>, +x: Bk.Term, h: Rw.Arg.Live(q, ds, x)) -> {Bool.and(Th.Term.is_closed(x, 0n), Al.Quan.when(q, Al.Term.alive(x, ds, Nil{}))) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      K.and.i(Th.Term.is_closed(x, 0n), True{}, h, {==})
    case Bk.Quan.Q1{}:
      RL.live.good(ds, x, h)
    case Bk.Quan.Q2{}:
      RL.live.good(ds, x, h)

def args_good(+ds: List<&2, Bk.Def>, xs: List<&2, Ev.Arg>, h: Rw.Args.are_live(ds, xs)) -> {RL.Args.good(xs, ds) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ev.Arg{+q, +x}, +rest}:
      match h:
        case (h1, h2):
          K.and.i(Bool.and(Th.Term.is_closed(x, 0n), Al.Quan.when(q, Al.Term.alive(x, ds, Nil{}))), RL.Args.good(rest, ds), arg_good(q, ds, x, h1), args_good(ds, rest, h2))

# Runs
# ----

def Got(m: Maybe<Bk.Term>, d: Bk.Term) -> Bk.Term:
  match m:
    case Some{t}:
      t
    case None{}:
      d

def run_none(n: Nat, +ds: List<&2, Bk.Def>, -u: Bk.Term, -G: Type, h: {Ev.Eval.run(n, ds, None{}) == Some{u} : Maybe<Bk.Term>}) -> G:
  match n:
    case 0n:
      LS.no_step(G, u, h)
    case 1n+m:
      LS.no_step(G, u, h)

def run_typed(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, t, T>) -> TD.TypedD<ds, Nil{}, u, T>:
  match r:
    case MF.Run.refl{e}:
      %e : TD.TypedD<ds, Nil{}, _, T>
      p
    case MF.Run.step{+m, s, +rest}:
      run_typed(ds, book, m, u, rest, T, RT.keep(ds, book, Nil{}, t, T, p, T, {==}, m, s))

def eq_right(-ds: List<&2, Bk.Def>, +t: Bk.Term, -u: Bk.Term, e: {t == u : Bk.Term}) -> TD.ConvD<ds, t, u>:
  %e : TD.ConvD<ds, t, _>
  TD.ConvD.refl(ds, t)

# what a run of Eval from t to u keeps
type Ran<-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, -T: Bk.Term> is Data:
  Ran{c: TD.ConvD<ds, t, u>, p: TD.TypedD<ds, Nil{}, u, T>}

def ran.next(+ds: List<&2, Bk.Def>, -t: Bk.Term, +v: Bk.Term, -u: Bk.Term, -T: Bk.Term, +r: MF.Run<ds, t, v>, x: Ran<ds, v, u, T>) -> Ran<ds, t, u, T>:
  match x:
    case Ran{c, p}:
      Ran{RC.conv(ds, t, v, u, TD.ConvD{v, r, MF.Run.refl{{==}}}, c), p}

def ran.at(m: Maybe<Bk.Term>, -t: Bk.Term, -u: Bk.Term, +n: Nat, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, t, T>, red: @+v: Bk.Term -> {m == Some{v} : Maybe<Bk.Term>} -> Th.Pars<ds, t, v>, kl: @+v: Bk.Term -> {m == Some{v} : Maybe<Bk.Term>} -> {Cl.Term.is_live(ds, v) == True{} : Bool}, h: {Ev.Eval.run(n, ds, m) == Some{u} : Maybe<Bk.Term>}, rec: @+v: Bk.Term -> @p: TD.TypedD<ds, Nil{}, v, T> -> @l: {Cl.Term.is_live(ds, v) == True{} : Bool} -> @h: {Ev.Eval.run(n, ds, Some{v}) == Some{u} : Maybe<Bk.Term>} -> Ran<ds, v, u, T>) -> Ran<ds, t, u, T>:
  match m:
    case None{}:
      run_none(n, ds, u, Ran<ds, t, u, T>, h)
    case Some{+v}:
      +r = {MF.Run.of(ds, t, v, red(v, {==})) : MF.Run<ds, t, v>}
      ran.next(ds, t, v, u, T, r, rec(v, run_typed(ds, book, t, v, r, T, p), kl(v, {==}), h))

def ran(n: Nat, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +t: Bk.Term, -u: Bk.Term, +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, t, T>, +l: {Cl.Term.is_live(ds, t) == True{} : Bool}, h: {Ev.Eval.run(n, ds, Some{t}) == Some{u} : Maybe<Bk.Term>}) -> Ran<ds, t, u, T>:
  match n:
    case 0n:
      +e = {Equal.cong(Maybe<Bk.Term>, Bk.Term, m => Got(m, t), Some{t}, Some{u}, h) : {t == u : Bk.Term}}
      Ran{eq_right(ds, t, u, e), (%e : TD.TypedD<ds, Nil{}, _, T>; p)}
    case 1n++m:
      ran.at(Ev.Eval.step(ds, t), t, u, m, ds, book, live, T, p, v => e => RR.reduces()(ds, live, t, v, e), v => e => RL.keeps_live()(ds, live, t, v, l, e), h, v => p1 => l1 => h1 => ran(m, ds, book, live, v, u, T, p1, l1, h1))

# the end of a run is a value
type Ended<-ds: List<&2, Bk.Def>, -t: Bk.Term, -T: Bk.Term> is Data:
  Ended{n: Nat, w: Bk.Term, e: {Ev.Eval.steps(n, ds, t) == Some{w} : Maybe<Bk.Term>}, c: TD.ConvD<ds, t, w>, p: TD.TypedD<ds, Nil{}, w, T>, v: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}}

def ended.of(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -t: Bk.Term, +T: Bk.Term, +n: Nat, +w: Bk.Term, e: {Ev.Eval.steps(n, ds, t) == Some{w} : Maybe<Bk.Term>}, h: {Ev.Eval.step(ds, w) == None{} : Maybe<Bk.Term>}, r: Ran<ds, t, w, T>) -> Ended<ds, t, T>:
  match r:
    case Ran{c, +p}:
      Ended{n, w, e, c, p, V.value()(ds, book, live, w, T, p, h)}

def End(+ds: List<&2, Bk.Def>, +t: Bk.Term) -> Type:
  Sigma<Nat, n => Sigma<Bk.Term, u => Sigma<{Ev.Eval.steps(n, ds, t) == Some{u} : Maybe<Bk.Term>}, _ => {Ev.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}>>>

def ended(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +t: Bk.Term, +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, t, T>, +l: {Cl.Term.is_live(ds, t) == True{} : Bool}, x: End(ds, t)) -> Ended<ds, t, T>:
  match x:
    case (+n, y):
      match y:
        case (+w, z):
          match z:
            case (+e, h):
              ended.of(ds, book, live, t, T, n, w, e, h, ran(n, ds, book, live, t, w, T, p, l, e))

# The law
# -------

def conv_mid(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, -u: Bk.Term, -w: Bk.Term, +cab: TD.ConvD<ds, a, b>, cu: TD.ConvD<ds, a, u>, cw: TD.ConvD<ds, b, w>) -> TD.ConvD<ds, u, w>:
  RC.conv(ds, u, a, w, TD.ConvD.sym(ds, a, u, cu), RC.conv(ds, a, b, w, cab, cw))

def follows.of(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +a: Bk.Term, +b: Bk.Term, +A: Bk.Term, +u: Bk.Term, +plain: {Sv.Term.is_plain(u) == True{} : Bool}, +cab: TD.ConvD<ds, a, b>, x: Ran<ds, a, u, A>, y: Ended<ds, b, A>) -> Rw.Runs(ds, b, u):
  match x y:
    case Ran{cu, pu} Ended{+m, +w, e, cw, pw, vw}:
      (m, (%{canon(u, ds, book, live, plain)(w, A, pu, pw, vw, TD.ConvD.sym(ds, u, w, conv_mid(ds, a, b, u, w, cab, cu, cw))) : {w == u : Bk.Term}} : {Ev.Eval.steps(m, ds, b) == Some{_} : Maybe<Bk.Term>}; e))

def follows.at(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +a: Bk.Term, +b: Bk.Term, +A: Bk.Term, +pa: TD.TypedD<ds, Nil{}, a, A>, +la: {Cl.Term.is_live(ds, a) == True{} : Bool}, +cab: TD.ConvD<ds, a, b>, +u: Bk.Term, +plain: {Sv.Term.is_plain(u) == True{} : Bool}, y: Ended<ds, b, A>, r: Rw.Runs(ds, a, u)) -> Rw.Runs(ds, b, u):
  match r:
    case (+n, e):
      follows.of(ds, book, live, a, b, A, u, plain, cab, ran(n, ds, book, live, a, u, A, pa, la, e), y)

def follows(halts: En.Claim.halts(), +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +a: Bk.Term, +b: Bk.Term, +A: Bk.Term, +pa: TD.TypedD<ds, Nil{}, a, A>, +pb: TD.TypedD<ds, Nil{}, b, A>, +la: {Cl.Term.is_live(ds, a) == True{} : Bool}, +lb: {Cl.Term.is_live(ds, b) == True{} : Bool}, +cab: TD.ConvD<ds, a, b>, +u: Bk.Term, +plain: {Sv.Term.is_plain(u) == True{} : Bool}) -> Rw.Follows(ds, a, b, u):
  r => follows.at(ds, book, live, a, b, A, pa, la, cab, u, plain, ended(ds, book, live, b, A, pb, lb, halts(ds, live, short, b, lb)), r)

def conv_snd(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -w: Bk.Term, x: Sigma<{w == Bk.Term.Rfl{} : Bk.Term}, _ => Th.Conv<ds, a, b>>) -> TD.ConvD<ds, a, b>:
  match x:
    case (z, c):
      TD.ConvD.of(ds, a, b, c)

def sides_conv(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +a: Bk.Term, +b: Bk.Term, +A: Bk.Term, -t: Bk.Term, y: Ended<ds, t, Bk.Term.Eql{a, b, A}>) -> TD.ConvD<ds, a, b>:
  match y:
    case Ended{n, +w, e, c, p, v}:
      conv_snd(ds, a, b, w, VF.equation()(ds, book, live, w, a, b, A, p, v))

def one_result.of(h1: En.Claim.halts(), h2: En.Claim.halts(), h3: En.Claim.halts(), +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +t: Bk.Term, +lt: {Cl.Term.is_live(ds, t) == True{} : Bool}, +a: Bk.Term, +b: Bk.Term, +A: Bk.Term, +la: {Cl.Term.is_live(ds, a) == True{} : Bool}, +lb: {Cl.Term.is_live(ds, b) == True{} : Bool}, +u: Bk.Term, +plain: {Sv.Term.is_plain(u) == True{} : Bool}, x: Shown<ds, t, a, b, A>) -> Sigma<Rw.Follows(ds, a, b, u), _ => Rw.Follows(ds, b, a, u)>:
  match x:
    case Shown{+p, s}:
      match s:
        case Sides{+pa, +pb}:
          +cab = {sides_conv(ds, book, live, a, b, A, t, ended(ds, book, live, t, Bk.Term.Eql{a, b, A}, p, lt, h1(ds, live, short, t, lt))) : TD.ConvD<ds, a, b>}
          (follows(h2, ds, book, live, short, a, b, A, pa, pb, la, lb, cab, u, plain), follows(h3, ds, book, live, short, b, a, A, pb, pa, lb, la, TD.ConvD.sym(ds, a, b, cab), u, plain))

def has_index.if(b: Bool, m: Maybe<&2, Nat>, -d0: Bk.Def, -g: Maybe<Bk.Def>, -d: Bk.Def, e: {Ev.Book.get.if(b, d0, g) == Some{d} : Maybe<Bk.Def>}, r: @e: {g == Some{d} : Maybe<Bk.Def>} -> {K.Maybe.is(Nat, m) == True{} : Bool}) -> {K.Maybe.is(Nat, Lv.Book.index.if(b, m)) == True{} : Bool}:
  match b m:
    case True{} _:
      {==}
    case False{} Some{_}:
      {==}
    case False{} None{}:
      r(e)

def has_index(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -d: Bk.Def, e: {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}) -> {Al.Book.has(ds, k) == True{} : Bool}:
  match ds:
    case Nil{}:
      RL.get.none({False{} == True{} : Bool}, d, e)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      has_index.if(Sd.Name.is_eq(n, k), Lv.Book.index(rest, k), Bk.Def{n, T, v, o}, Ev.Book.get(rest, k), d, e, i => has_index(rest, k, d, i))

def call_good(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -d: Bk.Def, e: {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}) -> {RL.Term.good(Bk.Term.Ref{k}, ds) == True{} : Bool}:
  has_index(ds, k, d, e)

def def_shown(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, +has: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}, +xs: List<&2, Ev.Arg>, +a: Bk.Term, +b: Bk.Term, +A: Bk.Term, at: Rw.Equation.At(ds, xs, T, a, b, A), x: RT.Both<ds, T, v>) -> Shown<ds, Ev.Term.spine(xs, Bk.Term.Ref{k}), a, b, A>:
  match x:
    case RT.Both{+pT, pv}:
      shown(ds, xs, Bk.Term.Ref{k}, T, TD.TypedD.ref{k, n, T, v, o, has, shut(ds, Nil{}, T, Th.Term.T1(), pT, T, {==}, Nil{}, {==}, Th.Term.T1(), {==}), {==}, {==}}, pT, a, b, A, at)

# Claim.one_result, from three copies of the claim that each run ends
def one_result(h1: En.Claim.halts(), h2: En.Claim.halts(), h3: En.Claim.halts()) -> Rw.Claim.one_result():
  +ds => +book => +live => +short => +k => +n => +T => +v => +o => +has => +xs => +args => +a => +b => +A => +at => +la => +lb => +u => +plain =>
    one_result.of(h1, h2, h3, ds, book, live, short, Ev.Term.spine(xs, Bk.Term.Ref{k}), RL.good.live(ds, Ev.Term.spine(xs, Bk.Term.Ref{k}), RL.good.spine(xs, Bk.Term.Ref{k}, ds, call_good(ds, k, Bk.Def{n, T, v, o}, has), args_good(ds, xs, args))), a, b, A, la, lb, u, plain,
      def_shown(ds, book, live, k, n, T, v, o, has, xs, a, b, A, at, RT.looked(ds, ds, book, k, Bk.Def{n, T, v, o}, has)))
