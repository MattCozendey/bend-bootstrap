# Build: the halts of a found session main, and a main of no function (O3b, piece 4)
# ===================================================================================
#
# A session main (F.Ends.defs with False) halts at a state that is no Do (README 1.3). The compiler uses Code.whole for it
# only where the state's arms Nil and Con are those of a list of bytes (F.Halt.ok), so the pairs that unbytes reads there
# are of Q1 (SameSig, as in ./whole_q1.bend). A main of no function type: %main has the codomain Efq, at which no pair is
# typed. Both read only the pairs and labels that unbytes reads, by the typing of a pair (no value is needed).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Program/impl.bend as Pg
import ../../../Theory/swaps.bend as Sw
import ../../../Theory/claims.bend as Cl
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/typed_data.bend as TD
import ../../Facts/impl.bend as F
import ../../Naive/proofs/bytes.bend as By
import ./whole_bytes.bend as B
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Theory/proofs/run_type_conv.bend as RC
import ../../../Theory/proofs/run_type_fits.bend as RF
import ../../../Theory/proofs/run_type_gen.bend as RG
import ../../../Theory/proofs/run_rewrite.bend as RW
import ../../../Theory/proofs/swap_main.bend as SM
import ../../../Shared/proofs/kit.bend as K
import ./whole_halt.bend as H

# A pair
# ------

type Head<-u: Bk.Term> is Data:
  Head{q: Bk.Quan, a: Bk.Term, b: Bk.Term, e: {u == Bk.Term.Tup{q, a, b} : Bk.Term}}

def no_some(-X: Type, -o: List<&2, Word(8n)>, h: {None{} == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> X:
  K.ff(X, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{o}, h))

# what unbytes reads, of the whole of nf u, is a pair: so u is one
def pair(u: Bk.Term, -o: List<&2, Word(8n)>, h: {Pg.Program.unbytes(B.Term.whole(By.nf(u))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> Head<u>:
  match u:
    case Bk.Term.Tup{+q, +a, +b}:
      Head{q, a, b, {==}}
    case Bk.Term.Lab{_}:
      no_some(Head<u>, o, h)
    case Bk.Term.Rfl{}:
      no_some(Head<u>, o, h)
    case Bk.Term.Var{_}:
      no_some(Head<u>, o, h)
    case Bk.Term.Ref{_}:
      no_some(Head<u>, o, h)
    case Bk.Term.Ann{_, _}:
      no_some(Head<u>, o, h)
    case Bk.Term.Let{_, _, _}:
      no_some(Head<u>, o, h)
    case Bk.Term.Typ{_}:
      no_some(Head<u>, o, h)
    case Bk.Term.Min{_, _}:
      no_some(Head<u>, o, h)
    case Bk.Term.All{_, _, _}:
      no_some(Head<u>, o, h)
    case Bk.Term.Lam{_, _}:
      no_some(Head<u>, o, h)
    case Bk.Term.App{_, _, _}:
      no_some(Head<u>, o, h)
    case Bk.Term.Sig{_, _, _}:
      no_some(Head<u>, o, h)
    case Bk.Term.Prj{_}:
      no_some(Head<u>, o, h)
    case Bk.Term.Enu{_}:
      no_some(Head<u>, o, h)
    case Bk.Term.Mat{_, _, _}:
      no_some(Head<u>, o, h)
    case Bk.Term.Efq{}:
      no_some(Head<u>, o, h)
    case Bk.Term.Eql{_, _, _}:
      no_some(Head<u>, o, h)
    case Bk.Term.Rwt{_, _, _}:
      no_some(Head<u>, o, h)

# Efq
# ---

def Is.efq(t: Bk.Term) -> Type:
  match t:
    case Bk.Term.Efq{}:
      Unit
    case _:
      Empty

def inv_efq(-ds: List<&2, Bk.Def>, -u: Bk.Term, p: Th.Par<ds, Bk.Term.Efq{}, u>) -> {u == Bk.Term.Efq{} : Bk.Term}:
  match p:
    case Th.Par.var{+y_i, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.ref{+y_k, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.ann{+y_x, +y_x2, +y_T, +y_T2, y_px, y_pT, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.lett{+y_q, +y_v, +y_v2, +y_f, +y_f2, y_pv, y_pf, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.typ{+y_q, +y_q2, y_pq, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.min{+y_a, +y_a2, +y_b, +y_b2, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.all{+y_q, +y_A, +y_A2, +y_B, +y_B2, y_pA, y_pB, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.lam{+y_q, +y_p, +y_f, +y_f2, y_pf, +y_ep, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.app{+y_q, +y_f, +y_f2, +y_x, +y_x2, y_pf, y_px, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.sig{+y_q, +y_A, +y_A2, +y_B, +y_B2, y_pA, y_pB, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.tup{+y_q, +y_a, +y_a2, +y_b, +y_b2, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.prj{+y_h, +y_h2, y_ph, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.enu{+y_ks, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.lab{+y_k, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.mat{+y_k, +y_h, +y_h2, +y_m, +y_m2, y_ph, y_pm, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.efq{+y_et, +y_eu}:
      y_eu
    case Th.Par.eql{+y_a, +y_a2, +y_b, +y_b2, +y_T, +y_T2, y_pa, y_pb, y_pT, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.rfl{+y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.rwt{+y_e, +y_e2, +y_P, +y_P2, +y_f, +y_f2, y_pe, y_pP, y_pf, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.delta{+y_k, +y_n, +y_T, +y_o, +y_eg, +y_ec, +y_et}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.unann{+y_x, +y_T, y_px, +y_et}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.unlet{+y_q, +y_v, +y_v2, +y_f, +y_f2, y_pv, y_pf, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.beta{+y_q, +y_p, +y_f, +y_f2, +y_x, +y_x2, y_pf, y_px, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.split{+y_q, +y_r, +y_h, +y_h2, +y_a, +y_a2, +y_b, +y_b2, y_ph, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.hit{+y_q, +y_k, +y_h, +y_m, y_ph, +y_et}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.miss{+y_q, +y_j, +y_k, +y_h, +y_m, +y_m2, y_pm, +y_ne, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.cast{+y_P, +y_f, y_pf, +y_et}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))
    case Th.Par.meet{+y_a, +y_a2, +y_b, +y_b2, y_pa, y_pb, +y_et, +y_eu}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%y_et : Is.efq(_); Unit{} : Empty))

# a run of steps from Efq ends at Efq
def pars_efq(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, ps: Th.Pars<ds, t, u>, e: {t == Bk.Term.Efq{} : Bk.Term}) -> {u == Bk.Term.Efq{} : Bk.Term}:
  match ps:
    case Th.Pars.refl{eq}:
      %eq : {_ == Bk.Term.Efq{} : Bk.Term}
      e
    case Th.Pars.step{m, p, rest}:
      pars_efq(ds, m, u, rest, inv_efq(ds, m, (%e : Th.Par<ds, _, m>; p)))

# Efq converts with no pair type
def efq_sig(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, c: TD.ConvD<ds, Bk.Term.Efq{}, Bk.Term.Sig{q, A, B}>) -> Empty:
  match c:
    case TD.ConvD{+m, pa, pb}:
      +em = pars_efq(ds, Bk.Term.Efq{}, m, MF.Run.pars(ds, Bk.Term.Efq{}, m, pa), {==})
      RC.no_succ(Empty, 2n, Equal.trans(Nat, 0n, RC.kind(m), 3n, Equal.sym(Nat, RC.kind(m), 0n, Equal.cong(Bk.Term, Nat, t => RC.kind(t), m, Bk.Term.Efq{}, em)), RC.run_kind(ds, Bk.Term.Sig{q, A, B}, m, 2n, pb, Bk.Term.Sig{q, A, B}, {==}, {==})))

def efq_tup(+es: List<&2, Bk.Def>, -i: List<&2, Word(8n)>, +q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, x: RW.TupAt<es, q, a, b, Ev.Term.inst(Bk.Term.Efq{}, Pg.Program.bytes(i))>) -> Empty:
  match x:
    case RW.TupAt{+A, +B, pa, pb, c}:
      efq_sig(es, q, A, B, c)

# Session halt
# ------------

def lab_in_enu.gen(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, x: RG.Typed<ds, Nil{}, Bk.Term.Lab{k}, Bk.Term.Enu{ks}>) -> {Th.Names.has(ks, k) == True{} : Bool}:
  match x:
    case RG.Typed{+U, g, fit}:
      match g:
        case RG.GenLab{+js, hj, eU}:
          RF.has_within(js, ks, k, RF.fits_enu(ds, js, ks, (%eU : TD.FitsD<ds, _, Bk.Term.Enu{ks}>; fit)), hj)

def lab_in_enu(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, p: TD.TypedD<ds, Nil{}, Bk.Term.Lab{k}, Bk.Term.Enu{ks}>) -> {Th.Names.has(ks, k) == True{} : Bool}:
  lab_in_enu.gen(ds, k, ks, RG.gen(ds, Nil{}, Bk.Term.Lab{k}, Bk.Term.Enu{ks}, p, Bk.Term.Enu{ks}, {==}))

def halt.has_con.at(+es: List<&2, Bk.Def>, -q1: Bk.Quan, +a1: Bk.Term, -r1: Bk.Term, +A: Bk.Term, -B: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, cA: TD.ConvD<es, A, Bk.Term.Enu{ks}>, +k: List<&2, Word(8n)>, ea1: {B.Term.whole(By.nf(a1)) == Bk.Term.Lab{k} : Bk.Term}, ek: {Sd.Name.is_eq(k, Pg.Program.name.con()) == True{} : Bool}, x: H.At1<es, q1, a1, r1, A, B>) -> {Th.Names.has(ks, Pg.Program.name.con()) == True{} : Bool}:
  match x:
    case H.At1{_, pa1, _}:
      lab_in_enu(es, Pg.Program.name.con(), ks, RW.at_conv(es, Bk.Term.Lab{Pg.Program.name.con()}, A, Bk.Term.Enu{ks}, (%Equal.sym(Bk.Term, Bk.Term.Lab{Pg.Program.name.con()}, a1, H.lab_is(a1, k, Pg.Program.name.con(), ea1, ek)) : TD.TypedD<es, Nil{}, _, A>; pa1), cA))

def halt.has_con.tup(+es: List<&2, Bk.Def>, +u: Bk.Term, +A: Bk.Term, +B: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, pu: TD.TypedD<es, Nil{}, u, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}>, cA: TD.ConvD<es, A, Bk.Term.Enu{ks}>, +k: List<&2, Word(8n)>, -r: Bk.Term, ek: {Sd.Name.is_eq(k, Pg.Program.name.con()) == True{} : Bool}, z: H.TupOf<u, Bk.Quan.Q1{}, Bk.Term.Lab{k}, r>) -> {Th.Names.has(ks, Pg.Program.name.con()) == True{} : Bool}:
  match z:
    case H.TupOf{+q1, +a1, +r1, +ex1, _, ea1, _}:
      halt.has_con.at(es, q1, a1, r1, A, B, ks, cA, k, ea1, ek, H.at1(es, q1, a1, r1, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, A, B, (%ex1 : TD.TypedD<es, Nil{}, _, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}>; pu), TD.ConvD.refl(es, Bk.Term.Sig{Bk.Quan.Q1{}, A, B})))

def halt.two(xm: Maybe<&2, Sw.Two>, +es: List<&2, Bk.Def>, +live: {Cl.Book.is_live(es) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, es), +u: Bk.Term, +S: Bk.Term, pu: TD.TypedD<es, Nil{}, u, S>,
  ex: {Sw.Type.two(bk, Sw.Type.arm(bk, S, Pg.Program.name.con())) == xm : Maybe<&2, Sw.Two>}, +htwo: {F.Halt.two(bk, xm) == True{} : Bool},
  +k: List<&2, Word(8n)>, +w: Bk.Term, +rest: Bk.Term, +ulab: List<&2, Word(8n)>, +x8: Word(8n), +o1: List<&2, Word(8n)>,
  e: {B.Term.whole(By.nf(u)) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{ulab}}}} : Bk.Term},
  +ek: {Sd.Name.is_eq(k, Pg.Program.name.con()) == True{} : Bool}, hw: {Pg.Program.unword(8n, w) == Some{x8} : Maybe<&2, Word(8n)>}, hr: {Pg.Program.unbytes(rest) == Some{o1} : Maybe<&2, List<&2, Word(8n)>>}) -> H.Fix(u):
  match xm:
    case None{}:
      K.ff(H.Fix(u), htwo)
    case Some{Sw.Two{+F, +G}}:
      H.con_fix(es, live, bk, sub, u, S, pu, F, G,
        K.and.l(Sw.Word.is_type(8n, bk, Sw.Type.form(bk, F)), Sw.Bytes.is_type(bk, Sw.Type.form(bk, G)), htwo),
        K.and.r(Sw.Word.is_type(8n, bk, Sw.Type.form(bk, F)), Sw.Bytes.is_type(bk, Sw.Type.form(bk, G)), htwo),
        k, w, rest, ulab, x8, o1, e, ek, hw, hr, SM.pair2(es, live, bk, sub, S, Pg.Program.name.con(), F, G, ex),
        u0 => D0 => pu0 => hD0 => h0 => H.bytes_fix(o1, es, live, bk, sub, u0, D0, pu0, hD0, h0))

def halt.ub(+es: List<&2, Bk.Def>, +live: {Cl.Book.is_live(es) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, es), +u: Bk.Term, +A: Bk.Term, +B: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, +pu: TD.TypedD<es, Nil{}, u, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}>, +cA: TD.ConvD<es, A, Bk.Term.Enu{ks}>, +ha: {F.Halt.arms(bk, Bk.Term.Enu{ks}, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}) == True{} : Bool}, -o: List<&2, Word(8n)>, y: H.UB<B.Term.whole(By.nf(u)), o>) -> H.Fix(u):
  match y:
    case H.UB.nil{+k, +ulab, e}:
      H.nil_fix(es, u, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, pu, H.Top{A, B, {==}}, k, ulab, e)
    case H.UB.con{+k, +w, +rest, +ulab, +x8, +o1, +e, +ek, _, hw, hr}:
      +S = {Bk.Term.Sig{Bk.Quan.Q1{}, A, B} : Bk.Term}
      +hcon = K.and.r(Bool.or(Bool.not(Th.Names.has(ks, Pg.Program.name.nil())), Sw.Type.none(Sw.Type.arm(bk, S, Pg.Program.name.nil()))), Bool.or(Bool.not(Th.Names.has(ks, Pg.Program.name.con())), F.Halt.two(bk, Sw.Type.two(bk, Sw.Type.arm(bk, S, Pg.Program.name.con())))), ha)
      +has = halt.has_con.tup(es, u, A, B, ks, pu, cA, k, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{ulab}}}, ek, H.tup_of(u, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{ulab}}}, e))
      halt.two(Sw.Type.two(bk, Sw.Type.arm(bk, S, Pg.Program.name.con())), es, live, bk, sub, u, S, pu, {==},
        (%has : {Bool.or(Bool.not(_), F.Halt.two(bk, Sw.Type.two(bk, Sw.Type.arm(bk, S, Pg.Program.name.con())))) == True{} : Bool}; hcon),
        k, w, rest, ulab, x8, o1, e, ek, hw, hr)

def halt.enu(E: Bk.Term, +es: List<&2, Bk.Def>, +live: {Cl.Book.is_live(es) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, es), +u: Bk.Term, +A: Bk.Term, +B: Bk.Term, +pu: TD.TypedD<es, Nil{}, u, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}>, +cA: TD.ConvD<es, A, E>, +he: {F.Halt.enu(bk, E, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}) == True{} : Bool}, -o: List<&2, Word(8n)>, h: {Pg.Program.unbytes(B.Term.whole(By.nf(u))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> H.Fix(u):
  match E:
    case Bk.Term.Var{+z0}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Ref{+z0}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Typ{+z0}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Min{+z0, +z1}:
      K.ff(H.Fix(u), he)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff(H.Fix(u), he)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Prj{+z0}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Enu{+ks}:
      halt.ub(es, live, bk, sub, u, A, B, ks, pu, cA, he, o, H.ub(B.Term.whole(By.nf(u)), o, h))
    case Bk.Term.Lab{+z0}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Efq{}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Rfl{}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(H.Fix(u), he)

def halt.sig(S: Bk.Term, +es: List<&2, Bk.Def>, +live: {Cl.Book.is_live(es) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, es), +u: Bk.Term, +pu: TD.TypedD<es, Nil{}, u, S>, +hk: {F.Halt.is_type(bk, S) == True{} : Bool}, -o: List<&2, Word(8n)>, h: {Pg.Program.unbytes(B.Term.whole(By.nf(u))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> H.Fix(u):
  match S:
    case Bk.Term.Var{+z0}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Ref{+z0}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Typ{+z0}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Min{+z0, +z1}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Sig{+q, +A, +B}:
      match q:
        case Bk.Quan.Q0{}:
          K.ff(H.Fix(u), hk)
        case Bk.Quan.Q1{}:
          halt.enu(Sw.Type.form(bk, A), es, live, bk, sub, u, A, B, pu, SM.form(es, live, bk, sub, A), hk, o, h)
        case Bk.Quan.Q2{}:
          K.ff(H.Fix(u), hk)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Prj{+z0}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Enu{+z0}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Lab{+z0}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Efq{}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Rfl{}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(H.Fix(u), hk)

# a halt of a session main whose state's arms Nil and Con are those of a list of bytes (F.Halt.ok, read in es, which
# the compiler checks before Code.whole) gives the bytes of its whole. SM.sub_reach gives Sub(bk, es) for this bk
def session.halt(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool}, +C: Bk.Term,
  +ht: {Ev.Book.get(es, F.Name.own(F.Name.do())) == Some{F.Def.turn(C)} : Maybe<Bk.Def>}, +hc: {Th.Term.is_closed(C, 0n) == True{} : Bool},
  +hk: {F.Halt.is_type(Sw.Book.reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{}), Sw.Type.form(Sw.Book.reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{}), C)) == True{} : Bool}, +i: List<&2, Word(8n)>, +u: Bk.Term,
  +pu: TD.TypedD<es, Nil{}, u, Ev.Term.inst(C, Pg.Program.bytes(i))>, +o: List<&2, Word(8n)>,
  h: {Pg.Program.unbytes(B.Term.whole(By.nf(u))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> {Pg.Program.unbytes(By.nf(u)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  +h = h
  +bk = Sw.Book.reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{})
  +sub = SM.sub_reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{}, Unit{})
  %halt.sig(Sw.Type.form(bk, C), es, live, bk, sub, u, H.at_closed(es, live, bk, sub, u, C, Pg.Program.bytes(i), hc, pu), hk, o, h) : {Pg.Program.unbytes(_) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
  h

def efq.pair(+es: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, -u: Bk.Term, pu: TD.TypedD<es, Nil{}, u, Ev.Term.inst(Bk.Term.Efq{}, Pg.Program.bytes(i))>, x: Head<u>) -> Empty:
  match x:
    case Head{+q, +a, +b, e}:
      efq_tup(es, i, q, a, b, RW.tup_at(es, Ev.Term.inst(Bk.Term.Efq{}, Pg.Program.bytes(i)), q, a, b, RG.gen(es, Nil{}, Bk.Term.Tup{q, a, b}, Ev.Term.inst(Bk.Term.Efq{}, Pg.Program.bytes(i)), (%e : TD.TypedD<es, Nil{}, _, Ev.Term.inst(Bk.Term.Efq{}, Pg.Program.bytes(i))>; pu), Ev.Term.inst(Bk.Term.Efq{}, Pg.Program.bytes(i)), {==})))

def efq.none(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool}, +i: List<&2, Word(8n)>, +u: Bk.Term,
  +pu: TD.TypedD<es, Nil{}, u, Ev.Term.inst(Bk.Term.Efq{}, Pg.Program.bytes(i))>, +o: List<&2, Word(8n)>,
  h: {Pg.Program.unbytes(B.Term.whole(By.nf(u))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> Empty:
  efq.pair(es, i, u, pu, pair(u, o, h))
