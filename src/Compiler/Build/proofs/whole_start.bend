# Build: main of a found book is typed on the bytes of each input (O3b, piece 2)
# =============================================================================
#
# es holds %main (F.Def.main): it applies main to a value of F.Type.bytes, at the quantity q of main's binder. The
# bytes of an input are typed at F.Type.bytes by the defs of the start (B.Starts), so main on them has its type.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Program/impl.bend as Pg
import ../../../Theory/swaps.bend as Sw
import ../../../Theory/claims.bend as Cl
import ../../../Theory/proofs/typed_data.bend as TD
import ../../Facts/impl.bend as F
import ../../Naive/proofs/bytes.bend as By
import ./whole_bytes.bend as B
import ../../../Shared/proofs/kit.bend as K
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/subst.bend as Sb
import ../../../Theory/proofs/run_type.bend as RT
import ../../../Theory/proofs/run_type_gen.bend as RG
import ../../../Theory/proofs/run_type_fits.bend as RF
import ../../../Theory/proofs/run_type_conv.bend as RC
import ../../../Theory/proofs/typed_open.bend as TO
import ../../../Theory/proofs/typed_subst.bend as TB
import ../../../Theory/proofs/typed_shift.bend as TS

# A λ typed at a ∀
# ----------------

# its body is typed under a domain that the ∀'s domain fits, at a type that fits the ∀'s codomain
type LamAt<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -q: Bk.Quan, -f: Bk.Term, -p: Bk.Quan, -A: Bk.Term, -B: Bk.Term> is Data:
  LamAt{A1: Bk.Term, B1: Bk.Term, el: {Ev.Quan.lives_as(p, q) == True{} : Bool}, pf: TD.TypedD<ds, Con{A1, G}, f, B1>, fA: TD.FitsD<ds, A, A1>, fB: TD.FitsD<ds, B1, B>}

def lam_at.fits(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -q: Bk.Quan, -f: Bk.Term, -p: Bk.Quan, -A: Bk.Term, -B: Bk.Term, +p1: Bk.Quan, +A1: Bk.Term, +B1: Bk.Term, el: {Ev.Quan.lives_as(p1, q) == True{} : Bool}, pf: TD.TypedD<ds, Con{A1, G}, f, B1>, x: RF.AllFits<ds, p1, A1, B1, p, A, B>) -> LamAt<ds, G, q, f, p, A, B>:
  match x:
    case RF.AllFits{e, fA, fB}:
      LamAt{A1, B1, (%e : {Ev.Quan.lives_as(_, q) == True{} : Bool}; el), pf, fA, fB}

def lam_at.gen(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +q: Bk.Quan, +f: Bk.Term, +p: Bk.Quan, +A: Bk.Term, +B: Bk.Term, +U: Bk.Term, g: RG.GenLam<ds, G, q, f, U>, fit: TD.FitsD<ds, U, Bk.Term.All{p, A, B}>) -> LamAt<ds, G, q, f, p, A, B>:
  match g:
    case RG.GenLam{+p1, +A1, +B1, el, pd, pf, eU}:
      lam_at.fits(ds, G, q, f, p, A, B, p1, A1, B1, el, pf, RF.fits_all(ds, p1, A1, B1, p, A, B, (%eU : TD.FitsD<ds, _, Bk.Term.All{p, A, B}>; fit)))

def lam_at.typed(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +q: Bk.Quan, +f: Bk.Term, +p: Bk.Quan, +A: Bk.Term, +B: Bk.Term, x: RG.Typed<ds, G, Bk.Term.Lam{q, f}, Bk.Term.All{p, A, B}>) -> LamAt<ds, G, q, f, p, A, B>:
  match x:
    case RG.Typed{+U, g, fit}:
      lam_at.gen(ds, G, q, f, p, A, B, U, g, fit)

def lam_at(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +q: Bk.Quan, +f: Bk.Term, +p: Bk.Quan, +A: Bk.Term, +B: Bk.Term, t: TD.TypedD<ds, G, Bk.Term.Lam{q, f}, Bk.Term.All{p, A, B}>) -> LamAt<ds, G, q, f, p, A, B>:
  lam_at.typed(ds, G, q, f, p, A, B, RG.gen(ds, G, Bk.Term.Lam{q, f}, Bk.Term.All{p, A, B}, t, Bk.Term.All{p, A, B}, {==}))

def both.pv(-ds: List<&2, Bk.Def>, -T: Bk.Term, -v: Bk.Term, b: RT.Both<ds, T, v>) -> TD.TypedD<ds, Nil{}, v, T>:
  match b:
    case RT.Both{pT, pv}:
      pv

def both.pT(-ds: List<&2, Bk.Def>, -T: Bk.Term, -v: Bk.Term, b: RT.Both<ds, T, v>) -> TD.TypedD<ds, Nil{}, T, Th.Term.T1()>:
  match b:
    case RT.Both{pT, pv}:
      pT

# Inversions
# ----------

def is_all(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.All{_, _, _}:
      True{}
    case _:
      False{}

def is_ref(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Ref{_}:
      True{}
    case _:
      False{}

def is_var(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Var{_}:
      True{}
    case _:
      False{}

def ref_k(t: Bk.Term) -> List<&2, Word(8n)>:
  match t:
    case Bk.Term.Ref{k}:
      k
    case _:
      Nil{}

def var_i(t: Bk.Term) -> Nat:
  match t:
    case Bk.Term.Var{i}:
      i
    case _:
      0n

# a ∀ typed: its domain and its codomain are types
type AllAt<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term> is Data:
  AllAt{pA: TD.TypedD<ds, G, A, Th.Term.kindof(q, Th.Term.T1())>, pB: TD.TypedD<ds, Con{A, G}, B, Th.Term.T1()>}

def all_at(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, T>, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, +e0: {t == Bk.Term.All{q, A, B} : Bk.Term}) -> AllAt<ds, G, q, A, B>:
  match p:
    case TD.TypedD.var{+z_i, +z_A, +z_eg, +z_et, +z_eT}:
      K.ff(AllAt<ds, G, q, A, B>, Equal.cong(Bk.Term, Bool, s => is_all(s), Bk.Term.Var{z_i}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.Var{z_i}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.Var{z_i}, z_et), e0)))
    case TD.TypedD.ref{+z_k, +z_n, +z_D, +z_v, +z_o, +z_eg, +z_ec, +z_et, +z_eT}:
      K.ff(AllAt<ds, G, q, A, B>, Equal.cong(Bk.Term, Bool, s => is_all(s), Bk.Term.Ref{z_k}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.Ref{z_k}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.Ref{z_k}, z_et), e0)))
    case TD.TypedD.ann{+z_x, +z_pT, +z_px, +z_et}:
      K.ff(AllAt<ds, G, q, A, B>, Equal.cong(Bk.Term, Bool, s => is_all(s), Bk.Term.Ann{z_x, T}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.Ann{z_x, T}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.Ann{z_x, T}, z_et), e0)))
    case TD.TypedD.lett{+z_q, +z_v, +z_V, +z_f, +z_pv, +z_pd, +z_pf, +z_et}:
      K.ff(AllAt<ds, G, q, A, B>, Equal.cong(Bk.Term, Bool, s => is_all(s), Bk.Term.Let{z_q, z_v, z_f}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.Let{z_q, z_v, z_f}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.Let{z_q, z_v, z_f}, z_et), e0)))
    case TD.TypedD.typ{+z_q, +z_pq, +z_et, +z_eT}:
      K.ff(AllAt<ds, G, q, A, B>, Equal.cong(Bk.Term, Bool, s => is_all(s), Bk.Term.Typ{z_q}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.Typ{z_q}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.Typ{z_q}, z_et), e0)))
    case TD.TypedD.min{+z_a, +z_b, +z_pa, +z_pb, +z_et, +z_eT}:
      K.ff(AllAt<ds, G, q, A, B>, Equal.cong(Bk.Term, Bool, s => is_all(s), Bk.Term.Min{z_a, z_b}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.Min{z_a, z_b}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.Min{z_a, z_b}, z_et), e0)))
    case TD.TypedD.all{+z_q, +z_A, +z_B, +z_pA, +z_pB, +z_et, +z_eT}:
      %Equal.cong(Bk.Term, Bk.Quan, s => RC.All.q(s), Bk.Term.All{z_q, z_A, z_B}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.All{z_q, z_A, z_B}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.All{z_q, z_A, z_B}, z_et), e0)) : AllAt<ds, G, _, A, B>
      %Equal.cong(Bk.Term, Bk.Term, s => RC.All.A(s), Bk.Term.All{z_q, z_A, z_B}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.All{z_q, z_A, z_B}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.All{z_q, z_A, z_B}, z_et), e0)) : AllAt<ds, G, z_q, _, B>
      %Equal.cong(Bk.Term, Bk.Term, s => RC.All.B(s), Bk.Term.All{z_q, z_A, z_B}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.All{z_q, z_A, z_B}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.All{z_q, z_A, z_B}, z_et), e0)) : AllAt<ds, G, z_q, z_A, _>
      AllAt{z_pA, z_pB}
    case TD.TypedD.lam{+z_q, +z_p, +z_A, +z_B, +z_f, +z_el, +z_pd, +z_pf, +z_et, +z_eT}:
      K.ff(AllAt<ds, G, q, A, B>, Equal.cong(Bk.Term, Bool, s => is_all(s), Bk.Term.Lam{z_q, z_f}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.Lam{z_q, z_f}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.Lam{z_q, z_f}, z_et), e0)))
    case TD.TypedD.app{+z_q, +z_f, +z_x, +z_A, +z_B, +z_pf, +z_px, +z_et, +z_eT}:
      K.ff(AllAt<ds, G, q, A, B>, Equal.cong(Bk.Term, Bool, s => is_all(s), Bk.Term.App{z_q, z_f, z_x}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.App{z_q, z_f, z_x}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.App{z_q, z_f, z_x}, z_et), e0)))
    case TD.TypedD.sig{+z_q, +z_A, +z_B, +z_g, +z_pA, +z_pB, +z_et, +z_eT}:
      K.ff(AllAt<ds, G, q, A, B>, Equal.cong(Bk.Term, Bool, s => is_all(s), Bk.Term.Sig{z_q, z_A, z_B}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.Sig{z_q, z_A, z_B}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.Sig{z_q, z_A, z_B}, z_et), e0)))
    case TD.TypedD.tup{+z_q, +z_a, +z_b, +z_A, +z_B, +z_pa, +z_pb, +z_et, +z_eT}:
      K.ff(AllAt<ds, G, q, A, B>, Equal.cong(Bk.Term, Bool, s => is_all(s), Bk.Term.Tup{z_q, z_a, z_b}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.Tup{z_q, z_a, z_b}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.Tup{z_q, z_a, z_b}, z_et), e0)))
    case TD.TypedD.prj{+z_q, +z_r, +z_h, +z_A, +z_B, +z_P, +z_el, +z_ph, +z_et, +z_eT}:
      K.ff(AllAt<ds, G, q, A, B>, Equal.cong(Bk.Term, Bool, s => is_all(s), Bk.Term.Prj{z_h}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.Prj{z_h}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.Prj{z_h}, z_et), e0)))
    case TD.TypedD.enu{+z_ks, +z_et, +z_eT}:
      K.ff(AllAt<ds, G, q, A, B>, Equal.cong(Bk.Term, Bool, s => is_all(s), Bk.Term.Enu{z_ks}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.Enu{z_ks}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.Enu{z_ks}, z_et), e0)))
    case TD.TypedD.lab{+z_k, +z_ks, +z_ek, +z_et, +z_eT}:
      K.ff(AllAt<ds, G, q, A, B>, Equal.cong(Bk.Term, Bool, s => is_all(s), Bk.Term.Lab{z_k}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.Lab{z_k}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.Lab{z_k}, z_et), e0)))
    case TD.TypedD.mat{+z_q, +z_k, +z_ks, +z_h, +z_m, +z_P, +z_el, +z_ek, +z_ph, +z_pm, +z_et, +z_eT}:
      K.ff(AllAt<ds, G, q, A, B>, Equal.cong(Bk.Term, Bool, s => is_all(s), Bk.Term.Mat{z_k, z_h, z_m}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.Mat{z_k, z_h, z_m}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.Mat{z_k, z_h, z_m}, z_et), e0)))
    case TD.TypedD.efq{+z_q, +z_P, +z_el, +z_et, +z_eT}:
      K.ff(AllAt<ds, G, q, A, B>, Equal.cong(Bk.Term, Bool, s => is_all(s), Bk.Term.Efq{}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.Efq{}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.Efq{}, z_et), e0)))
    case TD.TypedD.eql{+z_a, +z_b, +z_A, +z_pA, +z_pa, +z_pb, +z_et, +z_eT}:
      K.ff(AllAt<ds, G, q, A, B>, Equal.cong(Bk.Term, Bool, s => is_all(s), Bk.Term.Eql{z_a, z_b, z_A}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.Eql{z_a, z_b, z_A}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.Eql{z_a, z_b, z_A}, z_et), e0)))
    case TD.TypedD.rfl{+z_a, +z_b, +z_A, +z_c, +z_et, +z_eT}:
      K.ff(AllAt<ds, G, q, A, B>, Equal.cong(Bk.Term, Bool, s => is_all(s), Bk.Term.Rfl{}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.Rfl{}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.Rfl{}, z_et), e0)))
    case TD.TypedD.rwt{+z_e, +z_P, +z_f, +z_a, +z_b, +z_A, +z_pe, +z_pP, +z_pt, +z_pf, +z_et}:
      K.ff(AllAt<ds, G, q, A, B>, Equal.cong(Bk.Term, Bool, s => is_all(s), Bk.Term.Rwt{z_e, z_P, z_f}, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, Bk.Term.Rwt{z_e, z_P, z_f}, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, Bk.Term.Rwt{z_e, z_P, z_f}, z_et), e0)))
    case TD.TypedD.conv{+U, +p1, +c1}:
      all_at(ds, G, t, U, p1, q, A, B, e0)

# a call of a def typed: the def's type fits the type
type RefAt<-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -T: Bk.Term> is Data:
  RefAt{n: List<&2, Word(8n)>, D: Bk.Term, v: Bk.Term, o: Bool, eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, D, v, o}} : Maybe<Bk.Def>}, fit: TD.FitsD<ds, D, T>}

def ref_at.fits(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, +U: Bk.Term, -T: Bk.Term, x: RefAt<ds, k, U>, c: TD.FitsD<ds, U, T>) -> RefAt<ds, k, T>:
  match x:
    case RefAt{+n, +D, +v, +o, eg, fit}:
      RefAt{n, D, v, o, eg, TD.FitsD.trans{U, fit, c}}

def ref_at(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, T>, +k: List<&2, Word(8n)>, +e0: {t == Bk.Term.Ref{k} : Bk.Term}) -> RefAt<ds, k, T>:
  match p:
    case TD.TypedD.var{+z_i, +z_A, +z_eg, +z_et, +z_eT}:
      K.ff(RefAt<ds, k, T>, Equal.cong(Bk.Term, Bool, s => is_ref(s), Bk.Term.Var{z_i}, Bk.Term.Ref{k}, Equal.trans(Bk.Term, Bk.Term.Var{z_i}, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, Bk.Term.Var{z_i}, z_et), e0)))
    case TD.TypedD.ref{+z_k, +z_n, +z_D, +z_v, +z_o, +z_eg, +z_ec, +z_et, +z_eT}:
      %Equal.cong(Bk.Term, List<&2, Word(8n)>, s => ref_k(s), Bk.Term.Ref{z_k}, Bk.Term.Ref{k}, Equal.trans(Bk.Term, Bk.Term.Ref{z_k}, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, Bk.Term.Ref{z_k}, z_et), e0)) : RefAt<ds, _, T>
      %Equal.sym(Bk.Term, T, z_D, z_eT) : RefAt<ds, z_k, _>
      RefAt{z_n, z_D, z_v, z_o, z_eg, RC.fits_refl(ds, z_D)}
    case TD.TypedD.ann{+z_x, +z_pT, +z_px, +z_et}:
      K.ff(RefAt<ds, k, T>, Equal.cong(Bk.Term, Bool, s => is_ref(s), Bk.Term.Ann{z_x, T}, Bk.Term.Ref{k}, Equal.trans(Bk.Term, Bk.Term.Ann{z_x, T}, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, Bk.Term.Ann{z_x, T}, z_et), e0)))
    case TD.TypedD.lett{+z_q, +z_v, +z_V, +z_f, +z_pv, +z_pd, +z_pf, +z_et}:
      K.ff(RefAt<ds, k, T>, Equal.cong(Bk.Term, Bool, s => is_ref(s), Bk.Term.Let{z_q, z_v, z_f}, Bk.Term.Ref{k}, Equal.trans(Bk.Term, Bk.Term.Let{z_q, z_v, z_f}, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, Bk.Term.Let{z_q, z_v, z_f}, z_et), e0)))
    case TD.TypedD.typ{+z_q, +z_pq, +z_et, +z_eT}:
      K.ff(RefAt<ds, k, T>, Equal.cong(Bk.Term, Bool, s => is_ref(s), Bk.Term.Typ{z_q}, Bk.Term.Ref{k}, Equal.trans(Bk.Term, Bk.Term.Typ{z_q}, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, Bk.Term.Typ{z_q}, z_et), e0)))
    case TD.TypedD.min{+z_a, +z_b, +z_pa, +z_pb, +z_et, +z_eT}:
      K.ff(RefAt<ds, k, T>, Equal.cong(Bk.Term, Bool, s => is_ref(s), Bk.Term.Min{z_a, z_b}, Bk.Term.Ref{k}, Equal.trans(Bk.Term, Bk.Term.Min{z_a, z_b}, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, Bk.Term.Min{z_a, z_b}, z_et), e0)))
    case TD.TypedD.all{+z_q, +z_A, +z_B, +z_pA, +z_pB, +z_et, +z_eT}:
      K.ff(RefAt<ds, k, T>, Equal.cong(Bk.Term, Bool, s => is_ref(s), Bk.Term.All{z_q, z_A, z_B}, Bk.Term.Ref{k}, Equal.trans(Bk.Term, Bk.Term.All{z_q, z_A, z_B}, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, Bk.Term.All{z_q, z_A, z_B}, z_et), e0)))
    case TD.TypedD.lam{+z_q, +z_p, +z_A, +z_B, +z_f, +z_el, +z_pd, +z_pf, +z_et, +z_eT}:
      K.ff(RefAt<ds, k, T>, Equal.cong(Bk.Term, Bool, s => is_ref(s), Bk.Term.Lam{z_q, z_f}, Bk.Term.Ref{k}, Equal.trans(Bk.Term, Bk.Term.Lam{z_q, z_f}, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, Bk.Term.Lam{z_q, z_f}, z_et), e0)))
    case TD.TypedD.app{+z_q, +z_f, +z_x, +z_A, +z_B, +z_pf, +z_px, +z_et, +z_eT}:
      K.ff(RefAt<ds, k, T>, Equal.cong(Bk.Term, Bool, s => is_ref(s), Bk.Term.App{z_q, z_f, z_x}, Bk.Term.Ref{k}, Equal.trans(Bk.Term, Bk.Term.App{z_q, z_f, z_x}, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, Bk.Term.App{z_q, z_f, z_x}, z_et), e0)))
    case TD.TypedD.sig{+z_q, +z_A, +z_B, +z_g, +z_pA, +z_pB, +z_et, +z_eT}:
      K.ff(RefAt<ds, k, T>, Equal.cong(Bk.Term, Bool, s => is_ref(s), Bk.Term.Sig{z_q, z_A, z_B}, Bk.Term.Ref{k}, Equal.trans(Bk.Term, Bk.Term.Sig{z_q, z_A, z_B}, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, Bk.Term.Sig{z_q, z_A, z_B}, z_et), e0)))
    case TD.TypedD.tup{+z_q, +z_a, +z_b, +z_A, +z_B, +z_pa, +z_pb, +z_et, +z_eT}:
      K.ff(RefAt<ds, k, T>, Equal.cong(Bk.Term, Bool, s => is_ref(s), Bk.Term.Tup{z_q, z_a, z_b}, Bk.Term.Ref{k}, Equal.trans(Bk.Term, Bk.Term.Tup{z_q, z_a, z_b}, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, Bk.Term.Tup{z_q, z_a, z_b}, z_et), e0)))
    case TD.TypedD.prj{+z_q, +z_r, +z_h, +z_A, +z_B, +z_P, +z_el, +z_ph, +z_et, +z_eT}:
      K.ff(RefAt<ds, k, T>, Equal.cong(Bk.Term, Bool, s => is_ref(s), Bk.Term.Prj{z_h}, Bk.Term.Ref{k}, Equal.trans(Bk.Term, Bk.Term.Prj{z_h}, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, Bk.Term.Prj{z_h}, z_et), e0)))
    case TD.TypedD.enu{+z_ks, +z_et, +z_eT}:
      K.ff(RefAt<ds, k, T>, Equal.cong(Bk.Term, Bool, s => is_ref(s), Bk.Term.Enu{z_ks}, Bk.Term.Ref{k}, Equal.trans(Bk.Term, Bk.Term.Enu{z_ks}, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, Bk.Term.Enu{z_ks}, z_et), e0)))
    case TD.TypedD.lab{+z_k, +z_ks, +z_ek, +z_et, +z_eT}:
      K.ff(RefAt<ds, k, T>, Equal.cong(Bk.Term, Bool, s => is_ref(s), Bk.Term.Lab{z_k}, Bk.Term.Ref{k}, Equal.trans(Bk.Term, Bk.Term.Lab{z_k}, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, Bk.Term.Lab{z_k}, z_et), e0)))
    case TD.TypedD.mat{+z_q, +z_k, +z_ks, +z_h, +z_m, +z_P, +z_el, +z_ek, +z_ph, +z_pm, +z_et, +z_eT}:
      K.ff(RefAt<ds, k, T>, Equal.cong(Bk.Term, Bool, s => is_ref(s), Bk.Term.Mat{z_k, z_h, z_m}, Bk.Term.Ref{k}, Equal.trans(Bk.Term, Bk.Term.Mat{z_k, z_h, z_m}, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, Bk.Term.Mat{z_k, z_h, z_m}, z_et), e0)))
    case TD.TypedD.efq{+z_q, +z_P, +z_el, +z_et, +z_eT}:
      K.ff(RefAt<ds, k, T>, Equal.cong(Bk.Term, Bool, s => is_ref(s), Bk.Term.Efq{}, Bk.Term.Ref{k}, Equal.trans(Bk.Term, Bk.Term.Efq{}, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, Bk.Term.Efq{}, z_et), e0)))
    case TD.TypedD.eql{+z_a, +z_b, +z_A, +z_pA, +z_pa, +z_pb, +z_et, +z_eT}:
      K.ff(RefAt<ds, k, T>, Equal.cong(Bk.Term, Bool, s => is_ref(s), Bk.Term.Eql{z_a, z_b, z_A}, Bk.Term.Ref{k}, Equal.trans(Bk.Term, Bk.Term.Eql{z_a, z_b, z_A}, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, Bk.Term.Eql{z_a, z_b, z_A}, z_et), e0)))
    case TD.TypedD.rfl{+z_a, +z_b, +z_A, +z_c, +z_et, +z_eT}:
      K.ff(RefAt<ds, k, T>, Equal.cong(Bk.Term, Bool, s => is_ref(s), Bk.Term.Rfl{}, Bk.Term.Ref{k}, Equal.trans(Bk.Term, Bk.Term.Rfl{}, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, Bk.Term.Rfl{}, z_et), e0)))
    case TD.TypedD.rwt{+z_e, +z_P, +z_f, +z_a, +z_b, +z_A, +z_pe, +z_pP, +z_pt, +z_pf, +z_et}:
      K.ff(RefAt<ds, k, T>, Equal.cong(Bk.Term, Bool, s => is_ref(s), Bk.Term.Rwt{z_e, z_P, z_f}, Bk.Term.Ref{k}, Equal.trans(Bk.Term, Bk.Term.Rwt{z_e, z_P, z_f}, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, Bk.Term.Rwt{z_e, z_P, z_f}, z_et), e0)))
    case TD.TypedD.conv{+U, +p1, +c1}:
      ref_at.fits(ds, k, U, T, ref_at(ds, G, t, U, p1, k, e0), c1)

# a variable typed: the type of its place in the context fits the type
type VarAt<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -j: Nat, -T: Bk.Term> is Data:
  VarAt{A: Bk.Term, eg: {Th.Ctx.get(G, j) == Some{A} : Maybe<Bk.Term>}, fit: TD.FitsD<ds, Ev.Term.shift(A, 1n+j, 0n), T>}

def var_at.fits(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -j: Nat, +U: Bk.Term, -T: Bk.Term, x: VarAt<ds, G, j, U>, c: TD.FitsD<ds, U, T>) -> VarAt<ds, G, j, T>:
  match x:
    case VarAt{+A, eg, fit}:
      VarAt{A, eg, TD.FitsD.trans{U, fit, c}}

def var_at(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, T>, +j: Nat, +e0: {t == Bk.Term.Var{j} : Bk.Term}) -> VarAt<ds, G, j, T>:
  match p:
    case TD.TypedD.var{+z_i, +z_A, +z_eg, +z_et, +z_eT}:
      %Equal.cong(Bk.Term, Nat, s => var_i(s), Bk.Term.Var{z_i}, Bk.Term.Var{j}, Equal.trans(Bk.Term, Bk.Term.Var{z_i}, t, Bk.Term.Var{j}, Equal.sym(Bk.Term, t, Bk.Term.Var{z_i}, z_et), e0)) : VarAt<ds, G, _, T>
      %Equal.sym(Bk.Term, T, Ev.Term.shift(z_A, 1n+z_i, 0n), z_eT) : VarAt<ds, G, z_i, _>
      VarAt{z_A, z_eg, RC.fits_refl(ds, Ev.Term.shift(z_A, 1n+z_i, 0n))}
    case TD.TypedD.ref{+z_k, +z_n, +z_D, +z_v, +z_o, +z_eg, +z_ec, +z_et, +z_eT}:
      K.ff(VarAt<ds, G, j, T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Ref{z_k}, Bk.Term.Var{j}, Equal.trans(Bk.Term, Bk.Term.Ref{z_k}, t, Bk.Term.Var{j}, Equal.sym(Bk.Term, t, Bk.Term.Ref{z_k}, z_et), e0)))
    case TD.TypedD.ann{+z_x, +z_pT, +z_px, +z_et}:
      K.ff(VarAt<ds, G, j, T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Ann{z_x, T}, Bk.Term.Var{j}, Equal.trans(Bk.Term, Bk.Term.Ann{z_x, T}, t, Bk.Term.Var{j}, Equal.sym(Bk.Term, t, Bk.Term.Ann{z_x, T}, z_et), e0)))
    case TD.TypedD.lett{+z_q, +z_v, +z_V, +z_f, +z_pv, +z_pd, +z_pf, +z_et}:
      K.ff(VarAt<ds, G, j, T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Let{z_q, z_v, z_f}, Bk.Term.Var{j}, Equal.trans(Bk.Term, Bk.Term.Let{z_q, z_v, z_f}, t, Bk.Term.Var{j}, Equal.sym(Bk.Term, t, Bk.Term.Let{z_q, z_v, z_f}, z_et), e0)))
    case TD.TypedD.typ{+z_q, +z_pq, +z_et, +z_eT}:
      K.ff(VarAt<ds, G, j, T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Typ{z_q}, Bk.Term.Var{j}, Equal.trans(Bk.Term, Bk.Term.Typ{z_q}, t, Bk.Term.Var{j}, Equal.sym(Bk.Term, t, Bk.Term.Typ{z_q}, z_et), e0)))
    case TD.TypedD.min{+z_a, +z_b, +z_pa, +z_pb, +z_et, +z_eT}:
      K.ff(VarAt<ds, G, j, T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Min{z_a, z_b}, Bk.Term.Var{j}, Equal.trans(Bk.Term, Bk.Term.Min{z_a, z_b}, t, Bk.Term.Var{j}, Equal.sym(Bk.Term, t, Bk.Term.Min{z_a, z_b}, z_et), e0)))
    case TD.TypedD.all{+z_q, +z_A, +z_B, +z_pA, +z_pB, +z_et, +z_eT}:
      K.ff(VarAt<ds, G, j, T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.All{z_q, z_A, z_B}, Bk.Term.Var{j}, Equal.trans(Bk.Term, Bk.Term.All{z_q, z_A, z_B}, t, Bk.Term.Var{j}, Equal.sym(Bk.Term, t, Bk.Term.All{z_q, z_A, z_B}, z_et), e0)))
    case TD.TypedD.lam{+z_q, +z_p, +z_A, +z_B, +z_f, +z_el, +z_pd, +z_pf, +z_et, +z_eT}:
      K.ff(VarAt<ds, G, j, T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Lam{z_q, z_f}, Bk.Term.Var{j}, Equal.trans(Bk.Term, Bk.Term.Lam{z_q, z_f}, t, Bk.Term.Var{j}, Equal.sym(Bk.Term, t, Bk.Term.Lam{z_q, z_f}, z_et), e0)))
    case TD.TypedD.app{+z_q, +z_f, +z_x, +z_A, +z_B, +z_pf, +z_px, +z_et, +z_eT}:
      K.ff(VarAt<ds, G, j, T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.App{z_q, z_f, z_x}, Bk.Term.Var{j}, Equal.trans(Bk.Term, Bk.Term.App{z_q, z_f, z_x}, t, Bk.Term.Var{j}, Equal.sym(Bk.Term, t, Bk.Term.App{z_q, z_f, z_x}, z_et), e0)))
    case TD.TypedD.sig{+z_q, +z_A, +z_B, +z_g, +z_pA, +z_pB, +z_et, +z_eT}:
      K.ff(VarAt<ds, G, j, T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Sig{z_q, z_A, z_B}, Bk.Term.Var{j}, Equal.trans(Bk.Term, Bk.Term.Sig{z_q, z_A, z_B}, t, Bk.Term.Var{j}, Equal.sym(Bk.Term, t, Bk.Term.Sig{z_q, z_A, z_B}, z_et), e0)))
    case TD.TypedD.tup{+z_q, +z_a, +z_b, +z_A, +z_B, +z_pa, +z_pb, +z_et, +z_eT}:
      K.ff(VarAt<ds, G, j, T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Tup{z_q, z_a, z_b}, Bk.Term.Var{j}, Equal.trans(Bk.Term, Bk.Term.Tup{z_q, z_a, z_b}, t, Bk.Term.Var{j}, Equal.sym(Bk.Term, t, Bk.Term.Tup{z_q, z_a, z_b}, z_et), e0)))
    case TD.TypedD.prj{+z_q, +z_r, +z_h, +z_A, +z_B, +z_P, +z_el, +z_ph, +z_et, +z_eT}:
      K.ff(VarAt<ds, G, j, T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Prj{z_h}, Bk.Term.Var{j}, Equal.trans(Bk.Term, Bk.Term.Prj{z_h}, t, Bk.Term.Var{j}, Equal.sym(Bk.Term, t, Bk.Term.Prj{z_h}, z_et), e0)))
    case TD.TypedD.enu{+z_ks, +z_et, +z_eT}:
      K.ff(VarAt<ds, G, j, T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Enu{z_ks}, Bk.Term.Var{j}, Equal.trans(Bk.Term, Bk.Term.Enu{z_ks}, t, Bk.Term.Var{j}, Equal.sym(Bk.Term, t, Bk.Term.Enu{z_ks}, z_et), e0)))
    case TD.TypedD.lab{+z_k, +z_ks, +z_ek, +z_et, +z_eT}:
      K.ff(VarAt<ds, G, j, T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Lab{z_k}, Bk.Term.Var{j}, Equal.trans(Bk.Term, Bk.Term.Lab{z_k}, t, Bk.Term.Var{j}, Equal.sym(Bk.Term, t, Bk.Term.Lab{z_k}, z_et), e0)))
    case TD.TypedD.mat{+z_q, +z_k, +z_ks, +z_h, +z_m, +z_P, +z_el, +z_ek, +z_ph, +z_pm, +z_et, +z_eT}:
      K.ff(VarAt<ds, G, j, T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Mat{z_k, z_h, z_m}, Bk.Term.Var{j}, Equal.trans(Bk.Term, Bk.Term.Mat{z_k, z_h, z_m}, t, Bk.Term.Var{j}, Equal.sym(Bk.Term, t, Bk.Term.Mat{z_k, z_h, z_m}, z_et), e0)))
    case TD.TypedD.efq{+z_q, +z_P, +z_el, +z_et, +z_eT}:
      K.ff(VarAt<ds, G, j, T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Efq{}, Bk.Term.Var{j}, Equal.trans(Bk.Term, Bk.Term.Efq{}, t, Bk.Term.Var{j}, Equal.sym(Bk.Term, t, Bk.Term.Efq{}, z_et), e0)))
    case TD.TypedD.eql{+z_a, +z_b, +z_A, +z_pA, +z_pa, +z_pb, +z_et, +z_eT}:
      K.ff(VarAt<ds, G, j, T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Eql{z_a, z_b, z_A}, Bk.Term.Var{j}, Equal.trans(Bk.Term, Bk.Term.Eql{z_a, z_b, z_A}, t, Bk.Term.Var{j}, Equal.sym(Bk.Term, t, Bk.Term.Eql{z_a, z_b, z_A}, z_et), e0)))
    case TD.TypedD.rfl{+z_a, +z_b, +z_A, +z_c, +z_et, +z_eT}:
      K.ff(VarAt<ds, G, j, T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Rfl{}, Bk.Term.Var{j}, Equal.trans(Bk.Term, Bk.Term.Rfl{}, t, Bk.Term.Var{j}, Equal.sym(Bk.Term, t, Bk.Term.Rfl{}, z_et), e0)))
    case TD.TypedD.rwt{+z_e, +z_P, +z_f, +z_a, +z_b, +z_A, +z_pe, +z_pP, +z_pt, +z_pf, +z_et}:
      K.ff(VarAt<ds, G, j, T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Rwt{z_e, z_P, z_f}, Bk.Term.Var{j}, Equal.trans(Bk.Term, Bk.Term.Rwt{z_e, z_P, z_f}, t, Bk.Term.Var{j}, Equal.sym(Bk.Term, t, Bk.Term.Rwt{z_e, z_P, z_f}, z_et), e0)))
    case TD.TypedD.conv{+U, +p1, +c1}:
      var_at.fits(ds, G, j, U, T, var_at(ds, G, t, U, p1, j, e0), c1)

# Fitting a ∀ or a pair type
# --------------------------

# what fits a type that converts to a ∀ converts to a ∀, whose domain the ∀'s domain fits
type AllOf<-ds: List<&2, Bk.Def>, -U: Bk.Term, -q: Bk.Quan, -X: Bk.Term> is Data:
  AllOf{C: Bk.Term, E: Bk.Term, c: TD.ConvD<ds, U, Bk.Term.All{q, C, E}>, f: TD.FitsD<ds, X, C>}

def into_all.trans(-ds: List<&2, Bk.Def>, -U: Bk.Term, -q: Bk.Quan, -X: Bk.Term, +C0: Bk.Term, x: AllOf<ds, U, q, C0>, f0: TD.FitsD<ds, X, C0>) -> AllOf<ds, U, q, X>:
  match x:
    case AllOf{+C, +E, c, f}:
      AllOf{C, E, c, TD.FitsD.trans{C0, f0, f}}

def into_all.at(-ds: List<&2, Bk.Def>, -U: Bk.Term, -M: Bk.Term, -q: Bk.Quan, -X: Bk.Term, x: AllOf<ds, M, q, X>, k: @+C: Bk.Term -> @+E: Bk.Term -> TD.ConvD<ds, M, Bk.Term.All{q, C, E}> -> AllOf<ds, U, q, C>) -> AllOf<ds, U, q, X>:
  match x:
    case AllOf{+C, +E, c, f}:
      into_all.trans(ds, U, q, X, C, k(C, E, c), f)

def into_all.same(+ds: List<&2, Bk.Def>, -U: Bk.Term, +q0: Bk.Quan, +A0: Bk.Term, +B0: Bk.Term, +C0: Bk.Term, -D0: Bk.Term, +q: Bk.Quan, +X: Bk.Term, -Y: Bk.Term, pA: TD.FitsD<ds, C0, A0>, eU: {U == Bk.Term.All{q0, A0, B0} : Bk.Term}, s: RC.SameAll<ds, q0, C0, D0, q, X, Y>) -> AllOf<ds, U, q, X>:
  match s:
    case RC.SameAll{eq, cA, cB}:
      AllOf{A0, B0, (%Equal.sym(Bk.Term, U, Bk.Term.All{q0, A0, B0}, eU) : TD.ConvD<ds, _, Bk.Term.All{q, A0, B0}>; (%eq : TD.ConvD<ds, Bk.Term.All{q0, A0, B0}, Bk.Term.All{_, A0, B0}>; TD.ConvD.refl(ds, Bk.Term.All{q0, A0, B0}))), TD.FitsD.trans{C0, TD.FitsD.conv{TD.ConvD.sym(ds, C0, X, cA)}, pA}}

def into_all(+ds: List<&2, Bk.Def>, -U: Bk.Term, -T: Bk.Term, p: TD.FitsD<ds, U, T>, +T1: Bk.Term, +t1: {T == T1 : Bk.Term}, +q: Bk.Quan, +X: Bk.Term, +Y: Bk.Term, c1: TD.ConvD<ds, T1, Bk.Term.All{q, X, Y}>) -> AllOf<ds, U, q, X>:
  match p:
    case TD.FitsD.conv{c0}:
      AllOf{X, Y, RC.conv(ds, U, T1, Bk.Term.All{q, X, Y}, (%t1 : TD.ConvD<ds, U, _>; c0), c1), RC.fits_refl(ds, X)}
    case TD.FitsD.typ{+g, +h, f, eU, eT}:
      RF.apart(AllOf<ds, U, q, X>, ds, Bk.Term.Typ{h}, Bk.Term.All{q, X, Y}, 0n, 1n, (%eT : TD.ConvD<ds, _, Bk.Term.All{q, X, Y}>; (%Equal.sym(Bk.Term, T, T1, t1) : TD.ConvD<ds, _, Bk.Term.All{q, X, Y}>; c1)), {==}, {==}, {==})
    case TD.FitsD.enu{+ks, +js, es, eU, eT}:
      RF.apart(AllOf<ds, U, q, X>, ds, Bk.Term.Enu{js}, Bk.Term.All{q, X, Y}, 3n, 1n, (%eT : TD.ConvD<ds, _, Bk.Term.All{q, X, Y}>; (%Equal.sym(Bk.Term, T, T1, t1) : TD.ConvD<ds, _, Bk.Term.All{q, X, Y}>; c1)), {==}, {==}, {==})
    case TD.FitsD.all{+q0, +A0, +B0, +C0, +D0, pA, pB, eU, eT}:
      into_all.same(ds, U, q0, A0, B0, C0, D0, q, X, Y, pA, eU, RC.same_all(ds, q0, C0, D0, q, X, Y, (%eT : TD.ConvD<ds, _, Bk.Term.All{q, X, Y}>; (%Equal.sym(Bk.Term, T, T1, t1) : TD.ConvD<ds, _, Bk.Term.All{q, X, Y}>; c1))))
    case TD.FitsD.trans{+M, p1, p2}:
      into_all.at(ds, U, M, q, X, into_all(ds, M, T, p2, T1, t1, q, X, Y, c1), C => E => cM => into_all(ds, U, M, p1, M, {==}, q, C, E, cM))

# what fits a type that converts to a pair type or an equation X converts to X
def into_same(+ds: List<&2, Bk.Def>, -U: Bk.Term, -T: Bk.Term, p: TD.FitsD<ds, U, T>, +T1: Bk.Term, +t1: {T == T1 : Bk.Term}, +X: Bk.Term, +k: Nat, c1: TD.ConvD<ds, T1, X>, +e: {RC.kind(X) == 1n+k : Nat}, +s: {Bool.or(Nat.is_eq(2n, k), Nat.is_eq(4n, k)) == True{} : Bool}) -> TD.ConvD<ds, U, X>:
  match p:
    case TD.FitsD.conv{c0}:
      RC.conv(ds, U, T1, X, (%t1 : TD.ConvD<ds, U, _>; c0), c1)
    case TD.FitsD.typ{+g, +h, f, eU, eT}:
      RF.apart_two(TD.ConvD<ds, U, X>, ds, Bk.Term.Typ{h}, X, 0n, k, (%eT : TD.ConvD<ds, _, X>; (%Equal.sym(Bk.Term, T, T1, t1) : TD.ConvD<ds, _, X>; c1)), {==}, e, s, {==})
    case TD.FitsD.enu{+ks, +js, es, eU, eT}:
      RF.apart_two(TD.ConvD<ds, U, X>, ds, Bk.Term.Enu{js}, X, 3n, k, (%eT : TD.ConvD<ds, _, X>; (%Equal.sym(Bk.Term, T, T1, t1) : TD.ConvD<ds, _, X>; c1)), {==}, e, s, {==})
    case TD.FitsD.all{+q0, +A0, +B0, +C0, +D0, pA, pB, eU, eT}:
      RF.apart_two(TD.ConvD<ds, U, X>, ds, Bk.Term.All{q0, C0, D0}, X, 1n, k, (%eT : TD.ConvD<ds, _, X>; (%Equal.sym(Bk.Term, T, T1, t1) : TD.ConvD<ds, _, X>; c1)), {==}, e, s, {==})
    case TD.FitsD.trans{+M, p1, p2}:
      into_same(ds, U, M, p1, M, {==}, X, k, into_same(ds, M, T, p2, T1, t1, X, k, c1, e, s), e, s)

def same_all.cA(-ds: List<&2, Bk.Def>, -q1: Bk.Quan, -A1: Bk.Term, -B1: Bk.Term, -q2: Bk.Quan, -A2: Bk.Term, -B2: Bk.Term, s: RC.SameAll<ds, q1, A1, B1, q2, A2, B2>) -> TD.ConvD<ds, A1, A2>:
  match s:
    case RC.SameAll{eq, cA, cB}:
      cA

# a pair typed: its type converts to a pair type
type SigOf<-ds: List<&2, Bk.Def>, -T: Bk.Term> is Data:
  SigOf{X: Bk.Term, c: TD.ConvD<ds, T, X>, e: {RC.kind(X) == 3n : Nat}}

def sig_of.gen(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +T: Bk.Term, +U: Bk.Term, g: RG.GenTup<ds, G, q, a, b, U>, fit: TD.FitsD<ds, U, T>) -> SigOf<ds, T>:
  match g:
    case RG.GenTup{+A, +B, pa, pb, eU}:
      SigOf{Bk.Term.Sig{q, A, B}, RF.fits_same(ds, U, T, fit, U, {==}, Bk.Term.Sig{q, A, B}, 2n, (%Equal.sym(Bk.Term, U, Bk.Term.Sig{q, A, B}, eU) : TD.ConvD<ds, _, Bk.Term.Sig{q, A, B}>; TD.ConvD.refl(ds, Bk.Term.Sig{q, A, B})), {==}, {==}), {==}}

def sig_of.typed(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +T: Bk.Term, x: RG.Typed<ds, G, Bk.Term.Tup{q, a, b}, T>) -> SigOf<ds, T>:
  match x:
    case RG.Typed{+U, g, fit}:
      sig_of.gen(ds, G, q, a, b, T, U, g, fit)

def sig_of(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, G, Bk.Term.Tup{q, a, b}, T>) -> SigOf<ds, T>:
  sig_of.typed(ds, G, q, a, b, T, RG.gen(ds, G, Bk.Term.Tup{q, a, b}, T, p, T, {==}))

# The terms of the start
# ----------------------

def W.nat() -> Bk.Term:
  Bk.Term.Ref{F.Name.nat()}

def W.bool() -> Bk.Term:
  Bk.Term.Ref{F.Name.bool()}

def W.succ(x: Bk.Term) -> Bk.Term:
  Pg.Program.ctor(F.Name.succ(), [x])

def W.word(x: Bk.Term) -> Bk.Term:
  F.Type.word(x)

# the codomains of %wcon's type, under its binders
def W.R2() -> Bk.Term:
  F.Term.all(W.word(Bk.Term.Var{1n}), W.word(W.succ(Bk.Term.Var{2n})))

def W.R1() -> Bk.Term:
  F.Term.all(W.bool(), W.R2())

def W.type() -> Bk.Term:
  Bk.Term.All{Bk.Quan.Q0{}, W.nat(), W.R1()}

def W.body() -> Bk.Term:
  Pg.Program.ctor(Pg.Program.name.wcon(), [Bk.Term.Var{1n}, Bk.Term.Var{0n}])

def W.value() -> Bk.Term:
  Bk.Term.Lam{Bk.Quan.Q0{}, F.Term.lam(F.Term.lam(W.body()))}

# the context of the codomain of %wcon's type
def W.ctx() -> List<&2, Bk.Term>:
  Con{W.word(Bk.Term.Var{1n}), Con{W.bool(), Con{W.nat(), Nil{}}}}

def C.body() -> Bk.Term:
  Pg.Program.ctor(Pg.Program.name.con(), [Bk.Term.Var{1n}, Bk.Term.Var{0n}])

# Word's domain
# -------------

def all.pA(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term, x: AllAt<ds, G, q, A, B>) -> TD.TypedD<ds, G, A, Th.Term.kindof(q, Th.Term.T1())>:
  match x:
    case AllAt{pA, pB}:
      pA

def all.pB(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term, x: AllAt<ds, G, q, A, B>) -> TD.TypedD<ds, Con{A, G}, B, Th.Term.T1()>:
  match x:
    case AllAt{pA, pB}:
      pB

# the def of Word
type WordDef<-ds: List<&2, Bk.Def>> is Data:
  WordDef{n: List<&2, Word(8n)>, D: Bk.Term, v: Bk.Term, o: Bool, eg: {Ev.Book.get(ds, F.Name.word()) == Some{Bk.Def{n, D, v, o}} : Maybe<Bk.Def>}}

def word_def.ref(-ds: List<&2, Bk.Def>, -T: Bk.Term, x: RefAt<ds, F.Name.word(), T>) -> WordDef<ds>:
  match x:
    case RefAt{+n, +D, +v, +o, eg, fit}:
      WordDef{n, D, v, o, eg}

def word_def.app(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +x: Bk.Term, -U: Bk.Term, g: RG.GenApp<ds, G, Bk.Quan.Q1{}, Bk.Term.Ref{F.Name.word()}, x, U>) -> WordDef<ds>:
  match g:
    case RG.GenApp{+A, +B, pf, px, eU}:
      word_def.ref(ds, Bk.Term.All{Bk.Quan.Q1{}, A, B}, ref_at(ds, G, Bk.Term.Ref{F.Name.word()}, Bk.Term.All{Bk.Quan.Q1{}, A, B}, pf, F.Name.word(), {==}))

def word_def.typed(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +x: Bk.Term, -T: Bk.Term, y: RG.Typed<ds, G, W.word(x), T>) -> WordDef<ds>:
  match y:
    case RG.Typed{+U, g, fit}:
      word_def.app(ds, G, x, U, g)

def word_def(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +x: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, G, W.word(x), T>) -> WordDef<ds>:
  word_def.typed(ds, G, x, T, RG.gen(ds, G, W.word(x), T, p, T, {==}))

# a def has one type
def ref_fits(-ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +n0: List<&2, Word(8n)>, +D0: Bk.Term, +v0: Bk.Term, +o0: Bool, -T: Bk.Term, h0: {Ev.Book.get(ds, k) == Some{Bk.Def{n0, D0, v0, o0}} : Maybe<Bk.Def>}, x: RefAt<ds, k, T>) -> TD.FitsD<ds, D0, T>:
  match x:
    case RefAt{+n, +D, +v, +o, eg, fit}:
      (%Equal.cong(Maybe<Bk.Def>, Bk.Term, m => RT.Def.type(RT.Def.or(m, Bk.Def{n, D, v, o})), Some{Bk.Def{n, D, v, o}}, Some{Bk.Def{n0, D0, v0, o0}}, Equal.trans(Maybe<Bk.Def>, Some{Bk.Def{n, D, v, o}}, Ev.Book.get(ds, k), Some{Bk.Def{n0, D0, v0, o0}}, Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds, k), Some{Bk.Def{n, D, v, o}}, eg), h0)) : TD.FitsD<ds, _, T>; fit)

# where Word is applied to x, x has a domain of Word's type
type WordDom<-ds: List<&2, Bk.Def>, -D: Bk.Term, -G: List<&2, Bk.Term>, -x: Bk.Term> is Data:
  WordDom{C: Bk.Term, E: Bk.Term, c: TD.ConvD<ds, D, Bk.Term.All{Bk.Quan.Q1{}, C, E}>, px: TD.TypedD<ds, G, x, C>}

def word_dom.all(+ds: List<&2, Bk.Def>, -D: Bk.Term, -G: List<&2, Bk.Term>, +x: Bk.Term, +A: Bk.Term, y: AllOf<ds, D, Bk.Quan.Q1{}, A>, px: TD.TypedD<ds, G, x, A>) -> WordDom<ds, D, G, x>:
  match y:
    case AllOf{+C, +E, c, f}:
      WordDom{C, E, c, TO.typed_fits(ds, G, x, A, C, px, f)}

def word_dom.app(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +x: Bk.Term, +n0: List<&2, Word(8n)>, +D0: Bk.Term, +v0: Bk.Term, +o0: Bool, +eg0: {Ev.Book.get(ds, F.Name.word()) == Some{Bk.Def{n0, D0, v0, o0}} : Maybe<Bk.Def>}, -U: Bk.Term, g: RG.GenApp<ds, G, Bk.Quan.Q1{}, Bk.Term.Ref{F.Name.word()}, x, U>) -> WordDom<ds, D0, G, x>:
  match g:
    case RG.GenApp{+A, +B, pf, px, eU}:
      word_dom.all(ds, D0, G, x, A, into_all(ds, D0, Bk.Term.All{Bk.Quan.Q1{}, A, B}, ref_fits(ds, F.Name.word(), n0, D0, v0, o0, Bk.Term.All{Bk.Quan.Q1{}, A, B}, eg0, ref_at(ds, G, Bk.Term.Ref{F.Name.word()}, Bk.Term.All{Bk.Quan.Q1{}, A, B}, pf, F.Name.word(), {==})), Bk.Term.All{Bk.Quan.Q1{}, A, B}, {==}, Bk.Quan.Q1{}, A, B, TD.ConvD.refl(ds, Bk.Term.All{Bk.Quan.Q1{}, A, B})), px)

def word_dom.typed(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +x: Bk.Term, +n0: List<&2, Word(8n)>, +D0: Bk.Term, +v0: Bk.Term, +o0: Bool, +eg0: {Ev.Book.get(ds, F.Name.word()) == Some{Bk.Def{n0, D0, v0, o0}} : Maybe<Bk.Def>}, -T: Bk.Term, y: RG.Typed<ds, G, W.word(x), T>) -> WordDom<ds, D0, G, x>:
  match y:
    case RG.Typed{+U, g, fit}:
      word_dom.app(ds, G, x, n0, D0, v0, o0, eg0, U, g)

def word_dom(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +x: Bk.Term, +n0: List<&2, Word(8n)>, +D0: Bk.Term, +v0: Bk.Term, +o0: Bool, +eg0: {Ev.Book.get(ds, F.Name.word()) == Some{Bk.Def{n0, D0, v0, o0}} : Maybe<Bk.Def>}, +T: Bk.Term, p: TD.TypedD<ds, G, W.word(x), T>) -> WordDom<ds, D0, G, x>:
  word_dom.typed(ds, G, x, n0, D0, v0, o0, eg0, T, RG.gen(ds, G, W.word(x), T, p, T, {==}))

# Nat is Word's domain: the variable of Nat that Word is applied to in %wcon's type has it
def nat_fit(-ds: List<&2, Bk.Def>, +C1: Bk.Term, x: VarAt<ds, Con{W.bool(), Con{W.nat(), Nil{}}}, 1n, C1>) -> TD.FitsD<ds, W.nat(), C1>:
  match x:
    case VarAt{+A, eg, fit}:
      (%Equal.sym(Bk.Term, W.nat(), A, TS.some_inj(W.nat(), A, eg)) : TD.FitsD<ds, Ev.Term.shift(_, 2n, 0n), C1>; fit)

# Nat converts with Word's domain, which has 0 and each successor %wcon's type has
type NatKit<-es: List<&2, Bk.Def>> is Data:
  NatKit{C2: Bk.Term, ps: TD.TypedD<es, W.ctx(), W.succ(Bk.Term.Var{2n}), C2>, cs: TD.ConvD<es, C2, W.nat()>, n0: TD.TypedD<es, Nil{}, F.Term.of_nat(0n), W.nat()>}

def nat_kit.of(+es: List<&2, Bk.Def>, +C0: Bk.Term, +C1: Bk.Term, +C2: Bk.Term, c02: TD.ConvD<es, C0, C2>, c12: TD.ConvD<es, C1, C2>, px0: TD.TypedD<es, Nil{}, F.Term.of_nat(0n), C0>, fN: TD.FitsD<es, W.nat(), C1>, px2: TD.TypedD<es, W.ctx(), W.succ(Bk.Term.Var{2n}), C2>, sg: SigOf<es, C2>) -> NatKit<es>:
  match sg:
    case SigOf{+X, +cX, eX}:
      +cs = {RC.conv(es, C2, X, W.nat(), cX, TD.ConvD.sym(es, W.nat(), X, into_same(es, W.nat(), C1, fN, C1, {==}, X, 2n, RC.conv(es, C1, C2, X, c12, cX), eX, {==}))) : TD.ConvD<es, C2, W.nat()>}
      NatKit{C2, px2, cs, TD.TypedD.conv{C0, px0, TD.FitsD.conv{RC.conv(es, C0, C2, W.nat(), c02, cs)}}}

def nat_kit(+es: List<&2, Bk.Def>, +D0: Bk.Term, w0: WordDom<es, D0, Nil{}, F.Term.of_nat(0n)>, w1: WordDom<es, D0, Con{W.bool(), Con{W.nat(), Nil{}}}, Bk.Term.Var{1n}>, w2: WordDom<es, D0, W.ctx(), W.succ(Bk.Term.Var{2n})>) -> NatKit<es>:
  match w0:
    case WordDom{+C0, +E0, c0, px0}:
      match w1:
        case WordDom{+C1, +E1, c1, px1}:
          match w2:
            case WordDom{+C2, +E2, +c2, +px2}:
              +c02 = {same_all.cA(es, Bk.Quan.Q1{}, C0, E0, Bk.Quan.Q1{}, C2, E2, RC.same_all(es, Bk.Quan.Q1{}, C0, E0, Bk.Quan.Q1{}, C2, E2, RC.conv(es, Bk.Term.All{Bk.Quan.Q1{}, C0, E0}, D0, Bk.Term.All{Bk.Quan.Q1{}, C2, E2}, TD.ConvD.sym(es, D0, Bk.Term.All{Bk.Quan.Q1{}, C0, E0}, c0), c2))) : TD.ConvD<es, C0, C2>}
              +c12 = {same_all.cA(es, Bk.Quan.Q1{}, C1, E1, Bk.Quan.Q1{}, C2, E2, RC.same_all(es, Bk.Quan.Q1{}, C1, E1, Bk.Quan.Q1{}, C2, E2, RC.conv(es, Bk.Term.All{Bk.Quan.Q1{}, C1, E1}, D0, Bk.Term.All{Bk.Quan.Q1{}, C2, E2}, TD.ConvD.sym(es, D0, Bk.Term.All{Bk.Quan.Q1{}, C1, E1}, c1), c2))) : TD.ConvD<es, C1, C2>}
              nat_kit.of(es, C0, C1, C2, c02, c12, px0, nat_fit(es, C1, var_at(es, Con{W.bool(), Con{W.nat(), Nil{}}}, Bk.Term.Var{1n}, C1, px1, 1n, {==})), px2,
                sig_of(es, W.ctx(), Bk.Quan.Q1{}, Bk.Term.Lab{F.Name.succ()}, Pg.Program.fields([Bk.Term.Var{2n}]), C2, px2))

def nat_kit.def(+es: List<&2, Bk.Def>, x: WordDef<es>, pTn: TD.TypedD<es, Nil{}, W.word(F.Term.of_nat(0n)), Th.Term.T1()>, pV1: TD.TypedD<es, Con{W.bool(), Con{W.nat(), Nil{}}}, W.word(Bk.Term.Var{1n}), Th.Term.kindof(Bk.Quan.Q1{}, Th.Term.T1())>, pS: TD.TypedD<es, W.ctx(), W.word(W.succ(Bk.Term.Var{2n})), Th.Term.T1()>) -> NatKit<es>:
  match x:
    case WordDef{+n0, +D0, +v0, +o0, +eg0}:
      nat_kit(es, D0, word_dom(es, Nil{}, F.Term.of_nat(0n), n0, D0, v0, o0, eg0, Th.Term.T1(), pTn),
        word_dom(es, Con{W.bool(), Con{W.nat(), Nil{}}}, Bk.Term.Var{1n}, n0, D0, v0, o0, eg0, Th.Term.kindof(Bk.Quan.Q1{}, Th.Term.T1()), pV1),
        word_dom(es, W.ctx(), W.succ(Bk.Term.Var{2n}), n0, D0, v0, o0, eg0, Th.Term.T1(), pS))

def nat_kit.at(+es: List<&2, Bk.Def>, +pTn: TD.TypedD<es, Nil{}, W.word(F.Term.of_nat(0n)), Th.Term.T1()>, +a3: AllAt<es, Con{W.bool(), Con{W.nat(), Nil{}}}, Bk.Quan.Q1{}, W.word(Bk.Term.Var{1n}), W.word(W.succ(Bk.Term.Var{2n}))>) -> NatKit<es>:
  nat_kit.def(es, word_def(es, Nil{}, F.Term.of_nat(0n), Th.Term.T1(), pTn), pTn,
    all.pA(es, Con{W.bool(), Con{W.nat(), Nil{}}}, Bk.Quan.Q1{}, W.word(Bk.Term.Var{1n}), W.word(W.succ(Bk.Term.Var{2n})), a3),
    all.pB(es, Con{W.bool(), Con{W.nat(), Nil{}}}, Bk.Quan.Q1{}, W.word(Bk.Term.Var{1n}), W.word(W.succ(Bk.Term.Var{2n})), a3))

def nat_kit.book(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es),
  +hwn: {Ev.Book.get(es, F.Name.own(Pg.Program.name.wnil())) == Some{F.Def.own(Pg.Program.name.wnil(), F.Type.word(F.Term.of_nat(0n)), Pg.Program.ctor(Pg.Program.name.wnil(), []))} : Maybe<Bk.Def>},
  +hwc: {Ev.Book.get(es, F.Name.own(Pg.Program.name.wcon())) == Some{F.Def.wcon()} : Maybe<Bk.Def>}) -> NatKit<es>:
  +pTw = {both.pT(es, W.type(), W.value(), RT.looked(es, es, book, F.Name.own(Pg.Program.name.wcon()), F.Def.wcon(), hwc)) : TD.TypedD<es, Nil{}, W.type(), Th.Term.T1()>}
  +p1 = {all.pB(es, Nil{}, Bk.Quan.Q0{}, W.nat(), W.R1(), all_at(es, Nil{}, W.type(), Th.Term.T1(), pTw, Bk.Quan.Q0{}, W.nat(), W.R1(), {==})) : TD.TypedD<es, Con{W.nat(), Nil{}}, W.R1(), Th.Term.T1()>}
  +p2 = {all.pB(es, Con{W.nat(), Nil{}}, Bk.Quan.Q1{}, W.bool(), W.R2(), all_at(es, Con{W.nat(), Nil{}}, W.R1(), Th.Term.T1(), p1, Bk.Quan.Q1{}, W.bool(), W.R2(), {==})) : TD.TypedD<es, Con{W.bool(), Con{W.nat(), Nil{}}}, W.R2(), Th.Term.T1()>}
  nat_kit.at(es, both.pT(es, W.word(F.Term.of_nat(0n)), Pg.Program.ctor(Pg.Program.name.wnil(), []), RT.looked(es, es, book, F.Name.own(Pg.Program.name.wnil()), F.Def.own(Pg.Program.name.wnil(), F.Type.word(F.Term.of_nat(0n)), Pg.Program.ctor(Pg.Program.name.wnil(), [])), hwn)),
    all_at(es, Con{W.bool(), Con{W.nat(), Nil{}}}, W.R2(), Th.Term.T1(), p2, Bk.Quan.Q1{}, W.word(Bk.Term.Var{1n}), W.word(W.succ(Bk.Term.Var{2n})), {==}))

def nat_kit.n0(-es: List<&2, Bk.Def>, x: NatKit<es>) -> TD.TypedD<es, Nil{}, F.Term.of_nat(0n), W.nat()>:
  match x:
    case NatKit{C2, ps, cs, n0}:
      n0

# Words
# -----

# the body of %wcon, under the domains its binders have
type WKit<-es: List<&2, Bk.Def>> is Data:
  WKit{A1: Bk.Term, A2: Bk.Term, A3: Bk.Term, pw: TD.TypedD<es, Con{A3, Con{A2, Con{A1, Nil{}}}}, W.body(), W.word(W.succ(Bk.Term.Var{2n}))>,
    f1: TD.FitsD<es, W.nat(), A1>, f2: TD.FitsD<es, W.bool(), A2>, f3: TD.FitsD<es, W.word(Bk.Term.Var{1n}), A3>}

def wk.l3(+es: List<&2, Bk.Def>, +A1: Bk.Term, +A2: Bk.Term, f1: TD.FitsD<es, W.nat(), A1>, f2: TD.FitsD<es, W.bool(), A2>, x: LamAt<es, Con{A2, Con{A1, Nil{}}}, Bk.Quan.Q1{}, W.body(), Bk.Quan.Q1{}, W.word(Bk.Term.Var{1n}), W.word(W.succ(Bk.Term.Var{2n}))>) -> WKit<es>:
  match x:
    case LamAt{+A3, +B3, el, pf, fA, fB}:
      WKit{A1, A2, A3, TO.typed_fits(es, Con{A3, Con{A2, Con{A1, Nil{}}}}, W.body(), B3, W.word(W.succ(Bk.Term.Var{2n})), pf, fB), f1, f2, fA}

def wk.l2(+es: List<&2, Bk.Def>, +A1: Bk.Term, f1: TD.FitsD<es, W.nat(), A1>, x: LamAt<es, Con{A1, Nil{}}, Bk.Quan.Q1{}, F.Term.lam(W.body()), Bk.Quan.Q1{}, W.bool(), W.R2()>) -> WKit<es>:
  match x:
    case LamAt{+A2, +B2, el, pf, fA, fB}:
      wk.l3(es, A1, A2, f1, fA, lam_at(es, Con{A2, Con{A1, Nil{}}}, Bk.Quan.Q1{}, W.body(), Bk.Quan.Q1{}, W.word(Bk.Term.Var{1n}), W.word(W.succ(Bk.Term.Var{2n})), TO.typed_fits(es, Con{A2, Con{A1, Nil{}}}, F.Term.lam(W.body()), B2, W.R2(), pf, fB)))

def wk.l1(+es: List<&2, Bk.Def>, x: LamAt<es, Nil{}, Bk.Quan.Q0{}, F.Term.lam(F.Term.lam(W.body())), Bk.Quan.Q0{}, W.nat(), W.R1()>) -> WKit<es>:
  match x:
    case LamAt{+A1, +B1, el, pf, fA, fB}:
      wk.l2(es, A1, fA, lam_at(es, Con{A1, Nil{}}, Bk.Quan.Q1{}, F.Term.lam(W.body()), Bk.Quan.Q1{}, W.bool(), W.R2(), TO.typed_fits(es, Con{A1, Nil{}}, F.Term.lam(F.Term.lam(W.body())), B1, W.R1(), pf, fB)))

def wkit(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +hwc: {Ev.Book.get(es, F.Name.own(Pg.Program.name.wcon())) == Some{F.Def.wcon()} : Maybe<Bk.Def>}) -> WKit<es>:
  wk.l1(es, lam_at(es, Nil{}, Bk.Quan.Q0{}, F.Term.lam(F.Term.lam(W.body())), Bk.Quan.Q0{}, W.nat(), W.R1(), both.pv(es, W.type(), W.value(), RT.looked(es, es, book, F.Name.own(Pg.Program.name.wcon()), F.Def.wcon(), hwc))))

# %wcon at a Nat n, a bit and a word of n
def word_step(+es: List<&2, Bk.Def>, wk: WKit<es>, +w: Bk.Term, +bb: Bk.Term, +n: Bk.Term, pw: TD.TypedD<es, Nil{}, w, W.word(n)>, pb: TD.TypedD<es, Nil{}, bb, W.bool()>, pn: TD.TypedD<es, Nil{}, n, W.nat()>) ->
  TD.TypedD<es, Nil{}, Pg.Program.ctor(Pg.Program.name.wcon(), [bb, w]), W.word(W.succ(n))>:
  match wk:
    case WKit{+A1, +A2, +A3, pwc, f1, f2, f3}:
      TB.typed_subst(es, Con{A3, Con{A2, Con{A1, Nil{}}}}, W.body(), W.word(W.succ(Bk.Term.Var{2n})), pwc, [w, bb, n], 0n, Nil{},
        TB.Sub.con{A3, w, [bb, n], Con{A2, Con{A1, Nil{}}}, TO.typed_fits(es, Nil{}, w, W.word(n), Ev.Term.subst(A3, [bb, n], 0n), pw, TD.FitsD.subst(es, W.word(Bk.Term.Var{1n}), A3, f3, [bb, n], 0n)),
          TB.Sub.con{A2, bb, [n], Con{A1, Nil{}}, TO.typed_fits(es, Nil{}, bb, W.bool(), Ev.Term.subst(A2, [n], 0n), pb, TD.FitsD.subst(es, W.bool(), A2, f2, [n], 0n)),
            TB.Sub.con{A1, n, Nil{}, Nil{}, TO.typed_fits(es, Nil{}, n, W.nat(), Ev.Term.subst(A1, Nil{}, 0n), pn, TD.FitsD.subst(es, W.nat(), A1, f1, Nil{}, 0n)), TB.Sub.any{{==}, {==}}, {==}, {==}, {==}},
            {==}, {==}, {==}},
          {==}, {==}, {==}})

# the successor of a Nat n is a Nat, by Word's domain in %wcon's type
def nat_step(+es: List<&2, Bk.Def>, nk: NatKit<es>, +w: Bk.Term, +bb: Bk.Term, +n: Bk.Term, pw: TD.TypedD<es, Nil{}, w, W.word(n)>, pb: TD.TypedD<es, Nil{}, bb, W.bool()>, pn: TD.TypedD<es, Nil{}, n, W.nat()>) ->
  TD.TypedD<es, Nil{}, W.succ(n), W.nat()>:
  match nk:
    case NatKit{+C2, ps, cs, n0}:
      TD.TypedD.conv{Ev.Term.subst(C2, [w, bb, n], 0n),
        TB.typed_subst(es, W.ctx(), W.succ(Bk.Term.Var{2n}), C2, ps, [w, bb, n], 0n, Nil{},
          TB.Sub.con{W.word(Bk.Term.Var{1n}), w, [bb, n], Con{W.bool(), Con{W.nat(), Nil{}}}, pw,
            TB.Sub.con{W.bool(), bb, [n], Con{W.nat(), Nil{}}, pb,
              TB.Sub.con{W.nat(), n, Nil{}, Nil{}, pn, TB.Sub.any{{==}, {==}}, {==}, {==}, {==}},
              {==}, {==}, {==}},
            {==}, {==}, {==}}),
        TD.FitsD.conv{TD.ConvD.subst(es, C2, W.nat(), cs, [w, bb, n], 0n)}}

def bit_typed(-es: List<&2, Bk.Def>, +pt: TD.TypedD<es, Nil{}, Pg.Program.bit(True{}), W.bool()>, +pf: TD.TypedD<es, Nil{}, Pg.Program.bit(False{}), W.bool()>, b: Bool) -> TD.TypedD<es, Nil{}, Pg.Program.bit(b), W.bool()>:
  match b:
    case True{}:
      pt
    case False{}:
      pf

# a word of n is typed at Word of n, and n at Nat
type WN<-es: List<&2, Bk.Def>, -n: Nat, -w: Word(n)> is Data:
  WN{pw: TD.TypedD<es, Nil{}, Pg.Program.word(n, w), W.word(F.Term.of_nat(n))>, pn: TD.TypedD<es, Nil{}, F.Term.of_nat(n), W.nat()>}

def wn.step(+es: List<&2, Bk.Def>, +wk: WKit<es>, +nk: NatKit<es>, +p: Nat, +b: Bool, +t: Word(p), +pb: TD.TypedD<es, Nil{}, Pg.Program.bit(b), W.bool()>, x: WN<es, p, t>) -> WN<es, 1n+p, WCon{b, t}>:
  match x:
    case WN{+pw, +pn}:
      WN{word_step(es, wk, Pg.Program.word(p, t), Pg.Program.bit(b), F.Term.of_nat(p), pw, pb, pn), nat_step(es, nk, Pg.Program.word(p, t), Pg.Program.bit(b), F.Term.of_nat(p), pw, pb, pn)}

def word_nat(+es: List<&2, Bk.Def>, +wk: WKit<es>, +nk: NatKit<es>, +pt: TD.TypedD<es, Nil{}, Pg.Program.bit(True{}), W.bool()>, +pf: TD.TypedD<es, Nil{}, Pg.Program.bit(False{}), W.bool()>,
  +p0: TD.TypedD<es, Nil{}, Pg.Program.ctor(Pg.Program.name.wnil(), []), W.word(F.Term.of_nat(0n))>, n: Nat, +w: Word(n)) -> WN<es, n, w>:
  match n:
    case 0n:
      WN{p0, nat_kit.n0(es, nk)}
    case 1n++p:
      match w:
        case WCon{+b, +t}:
          wn.step(es, wk, nk, p, b, t, bit_typed(es, pt, pf, b), word_nat(es, wk, nk, pt, pf, p0, p, t))

def wn.pw(-es: List<&2, Bk.Def>, -n: Nat, -w: Word(n), x: WN<es, n, w>) -> TD.TypedD<es, Nil{}, Pg.Program.word(n, w), W.word(F.Term.of_nat(n))>:
  match x:
    case WN{pw, pn}:
      pw

# Bytes
# -----

# the body of %con, under the domains its binders have
type CKit<-es: List<&2, Bk.Def>> is Data:
  CKit{A1: Bk.Term, A2: Bk.Term, pc: TD.TypedD<es, Con{A2, Con{A1, Nil{}}}, C.body(), F.Type.bytes()>, f1: TD.FitsD<es, F.Type.byte(), A1>, f2: TD.FitsD<es, F.Type.bytes(), A2>}

def ck.l2(+es: List<&2, Bk.Def>, +A1: Bk.Term, f1: TD.FitsD<es, F.Type.byte(), A1>, x: LamAt<es, Con{A1, Nil{}}, Bk.Quan.Q1{}, C.body(), Bk.Quan.Q1{}, F.Type.bytes(), F.Type.bytes()>) -> CKit<es>:
  match x:
    case LamAt{+A2, +B2, el, pf, fA, fB}:
      CKit{A1, A2, TO.typed_fits(es, Con{A2, Con{A1, Nil{}}}, C.body(), B2, F.Type.bytes(), pf, fB), f1, fA}

def ck.l1(+es: List<&2, Bk.Def>, x: LamAt<es, Nil{}, Bk.Quan.Q1{}, F.Term.lam(C.body()), Bk.Quan.Q1{}, F.Type.byte(), F.Term.all(F.Type.bytes(), F.Type.bytes())>) -> CKit<es>:
  match x:
    case LamAt{+A1, +B1, el, pf, fA, fB}:
      ck.l2(es, A1, fA, lam_at(es, Con{A1, Nil{}}, Bk.Quan.Q1{}, C.body(), Bk.Quan.Q1{}, F.Type.bytes(), F.Type.bytes(), TO.typed_fits(es, Con{A1, Nil{}}, F.Term.lam(C.body()), B1, F.Term.all(F.Type.bytes(), F.Type.bytes()), pf, fB)))

def ckit(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +hc: {Ev.Book.get(es, F.Name.own(Pg.Program.name.con())) == Some{F.Def.con()} : Maybe<Bk.Def>}) -> CKit<es>:
  ck.l1(es, lam_at(es, Nil{}, Bk.Quan.Q1{}, F.Term.lam(C.body()), Bk.Quan.Q1{}, F.Type.byte(), F.Term.all(F.Type.bytes(), F.Type.bytes()),
    both.pv(es, F.Term.all(F.Type.byte(), F.Term.all(F.Type.bytes(), F.Type.bytes())), F.Term.lam(F.Term.lam(C.body())), RT.looked(es, es, book, F.Name.own(Pg.Program.name.con()), F.Def.con(), hc))))

# %con at a byte and bytes
def con_step(+es: List<&2, Bk.Def>, ck: CKit<es>, +a: Bk.Term, +b: Bk.Term, pa: TD.TypedD<es, Nil{}, a, F.Type.byte()>, pb: TD.TypedD<es, Nil{}, b, F.Type.bytes()>) -> TD.TypedD<es, Nil{}, Pg.Program.ctor(Pg.Program.name.con(), [a, b]), F.Type.bytes()>:
  match ck:
    case CKit{+A1, +A2, pc, f1, f2}:
      TO.typed_inst2(es, Nil{}, A1, A2, a, b, C.body(), F.Type.bytes(), pc, TO.typed_fits(es, Nil{}, a, F.Type.byte(), A1, pa, f1), TO.typed_fits(es, Nil{}, b, F.Type.bytes(), Ev.Term.inst(A2, a), pb, TD.FitsD.subst(es, F.Type.bytes(), A2, f2, [a], 0n)))

def bytes.go(+es: List<&2, Bk.Def>, +ck: CKit<es>, +pnil: TD.TypedD<es, Nil{}, Pg.Program.ctor(Pg.Program.name.nil(), []), F.Type.bytes()>, +wk: WKit<es>, +nk: NatKit<es>,
  +pt: TD.TypedD<es, Nil{}, Pg.Program.bit(True{}), W.bool()>, +pf: TD.TypedD<es, Nil{}, Pg.Program.bit(False{}), W.bool()>, +p0: TD.TypedD<es, Nil{}, Pg.Program.ctor(Pg.Program.name.wnil(), []), W.word(F.Term.of_nat(0n))>,
  i: List<&2, Word(8n)>) -> TD.TypedD<es, Nil{}, Pg.Program.bytes(i), F.Type.bytes()>:
  match i:
    case Nil{}:
      pnil
    case Con{+w, +rest}:
      con_step(es, ck, Pg.Program.word(8n, w), Pg.Program.bytes(rest), wn.pw(es, 8n, w, word_nat(es, wk, nk, pt, pf, p0, 8n, w)), bytes.go(es, ck, pnil, wk, nk, pt, pf, p0, rest))

def bytes.st(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), st: B.Starts<es>, +i: List<&2, Word(8n)>) -> TD.TypedD<es, Nil{}, Pg.Program.bytes(i), F.Type.bytes()>:
  match st:
    case B.Starts{+hn, +ht, +hf, +hwn, +hwc, +hc}:
      bytes.go(es, ckit(es, book, hc),
        both.pv(es, F.Type.bytes(), Pg.Program.ctor(Pg.Program.name.nil(), []), RT.looked(es, es, book, F.Name.own(Pg.Program.name.nil()), F.Def.own(Pg.Program.name.nil(), F.Type.bytes(), Pg.Program.ctor(Pg.Program.name.nil(), [])), hn)),
        wkit(es, book, hwc), nat_kit.book(es, book, hwn, hwc),
        both.pv(es, W.bool(), Pg.Program.bit(True{}), RT.looked(es, es, book, F.Name.own(Pg.Program.name.true()), F.Def.own(Pg.Program.name.true(), Bk.Term.Ref{F.Name.bool()}, Pg.Program.bit(True{})), ht)),
        both.pv(es, W.bool(), Pg.Program.bit(False{}), RT.looked(es, es, book, F.Name.own(Pg.Program.name.false()), F.Def.own(Pg.Program.name.false(), Bk.Term.Ref{F.Name.bool()}, Pg.Program.bit(False{})), hf)),
        both.pv(es, W.word(F.Term.of_nat(0n)), Pg.Program.ctor(Pg.Program.name.wnil(), []), RT.looked(es, es, book, F.Name.own(Pg.Program.name.wnil()), F.Def.own(Pg.Program.name.wnil(), F.Type.word(F.Term.of_nat(0n)), Pg.Program.ctor(Pg.Program.name.wnil(), [])), hwn)),
        i)

# %main
# -----

# the body of %main: main on its variable
def Main.body(q: Bk.Quan) -> Bk.Term:
  Bk.Term.App{q, Bk.Term.Ref{Pg.Program.name.main()}, Bk.Term.Var{0n}}

def main.at(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +q: Bk.Quan, +C: Bk.Term,
  +hm: {Ev.Book.get(es, F.Name.own(Pg.Program.name.main())) == Some{F.Def.main(q, C)} : Maybe<Bk.Def>}) -> LamAt<es, Nil{}, q, Main.body(q), Bk.Quan.Q1{}, F.Type.bytes(), C>:
  lam_at(es, Nil{}, q, Main.body(q), Bk.Quan.Q1{}, F.Type.bytes(), C, both.pv(es, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}, Bk.Term.Lam{q, Main.body(q)}, RT.looked(es, es, book, F.Name.own(Pg.Program.name.main()), F.Def.main(q, C), hm)))

def live.of(q: Bk.Quan, el: {Ev.Quan.lives_as(Bk.Quan.Q1{}, q) == True{} : Bool}) -> {Ev.Quan.live(q) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      K.ff({Ev.Quan.live(Bk.Quan.Q0{}) == True{} : Bool}, el)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def main.live.at(-es: List<&2, Bk.Def>, +q: Bk.Quan, -C: Bk.Term, x: LamAt<es, Nil{}, q, Main.body(q), Bk.Quan.Q1{}, F.Type.bytes(), C>) -> {Ev.Quan.live(q) == True{} : Bool}:
  match x:
    case LamAt{A1, B1, el, pf, fA, fB}:
      live.of(q, el)

# the quantity at which %main applies main is live
def main.live(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +q: Bk.Quan, +C: Bk.Term,
  +hm: {Ev.Book.get(es, F.Name.own(Pg.Program.name.main())) == Some{F.Def.main(q, C)} : Maybe<Bk.Def>}) -> {Ev.Quan.live(q) == True{} : Bool}:
  main.live.at(es, q, C, main.at(es, book, q, C, hm))

def start.at(+es: List<&2, Bk.Def>, +q: Bk.Quan, +C: Bk.Term, +i: List<&2, Word(8n)>, x: LamAt<es, Nil{}, q, Main.body(q), Bk.Quan.Q1{}, F.Type.bytes(), C>,
  pi: TD.TypedD<es, Nil{}, Pg.Program.bytes(i), F.Type.bytes()>) -> TD.TypedD<es, Nil{}, Sw.Main.at(q, i), Ev.Term.inst(C, Pg.Program.bytes(i))>:
  match x:
    case LamAt{+A1, +B1, el, pf, fA, fB}:
      TO.typed_inst(es, Nil{}, A1, Pg.Program.bytes(i), Main.body(q), C, TO.typed_fits(es, Con{A1, Nil{}}, Main.body(q), B1, C, pf, fB), TO.typed_fits(es, Nil{}, Pg.Program.bytes(i), F.Type.bytes(), A1, pi, fA))

# the bytes of an input are typed at F.Type.bytes
def bytes.typed(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool}, +st: B.Starts<es>, +i: List<&2, Word(8n)>) ->
  TD.TypedD<es, Nil{}, Pg.Program.bytes(i), F.Type.bytes()>:
  bytes.st(es, book, st, i)

# main on the bytes of an input has the codomain of %main's type there
def start.typed(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool}, +st: B.Starts<es>, +q: Bk.Quan, +C: Bk.Term,
  +hm: {Ev.Book.get(es, F.Name.own(Pg.Program.name.main())) == Some{F.Def.main(q, C)} : Maybe<Bk.Def>}, +i: List<&2, Word(8n)>) ->
  TD.TypedD<es, Nil{}, Sw.Main.at(q, i), Ev.Term.inst(C, Pg.Program.bytes(i))>:
  start.at(es, q, C, i, main.at(es, book, q, C, hm), bytes.typed(es, book, live, st, i))
