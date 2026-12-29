# Build: a found book's bytes are pairs of Q1 where Program.unbytes reads them (O3b, piece 3)
# ==========================================================================================
#
# The defs of the start (B.Starts) are typed with pairs of Q1 (Pg.Program.ctor, Pg.Program.bit) at F.Type.bytes, F.Type.word
# and Bool. Two pairs that fit one type have one quantity (SameSig of Theory's run_type_conv.bend). So, level by level
# through List, Word and Bool, a term at F.Type.bytes whose whole gives bytes has pairs of Q1 where unbytes and unword
# read, and gives the same bytes.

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
import ../../../Shared/shared.bend as Sd
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/typed_shift.bend as TS
import ../../../Theory/proofs/meta_subst.bend as MS
import ../../../Theory/proofs/run_type_conv.bend as RC
import ../../../Theory/proofs/run_type_fits.bend as RF
import ../../../Theory/proofs/run_type_gen.bend as RG
import ../../../Theory/proofs/run_type.bend as RT
import ../../Code/impl.bend as Cd
import ../../Prims/proofs/kit.bend as Pk
import ../../../Shared/proofs/kit.bend as K
import ../../../Theory/proofs/read_terms.bend as Rt

# Typing, read back
# -----------------

# a pair: its type converts with a pair type of its quantity
type TupAt<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -T: Bk.Term> is Data:
  TupAt{A: Bk.Term, B: Bk.Term, c: TD.ConvD<ds, T, Bk.Term.Sig{q, A, B}>, pa: TD.TypedD<ds, G, a, A>, pb: TD.TypedD<ds, G, b, Ev.Term.inst(B, a)>}

def tup_at.gen(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +T: Bk.Term, y: RG.Typed<ds, G, Bk.Term.Tup{q, a, b}, T>) -> TupAt<ds, G, q, a, b, T>:
  match y:
    case RG.Typed{+U, g, fit}:
      match g:
        case RG.GenTup{+A, +B, pa, pb, +eU}:
          TupAt{A, B, RF.fits_same(ds, U, T, fit, Bk.Term.Sig{q, A, B}, eU, Bk.Term.Sig{q, A, B}, 2n, TD.ConvD.refl(ds, Bk.Term.Sig{q, A, B}), {==}, {==}), pa, pb}

def tup_at(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, G, Bk.Term.Tup{q, a, b}, T>) -> TupAt<ds, G, q, a, b, T>:
  tup_at.gen(ds, G, q, a, b, T, RG.gen(ds, G, Bk.Term.Tup{q, a, b}, T, p, T, {==}))

# a pair at a type that converts with a pair type
def split(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +T: Bk.Term, +r: Bk.Quan, +A: Bk.Term, +B: Bk.Term, p: TD.TypedD<ds, G, Bk.Term.Tup{q, a, b}, T>, c: TD.ConvD<ds, T, Bk.Term.Sig{r, A, B}>) -> RT.Parts<ds, G, q, a, b, r, A, B>:
  RT.parts(ds, G, q, a, b, r, A, B, TD.TypedD.conv{T, p, TD.FitsD.conv{c}})

# a λ at a function type: its body, under a domain that the asked domain fits
type LamAt<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -f: Bk.Term, -C: Bk.Term, -D: Bk.Term> is Data:
  LamAt{A: Bk.Term, fA: TD.FitsD<ds, C, A>, pf: TD.TypedD<ds, Con{A, G}, f, D>}

def lam_at.fit(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +f: Bk.Term, +p0: Bk.Quan, +A: Bk.Term, +B: Bk.Term, +p: Bk.Quan, +C: Bk.Term, +D: Bk.Term, pf: TD.TypedD<ds, Con{A, G}, f, B>, w: RF.AllFits<ds, p0, A, B, p, C, D>) -> LamAt<ds, G, f, C, D>:
  match w:
    case RF.AllFits{e, pA, pB}:
      LamAt{A, pA, TD.TypedD.conv{B, pf, pB}}

def lam_at.gen(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +q: Bk.Quan, +f: Bk.Term, +p: Bk.Quan, +C: Bk.Term, +D: Bk.Term, y: RG.Typed<ds, G, Bk.Term.Lam{q, f}, Bk.Term.All{p, C, D}>) -> LamAt<ds, G, f, C, D>:
  match y:
    case RG.Typed{+U, g, fit}:
      match g:
        case RG.GenLam{+p0, +A, +B, el, pd, pf, +eU}:
          lam_at.fit(ds, G, f, p0, A, B, p, C, D, pf, RF.fits_all(ds, p0, A, B, p, C, D, (%eU : TD.FitsD<ds, _, Bk.Term.All{p, C, D}>; fit)))

def lam_at(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +q: Bk.Quan, +f: Bk.Term, +p: Bk.Quan, +C: Bk.Term, +D: Bk.Term, y: TD.TypedD<ds, G, Bk.Term.Lam{q, f}, Bk.Term.All{p, C, D}>) -> LamAt<ds, G, f, C, D>:
  lam_at.gen(ds, G, q, f, p, C, D, RG.gen(ds, G, Bk.Term.Lam{q, f}, Bk.Term.All{p, C, D}, y, Bk.Term.All{p, C, D}, {==}))

def is_var(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Var{_}:
      True{}
    case _:
      False{}

def var_ix(t: Bk.Term) -> Nat:
  match t:
    case Bk.Term.Var{i}:
      i
    case _:
      0n

def not_var(-Z: Type, -t: Bk.Term, -s: Bk.Term, -i: Nat, hv: {t == Bk.Term.Var{i} : Bk.Term}, et: {t == s : Bk.Term}, n: {is_var(s) == False{} : Bool}) -> Z:
  Pk.ft(Z, Equal.trans(Bool, True{}, is_var(s), False{}, Equal.cong(Bk.Term, Bool, x => is_var(x), Bk.Term.Var{i}, s, Equal.trans(Bk.Term, Bk.Term.Var{i}, t, s, Equal.sym(Bk.Term, t, Bk.Term.Var{i}, hv), et)), n))

# a variable: the type of its place in the context fits its type
def var_fits(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, T>, +i: Nat, +A: Bk.Term, eg: {Th.Ctx.get(G, i) == Some{A} : Maybe<Bk.Term>}, hv: {t == Bk.Term.Var{i} : Bk.Term}) -> TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>:
  match p:
    case TD.TypedD.var{+j, +A1, +eg1, +et, +eT}:
      +ij = Equal.cong(Bk.Term, Nat, x => var_ix(x), Bk.Term.Var{i}, Bk.Term.Var{j}, Equal.trans(Bk.Term, Bk.Term.Var{i}, t, Bk.Term.Var{j}, Equal.sym(Bk.Term, t, Bk.Term.Var{i}, hv), et))
      +aa = TS.some_inj(A, A1, Equal.trans(Maybe<Bk.Term>, Some{A}, Th.Ctx.get(G, i), Some{A1}, Equal.sym(Maybe<Bk.Term>, Th.Ctx.get(G, i), Some{A}, eg), (%Equal.sym(Nat, i, j, ij) : {Th.Ctx.get(G, _) == Some{A1} : Maybe<Bk.Term>}; eg1)))
      %Equal.sym(Bk.Term, T, Ev.Term.shift(A1, 1n+j, 0n), eT) : TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), _>
      %ij : TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), Ev.Term.shift(A1, 1n+_, 0n)>
      %aa : TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), Ev.Term.shift(_, 1n+i, 0n)>
      RC.fits_refl(ds, Ev.Term.shift(A, 1n+i, 0n))
    case TD.TypedD.conv{+U, +q, +c}:
      TD.FitsD.trans{U, var_fits(ds, G, t, U, q, i, A, eg, hv), c}
    case TD.TypedD.ref{+k, +n, +D, +v, +o, +eg1, +ec, +et, +eT}:
      not_var(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, t, Bk.Term.Ref{k}, i, hv, et, {==})
    case TD.TypedD.ann{+x, +pT, +px, +et}:
      not_var(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, t, Bk.Term.Ann{x, T}, i, hv, et, {==})
    case TD.TypedD.lett{+q, +v, +V, +f, +pv, +pd, +pf, +et}:
      not_var(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, t, Bk.Term.Let{q, v, f}, i, hv, et, {==})
    case TD.TypedD.typ{+q, +pq, +et, +eT}:
      not_var(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, t, Bk.Term.Typ{q}, i, hv, et, {==})
    case TD.TypedD.min{+a, +b, +pa, +pb, +et, +eT}:
      not_var(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, t, Bk.Term.Min{a, b}, i, hv, et, {==})
    case TD.TypedD.all{+q, +A0, +B, +pA, +pB, +et, +eT}:
      not_var(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, t, Bk.Term.All{q, A0, B}, i, hv, et, {==})
    case TD.TypedD.lam{+q, +p0, +A0, +B, +f, +el, +pd, +pf, +et, +eT}:
      not_var(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, t, Bk.Term.Lam{q, f}, i, hv, et, {==})
    case TD.TypedD.app{+q, +f, +x, +A0, +B, +pf, +px, +et, +eT}:
      not_var(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, t, Bk.Term.App{q, f, x}, i, hv, et, {==})
    case TD.TypedD.sig{+q, +A0, +B, +g, +pA, +pB, +et, +eT}:
      not_var(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, t, Bk.Term.Sig{q, A0, B}, i, hv, et, {==})
    case TD.TypedD.tup{+q, +a, +b, +A0, +B, +pa, +pb, +et, +eT}:
      not_var(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, t, Bk.Term.Tup{q, a, b}, i, hv, et, {==})
    case TD.TypedD.prj{+q, +r, +h, +A0, +B, +P, +el, +ph, +et, +eT}:
      not_var(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, t, Bk.Term.Prj{h}, i, hv, et, {==})
    case TD.TypedD.enu{+ks, +et, +eT}:
      not_var(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, t, Bk.Term.Enu{ks}, i, hv, et, {==})
    case TD.TypedD.lab{+k, +ks, +ek, +et, +eT}:
      not_var(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, t, Bk.Term.Lab{k}, i, hv, et, {==})
    case TD.TypedD.mat{+q, +k, +ks, +h, +m, +P, +el, +ek, +ph, +pm, +et, +eT}:
      not_var(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, t, Bk.Term.Mat{k, h, m}, i, hv, et, {==})
    case TD.TypedD.efq{+q, +P, +el, +et, +eT}:
      not_var(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, t, Bk.Term.Efq{}, i, hv, et, {==})
    case TD.TypedD.eql{+a, +b, +A0, +pA, +pa, +pb, +et, +eT}:
      not_var(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, t, Bk.Term.Eql{a, b, A0}, i, hv, et, {==})
    case TD.TypedD.rfl{+a, +b, +A0, +c, +et, +eT}:
      not_var(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, t, Bk.Term.Rfl{}, i, hv, et, {==})
    case TD.TypedD.rwt{+e, +P, +f, +a, +b, +A0, +pe, +pP, +pt, +pf, +et}:
      not_var(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, t, Bk.Term.Rwt{e, P, f}, i, hv, et, {==})

# A type converts with a pair type of quantity 1
type SigOf<-ds: List<&2, Bk.Def>, -T: Bk.Term> is Data:
  SigOf{A: Bk.Term, B: Bk.Term, c: TD.ConvD<ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}>}

def sig_of.at(+ds: List<&2, Bk.Def>, +G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, +T: Bk.Term, x: TupAt<ds, G, Bk.Quan.Q1{}, a, b, T>) -> SigOf<ds, T>:
  match x:
    case TupAt{+A, +B, c, pa, pb}:
      SigOf{A, B, c}

def parts_q(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -r: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -r0: Bk.Quan, -A0: Bk.Term, -B0: Bk.Term, x: RT.Parts<ds, G, r, a, b, r0, A0, B0>) -> {r == r0 : Bk.Quan}:
  match x:
    case RT.Parts{e, pa, pb}:
      e

# a pair at such a type has quantity 1
def q1_of(+ds: List<&2, Bk.Def>, +T: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, s: SigOf<ds, T>, p: TD.TypedD<ds, Nil{}, Bk.Term.Tup{q, a, b}, T>) -> {q == Bk.Quan.Q1{} : Bk.Quan}:
  match s:
    case SigOf{+A, +B, c}:
      parts_q(ds, Nil{}, q, a, b, Bk.Quan.Q1{}, A, B, split(ds, Nil{}, q, a, b, T, Bk.Quan.Q1{}, A, B, p, c))

# a term at a type that such a type fits has that type
def retype(+ds: List<&2, Bk.Def>, +x: Bk.Term, +M: Bk.Term, +X: Bk.Term, s: SigOf<ds, M>, px: TD.TypedD<ds, Nil{}, x, X>, f: TD.FitsD<ds, M, X>) -> TD.TypedD<ds, Nil{}, x, M>:
  match s:
    case SigOf{+A, +B, +c}:
      TD.TypedD.conv{X, px, TD.FitsD.conv{RC.conv(ds, X, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, M, RF.fits_same(ds, M, X, f, M, {==}, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, 2n, c, {==}, {==}), TD.ConvD.sym(ds, M, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, c))}}

# The constructors with two fields
# --------------------------------

# the body of a constructor k with two fields, under them: its type T, the type of its first field X
# (that the type of the first variable fits) and of its second R (that the type of the second fits)
type Ctor2<-ds: List<&2, Bk.Def>, -T: Bk.Term, -k: List<&2, Word(8n)>, -A1: Bk.Term, -A2: Bk.Term> is Data:
  Ctor2{P: Bk.Term, Q: Bk.Term, X: Bk.Term, Y: Bk.Term, R: Bk.Term, S: Bk.Term,
    c1: TD.ConvD<ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, P, Q}>,
    c2: TD.ConvD<ds, Ev.Term.inst(Q, Bk.Term.Lab{k}), Bk.Term.Sig{Bk.Quan.Q1{}, X, Y}>,
    f2: TD.FitsD<ds, Ev.Term.shift(A1, 2n, 0n), X>,
    c3: TD.ConvD<ds, Ev.Term.inst(Y, Bk.Term.Var{1n}), Bk.Term.Sig{Bk.Quan.Q1{}, R, S}>,
    f3: TD.FitsD<ds, Ev.Term.shift(A2, 1n, 0n), R>}

def ctor2.c(+ds: List<&2, Bk.Def>, +G0: List<&2, Bk.Term>, +A1: Bk.Term, +A2: Bk.Term, +k: List<&2, Word(8n)>, +T: Bk.Term, +P: Bk.Term, +Q: Bk.Term, +X: Bk.Term, +Y: Bk.Term, c1: TD.ConvD<ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, P, Q}>, c2: TD.ConvD<ds, Ev.Term.inst(Q, Bk.Term.Lab{k}), Bk.Term.Sig{Bk.Quan.Q1{}, X, Y}>, f2: TD.FitsD<ds, Ev.Term.shift(A1, 2n, 0n), X>, x: TupAt<ds, Con{A2, Con{A1, G0}}, Bk.Quan.Q1{}, Bk.Term.Var{0n}, Bk.Term.Lab{Pg.Program.name.unit()}, Ev.Term.inst(Y, Bk.Term.Var{1n})>) -> Ctor2<ds, T, k, A1, A2>:
  match x:
    case TupAt{+R, +S, c3, pr, ps}:
      Ctor2{P, Q, X, Y, R, S, c1, c2, f2, c3, var_fits(ds, Con{A2, Con{A1, G0}}, Bk.Term.Var{0n}, R, pr, 0n, A2, {==}, {==})}

def ctor2.b(+ds: List<&2, Bk.Def>, +G0: List<&2, Bk.Term>, +A1: Bk.Term, +A2: Bk.Term, +k: List<&2, Word(8n)>, +T: Bk.Term, +P: Bk.Term, +Q: Bk.Term, c1: TD.ConvD<ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, P, Q}>, x: TupAt<ds, Con{A2, Con{A1, G0}}, Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{0n}, Bk.Term.Lab{Pg.Program.name.unit()}}, Ev.Term.inst(Q, Bk.Term.Lab{k})>) -> Ctor2<ds, T, k, A1, A2>:
  match x:
    case TupAt{+X, +Y, c2, px, py}:
      ctor2.c(ds, G0, A1, A2, k, T, P, Q, X, Y, c1, c2, var_fits(ds, Con{A2, Con{A1, G0}}, Bk.Term.Var{1n}, X, px, 1n, A1, {==}, {==}), tup_at(ds, Con{A2, Con{A1, G0}}, Bk.Quan.Q1{}, Bk.Term.Var{0n}, Bk.Term.Lab{Pg.Program.name.unit()}, Ev.Term.inst(Y, Bk.Term.Var{1n}), py))

def ctor2.a(+ds: List<&2, Bk.Def>, +G0: List<&2, Bk.Term>, +A1: Bk.Term, +A2: Bk.Term, +k: List<&2, Word(8n)>, +T: Bk.Term, x: TupAt<ds, Con{A2, Con{A1, G0}}, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{0n}, Bk.Term.Lab{Pg.Program.name.unit()}}}, T>) -> Ctor2<ds, T, k, A1, A2>:
  match x:
    case TupAt{+P, +Q, c1, pa, pb}:
      ctor2.b(ds, G0, A1, A2, k, T, P, Q, c1, tup_at(ds, Con{A2, Con{A1, G0}}, Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{0n}, Bk.Term.Lab{Pg.Program.name.unit()}}, Ev.Term.inst(Q, Bk.Term.Lab{k}), pb))

def ctor2(+ds: List<&2, Bk.Def>, +G0: List<&2, Bk.Term>, +A1: Bk.Term, +A2: Bk.Term, +k: List<&2, Word(8n)>, +T: Bk.Term, p: TD.TypedD<ds, Con{A2, Con{A1, G0}}, Pg.Program.ctor(k, [Bk.Term.Var{1n}, Bk.Term.Var{0n}]), T>) -> Ctor2<ds, T, k, A1, A2>:
  ctor2.a(ds, G0, A1, A2, k, T, tup_at(ds, Con{A2, Con{A1, G0}}, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{0n}, Bk.Term.Lab{Pg.Program.name.unit()}}}, T, p))

# Its instances
# -------------
#
# Each conversion of Ctor2 holds with any terms put in for the variables (TD.ConvD.subst), and the
# second field's type is read at the first field put in (MS.inst_subst). So a pair at an instance
# of T has quantity 1 at the first three levels, and its fields have the instances of X and R.

# the first field
type StB<-ds: List<&2, Bk.Def>, -q2: Bk.Quan, -x: Bk.Term, -F1: Bk.Term> is Data:
  StB{e2: {q2 == Bk.Quan.Q1{} : Bk.Quan}, X: Bk.Term, px: TD.TypedD<ds, Nil{}, x, X>, fx: TD.FitsD<ds, F1, X>}

def stage_b.b(+ds: List<&2, Bk.Def>, +A1: Bk.Term, +X: Bk.Term, +z0: Bk.Term, +x: Bk.Term, +e: List<&2, Bk.Term>, +q2: Bk.Quan, +d: Bk.Term, +Y1: Bk.Term, f2: TD.FitsD<ds, Ev.Term.shift(A1, 2n, 0n), X>, y: RT.Parts<ds, Nil{}, q2, x, d, Bk.Quan.Q1{}, Ev.Term.subst(X, Con{z0, Con{x, e}}, 0n), Y1>) -> StB<ds, q2, x, Ev.Term.subst(Ev.Term.shift(A1, 2n, 0n), Con{z0, Con{x, e}}, 0n)>:
  match y:
    case RT.Parts{e2, px, pd}:
      StB{e2, Ev.Term.subst(X, Con{z0, Con{x, e}}, 0n), px, TD.FitsD.subst(ds, Ev.Term.shift(A1, 2n, 0n), X, f2, Con{z0, Con{x, e}}, 0n)}

def stage_b.a(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +A1: Bk.Term, +P: Bk.Term, +Q: Bk.Term, +X: Bk.Term, +Y: Bk.Term, +z0: Bk.Term, +x: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +q2: Bk.Quan, +d: Bk.Term, c2: TD.ConvD<ds, Ev.Term.inst(Q, Bk.Term.Lab{k}), Bk.Term.Sig{Bk.Quan.Q1{}, X, Y}>, f2: TD.FitsD<ds, Ev.Term.shift(A1, 2n, 0n), X>, y: RT.Parts<ds, Nil{}, q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, d}, Bk.Quan.Q1{}, Ev.Term.subst(P, Con{z0, Con{x, e}}, 0n), Ev.Term.subst(Q, Con{z0, Con{x, e}}, 1n)>) -> StB<ds, q2, x, Ev.Term.subst(Ev.Term.shift(A1, 2n, 0n), Con{z0, Con{x, e}}, 0n)>:
  match y:
    case RT.Parts{e1, pa, pb}:
      stage_b.b(ds, A1, X, z0, x, e, q2, d, Ev.Term.subst(Y, Con{z0, Con{x, e}}, 1n), f2, split(ds, Nil{}, q2, x, d, Ev.Term.inst(Ev.Term.subst(Q, Con{z0, Con{x, e}}, 1n), Bk.Term.Lab{k}), Bk.Quan.Q1{}, Ev.Term.subst(X, Con{z0, Con{x, e}}, 0n), Ev.Term.subst(Y, Con{z0, Con{x, e}}, 1n), pb, (%MS.inst_subst(Q, Bk.Term.Lab{k}, Con{z0, Con{x, e}}, 0n) : TD.ConvD<ds, _, Bk.Term.Sig{Bk.Quan.Q1{}, Ev.Term.subst(X, Con{z0, Con{x, e}}, 0n), Ev.Term.subst(Y, Con{z0, Con{x, e}}, 1n)}>; TD.ConvD.subst(ds, Ev.Term.inst(Q, Bk.Term.Lab{k}), Bk.Term.Sig{Bk.Quan.Q1{}, X, Y}, c2, Con{z0, Con{x, e}}, 0n))))

def stage_b(+ds: List<&2, Bk.Def>, +T: Bk.Term, +k: List<&2, Word(8n)>, +A1: Bk.Term, +A2: Bk.Term, c: Ctor2<ds, T, k, A1, A2>, +z0: Bk.Term, +x: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +q2: Bk.Quan, +d: Bk.Term, pu: TD.TypedD<ds, Nil{}, Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, d}}, Ev.Term.subst(T, Con{z0, Con{x, e}}, 0n)>) -> StB<ds, q2, x, Ev.Term.subst(Ev.Term.shift(A1, 2n, 0n), Con{z0, Con{x, e}}, 0n)>:
  match c:
    case Ctor2{+P, +Q, +X, +Y, +R, +S, c1, c2, f2, c3, f3}:
      stage_b.a(ds, k, A1, P, Q, X, Y, z0, x, e, q, q2, d, c2, f2, split(ds, Nil{}, q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, d}, Ev.Term.subst(T, Con{z0, Con{x, e}}, 0n), Bk.Quan.Q1{}, Ev.Term.subst(P, Con{z0, Con{x, e}}, 0n), Ev.Term.subst(Q, Con{z0, Con{x, e}}, 1n), pu, TD.ConvD.subst(ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, P, Q}, c1, Con{z0, Con{x, e}}, 0n)))

# the second field
type StC<-ds: List<&2, Bk.Def>, -q3: Bk.Quan, -y: Bk.Term, -F2: Bk.Term> is Data:
  StC{e3: {q3 == Bk.Quan.Q1{} : Bk.Quan}, R: Bk.Term, py: TD.TypedD<ds, Nil{}, y, R>, fy: TD.FitsD<ds, F2, R>}

def stage_c.c(+ds: List<&2, Bk.Def>, +A2: Bk.Term, +R: Bk.Term, +x: Bk.Term, +y: Bk.Term, +e: List<&2, Bk.Term>, +q3: Bk.Quan, +z: Bk.Term, +S1: Bk.Term, f3: TD.FitsD<ds, Ev.Term.shift(A2, 1n, 0n), R>, w: RT.Parts<ds, Nil{}, q3, y, z, Bk.Quan.Q1{}, Ev.Term.subst(R, Con{y, Con{x, e}}, 0n), S1>) -> StC<ds, q3, y, Ev.Term.subst(Ev.Term.shift(A2, 1n, 0n), Con{y, Con{x, e}}, 0n)>:
  match w:
    case RT.Parts{e3, py, pz}:
      StC{e3, Ev.Term.subst(R, Con{y, Con{x, e}}, 0n), py, TD.FitsD.subst(ds, Ev.Term.shift(A2, 1n, 0n), R, f3, Con{y, Con{x, e}}, 0n)}

def stage_c.b(+ds: List<&2, Bk.Def>, +A2: Bk.Term, +X: Bk.Term, +Y: Bk.Term, +R: Bk.Term, +S: Bk.Term, +x: Bk.Term, +y: Bk.Term, +e: List<&2, Bk.Term>, +q2: Bk.Quan, +q3: Bk.Quan, +z: Bk.Term, c3: TD.ConvD<ds, Ev.Term.inst(Y, Bk.Term.Var{1n}), Bk.Term.Sig{Bk.Quan.Q1{}, R, S}>, f3: TD.FitsD<ds, Ev.Term.shift(A2, 1n, 0n), R>, w: RT.Parts<ds, Nil{}, q2, x, Bk.Term.Tup{q3, y, z}, Bk.Quan.Q1{}, Ev.Term.subst(X, Con{y, Con{x, e}}, 0n), Ev.Term.subst(Y, Con{y, Con{x, e}}, 1n)>) -> StC<ds, q3, y, Ev.Term.subst(Ev.Term.shift(A2, 1n, 0n), Con{y, Con{x, e}}, 0n)>:
  match w:
    case RT.Parts{e2, px, pd}:
      stage_c.c(ds, A2, R, x, y, e, q3, z, Ev.Term.subst(S, Con{y, Con{x, e}}, 1n), f3, split(ds, Nil{}, q3, y, z, Ev.Term.inst(Ev.Term.subst(Y, Con{y, Con{x, e}}, 1n), x), Bk.Quan.Q1{}, Ev.Term.subst(R, Con{y, Con{x, e}}, 0n), Ev.Term.subst(S, Con{y, Con{x, e}}, 1n), pd, (%MS.inst_subst(Y, Bk.Term.Var{1n}, Con{y, Con{x, e}}, 0n) : TD.ConvD<ds, _, Bk.Term.Sig{Bk.Quan.Q1{}, Ev.Term.subst(R, Con{y, Con{x, e}}, 0n), Ev.Term.subst(S, Con{y, Con{x, e}}, 1n)}>; TD.ConvD.subst(ds, Ev.Term.inst(Y, Bk.Term.Var{1n}), Bk.Term.Sig{Bk.Quan.Q1{}, R, S}, c3, Con{y, Con{x, e}}, 0n))))

def stage_c.a(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +A2: Bk.Term, +P: Bk.Term, +Q: Bk.Term, +X: Bk.Term, +Y: Bk.Term, +R: Bk.Term, +S: Bk.Term, +x: Bk.Term, +y: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +z: Bk.Term, c2: TD.ConvD<ds, Ev.Term.inst(Q, Bk.Term.Lab{k}), Bk.Term.Sig{Bk.Quan.Q1{}, X, Y}>, c3: TD.ConvD<ds, Ev.Term.inst(Y, Bk.Term.Var{1n}), Bk.Term.Sig{Bk.Quan.Q1{}, R, S}>, f3: TD.FitsD<ds, Ev.Term.shift(A2, 1n, 0n), R>, w: RT.Parts<ds, Nil{}, q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, y, z}}, Bk.Quan.Q1{}, Ev.Term.subst(P, Con{y, Con{x, e}}, 0n), Ev.Term.subst(Q, Con{y, Con{x, e}}, 1n)>) -> StC<ds, q3, y, Ev.Term.subst(Ev.Term.shift(A2, 1n, 0n), Con{y, Con{x, e}}, 0n)>:
  match w:
    case RT.Parts{e1, pa, pb}:
      stage_c.b(ds, A2, X, Y, R, S, x, y, e, q2, q3, z, c3, f3, split(ds, Nil{}, q2, x, Bk.Term.Tup{q3, y, z}, Ev.Term.inst(Ev.Term.subst(Q, Con{y, Con{x, e}}, 1n), Bk.Term.Lab{k}), Bk.Quan.Q1{}, Ev.Term.subst(X, Con{y, Con{x, e}}, 0n), Ev.Term.subst(Y, Con{y, Con{x, e}}, 1n), pb, (%MS.inst_subst(Q, Bk.Term.Lab{k}, Con{y, Con{x, e}}, 0n) : TD.ConvD<ds, _, Bk.Term.Sig{Bk.Quan.Q1{}, Ev.Term.subst(X, Con{y, Con{x, e}}, 0n), Ev.Term.subst(Y, Con{y, Con{x, e}}, 1n)}>; TD.ConvD.subst(ds, Ev.Term.inst(Q, Bk.Term.Lab{k}), Bk.Term.Sig{Bk.Quan.Q1{}, X, Y}, c2, Con{y, Con{x, e}}, 0n))))

def stage_c(+ds: List<&2, Bk.Def>, +T: Bk.Term, +k: List<&2, Word(8n)>, +A1: Bk.Term, +A2: Bk.Term, c: Ctor2<ds, T, k, A1, A2>, +x: Bk.Term, +y: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +z: Bk.Term, pu: TD.TypedD<ds, Nil{}, Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, y, z}}}, Ev.Term.subst(T, Con{y, Con{x, e}}, 0n)>) -> StC<ds, q3, y, Ev.Term.subst(Ev.Term.shift(A2, 1n, 0n), Con{y, Con{x, e}}, 0n)>:
  match c:
    case Ctor2{+P, +Q, +X, +Y, +R, +S, c1, c2, f2, c3, f3}:
      stage_c.a(ds, k, A2, P, Q, X, Y, R, S, x, y, e, q, q2, q3, z, c2, c3, f3, split(ds, Nil{}, q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, y, z}}, Ev.Term.subst(T, Con{y, Con{x, e}}, 0n), Bk.Quan.Q1{}, Ev.Term.subst(P, Con{y, Con{x, e}}, 0n), Ev.Term.subst(Q, Con{y, Con{x, e}}, 1n), pu, TD.ConvD.subst(ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, P, Q}, c1, Con{y, Con{x, e}}, 0n)))

# The constructors of the start
# -----------------------------

# a constructor with two fields, of the types C1 and C2
type Ch<-ds: List<&2, Bk.Def>, -T: Bk.Term, -k: List<&2, Word(8n)>, -C1: Bk.Term, -C2: Bk.Term> is Data:
  Ch{A1: Bk.Term, A2: Bk.Term, fA1: TD.FitsD<ds, C1, A1>, fA2: TD.FitsD<ds, C2, A2>, c: Ctor2<ds, T, k, A1, A2>}

def ch.b(+ds: List<&2, Bk.Def>, +G0: List<&2, Bk.Term>, +T: Bk.Term, +k: List<&2, Word(8n)>, +C1: Bk.Term, +C2: Bk.Term, +A1: Bk.Term, fA1: TD.FitsD<ds, C1, A1>, x: LamAt<ds, Con{A1, G0}, Pg.Program.ctor(k, [Bk.Term.Var{1n}, Bk.Term.Var{0n}]), C2, T>) -> Ch<ds, T, k, C1, C2>:
  match x:
    case LamAt{+A2, fA2, pb}:
      Ch{A1, A2, fA1, fA2, ctor2(ds, G0, A1, A2, k, T, pb)}

def ch.a(+ds: List<&2, Bk.Def>, +G0: List<&2, Bk.Term>, +T: Bk.Term, +k: List<&2, Word(8n)>, +C1: Bk.Term, +C2: Bk.Term, x: LamAt<ds, G0, Bk.Term.Lam{Bk.Quan.Q1{}, Pg.Program.ctor(k, [Bk.Term.Var{1n}, Bk.Term.Var{0n}])}, C1, Bk.Term.All{Bk.Quan.Q1{}, C2, T}>) -> Ch<ds, T, k, C1, C2>:
  match x:
    case LamAt{+A1, fA1, pf}:
      ch.b(ds, G0, T, k, C1, C2, A1, fA1, lam_at(ds, Con{A1, G0}, Bk.Quan.Q1{}, Pg.Program.ctor(k, [Bk.Term.Var{1n}, Bk.Term.Var{0n}]), Bk.Quan.Q1{}, C2, T, pf))

def ch.con.at(+es: List<&2, Bk.Def>, x: RT.Both<es, RT.Def.type(F.Def.con()), RT.Def.body(F.Def.con())>) -> Ch<es, F.Type.bytes(), Pg.Program.name.con(), F.Type.byte(), F.Type.bytes()>:
  match x:
    case RT.Both{pT, pv}:
      ch.a(es, Nil{}, F.Type.bytes(), Pg.Program.name.con(), F.Type.byte(), F.Type.bytes(), lam_at(es, Nil{}, Bk.Quan.Q1{}, Bk.Term.Lam{Bk.Quan.Q1{}, Pg.Program.ctor(Pg.Program.name.con(), [Bk.Term.Var{1n}, Bk.Term.Var{0n}])}, Bk.Quan.Q1{}, F.Type.byte(), Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), F.Type.bytes()}, pv))

def ch.wcon.b(+es: List<&2, Bk.Def>, x: LamAt<es, Nil{}, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Lam{Bk.Quan.Q1{}, Pg.Program.ctor(Pg.Program.name.wcon(), [Bk.Term.Var{1n}, Bk.Term.Var{0n}])}}, Bk.Term.Ref{F.Name.nat()}, Bk.Term.All{Bk.Quan.Q1{}, Bk.Term.Ref{F.Name.bool()}, Bk.Term.All{Bk.Quan.Q1{}, F.Type.word(Bk.Term.Var{1n}), F.Type.word(Pg.Program.ctor(F.Name.succ(), [Bk.Term.Var{2n}]))}}>) -> Ch<es, F.Type.word(Pg.Program.ctor(F.Name.succ(), [Bk.Term.Var{2n}])), Pg.Program.name.wcon(), Bk.Term.Ref{F.Name.bool()}, F.Type.word(Bk.Term.Var{1n})>:
  match x:
    case LamAt{+A0, fA0, pf}:
      ch.a(es, [A0], F.Type.word(Pg.Program.ctor(F.Name.succ(), [Bk.Term.Var{2n}])), Pg.Program.name.wcon(), Bk.Term.Ref{F.Name.bool()}, F.Type.word(Bk.Term.Var{1n}), lam_at(es, [A0], Bk.Quan.Q1{}, Bk.Term.Lam{Bk.Quan.Q1{}, Pg.Program.ctor(Pg.Program.name.wcon(), [Bk.Term.Var{1n}, Bk.Term.Var{0n}])}, Bk.Quan.Q1{}, Bk.Term.Ref{F.Name.bool()}, Bk.Term.All{Bk.Quan.Q1{}, F.Type.word(Bk.Term.Var{1n}), F.Type.word(Pg.Program.ctor(F.Name.succ(), [Bk.Term.Var{2n}]))}, pf))

def ch.wcon.at(+es: List<&2, Bk.Def>, x: RT.Both<es, RT.Def.type(F.Def.wcon()), RT.Def.body(F.Def.wcon())>) -> Ch<es, F.Type.word(Pg.Program.ctor(F.Name.succ(), [Bk.Term.Var{2n}])), Pg.Program.name.wcon(), Bk.Term.Ref{F.Name.bool()}, F.Type.word(Bk.Term.Var{1n})>:
  match x:
    case RT.Both{pT, pv}:
      ch.wcon.b(es, lam_at(es, Nil{}, Bk.Quan.Q0{}, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Lam{Bk.Quan.Q1{}, Pg.Program.ctor(Pg.Program.name.wcon(), [Bk.Term.Var{1n}, Bk.Term.Var{0n}])}}, Bk.Quan.Q0{}, Bk.Term.Ref{F.Name.nat()}, Bk.Term.All{Bk.Quan.Q1{}, Bk.Term.Ref{F.Name.bool()}, Bk.Term.All{Bk.Quan.Q1{}, F.Type.word(Bk.Term.Var{1n}), F.Type.word(Pg.Program.ctor(F.Name.succ(), [Bk.Term.Var{2n}]))}}, pv))

def sig.at(+es: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +T: Bk.Term, x: RT.Both<es, T, Pg.Program.ctor(k, [])>) -> SigOf<es, T>:
  match x:
    case RT.Both{pT, pv}:
      sig_of.at(es, Nil{}, Bk.Term.Lab{k}, Bk.Term.Lab{Pg.Program.name.unit()}, T, tup_at(es, Nil{}, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{Pg.Program.name.unit()}, T, pv))

# what the proof reads of the start's constructors
type Facts<-es: List<&2, Bk.Def>> is Data:
  Facts{con: Ch<es, F.Type.bytes(), Pg.Program.name.con(), F.Type.byte(), F.Type.bytes()>, wcon: Ch<es, F.Type.word(Pg.Program.ctor(F.Name.succ(), [Bk.Term.Var{2n}])), Pg.Program.name.wcon(), Bk.Term.Ref{F.Name.bool()}, F.Type.word(Bk.Term.Var{1n})>, w0: SigOf<es, F.Type.word(F.Term.of_nat(0n))>, bo: SigOf<es, Bk.Term.Ref{F.Name.bool()}>}

def facts(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), st: B.Starts<es>) -> Facts<es>:
  match st:
    case B.Starts{+nil, +t1, +f1, +wnil, +wcon, +con}:
      Facts{ch.con.at(es, RT.looked(es, es, book, F.Name.own(Pg.Program.name.con()), F.Def.con(), con)), ch.wcon.at(es, RT.looked(es, es, book, F.Name.own(Pg.Program.name.wcon()), F.Def.wcon(), wcon)), sig.at(es, Pg.Program.name.wnil(), F.Type.word(F.Term.of_nat(0n)), RT.looked(es, es, book, F.Name.own(Pg.Program.name.wnil()), F.Def.own(Pg.Program.name.wnil(), F.Type.word(F.Term.of_nat(0n)), Pg.Program.ctor(Pg.Program.name.wnil(), [])), wnil)), sig.at(es, Pg.Program.name.true(), Bk.Term.Ref{F.Name.bool()}, RT.looked(es, es, book, F.Name.own(Pg.Program.name.true()), F.Def.own(Pg.Program.name.true(), Bk.Term.Ref{F.Name.bool()}, Pg.Program.bit(True{})), t1))}

# Reading the fields
# ------------------

# a quantity is 1, and the field has the type M
type Fld<-ds: List<&2, Bk.Def>, -q: Bk.Quan, -x: Bk.Term, -M: Bk.Term> is Data:
  Fld{e: {q == Bk.Quan.Q1{} : Bk.Quan}, p: TD.TypedD<ds, Nil{}, x, M>}

def Fld.e(-ds: List<&2, Bk.Def>, -q: Bk.Quan, -x: Bk.Term, -M: Bk.Term, f: Fld<ds, q, x, M>) -> {q == Bk.Quan.Q1{} : Bk.Quan}:
  match f:
    case Fld{e, p}:
      e

def Fld.p(-ds: List<&2, Bk.Def>, -q: Bk.Quan, -x: Bk.Term, -M: Bk.Term, f: Fld<ds, q, x, M>) -> TD.TypedD<ds, Nil{}, x, M>:
  match f:
    case Fld{e, p}:
      p

# the type C of a variable's binder, which fits the type A of its place, fits its type
def up_fits(+ds: List<&2, Bk.Def>, +C: Bk.Term, +A: Bk.Term, +X: Bk.Term, +n: Nat, +S: List<&2, Bk.Term>, f: TD.FitsD<ds, C, A>, fx: TD.FitsD<ds, Ev.Term.subst(Ev.Term.shift(A, n, 0n), S, 0n), X>) -> TD.FitsD<ds, Ev.Term.subst(Ev.Term.shift(C, n, 0n), S, 0n), X>:
  TD.FitsD.trans{Ev.Term.subst(Ev.Term.shift(A, n, 0n), S, 0n), TD.FitsD.subst(ds, Ev.Term.shift(C, n, 0n), Ev.Term.shift(A, n, 0n), TD.FitsD.shift(ds, C, A, f, n, 0n), S, 0n), fx}

def fld_b(+ds: List<&2, Bk.Def>, +C1: Bk.Term, +A1: Bk.Term, +z0: Bk.Term, +x: Bk.Term, +e: List<&2, Bk.Term>, +q2: Bk.Quan, s: SigOf<ds, Ev.Term.subst(Ev.Term.shift(C1, 2n, 0n), Con{z0, Con{x, e}}, 0n)>, f: TD.FitsD<ds, C1, A1>, st: StB<ds, q2, x, Ev.Term.subst(Ev.Term.shift(A1, 2n, 0n), Con{z0, Con{x, e}}, 0n)>) -> Fld<ds, q2, x, Ev.Term.subst(Ev.Term.shift(C1, 2n, 0n), Con{z0, Con{x, e}}, 0n)>:
  match st:
    case StB{e2, +X, px, fx}:
      Fld{e2, retype(ds, x, Ev.Term.subst(Ev.Term.shift(C1, 2n, 0n), Con{z0, Con{x, e}}, 0n), X, s, px, up_fits(ds, C1, A1, X, 2n, Con{z0, Con{x, e}}, f, fx))}

def fld_c(+ds: List<&2, Bk.Def>, +C2: Bk.Term, +A2: Bk.Term, +x: Bk.Term, +y: Bk.Term, +e: List<&2, Bk.Term>, +q3: Bk.Quan, s: SigOf<ds, Ev.Term.subst(Ev.Term.shift(C2, 1n, 0n), Con{y, Con{x, e}}, 0n)>, f: TD.FitsD<ds, C2, A2>, st: StC<ds, q3, y, Ev.Term.subst(Ev.Term.shift(A2, 1n, 0n), Con{y, Con{x, e}}, 0n)>) -> Fld<ds, q3, y, Ev.Term.subst(Ev.Term.shift(C2, 1n, 0n), Con{y, Con{x, e}}, 0n)>:
  match st:
    case StC{e3, +R, py, fy}:
      Fld{e3, retype(ds, y, Ev.Term.subst(Ev.Term.shift(C2, 1n, 0n), Con{y, Con{x, e}}, 0n), R, s, py, up_fits(ds, C2, A2, R, 1n, Con{y, Con{x, e}}, f, fy))}

# the types that are pair types: Bytes, and Word(n) for each n
def lsig.at(+es: List<&2, Bk.Def>, +A1: Bk.Term, +A2: Bk.Term, c: Ctor2<es, F.Type.bytes(), Pg.Program.name.con(), A1, A2>) -> SigOf<es, F.Type.bytes()>:
  match c:
    case Ctor2{+P, +Q, +X, +Y, +R, +S, c1, c2, f2, c3, f3}:
      SigOf{P, Q, c1}

def lsig(+es: List<&2, Bk.Def>, fa: Facts<es>) -> SigOf<es, F.Type.bytes()>:
  match fa:
    case Facts{con, wcon, w0, bo}:
      match con:
        case Ch{+A1, +A2, fA1, fA2, c}:
          lsig.at(es, A1, A2, c)

def wsig.at(+es: List<&2, Bk.Def>, +p: Nat, +A1: Bk.Term, +A2: Bk.Term, c: Ctor2<es, F.Type.word(Pg.Program.ctor(F.Name.succ(), [Bk.Term.Var{2n}])), Pg.Program.name.wcon(), A1, A2>) -> SigOf<es, F.Type.word(F.Term.of_nat(1n+p))>:
  match c:
    case Ctor2{+P, +Q, +X, +Y, +R, +S, c1, c2, f2, c3, f3}:
      SigOf{Ev.Term.subst(P, [Bk.Term.Efq{}, Bk.Term.Efq{}, F.Term.of_nat(p)], 0n), Ev.Term.subst(Q, [Bk.Term.Efq{}, Bk.Term.Efq{}, F.Term.of_nat(p)], 1n), TD.ConvD.subst(es, F.Type.word(Pg.Program.ctor(F.Name.succ(), [Bk.Term.Var{2n}])), Bk.Term.Sig{Bk.Quan.Q1{}, P, Q}, c1, [Bk.Term.Efq{}, Bk.Term.Efq{}, F.Term.of_nat(p)], 0n)}

def wsig.p(+es: List<&2, Bk.Def>, p: Nat, w0: SigOf<es, F.Type.word(F.Term.of_nat(0n))>, wcon: Ch<es, F.Type.word(Pg.Program.ctor(F.Name.succ(), [Bk.Term.Var{2n}])), Pg.Program.name.wcon(), Bk.Term.Ref{F.Name.bool()}, F.Type.word(Bk.Term.Var{1n})>) -> SigOf<es, F.Type.word(F.Term.of_nat(p))>:
  match p:
    case 0n:
      w0
    case 1n+p0:
      match wcon:
        case Ch{+A1, +A2, fA1, fA2, c}:
          wsig.at(es, p0, A1, A2, c)

def wsig(+es: List<&2, Bk.Def>, fa: Facts<es>, p: Nat) -> SigOf<es, F.Type.word(F.Term.of_nat(p))>:
  match fa:
    case Facts{con, wcon, w0, bo}:
      wsig.p(es, p, w0, wcon)

def bsig(+es: List<&2, Bk.Def>, fa: Facts<es>) -> SigOf<es, Bk.Term.Ref{F.Name.bool()}>:
  match fa:
    case Facts{con, wcon, w0, bo}:
      bo

# the fields of a word's pair: a bit and a word
def wb(+es: List<&2, Bk.Def>, +fa: Facts<es>, +p: Nat, +x: Bk.Term, +q2: Bk.Quan, +d: Bk.Term, pu: TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{q2, x, d}}, F.Type.word(F.Term.of_nat(1n+p))>) -> Fld<es, q2, x, Bk.Term.Ref{F.Name.bool()}>:
  match fa:
    case Facts{con, wcon, w0, bo}:
      match wcon:
        case Ch{+A1, +A2, fA1, fA2, +c}:
          fld_b(es, Bk.Term.Ref{F.Name.bool()}, A1, Bk.Term.Efq{}, x, [F.Term.of_nat(p)], q2, bo, fA1, stage_b(es, F.Type.word(Pg.Program.ctor(F.Name.succ(), [Bk.Term.Var{2n}])), Pg.Program.name.wcon(), A1, A2, c, Bk.Term.Efq{}, x, [F.Term.of_nat(p)], Bk.Quan.Q1{}, q2, d, pu))

def wc(+es: List<&2, Bk.Def>, +fa: Facts<es>, +p: Nat, +x: Bk.Term, +y: Bk.Term, +q2: Bk.Quan, +q3: Bk.Quan, +z: Bk.Term, pu: TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, y, z}}}, F.Type.word(F.Term.of_nat(1n+p))>) -> Fld<es, q3, y, F.Type.word(F.Term.of_nat(p))>:
  match fa:
    case Facts{con, wcon, w0, bo}:
      match wcon:
        case Ch{+A1, +A2, fA1, fA2, +c}:
          fld_c(es, F.Type.word(Bk.Term.Var{1n}), A2, x, y, [F.Term.of_nat(p)], q3, wsig(es, Facts{con, Ch{A1, A2, fA1, fA2, c}, w0, bo}, p), fA2, stage_c(es, F.Type.word(Pg.Program.ctor(F.Name.succ(), [Bk.Term.Var{2n}])), Pg.Program.name.wcon(), A1, A2, c, x, y, [F.Term.of_nat(p)], Bk.Quan.Q1{}, q2, q3, z, pu))

# the fields of a list's pair: a byte and a list
def lb(+es: List<&2, Bk.Def>, +fa: Facts<es>, +x: Bk.Term, +q2: Bk.Quan, +d: Bk.Term, pu: TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{q2, x, d}}, F.Type.bytes()>) -> Fld<es, q2, x, F.Type.byte()>:
  match fa:
    case Facts{con, wcon, w0, bo}:
      match con:
        case Ch{+A1, +A2, fA1, fA2, +c}:
          fld_b(es, F.Type.byte(), A1, Bk.Term.Efq{}, x, Nil{}, q2, wsig(es, Facts{Ch{A1, A2, fA1, fA2, c}, wcon, w0, bo}, 8n), fA1, stage_b(es, F.Type.bytes(), Pg.Program.name.con(), A1, A2, c, Bk.Term.Efq{}, x, Nil{}, Bk.Quan.Q1{}, q2, d, pu))

def lc(+es: List<&2, Bk.Def>, +fa: Facts<es>, +x: Bk.Term, +y: Bk.Term, +q2: Bk.Quan, +q3: Bk.Quan, +z: Bk.Term, pu: TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, y, z}}}, F.Type.bytes()>) -> Fld<es, q3, y, F.Type.bytes()>:
  match fa:
    case Facts{con, wcon, w0, bo}:
      match con:
        case Ch{+A1, +A2, fA1, fA2, +c}:
          fld_c(es, F.Type.bytes(), A2, x, y, Nil{}, q3, lsig.at(es, A1, A2, c), fA2, stage_c(es, F.Type.bytes(), Pg.Program.name.con(), A1, A2, c, x, y, Nil{}, Bk.Quan.Q1{}, q2, q3, z, pu))

# Small facts
# -----------

def is_some(-A: Data, m: Maybe<&2, A>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def none(-A: Data, -Z: Type, -o: A, h: {None{} == Some{o} : Maybe<&2, A>}) -> Z:
  Pk.ff(Z, Equal.cong(Maybe<&2, A>, Bool, m => is_some(A, m), None{}, Some{o}, h))


# Inversion of B.Term.whole(By.nf(t)) on pairs and labels
# -------------------------------------------------------

def the(-T: Data, x: T) -> T:
  x

def tup.fst(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, a, _}:
      a
    case _:
      Bk.Term.Efq{}

def tup.snd(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, _, b}:
      b
    case _:
      Bk.Term.Efq{}

def no.lab(+z: Bk.Term, +k: List<&2, Word(8n)>, h: {Bk.Term.Lab{k} == B.Term.whole(By.nf(z)) : Bk.Term}, n: {Rt.lab(B.Term.whole(By.nf(z))) == None{} : Maybe<&2, List<&2, Word(8n)>>}) -> {z == Bk.Term.Lab{k} : Bk.Term}:
  K.none.some(List<&2, Word(8n)>, {z == Bk.Term.Lab{k} : Bk.Term}, k,
    Equal.trans(Maybe<&2, List<&2, Word(8n)>>, None{}, Rt.lab(B.Term.whole(By.nf(z))), Some{k},
      Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Rt.lab(B.Term.whole(By.nf(z))), None{}, n),
      Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Some{k}, Rt.lab(B.Term.whole(By.nf(z))), Equal.cong(Bk.Term, Maybe<&2, List<&2, Word(8n)>>, Rt.lab, Bk.Term.Lab{k}, B.Term.whole(By.nf(z)), h))))

def inv.lab(t: Bk.Term, +k: List<&2, Word(8n)>, e: {Bk.Term.Lab{k} == B.Term.whole(By.nf(t)) : Bk.Term}) -> {t == Bk.Term.Lab{k} : Bk.Term}:
  Rt.by(t, z => {Bk.Term.Lab{k} == B.Term.whole(By.nf(z)) : Bk.Term} -> {z == Bk.Term.Lab{k} : Bk.Term},
    +i => h => no.lab(Bk.Term.Var{i}, k, h, {==}), +j => h => no.lab(Bk.Term.Ref{j}, k, h, {==}),
    +x => +T => h => no.lab(Bk.Term.Ann{x, T}, k, h, {==}), +q => +v => +f => h => no.lab(Bk.Term.Let{q, v, f}, k, h, {==}),
    +q => h => no.lab(Bk.Term.Typ{q}, k, h, {==}), +a => +b => h => no.lab(Bk.Term.Min{a, b}, k, h, {==}),
    +q => +A => +B => h => no.lab(Bk.Term.All{q, A, B}, k, h, {==}), +q => +f => h => no.lab(Bk.Term.Lam{q, f}, k, h, {==}),
    +q => +f => +x => h => no.lab(Bk.Term.App{q, f, x}, k, h, {==}), +q => +A => +B => h => no.lab(Bk.Term.Sig{q, A, B}, k, h, {==}),
    +q => +a => +b => h => no.lab(Bk.Term.Tup{q, a, b}, k, h, {==}), +h0 => h => no.lab(Bk.Term.Prj{h0}, k, h, {==}),
    +ks => h => no.lab(Bk.Term.Enu{ks}, k, h, {==}),
    +j => h => Equal.sym(Bk.Term, Bk.Term.Lab{k}, Bk.Term.Lab{j}, h),
    +j => +h0 => +m => h => no.lab(Bk.Term.Mat{j, h0, m}, k, h, {==}), h => no.lab(Bk.Term.Efq{}, k, h, {==}),
    +a => +b => +T => h => no.lab(Bk.Term.Eql{a, b, T}, k, h, {==}), h => no.lab(Bk.Term.Rfl{}, k, h, {==}),
    +e0 => +M => +f => h => no.lab(Bk.Term.Rwt{e0, M, f}, k, h, {==}))(e)

def no.tup(-R: Type, +z: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, h: {Bk.Term.Tup{Bk.Quan.Q1{}, a2, b2} == B.Term.whole(By.nf(z)) : Bk.Term}, n: {Rt.pair(B.Term.whole(By.nf(z))) == None{} : Maybe<&2, Rt.Two>}) -> R:
  K.none.some(Rt.Two, R, Rt.Two{a2, b2},
    Equal.trans(Maybe<&2, Rt.Two>, None{}, Rt.pair(B.Term.whole(By.nf(z))), Some{Rt.Two{a2, b2}},
      Equal.sym(Maybe<&2, Rt.Two>, Rt.pair(B.Term.whole(By.nf(z))), None{}, n),
      Equal.sym(Maybe<&2, Rt.Two>, Some{Rt.Two{a2, b2}}, Rt.pair(B.Term.whole(By.nf(z))), Equal.cong(Bk.Term, Maybe<&2, Rt.Two>, Rt.pair, Bk.Term.Tup{Bk.Quan.Q1{}, a2, b2}, B.Term.whole(By.nf(z)), h))))

def inv.tup(t: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, -R: Type, +e: {Bk.Term.Tup{Bk.Quan.Q1{}, a2, b2} == B.Term.whole(By.nf(t)) : Bk.Term},
  k: @+q: Bk.Quan -> @+a: Bk.Term -> @+b: Bk.Term -> {t == Bk.Term.Tup{q, a, b} : Bk.Term} -> {a2 == B.Term.whole(By.nf(a)) : Bk.Term} -> {b2 == B.Term.whole(By.nf(b)) : Bk.Term} -> R) -> R:
  Rt.by(t, z => @+h: {Bk.Term.Tup{Bk.Quan.Q1{}, a2, b2} == B.Term.whole(By.nf(z)) : Bk.Term} ->
    (@+q: Bk.Quan -> @+a: Bk.Term -> @+b: Bk.Term -> {z == Bk.Term.Tup{q, a, b} : Bk.Term} -> {a2 == B.Term.whole(By.nf(a)) : Bk.Term} -> {b2 == B.Term.whole(By.nf(b)) : Bk.Term} -> R) -> R,
    +i => +h => _ => no.tup(R, Bk.Term.Var{i}, a2, b2, h, {==}), +j => +h => _ => no.tup(R, Bk.Term.Ref{j}, a2, b2, h, {==}),
    +x => +T => +h => _ => no.tup(R, Bk.Term.Ann{x, T}, a2, b2, h, {==}), +q => +v => +f => +h => _ => no.tup(R, Bk.Term.Let{q, v, f}, a2, b2, h, {==}),
    +q => +h => _ => no.tup(R, Bk.Term.Typ{q}, a2, b2, h, {==}), +a => +b => +h => _ => no.tup(R, Bk.Term.Min{a, b}, a2, b2, h, {==}),
    +q => +A => +B => +h => _ => no.tup(R, Bk.Term.All{q, A, B}, a2, b2, h, {==}), +q => +f => +h => _ => no.tup(R, Bk.Term.Lam{q, f}, a2, b2, h, {==}),
    +q => +f => +x => +h => _ => no.tup(R, Bk.Term.App{q, f, x}, a2, b2, h, {==}), +q => +A => +B => +h => _ => no.tup(R, Bk.Term.Sig{q, A, B}, a2, b2, h, {==}),
    +q => +a => +b => +h => k0 => k0(q, a, b, {==},
      Equal.cong(Bk.Term, Bk.Term, tup.fst, Bk.Term.Tup{Bk.Quan.Q1{}, a2, b2}, B.Term.whole(By.nf(Bk.Term.Tup{q, a, b})), h),
      Equal.cong(Bk.Term, Bk.Term, tup.snd, Bk.Term.Tup{Bk.Quan.Q1{}, a2, b2}, B.Term.whole(By.nf(Bk.Term.Tup{q, a, b})), h)),
    +h0 => +h => _ => no.tup(R, Bk.Term.Prj{h0}, a2, b2, h, {==}), +ks => +h => _ => no.tup(R, Bk.Term.Enu{ks}, a2, b2, h, {==}),
    +j => +h => _ => no.tup(R, Bk.Term.Lab{j}, a2, b2, h, {==}), +j => +h0 => +m => +h => _ => no.tup(R, Bk.Term.Mat{j, h0, m}, a2, b2, h, {==}),
    +h => _ => no.tup(R, Bk.Term.Efq{}, a2, b2, h, {==}), +a => +b => +T => +h => _ => no.tup(R, Bk.Term.Eql{a, b, T}, a2, b2, h, {==}),
    +h => _ => no.tup(R, Bk.Term.Rfl{}, a2, b2, h, {==}), +e0 => +M => +f => +h => _ => no.tup(R, Bk.Term.Rwt{e0, M, f}, a2, b2, h, {==}))(e, k)

# Words
# -----

# where unword reads a pair of Q1, both read the same word
def wlift(-p: Nat, ok: Bool, b: Maybe<&2, Bool>, w1: Maybe<&2, Word(p)>, -w2: Maybe<&2, Word(p)>, -x: Word(1n+p), h: {Pg.Program.unword.con(p, ok, b, w1) == Some{x} : Maybe<&2, Word(1n+p)>}, f: @-x2: Word(p) -> {w1 == Some{x2} : Maybe<&2, Word(p)>} -> {w2 == Some{x2} : Maybe<&2, Word(p)>}) -> {Pg.Program.unword.con(p, ok, b, w2) == Some{x} : Maybe<&2, Word(1n+p)>}:
  match ok b w1:
    case True{} Some{bx} Some{t}:
      %Equal.sym(Maybe<&2, Word(p)>, w2, Some{t}, f(t, {==})) : {Pg.Program.unword.con(p, True{}, Some{bx}, _) == Some{x} : Maybe<&2, Word(1n+p)>}
      h
    case True{} Some{bx} None{}:
      none(Word(1n+p), {Pg.Program.unword.con(p, True{}, Some{bx}, w2) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
    case True{} None{} w0:
      none(Word(1n+p), {Pg.Program.unword.con(p, True{}, None{}, w2) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
    case False{} b0 w0:
      none(Word(1n+p), {Pg.Program.unword.con(p, False{}, b0, w2) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)

def word0.at(+es: List<&2, Bk.Def>, +fa: Facts<es>, +w: Bk.Term, +pw: TD.TypedD<es, Nil{}, w, F.Type.word(F.Term.of_nat(0n))>, -x: Word(0n), s: Rt.Bare<B.Term.whole(By.nf(w))>, h: {Pg.Program.unword(0n, B.Term.whole(By.nf(w))) == Some{x} : Maybe<&2, Word(0n)>}) -> {Pg.Program.unword(0n, By.nf(w)) == Some{x} : Maybe<&2, Word(0n)>}:
  match s:
    case Rt.BareNo{_, h0}:
      none(Word(0n), {Pg.Program.unword(0n, By.nf(w)) == Some{x} : Maybe<&2, Word(0n)>}, x, Equal.trans(Maybe<&2, Word(0n)>, None{}, Pg.Program.unword(0n, B.Term.whole(By.nf(w))), Some{x}, Equal.sym(Maybe<&2, Word(0n)>, Pg.Program.unword(0n, B.Term.whole(By.nf(w))), None{}, h0), h))
    case Rt.Bare{+k, +u, +e}:
      inv.tup(w, Bk.Term.Lab{k}, Bk.Term.Lab{u}, {Pg.Program.unword(0n, By.nf(w)) == Some{x} : Maybe<&2, Word(0n)>}, e, +q => +a => +b => +et => +ea => +eb =>
        +pa = inv.lab(a, k, ea)
        +pb = inv.lab(b, u, eb)
        %Equal.sym(Bk.Term, w, Bk.Term.Tup{q, a, b}, et) : {Pg.Program.unword(0n, By.nf(_)) == Some{x} : Maybe<&2, Word(0n)>}
        %Equal.sym(Bk.Term, a, Bk.Term.Lab{k}, pa) : {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{q, _, b})) == Some{x} : Maybe<&2, Word(0n)>}
        %Equal.sym(Bk.Term, b, Bk.Term.Lab{u}, pb) : {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, _})) == Some{x} : Maybe<&2, Word(0n)>}
        +eq = q1_of(es, F.Type.word(F.Term.of_nat(0n)), q, a, b, wsig(es, fa, 0n), (%et : TD.TypedD<es, Nil{}, _, F.Type.word(F.Term.of_nat(0n))>; pw))
        %Equal.sym(Bk.Quan, q, Bk.Quan.Q1{}, eq) : {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{_, Bk.Term.Lab{k}, Bk.Term.Lab{u}})) == Some{x} : Maybe<&2, Word(0n)>}
        %Equal.sym(Bk.Term, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{u}}, B.Term.whole(By.nf(w)), e) : {Pg.Program.unword(0n, _) == Some{x} : Maybe<&2, Word(0n)>}
        h)

def wordS.k(+es: List<&2, Bk.Def>, +fa: Facts<es>, +p: Nat, +k: List<&2, Word(8n)>, bb: Bool, +eb: {Sd.Name.is_eq(k, Pg.Program.name.wcon()) == bb : Bool}, +bv: List<&2, Word(8n)>, +u1: List<&2, Word(8n)>, +u2: List<&2, Word(8n)>, +q2: Bk.Quan, +q4: Bk.Quan, +q3: Bk.Quan, +y: Bk.Term,
  +pw: TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, Bk.Term.Tup{q4, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{q3, y, Bk.Term.Lab{u2}}}}, F.Type.word(F.Term.of_nat(1n+p))>, -x: Word(1n+p),
  h: {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(y)), Bk.Term.Lab{u2}}}}) == Some{x} : Maybe<&2, Word(1n+p)>},
  ih: @py: TD.TypedD<es, Nil{}, y, F.Type.word(F.Term.of_nat(p))> -> @-x2: Word(p) -> {Pg.Program.unword(p, B.Term.whole(By.nf(y))) == Some{x2} : Maybe<&2, Word(p)>} -> {Pg.Program.unword(p, By.nf(y)) == Some{x2} : Maybe<&2, Word(p)>}) ->
  {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, Bk.Term.Tup{q4, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{q3, y, Bk.Term.Lab{u2}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}:
  match bb:
    case False{}:
      none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, Bk.Term.Tup{q4, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{q3, y, Bk.Term.Lab{u2}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x,
        (%eb : {Pg.Program.unword.con(p, _ && Sd.Name.is_eq(u1, Pg.Program.name.unit()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), Pg.Program.unbit(bv), Pg.Program.unword(p, B.Term.whole(By.nf(y)))) == Some{x} : Maybe<&2, Word(1n+p)>}; h))
    case True{}:
      +ek = Pk.name.eq(k, Pg.Program.name.wcon(), eb)
      +pw1 = the(TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Bk.Term.Tup{q2, Bk.Term.Tup{q4, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{q3, y, Bk.Term.Lab{u2}}}}, F.Type.word(F.Term.of_nat(1n+p))>, (%ek : TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Tup{q2, Bk.Term.Tup{q4, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{q3, y, Bk.Term.Lab{u2}}}}, F.Type.word(F.Term.of_nat(1n+p))>; pw))
      +fb = wb(es, fa, p, Bk.Term.Tup{q4, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, q2, Bk.Term.Tup{q3, y, Bk.Term.Lab{u2}}, pw1)
      +eq2 = Fld.e(es, q2, Bk.Term.Tup{q4, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Ref{F.Name.bool()}, fb)
      +pc = Fld.p(es, q2, Bk.Term.Tup{q4, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Ref{F.Name.bool()}, fb)
      +eq4 = q1_of(es, Bk.Term.Ref{F.Name.bool()}, q4, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}, bsig(es, fa), pc)
      +fc = wc(es, fa, p, Bk.Term.Tup{q4, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, y, q2, q3, Bk.Term.Lab{u2}, pw1)
      +eq3 = Fld.e(es, q3, y, F.Type.word(F.Term.of_nat(p)), fc)
      +py = Fld.p(es, q3, y, F.Type.word(F.Term.of_nat(p)), fc)
      %Equal.sym(Bk.Quan, q2, Bk.Quan.Q1{}, eq2) : {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{_, Bk.Term.Tup{q4, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{q3, y, Bk.Term.Lab{u2}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}
      %Equal.sym(Bk.Quan, q4, Bk.Quan.Q1{}, eq4) : {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{_, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{q3, y, Bk.Term.Lab{u2}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}
      %Equal.sym(Bk.Quan, q3, Bk.Quan.Q1{}, eq3) : {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{_, y, Bk.Term.Lab{u2}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}
      wlift(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && Sd.Name.is_eq(u1, Pg.Program.name.unit()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), Pg.Program.unbit(bv), Pg.Program.unword(p, B.Term.whole(By.nf(y))), Pg.Program.unword(p, By.nf(y)), x, h, x2 => h2 => ih(py, x2, h2))

def wordS.at(+es: List<&2, Bk.Def>, +fa: Facts<es>, +p: Nat, +w: Bk.Term, +pw: TD.TypedD<es, Nil{}, w, F.Type.word(F.Term.of_nat(1n+p))>, -x: Word(1n+p), s: Rt.Bits<p, B.Term.whole(By.nf(w))>, h: {Pg.Program.unword(1n+p, B.Term.whole(By.nf(w))) == Some{x} : Maybe<&2, Word(1n+p)>},
  ih: @y: Bk.Term -> @py: TD.TypedD<es, Nil{}, y, F.Type.word(F.Term.of_nat(p))> -> @-x2: Word(p) -> {Pg.Program.unword(p, B.Term.whole(By.nf(y))) == Some{x2} : Maybe<&2, Word(p)>} -> {Pg.Program.unword(p, By.nf(y)) == Some{x2} : Maybe<&2, Word(p)>}) ->
  {Pg.Program.unword(1n+p, By.nf(w)) == Some{x} : Maybe<&2, Word(1n+p)>}:
  match s:
    case Rt.BitsNo{_, h0}:
      none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(w)) == Some{x} : Maybe<&2, Word(1n+p)>}, x, Equal.trans(Maybe<&2, Word(1n+p)>, None{}, Pg.Program.unword(1n+p, B.Term.whole(By.nf(w))), Some{x}, Equal.sym(Maybe<&2, Word(1n+p)>, Pg.Program.unword(1n+p, B.Term.whole(By.nf(w))), None{}, h0), h))
    case Rt.Bits{+k, +bv, +u1, +y2, +u2, +e}:
      inv.tup(w, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y2, Bk.Term.Lab{u2}}}, {Pg.Program.unword(1n+p, By.nf(w)) == Some{x} : Maybe<&2, Word(1n+p)>}, e, +q1 => +a1 => +b1 => +et1 => +ea1 => +eb1 =>
        +ek1 = inv.lab(a1, k, ea1)
        inv.tup(b1, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y2, Bk.Term.Lab{u2}}, {Pg.Program.unword(1n+p, By.nf(w)) == Some{x} : Maybe<&2, Word(1n+p)>}, eb1, +q2 => +c => +d => +et2 => +ec => +ed =>
          inv.tup(c, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}, {Pg.Program.unword(1n+p, By.nf(w)) == Some{x} : Maybe<&2, Word(1n+p)>}, ec, +q4 => +ca => +cb => +et4 => +eca => +ecb =>
            +ebv = inv.lab(ca, bv, eca)
            +eu1 = inv.lab(cb, u1, ecb)
            inv.tup(d, y2, Bk.Term.Lab{u2}, {Pg.Program.unword(1n+p, By.nf(w)) == Some{x} : Maybe<&2, Word(1n+p)>}, ed, +q3 => +y => +dz => +et3 => +ey => +edz =>
              +eu2 = inv.lab(dz, u2, edz)
              +eq1 = q1_of(es, F.Type.word(F.Term.of_nat(1n+p)), q1, a1, b1, wsig(es, fa, 1n+p), (%et1 : TD.TypedD<es, Nil{}, _, F.Type.word(F.Term.of_nat(1n+p))>; pw))
              +ew = the({w == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, Bk.Term.Tup{q4, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{q3, y, Bk.Term.Lab{u2}}}} : Bk.Term}, (%eu2 : {w == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, Bk.Term.Tup{q4, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{q3, y, _}}} : Bk.Term};
                      %et3 : {w == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, Bk.Term.Tup{q4, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, _}} : Bk.Term};
                      %eu1 : {w == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, Bk.Term.Tup{q4, Bk.Term.Lab{bv}, _}, d}} : Bk.Term};
                      %ebv : {w == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, Bk.Term.Tup{q4, _, cb}, d}} : Bk.Term};
                      %et4 : {w == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, _, d}} : Bk.Term};
                      %et2 : {w == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, _} : Bk.Term};
                      %ek1 : {w == Bk.Term.Tup{Bk.Quan.Q1{}, _, b1} : Bk.Term};
                      %eq1 : {w == Bk.Term.Tup{_, a1, b1} : Bk.Term};
                      et1))
              %Equal.sym(Bk.Term, w, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, Bk.Term.Tup{q4, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{q3, y, Bk.Term.Lab{u2}}}}, ew) : {Pg.Program.unword(1n+p, By.nf(_)) == Some{x} : Maybe<&2, Word(1n+p)>}
              +he = the({Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(y)), Bk.Term.Lab{u2}}}}) == Some{x} : Maybe<&2, Word(1n+p)>}, (%ey : {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, _, Bk.Term.Lab{u2}}}}) == Some{x} : Maybe<&2, Word(1n+p)>};
                      %Equal.sym(Bk.Term, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y2, Bk.Term.Lab{u2}}}}, B.Term.whole(By.nf(w)), e) : {Pg.Program.unword(1n+p, _) == Some{x} : Maybe<&2, Word(1n+p)>};
                      h))
              wordS.k(es, fa, p, k, Sd.Name.is_eq(k, Pg.Program.name.wcon()), {==}, bv, u1, u2, q2, q4, q3, y, (%ew : TD.TypedD<es, Nil{}, _, F.Type.word(F.Term.of_nat(1n+p))>; pw), x, he, py => x2 => h2 => ih(y, py, x2, h2))))))

def word(+es: List<&2, Bk.Def>, +fa: Facts<es>, p: Nat, +w: Bk.Term, +pw: TD.TypedD<es, Nil{}, w, F.Type.word(F.Term.of_nat(p))>, -x: Word(p), h: {Pg.Program.unword(p, B.Term.whole(By.nf(w))) == Some{x} : Maybe<&2, Word(p)>}) -> {Pg.Program.unword(p, By.nf(w)) == Some{x} : Maybe<&2, Word(p)>}:
  match p:
    case 0n:
      word0.at(es, fa, w, pw, x, Rt.is_bare(B.Term.whole(By.nf(w))), h)
    case 1n+(+p0):
      wordS.at(es, fa, p0, w, pw, x, Rt.is_bits(p0, B.Term.whole(By.nf(w))), h, y => py => x2 => h2 => word(es, fa, p0, y, py, x2, h2))

# Lists of bytes
# --------------

# where unbytes reads a pair of Q1, both read the same list
def blift(ok: Bool, w1: Maybe<&2, Word(8n)>, -w2: Maybe<&2, Word(8n)>, b1: Maybe<&2, List<&2, Word(8n)>>, -b2: Maybe<&2, List<&2, Word(8n)>>, -o: List<&2, Word(8n)>, h: {Pg.Program.unbytes.con(ok, w1, b1) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, fw: @-x2: Word(8n) -> {w1 == Some{x2} : Maybe<&2, Word(8n)>} -> {w2 == Some{x2} : Maybe<&2, Word(8n)>}, fb: @-o2: List<&2, Word(8n)> -> {b1 == Some{o2} : Maybe<&2, List<&2, Word(8n)>>} -> {b2 == Some{o2} : Maybe<&2, List<&2, Word(8n)>>}) -> {Pg.Program.unbytes.con(ok, w2, b2) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match ok w1 b1:
    case True{} Some{x2} Some{o2}:
      %Equal.sym(Maybe<&2, Word(8n)>, w2, Some{x2}, fw(x2, {==})) : {Pg.Program.unbytes.con(True{}, _, b2) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, b2, Some{o2}, fb(o2, {==})) : {Pg.Program.unbytes.con(True{}, Some{x2}, _) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
      h
    case True{} Some{x2} None{}:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes.con(True{}, w2, b2) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)
    case True{} None{} c0:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes.con(True{}, w2, b2) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)
    case False{} w0 c0:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes.con(False{}, w2, b2) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)

def go.k(+es: List<&2, Bk.Def>, +fa: Facts<es>, +k: List<&2, Word(8n)>, bb: Bool, +eb: {Sd.Name.is_eq(k, Pg.Program.name.con()) == bb : Bool}, +q2: Bk.Quan, +x: Bk.Term, +q3: Bk.Quan, +r: Bk.Term, +v: List<&2, Word(8n)>,
  +pu: TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}}, F.Type.bytes()>, -o: List<&2, Word(8n)>,
  h: {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(x)), Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(r)), Bk.Term.Lab{v}}}}) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  ih: @pr: TD.TypedD<es, Nil{}, r, F.Type.bytes()> -> @-o2: List<&2, Word(8n)> -> {Pg.Program.unbytes(B.Term.whole(By.nf(r))) == Some{o2} : Maybe<&2, List<&2, Word(8n)>>} -> {Pg.Program.unbytes(By.nf(r)) == Some{o2} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Pg.Program.unbytes(By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match bb:
    case False{}:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes(By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o,
        (%eb : {Pg.Program.unbytes.con(_ && Sd.Name.is_eq(v, Pg.Program.name.unit()), Pg.Program.unword(8n, B.Term.whole(By.nf(x))), Pg.Program.unbytes(B.Term.whole(By.nf(r)))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; h))
    case True{}:
      +ek = Pk.name.eq(k, Pg.Program.name.con(), eb)
      +pu1 = the(TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}}, F.Type.bytes()>, (%ek : TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}}, F.Type.bytes()>; pu))
      +fb = lb(es, fa, x, q2, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}, pu1)
      +eq2 = Fld.e(es, q2, x, F.Type.byte(), fb)
      +px = Fld.p(es, q2, x, F.Type.byte(), fb)
      +fc = lc(es, fa, x, r, q2, q3, Bk.Term.Lab{v}, pu1)
      +eq3 = Fld.e(es, q3, r, F.Type.bytes(), fc)
      +pr = Fld.p(es, q3, r, F.Type.bytes(), fc)
      %Equal.sym(Bk.Quan, q2, Bk.Quan.Q1{}, eq2) : {Pg.Program.unbytes(By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{_, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
      %Equal.sym(Bk.Quan, q3, Bk.Quan.Q1{}, eq3) : {Pg.Program.unbytes(By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, x, Bk.Term.Tup{_, r, Bk.Term.Lab{v}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
      blift(Sd.Name.is_eq(k, Pg.Program.name.con()) && Sd.Name.is_eq(v, Pg.Program.name.unit()), Pg.Program.unword(8n, B.Term.whole(By.nf(x))), Pg.Program.unword(8n, By.nf(x)), Pg.Program.unbytes(B.Term.whole(By.nf(r))), Pg.Program.unbytes(By.nf(r)), o, h, x2 => hx => word(es, fa, 8n, x, px, x2, hx), o2 => hr => ih(pr, o2, hr))

# a list at Bytes: where unbytes reads the whole of its pairs, it reads its own pairs
def go(+es: List<&2, Bk.Def>, +fa: Facts<es>, -w: Bk.Term, s: Rt.Bytes<w>, +u: Bk.Term, +ew: {w == B.Term.whole(By.nf(u)) : Bk.Term}, +pu: TD.TypedD<es, Nil{}, u, F.Type.bytes()>, -o: List<&2, Word(8n)>, h: {Pg.Program.unbytes(B.Term.whole(By.nf(u))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> {Pg.Program.unbytes(By.nf(u)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match s:
    case Rt.No{_, _, h0}:
      +h1 = the({Pg.Program.unbytes(B.Term.whole(By.nf(u))) == None{} : Maybe<&2, List<&2, Word(8n)>>}, (%ew : {Pg.Program.unbytes(_) == None{} : Maybe<&2, List<&2, Word(8n)>>}; h0))
      none(List<&2, Word(8n)>, {Pg.Program.unbytes(By.nf(u)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, None{}, Pg.Program.unbytes(B.Term.whole(By.nf(u))), Some{o}, Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(B.Term.whole(By.nf(u))), None{}, h1), h))
    case Rt.Nought{+k, +v, +e}:
      +e1 = Equal.trans(Bk.Term, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{v}}, w, B.Term.whole(By.nf(u)), e, ew)
      inv.tup(u, Bk.Term.Lab{k}, Bk.Term.Lab{v}, {Pg.Program.unbytes(By.nf(u)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, e1, +q => +a => +b => +et => +ea => +eb =>
        +pa = inv.lab(a, k, ea)
        +pb = inv.lab(b, v, eb)
        %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, a, b}, et) : {Pg.Program.unbytes(By.nf(_)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
        %Equal.sym(Bk.Term, a, Bk.Term.Lab{k}, pa) : {Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, _, b})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
        %Equal.sym(Bk.Term, b, Bk.Term.Lab{v}, pb) : {Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, _})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
        +eq = q1_of(es, F.Type.bytes(), q, a, b, lsig(es, fa), (%et : TD.TypedD<es, Nil{}, _, F.Type.bytes()>; pu))
        %Equal.sym(Bk.Quan, q, Bk.Quan.Q1{}, eq) : {Pg.Program.unbytes(By.nf(Bk.Term.Tup{_, Bk.Term.Lab{k}, Bk.Term.Lab{v}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
        %Equal.sym(Bk.Term, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{v}}, B.Term.whole(By.nf(u)), e1) : {Pg.Program.unbytes(_) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
        h)
    case Rt.More{+k, +x2, +r2, +v, +e, sr}:
      +e1 = Equal.trans(Bk.Term, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, x2, Bk.Term.Tup{Bk.Quan.Q1{}, r2, Bk.Term.Lab{v}}}}, w, B.Term.whole(By.nf(u)), e, ew)
      inv.tup(u, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, x2, Bk.Term.Tup{Bk.Quan.Q1{}, r2, Bk.Term.Lab{v}}}, {Pg.Program.unbytes(By.nf(u)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, e1, +q1 => +a1 => +b1 => +et1 => +ea1 => +eb1 =>
        +ek1 = inv.lab(a1, k, ea1)
        inv.tup(b1, x2, Bk.Term.Tup{Bk.Quan.Q1{}, r2, Bk.Term.Lab{v}}, {Pg.Program.unbytes(By.nf(u)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, eb1, +q2 => +x => +b2 => +et2 => +ex => +eb2 =>
          inv.tup(b2, r2, Bk.Term.Lab{v}, {Pg.Program.unbytes(By.nf(u)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, eb2, +q3 => +r => +zz => +et3 => +er => +ezz =>
            +ev = inv.lab(zz, v, ezz)
            +eq1 = q1_of(es, F.Type.bytes(), q1, a1, b1, lsig(es, fa), (%et1 : TD.TypedD<es, Nil{}, _, F.Type.bytes()>; pu))
            +eu = the({u == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}} : Bk.Term}, (%ev : {u == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, _}}} : Bk.Term};
                    %et3 : {u == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, _}} : Bk.Term};
                    %et2 : {u == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, _} : Bk.Term};
                    %ek1 : {u == Bk.Term.Tup{Bk.Quan.Q1{}, _, b1} : Bk.Term};
                    %eq1 : {u == Bk.Term.Tup{_, a1, b1} : Bk.Term};
                    et1))
            %Equal.sym(Bk.Term, u, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}}, eu) : {Pg.Program.unbytes(By.nf(_)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
            +he = the({Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(x)), Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(r)), Bk.Term.Lab{v}}}}) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, (%ex : {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, _, Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(r)), Bk.Term.Lab{v}}}}) == Some{o} : Maybe<&2, List<&2, Word(8n)>>};
                    %er : {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, x2, Bk.Term.Tup{Bk.Quan.Q1{}, _, Bk.Term.Lab{v}}}}) == Some{o} : Maybe<&2, List<&2, Word(8n)>>};
                    %Equal.sym(Bk.Term, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, x2, Bk.Term.Tup{Bk.Quan.Q1{}, r2, Bk.Term.Lab{v}}}}, B.Term.whole(By.nf(u)), e1) : {Pg.Program.unbytes(_) == Some{o} : Maybe<&2, List<&2, Word(8n)>>};
                    h))
            go.k(es, fa, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, q3, r, v, (%eu : TD.TypedD<es, Nil{}, _, F.Type.bytes()>; pu), o, he, pr => o2 => h2 => go(es, fa, r2, sr, r, er, pr, o2, h2)))))

def bytes.q1(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool}, +st: B.Starts<es>, +u: Bk.Term,
  +pu: TD.TypedD<es, Nil{}, u, F.Type.bytes()>, +o: List<&2, Word(8n)>, h: {Pg.Program.unbytes(B.Term.whole(By.nf(u))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Pg.Program.unbytes(By.nf(u)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  go(es, facts(es, book, st), B.Term.whole(By.nf(u)), Rt.bytes(B.Term.whole(By.nf(u))), u, {==}, pu, o, h)
