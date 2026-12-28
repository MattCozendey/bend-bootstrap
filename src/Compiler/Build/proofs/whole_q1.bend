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

def qone(q: Bk.Quan) -> Bool:
  match q:
    case Bk.Quan.Q1{}:
      True{}
    case _:
      False{}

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

def no_wcon.c(-Z: Type, -p: Nat, -k: List<&2, Word(8n)>, c: Bk.Term, d: Bk.Term, -x: Word(1n+p), eb: {Sd.Name.is_eq(k, Pg.Program.name.wcon()) == False{} : Bool}, h: {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, c, d}}) == Some{x} : Maybe<&2, Word(1n+p)>}) -> Z:
  match c:
    case Bk.Term.Var{c_i}:
      none(Word(1n+p), Z, x, h)
    case Bk.Term.Ref{c_k}:
      none(Word(1n+p), Z, x, h)
    case Bk.Term.Ann{c_x, c_T}:
      none(Word(1n+p), Z, x, h)
    case Bk.Term.Let{c_q, c_v, c_f}:
      none(Word(1n+p), Z, x, h)
    case Bk.Term.Typ{c_q}:
      none(Word(1n+p), Z, x, h)
    case Bk.Term.Min{c_a, c_b}:
      none(Word(1n+p), Z, x, h)
    case Bk.Term.All{c_q, c_A, c_B}:
      none(Word(1n+p), Z, x, h)
    case Bk.Term.Lam{c_q, c_f}:
      none(Word(1n+p), Z, x, h)
    case Bk.Term.App{c_q, c_f, c_x}:
      none(Word(1n+p), Z, x, h)
    case Bk.Term.Sig{c_q, c_A, c_B}:
      none(Word(1n+p), Z, x, h)
    case Bk.Term.Tup{+q4, +ca, +cb}:
      match q4:
        case Bk.Quan.Q0{}:
          none(Word(1n+p), Z, x, h)
        case Bk.Quan.Q1{}:
          match ca:
            case Bk.Term.Var{ca_i}:
              none(Word(1n+p), Z, x, h)
            case Bk.Term.Ref{ca_k}:
              none(Word(1n+p), Z, x, h)
            case Bk.Term.Ann{ca_x, ca_T}:
              none(Word(1n+p), Z, x, h)
            case Bk.Term.Let{ca_q, ca_v, ca_f}:
              none(Word(1n+p), Z, x, h)
            case Bk.Term.Typ{ca_q}:
              none(Word(1n+p), Z, x, h)
            case Bk.Term.Min{ca_a, ca_b}:
              none(Word(1n+p), Z, x, h)
            case Bk.Term.All{ca_q, ca_A, ca_B}:
              none(Word(1n+p), Z, x, h)
            case Bk.Term.Lam{ca_q, ca_f}:
              none(Word(1n+p), Z, x, h)
            case Bk.Term.App{ca_q, ca_f, ca_x}:
              none(Word(1n+p), Z, x, h)
            case Bk.Term.Sig{ca_q, ca_A, ca_B}:
              none(Word(1n+p), Z, x, h)
            case Bk.Term.Tup{ca_q, ca_a, ca_b}:
              none(Word(1n+p), Z, x, h)
            case Bk.Term.Prj{ca_h}:
              none(Word(1n+p), Z, x, h)
            case Bk.Term.Enu{ca_ks}:
              none(Word(1n+p), Z, x, h)
            case Bk.Term.Lab{+bv}:
              match cb:
                case Bk.Term.Var{cb_i}:
                  none(Word(1n+p), Z, x, h)
                case Bk.Term.Ref{cb_k}:
                  none(Word(1n+p), Z, x, h)
                case Bk.Term.Ann{cb_x, cb_T}:
                  none(Word(1n+p), Z, x, h)
                case Bk.Term.Let{cb_q, cb_v, cb_f}:
                  none(Word(1n+p), Z, x, h)
                case Bk.Term.Typ{cb_q}:
                  none(Word(1n+p), Z, x, h)
                case Bk.Term.Min{cb_a, cb_b}:
                  none(Word(1n+p), Z, x, h)
                case Bk.Term.All{cb_q, cb_A, cb_B}:
                  none(Word(1n+p), Z, x, h)
                case Bk.Term.Lam{cb_q, cb_f}:
                  none(Word(1n+p), Z, x, h)
                case Bk.Term.App{cb_q, cb_f, cb_x}:
                  none(Word(1n+p), Z, x, h)
                case Bk.Term.Sig{cb_q, cb_A, cb_B}:
                  none(Word(1n+p), Z, x, h)
                case Bk.Term.Tup{cb_q, cb_a, cb_b}:
                  none(Word(1n+p), Z, x, h)
                case Bk.Term.Prj{cb_h}:
                  none(Word(1n+p), Z, x, h)
                case Bk.Term.Enu{cb_ks}:
                  none(Word(1n+p), Z, x, h)
                case Bk.Term.Lab{+u1}:
                  match d:
                    case Bk.Term.Var{d_i}:
                      none(Word(1n+p), Z, x, h)
                    case Bk.Term.Ref{d_k}:
                      none(Word(1n+p), Z, x, h)
                    case Bk.Term.Ann{d_x, d_T}:
                      none(Word(1n+p), Z, x, h)
                    case Bk.Term.Let{d_q, d_v, d_f}:
                      none(Word(1n+p), Z, x, h)
                    case Bk.Term.Typ{d_q}:
                      none(Word(1n+p), Z, x, h)
                    case Bk.Term.Min{d_a, d_b}:
                      none(Word(1n+p), Z, x, h)
                    case Bk.Term.All{d_q, d_A, d_B}:
                      none(Word(1n+p), Z, x, h)
                    case Bk.Term.Lam{d_q, d_f}:
                      none(Word(1n+p), Z, x, h)
                    case Bk.Term.App{d_q, d_f, d_x}:
                      none(Word(1n+p), Z, x, h)
                    case Bk.Term.Sig{d_q, d_A, d_B}:
                      none(Word(1n+p), Z, x, h)
                    case Bk.Term.Tup{+q3, +y, +dz}:
                      match q3:
                        case Bk.Quan.Q0{}:
                          none(Word(1n+p), Z, x, h)
                        case Bk.Quan.Q1{}:
                          match dz:
                            case Bk.Term.Var{dz_i}:
                              none(Word(1n+p), Z, x, h)
                            case Bk.Term.Ref{dz_k}:
                              none(Word(1n+p), Z, x, h)
                            case Bk.Term.Ann{dz_x, dz_T}:
                              none(Word(1n+p), Z, x, h)
                            case Bk.Term.Let{dz_q, dz_v, dz_f}:
                              none(Word(1n+p), Z, x, h)
                            case Bk.Term.Typ{dz_q}:
                              none(Word(1n+p), Z, x, h)
                            case Bk.Term.Min{dz_a, dz_b}:
                              none(Word(1n+p), Z, x, h)
                            case Bk.Term.All{dz_q, dz_A, dz_B}:
                              none(Word(1n+p), Z, x, h)
                            case Bk.Term.Lam{dz_q, dz_f}:
                              none(Word(1n+p), Z, x, h)
                            case Bk.Term.App{dz_q, dz_f, dz_x}:
                              none(Word(1n+p), Z, x, h)
                            case Bk.Term.Sig{dz_q, dz_A, dz_B}:
                              none(Word(1n+p), Z, x, h)
                            case Bk.Term.Tup{dz_q, dz_a, dz_b}:
                              none(Word(1n+p), Z, x, h)
                            case Bk.Term.Prj{dz_h}:
                              none(Word(1n+p), Z, x, h)
                            case Bk.Term.Enu{dz_ks}:
                              none(Word(1n+p), Z, x, h)
                            case Bk.Term.Lab{+u2}:
                              none(Word(1n+p), Z, x, (%eb : {Pg.Program.unword.con(p, _ && Sd.Name.is_eq(u1, Pg.Program.name.unit()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), Pg.Program.unbit(bv), Pg.Program.unword(p, y)) == Some{x} : Maybe<&2, Word(1n+p)>}; h))
                            case Bk.Term.Mat{dz_k, dz_h, dz_m}:
                              none(Word(1n+p), Z, x, h)
                            case Bk.Term.Efq{}:
                              none(Word(1n+p), Z, x, h)
                            case Bk.Term.Eql{dz_a, dz_b, dz_T}:
                              none(Word(1n+p), Z, x, h)
                            case Bk.Term.Rfl{}:
                              none(Word(1n+p), Z, x, h)
                            case Bk.Term.Rwt{dz_e, dz_P, dz_f}:
                              none(Word(1n+p), Z, x, h)
                        case Bk.Quan.Q2{}:
                          none(Word(1n+p), Z, x, h)
                    case Bk.Term.Prj{d_h}:
                      none(Word(1n+p), Z, x, h)
                    case Bk.Term.Enu{d_ks}:
                      none(Word(1n+p), Z, x, h)
                    case Bk.Term.Lab{d_k}:
                      none(Word(1n+p), Z, x, h)
                    case Bk.Term.Mat{d_k, d_h, d_m}:
                      none(Word(1n+p), Z, x, h)
                    case Bk.Term.Efq{}:
                      none(Word(1n+p), Z, x, h)
                    case Bk.Term.Eql{d_a, d_b, d_T}:
                      none(Word(1n+p), Z, x, h)
                    case Bk.Term.Rfl{}:
                      none(Word(1n+p), Z, x, h)
                    case Bk.Term.Rwt{d_e, d_P, d_f}:
                      none(Word(1n+p), Z, x, h)
                case Bk.Term.Mat{cb_k, cb_h, cb_m}:
                  none(Word(1n+p), Z, x, h)
                case Bk.Term.Efq{}:
                  none(Word(1n+p), Z, x, h)
                case Bk.Term.Eql{cb_a, cb_b, cb_T}:
                  none(Word(1n+p), Z, x, h)
                case Bk.Term.Rfl{}:
                  none(Word(1n+p), Z, x, h)
                case Bk.Term.Rwt{cb_e, cb_P, cb_f}:
                  none(Word(1n+p), Z, x, h)
            case Bk.Term.Mat{ca_k, ca_h, ca_m}:
              none(Word(1n+p), Z, x, h)
            case Bk.Term.Efq{}:
              none(Word(1n+p), Z, x, h)
            case Bk.Term.Eql{ca_a, ca_b, ca_T}:
              none(Word(1n+p), Z, x, h)
            case Bk.Term.Rfl{}:
              none(Word(1n+p), Z, x, h)
            case Bk.Term.Rwt{ca_e, ca_P, ca_f}:
              none(Word(1n+p), Z, x, h)
        case Bk.Quan.Q2{}:
          none(Word(1n+p), Z, x, h)
    case Bk.Term.Prj{c_h}:
      none(Word(1n+p), Z, x, h)
    case Bk.Term.Enu{c_ks}:
      none(Word(1n+p), Z, x, h)
    case Bk.Term.Lab{c_k}:
      none(Word(1n+p), Z, x, h)
    case Bk.Term.Mat{c_k, c_h, c_m}:
      none(Word(1n+p), Z, x, h)
    case Bk.Term.Efq{}:
      none(Word(1n+p), Z, x, h)
    case Bk.Term.Eql{c_a, c_b, c_T}:
      none(Word(1n+p), Z, x, h)
    case Bk.Term.Rfl{}:
      none(Word(1n+p), Z, x, h)
    case Bk.Term.Rwt{c_e, c_P, c_f}:
      none(Word(1n+p), Z, x, h)

# a constructor other than WCon gives no word
def no_wcon(-Z: Type, -p: Nat, -k: List<&2, Word(8n)>, q2: Bk.Quan, c: Bk.Term, d: Bk.Term, -x: Word(1n+p), eb: {Sd.Name.is_eq(k, Pg.Program.name.wcon()) == False{} : Bool}, h: {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, c, d}}) == Some{x} : Maybe<&2, Word(1n+p)>}) -> Z:
  match q2:
    case Bk.Quan.Q0{}:
      none(Word(1n+p), Z, x, h)
    case Bk.Quan.Q1{}:
      no_wcon.c(Z, p, k, c, d, x, eb, h)
    case Bk.Quan.Q2{}:
      none(Word(1n+p), Z, x, h)

def word0(q: Bk.Quan, a: Bk.Term, b: Bk.Term, -x: Word(0n), e: {q == Bk.Quan.Q1{} : Bk.Quan}, h: {Pg.Program.unword(0n, B.Term.whole(By.nf(Bk.Term.Tup{q, a, b}))) == Some{x} : Maybe<&2, Word(0n)>}) -> {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{q, a, b})) == Some{x} : Maybe<&2, Word(0n)>}:
  match q:
    case Bk.Quan.Q0{}:
      Pk.ff({Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q0{}, a, b})) == Some{x} : Maybe<&2, Word(0n)>}, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q0{}, Bk.Quan.Q1{}, e))
    case Bk.Quan.Q1{}:
      match a:
        case Bk.Term.Var{a_i}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{a_i}, b})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Ref{a_k}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ref{a_k}, b})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Ann{a_x, a_T}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ann{a_x, a_T}, b})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Let{a_q, a_v, a_f}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Let{a_q, a_v, a_f}, b})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Typ{a_q}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Typ{a_q}, b})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Min{a_a, a_b}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Min{a_a, a_b}, b})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.All{a_q, a_A, a_B}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.All{a_q, a_A, a_B}, b})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Lam{a_q, a_f}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lam{a_q, a_f}, b})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.App{a_q, a_f, a_x}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{a_q, a_f, a_x}, b})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Sig{a_q, a_A, a_B}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Sig{a_q, a_A, a_B}, b})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Tup{a_q, a_a, a_b}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{a_q, a_a, a_b}, b})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Prj{a_h}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Prj{a_h}, b})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Enu{a_ks}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Enu{a_ks}, b})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Lab{+k}:
          match b:
            case Bk.Term.Var{b_i}:
              none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Var{b_i}})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
            case Bk.Term.Ref{b_k}:
              none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Ref{b_k}})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
            case Bk.Term.Ann{b_x, b_T}:
              none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Ann{b_x, b_T}})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
            case Bk.Term.Let{b_q, b_v, b_f}:
              none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Let{b_q, b_v, b_f}})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
            case Bk.Term.Typ{b_q}:
              none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Typ{b_q}})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
            case Bk.Term.Min{b_a, b_b}:
              none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Min{b_a, b_b}})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
            case Bk.Term.All{b_q, b_A, b_B}:
              none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.All{b_q, b_A, b_B}})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
            case Bk.Term.Lam{b_q, b_f}:
              none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lam{b_q, b_f}})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
            case Bk.Term.App{b_q, b_f, b_x}:
              none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.App{b_q, b_f, b_x}})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
            case Bk.Term.Sig{b_q, b_A, b_B}:
              none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Sig{b_q, b_A, b_B}})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
            case Bk.Term.Tup{b_q, b_a, b_b}:
              none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{b_q, b_a, b_b}})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
            case Bk.Term.Prj{b_h}:
              none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Prj{b_h}})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
            case Bk.Term.Enu{b_ks}:
              none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Enu{b_ks}})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
            case Bk.Term.Lab{+v}:
              h
            case Bk.Term.Mat{b_k, b_h, b_m}:
              none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Mat{b_k, b_h, b_m}})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
            case Bk.Term.Efq{}:
              none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Efq{}})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
            case Bk.Term.Eql{b_a, b_b, b_T}:
              none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Eql{b_a, b_b, b_T}})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
            case Bk.Term.Rfl{}:
              none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Rfl{}})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
            case Bk.Term.Rwt{b_e, b_P, b_f}:
              none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Rwt{b_e, b_P, b_f}})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Mat{a_k, a_h, a_m}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Mat{a_k, a_h, a_m}, b})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Efq{}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Efq{}, b})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Eql{a_a, a_b, a_T}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Eql{a_a, a_b, a_T}, b})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Rfl{}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rfl{}, b})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Rwt{a_e, a_P, a_f}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rwt{a_e, a_P, a_f}, b})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
    case Bk.Quan.Q2{}:
      Pk.ff({Pg.Program.unword(0n, By.nf(Bk.Term.Tup{Bk.Quan.Q2{}, a, b})) == Some{x} : Maybe<&2, Word(0n)>}, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q2{}, Bk.Quan.Q1{}, e))

def wordS.e(+es: List<&2, Bk.Def>, +p: Nat, +k: List<&2, Word(8n)>, +bv: List<&2, Word(8n)>, +u1: List<&2, Word(8n)>, q3: Bk.Quan, e3: {q3 == Bk.Quan.Q1{} : Bk.Quan}, +y: Bk.Term, +py: TD.TypedD<es, Nil{}, y, F.Type.word(F.Term.of_nat(p))>, dz: Bk.Term, -x: Word(1n+p), h: {Pg.Program.unword(1n+p, B.Term.whole(By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{q3, y, dz}}}))) == Some{x} : Maybe<&2, Word(1n+p)>}, ih: @y: Bk.Term -> @py: TD.TypedD<es, Nil{}, y, F.Type.word(F.Term.of_nat(p))> -> @-x2: Word(p) -> {Pg.Program.unword(p, B.Term.whole(By.nf(y))) == Some{x2} : Maybe<&2, Word(p)>} -> {Pg.Program.unword(p, By.nf(y)) == Some{x2} : Maybe<&2, Word(p)>}) -> {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{q3, y, dz}}})) == Some{x} : Maybe<&2, Word(1n+p)>}:
  match q3:
    case Bk.Quan.Q0{}:
      Pk.ff({Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q0{}, y, dz}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q0{}, Bk.Quan.Q1{}, e3))
    case Bk.Quan.Q1{}:
      match dz:
        case Bk.Term.Var{dz_i}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y, Bk.Term.Var{dz_i}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Ref{dz_k}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y, Bk.Term.Ref{dz_k}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Ann{dz_x, dz_T}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y, Bk.Term.Ann{dz_x, dz_T}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Let{dz_q, dz_v, dz_f}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y, Bk.Term.Let{dz_q, dz_v, dz_f}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Typ{dz_q}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y, Bk.Term.Typ{dz_q}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Min{dz_a, dz_b}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y, Bk.Term.Min{dz_a, dz_b}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.All{dz_q, dz_A, dz_B}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y, Bk.Term.All{dz_q, dz_A, dz_B}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Lam{dz_q, dz_f}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y, Bk.Term.Lam{dz_q, dz_f}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.App{dz_q, dz_f, dz_x}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y, Bk.Term.App{dz_q, dz_f, dz_x}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Sig{dz_q, dz_A, dz_B}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y, Bk.Term.Sig{dz_q, dz_A, dz_B}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Tup{dz_q, dz_a, dz_b}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y, Bk.Term.Tup{dz_q, dz_a, dz_b}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Prj{dz_h}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y, Bk.Term.Prj{dz_h}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Enu{dz_ks}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y, Bk.Term.Enu{dz_ks}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Lab{+u2}:
          wlift(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && Sd.Name.is_eq(u1, Pg.Program.name.unit()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), Pg.Program.unbit(bv), Pg.Program.unword(p, B.Term.whole(By.nf(y))), Pg.Program.unword(p, By.nf(y)), x, h, x2 => h2 => ih(y, py, x2, h2))
        case Bk.Term.Mat{dz_k, dz_h, dz_m}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y, Bk.Term.Mat{dz_k, dz_h, dz_m}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Efq{}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y, Bk.Term.Efq{}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Eql{dz_a, dz_b, dz_T}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y, Bk.Term.Eql{dz_a, dz_b, dz_T}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Rfl{}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y, Bk.Term.Rfl{}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Rwt{dz_e, dz_P, dz_f}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, y, Bk.Term.Rwt{dz_e, dz_P, dz_f}}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
    case Bk.Quan.Q2{}:
      Pk.ff({Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q2{}, y, dz}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q2{}, Bk.Quan.Q1{}, e3))

def wordS.d(+es: List<&2, Bk.Def>, +fa: Facts<es>, +p: Nat, +k: List<&2, Word(8n)>, +ek: {k == Pg.Program.name.wcon() : List<&2, Word(8n)>}, q4: Bk.Quan, ca: Bk.Term, cb: Bk.Term, e4: {q4 == Bk.Quan.Q1{} : Bk.Quan}, d: Bk.Term, +pw: TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{q4, ca, cb}, d}}, F.Type.word(F.Term.of_nat(1n+p))>, -x: Word(1n+p), h: {Pg.Program.unword(1n+p, B.Term.whole(By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{q4, ca, cb}, d}}))) == Some{x} : Maybe<&2, Word(1n+p)>}, ih: @y: Bk.Term -> @py: TD.TypedD<es, Nil{}, y, F.Type.word(F.Term.of_nat(p))> -> @-x2: Word(p) -> {Pg.Program.unword(p, B.Term.whole(By.nf(y))) == Some{x2} : Maybe<&2, Word(p)>} -> {Pg.Program.unword(p, By.nf(y)) == Some{x2} : Maybe<&2, Word(p)>}) -> {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{q4, ca, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}:
  match q4:
    case Bk.Quan.Q0{}:
      Pk.ff({Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q0{}, ca, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q0{}, Bk.Quan.Q1{}, e4))
    case Bk.Quan.Q1{}:
      match ca:
        case Bk.Term.Var{ca_i}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{ca_i}, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Ref{ca_k}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ref{ca_k}, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Ann{ca_x, ca_T}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ann{ca_x, ca_T}, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Let{ca_q, ca_v, ca_f}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Let{ca_q, ca_v, ca_f}, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Typ{ca_q}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Typ{ca_q}, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Min{ca_a, ca_b}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Min{ca_a, ca_b}, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.All{ca_q, ca_A, ca_B}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.All{ca_q, ca_A, ca_B}, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Lam{ca_q, ca_f}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lam{ca_q, ca_f}, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.App{ca_q, ca_f, ca_x}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{ca_q, ca_f, ca_x}, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Sig{ca_q, ca_A, ca_B}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Sig{ca_q, ca_A, ca_B}, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Tup{ca_q, ca_a, ca_b}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{ca_q, ca_a, ca_b}, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Prj{ca_h}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Prj{ca_h}, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Enu{ca_ks}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Enu{ca_ks}, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Lab{+bv}:
          match cb:
            case Bk.Term.Var{cb_i}:
              none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Var{cb_i}}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
            case Bk.Term.Ref{cb_k}:
              none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Ref{cb_k}}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
            case Bk.Term.Ann{cb_x, cb_T}:
              none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Ann{cb_x, cb_T}}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
            case Bk.Term.Let{cb_q, cb_v, cb_f}:
              none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Let{cb_q, cb_v, cb_f}}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
            case Bk.Term.Typ{cb_q}:
              none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Typ{cb_q}}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
            case Bk.Term.Min{cb_a, cb_b}:
              none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Min{cb_a, cb_b}}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
            case Bk.Term.All{cb_q, cb_A, cb_B}:
              none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.All{cb_q, cb_A, cb_B}}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
            case Bk.Term.Lam{cb_q, cb_f}:
              none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lam{cb_q, cb_f}}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
            case Bk.Term.App{cb_q, cb_f, cb_x}:
              none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.App{cb_q, cb_f, cb_x}}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
            case Bk.Term.Sig{cb_q, cb_A, cb_B}:
              none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Sig{cb_q, cb_A, cb_B}}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
            case Bk.Term.Tup{cb_q, cb_a, cb_b}:
              none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Tup{cb_q, cb_a, cb_b}}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
            case Bk.Term.Prj{cb_h}:
              none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Prj{cb_h}}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
            case Bk.Term.Enu{cb_ks}:
              none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Enu{cb_ks}}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
            case Bk.Term.Lab{+u1}:
              match d:
                case Bk.Term.Var{d_i}:
                  none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Var{d_i}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
                case Bk.Term.Ref{d_k}:
                  none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Ref{d_k}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
                case Bk.Term.Ann{d_x, d_T}:
                  none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Ann{d_x, d_T}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
                case Bk.Term.Let{d_q, d_v, d_f}:
                  none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Let{d_q, d_v, d_f}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
                case Bk.Term.Typ{d_q}:
                  none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Typ{d_q}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
                case Bk.Term.Min{d_a, d_b}:
                  none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Min{d_a, d_b}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
                case Bk.Term.All{d_q, d_A, d_B}:
                  none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.All{d_q, d_A, d_B}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
                case Bk.Term.Lam{d_q, d_f}:
                  none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Lam{d_q, d_f}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
                case Bk.Term.App{d_q, d_f, d_x}:
                  none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.App{d_q, d_f, d_x}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
                case Bk.Term.Sig{d_q, d_A, d_B}:
                  none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Sig{d_q, d_A, d_B}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
                case Bk.Term.Tup{+q3, +y, +dz}:
              wordS.e(es, p, k, bv, u1, q3, Fld.e(es, q3, y, F.Type.word(F.Term.of_nat(p)), wc(es, fa, p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, y, Bk.Quan.Q1{}, q3, dz, (%ek : TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{q3, y, dz}}}, F.Type.word(F.Term.of_nat(1n+p))>; pw))), y, Fld.p(es, q3, y, F.Type.word(F.Term.of_nat(p)), wc(es, fa, p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, y, Bk.Quan.Q1{}, q3, dz, (%ek : TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Tup{q3, y, dz}}}, F.Type.word(F.Term.of_nat(1n+p))>; pw))), dz, x, h, ih)
                case Bk.Term.Prj{d_h}:
                  none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Prj{d_h}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
                case Bk.Term.Enu{d_ks}:
                  none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Enu{d_ks}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
                case Bk.Term.Lab{d_k}:
                  none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Lab{d_k}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
                case Bk.Term.Mat{d_k, d_h, d_m}:
                  none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Mat{d_k, d_h, d_m}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
                case Bk.Term.Efq{}:
                  none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Efq{}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
                case Bk.Term.Eql{d_a, d_b, d_T}:
                  none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Eql{d_a, d_b, d_T}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
                case Bk.Term.Rfl{}:
                  none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Rfl{}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
                case Bk.Term.Rwt{d_e, d_P, d_f}:
                  none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Lab{u1}}, Bk.Term.Rwt{d_e, d_P, d_f}}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
            case Bk.Term.Mat{cb_k, cb_h, cb_m}:
              none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Mat{cb_k, cb_h, cb_m}}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
            case Bk.Term.Efq{}:
              none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Efq{}}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
            case Bk.Term.Eql{cb_a, cb_b, cb_T}:
              none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Eql{cb_a, cb_b, cb_T}}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
            case Bk.Term.Rfl{}:
              none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Rfl{}}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
            case Bk.Term.Rwt{cb_e, cb_P, cb_f}:
              none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bv}, Bk.Term.Rwt{cb_e, cb_P, cb_f}}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Mat{ca_k, ca_h, ca_m}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Mat{ca_k, ca_h, ca_m}, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Efq{}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Efq{}, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Eql{ca_a, ca_b, ca_T}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Eql{ca_a, ca_b, ca_T}, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Rfl{}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rfl{}, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Rwt{ca_e, ca_P, ca_f}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rwt{ca_e, ca_P, ca_f}, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
    case Bk.Quan.Q2{}:
      Pk.ff({Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q2{}, ca, cb}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q2{}, Bk.Quan.Q1{}, e4))

def wordS.c(+es: List<&2, Bk.Def>, +fa: Facts<es>, +p: Nat, +k: List<&2, Word(8n)>, +ek: {k == Pg.Program.name.wcon() : List<&2, Word(8n)>}, q2: Bk.Quan, e2: {q2 == Bk.Quan.Q1{} : Bk.Quan}, c: Bk.Term, +pc: TD.TypedD<es, Nil{}, c, Bk.Term.Ref{F.Name.bool()}>, d: Bk.Term, +pw: TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, c, d}}, F.Type.word(F.Term.of_nat(1n+p))>, -x: Word(1n+p), h: {Pg.Program.unword(1n+p, B.Term.whole(By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, c, d}}))) == Some{x} : Maybe<&2, Word(1n+p)>}, ih: @y: Bk.Term -> @py: TD.TypedD<es, Nil{}, y, F.Type.word(F.Term.of_nat(p))> -> @-x2: Word(p) -> {Pg.Program.unword(p, B.Term.whole(By.nf(y))) == Some{x2} : Maybe<&2, Word(p)>} -> {Pg.Program.unword(p, By.nf(y)) == Some{x2} : Maybe<&2, Word(p)>}) -> {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, c, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}:
  match q2:
    case Bk.Quan.Q0{}:
      Pk.ff({Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q0{}, c, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q0{}, Bk.Quan.Q1{}, e2))
    case Bk.Quan.Q1{}:
      match c:
        case Bk.Term.Var{c_i}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{c_i}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Ref{c_k}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ref{c_k}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Ann{c_x, c_T}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ann{c_x, c_T}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Let{c_q, c_v, c_f}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Let{c_q, c_v, c_f}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Typ{c_q}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Typ{c_q}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Min{c_a, c_b}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Min{c_a, c_b}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.All{c_q, c_A, c_B}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.All{c_q, c_A, c_B}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Lam{c_q, c_f}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lam{c_q, c_f}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.App{c_q, c_f, c_x}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{c_q, c_f, c_x}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Sig{c_q, c_A, c_B}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Sig{c_q, c_A, c_B}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Tup{+q4, +ca, +cb}:
          wordS.d(es, fa, p, k, ek, q4, ca, cb, q1_of(es, Bk.Term.Ref{F.Name.bool()}, q4, ca, cb, bsig(es, fa), pc), d, pw, x, h, ih)
        case Bk.Term.Prj{c_h}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Prj{c_h}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Enu{c_ks}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Enu{c_ks}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Lab{c_k}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c_k}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Mat{c_k, c_h, c_m}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Mat{c_k, c_h, c_m}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Efq{}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Efq{}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Eql{c_a, c_b, c_T}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Eql{c_a, c_b, c_T}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Rfl{}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rfl{}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Rwt{c_e, c_P, c_f}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rwt{c_e, c_P, c_f}, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
    case Bk.Quan.Q2{}:
      Pk.ff({Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q2{}, c, d}})) == Some{x} : Maybe<&2, Word(1n+p)>}, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q2{}, Bk.Quan.Q1{}, e2))

def wordS.k(+es: List<&2, Bk.Def>, +fa: Facts<es>, +p: Nat, +k: List<&2, Word(8n)>, bb: Bool, +eb: {Sd.Name.is_eq(k, Pg.Program.name.wcon()) == bb : Bool}, b: Bk.Term, +pw: TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b}, F.Type.word(F.Term.of_nat(1n+p))>, -x: Word(1n+p), h: {Pg.Program.unword(1n+p, B.Term.whole(By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b}))) == Some{x} : Maybe<&2, Word(1n+p)>}, ih: @y: Bk.Term -> @py: TD.TypedD<es, Nil{}, y, F.Type.word(F.Term.of_nat(p))> -> @-x2: Word(p) -> {Pg.Program.unword(p, B.Term.whole(By.nf(y))) == Some{x2} : Maybe<&2, Word(p)>} -> {Pg.Program.unword(p, By.nf(y)) == Some{x2} : Maybe<&2, Word(p)>}) -> {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b})) == Some{x} : Maybe<&2, Word(1n+p)>}:
  match bb:
    case False{}:
      match b:
        case Bk.Term.Var{b_i}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Var{b_i}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Ref{b_k}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Ref{b_k}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Ann{b_x, b_T}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Ann{b_x, b_T}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Let{b_q, b_v, b_f}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Let{b_q, b_v, b_f}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Typ{b_q}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Typ{b_q}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Min{b_a, b_b}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Min{b_a, b_b}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.All{b_q, b_A, b_B}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.All{b_q, b_A, b_B}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Lam{b_q, b_f}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lam{b_q, b_f}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.App{b_q, b_f, b_x}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.App{b_q, b_f, b_x}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Sig{b_q, b_A, b_B}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Sig{b_q, b_A, b_B}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Tup{b_q, b_a, b_b}:
          no_wcon({Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{b_q, b_a, b_b}})) == Some{x} : Maybe<&2, Word(1n+p)>}, p, k, Cd.Quan.whole(b_q), B.Term.whole(By.nf(b_a)), B.Term.whole(By.nf(b_b)), x, eb, h)
        case Bk.Term.Prj{b_h}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Prj{b_h}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Enu{b_ks}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Enu{b_ks}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Lab{b_k}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{b_k}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Mat{b_k, b_h, b_m}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Mat{b_k, b_h, b_m}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Efq{}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Efq{}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Eql{b_a, b_b, b_T}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Eql{b_a, b_b, b_T}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Rfl{}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Rfl{}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Rwt{b_e, b_P, b_f}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Rwt{b_e, b_P, b_f}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
    case True{}:
      match b:
        case Bk.Term.Var{b_i}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Var{b_i}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Ref{b_k}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Ref{b_k}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Ann{b_x, b_T}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Ann{b_x, b_T}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Let{b_q, b_v, b_f}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Let{b_q, b_v, b_f}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Typ{b_q}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Typ{b_q}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Min{b_a, b_b}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Min{b_a, b_b}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.All{b_q, b_A, b_B}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.All{b_q, b_A, b_B}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Lam{b_q, b_f}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lam{b_q, b_f}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.App{b_q, b_f, b_x}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.App{b_q, b_f, b_x}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Sig{b_q, b_A, b_B}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Sig{b_q, b_A, b_B}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Tup{+q2, +c, +d}:
          wordS.c(es, fa, p, k, Pk.name.eq(k, Pg.Program.name.wcon(), eb), q2, Fld.e(es, q2, c, Bk.Term.Ref{F.Name.bool()}, wb(es, fa, p, c, q2, d, (%Pk.name.eq(k, Pg.Program.name.wcon(), eb) : TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Tup{q2, c, d}}, F.Type.word(F.Term.of_nat(1n+p))>; pw))), c, Fld.p(es, q2, c, Bk.Term.Ref{F.Name.bool()}, wb(es, fa, p, c, q2, d, (%Pk.name.eq(k, Pg.Program.name.wcon(), eb) : TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Tup{q2, c, d}}, F.Type.word(F.Term.of_nat(1n+p))>; pw))), d, pw, x, h, ih)
        case Bk.Term.Prj{b_h}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Prj{b_h}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Enu{b_ks}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Enu{b_ks}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Lab{b_k}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{b_k}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Mat{b_k, b_h, b_m}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Mat{b_k, b_h, b_m}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Efq{}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Efq{}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Eql{b_a, b_b, b_T}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Eql{b_a, b_b, b_T}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Rfl{}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Rfl{}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Rwt{b_e, b_P, b_f}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Rwt{b_e, b_P, b_f}})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)

def wordS(+es: List<&2, Bk.Def>, +fa: Facts<es>, +p: Nat, q: Bk.Quan, a: Bk.Term, b: Bk.Term, +pw: TD.TypedD<es, Nil{}, Bk.Term.Tup{q, a, b}, F.Type.word(F.Term.of_nat(1n+p))>, -x: Word(1n+p), e: {q == Bk.Quan.Q1{} : Bk.Quan}, h: {Pg.Program.unword(1n+p, B.Term.whole(By.nf(Bk.Term.Tup{q, a, b}))) == Some{x} : Maybe<&2, Word(1n+p)>}, ih: @y: Bk.Term -> @py: TD.TypedD<es, Nil{}, y, F.Type.word(F.Term.of_nat(p))> -> @-x2: Word(p) -> {Pg.Program.unword(p, B.Term.whole(By.nf(y))) == Some{x2} : Maybe<&2, Word(p)>} -> {Pg.Program.unword(p, By.nf(y)) == Some{x2} : Maybe<&2, Word(p)>}) -> {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{q, a, b})) == Some{x} : Maybe<&2, Word(1n+p)>}:
  match q:
    case Bk.Quan.Q0{}:
      Pk.ff({Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q0{}, a, b})) == Some{x} : Maybe<&2, Word(1n+p)>}, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q0{}, Bk.Quan.Q1{}, e))
    case Bk.Quan.Q1{}:
      match a:
        case Bk.Term.Var{a_i}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{a_i}, b})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Ref{a_k}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ref{a_k}, b})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Ann{a_x, a_T}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ann{a_x, a_T}, b})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Let{a_q, a_v, a_f}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Let{a_q, a_v, a_f}, b})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Typ{a_q}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Typ{a_q}, b})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Min{a_a, a_b}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Min{a_a, a_b}, b})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.All{a_q, a_A, a_B}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.All{a_q, a_A, a_B}, b})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Lam{a_q, a_f}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lam{a_q, a_f}, b})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.App{a_q, a_f, a_x}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{a_q, a_f, a_x}, b})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Sig{a_q, a_A, a_B}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Sig{a_q, a_A, a_B}, b})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Tup{a_q, a_a, a_b}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{a_q, a_a, a_b}, b})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Prj{a_h}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Prj{a_h}, b})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Enu{a_ks}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Enu{a_ks}, b})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Lab{+k}:
          wordS.k(es, fa, p, k, Sd.Name.is_eq(k, Pg.Program.name.wcon()), {==}, b, pw, x, h, ih)
        case Bk.Term.Mat{a_k, a_h, a_m}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Mat{a_k, a_h, a_m}, b})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Efq{}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Efq{}, b})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Eql{a_a, a_b, a_T}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Eql{a_a, a_b, a_T}, b})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Rfl{}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rfl{}, b})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
        case Bk.Term.Rwt{a_e, a_P, a_f}:
          none(Word(1n+p), {Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rwt{a_e, a_P, a_f}, b})) == Some{x} : Maybe<&2, Word(1n+p)>}, x, h)
    case Bk.Quan.Q2{}:
      Pk.ff({Pg.Program.unword(1n+p, By.nf(Bk.Term.Tup{Bk.Quan.Q2{}, a, b})) == Some{x} : Maybe<&2, Word(1n+p)>}, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q2{}, Bk.Quan.Q1{}, e))

# a word at Word(p): where unword reads the whole of its pairs, it reads its own pairs
def word(+es: List<&2, Bk.Def>, +fa: Facts<es>, p: Nat, w: Bk.Term, +pw: TD.TypedD<es, Nil{}, w, F.Type.word(F.Term.of_nat(p))>, -x: Word(p), h: {Pg.Program.unword(p, B.Term.whole(By.nf(w))) == Some{x} : Maybe<&2, Word(p)>}) -> {Pg.Program.unword(p, By.nf(w)) == Some{x} : Maybe<&2, Word(p)>}:
  match p:
    case 0n:
      match w:
        case Bk.Term.Var{w_i}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Var{w_i})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Ref{w_k}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Ref{w_k})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Ann{w_x, w_T}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Ann{w_x, w_T})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Let{w_q, w_v, w_f}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Let{w_q, w_v, w_f})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Typ{w_q}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Typ{w_q})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Min{w_a, w_b}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Min{w_a, w_b})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.All{w_q, w_A, w_B}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.All{w_q, w_A, w_B})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Lam{w_q, w_f}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Lam{w_q, w_f})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.App{w_q, w_f, w_x}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.App{w_q, w_f, w_x})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Sig{w_q, w_A, w_B}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Sig{w_q, w_A, w_B})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Tup{+wq, +wa, +wb0}:
          word0(wq, wa, wb0, x, q1_of(es, F.Type.word(F.Term.of_nat(0n)), wq, wa, wb0, wsig(es, fa, 0n), pw), h)
        case Bk.Term.Prj{w_h}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Prj{w_h})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Enu{w_ks}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Enu{w_ks})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Lab{w_k}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Lab{w_k})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Mat{w_k, w_h, w_m}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Mat{w_k, w_h, w_m})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Efq{}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Efq{})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Eql{w_a, w_b, w_T}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Eql{w_a, w_b, w_T})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Rfl{}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Rfl{})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
        case Bk.Term.Rwt{w_e, w_P, w_f}:
          none(Word(0n), {Pg.Program.unword(0n, By.nf(Bk.Term.Rwt{w_e, w_P, w_f})) == Some{x} : Maybe<&2, Word(0n)>}, x, h)
    case 1n+(+p0):
      match w:
        case Bk.Term.Var{w_i}:
          none(Word(1n+p0), {Pg.Program.unword(1n+p0, By.nf(Bk.Term.Var{w_i})) == Some{x} : Maybe<&2, Word(1n+p0)>}, x, h)
        case Bk.Term.Ref{w_k}:
          none(Word(1n+p0), {Pg.Program.unword(1n+p0, By.nf(Bk.Term.Ref{w_k})) == Some{x} : Maybe<&2, Word(1n+p0)>}, x, h)
        case Bk.Term.Ann{w_x, w_T}:
          none(Word(1n+p0), {Pg.Program.unword(1n+p0, By.nf(Bk.Term.Ann{w_x, w_T})) == Some{x} : Maybe<&2, Word(1n+p0)>}, x, h)
        case Bk.Term.Let{w_q, w_v, w_f}:
          none(Word(1n+p0), {Pg.Program.unword(1n+p0, By.nf(Bk.Term.Let{w_q, w_v, w_f})) == Some{x} : Maybe<&2, Word(1n+p0)>}, x, h)
        case Bk.Term.Typ{w_q}:
          none(Word(1n+p0), {Pg.Program.unword(1n+p0, By.nf(Bk.Term.Typ{w_q})) == Some{x} : Maybe<&2, Word(1n+p0)>}, x, h)
        case Bk.Term.Min{w_a, w_b}:
          none(Word(1n+p0), {Pg.Program.unword(1n+p0, By.nf(Bk.Term.Min{w_a, w_b})) == Some{x} : Maybe<&2, Word(1n+p0)>}, x, h)
        case Bk.Term.All{w_q, w_A, w_B}:
          none(Word(1n+p0), {Pg.Program.unword(1n+p0, By.nf(Bk.Term.All{w_q, w_A, w_B})) == Some{x} : Maybe<&2, Word(1n+p0)>}, x, h)
        case Bk.Term.Lam{w_q, w_f}:
          none(Word(1n+p0), {Pg.Program.unword(1n+p0, By.nf(Bk.Term.Lam{w_q, w_f})) == Some{x} : Maybe<&2, Word(1n+p0)>}, x, h)
        case Bk.Term.App{w_q, w_f, w_x}:
          none(Word(1n+p0), {Pg.Program.unword(1n+p0, By.nf(Bk.Term.App{w_q, w_f, w_x})) == Some{x} : Maybe<&2, Word(1n+p0)>}, x, h)
        case Bk.Term.Sig{w_q, w_A, w_B}:
          none(Word(1n+p0), {Pg.Program.unword(1n+p0, By.nf(Bk.Term.Sig{w_q, w_A, w_B})) == Some{x} : Maybe<&2, Word(1n+p0)>}, x, h)
        case Bk.Term.Tup{+wq, +wa, +wb0}:
          wordS(es, fa, p0, wq, wa, wb0, pw, x, q1_of(es, F.Type.word(F.Term.of_nat(1n+p0)), wq, wa, wb0, wsig(es, fa, 1n+p0), pw), h, y => py => x2 => h2 => word(es, fa, p0, y, py, x2, h2))
        case Bk.Term.Prj{w_h}:
          none(Word(1n+p0), {Pg.Program.unword(1n+p0, By.nf(Bk.Term.Prj{w_h})) == Some{x} : Maybe<&2, Word(1n+p0)>}, x, h)
        case Bk.Term.Enu{w_ks}:
          none(Word(1n+p0), {Pg.Program.unword(1n+p0, By.nf(Bk.Term.Enu{w_ks})) == Some{x} : Maybe<&2, Word(1n+p0)>}, x, h)
        case Bk.Term.Lab{w_k}:
          none(Word(1n+p0), {Pg.Program.unword(1n+p0, By.nf(Bk.Term.Lab{w_k})) == Some{x} : Maybe<&2, Word(1n+p0)>}, x, h)
        case Bk.Term.Mat{w_k, w_h, w_m}:
          none(Word(1n+p0), {Pg.Program.unword(1n+p0, By.nf(Bk.Term.Mat{w_k, w_h, w_m})) == Some{x} : Maybe<&2, Word(1n+p0)>}, x, h)
        case Bk.Term.Efq{}:
          none(Word(1n+p0), {Pg.Program.unword(1n+p0, By.nf(Bk.Term.Efq{})) == Some{x} : Maybe<&2, Word(1n+p0)>}, x, h)
        case Bk.Term.Eql{w_a, w_b, w_T}:
          none(Word(1n+p0), {Pg.Program.unword(1n+p0, By.nf(Bk.Term.Eql{w_a, w_b, w_T})) == Some{x} : Maybe<&2, Word(1n+p0)>}, x, h)
        case Bk.Term.Rfl{}:
          none(Word(1n+p0), {Pg.Program.unword(1n+p0, By.nf(Bk.Term.Rfl{})) == Some{x} : Maybe<&2, Word(1n+p0)>}, x, h)
        case Bk.Term.Rwt{w_e, w_P, w_f}:
          none(Word(1n+p0), {Pg.Program.unword(1n+p0, By.nf(Bk.Term.Rwt{w_e, w_P, w_f})) == Some{x} : Maybe<&2, Word(1n+p0)>}, x, h)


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

def no_con.d(-Z: Type, -k: List<&2, Word(8n)>, -X: Bk.Term, D: Bk.Term, -o: List<&2, Word(8n)>, eb: {Sd.Name.is_eq(k, Pg.Program.name.con()) == False{} : Bool}, h: {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, X, D}}) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> Z:
  match D:
    case Bk.Term.Var{D_i}:
      none(List<&2, Word(8n)>, Z, o, h)
    case Bk.Term.Ref{D_k}:
      none(List<&2, Word(8n)>, Z, o, h)
    case Bk.Term.Ann{D_x, D_T}:
      none(List<&2, Word(8n)>, Z, o, h)
    case Bk.Term.Let{D_q, D_v, D_f}:
      none(List<&2, Word(8n)>, Z, o, h)
    case Bk.Term.Typ{D_q}:
      none(List<&2, Word(8n)>, Z, o, h)
    case Bk.Term.Min{D_a, D_b}:
      none(List<&2, Word(8n)>, Z, o, h)
    case Bk.Term.All{D_q, D_A, D_B}:
      none(List<&2, Word(8n)>, Z, o, h)
    case Bk.Term.Lam{D_q, D_f}:
      none(List<&2, Word(8n)>, Z, o, h)
    case Bk.Term.App{D_q, D_f, D_x}:
      none(List<&2, Word(8n)>, Z, o, h)
    case Bk.Term.Sig{D_q, D_A, D_B}:
      none(List<&2, Word(8n)>, Z, o, h)
    case Bk.Term.Tup{+q3, +R, +zz}:
      match q3:
        case Bk.Quan.Q0{}:
          none(List<&2, Word(8n)>, Z, o, h)
        case Bk.Quan.Q1{}:
          match zz:
            case Bk.Term.Var{zz_i}:
              none(List<&2, Word(8n)>, Z, o, h)
            case Bk.Term.Ref{zz_k}:
              none(List<&2, Word(8n)>, Z, o, h)
            case Bk.Term.Ann{zz_x, zz_T}:
              none(List<&2, Word(8n)>, Z, o, h)
            case Bk.Term.Let{zz_q, zz_v, zz_f}:
              none(List<&2, Word(8n)>, Z, o, h)
            case Bk.Term.Typ{zz_q}:
              none(List<&2, Word(8n)>, Z, o, h)
            case Bk.Term.Min{zz_a, zz_b}:
              none(List<&2, Word(8n)>, Z, o, h)
            case Bk.Term.All{zz_q, zz_A, zz_B}:
              none(List<&2, Word(8n)>, Z, o, h)
            case Bk.Term.Lam{zz_q, zz_f}:
              none(List<&2, Word(8n)>, Z, o, h)
            case Bk.Term.App{zz_q, zz_f, zz_x}:
              none(List<&2, Word(8n)>, Z, o, h)
            case Bk.Term.Sig{zz_q, zz_A, zz_B}:
              none(List<&2, Word(8n)>, Z, o, h)
            case Bk.Term.Tup{zz_q, zz_a, zz_b}:
              none(List<&2, Word(8n)>, Z, o, h)
            case Bk.Term.Prj{zz_h}:
              none(List<&2, Word(8n)>, Z, o, h)
            case Bk.Term.Enu{zz_ks}:
              none(List<&2, Word(8n)>, Z, o, h)
            case Bk.Term.Lab{+u}:
              none(List<&2, Word(8n)>, Z, o, (%eb : {Pg.Program.unbytes.con(_ && Sd.Name.is_eq(u, Pg.Program.name.unit()), Pg.Program.unword(8n, X), Pg.Program.unbytes(R)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; h))
            case Bk.Term.Mat{zz_k, zz_h, zz_m}:
              none(List<&2, Word(8n)>, Z, o, h)
            case Bk.Term.Efq{}:
              none(List<&2, Word(8n)>, Z, o, h)
            case Bk.Term.Eql{zz_a, zz_b, zz_T}:
              none(List<&2, Word(8n)>, Z, o, h)
            case Bk.Term.Rfl{}:
              none(List<&2, Word(8n)>, Z, o, h)
            case Bk.Term.Rwt{zz_e, zz_P, zz_f}:
              none(List<&2, Word(8n)>, Z, o, h)
        case Bk.Quan.Q2{}:
          none(List<&2, Word(8n)>, Z, o, h)
    case Bk.Term.Prj{D_h}:
      none(List<&2, Word(8n)>, Z, o, h)
    case Bk.Term.Enu{D_ks}:
      none(List<&2, Word(8n)>, Z, o, h)
    case Bk.Term.Lab{D_k}:
      none(List<&2, Word(8n)>, Z, o, h)
    case Bk.Term.Mat{D_k, D_h, D_m}:
      none(List<&2, Word(8n)>, Z, o, h)
    case Bk.Term.Efq{}:
      none(List<&2, Word(8n)>, Z, o, h)
    case Bk.Term.Eql{D_a, D_b, D_T}:
      none(List<&2, Word(8n)>, Z, o, h)
    case Bk.Term.Rfl{}:
      none(List<&2, Word(8n)>, Z, o, h)
    case Bk.Term.Rwt{D_e, D_P, D_f}:
      none(List<&2, Word(8n)>, Z, o, h)

# a constructor other than Con gives no list, past the first
def no_con(-Z: Type, -k: List<&2, Word(8n)>, q2: Bk.Quan, -X: Bk.Term, D: Bk.Term, -o: List<&2, Word(8n)>, eb: {Sd.Name.is_eq(k, Pg.Program.name.con()) == False{} : Bool}, h: {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, X, D}}) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> Z:
  match q2:
    case Bk.Quan.Q0{}:
      none(List<&2, Word(8n)>, Z, o, h)
    case Bk.Quan.Q1{}:
      no_con.d(Z, k, X, D, o, eb, h)
    case Bk.Quan.Q2{}:
      none(List<&2, Word(8n)>, Z, o, h)

def go.nil(q: Bk.Quan, -k: List<&2, Word(8n)>, -v: List<&2, Word(8n)>, -o: List<&2, Word(8n)>, e1: {q == Bk.Quan.Q1{} : Bk.Quan}, h: {Pg.Program.unbytes(B.Term.whole(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Lab{v}}))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> {Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Lab{v}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match q:
    case Bk.Quan.Q0{}:
      Pk.ff({Pg.Program.unbytes(By.nf(Bk.Term.Tup{Bk.Quan.Q0{}, Bk.Term.Lab{k}, Bk.Term.Lab{v}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q0{}, Bk.Quan.Q1{}, e1))
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      Pk.ff({Pg.Program.unbytes(By.nf(Bk.Term.Tup{Bk.Quan.Q2{}, Bk.Term.Lab{k}, Bk.Term.Lab{v}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q2{}, Bk.Quan.Q1{}, e1))

def go.abs_a(-Z: Type, q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -o: List<&2, Word(8n)>, e1: {q == Bk.Quan.Q1{} : Bk.Quan}, h: {Pg.Program.unbytes(B.Term.whole(By.nf(Bk.Term.Tup{q, a, b}))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, na: {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(a)), B.Term.whole(By.nf(b))}) == None{} : Maybe<&2, List<&2, Word(8n)>>}) -> Z:
  match q:
    case Bk.Quan.Q0{}:
      Pk.ff(Z, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q0{}, Bk.Quan.Q1{}, e1))
    case Bk.Quan.Q1{}:
      none(List<&2, Word(8n)>, Z, o, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, None{}, Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(a)), B.Term.whole(By.nf(b))}), Some{o}, Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(a)), B.Term.whole(By.nf(b))}), None{}, na), h))
    case Bk.Quan.Q2{}:
      Pk.ff(Z, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q2{}, Bk.Quan.Q1{}, e1))

def go.abs_b2.t(-Z: Type, q2: Bk.Quan, e2: {q2 == Bk.Quan.Q1{} : Bk.Quan}, -k: List<&2, Word(8n)>, -x: Bk.Term, -b2: Bk.Term, -o: List<&2, Word(8n)>, h: {Pg.Program.unbytes(B.Term.whole(By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, b2}}))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, nb: {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(x)), B.Term.whole(By.nf(b2))}}) == None{} : Maybe<&2, List<&2, Word(8n)>>}) -> Z:
  match q2:
    case Bk.Quan.Q0{}:
      Pk.ff(Z, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q0{}, Bk.Quan.Q1{}, e2))
    case Bk.Quan.Q1{}:
      none(List<&2, Word(8n)>, Z, o, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, None{}, Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(x)), B.Term.whole(By.nf(b2))}}), Some{o}, Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(x)), B.Term.whole(By.nf(b2))}}), None{}, nb), h))
    case Bk.Quan.Q2{}:
      Pk.ff(Z, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q2{}, Bk.Quan.Q1{}, e2))

def go.abs_b2(-Z: Type, +es: List<&2, Bk.Def>, +fa: Facts<es>, q: Bk.Quan, +k: List<&2, Word(8n)>, bb: Bool, +eb: {Sd.Name.is_eq(k, Pg.Program.name.con()) == bb : Bool}, +q2: Bk.Quan, +x: Bk.Term, +b2: Bk.Term, +pu: TD.TypedD<es, Nil{}, Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, b2}}, F.Type.bytes()>, -o: List<&2, Word(8n)>, e1: {q == Bk.Quan.Q1{} : Bk.Quan}, h: {Pg.Program.unbytes(B.Term.whole(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, b2}}))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, nb: {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(x)), B.Term.whole(By.nf(b2))}}) == None{} : Maybe<&2, List<&2, Word(8n)>>}) -> Z:
  match q:
    case Bk.Quan.Q0{}:
      Pk.ff(Z, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q0{}, Bk.Quan.Q1{}, e1))
    case Bk.Quan.Q1{}:
      match bb:
        case False{}:
          no_con(Z, k, Cd.Quan.whole(q2), B.Term.whole(By.nf(x)), B.Term.whole(By.nf(b2)), o, eb, h)
        case True{}:
          go.abs_b2.t(Z, q2, Fld.e(es, q2, x, F.Type.byte(), lb(es, fa, x, q2, b2, (%Pk.name.eq(k, Pg.Program.name.con(), eb) : TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Tup{q2, x, b2}}, F.Type.bytes()>; pu))), k, x, b2, o, h, nb)
    case Bk.Quan.Q2{}:
      Pk.ff(Z, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q2{}, Bk.Quan.Q1{}, e1))

def go.abs_z.t(-Z: Type, q2: Bk.Quan, e2: {q2 == Bk.Quan.Q1{} : Bk.Quan}, q3: Bk.Quan, e3: {q3 == Bk.Quan.Q1{} : Bk.Quan}, -k: List<&2, Word(8n)>, -x: Bk.Term, -r: Bk.Term, -zc: Bk.Term, -o: List<&2, Word(8n)>, h: {Pg.Program.unbytes(B.Term.whole(By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, zc}}}))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, nz: {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(x)), Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(r)), B.Term.whole(By.nf(zc))}}}) == None{} : Maybe<&2, List<&2, Word(8n)>>}) -> Z:
  match q2:
    case Bk.Quan.Q0{}:
      Pk.ff(Z, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q0{}, Bk.Quan.Q1{}, e2))
    case Bk.Quan.Q1{}:
      match q3:
        case Bk.Quan.Q0{}:
          Pk.ff(Z, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q0{}, Bk.Quan.Q1{}, e3))
        case Bk.Quan.Q1{}:
          none(List<&2, Word(8n)>, Z, o, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, None{}, Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(x)), Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(r)), B.Term.whole(By.nf(zc))}}}), Some{o}, Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(x)), Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(r)), B.Term.whole(By.nf(zc))}}}), None{}, nz), h))
        case Bk.Quan.Q2{}:
          Pk.ff(Z, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q2{}, Bk.Quan.Q1{}, e3))
    case Bk.Quan.Q2{}:
      Pk.ff(Z, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q2{}, Bk.Quan.Q1{}, e2))

def go.abs_z(-Z: Type, +es: List<&2, Bk.Def>, +fa: Facts<es>, q: Bk.Quan, +k: List<&2, Word(8n)>, bb: Bool, +eb: {Sd.Name.is_eq(k, Pg.Program.name.con()) == bb : Bool}, +q2: Bk.Quan, +x: Bk.Term, +q3: Bk.Quan, +r: Bk.Term, +zc: Bk.Term, +pu: TD.TypedD<es, Nil{}, Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, zc}}}, F.Type.bytes()>, -o: List<&2, Word(8n)>, e1: {q == Bk.Quan.Q1{} : Bk.Quan}, h: {Pg.Program.unbytes(B.Term.whole(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, zc}}}))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, nz: {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(x)), Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(By.nf(r)), B.Term.whole(By.nf(zc))}}}) == None{} : Maybe<&2, List<&2, Word(8n)>>}) -> Z:
  match q:
    case Bk.Quan.Q0{}:
      Pk.ff(Z, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q0{}, Bk.Quan.Q1{}, e1))
    case Bk.Quan.Q1{}:
      match bb:
        case False{}:
          no_con(Z, k, Cd.Quan.whole(q2), B.Term.whole(By.nf(x)), B.Term.whole(By.nf(Bk.Term.Tup{q3, r, zc})), o, eb, h)
        case True{}:
          go.abs_z.t(Z, q2, Fld.e(es, q2, x, F.Type.byte(), lb(es, fa, x, q2, Bk.Term.Tup{q3, r, zc}, (%Pk.name.eq(k, Pg.Program.name.con(), eb) : TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, zc}}}, F.Type.bytes()>; pu))), q3, Fld.e(es, q3, r, F.Type.bytes(), lc(es, fa, x, r, q2, q3, zc, (%Pk.name.eq(k, Pg.Program.name.con(), eb) : TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, zc}}}, F.Type.bytes()>; pu))), k, x, r, zc, o, h, nz)
    case Bk.Quan.Q2{}:
      Pk.ff(Z, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q2{}, Bk.Quan.Q1{}, e1))

def go.real(+es: List<&2, Bk.Def>, +fa: Facts<es>, +k: List<&2, Word(8n)>, +v: List<&2, Word(8n)>, q2: Bk.Quan, e2: {q2 == Bk.Quan.Q1{} : Bk.Quan}, +x: Bk.Term, +px: TD.TypedD<es, Nil{}, x, F.Type.byte()>, q3: Bk.Quan, e3: {q3 == Bk.Quan.Q1{} : Bk.Quan}, +r: Bk.Term, +pr: TD.TypedD<es, Nil{}, r, F.Type.bytes()>, -o: List<&2, Word(8n)>, h: {Pg.Program.unbytes(B.Term.whole(By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}}))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, ih: @pr: TD.TypedD<es, Nil{}, r, F.Type.bytes()> -> @-o2: List<&2, Word(8n)> -> {Pg.Program.unbytes(B.Term.whole(By.nf(r))) == Some{o2} : Maybe<&2, List<&2, Word(8n)>>} -> {Pg.Program.unbytes(By.nf(r)) == Some{o2} : Maybe<&2, List<&2, Word(8n)>>}) -> {Pg.Program.unbytes(By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match q2:
    case Bk.Quan.Q0{}:
      Pk.ff({Pg.Program.unbytes(By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q0{}, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q0{}, Bk.Quan.Q1{}, e2))
    case Bk.Quan.Q1{}:
      match q3:
        case Bk.Quan.Q0{}:
          Pk.ff({Pg.Program.unbytes(By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, x, Bk.Term.Tup{Bk.Quan.Q0{}, r, Bk.Term.Lab{v}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q0{}, Bk.Quan.Q1{}, e3))
        case Bk.Quan.Q1{}:
          blift(Sd.Name.is_eq(k, Pg.Program.name.con()) && Sd.Name.is_eq(v, Pg.Program.name.unit()), Pg.Program.unword(8n, B.Term.whole(By.nf(x))), Pg.Program.unword(8n, By.nf(x)), Pg.Program.unbytes(B.Term.whole(By.nf(r))), Pg.Program.unbytes(By.nf(r)), o, h, x2 => hx => word(es, fa, 8n, x, px, x2, hx), o2 => hr => ih(pr, o2, hr))
        case Bk.Quan.Q2{}:
          Pk.ff({Pg.Program.unbytes(By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, x, Bk.Term.Tup{Bk.Quan.Q2{}, r, Bk.Term.Lab{v}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q2{}, Bk.Quan.Q1{}, e3))
    case Bk.Quan.Q2{}:
      Pk.ff({Pg.Program.unbytes(By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q2{}, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q2{}, Bk.Quan.Q1{}, e2))

def go.k(+es: List<&2, Bk.Def>, +fa: Facts<es>, q: Bk.Quan, +k: List<&2, Word(8n)>, bb: Bool, +eb: {Sd.Name.is_eq(k, Pg.Program.name.con()) == bb : Bool}, +q2: Bk.Quan, +x: Bk.Term, +q3: Bk.Quan, +r: Bk.Term, +v: List<&2, Word(8n)>, +pu: TD.TypedD<es, Nil{}, Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}}, F.Type.bytes()>, -o: List<&2, Word(8n)>, e1: {q == Bk.Quan.Q1{} : Bk.Quan}, h: {Pg.Program.unbytes(B.Term.whole(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}}))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, ih: @pr: TD.TypedD<es, Nil{}, r, F.Type.bytes()> -> @-o2: List<&2, Word(8n)> -> {Pg.Program.unbytes(B.Term.whole(By.nf(r))) == Some{o2} : Maybe<&2, List<&2, Word(8n)>>} -> {Pg.Program.unbytes(By.nf(r)) == Some{o2} : Maybe<&2, List<&2, Word(8n)>>}) -> {Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match q:
    case Bk.Quan.Q0{}:
      Pk.ff({Pg.Program.unbytes(By.nf(Bk.Term.Tup{Bk.Quan.Q0{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q0{}, Bk.Quan.Q1{}, e1))
    case Bk.Quan.Q1{}:
      match bb:
        case False{}:
          no_con({Pg.Program.unbytes(By.nf(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, k, Cd.Quan.whole(q2), B.Term.whole(By.nf(x)), B.Term.whole(By.nf(Bk.Term.Tup{q3, r, Bk.Term.Lab{v}})), o, eb, h)
        case True{}:
          go.real(es, fa, k, v, q2, Fld.e(es, q2, x, F.Type.byte(), lb(es, fa, x, q2, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}, (%Pk.name.eq(k, Pg.Program.name.con(), eb) : TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}}, F.Type.bytes()>; pu))), x, Fld.p(es, q2, x, F.Type.byte(), lb(es, fa, x, q2, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}, (%Pk.name.eq(k, Pg.Program.name.con(), eb) : TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}}, F.Type.bytes()>; pu))), q3, Fld.e(es, q3, r, F.Type.bytes(), lc(es, fa, x, r, q2, q3, Bk.Term.Lab{v}, (%Pk.name.eq(k, Pg.Program.name.con(), eb) : TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}}, F.Type.bytes()>; pu))), r, Fld.p(es, q3, r, F.Type.bytes(), lc(es, fa, x, r, q2, q3, Bk.Term.Lab{v}, (%Pk.name.eq(k, Pg.Program.name.con(), eb) : TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}}, F.Type.bytes()>; pu))), o, h, ih)
    case Bk.Quan.Q2{}:
      Pk.ff({Pg.Program.unbytes(By.nf(Bk.Term.Tup{Bk.Quan.Q2{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, Equal.cong(Bk.Quan, Bool, r => qone(r), Bk.Quan.Q2{}, Bk.Quan.Q1{}, e1))

# a list at Bytes: where unbytes reads the whole of its pairs, it reads its own pairs
def go(+es: List<&2, Bk.Def>, +fa: Facts<es>, u: Bk.Term, +pu: TD.TypedD<es, Nil{}, u, F.Type.bytes()>, -o: List<&2, Word(8n)>, h: {Pg.Program.unbytes(B.Term.whole(By.nf(u))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> {Pg.Program.unbytes(By.nf(u)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match u:
    case Bk.Term.Var{u_i}:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes(By.nf(Bk.Term.Var{u_i})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)
    case Bk.Term.Ref{u_k}:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes(By.nf(Bk.Term.Ref{u_k})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)
    case Bk.Term.Ann{u_x, u_T}:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes(By.nf(Bk.Term.Ann{u_x, u_T})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)
    case Bk.Term.Let{u_q, u_v, u_f}:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes(By.nf(Bk.Term.Let{u_q, u_v, u_f})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)
    case Bk.Term.Typ{u_q}:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes(By.nf(Bk.Term.Typ{u_q})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)
    case Bk.Term.Min{u_a, u_b}:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes(By.nf(Bk.Term.Min{u_a, u_b})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)
    case Bk.Term.All{u_q, u_A, u_B}:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes(By.nf(Bk.Term.All{u_q, u_A, u_B})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)
    case Bk.Term.Lam{u_q, u_f}:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes(By.nf(Bk.Term.Lam{u_q, u_f})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)
    case Bk.Term.App{u_q, u_f, u_x}:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes(By.nf(Bk.Term.App{u_q, u_f, u_x})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)
    case Bk.Term.Sig{u_q, u_A, u_B}:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes(By.nf(Bk.Term.Sig{u_q, u_A, u_B})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)
    case Bk.Term.Tup{+q, +a, +b}:
      match a:
        case Bk.Term.Var{a_i}:
          go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Var{a_i}, b})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Var{a_i}, b, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Var{a_i}, b, lsig(es, fa), pu), h, {==})
        case Bk.Term.Ref{a_k}:
          go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Ref{a_k}, b})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Ref{a_k}, b, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Ref{a_k}, b, lsig(es, fa), pu), h, {==})
        case Bk.Term.Ann{a_x, a_T}:
          go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Ann{a_x, a_T}, b})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Ann{a_x, a_T}, b, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Ann{a_x, a_T}, b, lsig(es, fa), pu), h, {==})
        case Bk.Term.Let{a_q, a_v, a_f}:
          go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Let{a_q, a_v, a_f}, b})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Let{a_q, a_v, a_f}, b, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Let{a_q, a_v, a_f}, b, lsig(es, fa), pu), h, {==})
        case Bk.Term.Typ{a_q}:
          go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Typ{a_q}, b})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Typ{a_q}, b, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Typ{a_q}, b, lsig(es, fa), pu), h, {==})
        case Bk.Term.Min{a_a, a_b}:
          go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Min{a_a, a_b}, b})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Min{a_a, a_b}, b, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Min{a_a, a_b}, b, lsig(es, fa), pu), h, {==})
        case Bk.Term.All{a_q, a_A, a_B}:
          go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.All{a_q, a_A, a_B}, b})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.All{a_q, a_A, a_B}, b, o, q1_of(es, F.Type.bytes(), q, Bk.Term.All{a_q, a_A, a_B}, b, lsig(es, fa), pu), h, {==})
        case Bk.Term.Lam{a_q, a_f}:
          go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lam{a_q, a_f}, b})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Lam{a_q, a_f}, b, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lam{a_q, a_f}, b, lsig(es, fa), pu), h, {==})
        case Bk.Term.App{a_q, a_f, a_x}:
          go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.App{a_q, a_f, a_x}, b})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.App{a_q, a_f, a_x}, b, o, q1_of(es, F.Type.bytes(), q, Bk.Term.App{a_q, a_f, a_x}, b, lsig(es, fa), pu), h, {==})
        case Bk.Term.Sig{a_q, a_A, a_B}:
          go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Sig{a_q, a_A, a_B}, b})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Sig{a_q, a_A, a_B}, b, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Sig{a_q, a_A, a_B}, b, lsig(es, fa), pu), h, {==})
        case Bk.Term.Tup{a_q, a_a, a_b}:
          go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Tup{a_q, a_a, a_b}, b})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Tup{a_q, a_a, a_b}, b, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Tup{a_q, a_a, a_b}, b, lsig(es, fa), pu), h, {==})
        case Bk.Term.Prj{a_h}:
          go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Prj{a_h}, b})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Prj{a_h}, b, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Prj{a_h}, b, lsig(es, fa), pu), h, {==})
        case Bk.Term.Enu{a_ks}:
          go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Enu{a_ks}, b})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Enu{a_ks}, b, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Enu{a_ks}, b, lsig(es, fa), pu), h, {==})
        case Bk.Term.Lab{+k}:
          match b:
            case Bk.Term.Var{b_i}:
              go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Var{b_i}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Lab{k}, Bk.Term.Var{b_i}, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Var{b_i}, lsig(es, fa), pu), h, {==})
            case Bk.Term.Ref{b_k}:
              go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Ref{b_k}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Lab{k}, Bk.Term.Ref{b_k}, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Ref{b_k}, lsig(es, fa), pu), h, {==})
            case Bk.Term.Ann{b_x, b_T}:
              go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Ann{b_x, b_T}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Lab{k}, Bk.Term.Ann{b_x, b_T}, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Ann{b_x, b_T}, lsig(es, fa), pu), h, {==})
            case Bk.Term.Let{b_q, b_v, b_f}:
              go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Let{b_q, b_v, b_f}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Lab{k}, Bk.Term.Let{b_q, b_v, b_f}, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Let{b_q, b_v, b_f}, lsig(es, fa), pu), h, {==})
            case Bk.Term.Typ{b_q}:
              go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Typ{b_q}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Lab{k}, Bk.Term.Typ{b_q}, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Typ{b_q}, lsig(es, fa), pu), h, {==})
            case Bk.Term.Min{b_a, b_b}:
              go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Min{b_a, b_b}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Lab{k}, Bk.Term.Min{b_a, b_b}, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Min{b_a, b_b}, lsig(es, fa), pu), h, {==})
            case Bk.Term.All{b_q, b_A, b_B}:
              go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.All{b_q, b_A, b_B}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Lab{k}, Bk.Term.All{b_q, b_A, b_B}, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.All{b_q, b_A, b_B}, lsig(es, fa), pu), h, {==})
            case Bk.Term.Lam{b_q, b_f}:
              go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Lam{b_q, b_f}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Lab{k}, Bk.Term.Lam{b_q, b_f}, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Lam{b_q, b_f}, lsig(es, fa), pu), h, {==})
            case Bk.Term.App{b_q, b_f, b_x}:
              go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.App{b_q, b_f, b_x}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Lab{k}, Bk.Term.App{b_q, b_f, b_x}, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.App{b_q, b_f, b_x}, lsig(es, fa), pu), h, {==})
            case Bk.Term.Sig{b_q, b_A, b_B}:
              go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Sig{b_q, b_A, b_B}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Lab{k}, Bk.Term.Sig{b_q, b_A, b_B}, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Sig{b_q, b_A, b_B}, lsig(es, fa), pu), h, {==})
            case Bk.Term.Tup{+q2, +x, +b2}:
              match b2:
                case Bk.Term.Var{b2_i}:
                  go.abs_b2({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Var{b2_i}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, Bk.Term.Var{b2_i}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Var{b2_i}}, lsig(es, fa), pu), h, {==})
                case Bk.Term.Ref{b2_k}:
                  go.abs_b2({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Ref{b2_k}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, Bk.Term.Ref{b2_k}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Ref{b2_k}}, lsig(es, fa), pu), h, {==})
                case Bk.Term.Ann{b2_x, b2_T}:
                  go.abs_b2({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Ann{b2_x, b2_T}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, Bk.Term.Ann{b2_x, b2_T}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Ann{b2_x, b2_T}}, lsig(es, fa), pu), h, {==})
                case Bk.Term.Let{b2_q, b2_v, b2_f}:
                  go.abs_b2({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Let{b2_q, b2_v, b2_f}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, Bk.Term.Let{b2_q, b2_v, b2_f}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Let{b2_q, b2_v, b2_f}}, lsig(es, fa), pu), h, {==})
                case Bk.Term.Typ{b2_q}:
                  go.abs_b2({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Typ{b2_q}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, Bk.Term.Typ{b2_q}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Typ{b2_q}}, lsig(es, fa), pu), h, {==})
                case Bk.Term.Min{b2_a, b2_b}:
                  go.abs_b2({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Min{b2_a, b2_b}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, Bk.Term.Min{b2_a, b2_b}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Min{b2_a, b2_b}}, lsig(es, fa), pu), h, {==})
                case Bk.Term.All{b2_q, b2_A, b2_B}:
                  go.abs_b2({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.All{b2_q, b2_A, b2_B}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, Bk.Term.All{b2_q, b2_A, b2_B}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.All{b2_q, b2_A, b2_B}}, lsig(es, fa), pu), h, {==})
                case Bk.Term.Lam{b2_q, b2_f}:
                  go.abs_b2({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Lam{b2_q, b2_f}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, Bk.Term.Lam{b2_q, b2_f}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Lam{b2_q, b2_f}}, lsig(es, fa), pu), h, {==})
                case Bk.Term.App{b2_q, b2_f, b2_x}:
                  go.abs_b2({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.App{b2_q, b2_f, b2_x}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, Bk.Term.App{b2_q, b2_f, b2_x}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.App{b2_q, b2_f, b2_x}}, lsig(es, fa), pu), h, {==})
                case Bk.Term.Sig{b2_q, b2_A, b2_B}:
                  go.abs_b2({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Sig{b2_q, b2_A, b2_B}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, Bk.Term.Sig{b2_q, b2_A, b2_B}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Sig{b2_q, b2_A, b2_B}}, lsig(es, fa), pu), h, {==})
                case Bk.Term.Tup{+q3, +r, +zz}:
                  match zz:
                    case Bk.Term.Var{zz_i}:
                      go.abs_z({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Var{zz_i}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, q3, r, Bk.Term.Var{zz_i}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Var{zz_i}}}, lsig(es, fa), pu), h, {==})
                    case Bk.Term.Ref{zz_k}:
                      go.abs_z({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Ref{zz_k}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, q3, r, Bk.Term.Ref{zz_k}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Ref{zz_k}}}, lsig(es, fa), pu), h, {==})
                    case Bk.Term.Ann{zz_x, zz_T}:
                      go.abs_z({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Ann{zz_x, zz_T}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, q3, r, Bk.Term.Ann{zz_x, zz_T}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Ann{zz_x, zz_T}}}, lsig(es, fa), pu), h, {==})
                    case Bk.Term.Let{zz_q, zz_v, zz_f}:
                      go.abs_z({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Let{zz_q, zz_v, zz_f}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, q3, r, Bk.Term.Let{zz_q, zz_v, zz_f}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Let{zz_q, zz_v, zz_f}}}, lsig(es, fa), pu), h, {==})
                    case Bk.Term.Typ{zz_q}:
                      go.abs_z({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Typ{zz_q}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, q3, r, Bk.Term.Typ{zz_q}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Typ{zz_q}}}, lsig(es, fa), pu), h, {==})
                    case Bk.Term.Min{zz_a, zz_b}:
                      go.abs_z({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Min{zz_a, zz_b}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, q3, r, Bk.Term.Min{zz_a, zz_b}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Min{zz_a, zz_b}}}, lsig(es, fa), pu), h, {==})
                    case Bk.Term.All{zz_q, zz_A, zz_B}:
                      go.abs_z({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.All{zz_q, zz_A, zz_B}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, q3, r, Bk.Term.All{zz_q, zz_A, zz_B}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.All{zz_q, zz_A, zz_B}}}, lsig(es, fa), pu), h, {==})
                    case Bk.Term.Lam{zz_q, zz_f}:
                      go.abs_z({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lam{zz_q, zz_f}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, q3, r, Bk.Term.Lam{zz_q, zz_f}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lam{zz_q, zz_f}}}, lsig(es, fa), pu), h, {==})
                    case Bk.Term.App{zz_q, zz_f, zz_x}:
                      go.abs_z({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.App{zz_q, zz_f, zz_x}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, q3, r, Bk.Term.App{zz_q, zz_f, zz_x}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.App{zz_q, zz_f, zz_x}}}, lsig(es, fa), pu), h, {==})
                    case Bk.Term.Sig{zz_q, zz_A, zz_B}:
                      go.abs_z({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Sig{zz_q, zz_A, zz_B}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, q3, r, Bk.Term.Sig{zz_q, zz_A, zz_B}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Sig{zz_q, zz_A, zz_B}}}, lsig(es, fa), pu), h, {==})
                    case Bk.Term.Tup{zz_q, zz_a, zz_b}:
                      go.abs_z({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Tup{zz_q, zz_a, zz_b}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, q3, r, Bk.Term.Tup{zz_q, zz_a, zz_b}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Tup{zz_q, zz_a, zz_b}}}, lsig(es, fa), pu), h, {==})
                    case Bk.Term.Prj{zz_h}:
                      go.abs_z({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Prj{zz_h}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, q3, r, Bk.Term.Prj{zz_h}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Prj{zz_h}}}, lsig(es, fa), pu), h, {==})
                    case Bk.Term.Enu{zz_ks}:
                      go.abs_z({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Enu{zz_ks}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, q3, r, Bk.Term.Enu{zz_ks}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Enu{zz_ks}}}, lsig(es, fa), pu), h, {==})
                    case Bk.Term.Lab{+v}:
                      go.k(es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, q3, r, v, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Lab{v}}}, lsig(es, fa), pu), h, pr => o2 => h2 => go(es, fa, r, pr, o2, h2))
                    case Bk.Term.Mat{zz_k, zz_h, zz_m}:
                      go.abs_z({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Mat{zz_k, zz_h, zz_m}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, q3, r, Bk.Term.Mat{zz_k, zz_h, zz_m}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Mat{zz_k, zz_h, zz_m}}}, lsig(es, fa), pu), h, {==})
                    case Bk.Term.Efq{}:
                      go.abs_z({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Efq{}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, q3, r, Bk.Term.Efq{}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Efq{}}}, lsig(es, fa), pu), h, {==})
                    case Bk.Term.Eql{zz_a, zz_b, zz_T}:
                      go.abs_z({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Eql{zz_a, zz_b, zz_T}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, q3, r, Bk.Term.Eql{zz_a, zz_b, zz_T}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Eql{zz_a, zz_b, zz_T}}}, lsig(es, fa), pu), h, {==})
                    case Bk.Term.Rfl{}:
                      go.abs_z({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Rfl{}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, q3, r, Bk.Term.Rfl{}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Rfl{}}}, lsig(es, fa), pu), h, {==})
                    case Bk.Term.Rwt{zz_e, zz_P, zz_f}:
                      go.abs_z({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Rwt{zz_e, zz_P, zz_f}}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, q3, r, Bk.Term.Rwt{zz_e, zz_P, zz_f}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Tup{q3, r, Bk.Term.Rwt{zz_e, zz_P, zz_f}}}, lsig(es, fa), pu), h, {==})
                case Bk.Term.Prj{b2_h}:
                  go.abs_b2({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Prj{b2_h}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, Bk.Term.Prj{b2_h}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Prj{b2_h}}, lsig(es, fa), pu), h, {==})
                case Bk.Term.Enu{b2_ks}:
                  go.abs_b2({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Enu{b2_ks}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, Bk.Term.Enu{b2_ks}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Enu{b2_ks}}, lsig(es, fa), pu), h, {==})
                case Bk.Term.Lab{b2_k}:
                  go.abs_b2({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Lab{b2_k}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, Bk.Term.Lab{b2_k}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Lab{b2_k}}, lsig(es, fa), pu), h, {==})
                case Bk.Term.Mat{b2_k, b2_h, b2_m}:
                  go.abs_b2({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Mat{b2_k, b2_h, b2_m}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, Bk.Term.Mat{b2_k, b2_h, b2_m}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Mat{b2_k, b2_h, b2_m}}, lsig(es, fa), pu), h, {==})
                case Bk.Term.Efq{}:
                  go.abs_b2({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Efq{}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, Bk.Term.Efq{}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Efq{}}, lsig(es, fa), pu), h, {==})
                case Bk.Term.Eql{b2_a, b2_b, b2_T}:
                  go.abs_b2({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Eql{b2_a, b2_b, b2_T}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, Bk.Term.Eql{b2_a, b2_b, b2_T}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Eql{b2_a, b2_b, b2_T}}, lsig(es, fa), pu), h, {==})
                case Bk.Term.Rfl{}:
                  go.abs_b2({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Rfl{}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, Bk.Term.Rfl{}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Rfl{}}, lsig(es, fa), pu), h, {==})
                case Bk.Term.Rwt{b2_e, b2_P, b2_f}:
                  go.abs_b2({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Rwt{b2_e, b2_P, b2_f}}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, es, fa, q, k, Sd.Name.is_eq(k, Pg.Program.name.con()), {==}, q2, x, Bk.Term.Rwt{b2_e, b2_P, b2_f}, pu, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Tup{q2, x, Bk.Term.Rwt{b2_e, b2_P, b2_f}}, lsig(es, fa), pu), h, {==})
            case Bk.Term.Prj{b_h}:
              go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Prj{b_h}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Lab{k}, Bk.Term.Prj{b_h}, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Prj{b_h}, lsig(es, fa), pu), h, {==})
            case Bk.Term.Enu{b_ks}:
              go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Enu{b_ks}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Lab{k}, Bk.Term.Enu{b_ks}, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Enu{b_ks}, lsig(es, fa), pu), h, {==})
            case Bk.Term.Lab{+v}:
              go.nil(q, k, v, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Lab{v}, lsig(es, fa), pu), h)
            case Bk.Term.Mat{b_k, b_h, b_m}:
              go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Mat{b_k, b_h, b_m}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Lab{k}, Bk.Term.Mat{b_k, b_h, b_m}, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Mat{b_k, b_h, b_m}, lsig(es, fa), pu), h, {==})
            case Bk.Term.Efq{}:
              go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Efq{}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Lab{k}, Bk.Term.Efq{}, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Efq{}, lsig(es, fa), pu), h, {==})
            case Bk.Term.Eql{b_a, b_b, b_T}:
              go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Eql{b_a, b_b, b_T}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Lab{k}, Bk.Term.Eql{b_a, b_b, b_T}, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Eql{b_a, b_b, b_T}, lsig(es, fa), pu), h, {==})
            case Bk.Term.Rfl{}:
              go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Rfl{}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Lab{k}, Bk.Term.Rfl{}, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Rfl{}, lsig(es, fa), pu), h, {==})
            case Bk.Term.Rwt{b_e, b_P, b_f}:
              go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Lab{k}, Bk.Term.Rwt{b_e, b_P, b_f}})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Lab{k}, Bk.Term.Rwt{b_e, b_P, b_f}, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Lab{k}, Bk.Term.Rwt{b_e, b_P, b_f}, lsig(es, fa), pu), h, {==})
        case Bk.Term.Mat{a_k, a_h, a_m}:
          go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Mat{a_k, a_h, a_m}, b})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Mat{a_k, a_h, a_m}, b, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Mat{a_k, a_h, a_m}, b, lsig(es, fa), pu), h, {==})
        case Bk.Term.Efq{}:
          go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Efq{}, b})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Efq{}, b, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Efq{}, b, lsig(es, fa), pu), h, {==})
        case Bk.Term.Eql{a_a, a_b, a_T}:
          go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Eql{a_a, a_b, a_T}, b})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Eql{a_a, a_b, a_T}, b, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Eql{a_a, a_b, a_T}, b, lsig(es, fa), pu), h, {==})
        case Bk.Term.Rfl{}:
          go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Rfl{}, b})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Rfl{}, b, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Rfl{}, b, lsig(es, fa), pu), h, {==})
        case Bk.Term.Rwt{a_e, a_P, a_f}:
          go.abs_a({Pg.Program.unbytes(By.nf(Bk.Term.Tup{q, Bk.Term.Rwt{a_e, a_P, a_f}, b})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, q, Bk.Term.Rwt{a_e, a_P, a_f}, b, o, q1_of(es, F.Type.bytes(), q, Bk.Term.Rwt{a_e, a_P, a_f}, b, lsig(es, fa), pu), h, {==})
    case Bk.Term.Prj{u_h}:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes(By.nf(Bk.Term.Prj{u_h})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)
    case Bk.Term.Enu{u_ks}:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes(By.nf(Bk.Term.Enu{u_ks})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)
    case Bk.Term.Lab{u_k}:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes(By.nf(Bk.Term.Lab{u_k})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)
    case Bk.Term.Mat{u_k, u_h, u_m}:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes(By.nf(Bk.Term.Mat{u_k, u_h, u_m})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)
    case Bk.Term.Efq{}:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes(By.nf(Bk.Term.Efq{})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)
    case Bk.Term.Eql{u_a, u_b, u_T}:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes(By.nf(Bk.Term.Eql{u_a, u_b, u_T})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)
    case Bk.Term.Rfl{}:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes(By.nf(Bk.Term.Rfl{})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)
    case Bk.Term.Rwt{u_e, u_P, u_f}:
      none(List<&2, Word(8n)>, {Pg.Program.unbytes(By.nf(Bk.Term.Rwt{u_e, u_P, u_f})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, o, h)


def bytes.q1(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool}, +st: B.Starts<es>, +u: Bk.Term,
  +pu: TD.TypedD<es, Nil{}, u, F.Type.bytes()>, +o: List<&2, Word(8n)>, h: {Pg.Program.unbytes(B.Term.whole(By.nf(u))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Pg.Program.unbytes(By.nf(u)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  go(es, facts(es, book, st), u, pu, o, h)
