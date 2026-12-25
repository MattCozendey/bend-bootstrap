import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ../claims.bend as Cl
import ../swaps.bend as Sw
import ./meta_subst.bend as MS
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_ends_size.bend as Z
import ./typed_data.bend as TD
import ./typed_open.bend as TO
import ./meta_fits.bend as MF
import ./meta_par.bend as MP
import ./par.bend as P
import ./subst.bend as MS_S
import ./run_type_conv.bend as RC
import ./run_type_fits.bend as RF
import ./run_type_gen.bend as RG
import ./run_type.bend as RT

# A term keeps its types when a closed part flips
# ===============================================
#
# A flip puts a closed term b in place of a closed term a that it converts with, where each type
# of a is one of b. A law that the user proved gives one: slow(x1 .. xn) and its right side.

# The least type of a call
# ------------------------

# f is a call of a def, and each type of f is one that P fits
type Least<-ds: List<&2, Bk.Def>, -f: Bk.Term, -P: Bk.Term> is Data:
  Least.ref{k: List<&2, Word(8n)>, n: List<&2, Word(8n)>, D: Bk.Term, v: Bk.Term, o: Bool, eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, D, v, o}} : Maybe<Bk.Def>}, ef: {f == Bk.Term.Ref{k} : Bk.Term}, eP: {P == D : Bk.Term}}
  Least.app{q: Bk.Quan, g: Bk.Term, x: Bk.Term, D: Bk.Term, B: Bk.Term, lg: Least<ds, g, Bk.Term.All{q, D, B}>, ef: {f == Bk.Term.App{q, g, x} : Bk.Term}, eP: {P == Ev.Term.inst(B, x) : Bk.Term}}

def kind(t: Bk.Term) -> Nat:
  match t:
    case Bk.Term.Var{+z0}:
      0n
    case Bk.Term.Ref{+z0}:
      1n
    case Bk.Term.Ann{+z0, +z1}:
      2n
    case Bk.Term.Let{+z0, +z1, +z2}:
      3n
    case Bk.Term.Typ{+z0}:
      4n
    case Bk.Term.Min{+z0, +z1}:
      5n
    case Bk.Term.All{+z0, +z1, +z2}:
      6n
    case Bk.Term.Lam{+z0, +z1}:
      7n
    case Bk.Term.App{+z0, +z1, +z2}:
      8n
    case Bk.Term.Sig{+z0, +z1, +z2}:
      9n
    case Bk.Term.Tup{+z0, +z1, +z2}:
      10n
    case Bk.Term.Prj{+z0}:
      11n
    case Bk.Term.Enu{+z0}:
      12n
    case Bk.Term.Lab{+z0}:
      13n
    case Bk.Term.Mat{+z0, +z1, +z2}:
      14n
    case Bk.Term.Efq{}:
      15n
    case Bk.Term.Eql{+z0, +z1, +z2}:
      16n
    case Bk.Term.Rfl{}:
      17n
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      18n

def apart(-G: Type, -t: Bk.Term, -X: Bk.Term, -Y: Bk.Term, ex: {t == X : Bk.Term}, ey: {t == Y : Bk.Term}, h: {Nat.is_eq(kind(X), kind(Y)) == False{} : Bool}, r: {Nat.is_eq(kind(Y), kind(Y)) == True{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Nat.is_eq(kind(Y), kind(Y)), True{}, (%Equal.trans(Bk.Term, X, t, Y, Equal.sym(Bk.Term, t, X, ex), ey) : {False{} == Nat.is_eq(kind(_), kind(Y)) : Bool}; Equal.sym(Bool, Nat.is_eq(kind(X), kind(Y)), False{}, h)), r))

def Ref.name(t: Bk.Term, d: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match t:
    case Bk.Term.Ref{k}:
      k
    case _:
      d

def def_type(m: Maybe<Bk.Def>, d: Bk.Term) -> Bk.Term:
  match m:
    case Some{Bk.Def{_, T, _, _}}:
      T
    case None{}:
      d

def eq_conv(-ds: List<&2, Bk.Def>, +a: Bk.Term, -b: Bk.Term, e: {a == b : Bk.Term}) -> TD.ConvD<ds, a, b>:
  %e : TD.ConvD<ds, a, _>
  TD.ConvD.refl(ds, a)

def same_ref(-t: Bk.Term, +k: List<&2, Word(8n)>, -j: List<&2, Word(8n)>, ek: {t == Bk.Term.Ref{k} : Bk.Term}, ej: {t == Bk.Term.Ref{j} : Bk.Term}) -> {j == k : List<&2, Word(8n)>}:
  %ek : {j == Ref.name(_, k) : List<&2, Word(8n)>}
  %Equal.sym(Bk.Term, t, Bk.Term.Ref{j}, ej) : {j == Ref.name(_, k) : List<&2, Word(8n)>}
  {==}

def same_def(-m: Maybe<Bk.Def>, +D: Bk.Term, -E: Bk.Term, -n: List<&2, Word(8n)>, -n2: List<&2, Word(8n)>, -v: Bk.Term, -v2: Bk.Term, -o: Bool, -o2: Bool, eg: {m == Some{Bk.Def{n, D, v, o}} : Maybe<Bk.Def>}, eh: {m == Some{Bk.Def{n2, E, v2, o2}} : Maybe<Bk.Def>}) -> {D == E : Bk.Term}:
  %eh : {D == def_type(_, D) : Bk.Term}
  %Equal.sym(Maybe<Bk.Def>, m, Some{Bk.Def{n, D, v, o}}, eg) : {D == def_type(_, D) : Bk.Term}
  {==}

def ref_fits(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, T>, +T1: Bk.Term, +t1: {T == T1 : Bk.Term}, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +D: Bk.Term, +v: Bk.Term, +o: Bool, +eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, D, v, o}} : Maybe<Bk.Def>}, +ek: {t == Bk.Term.Ref{k} : Bk.Term}) -> TD.FitsD<ds, D, T1>:
  match p:
    case TD.TypedD.var{+wi, +wA, +weg, +et, +weT}:
      apart(TD.FitsD<ds, D, T1>, t, Bk.Term.Var{wi}, Bk.Term.Ref{k}, et, ek, {==}, {==})
    case TD.TypedD.ref{+wk, +wn, +wD, +wv, +wo, +weg, +wec, +et, +weT}:
      %t1 : TD.FitsD<ds, D, _>
      %Equal.sym(Bk.Term, T, wD, weT) : TD.FitsD<ds, D, _>
      TD.FitsD.conv{eq_conv(ds, D, wD, same_def(Ev.Book.get(ds, k), D, wD, n, wn, v, wv, o, wo, eg, (%same_ref(t, k, wk, ek, et) : {Ev.Book.get(ds, _) == Some{Bk.Def{wn, wD, wv, wo}} : Maybe<Bk.Def>}; weg)))}
    case TD.TypedD.ann{+wx, +wpT, +wpx, +et}:
      apart(TD.FitsD<ds, D, T1>, t, Bk.Term.Ann{wx, T}, Bk.Term.Ref{k}, et, ek, {==}, {==})
    case TD.TypedD.lett{+wq, +wv, +wV, +wg, +wpv, +wpd, +wpf, +et}:
      apart(TD.FitsD<ds, D, T1>, t, Bk.Term.Let{wq, wv, wg}, Bk.Term.Ref{k}, et, ek, {==}, {==})
    case TD.TypedD.typ{+wq, +wpq, +et, +weT}:
      apart(TD.FitsD<ds, D, T1>, t, Bk.Term.Typ{wq}, Bk.Term.Ref{k}, et, ek, {==}, {==})
    case TD.TypedD.min{+wx, +wy, +wpx, +wpy, +et, +weT}:
      apart(TD.FitsD<ds, D, T1>, t, Bk.Term.Min{wx, wy}, Bk.Term.Ref{k}, et, ek, {==}, {==})
    case TD.TypedD.all{+wq, +wA, +wB, +wpA, +wpB, +et, +weT}:
      apart(TD.FitsD<ds, D, T1>, t, Bk.Term.All{wq, wA, wB}, Bk.Term.Ref{k}, et, ek, {==}, {==})
    case TD.TypedD.lam{+wq, +wp, +wA, +wB, +wg, +wel, +wpd, +wpf, +et, +weT}:
      apart(TD.FitsD<ds, D, T1>, t, Bk.Term.Lam{wq, wg}, Bk.Term.Ref{k}, et, ek, {==}, {==})
    case TD.TypedD.app{+wq, +wg, +wx, +wA, +wB, +wpg, +wpx, +et, +weT}:
      apart(TD.FitsD<ds, D, T1>, t, Bk.Term.App{wq, wg, wx}, Bk.Term.Ref{k}, et, ek, {==}, {==})
    case TD.TypedD.sig{+wq, +wA, +wB, +wg, +wpA, +wpB, +et, +weT}:
      apart(TD.FitsD<ds, D, T1>, t, Bk.Term.Sig{wq, wA, wB}, Bk.Term.Ref{k}, et, ek, {==}, {==})
    case TD.TypedD.tup{+wq, +wx, +wy, +wA, +wB, +wpx, +wpy, +et, +weT}:
      apart(TD.FitsD<ds, D, T1>, t, Bk.Term.Tup{wq, wx, wy}, Bk.Term.Ref{k}, et, ek, {==}, {==})
    case TD.TypedD.prj{+wq, +wr, +wh, +wA, +wB, +wQ, +wel, +wph, +et, +weT}:
      apart(TD.FitsD<ds, D, T1>, t, Bk.Term.Prj{wh}, Bk.Term.Ref{k}, et, ek, {==}, {==})
    case TD.TypedD.enu{+wks, +et, +weT}:
      apart(TD.FitsD<ds, D, T1>, t, Bk.Term.Enu{wks}, Bk.Term.Ref{k}, et, ek, {==}, {==})
    case TD.TypedD.lab{+wk, +wks, +wek, +et, +weT}:
      apart(TD.FitsD<ds, D, T1>, t, Bk.Term.Lab{wk}, Bk.Term.Ref{k}, et, ek, {==}, {==})
    case TD.TypedD.mat{+wq, +wk, +wks, +wh, +wm, +wQ, +wel, +wek, +wph, +wpm, +et, +weT}:
      apart(TD.FitsD<ds, D, T1>, t, Bk.Term.Mat{wk, wh, wm}, Bk.Term.Ref{k}, et, ek, {==}, {==})
    case TD.TypedD.efq{+wq, +wQ, +wel, +et, +weT}:
      apart(TD.FitsD<ds, D, T1>, t, Bk.Term.Efq{}, Bk.Term.Ref{k}, et, ek, {==}, {==})
    case TD.TypedD.eql{+wx, +wy, +wA, +wpA, +wpx, +wpy, +et, +weT}:
      apart(TD.FitsD<ds, D, T1>, t, Bk.Term.Eql{wx, wy, wA}, Bk.Term.Ref{k}, et, ek, {==}, {==})
    case TD.TypedD.rfl{+wx, +wy, +wA, +wc, +et, +weT}:
      apart(TD.FitsD<ds, D, T1>, t, Bk.Term.Rfl{}, Bk.Term.Ref{k}, et, ek, {==}, {==})
    case TD.TypedD.rwt{+we, +wQ, +wg, +wx, +wy, +wA, +wpe, +wpQ, +wpt, +wpg, +et}:
      apart(TD.FitsD<ds, D, T1>, t, Bk.Term.Rwt{we, wQ, wg}, Bk.Term.Ref{k}, et, ek, {==}, {==})
    case TD.TypedD.conv{+U, q, +c}:
      TD.FitsD.trans{U, ref_fits(ds, G, t, U, q, U, {==}, k, n, D, v, o, eg, ek), (%t1 : TD.FitsD<ds, U, _>; c)}

def inst_fits(+ds: List<&2, Bk.Def>, -T: Bk.Term, -B: Bk.Term, +x: Bk.Term, +q: Bk.Quan, -D: Bk.Term, -A: Bk.Term, +C: Bk.Term, fit: TD.FitsD<ds, Ev.Term.inst(C, x), T>, f: RF.AllFits<ds, q, D, B, q, A, C>) -> TD.FitsD<ds, Ev.Term.inst(B, x), T>:
  match f:
    case RF.AllFits{_, _, pB}:
      TD.FitsD.trans{Ev.Term.inst(C, x), TD.FitsD.subst(ds, B, C, pB, Con{x, Nil{}}, 0n), fit}

def app_fits(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -T: Bk.Term, +q: Bk.Quan, -g: Bk.Term, +x: Bk.Term, +D: Bk.Term, +B: Bk.Term, y: RG.Typed<ds, G, Bk.Term.App{q, g, x}, T>, r: @+A: Bk.Term -> @+C: Bk.Term -> TD.TypedD<ds, G, g, Bk.Term.All{q, A, C}> -> TD.FitsD<ds, Bk.Term.All{q, D, B}, Bk.Term.All{q, A, C}>) -> TD.FitsD<ds, Ev.Term.inst(B, x), T>:
  match y:
    case RG.Typed{+U, RG.GenApp{+A, +C, pg, _, eU}, fit}:
      inst_fits(ds, T, B, x, q, D, A, C, (%eU : TD.FitsD<ds, _, T>; fit), RF.fits_all(ds, q, D, B, q, A, C, r(A, C, pg)))

def least_fits(+ds: List<&2, Bk.Def>, -f: Bk.Term, -P: Bk.Term, l: Least<ds, f, P>, -G: List<&2, Bk.Term>, +T: Bk.Term, +p: TD.TypedD<ds, G, f, T>) -> TD.FitsD<ds, P, T>:
  match l:
    case Least.ref{+k, +n, +D, +v, +o, +eg, +ef, eP}:
      %Equal.sym(Bk.Term, P, D, eP) : TD.FitsD<ds, _, T>
      ref_fits(ds, G, f, T, p, T, {==}, k, n, D, v, o, eg, ef)
    case Least.app{+q, +g, +x, +D, +B, lg, +ef, eP}:
      %Equal.sym(Bk.Term, P, Ev.Term.inst(B, x), eP) : TD.FitsD<ds, _, T>
      app_fits(ds, G, T, q, g, x, D, B, RG.gen(ds, G, Bk.Term.App{q, g, x}, T, (%ef : TD.TypedD<ds, G, _, T>; p), T, {==}), (A => C => pg => least_fits(ds, g, Bk.Term.All{q, D, B}, lg, G, Bk.Term.All{q, A, C}, pg)))

# A term with the closed term put in
# ----------------------------------

type Flip<-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -P: Bk.Term> is Data:
  Flip{
    ca: {Th.Term.is_closed(a, 0n) == True{} : Bool},
    cb: {Th.Term.is_closed(b, 0n) == True{} : Bool},
    c: TD.ConvD<ds, a, b>,
    l: Least<ds, a, P>,
    pb: TD.TypedD<ds, Nil{}, b, P>
  }

def flip.type(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -a: Bk.Term, +b: Bk.Term, +P: Bk.Term, w: Flip<ds, a, b, P>, +T: Bk.Term, p: TD.TypedD<ds, G, a, T>) -> TD.TypedD<ds, G, b, T>:
  match w:
    case Flip{_, _, _, l, pb}:
      TO.typed_fits(ds, G, b, P, T, TO.typed_closed(ds, G, b, P, pb), least_fits(ds, a, P, l, G, T, p))

def step_hole(+ds: List<&2, Bk.Def>, +y: Bk.Term, +k: Nat, +a: Bk.Term, +b: Bk.Term, +p: MP.Step<ds, a, b>) -> MP.Step<ds, Ev.Term.subst(y, Con{a, Nil{}}, k), Ev.Term.subst(y, Con{b, Nil{}}, k)>:
  MP.Step.of(ds, Ev.Term.subst(y, Con{a, Nil{}}, k), Ev.Term.subst(y, Con{b, Nil{}}, k), MP.par_subst(ds, y, y, P.refl(ds, y), Con{a, Nil{}}, Con{b, Nil{}}, MP.Steps.one(ds, a, b, MP.Step.par(ds, a, b, p)), k))

def run_hole(+ds: List<&2, Bk.Def>, +y: Bk.Term, +k: Nat, -a: Bk.Term, -b: Bk.Term, r: MF.Run<ds, a, b>, +a1: Bk.Term, +ea: {a == a1 : Bk.Term}) -> MF.Run<ds, Ev.Term.subst(y, Con{a1, Nil{}}, k), Ev.Term.subst(y, Con{b, Nil{}}, k)>:
  match r:
    case MF.Run.refl{e}:
      %e : MF.Run<ds, Ev.Term.subst(y, Con{a1, Nil{}}, k), Ev.Term.subst(y, Con{_, Nil{}}, k)>
      %Equal.sym(Bk.Term, a, a1, ea) : MF.Run<ds, Ev.Term.subst(y, Con{a1, Nil{}}, k), Ev.Term.subst(y, Con{_, Nil{}}, k)>
      MF.Run.refl{{==}}
    case MF.Run.step{+m, +p, rest}:
      MF.Run.step{Ev.Term.subst(y, Con{m, Nil{}}, k), step_hole(ds, y, k, a1, m, (%ea : MP.Step<ds, _, m>; p)), run_hole(ds, y, k, m, b, rest, m, {==})}

def conv_hole(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, w: Flip<ds, a, b, P>, +y: Bk.Term, +k: Nat) -> TD.ConvD<ds, Ev.Term.subst(y, Con{a, Nil{}}, k), Ev.Term.subst(y, Con{b, Nil{}}, k)>:
  match w:
    case Flip{_, _, TD.ConvD{+m, pa, pb}, _, _}:
      TD.ConvD{Ev.Term.subst(y, Con{m, Nil{}}, k), run_hole(ds, y, k, a, m, pa, a, {==}), run_hole(ds, y, k, b, m, pb, b, {==})}

# what t, a term with a put in, is by its form, and that r is it with b put in instead
def Form(t: Bk.Term, r: Bk.Term, +a: Bk.Term, +b: Bk.Term, +k: Nat) -> Data:
  match t:
    case Bk.Term.Var{+z0}:
      {r == Bk.Term.Var{z0} : Bk.Term}
    case Bk.Term.Ref{+z0}:
      {r == Bk.Term.Ref{z0} : Bk.Term}
    case Bk.Term.Ann{+z0, +z1}:
      Sigma<&2, &2, Bk.Term, y0 => Sigma<&2, &2, Bk.Term, y1 => K.P2({Ev.Term.subst(y0, Con{a, Nil{}}, k) == z0 : Bk.Term}, K.P2({Ev.Term.subst(y1, Con{a, Nil{}}, k) == z1 : Bk.Term}, {r == Bk.Term.Ann{Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, k)} : Bk.Term}))>>
    case Bk.Term.Let{+z0, +z1, +z2}:
      Sigma<&2, &2, Bk.Term, y1 => Sigma<&2, &2, Bk.Term, y2 => K.P2({Ev.Term.subst(y1, Con{a, Nil{}}, k) == z1 : Bk.Term}, K.P2({Ev.Term.subst(y2, Con{a, Nil{}}, 1n+k) == z2 : Bk.Term}, {r == Bk.Term.Let{z0, Ev.Term.subst(y1, Con{b, Nil{}}, k), Ev.Term.subst(y2, Con{b, Nil{}}, 1n+k)} : Bk.Term}))>>
    case Bk.Term.Typ{+z0}:
      Sigma<&2, &2, Bk.Term, y0 => K.P2({Ev.Term.subst(y0, Con{a, Nil{}}, k) == z0 : Bk.Term}, {r == Bk.Term.Typ{Ev.Term.subst(y0, Con{b, Nil{}}, k)} : Bk.Term})>
    case Bk.Term.Min{+z0, +z1}:
      Sigma<&2, &2, Bk.Term, y0 => Sigma<&2, &2, Bk.Term, y1 => K.P2({Ev.Term.subst(y0, Con{a, Nil{}}, k) == z0 : Bk.Term}, K.P2({Ev.Term.subst(y1, Con{a, Nil{}}, k) == z1 : Bk.Term}, {r == Bk.Term.Min{Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, k)} : Bk.Term}))>>
    case Bk.Term.All{+z0, +z1, +z2}:
      Sigma<&2, &2, Bk.Term, y1 => Sigma<&2, &2, Bk.Term, y2 => K.P2({Ev.Term.subst(y1, Con{a, Nil{}}, k) == z1 : Bk.Term}, K.P2({Ev.Term.subst(y2, Con{a, Nil{}}, 1n+k) == z2 : Bk.Term}, {r == Bk.Term.All{z0, Ev.Term.subst(y1, Con{b, Nil{}}, k), Ev.Term.subst(y2, Con{b, Nil{}}, 1n+k)} : Bk.Term}))>>
    case Bk.Term.Lam{+z0, +z1}:
      Sigma<&2, &2, Bk.Term, y1 => K.P2({Ev.Term.subst(y1, Con{a, Nil{}}, 1n+k) == z1 : Bk.Term}, {r == Bk.Term.Lam{z0, Ev.Term.subst(y1, Con{b, Nil{}}, 1n+k)} : Bk.Term})>
    case Bk.Term.App{+z0, +z1, +z2}:
      Sigma<&2, &2, Bk.Term, y1 => Sigma<&2, &2, Bk.Term, y2 => K.P2({Ev.Term.subst(y1, Con{a, Nil{}}, k) == z1 : Bk.Term}, K.P2({Ev.Term.subst(y2, Con{a, Nil{}}, k) == z2 : Bk.Term}, {r == Bk.Term.App{z0, Ev.Term.subst(y1, Con{b, Nil{}}, k), Ev.Term.subst(y2, Con{b, Nil{}}, k)} : Bk.Term}))>>
    case Bk.Term.Sig{+z0, +z1, +z2}:
      Sigma<&2, &2, Bk.Term, y1 => Sigma<&2, &2, Bk.Term, y2 => K.P2({Ev.Term.subst(y1, Con{a, Nil{}}, k) == z1 : Bk.Term}, K.P2({Ev.Term.subst(y2, Con{a, Nil{}}, 1n+k) == z2 : Bk.Term}, {r == Bk.Term.Sig{z0, Ev.Term.subst(y1, Con{b, Nil{}}, k), Ev.Term.subst(y2, Con{b, Nil{}}, 1n+k)} : Bk.Term}))>>
    case Bk.Term.Tup{+z0, +z1, +z2}:
      Sigma<&2, &2, Bk.Term, y1 => Sigma<&2, &2, Bk.Term, y2 => K.P2({Ev.Term.subst(y1, Con{a, Nil{}}, k) == z1 : Bk.Term}, K.P2({Ev.Term.subst(y2, Con{a, Nil{}}, k) == z2 : Bk.Term}, {r == Bk.Term.Tup{z0, Ev.Term.subst(y1, Con{b, Nil{}}, k), Ev.Term.subst(y2, Con{b, Nil{}}, k)} : Bk.Term}))>>
    case Bk.Term.Prj{+z0}:
      Sigma<&2, &2, Bk.Term, y0 => K.P2({Ev.Term.subst(y0, Con{a, Nil{}}, k) == z0 : Bk.Term}, {r == Bk.Term.Prj{Ev.Term.subst(y0, Con{b, Nil{}}, k)} : Bk.Term})>
    case Bk.Term.Enu{+z0}:
      {r == Bk.Term.Enu{z0} : Bk.Term}
    case Bk.Term.Lab{+z0}:
      {r == Bk.Term.Lab{z0} : Bk.Term}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      Sigma<&2, &2, Bk.Term, y1 => Sigma<&2, &2, Bk.Term, y2 => K.P2({Ev.Term.subst(y1, Con{a, Nil{}}, k) == z1 : Bk.Term}, K.P2({Ev.Term.subst(y2, Con{a, Nil{}}, k) == z2 : Bk.Term}, {r == Bk.Term.Mat{z0, Ev.Term.subst(y1, Con{b, Nil{}}, k), Ev.Term.subst(y2, Con{b, Nil{}}, k)} : Bk.Term}))>>
    case Bk.Term.Efq{}:
      {r == Bk.Term.Efq{} : Bk.Term}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      Sigma<&2, &2, Bk.Term, y0 => Sigma<&2, &2, Bk.Term, y1 => Sigma<&2, &2, Bk.Term, y2 => K.P2({Ev.Term.subst(y0, Con{a, Nil{}}, k) == z0 : Bk.Term}, K.P2({Ev.Term.subst(y1, Con{a, Nil{}}, k) == z1 : Bk.Term}, K.P2({Ev.Term.subst(y2, Con{a, Nil{}}, k) == z2 : Bk.Term}, {r == Bk.Term.Eql{Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, k), Ev.Term.subst(y2, Con{b, Nil{}}, k)} : Bk.Term})))>>>
    case Bk.Term.Rfl{}:
      {r == Bk.Term.Rfl{} : Bk.Term}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      Sigma<&2, &2, Bk.Term, y0 => Sigma<&2, &2, Bk.Term, y1 => Sigma<&2, &2, Bk.Term, y2 => K.P2({Ev.Term.subst(y0, Con{a, Nil{}}, k) == z0 : Bk.Term}, K.P2({Ev.Term.subst(y1, Con{a, Nil{}}, 2n+k) == z1 : Bk.Term}, K.P2({Ev.Term.subst(y2, Con{a, Nil{}}, k) == z2 : Bk.Term}, {r == Bk.Term.Rwt{Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, 2n+k), Ev.Term.subst(y2, Con{b, Nil{}}, k)} : Bk.Term})))>>>

type Open<-t: Bk.Term, -r: Bk.Term, -a: Bk.Term, -b: Bk.Term, -k: Nat> is Data:
  Open.leaf{et: {t == a : Bk.Term}, er: {r == b : Bk.Term}}
  Open.form{h: Form(t, r, a, b, k)}

def hole.is(+x: Bk.Term, +k: Nat, c: {Th.Term.is_closed(x, 0n) == True{} : Bool}) -> {Ev.Term.subst(Bk.Term.Var{k}, Con{x, Nil{}}, k) == x : Bk.Term}:
  %MS.lift_self(x, Nil{}, k) : {_ == x : Bk.Term}
  Equal.sym(Bk.Term, x, Ev.Term.shift(x, k, 0n), MS.closed_up(x, k, 0n, c))

def open.var(+i: Nat, +k: Nat, w: MS.Tri<i, k>, +a: Bk.Term, +b: Bk.Term, ca: {Th.Term.is_closed(a, 0n) == True{} : Bool}, cb: {Th.Term.is_closed(b, 0n) == True{} : Bool}) -> Open<Ev.Term.subst(Bk.Term.Var{i}, Con{a, Nil{}}, k), Ev.Term.subst(Bk.Term.Var{i}, Con{b, Nil{}}, k), a, b, k>:
  match w:
    case MS.Tri.lt{+h}:
      Open.form{(%MS_S.lift_lt(Con{b, Nil{}}, k, i, h) : Form(Ev.Term.subst(Bk.Term.Var{i}, Con{a, Nil{}}, k), _, a, b, k); %MS_S.lift_lt(Con{a, Nil{}}, k, i, h) : Form(_, Bk.Term.Var{i}, a, b, k); {==})}
    case MS.Tri.eq{e}:
      %e : Open<Ev.Term.subst(Bk.Term.Var{_}, Con{a, Nil{}}, k), Ev.Term.subst(Bk.Term.Var{_}, Con{b, Nil{}}, k), a, b, k>
      Open.leaf{hole.is(a, k, ca), hole.is(b, k, cb)}
    case MS.Tri.gt{+j, e, +h}:
      %e : Open<Ev.Term.subst(Bk.Term.Var{_}, Con{a, Nil{}}, k), Ev.Term.subst(Bk.Term.Var{_}, Con{b, Nil{}}, k), a, b, k>
      Open.form{(%MS_S.lift_gt(b, k, j, h) : Form(Ev.Term.subst(Bk.Term.Var{1n+j}, Con{a, Nil{}}, k), _, a, b, k); %MS_S.lift_gt(a, k, j, h) : Form(_, Bk.Term.Var{j}, a, b, k); {==})}

def open(+f: Bk.Term, +k: Nat, +a: Bk.Term, +b: Bk.Term, ca: {Th.Term.is_closed(a, 0n) == True{} : Bool}, cb: {Th.Term.is_closed(b, 0n) == True{} : Bool}) -> Open<Ev.Term.subst(f, Con{a, Nil{}}, k), Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>:
  match f:
    case Bk.Term.Var{+i}:
      open.var(i, k, MS.Tri.of(i, k), a, b, ca, cb)
    case Bk.Term.Ref{+z0}:
      Open.form{{==}}
    case Bk.Term.Ann{+z0, +z1}:
      Open.form{(z0, (z1, ({==}, ({==}, {==}))))}
    case Bk.Term.Let{+z0, +z1, +z2}:
      Open.form{(z1, (z2, ({==}, ({==}, {==}))))}
    case Bk.Term.Typ{+z0}:
      Open.form{(z0, ({==}, {==}))}
    case Bk.Term.Min{+z0, +z1}:
      Open.form{(z0, (z1, ({==}, ({==}, {==}))))}
    case Bk.Term.All{+z0, +z1, +z2}:
      Open.form{(z1, (z2, ({==}, ({==}, {==}))))}
    case Bk.Term.Lam{+z0, +z1}:
      Open.form{(z1, ({==}, {==}))}
    case Bk.Term.App{+z0, +z1, +z2}:
      Open.form{(z1, (z2, ({==}, ({==}, {==}))))}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      Open.form{(z1, (z2, ({==}, ({==}, {==}))))}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      Open.form{(z1, (z2, ({==}, ({==}, {==}))))}
    case Bk.Term.Prj{+z0}:
      Open.form{(z0, ({==}, {==}))}
    case Bk.Term.Enu{+z0}:
      Open.form{{==}}
    case Bk.Term.Lab{+z0}:
      Open.form{{==}}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      Open.form{(z1, (z2, ({==}, ({==}, {==}))))}
    case Bk.Term.Efq{}:
      Open.form{{==}}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      Open.form{(z0, (z1, (z2, ({==}, ({==}, ({==}, {==}))))))}
    case Bk.Term.Rfl{}:
      Open.form{{==}}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      Open.form{(z0, (z1, (z2, ({==}, ({==}, ({==}, {==}))))))}

def opened(-ds: List<&2, Bk.Def>, +f: Bk.Term, +k: Nat, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, w: Flip<ds, a, b, P>) -> Open<Ev.Term.subst(f, Con{a, Nil{}}, k), Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>:
  match w:
    case Flip{ca, cb, _, _, _}:
      open(f, k, a, b, ca, cb)

# The types stay
# --------------

# the term x, with b put in for a, has the type T
def Keeps(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -T: Bk.Term, -a: Bk.Term, -b: Bk.Term, -k: Nat, -x: Bk.Term) -> Type:
  @+y: Bk.Term -> @+e: {Ev.Term.subst(y, Con{a, Nil{}}, k) == x : Bk.Term} -> TD.TypedD<ds, G, Ev.Term.subst(y, Con{b, Nil{}}, k), T>

def pick(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -T: Bk.Term, -t: Bk.Term, -r: Bk.Term, -a: Bk.Term, -b: Bk.Term, -k: Nat, o: Open<t, r, a, b, k>, lf: {t == a : Bk.Term} -> TD.TypedD<ds, G, b, T>, nf: Form(t, r, a, b, k) -> TD.TypedD<ds, G, r, T>) -> TD.TypedD<ds, G, r, T>:
  match o:
    case Open.leaf{et, er}:
      %Equal.sym(Bk.Term, r, b, er) : TD.TypedD<ds, G, _, T>
      lf(et)
    case Open.form{h}:
      nf(h)

# the converting terms, and back
def conv_to(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, w: Flip<ds, a, b, P>, +y: Bk.Term, +k: Nat, +x: Bk.Term, e: {Ev.Term.subst(y, Con{a, Nil{}}, k) == x : Bk.Term}) -> TD.ConvD<ds, x, Ev.Term.subst(y, Con{b, Nil{}}, k)>:
  %e : TD.ConvD<ds, _, Ev.Term.subst(y, Con{b, Nil{}}, k)>
  conv_hole(ds, a, b, P, w, y, k)

def conv_from(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, w: Flip<ds, a, b, P>, +y: Bk.Term, +k: Nat, +x: Bk.Term, e: {Ev.Term.subst(y, Con{a, Nil{}}, k) == x : Bk.Term}) -> TD.ConvD<ds, Ev.Term.subst(y, Con{b, Nil{}}, k), x>:
  TD.ConvD.sym(ds, x, Ev.Term.subst(y, Con{b, Nil{}}, k), conv_to(ds, a, b, P, w, y, k, x, e))

def at_ann(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +x: Bk.Term, +T: Bk.Term, kT: Keeps(ds, G, Th.Term.T1(), a, b, k, T), kx: Keeps(ds, G, T, a, b, k, x), h: Form(Bk.Term.Ann{x, T}, R, a, b, k)) -> TD.TypedD<ds, G, R, T>:
  (+y0, h0) = h
  (+y1, h1) = h0
  (+e0, g0) = h1
  (+e1, g1) = g0
  %Equal.sym(Bk.Term, R, Bk.Term.Ann{Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, k)}, g1) : TD.TypedD<ds, G, _, T>
  TD.TypedD.conv{Ev.Term.subst(y1, Con{b, Nil{}}, k), TD.TypedD.ann{Ev.Term.subst(y0, Con{b, Nil{}}, k), kT(y1, e1), TD.TypedD.conv{T, kx(y0, e0), TD.FitsD.conv{conv_to(ds, a, b, P, w, y1, k, T, e1)}}, {==}}, TD.FitsD.conv{conv_from(ds, a, b, P, w, y1, k, T, e1)}}

def at_lett(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +q: Bk.Quan, +v: Bk.Term, +V: Bk.Term, +g: Bk.Term, +T: Bk.Term, kv: Keeps(ds, G, V, a, b, k, v), pd: TD.TypedD.data(ds, G, q, V), kg: Keeps(ds, G, T, a, b, k, Ev.Term.inst(g, v)), h: Form(Bk.Term.Let{q, v, g}, R, a, b, k)) -> TD.TypedD<ds, G, R, T>:
  (+y0, h0) = h
  (+y1, h1) = h0
  (+e0, g0) = h1
  (+e1, g1) = g0
  %Equal.sym(Bk.Term, R, Bk.Term.Let{q, Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, 1n+k)}, g1) : TD.TypedD<ds, G, _, T>
  TD.TypedD.lett{q, Ev.Term.subst(y0, Con{b, Nil{}}, k), V, Ev.Term.subst(y1, Con{b, Nil{}}, 1n+k), kv(y0, e0), pd, (%MS.inst_subst(y1, y0, Con{b, Nil{}}, k) : TD.TypedD<ds, G, _, T>;
    kg(Ev.Term.inst(y1, y0), (%Equal.sym(Bk.Term, Ev.Term.subst(Ev.Term.inst(y1, y0), Con{a, Nil{}}, k), Ev.Term.inst(Ev.Term.subst(y1, Con{a, Nil{}}, 1n+k), Ev.Term.subst(y0, Con{a, Nil{}}, k)), MS.inst_subst(y1, y0, Con{a, Nil{}}, k)) : {_ == Ev.Term.inst(g, v) : Bk.Term};
      %Equal.sym(Bk.Term, Ev.Term.subst(y1, Con{a, Nil{}}, 1n+k), g, e1) : {Ev.Term.inst(_, Ev.Term.subst(y0, Con{a, Nil{}}, k)) == Ev.Term.inst(g, v) : Bk.Term};
      %Equal.sym(Bk.Term, Ev.Term.subst(y0, Con{a, Nil{}}, k), v, e0) : {Ev.Term.inst(g, _) == Ev.Term.inst(g, v) : Bk.Term}; {==}))), {==}}

def at_typ(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +q: Bk.Term, kq: Keeps(ds, G, Bk.Term.Enu{Th.Names.quans()}, a, b, k, q), h: Form(Bk.Term.Typ{q}, R, a, b, k)) -> TD.TypedD<ds, G, R, Th.Term.T1()>:
  (+y0, h0) = h
  (+e0, g0) = h0
  %Equal.sym(Bk.Term, R, Bk.Term.Typ{Ev.Term.subst(y0, Con{b, Nil{}}, k)}, g0) : TD.TypedD<ds, G, _, Th.Term.T1()>
  TD.TypedD.typ{Ev.Term.subst(y0, Con{b, Nil{}}, k), kq(y0, e0), {==}, {==}}

def at_min(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +x: Bk.Term, +y: Bk.Term, kx: Keeps(ds, G, Bk.Term.Enu{Th.Names.quans()}, a, b, k, x), ky: Keeps(ds, G, Bk.Term.Enu{Th.Names.quans()}, a, b, k, y), h: Form(Bk.Term.Min{x, y}, R, a, b, k)) -> TD.TypedD<ds, G, R, Bk.Term.Enu{Th.Names.quans()}>:
  (+y0, h0) = h
  (+y1, h1) = h0
  (+e0, g0) = h1
  (+e1, g1) = g0
  %Equal.sym(Bk.Term, R, Bk.Term.Min{Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, k)}, g1) : TD.TypedD<ds, G, _, Bk.Term.Enu{Th.Names.quans()}>
  TD.TypedD.min{Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, k), kx(y0, e0), ky(y1, e1), {==}, {==}}

def at_all(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, kA: Keeps(ds, G, Th.Term.kindof(q, Th.Term.T1()), a, b, k, A), kB: Keeps(ds, Con{A, G}, Th.Term.T1(), a, b, 1n+k, B), h: Form(Bk.Term.All{q, A, B}, R, a, b, k)) -> TD.TypedD<ds, G, R, Th.Term.T1()>:
  (+y0, h0) = h
  (+y1, h1) = h0
  (+e0, g0) = h1
  (+e1, g1) = g0
  %Equal.sym(Bk.Term, R, Bk.Term.All{q, Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, 1n+k)}, g1) : TD.TypedD<ds, G, _, Th.Term.T1()>
  TD.TypedD.all{q, Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, 1n+k), kA(y0, e0), TO.typed_ctx_conv(ds, G, A, Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, 1n+k), Th.Term.T1(), kB(y1, e1), conv_to(ds, a, b, P, w, y0, k, A, e0)), {==}, {==}}

def at_sig(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, +g: Bk.Term, kA: Keeps(ds, G, Th.Term.kindof(q, Bk.Term.Typ{g}), a, b, k, A), kB: Keeps(ds, Con{A, G}, Bk.Term.Typ{Th.Term.up(g)}, a, b, 1n+k, B), h: Form(Bk.Term.Sig{q, A, B}, R, a, b, k)) -> TD.TypedD<ds, G, R, Bk.Term.Typ{g}>:
  (+y0, h0) = h
  (+y1, h1) = h0
  (+e0, g0) = h1
  (+e1, g1) = g0
  %Equal.sym(Bk.Term, R, Bk.Term.Sig{q, Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, 1n+k)}, g1) : TD.TypedD<ds, G, _, Bk.Term.Typ{g}>
  TD.TypedD.sig{q, Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, 1n+k), g, kA(y0, e0), TO.typed_ctx_conv(ds, G, A, Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, 1n+k), Bk.Term.Typ{Th.Term.up(g)}, kB(y1, e1), conv_to(ds, a, b, P, w, y0, k, A, e0)), {==}, {==}}

def at_lam(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +q: Bk.Quan, +p: Bk.Quan, +A: Bk.Term, +B: Bk.Term, +g: Bk.Term, el: {Ev.Quan.lives_as(p, q) == True{} : Bool}, pd: TD.TypedD.data(ds, G, q, A), kg: Keeps(ds, Con{A, G}, B, a, b, 1n+k, g), h: Form(Bk.Term.Lam{q, g}, R, a, b, k)) -> TD.TypedD<ds, G, R, Bk.Term.All{p, A, B}>:
  (+y0, h0) = h
  (+e0, g0) = h0
  %Equal.sym(Bk.Term, R, Bk.Term.Lam{q, Ev.Term.subst(y0, Con{b, Nil{}}, 1n+k)}, g0) : TD.TypedD<ds, G, _, Bk.Term.All{p, A, B}>
  TD.TypedD.lam{q, p, A, B, Ev.Term.subst(y0, Con{b, Nil{}}, 1n+k), el, pd, kg(y0, e0), {==}, {==}}

def at_app(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +q: Bk.Quan, +g: Bk.Term, +x: Bk.Term, +A: Bk.Term, +B: Bk.Term, kg: Keeps(ds, G, Bk.Term.All{q, A, B}, a, b, k, g), kx: Keeps(ds, G, A, a, b, k, x), h: Form(Bk.Term.App{q, g, x}, R, a, b, k)) -> TD.TypedD<ds, G, R, Ev.Term.inst(B, x)>:
  (+y0, h0) = h
  (+y1, h1) = h0
  (+e0, g0) = h1
  (+e1, g1) = g0
  %Equal.sym(Bk.Term, R, Bk.Term.App{q, Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, k)}, g1) : TD.TypedD<ds, G, _, Ev.Term.inst(B, x)>
  TD.TypedD.conv{Ev.Term.inst(B, Ev.Term.subst(y1, Con{b, Nil{}}, k)), TD.TypedD.app{q, Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, k), A, B, kg(y0, e0), kx(y1, e1), {==}, {==}}, TD.FitsD.conv{RT.conv_inst(ds, B, Ev.Term.subst(y1, Con{b, Nil{}}, k), x, conv_from(ds, a, b, P, w, y1, k, x, e1))}}

def at_tup(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +q: Bk.Quan, +x: Bk.Term, +y: Bk.Term, +A: Bk.Term, +B: Bk.Term, kx: Keeps(ds, G, A, a, b, k, x), ky: Keeps(ds, G, Ev.Term.inst(B, x), a, b, k, y), h: Form(Bk.Term.Tup{q, x, y}, R, a, b, k)) -> TD.TypedD<ds, G, R, Bk.Term.Sig{q, A, B}>:
  (+y0, h0) = h
  (+y1, h1) = h0
  (+e0, g0) = h1
  (+e1, g1) = g0
  %Equal.sym(Bk.Term, R, Bk.Term.Tup{q, Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, k)}, g1) : TD.TypedD<ds, G, _, Bk.Term.Sig{q, A, B}>
  TD.TypedD.tup{q, Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, k), A, B, kx(y0, e0), TD.TypedD.conv{Ev.Term.inst(B, x), ky(y1, e1), TD.FitsD.conv{RT.conv_inst(ds, B, x, Ev.Term.subst(y0, Con{b, Nil{}}, k), conv_to(ds, a, b, P, w, y0, k, x, e0))}}, {==}, {==}}

def at_prj(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +h1: Bk.Term, +A: Bk.Term, +B: Bk.Term, +Q: Bk.Term, el: {Ev.Quan.live(q) == True{} : Bool}, kh: Keeps(ds, G, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Th.Term.at_pair(r, Q)}}, a, b, k, h1), h: Form(Bk.Term.Prj{h1}, R, a, b, k)) -> TD.TypedD<ds, G, R, Bk.Term.All{q, Bk.Term.Sig{r, A, B}, Q}>:
  (+y0, h0) = h
  (+e0, g0) = h0
  %Equal.sym(Bk.Term, R, Bk.Term.Prj{Ev.Term.subst(y0, Con{b, Nil{}}, k)}, g0) : TD.TypedD<ds, G, _, Bk.Term.All{q, Bk.Term.Sig{r, A, B}, Q}>
  TD.TypedD.prj{q, r, Ev.Term.subst(y0, Con{b, Nil{}}, k), A, B, Q, el, kh(y0, e0), {==}, {==}}

def at_mat(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +q: Bk.Quan, +j: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, +h1: Bk.Term, +m: Bk.Term, +Q: Bk.Term, el: {Ev.Quan.live(q) == True{} : Bool}, ek: {Th.Names.has(ks, j) == True{} : Bool}, kh: Keeps(ds, G, Ev.Term.inst(Q, Bk.Term.Lab{j}), a, b, k, h1), km: Keeps(ds, G, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, j)}, Q}, a, b, k, m), h: Form(Bk.Term.Mat{j, h1, m}, R, a, b, k)) -> TD.TypedD<ds, G, R, Bk.Term.All{q, Bk.Term.Enu{ks}, Q}>:
  (+y0, h0) = h
  (+y1, h1) = h0
  (+e0, g0) = h1
  (+e1, g1) = g0
  %Equal.sym(Bk.Term, R, Bk.Term.Mat{j, Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, k)}, g1) : TD.TypedD<ds, G, _, Bk.Term.All{q, Bk.Term.Enu{ks}, Q}>
  TD.TypedD.mat{q, j, ks, Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, k), Q, el, ek, kh(y0, e0), km(y1, e1), {==}, {==}}

def at_eql(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +x: Bk.Term, +y: Bk.Term, +A: Bk.Term, kA: Keeps(ds, G, Th.Term.T1(), a, b, k, A), kx: Keeps(ds, G, A, a, b, k, x), ky: Keeps(ds, G, A, a, b, k, y), h: Form(Bk.Term.Eql{x, y, A}, R, a, b, k)) -> TD.TypedD<ds, G, R, Th.Term.T2()>:
  (+y0, h0) = h
  (+y1, h1) = h0
  (+y2, h2) = h1
  (+e0, g0) = h2
  (+e1, g1) = g0
  (+e2, g2) = g1
  %Equal.sym(Bk.Term, R, Bk.Term.Eql{Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, k), Ev.Term.subst(y2, Con{b, Nil{}}, k)}, g2) : TD.TypedD<ds, G, _, Th.Term.T2()>
  +c = {conv_to(ds, a, b, P, w, y2, k, A, e2) : TD.ConvD<ds, A, Ev.Term.subst(y2, Con{b, Nil{}}, k)>}
  TD.TypedD.eql{Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, k), Ev.Term.subst(y2, Con{b, Nil{}}, k), kA(y2, e2), TD.TypedD.conv{A, kx(y0, e0), TD.FitsD.conv{c}}, TD.TypedD.conv{A, ky(y1, e1), TD.FitsD.conv{c}}, {==}, {==}}

def conv_inst2(+ds: List<&2, Bk.Def>, +f: Bk.Term, +g: Bk.Term, +u: Bk.Term, +v: Bk.Term, c: TD.ConvD<ds, f, g>) -> TD.ConvD<ds, Ev.Term.inst(Ev.Term.inst(f, u), v), Ev.Term.inst(Ev.Term.inst(g, u), v)>:
  TD.ConvD.subst(ds, Ev.Term.inst(f, u), Ev.Term.inst(g, u), TD.ConvD.subst(ds, f, g, c, Con{u, Nil{}}, 0n), Con{v, Nil{}}, 0n)

def cast_step(+ds: List<&2, Bk.Def>, +y0: Bk.Term, +y1: Bk.Term, +y: Bk.Term, +k: Nat, +a: Bk.Term, +b: Bk.Term, +p: MP.Step<ds, a, b>) -> MP.Step<ds, Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{a, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{a, Nil{}}, k))), y), Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{b, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{b, Nil{}}, k))), y)>:
  RT.step_inst(ds, Ev.Term.inst(Ev.Term.subst(y1, Con{a, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{a, Nil{}}, k))), Ev.Term.inst(Ev.Term.subst(y1, Con{b, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{b, Nil{}}, k))), y, y, RT.step_inst(ds, Ev.Term.subst(y1, Con{a, Nil{}}, 2n+k), Ev.Term.subst(y1, Con{b, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{a, Nil{}}, k)), Th.Term.up(Ev.Term.subst(y0, Con{b, Nil{}}, k)), step_hole(ds, y1, 2n+k, a, b, p), RT.step_up(ds, Ev.Term.subst(y0, Con{a, Nil{}}, k), Ev.Term.subst(y0, Con{b, Nil{}}, k), step_hole(ds, y0, k, a, b, p))), RT.step_refl(ds, y))

def cast_run(+ds: List<&2, Bk.Def>, +y0: Bk.Term, +y1: Bk.Term, +y: Bk.Term, +k: Nat, -a: Bk.Term, -b: Bk.Term, r: MF.Run<ds, a, b>, +a1: Bk.Term, +ea: {a == a1 : Bk.Term}) -> MF.Run<ds, Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{a1, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{a1, Nil{}}, k))), y), Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{b, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{b, Nil{}}, k))), y)>:
  match r:
    case MF.Run.refl{e}:
      %e : MF.Run<ds, Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{a1, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{a1, Nil{}}, k))), y), Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{_, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{_, Nil{}}, k))), y)>
      %Equal.sym(Bk.Term, a, a1, ea) : MF.Run<ds, Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{a1, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{a1, Nil{}}, k))), y), Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{_, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{_, Nil{}}, k))), y)>
      MF.Run.refl{{==}}
    case MF.Run.step{+m, +p, rest}:
      MF.Run.step{Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{m, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{m, Nil{}}, k))), y), cast_step(ds, y0, y1, y, k, a1, m, (%ea : MP.Step<ds, _, m>; p)), cast_run(ds, y0, y1, y, k, m, b, rest, m, {==})}

def cast_conv(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, w: Flip<ds, a, b, P>, +y0: Bk.Term, +y1: Bk.Term, +y: Bk.Term, +k: Nat) -> TD.ConvD<ds, Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{b, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{b, Nil{}}, k))), y), Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{a, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{a, Nil{}}, k))), y)>:
  match w:
    case Flip{_, _, TD.ConvD{+m, pa, pb}, _, _}:
      TD.ConvD{Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{m, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{m, Nil{}}, k))), y), cast_run(ds, y0, y1, y, k, b, m, pb, b, {==}), cast_run(ds, y0, y1, y, k, a, m, pa, a, {==})}

def at_rwt(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +e: Bk.Term, +Q: Bk.Term, +g: Bk.Term, +x: Bk.Term, +y: Bk.Term, +A: Bk.Term, +T: Bk.Term, ke: Keeps(ds, G, Bk.Term.Eql{x, y, A}, a, b, k, e), kQ: Keeps(ds, Con{Bk.Term.Eql{Th.Term.up(x), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}}, Th.Term.T1(), a, b, 2n+k, Q), pt: TD.FitsD<ds, Ev.Term.inst(Ev.Term.inst(Q, Th.Term.up(e)), y), T>, kg: Keeps(ds, G, Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), x), a, b, k, g), h: Form(Bk.Term.Rwt{e, Q, g}, R, a, b, k)) -> TD.TypedD<ds, G, R, T>:
  (+y0, h0) = h
  (+y1, h1) = h0
  (+y2, h2) = h1
  (+e0, g0) = h2
  (+e1, g1) = g0
  (+e2, g2) = g1
  %Equal.sym(Bk.Term, R, Bk.Term.Rwt{Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, 2n+k), Ev.Term.subst(y2, Con{b, Nil{}}, k)}, g2) : TD.TypedD<ds, G, _, T>
  TD.TypedD.rwt{Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, 2n+k), Ev.Term.subst(y2, Con{b, Nil{}}, k), x, y, A, ke(y0, e0), kQ(y1, e1), TD.FitsD.trans{Ev.Term.inst(Ev.Term.inst(Q, Th.Term.up(e)), y), TD.FitsD.conv{(%e0 : TD.ConvD<ds, Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{b, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{b, Nil{}}, k))), y), Ev.Term.inst(Ev.Term.inst(Q, Th.Term.up(_)), y)>; %e1 : TD.ConvD<ds, Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{b, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{b, Nil{}}, k))), y), Ev.Term.inst(Ev.Term.inst(_, Th.Term.up(Ev.Term.subst(y0, Con{a, Nil{}}, k))), y)>; cast_conv(ds, a, b, P, w, y0, y1, y, k))}, pt},
    TD.TypedD.conv{Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), x), kg(y2, e2), TD.FitsD.conv{conv_inst2(ds, Q, Ev.Term.subst(y1, Con{b, Nil{}}, 2n+k), Bk.Term.Rfl{}, x, conv_to(ds, a, b, P, w, y1, 2n+k, Q, e1))}}, {==}}

# (Lean: subject reduction, with a flip in place of a step)
def keeps(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +P: Bk.Term, +w: Flip<ds, a, b, P>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, +p: TD.TypedD<ds, G, t, T>, +T1: Bk.Term, +t1: {T == T1 : Bk.Term}, +f: Bk.Term, +k: Nat, +ef: {Ev.Term.subst(f, Con{a, Nil{}}, k) == t : Bk.Term}) -> TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), T1>:
  match p:
    case TD.TypedD.var{+i, +A, +eg, +et, +eT}:
      pick(ds, G, T1, t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k, (%ef : Open<_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>; opened(ds, f, k, a, b, P, w)), (e => flip.type(ds, G, a, b, P, w, T1, (%e : TD.TypedD<ds, G, _, T1>; %t1 : TD.TypedD<ds, G, t, _>; p))),
        (fh => (%t1 : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, T, Ev.Term.shift(A, 1n+i, 0n), eT) : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, Ev.Term.subst(f, Con{b, Nil{}}, k), Bk.Term.Var{i}, (%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)) : TD.TypedD<ds, G, _, Ev.Term.shift(A, 1n+i, 0n)>; TD.TypedD.var{i, A, eg, {==}, {==}})))
    case TD.TypedD.ref{+j, +n, +D, +v, +o, +eg, +ec, +et, +eT}:
      pick(ds, G, T1, t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k, (%ef : Open<_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>; opened(ds, f, k, a, b, P, w)), (e => flip.type(ds, G, a, b, P, w, T1, (%e : TD.TypedD<ds, G, _, T1>; %t1 : TD.TypedD<ds, G, t, _>; p))),
        (fh => (%t1 : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, T, D, eT) : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, Ev.Term.subst(f, Con{b, Nil{}}, k), Bk.Term.Ref{j}, (%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)) : TD.TypedD<ds, G, _, D>; TD.TypedD.ref{j, n, D, v, o, eg, ec, {==}, {==}})))
    case TD.TypedD.ann{+x, +pT, +px, +et}:
      pick(ds, G, T1, t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k, (%ef : Open<_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>; opened(ds, f, k, a, b, P, w)), (e => flip.type(ds, G, a, b, P, w, T1, (%e : TD.TypedD<ds, G, _, T1>; %t1 : TD.TypedD<ds, G, t, _>; p))),
        (fh => (at_ann(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), x, T1, (yy => e => keeps(ds, a, b, P, w, G, T, Th.Term.T1(), pT, Th.Term.T1(), {==}, yy, k, Equal.trans(Bk.Term, Ev.Term.subst(yy, Con{a, Nil{}}, k), T1, T, e, Equal.sym(Bk.Term, T, T1, t1)))), (yy => e => keeps(ds, a, b, P, w, G, x, T, px, T1, t1, yy, k, e)), (%t1 : Form(Bk.Term.Ann{x, _}, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); %et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)))))
    case TD.TypedD.lett{+q, +v, +V, +g, +pv, +pd, +pf, +et}:
      pick(ds, G, T1, t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k, (%ef : Open<_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>; opened(ds, f, k, a, b, P, w)), (e => flip.type(ds, G, a, b, P, w, T1, (%e : TD.TypedD<ds, G, _, T1>; %t1 : TD.TypedD<ds, G, t, _>; p))),
        (fh => (at_lett(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), q, v, V, g, T1, (yy => e => keeps(ds, a, b, P, w, G, v, V, pv, V, {==}, yy, k, e)), pd, (yy => e => keeps(ds, a, b, P, w, G, Ev.Term.inst(g, v), T, pf, T1, t1, yy, k, e)), (%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)))))
    case TD.TypedD.typ{+q, +pq, +et, +eT}:
      pick(ds, G, T1, t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k, (%ef : Open<_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>; opened(ds, f, k, a, b, P, w)), (e => flip.type(ds, G, a, b, P, w, T1, (%e : TD.TypedD<ds, G, _, T1>; %t1 : TD.TypedD<ds, G, t, _>; p))),
        (fh => (%t1 : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, T, Th.Term.T1(), eT) : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; at_typ(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), q, (yy => e => keeps(ds, a, b, P, w, G, q, Bk.Term.Enu{Th.Names.quans()}, pq, Bk.Term.Enu{Th.Names.quans()}, {==}, yy, k, e)), (%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)))))
    case TD.TypedD.min{+x, +y, +px, +py, +et, +eT}:
      pick(ds, G, T1, t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k, (%ef : Open<_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>; opened(ds, f, k, a, b, P, w)), (e => flip.type(ds, G, a, b, P, w, T1, (%e : TD.TypedD<ds, G, _, T1>; %t1 : TD.TypedD<ds, G, t, _>; p))),
        (fh => (%t1 : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, T, Bk.Term.Enu{Th.Names.quans()}, eT) : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; at_min(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), x, y, (yy => e => keeps(ds, a, b, P, w, G, x, Bk.Term.Enu{Th.Names.quans()}, px, Bk.Term.Enu{Th.Names.quans()}, {==}, yy, k, e)), (yy => e => keeps(ds, a, b, P, w, G, y, Bk.Term.Enu{Th.Names.quans()}, py, Bk.Term.Enu{Th.Names.quans()}, {==}, yy, k, e)), (%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)))))
    case TD.TypedD.all{+q, +A, +B, +pA, +pB, +et, +eT}:
      pick(ds, G, T1, t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k, (%ef : Open<_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>; opened(ds, f, k, a, b, P, w)), (e => flip.type(ds, G, a, b, P, w, T1, (%e : TD.TypedD<ds, G, _, T1>; %t1 : TD.TypedD<ds, G, t, _>; p))),
        (fh => (%t1 : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, T, Th.Term.T1(), eT) : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; at_all(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), q, A, B, (yy => e => keeps(ds, a, b, P, w, G, A, Th.Term.kindof(q, Th.Term.T1()), pA, Th.Term.kindof(q, Th.Term.T1()), {==}, yy, k, e)), (yy => e => keeps(ds, a, b, P, w, Con{A, G}, B, Th.Term.T1(), pB, Th.Term.T1(), {==}, yy, 1n+k, e)), (%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)))))
    case TD.TypedD.lam{+q, +r, +A, +B, +g, +el, +pd, +pf, +et, +eT}:
      pick(ds, G, T1, t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k, (%ef : Open<_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>; opened(ds, f, k, a, b, P, w)), (e => flip.type(ds, G, a, b, P, w, T1, (%e : TD.TypedD<ds, G, _, T1>; %t1 : TD.TypedD<ds, G, t, _>; p))),
        (fh => (%t1 : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, T, Bk.Term.All{r, A, B}, eT) : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; at_lam(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), q, r, A, B, g, el, pd, (yy => e => keeps(ds, a, b, P, w, Con{A, G}, g, B, pf, B, {==}, yy, 1n+k, e)), (%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)))))
    case TD.TypedD.app{+q, +g, +x, +A, +B, +pg, +px, +et, +eT}:
      pick(ds, G, T1, t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k, (%ef : Open<_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>; opened(ds, f, k, a, b, P, w)), (e => flip.type(ds, G, a, b, P, w, T1, (%e : TD.TypedD<ds, G, _, T1>; %t1 : TD.TypedD<ds, G, t, _>; p))),
        (fh => (%t1 : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, T, Ev.Term.inst(B, x), eT) : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; at_app(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), q, g, x, A, B, (yy => e => keeps(ds, a, b, P, w, G, g, Bk.Term.All{q, A, B}, pg, Bk.Term.All{q, A, B}, {==}, yy, k, e)), (yy => e => keeps(ds, a, b, P, w, G, x, A, px, A, {==}, yy, k, e)), (%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)))))
    case TD.TypedD.sig{+q, +A, +B, +g, +pA, +pB, +et, +eT}:
      pick(ds, G, T1, t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k, (%ef : Open<_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>; opened(ds, f, k, a, b, P, w)), (e => flip.type(ds, G, a, b, P, w, T1, (%e : TD.TypedD<ds, G, _, T1>; %t1 : TD.TypedD<ds, G, t, _>; p))),
        (fh => (%t1 : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, T, Bk.Term.Typ{g}, eT) : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; at_sig(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), q, A, B, g, (yy => e => keeps(ds, a, b, P, w, G, A, Th.Term.kindof(q, Bk.Term.Typ{g}), pA, Th.Term.kindof(q, Bk.Term.Typ{g}), {==}, yy, k, e)), (yy => e => keeps(ds, a, b, P, w, Con{A, G}, B, Bk.Term.Typ{Th.Term.up(g)}, pB, Bk.Term.Typ{Th.Term.up(g)}, {==}, yy, 1n+k, e)), (%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)))))
    case TD.TypedD.tup{+q, +x, +y, +A, +B, +px, +py, +et, +eT}:
      pick(ds, G, T1, t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k, (%ef : Open<_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>; opened(ds, f, k, a, b, P, w)), (e => flip.type(ds, G, a, b, P, w, T1, (%e : TD.TypedD<ds, G, _, T1>; %t1 : TD.TypedD<ds, G, t, _>; p))),
        (fh => (%t1 : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, T, Bk.Term.Sig{q, A, B}, eT) : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; at_tup(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), q, x, y, A, B, (yy => e => keeps(ds, a, b, P, w, G, x, A, px, A, {==}, yy, k, e)), (yy => e => keeps(ds, a, b, P, w, G, y, Ev.Term.inst(B, x), py, Ev.Term.inst(B, x), {==}, yy, k, e)), (%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)))))
    case TD.TypedD.prj{+q, +r, +h, +A, +B, +Q, +el, +ph, +et, +eT}:
      pick(ds, G, T1, t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k, (%ef : Open<_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>; opened(ds, f, k, a, b, P, w)), (e => flip.type(ds, G, a, b, P, w, T1, (%e : TD.TypedD<ds, G, _, T1>; %t1 : TD.TypedD<ds, G, t, _>; p))),
        (fh => (%t1 : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, T, Bk.Term.All{q, Bk.Term.Sig{r, A, B}, Q}, eT) : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; at_prj(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), q, r, h, A, B, Q, el, (yy => e => keeps(ds, a, b, P, w, G, h, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Th.Term.at_pair(r, Q)}}, ph, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Th.Term.at_pair(r, Q)}}, {==}, yy, k, e)), (%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)))))
    case TD.TypedD.enu{+ks, +et, +eT}:
      pick(ds, G, T1, t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k, (%ef : Open<_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>; opened(ds, f, k, a, b, P, w)), (e => flip.type(ds, G, a, b, P, w, T1, (%e : TD.TypedD<ds, G, _, T1>; %t1 : TD.TypedD<ds, G, t, _>; p))),
        (fh => (%t1 : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, T, Th.Term.T2(), eT) : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, Ev.Term.subst(f, Con{b, Nil{}}, k), Bk.Term.Enu{ks}, (%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)) : TD.TypedD<ds, G, _, Th.Term.T2()>; TD.TypedD.enu{ks, {==}, {==}})))
    case TD.TypedD.lab{+j, +ks, +ek, +et, +eT}:
      pick(ds, G, T1, t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k, (%ef : Open<_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>; opened(ds, f, k, a, b, P, w)), (e => flip.type(ds, G, a, b, P, w, T1, (%e : TD.TypedD<ds, G, _, T1>; %t1 : TD.TypedD<ds, G, t, _>; p))),
        (fh => (%t1 : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, T, Bk.Term.Enu{ks}, eT) : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, Ev.Term.subst(f, Con{b, Nil{}}, k), Bk.Term.Lab{j}, (%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)) : TD.TypedD<ds, G, _, Bk.Term.Enu{ks}>; TD.TypedD.lab{j, ks, ek, {==}, {==}})))
    case TD.TypedD.mat{+q, +j, +ks, +h, +m, +Q, +el, +ek, +ph, +pm, +et, +eT}:
      pick(ds, G, T1, t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k, (%ef : Open<_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>; opened(ds, f, k, a, b, P, w)), (e => flip.type(ds, G, a, b, P, w, T1, (%e : TD.TypedD<ds, G, _, T1>; %t1 : TD.TypedD<ds, G, t, _>; p))),
        (fh => (%t1 : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, T, Bk.Term.All{q, Bk.Term.Enu{ks}, Q}, eT) : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; at_mat(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), q, j, ks, h, m, Q, el, ek, (yy => e => keeps(ds, a, b, P, w, G, h, Ev.Term.inst(Q, Bk.Term.Lab{j}), ph, Ev.Term.inst(Q, Bk.Term.Lab{j}), {==}, yy, k, e)), (yy => e => keeps(ds, a, b, P, w, G, m, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, j)}, Q}, pm, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, j)}, Q}, {==}, yy, k, e)), (%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)))))
    case TD.TypedD.efq{+q, +Q, +el, +et, +eT}:
      pick(ds, G, T1, t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k, (%ef : Open<_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>; opened(ds, f, k, a, b, P, w)), (e => flip.type(ds, G, a, b, P, w, T1, (%e : TD.TypedD<ds, G, _, T1>; %t1 : TD.TypedD<ds, G, t, _>; p))),
        (fh => (%t1 : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, T, Bk.Term.All{q, Bk.Term.Enu{Nil{}}, Q}, eT) : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, Ev.Term.subst(f, Con{b, Nil{}}, k), Bk.Term.Efq{}, (%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)) : TD.TypedD<ds, G, _, Bk.Term.All{q, Bk.Term.Enu{Nil{}}, Q}>; TD.TypedD.efq{q, Q, el, {==}, {==}})))
    case TD.TypedD.eql{+x, +y, +A, +pA, +px, +py, +et, +eT}:
      pick(ds, G, T1, t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k, (%ef : Open<_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>; opened(ds, f, k, a, b, P, w)), (e => flip.type(ds, G, a, b, P, w, T1, (%e : TD.TypedD<ds, G, _, T1>; %t1 : TD.TypedD<ds, G, t, _>; p))),
        (fh => (%t1 : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, T, Th.Term.T2(), eT) : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; at_eql(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), x, y, A, (yy => e => keeps(ds, a, b, P, w, G, A, Th.Term.T1(), pA, Th.Term.T1(), {==}, yy, k, e)), (yy => e => keeps(ds, a, b, P, w, G, x, A, px, A, {==}, yy, k, e)), (yy => e => keeps(ds, a, b, P, w, G, y, A, py, A, {==}, yy, k, e)), (%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)))))
    case TD.TypedD.rfl{+x, +y, +A, +c, +et, +eT}:
      pick(ds, G, T1, t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k, (%ef : Open<_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>; opened(ds, f, k, a, b, P, w)), (e => flip.type(ds, G, a, b, P, w, T1, (%e : TD.TypedD<ds, G, _, T1>; %t1 : TD.TypedD<ds, G, t, _>; p))),
        (fh => (%t1 : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, T, Bk.Term.Eql{x, y, A}, eT) : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, Ev.Term.subst(f, Con{b, Nil{}}, k), Bk.Term.Rfl{}, (%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)) : TD.TypedD<ds, G, _, Bk.Term.Eql{x, y, A}>; TD.TypedD.rfl{x, y, A, c, {==}, {==}})))
    case TD.TypedD.rwt{+e0, +Q, +g, +x, +y, +A, +pe, +pQ, +pt, +pg, +et}:
      pick(ds, G, T1, t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k, (%ef : Open<_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>; opened(ds, f, k, a, b, P, w)), (e => flip.type(ds, G, a, b, P, w, T1, (%e : TD.TypedD<ds, G, _, T1>; %t1 : TD.TypedD<ds, G, t, _>; p))),
        (fh => (at_rwt(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), e0, Q, g, x, y, A, T1, (yy => e => keeps(ds, a, b, P, w, G, e0, Bk.Term.Eql{x, y, A}, pe, Bk.Term.Eql{x, y, A}, {==}, yy, k, e)), (yy => e => keeps(ds, a, b, P, w, Con{Bk.Term.Eql{Th.Term.up(x), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}}, Q, Th.Term.T1(), pQ, Th.Term.T1(), {==}, yy, 2n+k, e)), (%t1 : TD.FitsD<ds, Ev.Term.inst(Ev.Term.inst(Q, Th.Term.up(e0)), y), _>; pt), (yy => e => keeps(ds, a, b, P, w, G, g, Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), x), pg, Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), x), {==}, yy, k, e)), (%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)))))
    case TD.TypedD.conv{+U, +q, +c}:
      TD.TypedD.conv{U, keeps(ds, a, b, P, w, G, t, U, q, U, {==}, f, k, ef), (%t1 : TD.FitsD<ds, U, _>; c)}
