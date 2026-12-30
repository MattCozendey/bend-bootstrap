import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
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
    case Bk.Term.Var{+_}: 0n
    case Bk.Term.Ref{+_}: 1n
    case Bk.Term.Ann{+_, +_}: 2n
    case Bk.Term.Let{+_, +_, +_}: 3n
    case Bk.Term.Typ{+_}: 4n
    case Bk.Term.Min{+_, +_}: 5n
    case Bk.Term.All{+_, +_, +_}: 6n
    case Bk.Term.Lam{+_, +_}: 7n
    case Bk.Term.App{+_, +_, +_}: 8n
    case Bk.Term.Sig{+_, +_, +_}: 9n
    case Bk.Term.Tup{+_, +_, +_}: 10n
    case Bk.Term.Prj{+_}: 11n
    case Bk.Term.Enu{+_}: 12n
    case Bk.Term.Lab{+_}: 13n
    case Bk.Term.Mat{+_, +_, +_}: 14n
    case Bk.Term.Efq{}: 15n
    case Bk.Term.Eql{+_, +_, +_}: 16n
    case Bk.Term.Rfl{}: 17n
    case Bk.Term.Rwt{+_, +_, +_}: 18n

def apart(-G: Type, -t: Bk.Term, -X: Bk.Term, -Y: Bk.Term, ex: {t == X : Bk.Term}, ey: {t == Y : Bk.Term}, h: {Nat.is_eq(kind(X), kind(Y)) == False{} : Bool}, r: {Nat.is_eq(kind(Y), kind(Y)) == True{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Nat.is_eq(kind(Y), kind(Y)), True{}, (%Equal.trans(Bk.Term, X, t, Y, Equal.sym(Bk.Term, t, X, ex), ey) : {False{} == Nat.is_eq(kind(_), kind(Y)) : Bool}; Equal.sym(Bool, Nat.is_eq(kind(X), kind(Y)), False{}, h)), r))

def def_type(m: Maybe<Bk.Def>, d: Bk.Term) -> Bk.Term:
  match m:
    case Some{Bk.Def{_, T, _, _}}: T
    case None{}: d

def same_def(-m: Maybe<Bk.Def>, +D: Bk.Term, -E: Bk.Term, -n: List<&2, Word(8n)>, -n2: List<&2, Word(8n)>, -v: Bk.Term, -v2: Bk.Term, -o: Bool, -o2: Bool, eg: {m == Some{Bk.Def{n, D, v, o}} : Maybe<Bk.Def>}, eh: {m == Some{Bk.Def{n2, E, v2, o2}} : Maybe<Bk.Def>}) -> {D == E : Bk.Term}:
  (%eh : {D == def_type(_, D) : Bk.Term}; %Equal.sym(Maybe<Bk.Def>, m, Some{Bk.Def{n, D, v, o}}, eg) : {D == def_type(_, D) : Bk.Term}; {==})

def ref_fits.of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +D: Bk.Term, +v: Bk.Term, +o: Bool, -T1: Bk.Term, +eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, D, v, o}} : Maybe<Bk.Def>}, x: RG.GenRef<ds, k, T1>) -> TD.FitsD<ds, D, T1>:
  match x:
    case RG.GenRef{+wn, +wD, +wv, +wo, +weg, fit}: (%Equal.sym(Bk.Term, D, wD, same_def(Ev.Book.get(ds, k), D, wD, n, wn, v, wv, o, wo, eg, weg)) : TD.FitsD<ds, _, T1>; fit)

def ref_fits(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, T>, +T1: Bk.Term, +t1: {T == T1 : Bk.Term}, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +D: Bk.Term, +v: Bk.Term, +o: Bool, +eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, D, v, o}} : Maybe<Bk.Def>}, +ek: {t == Bk.Term.Ref{k} : Bk.Term}) -> TD.FitsD<ds, D, T1>:
  ref_fits.of(ds, k, n, D, v, o, T1, eg, RG.head(ds, G, Bk.Term.Ref{k}, T, (%ek : TD.TypedD<ds, G, _, T>; p), T1, X => g => (%t1 : TD.FitsD<ds, X, _>; g)))

def inst_fits(+ds: List<&2, Bk.Def>, -T: Bk.Term, -B: Bk.Term, +x: Bk.Term, +q: Bk.Quan, -D: Bk.Term, -A: Bk.Term, +C: Bk.Term, fit: TD.FitsD<ds, Ev.Term.inst(C, x), T>, f: RF.AllFits<ds, q, D, B, q, A, C>) -> TD.FitsD<ds, Ev.Term.inst(B, x), T>:
  match f:
    case RF.AllFits{_, _, pB}: TD.FitsD.trans{Ev.Term.inst(C, x), TD.FitsD.subst(ds, B, C, pB, Con{x, Nil{}}, 0n), fit}

def app_fits(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -T: Bk.Term, +q: Bk.Quan, -g: Bk.Term, +x: Bk.Term, +D: Bk.Term, +B: Bk.Term, y: RG.Typed<ds, G, Bk.Term.App{q, g, x}, T>, r: @+A: Bk.Term -> @+C: Bk.Term -> TD.TypedD<ds, G, g, Bk.Term.All{q, A, C}> -> TD.FitsD<ds, Bk.Term.All{q, D, B}, Bk.Term.All{q, A, C}>) -> TD.FitsD<ds, Ev.Term.inst(B, x), T>:
  match y:
    case RG.Typed{+U, RG.GenApp{+A, +C, pg, _, eU}, fit}: inst_fits(ds, T, B, x, q, D, A, C, (%eU : TD.FitsD<ds, _, T>; fit), RF.fits_all(ds, q, D, B, q, A, C, r(A, C, pg)))

def least_fits(+ds: List<&2, Bk.Def>, -f: Bk.Term, -P: Bk.Term, l: Least<ds, f, P>, -G: List<&2, Bk.Term>, +T: Bk.Term, +p: TD.TypedD<ds, G, f, T>) -> TD.FitsD<ds, P, T>:
  match l:
    case Least.ref{+k, +n, +D, +v, +o, +eg, +ef, eP}: (%Equal.sym(Bk.Term, P, D, eP) : TD.FitsD<ds, _, T>; ref_fits(ds, G, f, T, p, T, {==}, k, n, D, v, o, eg, ef))
    case Least.app{+q, +g, +x, +D, +B, lg, +ef, eP}: (%Equal.sym(Bk.Term, P, Ev.Term.inst(B, x), eP) : TD.FitsD<ds, _, T>; app_fits(ds, G, T, q, g, x, D, B, RG.gen(ds, G, Bk.Term.App{q, g, x}, T, (%ef : TD.TypedD<ds, G, _, T>; p), T, {==}), (A => C => pg => least_fits(ds, g, Bk.Term.All{q, D, B}, lg, G, Bk.Term.All{q, A, C}, pg))))

# A term with the closed term put in
# ----------------------------------

type Flip<-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -P: Bk.Term> is Data:
  Flip{ca: {Th.Term.is_closed(a, 0n) == True{} : Bool}, cb: {Th.Term.is_closed(b, 0n) == True{} : Bool}, c: TD.ConvD<ds, a, b>, l: Least<ds, a, P>, pb: TD.TypedD<ds, Nil{}, b, P>}

def flip.type(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -a: Bk.Term, +b: Bk.Term, +P: Bk.Term, w: Flip<ds, a, b, P>, +T: Bk.Term, p: TD.TypedD<ds, G, a, T>) -> TD.TypedD<ds, G, b, T>:
  match w:
    case Flip{_, _, _, l, pb}: TO.typed_fits(ds, G, b, P, T, TO.typed_closed(ds, G, b, P, pb), least_fits(ds, a, P, l, G, T, p))

def step_hole(+ds: List<&2, Bk.Def>, +y: Bk.Term, +k: Nat, +a: Bk.Term, +b: Bk.Term, +p: MP.Step<ds, a, b>) -> MP.Step<ds, Ev.Term.subst(y, Con{a, Nil{}}, k), Ev.Term.subst(y, Con{b, Nil{}}, k)>:
  MP.Step.of(ds, Ev.Term.subst(y, Con{a, Nil{}}, k), Ev.Term.subst(y, Con{b, Nil{}}, k), MP.par_subst(ds, y, y, P.refl(ds, y), Con{a, Nil{}}, Con{b, Nil{}}, MP.Steps.one(ds, a, b, MP.Step.par(ds, a, b, p)), k))

def run_hole(+ds: List<&2, Bk.Def>, +y: Bk.Term, +k: Nat, -a: Bk.Term, -b: Bk.Term, r: MF.Run<ds, a, b>, +a1: Bk.Term, +ea: {a == a1 : Bk.Term}) -> MF.Run<ds, Ev.Term.subst(y, Con{a1, Nil{}}, k), Ev.Term.subst(y, Con{b, Nil{}}, k)>:
  match r:
    case MF.Run.refl{e}: (%e : MF.Run<ds, Ev.Term.subst(y, Con{a1, Nil{}}, k), Ev.Term.subst(y, Con{_, Nil{}}, k)>; %Equal.sym(Bk.Term, a, a1, ea) : MF.Run<ds, Ev.Term.subst(y, Con{a1, Nil{}}, k), Ev.Term.subst(y, Con{_, Nil{}}, k)>; MF.Run.refl{{==}})
    case MF.Run.step{+m, +p, rest}: MF.Run.step{Ev.Term.subst(y, Con{m, Nil{}}, k), step_hole(ds, y, k, a1, m, (%ea : MP.Step<ds, _, m>; p)), run_hole(ds, y, k, m, b, rest, m, {==})}

def conv_hole(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, w: Flip<ds, a, b, P>, +y: Bk.Term, +k: Nat) -> TD.ConvD<ds, Ev.Term.subst(y, Con{a, Nil{}}, k), Ev.Term.subst(y, Con{b, Nil{}}, k)>:
  match w:
    case Flip{_, _, TD.ConvD{+m, pa, pb}, _, _}: TD.ConvD{Ev.Term.subst(y, Con{m, Nil{}}, k), run_hole(ds, y, k, a, m, pa, a, {==}), run_hole(ds, y, k, b, m, pb, b, {==})}

def Form1(z0: Bk.Term, r: Bk.Term, +a: Bk.Term, +b: Bk.Term, +k0: Nat, mk: Bk.Term -> Bk.Term) -> Data:
  Sigma<&2, &2, Bk.Term, y0 => K.P2({Ev.Term.subst(y0, Con{a, Nil{}}, k0) == z0 : Bk.Term}, {r == mk(Ev.Term.subst(y0, Con{b, Nil{}}, k0)) : Bk.Term})>

def Form2(z0: Bk.Term, z1: Bk.Term, r: Bk.Term, +a: Bk.Term, +b: Bk.Term, +k0: Nat, +k1: Nat, mk: Bk.Term -> Bk.Term -> Bk.Term) -> Data:
  Sigma<&2, &2, Bk.Term, y0 => Sigma<&2, &2, Bk.Term, y1 => K.P2({Ev.Term.subst(y0, Con{a, Nil{}}, k0) == z0 : Bk.Term}, K.P2({Ev.Term.subst(y1, Con{a, Nil{}}, k1) == z1 : Bk.Term}, {r == mk(Ev.Term.subst(y0, Con{b, Nil{}}, k0), Ev.Term.subst(y1, Con{b, Nil{}}, k1)) : Bk.Term}))>>

def Form3(z0: Bk.Term, z1: Bk.Term, z2: Bk.Term, r: Bk.Term, +a: Bk.Term, +b: Bk.Term, +k0: Nat, +k1: Nat, +k2: Nat, mk: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term) -> Data:
  Sigma<&2, &2, Bk.Term, y0 => Sigma<&2, &2, Bk.Term, y1 => Sigma<&2, &2, Bk.Term, y2 => K.P2({Ev.Term.subst(y0, Con{a, Nil{}}, k0) == z0 : Bk.Term}, K.P2({Ev.Term.subst(y1, Con{a, Nil{}}, k1) == z1 : Bk.Term}, K.P2({Ev.Term.subst(y2, Con{a, Nil{}}, k2) == z2 : Bk.Term}, {r == mk(Ev.Term.subst(y0, Con{b, Nil{}}, k0), Ev.Term.subst(y1, Con{b, Nil{}}, k1), Ev.Term.subst(y2, Con{b, Nil{}}, k2)) : Bk.Term})))>>>

# what t, a term with a put in, is by its form, and that r is it with b put in instead
def Form(t: Bk.Term, r: Bk.Term, +a: Bk.Term, +b: Bk.Term, +k: Nat) -> Data:
  match t:
    case Bk.Term.Var{+z0}: {r == Bk.Term.Var{z0} : Bk.Term}
    case Bk.Term.Ref{+z0}: {r == Bk.Term.Ref{z0} : Bk.Term}
    case Bk.Term.Ann{+z0, +z1}: Form2(z0, z1, r, a, b, k, k, u => v => Bk.Term.Ann{u, v})
    case Bk.Term.Let{+z0, +z1, +z2}: Form2(z1, z2, r, a, b, k, 1n+k, u => v => Bk.Term.Let{z0, u, v})
    case Bk.Term.Typ{+z0}: Form1(z0, r, a, b, k, u => Bk.Term.Typ{u})
    case Bk.Term.Min{+z0, +z1}: Form2(z0, z1, r, a, b, k, k, u => v => Bk.Term.Min{u, v})
    case Bk.Term.All{+z0, +z1, +z2}: Form2(z1, z2, r, a, b, k, 1n+k, u => v => Bk.Term.All{z0, u, v})
    case Bk.Term.Lam{+z0, +z1}: Form1(z1, r, a, b, 1n+k, u => Bk.Term.Lam{z0, u})
    case Bk.Term.App{+z0, +z1, +z2}: Form2(z1, z2, r, a, b, k, k, u => v => Bk.Term.App{z0, u, v})
    case Bk.Term.Sig{+z0, +z1, +z2}: Form2(z1, z2, r, a, b, k, 1n+k, u => v => Bk.Term.Sig{z0, u, v})
    case Bk.Term.Tup{+z0, +z1, +z2}: Form2(z1, z2, r, a, b, k, k, u => v => Bk.Term.Tup{z0, u, v})
    case Bk.Term.Prj{+z0}: Form1(z0, r, a, b, k, u => Bk.Term.Prj{u})
    case Bk.Term.Enu{+z0}: {r == Bk.Term.Enu{z0} : Bk.Term}
    case Bk.Term.Lab{+z0}: {r == Bk.Term.Lab{z0} : Bk.Term}
    case Bk.Term.Mat{+z0, +z1, +z2}: Form2(z1, z2, r, a, b, k, k, u => v => Bk.Term.Mat{z0, u, v})
    case Bk.Term.Efq{}: {r == Bk.Term.Efq{} : Bk.Term}
    case Bk.Term.Eql{+z0, +z1, +z2}: Form3(z0, z1, z2, r, a, b, k, k, k, u => v => w => Bk.Term.Eql{u, v, w})
    case Bk.Term.Rfl{}: {r == Bk.Term.Rfl{} : Bk.Term}
    case Bk.Term.Rwt{+z0, +z1, +z2}: Form3(z0, z1, z2, r, a, b, k, 2n+k, k, u => v => w => Bk.Term.Rwt{u, v, w})

type Open<-t: Bk.Term, -r: Bk.Term, -a: Bk.Term, -b: Bk.Term, -k: Nat> is Data:
  Open.leaf{et: {t == a : Bk.Term}, er: {r == b : Bk.Term}}
  Open.form{h: Form(t, r, a, b, k)}

def hole.is(+x: Bk.Term, +k: Nat, c: {Th.Term.is_closed(x, 0n) == True{} : Bool}) -> {Ev.Term.subst(Bk.Term.Var{k}, Con{x, Nil{}}, k) == x : Bk.Term}:
  (%MS.lift_self(x, Nil{}, k) : {_ == x : Bk.Term}; Equal.sym(Bk.Term, x, Ev.Term.shift(x, k, 0n), MS.closed_up(x, k, 0n, c)))

def open.var(+i: Nat, +k: Nat, w: MS.Tri<i, k>, +a: Bk.Term, +b: Bk.Term, ca: {Th.Term.is_closed(a, 0n) == True{} : Bool}, cb: {Th.Term.is_closed(b, 0n) == True{} : Bool}) -> Open<Ev.Term.subst(Bk.Term.Var{i}, Con{a, Nil{}}, k), Ev.Term.subst(Bk.Term.Var{i}, Con{b, Nil{}}, k), a, b, k>:
  match w:
    case MS.Tri.lt{+h}: Open.form{(%MS_S.lift_lt(Con{b, Nil{}}, k, i, h) : Form(Ev.Term.subst(Bk.Term.Var{i}, Con{a, Nil{}}, k), _, a, b, k); %MS_S.lift_lt(Con{a, Nil{}}, k, i, h) : Form(_, Bk.Term.Var{i}, a, b, k); {==})}
    case MS.Tri.eq{e}: (%e : Open<Ev.Term.subst(Bk.Term.Var{_}, Con{a, Nil{}}, k), Ev.Term.subst(Bk.Term.Var{_}, Con{b, Nil{}}, k), a, b, k>; Open.leaf{hole.is(a, k, ca), hole.is(b, k, cb)})
    case MS.Tri.gt{+j, e, +h}: (%e : Open<Ev.Term.subst(Bk.Term.Var{_}, Con{a, Nil{}}, k), Ev.Term.subst(Bk.Term.Var{_}, Con{b, Nil{}}, k), a, b, k>; Open.form{(%MS_S.lift_gt(b, k, j, h) : Form(Ev.Term.subst(Bk.Term.Var{1n+j}, Con{a, Nil{}}, k), _, a, b, k); %MS_S.lift_gt(a, k, j, h) : Form(_, Bk.Term.Var{j}, a, b, k); {==})})

def open(+f: Bk.Term, +k: Nat, +a: Bk.Term, +b: Bk.Term, ca: {Th.Term.is_closed(a, 0n) == True{} : Bool}, cb: {Th.Term.is_closed(b, 0n) == True{} : Bool}) -> Open<Ev.Term.subst(f, Con{a, Nil{}}, k), Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>:
  match f:
    case Bk.Term.Var{+i}: open.var(i, k, MS.Tri.of(i, k), a, b, ca, cb)
    case Bk.Term.Ref{+_}: Open.form{{==}}
    case Bk.Term.Ann{+z0, +z1}: Open.form{(z0, (z1, ({==}, ({==}, {==}))))}
    case Bk.Term.Let{+_, +z1, +z2}: Open.form{(z1, (z2, ({==}, ({==}, {==}))))}
    case Bk.Term.Typ{+z0}: Open.form{(z0, ({==}, {==}))}
    case Bk.Term.Min{+z0, +z1}: Open.form{(z0, (z1, ({==}, ({==}, {==}))))}
    case Bk.Term.All{+_, +z1, +z2}: Open.form{(z1, (z2, ({==}, ({==}, {==}))))}
    case Bk.Term.Lam{+_, +z1}: Open.form{(z1, ({==}, {==}))}
    case Bk.Term.App{+_, +z1, +z2}: Open.form{(z1, (z2, ({==}, ({==}, {==}))))}
    case Bk.Term.Sig{+_, +z1, +z2}: Open.form{(z1, (z2, ({==}, ({==}, {==}))))}
    case Bk.Term.Tup{+_, +z1, +z2}: Open.form{(z1, (z2, ({==}, ({==}, {==}))))}
    case Bk.Term.Prj{+z0}: Open.form{(z0, ({==}, {==}))}
    case Bk.Term.Enu{+_}: Open.form{{==}}
    case Bk.Term.Lab{+_}: Open.form{{==}}
    case Bk.Term.Mat{+_, +z1, +z2}: Open.form{(z1, (z2, ({==}, ({==}, {==}))))}
    case Bk.Term.Efq{}: Open.form{{==}}
    case Bk.Term.Eql{+z0, +z1, +z2}: Open.form{(z0, (z1, (z2, ({==}, ({==}, ({==}, {==}))))))}
    case Bk.Term.Rfl{}: Open.form{{==}}
    case Bk.Term.Rwt{+z0, +z1, +z2}: Open.form{(z0, (z1, (z2, ({==}, ({==}, ({==}, {==}))))))}

def opened(-ds: List<&2, Bk.Def>, +f: Bk.Term, +k: Nat, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, w: Flip<ds, a, b, P>) -> Open<Ev.Term.subst(f, Con{a, Nil{}}, k), Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>:
  match w:
    case Flip{ca, cb, _, _, _}: open(f, k, a, b, ca, cb)

# The types stay
# --------------

# the term x, with b put in for a, has the type T
def Keeps(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -T: Bk.Term, -a: Bk.Term, -b: Bk.Term, -k: Nat, -x: Bk.Term) -> Type:
  @+y: Bk.Term -> @+e: {Ev.Term.subst(y, Con{a, Nil{}}, k) == x : Bk.Term} -> TD.TypedD<ds, G, Ev.Term.subst(y, Con{b, Nil{}}, k), T>

def pick(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -T: Bk.Term, -t: Bk.Term, -r: Bk.Term, -a: Bk.Term, -b: Bk.Term, -k: Nat, o: Open<t, r, a, b, k>, lf: {t == a : Bk.Term} -> TD.TypedD<ds, G, b, T>, nf: Form(t, r, a, b, k) -> TD.TypedD<ds, G, r, T>) -> TD.TypedD<ds, G, r, T>:
  match o:
    case Open.leaf{et, er}: (%Equal.sym(Bk.Term, r, b, er) : TD.TypedD<ds, G, _, T>; lf(et))
    case Open.form{h}: nf(h)

# the converting terms, and back
def conv_to(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, w: Flip<ds, a, b, P>, +y: Bk.Term, +k: Nat, +x: Bk.Term, e: {Ev.Term.subst(y, Con{a, Nil{}}, k) == x : Bk.Term}) -> TD.ConvD<ds, x, Ev.Term.subst(y, Con{b, Nil{}}, k)>:
  (%e : TD.ConvD<ds, _, Ev.Term.subst(y, Con{b, Nil{}}, k)>; conv_hole(ds, a, b, P, w, y, k))

def conv_from(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, w: Flip<ds, a, b, P>, +y: Bk.Term, +k: Nat, +x: Bk.Term, e: {Ev.Term.subst(y, Con{a, Nil{}}, k) == x : Bk.Term}) -> TD.ConvD<ds, Ev.Term.subst(y, Con{b, Nil{}}, k), x>:
  TD.ConvD.sym(ds, x, Ev.Term.subst(y, Con{b, Nil{}}, k), conv_to(ds, a, b, P, w, y, k, x, e))

def un1(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -T: Bk.Term, -R: Bk.Term, -z0: Bk.Term, +a: Bk.Term, +b: Bk.Term, +k0: Nat, -mk: Bk.Term -> Bk.Term, h: Form1(z0, R, a, b, k0, mk), f: @+y0: Bk.Term -> @+e0: {Ev.Term.subst(y0, Con{a, Nil{}}, k0) == z0 : Bk.Term} -> TD.TypedD<ds, G, mk(Ev.Term.subst(y0, Con{b, Nil{}}, k0)), T>) -> TD.TypedD<ds, G, R, T>:
  (+y0, h0) = h; (+e0, g0) = h0
  (%Equal.sym(Bk.Term, R, mk(Ev.Term.subst(y0, Con{b, Nil{}}, k0)), g0) : TD.TypedD<ds, G, _, T>; f(y0, e0))

def un2(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -T: Bk.Term, -R: Bk.Term, -z0: Bk.Term, -z1: Bk.Term, +a: Bk.Term, +b: Bk.Term, +k0: Nat, +k1: Nat, -mk: Bk.Term -> Bk.Term -> Bk.Term, h: Form2(z0, z1, R, a, b, k0, k1, mk), f: @+y0: Bk.Term -> @+y1: Bk.Term -> @+e0: {Ev.Term.subst(y0, Con{a, Nil{}}, k0) == z0 : Bk.Term} -> @+e1: {Ev.Term.subst(y1, Con{a, Nil{}}, k1) == z1 : Bk.Term} -> TD.TypedD<ds, G, mk(Ev.Term.subst(y0, Con{b, Nil{}}, k0), Ev.Term.subst(y1, Con{b, Nil{}}, k1)), T>) -> TD.TypedD<ds, G, R, T>:
  (+y0, h0) = h; (+y1, h1) = h0; (+e0, g0) = h1; (+e1, g1) = g0
  (%Equal.sym(Bk.Term, R, mk(Ev.Term.subst(y0, Con{b, Nil{}}, k0), Ev.Term.subst(y1, Con{b, Nil{}}, k1)), g1) : TD.TypedD<ds, G, _, T>; f(y0, y1, e0, e1))

def un3(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -T: Bk.Term, -R: Bk.Term, -z0: Bk.Term, -z1: Bk.Term, -z2: Bk.Term, +a: Bk.Term, +b: Bk.Term, +k0: Nat, +k1: Nat, +k2: Nat, -mk: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term, h: Form3(z0, z1, z2, R, a, b, k0, k1, k2, mk), f: @+y0: Bk.Term -> @+y1: Bk.Term -> @+y2: Bk.Term -> @+e0: {Ev.Term.subst(y0, Con{a, Nil{}}, k0) == z0 : Bk.Term} -> @+e1: {Ev.Term.subst(y1, Con{a, Nil{}}, k1) == z1 : Bk.Term} -> @+e2: {Ev.Term.subst(y2, Con{a, Nil{}}, k2) == z2 : Bk.Term} -> TD.TypedD<ds, G, mk(Ev.Term.subst(y0, Con{b, Nil{}}, k0), Ev.Term.subst(y1, Con{b, Nil{}}, k1), Ev.Term.subst(y2, Con{b, Nil{}}, k2)), T>) -> TD.TypedD<ds, G, R, T>:
  (+y0, h0) = h; (+y1, h1) = h0; (+y2, h2) = h1; (+e0, g0) = h2; (+e1, g1) = g0; (+e2, g2) = g1
  (%Equal.sym(Bk.Term, R, mk(Ev.Term.subst(y0, Con{b, Nil{}}, k0), Ev.Term.subst(y1, Con{b, Nil{}}, k1), Ev.Term.subst(y2, Con{b, Nil{}}, k2)), g2) : TD.TypedD<ds, G, _, T>; f(y0, y1, y2, e0, e1, e2))

def at_ann(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +x: Bk.Term, +T: Bk.Term, kT: Keeps(ds, G, Th.Term.T1(), a, b, k, T), kx: Keeps(ds, G, T, a, b, k, x), h: Form(Bk.Term.Ann{x, T}, R, a, b, k)) -> TD.TypedD<ds, G, R, T>:
  un2(ds, G, T, R, x, T, a, b, k, k, u => v => Bk.Term.Ann{u, v}, h, y0 => y1 => e0 => e1 =>
    TD.TypedD.conv{Ev.Term.subst(y1, Con{b, Nil{}}, k), TD.TypedD.ann{Ev.Term.subst(y0, Con{b, Nil{}}, k), kT(y1, e1), TD.TypedD.conv{T, kx(y0, e0), TD.FitsD.conv{conv_to(ds, a, b, P, w, y1, k, T, e1)}}, {==}}, TD.FitsD.conv{conv_from(ds, a, b, P, w, y1, k, T, e1)}})

def at_lett(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +q: Bk.Quan, +v: Bk.Term, +V: Bk.Term, +g: Bk.Term, +T: Bk.Term, kv: Keeps(ds, G, V, a, b, k, v), pd: TD.TypedD.data(ds, G, q, V), kg: Keeps(ds, G, T, a, b, k, Ev.Term.inst(g, v)), h: Form(Bk.Term.Let{q, v, g}, R, a, b, k)) -> TD.TypedD<ds, G, R, T>:
  un2(ds, G, T, R, v, g, a, b, k, 1n+k, u => v0 => Bk.Term.Let{q, u, v0}, h, y0 => y1 => e0 => e1 =>
    TD.TypedD.lett{q, Ev.Term.subst(y0, Con{b, Nil{}}, k), V, Ev.Term.subst(y1, Con{b, Nil{}}, 1n+k), kv(y0, e0), pd, (%MS.inst_subst(y1, y0, Con{b, Nil{}}, k) : TD.TypedD<ds, G, _, T>;
      kg(Ev.Term.inst(y1, y0), (%Equal.sym(Bk.Term, Ev.Term.subst(Ev.Term.inst(y1, y0), Con{a, Nil{}}, k), Ev.Term.inst(Ev.Term.subst(y1, Con{a, Nil{}}, 1n+k), Ev.Term.subst(y0, Con{a, Nil{}}, k)), MS.inst_subst(y1, y0, Con{a, Nil{}}, k)) : {_ == Ev.Term.inst(g, v) : Bk.Term};
        %Equal.sym(Bk.Term, Ev.Term.subst(y1, Con{a, Nil{}}, 1n+k), g, e1) : {Ev.Term.inst(_, Ev.Term.subst(y0, Con{a, Nil{}}, k)) == Ev.Term.inst(g, v) : Bk.Term};
        %Equal.sym(Bk.Term, Ev.Term.subst(y0, Con{a, Nil{}}, k), v, e0) : {Ev.Term.inst(g, _) == Ev.Term.inst(g, v) : Bk.Term}; {==}))), {==}})

def at_typ(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +q: Bk.Term, kq: Keeps(ds, G, Bk.Term.Enu{Th.Names.quans()}, a, b, k, q), h: Form(Bk.Term.Typ{q}, R, a, b, k)) -> TD.TypedD<ds, G, R, Th.Term.T1()>:
  un1(ds, G, Th.Term.T1(), R, q, a, b, k, u => Bk.Term.Typ{u}, h, y0 => e0 => TD.TypedD.typ{Ev.Term.subst(y0, Con{b, Nil{}}, k), kq(y0, e0), {==}, {==}})

def at_min(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +x: Bk.Term, +y: Bk.Term, kx: Keeps(ds, G, Bk.Term.Enu{Th.Names.quans()}, a, b, k, x), ky: Keeps(ds, G, Bk.Term.Enu{Th.Names.quans()}, a, b, k, y), h: Form(Bk.Term.Min{x, y}, R, a, b, k)) -> TD.TypedD<ds, G, R, Bk.Term.Enu{Th.Names.quans()}>:
  un2(ds, G, Bk.Term.Enu{Th.Names.quans()}, R, x, y, a, b, k, k, u => v => Bk.Term.Min{u, v}, h, y0 => y1 => e0 => e1 => TD.TypedD.min{Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, k), kx(y0, e0), ky(y1, e1), {==}, {==}})

def at_all(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, kA: Keeps(ds, G, Th.Term.kindof(q, Th.Term.T1()), a, b, k, A), kB: Keeps(ds, Con{A, G}, Th.Term.T1(), a, b, 1n+k, B), h: Form(Bk.Term.All{q, A, B}, R, a, b, k)) -> TD.TypedD<ds, G, R, Th.Term.T1()>:
  un2(ds, G, Th.Term.T1(), R, A, B, a, b, k, 1n+k, u => v => Bk.Term.All{q, u, v}, h, y0 => y1 => e0 => e1 =>
    TD.TypedD.all{q, Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, 1n+k), kA(y0, e0), TO.typed_ctx_conv(ds, G, A, Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, 1n+k), Th.Term.T1(), kB(y1, e1), conv_to(ds, a, b, P, w, y0, k, A, e0)), {==}, {==}})

def at_sig(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, +g: Bk.Term, kA: Keeps(ds, G, Th.Term.kindof(q, Bk.Term.Typ{g}), a, b, k, A), kB: Keeps(ds, Con{A, G}, Bk.Term.Typ{Th.Term.up(g)}, a, b, 1n+k, B), h: Form(Bk.Term.Sig{q, A, B}, R, a, b, k)) -> TD.TypedD<ds, G, R, Bk.Term.Typ{g}>:
  un2(ds, G, Bk.Term.Typ{g}, R, A, B, a, b, k, 1n+k, u => v => Bk.Term.Sig{q, u, v}, h, y0 => y1 => e0 => e1 =>
    TD.TypedD.sig{q, Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, 1n+k), g, kA(y0, e0), TO.typed_ctx_conv(ds, G, A, Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, 1n+k), Bk.Term.Typ{Th.Term.up(g)}, kB(y1, e1), conv_to(ds, a, b, P, w, y0, k, A, e0)), {==}, {==}})

def at_lam(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +q: Bk.Quan, +p: Bk.Quan, +A: Bk.Term, +B: Bk.Term, +g: Bk.Term, el: {Ev.Quan.lives_as(p, q) == True{} : Bool}, pd: TD.TypedD.data(ds, G, q, A), kg: Keeps(ds, Con{A, G}, B, a, b, 1n+k, g), h: Form(Bk.Term.Lam{q, g}, R, a, b, k)) -> TD.TypedD<ds, G, R, Bk.Term.All{p, A, B}>:
  un1(ds, G, Bk.Term.All{p, A, B}, R, g, a, b, 1n+k, u => Bk.Term.Lam{q, u}, h, y0 => e0 => TD.TypedD.lam{q, p, A, B, Ev.Term.subst(y0, Con{b, Nil{}}, 1n+k), el, pd, kg(y0, e0), {==}, {==}})

def at_app(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +q: Bk.Quan, +g: Bk.Term, +x: Bk.Term, +A: Bk.Term, +B: Bk.Term, kg: Keeps(ds, G, Bk.Term.All{q, A, B}, a, b, k, g), kx: Keeps(ds, G, A, a, b, k, x), h: Form(Bk.Term.App{q, g, x}, R, a, b, k)) -> TD.TypedD<ds, G, R, Ev.Term.inst(B, x)>:
  un2(ds, G, Ev.Term.inst(B, x), R, g, x, a, b, k, k, u => v => Bk.Term.App{q, u, v}, h, y0 => y1 => e0 => e1 =>
    TD.TypedD.conv{Ev.Term.inst(B, Ev.Term.subst(y1, Con{b, Nil{}}, k)), TD.TypedD.app{q, Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, k), A, B, kg(y0, e0), kx(y1, e1), {==}, {==}}, TD.FitsD.conv{RT.conv_inst(ds, B, Ev.Term.subst(y1, Con{b, Nil{}}, k), x, conv_from(ds, a, b, P, w, y1, k, x, e1))}})

def at_tup(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +q: Bk.Quan, +x: Bk.Term, +y: Bk.Term, +A: Bk.Term, +B: Bk.Term, kx: Keeps(ds, G, A, a, b, k, x), ky: Keeps(ds, G, Ev.Term.inst(B, x), a, b, k, y), h: Form(Bk.Term.Tup{q, x, y}, R, a, b, k)) -> TD.TypedD<ds, G, R, Bk.Term.Sig{q, A, B}>:
  un2(ds, G, Bk.Term.Sig{q, A, B}, R, x, y, a, b, k, k, u => v => Bk.Term.Tup{q, u, v}, h, y0 => y1 => e0 => e1 =>
    TD.TypedD.tup{q, Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, k), A, B, kx(y0, e0), TD.TypedD.conv{Ev.Term.inst(B, x), ky(y1, e1), TD.FitsD.conv{RT.conv_inst(ds, B, x, Ev.Term.subst(y0, Con{b, Nil{}}, k), conv_to(ds, a, b, P, w, y0, k, x, e0))}}, {==}, {==}})

def at_prj(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +h1: Bk.Term, +A: Bk.Term, +B: Bk.Term, +Q: Bk.Term, el: {Ev.Quan.live(q) == True{} : Bool}, kh: Keeps(ds, G, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Th.Term.at_pair(r, Q)}}, a, b, k, h1), h: Form(Bk.Term.Prj{h1}, R, a, b, k)) -> TD.TypedD<ds, G, R, Bk.Term.All{q, Bk.Term.Sig{r, A, B}, Q}>:
  un1(ds, G, Bk.Term.All{q, Bk.Term.Sig{r, A, B}, Q}, R, h1, a, b, k, u => Bk.Term.Prj{u}, h, y0 => e0 => TD.TypedD.prj{q, r, Ev.Term.subst(y0, Con{b, Nil{}}, k), A, B, Q, el, kh(y0, e0), {==}, {==}})

def at_mat(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +q: Bk.Quan, +j: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, +h1: Bk.Term, +m: Bk.Term, +Q: Bk.Term, el: {Ev.Quan.live(q) == True{} : Bool}, ek: {Th.Names.has(ks, j) == True{} : Bool}, kh: Keeps(ds, G, Ev.Term.inst(Q, Bk.Term.Lab{j}), a, b, k, h1), km: Keeps(ds, G, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, j)}, Q}, a, b, k, m), h: Form(Bk.Term.Mat{j, h1, m}, R, a, b, k)) -> TD.TypedD<ds, G, R, Bk.Term.All{q, Bk.Term.Enu{ks}, Q}>:
  un2(ds, G, Bk.Term.All{q, Bk.Term.Enu{ks}, Q}, R, h1, m, a, b, k, k, u => v => Bk.Term.Mat{j, u, v}, h, y0 => y1 => e0 => e1 =>
    TD.TypedD.mat{q, j, ks, Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, k), Q, el, ek, kh(y0, e0), km(y1, e1), {==}, {==}})

def at_eql(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +x: Bk.Term, +y: Bk.Term, +A: Bk.Term, kA: Keeps(ds, G, Th.Term.T1(), a, b, k, A), kx: Keeps(ds, G, A, a, b, k, x), ky: Keeps(ds, G, A, a, b, k, y), h: Form(Bk.Term.Eql{x, y, A}, R, a, b, k)) -> TD.TypedD<ds, G, R, Th.Term.T2()>:
  un3(ds, G, Th.Term.T2(), R, x, y, A, a, b, k, k, k, u => v => z => Bk.Term.Eql{u, v, z}, h, y0 => y1 => y2 => e0 => e1 => e2 =>
    (+c = {conv_to(ds, a, b, P, w, y2, k, A, e2) : TD.ConvD<ds, A, Ev.Term.subst(y2, Con{b, Nil{}}, k)>};
    TD.TypedD.eql{Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, k), Ev.Term.subst(y2, Con{b, Nil{}}, k), kA(y2, e2), TD.TypedD.conv{A, kx(y0, e0), TD.FitsD.conv{c}}, TD.TypedD.conv{A, ky(y1, e1), TD.FitsD.conv{c}}, {==}, {==}}))

def conv_inst2(+ds: List<&2, Bk.Def>, +f: Bk.Term, +g: Bk.Term, +u: Bk.Term, +v: Bk.Term, c: TD.ConvD<ds, f, g>) -> TD.ConvD<ds, Ev.Term.inst(Ev.Term.inst(f, u), v), Ev.Term.inst(Ev.Term.inst(g, u), v)>:
  TD.ConvD.subst(ds, Ev.Term.inst(f, u), Ev.Term.inst(g, u), TD.ConvD.subst(ds, f, g, c, Con{u, Nil{}}, 0n), Con{v, Nil{}}, 0n)

def cast_step(+ds: List<&2, Bk.Def>, +y0: Bk.Term, +y1: Bk.Term, +y: Bk.Term, +k: Nat, +a: Bk.Term, +b: Bk.Term, +p: MP.Step<ds, a, b>) -> MP.Step<ds, Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{a, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{a, Nil{}}, k))), y), Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{b, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{b, Nil{}}, k))), y)>:
  RT.step_inst(ds, Ev.Term.inst(Ev.Term.subst(y1, Con{a, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{a, Nil{}}, k))), Ev.Term.inst(Ev.Term.subst(y1, Con{b, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{b, Nil{}}, k))), y, y, RT.step_inst(ds, Ev.Term.subst(y1, Con{a, Nil{}}, 2n+k), Ev.Term.subst(y1, Con{b, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{a, Nil{}}, k)), Th.Term.up(Ev.Term.subst(y0, Con{b, Nil{}}, k)), step_hole(ds, y1, 2n+k, a, b, p), RT.step_up(ds, Ev.Term.subst(y0, Con{a, Nil{}}, k), Ev.Term.subst(y0, Con{b, Nil{}}, k), step_hole(ds, y0, k, a, b, p))), RT.step_refl(ds, y))

def cast_run(+ds: List<&2, Bk.Def>, +y0: Bk.Term, +y1: Bk.Term, +y: Bk.Term, +k: Nat, -a: Bk.Term, -b: Bk.Term, r: MF.Run<ds, a, b>, +a1: Bk.Term, +ea: {a == a1 : Bk.Term}) -> MF.Run<ds, Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{a1, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{a1, Nil{}}, k))), y), Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{b, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{b, Nil{}}, k))), y)>:
  match r:
    case MF.Run.refl{e}: (%e : MF.Run<ds, Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{a1, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{a1, Nil{}}, k))), y), Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{_, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{_, Nil{}}, k))), y)>; %Equal.sym(Bk.Term, a, a1, ea) : MF.Run<ds, Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{a1, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{a1, Nil{}}, k))), y), Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{_, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{_, Nil{}}, k))), y)>; MF.Run.refl{{==}})
    case MF.Run.step{+m, +p, rest}: MF.Run.step{Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{m, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{m, Nil{}}, k))), y), cast_step(ds, y0, y1, y, k, a1, m, (%ea : MP.Step<ds, _, m>; p)), cast_run(ds, y0, y1, y, k, m, b, rest, m, {==})}

def cast_conv(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, w: Flip<ds, a, b, P>, +y0: Bk.Term, +y1: Bk.Term, +y: Bk.Term, +k: Nat) -> TD.ConvD<ds, Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{b, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{b, Nil{}}, k))), y), Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{a, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{a, Nil{}}, k))), y)>:
  match w:
    case Flip{_, _, TD.ConvD{+m, pa, pb}, _, _}: TD.ConvD{Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{m, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{m, Nil{}}, k))), y), cast_run(ds, y0, y1, y, k, b, m, pb, b, {==}), cast_run(ds, y0, y1, y, k, a, m, pa, a, {==})}

def at_rwt(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +a: Bk.Term, +b: Bk.Term, -P: Bk.Term, +w: Flip<ds, a, b, P>, +k: Nat, -R: Bk.Term, +e: Bk.Term, +Q: Bk.Term, +g: Bk.Term, +x: Bk.Term, +y: Bk.Term, +A: Bk.Term, +T: Bk.Term, ke: Keeps(ds, G, Bk.Term.Eql{x, y, A}, a, b, k, e), kQ: Keeps(ds, Con{Bk.Term.Eql{Th.Term.up(x), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}}, Th.Term.T1(), a, b, 2n+k, Q), pt: TD.FitsD<ds, Ev.Term.inst(Ev.Term.inst(Q, Th.Term.up(e)), y), T>, kg: Keeps(ds, G, Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), x), a, b, k, g), h: Form(Bk.Term.Rwt{e, Q, g}, R, a, b, k)) -> TD.TypedD<ds, G, R, T>:
  un3(ds, G, T, R, e, Q, g, a, b, k, 2n+k, k, u => v => z => Bk.Term.Rwt{u, v, z}, h, y0 => y1 => y2 => e0 => e1 => e2 =>
    TD.TypedD.rwt{Ev.Term.subst(y0, Con{b, Nil{}}, k), Ev.Term.subst(y1, Con{b, Nil{}}, 2n+k), Ev.Term.subst(y2, Con{b, Nil{}}, k), x, y, A, ke(y0, e0), kQ(y1, e1), TD.FitsD.trans{Ev.Term.inst(Ev.Term.inst(Q, Th.Term.up(e)), y), TD.FitsD.conv{(%e0 : TD.ConvD<ds, Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{b, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{b, Nil{}}, k))), y), Ev.Term.inst(Ev.Term.inst(Q, Th.Term.up(_)), y)>; %e1 : TD.ConvD<ds, Ev.Term.inst(Ev.Term.inst(Ev.Term.subst(y1, Con{b, Nil{}}, 2n+k), Th.Term.up(Ev.Term.subst(y0, Con{b, Nil{}}, k))), y), Ev.Term.inst(Ev.Term.inst(_, Th.Term.up(Ev.Term.subst(y0, Con{a, Nil{}}, k))), y)>; cast_conv(ds, a, b, P, w, y0, y1, y, k))}, pt},
      TD.TypedD.conv{Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), x), kg(y2, e2), TD.FitsD.conv{conv_inst2(ds, Q, Ev.Term.subst(y1, Con{b, Nil{}}, 2n+k), Bk.Term.Rfl{}, x, conv_to(ds, a, b, P, w, y1, 2n+k, Q, e1))}}, {==}})

def keeps.pick(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +P: Bk.Term, +w: Flip<ds, a, b, P>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, +p: TD.TypedD<ds, G, t, T>, +T1: Bk.Term, +t1: {T == T1 : Bk.Term}, +f: Bk.Term, +k: Nat, +ef: {Ev.Term.subst(f, Con{a, Nil{}}, k) == t : Bk.Term}, nf: Form(t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k) -> TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), T1>) -> TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), T1>:
  pick(ds, G, T1, t, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k, (%ef : Open<_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k>; opened(ds, f, k, a, b, P, w)), e => flip.type(ds, G, a, b, P, w, T1, (%e : TD.TypedD<ds, G, _, T1>; %t1 : TD.TypedD<ds, G, t, _>; p)), nf)

def keeps.on(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +P: Bk.Term, +w: Flip<ds, a, b, P>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, +p: TD.TypedD<ds, G, t, T>, +T1: Bk.Term, +t1: {T == T1 : Bk.Term}, +f: Bk.Term, +k: Nat, +ef: {Ev.Term.subst(f, Con{a, Nil{}}, k) == t : Bk.Term}, -s: Bk.Term, -U: Bk.Term, +et: {t == s : Bk.Term}, +eT: {T == U : Bk.Term}, nf: Form(s, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k) -> TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), U>) -> TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), T1>:
  keeps.pick(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, fh => (%t1 : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; %Equal.sym(Bk.Term, T, U, eT) : TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), _>; nf((%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh))))

def keeps.leaf(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +P: Bk.Term, +w: Flip<ds, a, b, P>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, +p: TD.TypedD<ds, G, t, T>, +T1: Bk.Term, +t1: {T == T1 : Bk.Term}, +f: Bk.Term, +k: Nat, +ef: {Ev.Term.subst(f, Con{a, Nil{}}, k) == t : Bk.Term}, -s: Bk.Term, -U: Bk.Term, +et: {t == s : Bk.Term}, +eT: {T == U : Bk.Term}, +el: {Form(s, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k) == {Ev.Term.subst(f, Con{b, Nil{}}, k) == s : Bk.Term} : Data}, pf: TD.TypedD<ds, G, s, U>) -> TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), T1>:
  keeps.on(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, s, U, et, eT, fh => (%Equal.sym(Bk.Term, Ev.Term.subst(f, Con{b, Nil{}}, k), s, (%el : _; fh)) : TD.TypedD<ds, G, _, U>; pf))

# (Lean: subject reduction, with a flip in place of a step)
def keeps(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +P: Bk.Term, +w: Flip<ds, a, b, P>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, +p: TD.TypedD<ds, G, t, T>, +T1: Bk.Term, +t1: {T == T1 : Bk.Term}, +f: Bk.Term, +k: Nat, +ef: {Ev.Term.subst(f, Con{a, Nil{}}, k) == t : Bk.Term}) -> TD.TypedD<ds, G, Ev.Term.subst(f, Con{b, Nil{}}, k), T1>:
  match p:
    case TD.TypedD.var{+i, +A, +eg, +et, +eT}: keeps.leaf(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, Bk.Term.Var{i}, Ev.Term.shift(A, 1n+i, 0n), et, eT, {==}, TD.TypedD.var{i, A, eg, {==}, {==}})
    case TD.TypedD.ref{+j, +n, +D, +v, +o, +eg, +ec, +et, +eT}: keeps.leaf(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, Bk.Term.Ref{j}, D, et, eT, {==}, TD.TypedD.ref{j, n, D, v, o, eg, ec, {==}, {==}})
    case TD.TypedD.ann{+x, +pT, +px, +et}: keeps.pick(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, fh => at_ann(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), x, T1, (yy => e => keeps(ds, a, b, P, w, G, T, Th.Term.T1(), pT, Th.Term.T1(), {==}, yy, k, Equal.trans(Bk.Term, Ev.Term.subst(yy, Con{a, Nil{}}, k), T1, T, e, Equal.sym(Bk.Term, T, T1, t1)))), (yy => e => keeps(ds, a, b, P, w, G, x, T, px, T1, t1, yy, k, e)), (%t1 : Form(Bk.Term.Ann{x, _}, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); %et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)))
    case TD.TypedD.lett{+q, +v, +V, +g, +pv, +pd, +pf, +et}: keeps.pick(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, fh => at_lett(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), q, v, V, g, T1, (yy => e => keeps(ds, a, b, P, w, G, v, V, pv, V, {==}, yy, k, e)), pd, (yy => e => keeps(ds, a, b, P, w, G, Ev.Term.inst(g, v), T, pf, T1, t1, yy, k, e)), (%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)))
    case TD.TypedD.typ{+q, +pq, +et, +eT}: keeps.on(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, Bk.Term.Typ{q}, Th.Term.T1(), et, eT, fh => at_typ(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), q, (yy => e => keeps(ds, a, b, P, w, G, q, Bk.Term.Enu{Th.Names.quans()}, pq, Bk.Term.Enu{Th.Names.quans()}, {==}, yy, k, e)), fh))
    case TD.TypedD.min{+x, +y, +px, +py, +et, +eT}: keeps.on(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, Bk.Term.Min{x, y}, Bk.Term.Enu{Th.Names.quans()}, et, eT, fh => at_min(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), x, y, (yy => e => keeps(ds, a, b, P, w, G, x, Bk.Term.Enu{Th.Names.quans()}, px, Bk.Term.Enu{Th.Names.quans()}, {==}, yy, k, e)), (yy => e => keeps(ds, a, b, P, w, G, y, Bk.Term.Enu{Th.Names.quans()}, py, Bk.Term.Enu{Th.Names.quans()}, {==}, yy, k, e)), fh))
    case TD.TypedD.all{+q, +A, +B, +pA, +pB, +et, +eT}: keeps.on(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, Bk.Term.All{q, A, B}, Th.Term.T1(), et, eT, fh => at_all(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), q, A, B, (yy => e => keeps(ds, a, b, P, w, G, A, Th.Term.kindof(q, Th.Term.T1()), pA, Th.Term.kindof(q, Th.Term.T1()), {==}, yy, k, e)), (yy => e => keeps(ds, a, b, P, w, Con{A, G}, B, Th.Term.T1(), pB, Th.Term.T1(), {==}, yy, 1n+k, e)), fh))
    case TD.TypedD.lam{+q, +r, +A, +B, +g, +el, +pd, +pf, +et, +eT}: keeps.on(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, Bk.Term.Lam{q, g}, Bk.Term.All{r, A, B}, et, eT, fh => at_lam(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), q, r, A, B, g, el, pd, (yy => e => keeps(ds, a, b, P, w, Con{A, G}, g, B, pf, B, {==}, yy, 1n+k, e)), fh))
    case TD.TypedD.app{+q, +g, +x, +A, +B, +pg, +px, +et, +eT}: keeps.on(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, Bk.Term.App{q, g, x}, Ev.Term.inst(B, x), et, eT, fh => at_app(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), q, g, x, A, B, (yy => e => keeps(ds, a, b, P, w, G, g, Bk.Term.All{q, A, B}, pg, Bk.Term.All{q, A, B}, {==}, yy, k, e)), (yy => e => keeps(ds, a, b, P, w, G, x, A, px, A, {==}, yy, k, e)), fh))
    case TD.TypedD.sig{+q, +A, +B, +g, +pA, +pB, +et, +eT}: keeps.on(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, Bk.Term.Sig{q, A, B}, Bk.Term.Typ{g}, et, eT, fh => at_sig(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), q, A, B, g, (yy => e => keeps(ds, a, b, P, w, G, A, Th.Term.kindof(q, Bk.Term.Typ{g}), pA, Th.Term.kindof(q, Bk.Term.Typ{g}), {==}, yy, k, e)), (yy => e => keeps(ds, a, b, P, w, Con{A, G}, B, Bk.Term.Typ{Th.Term.up(g)}, pB, Bk.Term.Typ{Th.Term.up(g)}, {==}, yy, 1n+k, e)), fh))
    case TD.TypedD.tup{+q, +x, +y, +A, +B, +px, +py, +et, +eT}: keeps.on(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, Bk.Term.Tup{q, x, y}, Bk.Term.Sig{q, A, B}, et, eT, fh => at_tup(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), q, x, y, A, B, (yy => e => keeps(ds, a, b, P, w, G, x, A, px, A, {==}, yy, k, e)), (yy => e => keeps(ds, a, b, P, w, G, y, Ev.Term.inst(B, x), py, Ev.Term.inst(B, x), {==}, yy, k, e)), fh))
    case TD.TypedD.prj{+q, +r, +h, +A, +B, +Q, +el, +ph, +et, +eT}: keeps.on(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, Bk.Term.Prj{h}, Bk.Term.All{q, Bk.Term.Sig{r, A, B}, Q}, et, eT, fh => at_prj(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), q, r, h, A, B, Q, el, (yy => e => keeps(ds, a, b, P, w, G, h, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Th.Term.at_pair(r, Q)}}, ph, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Th.Term.at_pair(r, Q)}}, {==}, yy, k, e)), fh))
    case TD.TypedD.enu{+ks, +et, +eT}: keeps.leaf(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, Bk.Term.Enu{ks}, Th.Term.T2(), et, eT, {==}, TD.TypedD.enu{ks, {==}, {==}})
    case TD.TypedD.lab{+j, +ks, +ek, +et, +eT}: keeps.leaf(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, Bk.Term.Lab{j}, Bk.Term.Enu{ks}, et, eT, {==}, TD.TypedD.lab{j, ks, ek, {==}, {==}})
    case TD.TypedD.mat{+q, +j, +ks, +h, +m, +Q, +el, +ek, +ph, +pm, +et, +eT}: keeps.on(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, Bk.Term.Mat{j, h, m}, Bk.Term.All{q, Bk.Term.Enu{ks}, Q}, et, eT, fh => at_mat(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), q, j, ks, h, m, Q, el, ek, (yy => e => keeps(ds, a, b, P, w, G, h, Ev.Term.inst(Q, Bk.Term.Lab{j}), ph, Ev.Term.inst(Q, Bk.Term.Lab{j}), {==}, yy, k, e)), (yy => e => keeps(ds, a, b, P, w, G, m, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, j)}, Q}, pm, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, j)}, Q}, {==}, yy, k, e)), fh))
    case TD.TypedD.efq{+q, +Q, +el, +et, +eT}: keeps.leaf(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, Bk.Term.Efq{}, Bk.Term.All{q, Bk.Term.Enu{Nil{}}, Q}, et, eT, {==}, TD.TypedD.efq{q, Q, el, {==}, {==}})
    case TD.TypedD.eql{+x, +y, +A, +pA, +px, +py, +et, +eT}: keeps.on(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, Bk.Term.Eql{x, y, A}, Th.Term.T2(), et, eT, fh => at_eql(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), x, y, A, (yy => e => keeps(ds, a, b, P, w, G, A, Th.Term.T1(), pA, Th.Term.T1(), {==}, yy, k, e)), (yy => e => keeps(ds, a, b, P, w, G, x, A, px, A, {==}, yy, k, e)), (yy => e => keeps(ds, a, b, P, w, G, y, A, py, A, {==}, yy, k, e)), fh))
    case TD.TypedD.rfl{+x, +y, +A, +c, +et, +eT}: keeps.leaf(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, Bk.Term.Rfl{}, Bk.Term.Eql{x, y, A}, et, eT, {==}, TD.TypedD.rfl{x, y, A, c, {==}, {==}})
    case TD.TypedD.rwt{+e0, +Q, +g, +x, +y, +A, +pe, +pQ, +pt, +pg, +et}: keeps.pick(ds, a, b, P, w, G, t, T, p, T1, t1, f, k, ef, fh => at_rwt(ds, G, a, b, P, w, k, Ev.Term.subst(f, Con{b, Nil{}}, k), e0, Q, g, x, y, A, T1, (yy => e => keeps(ds, a, b, P, w, G, e0, Bk.Term.Eql{x, y, A}, pe, Bk.Term.Eql{x, y, A}, {==}, yy, k, e)), (yy => e => keeps(ds, a, b, P, w, Con{Bk.Term.Eql{Th.Term.up(x), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}}, Q, Th.Term.T1(), pQ, Th.Term.T1(), {==}, yy, 2n+k, e)), (%t1 : TD.FitsD<ds, Ev.Term.inst(Ev.Term.inst(Q, Th.Term.up(e0)), y), _>; pt), (yy => e => keeps(ds, a, b, P, w, G, g, Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), x), pg, Ev.Term.inst(Ev.Term.inst(Q, Bk.Term.Rfl{}), x), {==}, yy, k, e)), (%et : Form(_, Ev.Term.subst(f, Con{b, Nil{}}, k), a, b, k); fh)))
    case TD.TypedD.conv{+U, +q, +c}: TD.TypedD.conv{U, keeps(ds, a, b, P, w, G, t, U, q, U, {==}, f, k, ef), (%t1 : TD.FitsD<ds, U, _>; c)}
