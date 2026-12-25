import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../impl.bend as Th
import ./meta_par.bend as MP
import ./meta_diamond.bend as MD
import ./meta_fits.bend as MF
import ./typed_data.bend as TD
import ./run_type_step.bend as RS

# Conversion of the formers of types
# ==================================
#
# A type that converts to a former has the parts of that former (Lean: conv_bin, conv_typ, enu_inj,
# conv_former). The cases are made by a script.

# Conversion as Data
# ------------------

def conv(+ds: List<&2, Bk.Def>, -a: Bk.Term, +b: Bk.Term, -c: Bk.Term, x: TD.ConvD<ds, a, b>, y: TD.ConvD<ds, b, c>) -> TD.ConvD<ds, a, c>:
  TD.ConvD.of(ds, a, c, MD.conv_trans(ds, a, b, c, TD.ConvD.th(ds, a, b, x), TD.ConvD.th(ds, b, c, y)))

def step_conv(-ds: List<&2, Bk.Def>, -t: Bk.Term, +u: Bk.Term, p: MP.Step<ds, t, u>) -> TD.ConvD<ds, t, u>:
  TD.ConvD{u, MF.Run.step{u, p, MF.Run.refl{{==}}}, MF.Run.refl{{==}}}

def step_back(-ds: List<&2, Bk.Def>, -t: Bk.Term, +u: Bk.Term, p: MP.Step<ds, t, u>) -> TD.ConvD<ds, u, t>:
  TD.ConvD.sym(ds, t, u, step_conv(ds, t, u, p))

def fits_refl(-ds: List<&2, Bk.Def>, +t: Bk.Term) -> TD.FitsD<ds, t, t>:
  TD.FitsD.conv{TD.ConvD.refl(ds, t)}

# Formers of types
# ----------------

# the former of a type, or 0
def kind(t: Bk.Term) -> Nat:
  match t:
    case Bk.Term.Typ{_}:
      1n
    case Bk.Term.All{_, _, _}:
      2n
    case Bk.Term.Sig{_, _, _}:
      3n
    case Bk.Term.Enu{_}:
      4n
    case Bk.Term.Eql{_, _, _}:
      5n
    case _:
      0n

def is_succ(n: Nat) -> Type:
  match n:
    case 0n:
      Empty
    case 1n+_:
      Unit

def no_succ(-G: Type, -n: Nat, e: {0n == 1n+n : Nat}) -> G:
  Empty.absurd(G, (%Equal.sym(Nat, 0n, 1n+n, e) : is_succ(_); Unit{} : Empty))

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+m:
      m

def succ_inj(-a: Nat, -b: Nat, e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, n => pred(n), 1n+a, 1n+b, e)

def Typ.g(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Typ{g}:
      g
    case _:
      Bk.Term.Rfl{}

def All.q(t: Bk.Term) -> Bk.Quan:
  match t:
    case Bk.Term.All{q, _, _}:
      q
    case _:
      Bk.Quan.Q0{}

def All.A(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.All{_, A, _}:
      A
    case _:
      Bk.Term.Rfl{}

def All.B(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.All{_, _, B}:
      B
    case _:
      Bk.Term.Rfl{}

def Sig.q(t: Bk.Term) -> Bk.Quan:
  match t:
    case Bk.Term.Sig{q, _, _}:
      q
    case _:
      Bk.Quan.Q0{}

def Sig.A(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Sig{_, A, _}:
      A
    case _:
      Bk.Term.Rfl{}

def Sig.B(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Sig{_, _, B}:
      B
    case _:
      Bk.Term.Rfl{}

def Enu.ks(t: Bk.Term) -> List<&2, List<&2, Word(8n)>>:
  match t:
    case Bk.Term.Enu{ks}:
      ks
    case _:
      Nil{}

def Eql.a(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Eql{a, _, _}:
      a
    case _:
      Bk.Term.Rfl{}

def Eql.b(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Eql{_, b, _}:
      b
    case _:
      Bk.Term.Rfl{}

def Eql.T(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Eql{_, _, T}:
      T
    case _:
      Bk.Term.Rfl{}

def step_kind(t: Bk.Term, -ds: List<&2, Bk.Def>, -u: Bk.Term, -k: Nat, p: RS.From(ds, t, u), e: {kind(t) == 1n+k : Nat}) -> {kind(u) == 1n+k : Nat}:
  match t:
    case Bk.Term.Var{_}:
      no_succ({kind(u) == 1n+k : Nat}, k, e)
    case Bk.Term.Ref{_}:
      no_succ({kind(u) == 1n+k : Nat}, k, e)
    case Bk.Term.Ann{_, _}:
      no_succ({kind(u) == 1n+k : Nat}, k, e)
    case Bk.Term.Let{_, _, _}:
      no_succ({kind(u) == 1n+k : Nat}, k, e)
    case Bk.Term.Typ{+g}:
      match p:
        case RS.FromTyp.same{+g2, pg, eu}:
          %Equal.sym(Bk.Term, u, Bk.Term.Typ{g2}, eu) : {kind(_) == 1n+k : Nat}
          e
    case Bk.Term.Min{_, _}:
      no_succ({kind(u) == 1n+k : Nat}, k, e)
    case Bk.Term.All{+q, +A, +B}:
      match p:
        case RS.FromAll.same{+A2, +B2, pA, pB, eu}:
          %Equal.sym(Bk.Term, u, Bk.Term.All{q, A2, B2}, eu) : {kind(_) == 1n+k : Nat}
          e
    case Bk.Term.Lam{_, _}:
      no_succ({kind(u) == 1n+k : Nat}, k, e)
    case Bk.Term.App{_, _, _}:
      no_succ({kind(u) == 1n+k : Nat}, k, e)
    case Bk.Term.Sig{+q, +A, +B}:
      match p:
        case RS.FromSig.same{+A2, +B2, pA, pB, eu}:
          %Equal.sym(Bk.Term, u, Bk.Term.Sig{q, A2, B2}, eu) : {kind(_) == 1n+k : Nat}
          e
    case Bk.Term.Tup{_, _, _}:
      no_succ({kind(u) == 1n+k : Nat}, k, e)
    case Bk.Term.Prj{_}:
      no_succ({kind(u) == 1n+k : Nat}, k, e)
    case Bk.Term.Enu{+ks}:
      match p:
        case RS.FromEnu.same{eu}:
          %Equal.sym(Bk.Term, u, Bk.Term.Enu{ks}, eu) : {kind(_) == 1n+k : Nat}
          e
    case Bk.Term.Lab{_}:
      no_succ({kind(u) == 1n+k : Nat}, k, e)
    case Bk.Term.Mat{_, _, _}:
      no_succ({kind(u) == 1n+k : Nat}, k, e)
    case Bk.Term.Efq{}:
      no_succ({kind(u) == 1n+k : Nat}, k, e)
    case Bk.Term.Eql{+a, +b, +T}:
      match p:
        case RS.FromEql.same{+a2, +b2, +T2, pa, pb, pT, eu}:
          %Equal.sym(Bk.Term, u, Bk.Term.Eql{a2, b2, T2}, eu) : {kind(_) == 1n+k : Nat}
          e
    case Bk.Term.Rfl{}:
      no_succ({kind(u) == 1n+k : Nat}, k, e)
    case Bk.Term.Rwt{_, _, _}:
      no_succ({kind(u) == 1n+k : Nat}, k, e)

def run_kind(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, -k: Nat, r: MF.Run<ds, t, u>, +t1: Bk.Term, +et: {t == t1 : Bk.Term}, e: {kind(t1) == 1n+k : Nat}) -> {kind(u) == 1n+k : Nat}:
  match r:
    case MF.Run.refl{eq}:
      %eq : {kind(_) == 1n+k : Nat}
      %Equal.sym(Bk.Term, t, t1, et) : {kind(_) == 1n+k : Nat}
      e
    case MF.Run.step{+m, p, rest}:
      run_kind(ds, m, u, k, rest, m, {==}, step_kind(t1, ds, m, k, RS.from(ds, t1, m, (%et : MP.Step<ds, _, m>; p)), e))

# two formers that convert are the same one (Lean: conv_former)
def conv_kind(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, -i: Nat, -j: Nat, c: TD.ConvD<ds, a, b>, ea: {kind(a) == 1n+i : Nat}, eb: {kind(b) == 1n+j : Nat}) -> {i == j : Nat}:
  match c:
    case TD.ConvD{+m, pa, pb}:
      succ_inj(i, j, Equal.trans(Nat, 1n+i, kind(m), 1n+j, Equal.sym(Nat, kind(m), 1n+i, run_kind(ds, a, m, i, pa, a, {==}, ea)), run_kind(ds, b, m, j, pb, b, {==}, eb)))

# Typ
# ---

type RunTyp<-ds: List<&2, Bk.Def>, -g: Bk.Term, -u: Bk.Term> is Data:
  RunTyp{g2: Bk.Term, rg: MF.Run<ds, g, g2>, eu: {u == Bk.Term.Typ{g2} : Bk.Term}}

def RunTyp.next(-ds: List<&2, Bk.Def>, -g: Bk.Term, +g2: Bk.Term, -u: Bk.Term, pg: MP.Step<ds, g, g2>, r: RunTyp<ds, g2, u>) -> RunTyp<ds, g, u>:
  match r:
    case RunTyp{g3, rg, eu}:
      RunTyp{g3, MF.Run.step{g2, pg, rg}, eu}

def RunTyp.pre(-ds: List<&2, Bk.Def>, -g: Bk.Term, -m: Bk.Term, -u: Bk.Term, s: RS.FromTyp<ds, g, m>, rec: @g2: Bk.Term -> {m == Bk.Term.Typ{g2} : Bk.Term} -> RunTyp<ds, g2, u>) -> RunTyp<ds, g, u>:
  match s:
    case RS.FromTyp.same{+g2, pg, eu}:
      RunTyp.next(ds, g, g2, u, pg, rec(g2, eu))

def run_typ(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, +g: Bk.Term, +et: {t == Bk.Term.Typ{g} : Bk.Term}) -> RunTyp<ds, g, u>:
  match r:
    case MF.Run.refl{e}:
      RunTyp{g, MF.Run.refl{{==}}, Equal.trans(Bk.Term, u, t, Bk.Term.Typ{g}, Equal.sym(Bk.Term, t, u, e), et)}
    case MF.Run.step{+m, p, +rest}:
      RunTyp.pre(ds, g, m, u, RS.from(ds, Bk.Term.Typ{g}, m, (%et : MP.Step<ds, _, m>; p)), g2 => em => run_typ(ds, m, u, rest, g2, em))

type SameTyp<-ds: List<&2, Bk.Def>, -g1: Bk.Term, -g2: Bk.Term> is Data:
  SameTyp{cg: TD.ConvD<ds, g1, g2>}

def same_typ.of(-ds: List<&2, Bk.Def>, -g1: Bk.Term, -g2: Bk.Term, -m: Bk.Term, x: RunTyp<ds, g1, m>, y: RunTyp<ds, g2, m>) -> SameTyp<ds, g1, g2>:
  match x y:
    case RunTyp{+g1x, rg1, +e1} RunTyp{+g2x, rg2, +e2}:
      SameTyp{TD.ConvD{g2x, (%Equal.cong(Bk.Term, Bk.Term, s => Typ.g(s), Bk.Term.Typ{g1x}, Bk.Term.Typ{g2x}, Equal.trans(Bk.Term, Bk.Term.Typ{g1x}, m, Bk.Term.Typ{g2x}, Equal.sym(Bk.Term, m, Bk.Term.Typ{g1x}, e1), e2)) : MF.Run<ds, g1, _>; rg1), rg2}}

def same_typ(+ds: List<&2, Bk.Def>, +g1: Bk.Term, +g2: Bk.Term, c: TD.ConvD<ds, Bk.Term.Typ{g1}, Bk.Term.Typ{g2}>) -> SameTyp<ds, g1, g2>:
  match c:
    case TD.ConvD{+m, pa, pb}:
      same_typ.of(ds, g1, g2, m, run_typ(ds, Bk.Term.Typ{g1}, m, pa, g1, {==}), run_typ(ds, Bk.Term.Typ{g2}, m, pb, g2, {==}))

# All
# ---

type RunAll<-ds: List<&2, Bk.Def>, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term, -u: Bk.Term> is Data:
  RunAll{A2: Bk.Term, B2: Bk.Term, rA: MF.Run<ds, A, A2>, rB: MF.Run<ds, B, B2>, eu: {u == Bk.Term.All{q, A2, B2} : Bk.Term}}

def RunAll.next(-ds: List<&2, Bk.Def>, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term, +A2: Bk.Term, +B2: Bk.Term, -u: Bk.Term, pA: MP.Step<ds, A, A2>, pB: MP.Step<ds, B, B2>, r: RunAll<ds, q, A2, B2, u>) -> RunAll<ds, q, A, B, u>:
  match r:
    case RunAll{A3, B3, rA, rB, eu}:
      RunAll{A3, B3, MF.Run.step{A2, pA, rA}, MF.Run.step{B2, pB, rB}, eu}

def RunAll.pre(-ds: List<&2, Bk.Def>, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term, -m: Bk.Term, -u: Bk.Term, s: RS.FromAll<ds, q, A, B, m>, rec: @A2: Bk.Term -> @B2: Bk.Term -> {m == Bk.Term.All{q, A2, B2} : Bk.Term} -> RunAll<ds, q, A2, B2, u>) -> RunAll<ds, q, A, B, u>:
  match s:
    case RS.FromAll.same{+A2, +B2, pA, pB, eu}:
      RunAll.next(ds, q, A, B, A2, B2, u, pA, pB, rec(A2, B2, eu))

def run_all(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, +et: {t == Bk.Term.All{q, A, B} : Bk.Term}) -> RunAll<ds, q, A, B, u>:
  match r:
    case MF.Run.refl{e}:
      RunAll{A, B, MF.Run.refl{{==}}, MF.Run.refl{{==}}, Equal.trans(Bk.Term, u, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, u, e), et)}
    case MF.Run.step{+m, p, +rest}:
      RunAll.pre(ds, q, A, B, m, u, RS.from(ds, Bk.Term.All{q, A, B}, m, (%et : MP.Step<ds, _, m>; p)), A2 => B2 => em => run_all(ds, m, u, rest, q, A2, B2, em))

type SameAll<-ds: List<&2, Bk.Def>, -q1: Bk.Quan, -A1: Bk.Term, -B1: Bk.Term, -q2: Bk.Quan, -A2: Bk.Term, -B2: Bk.Term> is Data:
  SameAll{eq: {q1 == q2 : Bk.Quan}, cA: TD.ConvD<ds, A1, A2>, cB: TD.ConvD<ds, B1, B2>}

def same_all.of(-ds: List<&2, Bk.Def>, -q1: Bk.Quan, -A1: Bk.Term, -B1: Bk.Term, -q2: Bk.Quan, -A2: Bk.Term, -B2: Bk.Term, -m: Bk.Term, x: RunAll<ds, q1, A1, B1, m>, y: RunAll<ds, q2, A2, B2, m>) -> SameAll<ds, q1, A1, B1, q2, A2, B2>:
  match x y:
    case RunAll{+A1x, +B1x, rA1, rB1, +e1} RunAll{+A2x, +B2x, rA2, rB2, +e2}:
      SameAll{Equal.cong(Bk.Term, Bk.Quan, s => All.q(s), Bk.Term.All{q1, A1x, B1x}, Bk.Term.All{q2, A2x, B2x}, Equal.trans(Bk.Term, Bk.Term.All{q1, A1x, B1x}, m, Bk.Term.All{q2, A2x, B2x}, Equal.sym(Bk.Term, m, Bk.Term.All{q1, A1x, B1x}, e1), e2)), TD.ConvD{A2x, (%Equal.cong(Bk.Term, Bk.Term, s => All.A(s), Bk.Term.All{q1, A1x, B1x}, Bk.Term.All{q2, A2x, B2x}, Equal.trans(Bk.Term, Bk.Term.All{q1, A1x, B1x}, m, Bk.Term.All{q2, A2x, B2x}, Equal.sym(Bk.Term, m, Bk.Term.All{q1, A1x, B1x}, e1), e2)) : MF.Run<ds, A1, _>; rA1), rA2}, TD.ConvD{B2x, (%Equal.cong(Bk.Term, Bk.Term, s => All.B(s), Bk.Term.All{q1, A1x, B1x}, Bk.Term.All{q2, A2x, B2x}, Equal.trans(Bk.Term, Bk.Term.All{q1, A1x, B1x}, m, Bk.Term.All{q2, A2x, B2x}, Equal.sym(Bk.Term, m, Bk.Term.All{q1, A1x, B1x}, e1), e2)) : MF.Run<ds, B1, _>; rB1), rB2}}

def same_all(+ds: List<&2, Bk.Def>, +q1: Bk.Quan, +A1: Bk.Term, +B1: Bk.Term, +q2: Bk.Quan, +A2: Bk.Term, +B2: Bk.Term, c: TD.ConvD<ds, Bk.Term.All{q1, A1, B1}, Bk.Term.All{q2, A2, B2}>) -> SameAll<ds, q1, A1, B1, q2, A2, B2>:
  match c:
    case TD.ConvD{+m, pa, pb}:
      same_all.of(ds, q1, A1, B1, q2, A2, B2, m, run_all(ds, Bk.Term.All{q1, A1, B1}, m, pa, q1, A1, B1, {==}), run_all(ds, Bk.Term.All{q2, A2, B2}, m, pb, q2, A2, B2, {==}))

# Sig
# ---

type RunSig<-ds: List<&2, Bk.Def>, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term, -u: Bk.Term> is Data:
  RunSig{A2: Bk.Term, B2: Bk.Term, rA: MF.Run<ds, A, A2>, rB: MF.Run<ds, B, B2>, eu: {u == Bk.Term.Sig{q, A2, B2} : Bk.Term}}

def RunSig.next(-ds: List<&2, Bk.Def>, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term, +A2: Bk.Term, +B2: Bk.Term, -u: Bk.Term, pA: MP.Step<ds, A, A2>, pB: MP.Step<ds, B, B2>, r: RunSig<ds, q, A2, B2, u>) -> RunSig<ds, q, A, B, u>:
  match r:
    case RunSig{A3, B3, rA, rB, eu}:
      RunSig{A3, B3, MF.Run.step{A2, pA, rA}, MF.Run.step{B2, pB, rB}, eu}

def RunSig.pre(-ds: List<&2, Bk.Def>, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term, -m: Bk.Term, -u: Bk.Term, s: RS.FromSig<ds, q, A, B, m>, rec: @A2: Bk.Term -> @B2: Bk.Term -> {m == Bk.Term.Sig{q, A2, B2} : Bk.Term} -> RunSig<ds, q, A2, B2, u>) -> RunSig<ds, q, A, B, u>:
  match s:
    case RS.FromSig.same{+A2, +B2, pA, pB, eu}:
      RunSig.next(ds, q, A, B, A2, B2, u, pA, pB, rec(A2, B2, eu))

def run_sig(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, +et: {t == Bk.Term.Sig{q, A, B} : Bk.Term}) -> RunSig<ds, q, A, B, u>:
  match r:
    case MF.Run.refl{e}:
      RunSig{A, B, MF.Run.refl{{==}}, MF.Run.refl{{==}}, Equal.trans(Bk.Term, u, t, Bk.Term.Sig{q, A, B}, Equal.sym(Bk.Term, t, u, e), et)}
    case MF.Run.step{+m, p, +rest}:
      RunSig.pre(ds, q, A, B, m, u, RS.from(ds, Bk.Term.Sig{q, A, B}, m, (%et : MP.Step<ds, _, m>; p)), A2 => B2 => em => run_sig(ds, m, u, rest, q, A2, B2, em))

type SameSig<-ds: List<&2, Bk.Def>, -q1: Bk.Quan, -A1: Bk.Term, -B1: Bk.Term, -q2: Bk.Quan, -A2: Bk.Term, -B2: Bk.Term> is Data:
  SameSig{eq: {q1 == q2 : Bk.Quan}, cA: TD.ConvD<ds, A1, A2>, cB: TD.ConvD<ds, B1, B2>}

def same_sig.of(-ds: List<&2, Bk.Def>, -q1: Bk.Quan, -A1: Bk.Term, -B1: Bk.Term, -q2: Bk.Quan, -A2: Bk.Term, -B2: Bk.Term, -m: Bk.Term, x: RunSig<ds, q1, A1, B1, m>, y: RunSig<ds, q2, A2, B2, m>) -> SameSig<ds, q1, A1, B1, q2, A2, B2>:
  match x y:
    case RunSig{+A1x, +B1x, rA1, rB1, +e1} RunSig{+A2x, +B2x, rA2, rB2, +e2}:
      SameSig{Equal.cong(Bk.Term, Bk.Quan, s => Sig.q(s), Bk.Term.Sig{q1, A1x, B1x}, Bk.Term.Sig{q2, A2x, B2x}, Equal.trans(Bk.Term, Bk.Term.Sig{q1, A1x, B1x}, m, Bk.Term.Sig{q2, A2x, B2x}, Equal.sym(Bk.Term, m, Bk.Term.Sig{q1, A1x, B1x}, e1), e2)), TD.ConvD{A2x, (%Equal.cong(Bk.Term, Bk.Term, s => Sig.A(s), Bk.Term.Sig{q1, A1x, B1x}, Bk.Term.Sig{q2, A2x, B2x}, Equal.trans(Bk.Term, Bk.Term.Sig{q1, A1x, B1x}, m, Bk.Term.Sig{q2, A2x, B2x}, Equal.sym(Bk.Term, m, Bk.Term.Sig{q1, A1x, B1x}, e1), e2)) : MF.Run<ds, A1, _>; rA1), rA2}, TD.ConvD{B2x, (%Equal.cong(Bk.Term, Bk.Term, s => Sig.B(s), Bk.Term.Sig{q1, A1x, B1x}, Bk.Term.Sig{q2, A2x, B2x}, Equal.trans(Bk.Term, Bk.Term.Sig{q1, A1x, B1x}, m, Bk.Term.Sig{q2, A2x, B2x}, Equal.sym(Bk.Term, m, Bk.Term.Sig{q1, A1x, B1x}, e1), e2)) : MF.Run<ds, B1, _>; rB1), rB2}}

def same_sig(+ds: List<&2, Bk.Def>, +q1: Bk.Quan, +A1: Bk.Term, +B1: Bk.Term, +q2: Bk.Quan, +A2: Bk.Term, +B2: Bk.Term, c: TD.ConvD<ds, Bk.Term.Sig{q1, A1, B1}, Bk.Term.Sig{q2, A2, B2}>) -> SameSig<ds, q1, A1, B1, q2, A2, B2>:
  match c:
    case TD.ConvD{+m, pa, pb}:
      same_sig.of(ds, q1, A1, B1, q2, A2, B2, m, run_sig(ds, Bk.Term.Sig{q1, A1, B1}, m, pa, q1, A1, B1, {==}), run_sig(ds, Bk.Term.Sig{q2, A2, B2}, m, pb, q2, A2, B2, {==}))

# Enu
# ---

type RunEnu<-ds: List<&2, Bk.Def>, -ks: List<&2, List<&2, Word(8n)>>, -u: Bk.Term> is Data:
  RunEnu{eu: {u == Bk.Term.Enu{ks} : Bk.Term}}

def RunEnu.next(-ds: List<&2, Bk.Def>, -ks: List<&2, List<&2, Word(8n)>>, -u: Bk.Term, r: RunEnu<ds, ks, u>) -> RunEnu<ds, ks, u>:
  match r:
    case RunEnu{eu}:
      RunEnu{eu}

def RunEnu.pre(-ds: List<&2, Bk.Def>, -ks: List<&2, List<&2, Word(8n)>>, -m: Bk.Term, -u: Bk.Term, s: RS.FromEnu<ds, ks, m>, rec: {m == Bk.Term.Enu{ks} : Bk.Term} -> RunEnu<ds, ks, u>) -> RunEnu<ds, ks, u>:
  match s:
    case RS.FromEnu.same{eu}:
      RunEnu.next(ds, ks, u, rec(eu))

def run_enu(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, +ks: List<&2, List<&2, Word(8n)>>, +et: {t == Bk.Term.Enu{ks} : Bk.Term}) -> RunEnu<ds, ks, u>:
  match r:
    case MF.Run.refl{e}:
      RunEnu{Equal.trans(Bk.Term, u, t, Bk.Term.Enu{ks}, Equal.sym(Bk.Term, t, u, e), et)}
    case MF.Run.step{+m, p, +rest}:
      RunEnu.pre(ds, ks, m, u, RS.from(ds, Bk.Term.Enu{ks}, m, (%et : MP.Step<ds, _, m>; p)), em => run_enu(ds, m, u, rest, ks, em))

type SameEnu<-ds: List<&2, Bk.Def>, -ks1: List<&2, List<&2, Word(8n)>>, -ks2: List<&2, List<&2, Word(8n)>>> is Data:
  SameEnu{eks: {ks1 == ks2 : List<&2, List<&2, Word(8n)>>}}

def same_enu.of(-ds: List<&2, Bk.Def>, -ks1: List<&2, List<&2, Word(8n)>>, -ks2: List<&2, List<&2, Word(8n)>>, -m: Bk.Term, x: RunEnu<ds, ks1, m>, y: RunEnu<ds, ks2, m>) -> SameEnu<ds, ks1, ks2>:
  match x y:
    case RunEnu{+e1} RunEnu{+e2}:
      SameEnu{Equal.cong(Bk.Term, List<&2, List<&2, Word(8n)>>, s => Enu.ks(s), Bk.Term.Enu{ks1}, Bk.Term.Enu{ks2}, Equal.trans(Bk.Term, Bk.Term.Enu{ks1}, m, Bk.Term.Enu{ks2}, Equal.sym(Bk.Term, m, Bk.Term.Enu{ks1}, e1), e2))}

def same_enu(+ds: List<&2, Bk.Def>, +ks1: List<&2, List<&2, Word(8n)>>, +ks2: List<&2, List<&2, Word(8n)>>, c: TD.ConvD<ds, Bk.Term.Enu{ks1}, Bk.Term.Enu{ks2}>) -> SameEnu<ds, ks1, ks2>:
  match c:
    case TD.ConvD{+m, pa, pb}:
      same_enu.of(ds, ks1, ks2, m, run_enu(ds, Bk.Term.Enu{ks1}, m, pa, ks1, {==}), run_enu(ds, Bk.Term.Enu{ks2}, m, pb, ks2, {==}))

# Eql
# ---

type RunEql<-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -T: Bk.Term, -u: Bk.Term> is Data:
  RunEql{a2: Bk.Term, b2: Bk.Term, T2: Bk.Term, ra: MF.Run<ds, a, a2>, rb: MF.Run<ds, b, b2>, rT: MF.Run<ds, T, T2>, eu: {u == Bk.Term.Eql{a2, b2, T2} : Bk.Term}}

def RunEql.next(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -T: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, +T2: Bk.Term, -u: Bk.Term, pa: MP.Step<ds, a, a2>, pb: MP.Step<ds, b, b2>, pT: MP.Step<ds, T, T2>, r: RunEql<ds, a2, b2, T2, u>) -> RunEql<ds, a, b, T, u>:
  match r:
    case RunEql{a3, b3, T3, ra, rb, rT, eu}:
      RunEql{a3, b3, T3, MF.Run.step{a2, pa, ra}, MF.Run.step{b2, pb, rb}, MF.Run.step{T2, pT, rT}, eu}

def RunEql.pre(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -T: Bk.Term, -m: Bk.Term, -u: Bk.Term, s: RS.FromEql<ds, a, b, T, m>, rec: @a2: Bk.Term -> @b2: Bk.Term -> @T2: Bk.Term -> {m == Bk.Term.Eql{a2, b2, T2} : Bk.Term} -> RunEql<ds, a2, b2, T2, u>) -> RunEql<ds, a, b, T, u>:
  match s:
    case RS.FromEql.same{+a2, +b2, +T2, pa, pb, pT, eu}:
      RunEql.next(ds, a, b, T, a2, b2, T2, u, pa, pb, pT, rec(a2, b2, T2, eu))

def run_eql(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, +a: Bk.Term, +b: Bk.Term, +T: Bk.Term, +et: {t == Bk.Term.Eql{a, b, T} : Bk.Term}) -> RunEql<ds, a, b, T, u>:
  match r:
    case MF.Run.refl{e}:
      RunEql{a, b, T, MF.Run.refl{{==}}, MF.Run.refl{{==}}, MF.Run.refl{{==}}, Equal.trans(Bk.Term, u, t, Bk.Term.Eql{a, b, T}, Equal.sym(Bk.Term, t, u, e), et)}
    case MF.Run.step{+m, p, +rest}:
      RunEql.pre(ds, a, b, T, m, u, RS.from(ds, Bk.Term.Eql{a, b, T}, m, (%et : MP.Step<ds, _, m>; p)), a2 => b2 => T2 => em => run_eql(ds, m, u, rest, a2, b2, T2, em))

type SameEql<-ds: List<&2, Bk.Def>, -a1: Bk.Term, -b1: Bk.Term, -T1: Bk.Term, -a2: Bk.Term, -b2: Bk.Term, -T2: Bk.Term> is Data:
  SameEql{ca: TD.ConvD<ds, a1, a2>, cb: TD.ConvD<ds, b1, b2>, cT: TD.ConvD<ds, T1, T2>}

def same_eql.of(-ds: List<&2, Bk.Def>, -a1: Bk.Term, -b1: Bk.Term, -T1: Bk.Term, -a2: Bk.Term, -b2: Bk.Term, -T2: Bk.Term, -m: Bk.Term, x: RunEql<ds, a1, b1, T1, m>, y: RunEql<ds, a2, b2, T2, m>) -> SameEql<ds, a1, b1, T1, a2, b2, T2>:
  match x y:
    case RunEql{+a1x, +b1x, +T1x, ra1, rb1, rT1, +e1} RunEql{+a2x, +b2x, +T2x, ra2, rb2, rT2, +e2}:
      SameEql{TD.ConvD{a2x, (%Equal.cong(Bk.Term, Bk.Term, s => Eql.a(s), Bk.Term.Eql{a1x, b1x, T1x}, Bk.Term.Eql{a2x, b2x, T2x}, Equal.trans(Bk.Term, Bk.Term.Eql{a1x, b1x, T1x}, m, Bk.Term.Eql{a2x, b2x, T2x}, Equal.sym(Bk.Term, m, Bk.Term.Eql{a1x, b1x, T1x}, e1), e2)) : MF.Run<ds, a1, _>; ra1), ra2}, TD.ConvD{b2x, (%Equal.cong(Bk.Term, Bk.Term, s => Eql.b(s), Bk.Term.Eql{a1x, b1x, T1x}, Bk.Term.Eql{a2x, b2x, T2x}, Equal.trans(Bk.Term, Bk.Term.Eql{a1x, b1x, T1x}, m, Bk.Term.Eql{a2x, b2x, T2x}, Equal.sym(Bk.Term, m, Bk.Term.Eql{a1x, b1x, T1x}, e1), e2)) : MF.Run<ds, b1, _>; rb1), rb2}, TD.ConvD{T2x, (%Equal.cong(Bk.Term, Bk.Term, s => Eql.T(s), Bk.Term.Eql{a1x, b1x, T1x}, Bk.Term.Eql{a2x, b2x, T2x}, Equal.trans(Bk.Term, Bk.Term.Eql{a1x, b1x, T1x}, m, Bk.Term.Eql{a2x, b2x, T2x}, Equal.sym(Bk.Term, m, Bk.Term.Eql{a1x, b1x, T1x}, e1), e2)) : MF.Run<ds, T1, _>; rT1), rT2}}

def same_eql(+ds: List<&2, Bk.Def>, +a1: Bk.Term, +b1: Bk.Term, +T1: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, +T2: Bk.Term, c: TD.ConvD<ds, Bk.Term.Eql{a1, b1, T1}, Bk.Term.Eql{a2, b2, T2}>) -> SameEql<ds, a1, b1, T1, a2, b2, T2>:
  match c:
    case TD.ConvD{+m, pa, pb}:
      same_eql.of(ds, a1, b1, T1, a2, b2, T2, m, run_eql(ds, Bk.Term.Eql{a1, b1, T1}, m, pa, a1, b1, T1, {==}), run_eql(ds, Bk.Term.Eql{a2, b2, T2}, m, pb, a2, b2, T2, {==}))
