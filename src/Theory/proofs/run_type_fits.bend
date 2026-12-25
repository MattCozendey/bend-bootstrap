import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../../Compiler/Prims/proofs/kit.bend as Pk
import ../impl.bend as Th
import ./subst.bend as Sb
import ./meta_conv.bend as MC
import ./meta_fits.bend as MF
import ./typed_data.bend as TD
import ./run_type_conv.bend as RC

# What a type that fits another says of it
# ========================================
#
# Where U fits T and U converts to a former, T converts to that former too, and its parts fit
# (Lean: fits_at, fits_all, fits_conv, fits2).

# Labels
# ------

def has_within.if(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, -rest: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, hj: {Th.Names.has(js, j) == True{} : Bool}, h: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool}, rec: {Th.Names.has(rest, k) == True{} : Bool} -> {Th.Names.has(js, k) == True{} : Bool}) -> {Th.Names.has(js, k) == True{} : Bool}:
  match b:
    case True{}:
      %Pk.name.eq(j, k, e) : {Th.Names.has(js, _) == True{} : Bool}
      hj
    case False{}:
      rec(h)

# a name of ks is a name of js, where ks is within js
def has_within(ks: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +w: {Th.Names.within(ks, js) == True{} : Bool}, h: {Th.Names.has(ks, k) == True{} : Bool}) -> {Th.Names.has(js, k) == True{} : Bool}:
  match ks:
    case Nil{}:
      K.ff({Th.Names.has(js, k) == True{} : Bool}, h)
    case Con{+j, +rest}:
      has_within.if(Sd.Name.is_eq(j, k), j, k, rest, js, {==}, K.and.l(Th.Names.has(js, j), Th.Names.within(rest, js), w), h, i => has_within(rest, js, k, K.and.r(Th.Names.has(js, j), Th.Names.within(rest, js), w), i))

def within_trans(ks: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>, +ls: List<&2, List<&2, Word(8n)>>, +w: {Th.Names.within(ks, js) == True{} : Bool}, +v: {Th.Names.within(js, ls) == True{} : Bool}) -> {Th.Names.within(ks, ls) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      K.and.i(Th.Names.has(ls, j), Th.Names.within(rest, ls), has_within(js, ls, j, v, K.and.l(Th.Names.has(js, j), Th.Names.within(rest, js), w)), within_trans(rest, js, ls, K.and.r(Th.Names.has(js, j), Th.Names.within(rest, js), w), v))

def within_more(ks: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>, +j: List<&2, Word(8n)>, +w: {Th.Names.within(ks, js) == True{} : Bool}) -> {Th.Names.within(ks, Con{j, js}) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(Con{j, js}, k), Th.Names.within(rest, Con{j, js}), (%Equal.sym(Bool, Th.Names.has(js, k), True{}, K.and.l(Th.Names.has(js, k), Th.Names.within(rest, js), w)) : {Bool.or(Sd.Name.is_eq(j, k), _) == True{} : Bool}; K.or.t(Sd.Name.is_eq(j, k))), within_more(rest, js, j, K.and.r(Th.Names.has(js, k), Th.Names.within(rest, js), w)))

def within_refl(ks: List<&2, List<&2, Word(8n)>>) -> {Th.Names.within(ks, ks) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      K.and.i(Th.Names.has(Con{j, rest}, j), Th.Names.within(rest, Con{j, rest}), (%Equal.sym(Bool, Sd.Name.is_eq(j, j), True{}, Pk.name.refl(j)) : {Bool.or(_, Th.Names.has(rest, j)) == True{} : Bool}; {==}), within_more(rest, rest, j, within_refl(rest)))

# a name other than k that ks has is still there without k
def has_erase.if(b: Bool, c: Bool, +i: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +eb: {Sd.Name.is_eq(i, k) == b : Bool}, +ec: {Sd.Name.is_eq(i, j) == c : Bool}, +ne: {Sd.Name.is_eq(j, k) == False{} : Bool}, h: {Bool.or(c, Th.Names.has(rest, j)) == True{} : Bool}, rec: {Th.Names.has(rest, j) == True{} : Bool} -> {Th.Names.has(Th.Names.erase(rest, k), j) == True{} : Bool}) -> {Th.Names.has(Th.Names.erase.if(b, i, rest, Th.Names.erase(rest, k)), j) == True{} : Bool}:
  match b c:
    case True{} True{}:
      K.ft({Th.Names.has(rest, j) == True{} : Bool}, Equal.trans(Bool, True{}, Sd.Name.is_eq(i, k), False{}, Equal.sym(Bool, Sd.Name.is_eq(i, k), True{}, eb), (%Equal.sym(List<&2, Word(8n)>, i, j, Pk.name.eq(i, j, ec)) : {Sd.Name.is_eq(_, k) == False{} : Bool}; ne)))
    case True{} False{}:
      h
    case False{} True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(i, j), True{}, ec) : {Bool.or(_, Th.Names.has(Th.Names.erase(rest, k), j)) == True{} : Bool}
      {==}
    case False{} False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(i, j), False{}, ec) : {Bool.or(_, Th.Names.has(Th.Names.erase(rest, k), j)) == True{} : Bool}
      rec(h)

def has_erase(ks: List<&2, List<&2, Word(8n)>>, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +ne: {Sd.Name.is_eq(j, k) == False{} : Bool}, h: {Th.Names.has(ks, j) == True{} : Bool}) -> {Th.Names.has(Th.Names.erase(ks, k), j) == True{} : Bool}:
  match ks:
    case Nil{}:
      h
    case Con{+i, +rest}:
      has_erase.if(Sd.Name.is_eq(i, k), Sd.Name.is_eq(i, j), i, j, k, rest, {==}, {==}, ne, h, g => has_erase(rest, j, k, ne, g))

# Kinds that differ
# -----------------

def nat_refl(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      nat_refl(m)

# no term converts to two formers of types that differ
def apart(-Z: Type, +ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +i: Nat, +j: Nat, c: TD.ConvD<ds, a, b>, ea: {RC.kind(a) == 1n+i : Nat}, eb: {RC.kind(b) == 1n+j : Nat}, ne: {Nat.is_eq(i, j) == False{} : Bool}) -> Z:
  K.ft(Z, Equal.trans(Bool, True{}, Nat.is_eq(i, j), False{}, (%RC.conv_kind(ds, a, b, i, j, c, ea, eb) : {True{} == Nat.is_eq(i, _) : Bool}; Equal.sym(Bool, Nat.is_eq(i, i), True{}, nat_refl(i))), ne))

# the former i is none of a pair type and an equation
def apart_two(-Z: Type, +ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +i: Nat, +j: Nat, c: TD.ConvD<ds, a, b>, ea: {RC.kind(a) == 1n+i : Nat}, eb: {RC.kind(b) == 1n+j : Nat}, s: {Bool.or(Nat.is_eq(2n, j), Nat.is_eq(4n, j)) == True{} : Bool}, ne: {Bool.or(Nat.is_eq(2n, i), Nat.is_eq(4n, i)) == False{} : Bool}) -> Z:
  K.ft(Z, Equal.trans(Bool, True{}, Bool.or(Nat.is_eq(2n, i), Nat.is_eq(4n, i)), False{}, (%Equal.sym(Nat, i, j, RC.conv_kind(ds, a, b, i, j, c, ea, eb)) : {True{} == Bool.or(Nat.is_eq(2n, _), Nat.is_eq(4n, _)) : Bool}; Equal.sym(Bool, Bool.or(Nat.is_eq(2n, j), Nat.is_eq(4n, j)), True{}, s)), ne))

# The former of what is fitted
# ----------------------------

type Kinded<-ds: List<&2, Bk.Def>, -T: Bk.Term, -k: Nat> is Data:
  Kinded{Y: Bk.Term, c: TD.ConvD<ds, T, Y>, e: {RC.kind(Y) == 1n+k : Nat}}

def kinded(+ds: List<&2, Bk.Def>, -k: Nat, -T: Bk.Term, +Y: Bk.Term, eT: {T == Y : Bk.Term}, e: {RC.kind(Y) == 1n+k : Nat}) -> Kinded<ds, T, k>:
  Kinded{Y, (%Equal.sym(Bk.Term, T, Y, eT) : TD.ConvD<ds, _, Y>; TD.ConvD.refl(ds, Y)), e}

def kinded.trans(-ds: List<&2, Bk.Def>, -M: Bk.Term, -T: Bk.Term, -k: Nat, x: Kinded<ds, M, k>, f: @+Y: Bk.Term -> TD.ConvD<ds, M, Y> -> {RC.kind(Y) == 1n+k : Nat} -> Kinded<ds, T, k>) -> Kinded<ds, T, k>:
  match x:
    case Kinded{+Y, c, e}:
      f(Y, c, e)

# U1 is U, and converts with both T and X
def from_same(+ds: List<&2, Bk.Def>, -U: Bk.Term, -T: Bk.Term, -X: Bk.Term, +U1: Bk.Term, +u1: {U == U1 : Bk.Term}, c1: TD.ConvD<ds, U, T>, c: TD.ConvD<ds, U1, X>) -> TD.ConvD<ds, T, X>:
  RC.conv(ds, T, U1, X, (%u1 : TD.ConvD<ds, T, _>; TD.ConvD.sym(ds, U, T, c1)), c)

# U1 is a term F, and converts with X
def at_form(-ds: List<&2, Bk.Def>, -U: Bk.Term, -F: Bk.Term, -X: Bk.Term, -U1: Bk.Term, u1: {U == U1 : Bk.Term}, eU: {U == F : Bk.Term}, c: TD.ConvD<ds, U1, X>) -> TD.ConvD<ds, F, X>:
  %eU : TD.ConvD<ds, _, X>
  %Equal.sym(Bk.Term, U, U1, u1) : TD.ConvD<ds, _, X>
  c

# where U fits T and U converts to a former, T converts to that former
def fits_kind(+ds: List<&2, Bk.Def>, -U: Bk.Term, -T: Bk.Term, p: TD.FitsD<ds, U, T>, +U1: Bk.Term, +u1: {U == U1 : Bk.Term}, +X: Bk.Term, +k: Nat, +c: TD.ConvD<ds, U1, X>, +e: {RC.kind(X) == 1n+k : Nat}) -> Kinded<ds, T, k>:
  match p:
    case TD.FitsD.conv{c1}:
      Kinded{X, from_same(ds, U, T, X, U1, u1, c1, c), e}
    case TD.FitsD.typ{+g, +h, f, eU, eT}:
      kinded(ds, k, T, Bk.Term.Typ{h}, eT, Equal.cong(Nat, Nat, n => 1n+n, 0n, k, RC.conv_kind(ds, Bk.Term.Typ{g}, X, 0n, k, at_form(ds, U, Bk.Term.Typ{g}, X, U1, u1, eU, c), {==}, e)))
    case TD.FitsD.enu{+ks, +js, es, eU, eT}:
      kinded(ds, k, T, Bk.Term.Enu{js}, eT, Equal.cong(Nat, Nat, n => 1n+n, 3n, k, RC.conv_kind(ds, Bk.Term.Enu{ks}, X, 3n, k, at_form(ds, U, Bk.Term.Enu{ks}, X, U1, u1, eU, c), {==}, e)))
    case TD.FitsD.all{+q, +A, +B, +C, +D, pA, pB, eU, eT}:
      kinded(ds, k, T, Bk.Term.All{q, C, D}, eT, Equal.cong(Nat, Nat, n => 1n+n, 1n, k, RC.conv_kind(ds, Bk.Term.All{q, A, B}, X, 1n, k, at_form(ds, U, Bk.Term.All{q, A, B}, X, U1, u1, eU, c), {==}, e)))
    case TD.FitsD.trans{+M, p1, p2}:
      kinded.trans(ds, M, T, k, fits_kind(ds, U, M, p1, U1, u1, X, k, c, e), Y => c0 => e0 => fits_kind(ds, M, T, p2, M, {==}, Y, k, c0, e0))

# where U fits T and U converts to a pair type or an equation, T converts to it (Lean: fits_conv)
def fits_same(+ds: List<&2, Bk.Def>, -U: Bk.Term, -T: Bk.Term, p: TD.FitsD<ds, U, T>, +U1: Bk.Term, +u1: {U == U1 : Bk.Term}, +X: Bk.Term, +k: Nat, +c: TD.ConvD<ds, U1, X>, +e: {RC.kind(X) == 1n+k : Nat}, +s: {Bool.or(Nat.is_eq(2n, k), Nat.is_eq(4n, k)) == True{} : Bool}) -> TD.ConvD<ds, T, X>:
  match p:
    case TD.FitsD.conv{c1}:
      from_same(ds, U, T, X, U1, u1, c1, c)
    case TD.FitsD.typ{+g, +h, f, eU, eT}:
      apart_two(TD.ConvD<ds, T, X>, ds, Bk.Term.Typ{g}, X, 0n, k, at_form(ds, U, Bk.Term.Typ{g}, X, U1, u1, eU, c), {==}, e, s, {==})
    case TD.FitsD.enu{+ks, +js, es, eU, eT}:
      apart_two(TD.ConvD<ds, T, X>, ds, Bk.Term.Enu{ks}, X, 3n, k, at_form(ds, U, Bk.Term.Enu{ks}, X, U1, u1, eU, c), {==}, e, s, {==})
    case TD.FitsD.all{+q, +A, +B, +C, +D, pA, pB, eU, eT}:
      apart_two(TD.ConvD<ds, T, X>, ds, Bk.Term.All{q, A, B}, X, 1n, k, at_form(ds, U, Bk.Term.All{q, A, B}, X, U1, u1, eU, c), {==}, e, s, {==})
    case TD.FitsD.trans{+M, p1, p2}:
      fits_same(ds, M, T, p2, M, {==}, X, k, fits_same(ds, U, M, p1, U1, u1, X, k, c, e, s), e, s)

# ∀
# -

type FitAll<-ds: List<&2, Bk.Def>, -T: Bk.Term, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term> is Data:
  FitAll{C: Bk.Term, D: Bk.Term, c: TD.ConvD<ds, T, Bk.Term.All{q, C, D}>, pA: TD.FitsD<ds, C, A>, pB: TD.FitsD<ds, B, D>}

def fit_all.at(-ds: List<&2, Bk.Def>, -T: Bk.Term, +q0: Bk.Quan, +A0: Bk.Term, +B0: Bk.Term, +C: Bk.Term, +D: Bk.Term, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, pA: TD.FitsD<ds, C, A0>, pB: TD.FitsD<ds, B0, D>, eT: {T == Bk.Term.All{q0, C, D} : Bk.Term}, s: RC.SameAll<ds, q0, A0, B0, q, A, B>) -> FitAll<ds, T, q, A, B>:
  match s:
    case RC.SameAll{eq, cA, cB}:
      FitAll{C, D, (%eq : TD.ConvD<ds, T, Bk.Term.All{_, C, D}>; %Equal.sym(Bk.Term, T, Bk.Term.All{q0, C, D}, eT) : TD.ConvD<ds, _, Bk.Term.All{q0, C, D}>; TD.ConvD.refl(ds, Bk.Term.All{q0, C, D})), TD.FitsD.trans{A0, pA, TD.FitsD.conv{cA}}, TD.FitsD.trans{B0, TD.FitsD.conv{TD.ConvD.sym(ds, B0, B, cB)}, pB}}

def fit_all.next(-ds: List<&2, Bk.Def>, -T: Bk.Term, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term, +C: Bk.Term, +D: Bk.Term, pA: TD.FitsD<ds, C, A>, pB: TD.FitsD<ds, B, D>, x: FitAll<ds, T, q, C, D>) -> FitAll<ds, T, q, A, B>:
  match x:
    case FitAll{C2, D2, c, qA, qB}:
      FitAll{C2, D2, c, TD.FitsD.trans{C, qA, pA}, TD.FitsD.trans{D, pB, qB}}

def fit_all.trans(-ds: List<&2, Bk.Def>, -M: Bk.Term, -T: Bk.Term, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term, x: FitAll<ds, M, q, A, B>, f: @+C: Bk.Term -> @+D: Bk.Term -> TD.ConvD<ds, M, Bk.Term.All{q, C, D}> -> FitAll<ds, T, q, C, D>) -> FitAll<ds, T, q, A, B>:
  match x:
    case FitAll{+C, +D, c, pA, pB}:
      fit_all.next(ds, T, q, A, B, C, D, pA, pB, f(C, D, c))

def fit_all(+ds: List<&2, Bk.Def>, -U: Bk.Term, -T: Bk.Term, p: TD.FitsD<ds, U, T>, +U1: Bk.Term, +u1: {U == U1 : Bk.Term}, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, +c: TD.ConvD<ds, U1, Bk.Term.All{q, A, B}>) -> FitAll<ds, T, q, A, B>:
  match p:
    case TD.FitsD.conv{c1}:
      FitAll{A, B, from_same(ds, U, T, Bk.Term.All{q, A, B}, U1, u1, c1, c), RC.fits_refl(ds, A), RC.fits_refl(ds, B)}
    case TD.FitsD.typ{+g, +h, f, eU, eT}:
      apart(FitAll<ds, T, q, A, B>, ds, Bk.Term.Typ{g}, Bk.Term.All{q, A, B}, 0n, 1n, at_form(ds, U, Bk.Term.Typ{g}, Bk.Term.All{q, A, B}, U1, u1, eU, c), {==}, {==}, {==})
    case TD.FitsD.enu{+ks, +js, es, eU, eT}:
      apart(FitAll<ds, T, q, A, B>, ds, Bk.Term.Enu{ks}, Bk.Term.All{q, A, B}, 3n, 1n, at_form(ds, U, Bk.Term.Enu{ks}, Bk.Term.All{q, A, B}, U1, u1, eU, c), {==}, {==}, {==})
    case TD.FitsD.all{+q0, +A0, +B0, +C, +D, pA, pB, eU, eT}:
      fit_all.at(ds, T, q0, A0, B0, C, D, q, A, B, pA, pB, eT, RC.same_all(ds, q0, A0, B0, q, A, B, at_form(ds, U, Bk.Term.All{q0, A0, B0}, Bk.Term.All{q, A, B}, U1, u1, eU, c)))
    case TD.FitsD.trans{+M, p1, p2}:
      fit_all.trans(ds, M, T, q, A, B, fit_all(ds, U, M, p1, U1, u1, q, A, B, c), C => D => c0 => fit_all(ds, M, T, p2, M, {==}, q, C, D, c0))

type AllFits<-ds: List<&2, Bk.Def>, -p: Bk.Quan, -A: Bk.Term, -B: Bk.Term, -q: Bk.Quan, -C: Bk.Term, -D: Bk.Term> is Data:
  AllFits{e: {p == q : Bk.Quan}, pA: TD.FitsD<ds, C, A>, pB: TD.FitsD<ds, B, D>}

def fits_all.of(-ds: List<&2, Bk.Def>, -p: Bk.Quan, -A: Bk.Term, -B: Bk.Term, -q: Bk.Quan, -C: Bk.Term, -D: Bk.Term, +C0: Bk.Term, +D0: Bk.Term, pA: TD.FitsD<ds, C0, A>, pB: TD.FitsD<ds, B, D0>, s: RC.SameAll<ds, q, C, D, p, C0, D0>) -> AllFits<ds, p, A, B, q, C, D>:
  match s:
    case RC.SameAll{eq, cC, cD}:
      AllFits{Equal.sym(Bk.Quan, q, p, eq), TD.FitsD.trans{C0, TD.FitsD.conv{cC}, pA}, TD.FitsD.trans{D0, pB, TD.FitsD.conv{TD.ConvD.sym(ds, D, D0, cD)}}}

def fits_all.at(+ds: List<&2, Bk.Def>, +p: Bk.Quan, -A: Bk.Term, -B: Bk.Term, +q: Bk.Quan, +C: Bk.Term, +D: Bk.Term, x: FitAll<ds, Bk.Term.All{q, C, D}, p, A, B>) -> AllFits<ds, p, A, B, q, C, D>:
  match x:
    case FitAll{+C0, +D0, c, pA, pB}:
      fits_all.of(ds, p, A, B, q, C, D, C0, D0, pA, pB, RC.same_all(ds, q, C, D, p, C0, D0, c))

# (Lean: fits_all)
def fits_all(+ds: List<&2, Bk.Def>, +p: Bk.Quan, +A: Bk.Term, +B: Bk.Term, +q: Bk.Quan, +C: Bk.Term, +D: Bk.Term, f: TD.FitsD<ds, Bk.Term.All{p, A, B}, Bk.Term.All{q, C, D}>) -> AllFits<ds, p, A, B, q, C, D>:
  fits_all.at(ds, p, A, B, q, C, D, fit_all(ds, Bk.Term.All{p, A, B}, Bk.Term.All{q, C, D}, f, Bk.Term.All{p, A, B}, {==}, p, A, B, TD.ConvD.refl(ds, Bk.Term.All{p, A, B})))

# Enums
# -----

type FitEnu<-ds: List<&2, Bk.Def>, -T: Bk.Term, -ks: List<&2, List<&2, Word(8n)>>> is Data:
  FitEnu{js: List<&2, List<&2, Word(8n)>>, c: TD.ConvD<ds, T, Bk.Term.Enu{js}>, w: {Th.Names.within(ks, js) == True{} : Bool}}

def fit_enu.at(-ds: List<&2, Bk.Def>, -T: Bk.Term, +ks0: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>, +ks: List<&2, List<&2, Word(8n)>>, w: {Th.Names.within(ks0, js) == True{} : Bool}, eT: {T == Bk.Term.Enu{js} : Bk.Term}, s: RC.SameEnu<ds, ks0, ks>) -> FitEnu<ds, T, ks>:
  match s:
    case RC.SameEnu{e}:
      FitEnu{js, (%Equal.sym(Bk.Term, T, Bk.Term.Enu{js}, eT) : TD.ConvD<ds, _, Bk.Term.Enu{js}>; TD.ConvD.refl(ds, Bk.Term.Enu{js})), (%e : {Th.Names.within(_, js) == True{} : Bool}; w)}

def fit_enu.next(-ds: List<&2, Bk.Def>, -T: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>, w: {Th.Names.within(ks, js) == True{} : Bool}, x: FitEnu<ds, T, js>) -> FitEnu<ds, T, ks>:
  match x:
    case FitEnu{+ls, c, v}:
      FitEnu{ls, c, within_trans(ks, js, ls, w, v)}

def fit_enu.trans(-ds: List<&2, Bk.Def>, -M: Bk.Term, -T: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, x: FitEnu<ds, M, ks>, f: @+js: List<&2, List<&2, Word(8n)>> -> TD.ConvD<ds, M, Bk.Term.Enu{js}> -> FitEnu<ds, T, js>) -> FitEnu<ds, T, ks>:
  match x:
    case FitEnu{+js, c, w}:
      fit_enu.next(ds, T, ks, js, w, f(js, c))

def fit_enu(+ds: List<&2, Bk.Def>, -U: Bk.Term, -T: Bk.Term, p: TD.FitsD<ds, U, T>, +U1: Bk.Term, +u1: {U == U1 : Bk.Term}, +ks: List<&2, List<&2, Word(8n)>>, +c: TD.ConvD<ds, U1, Bk.Term.Enu{ks}>) -> FitEnu<ds, T, ks>:
  match p:
    case TD.FitsD.conv{c1}:
      FitEnu{ks, from_same(ds, U, T, Bk.Term.Enu{ks}, U1, u1, c1, c), within_refl(ks)}
    case TD.FitsD.typ{+g, +h, f, eU, eT}:
      apart(FitEnu<ds, T, ks>, ds, Bk.Term.Typ{g}, Bk.Term.Enu{ks}, 0n, 3n, at_form(ds, U, Bk.Term.Typ{g}, Bk.Term.Enu{ks}, U1, u1, eU, c), {==}, {==}, {==})
    case TD.FitsD.enu{+ks0, +js, es, eU, eT}:
      fit_enu.at(ds, T, ks0, js, ks, es, eT, RC.same_enu(ds, ks0, ks, at_form(ds, U, Bk.Term.Enu{ks0}, Bk.Term.Enu{ks}, U1, u1, eU, c)))
    case TD.FitsD.all{+q, +A, +B, +C, +D, pA, pB, eU, eT}:
      apart(FitEnu<ds, T, ks>, ds, Bk.Term.All{q, A, B}, Bk.Term.Enu{ks}, 1n, 3n, at_form(ds, U, Bk.Term.All{q, A, B}, Bk.Term.Enu{ks}, U1, u1, eU, c), {==}, {==}, {==})
    case TD.FitsD.trans{+M, p1, p2}:
      fit_enu.trans(ds, M, T, ks, fit_enu(ds, U, M, p1, U1, u1, ks, c), js => c0 => fit_enu(ds, M, T, p2, M, {==}, js, c0))

def fits_enu.of(-ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>, +ls: List<&2, List<&2, Word(8n)>>, w: {Th.Names.within(ks, ls) == True{} : Bool}, s: RC.SameEnu<ds, js, ls>) -> {Th.Names.within(ks, js) == True{} : Bool}:
  match s:
    case RC.SameEnu{e}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, js, ls, e) : {Th.Names.within(ks, _) == True{} : Bool}
      w

def fits_enu.at(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>, x: FitEnu<ds, Bk.Term.Enu{js}, ks>) -> {Th.Names.within(ks, js) == True{} : Bool}:
  match x:
    case FitEnu{+ls, c, w}:
      fits_enu.of(ds, ks, js, ls, w, RC.same_enu(ds, js, ls, c))

def fits_enu(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>, f: TD.FitsD<ds, Bk.Term.Enu{ks}, Bk.Term.Enu{js}>) -> {Th.Names.within(ks, js) == True{} : Bool}:
  fits_enu.at(ds, ks, js, fit_enu(ds, Bk.Term.Enu{ks}, Bk.Term.Enu{js}, f, Bk.Term.Enu{ks}, {==}, ks, TD.ConvD.refl(ds, Bk.Term.Enu{ks})))

# Data
# ----

def typ_conv(-ds: List<&2, Bk.Def>, +g: Bk.Term, +h: Bk.Term, c: Th.Conv<ds, g, h>) -> TD.ConvD<ds, Bk.Term.Typ{g}, Bk.Term.Typ{h}>:
  TD.ConvD.of(ds, Bk.Term.Typ{g}, Bk.Term.Typ{h}, MC.conv_typ(ds, g, h, c))

def typ_two(+ds: List<&2, Bk.Def>, +g: Bk.Term, +h: Bk.Term, f: MF.Above(ds, g, h), s: RC.SameTyp<ds, h, Th.Term.quan(Bk.Quan.Q2{})>) -> TD.ConvD<ds, Bk.Term.Typ{g}, Th.Term.T2()>:
  match s:
    case RC.SameTyp{c}:
      typ_conv(ds, g, Th.Term.quan(Bk.Quan.Q2{}), (%Equal.sym(Bk.Term, g, Ev.Term.subst(g, Nil{}, 0n), Sb.subst_nil(g, 0n)) : Th.Conv<ds, _, Th.Term.quan(Bk.Quan.Q2{})>; f(Nil{}, (%Sb.subst_nil(h, 0n) : Th.Conv<ds, _, Th.Term.quan(Bk.Quan.Q2{})>; TD.ConvD.th(ds, h, Th.Term.quan(Bk.Quan.Q2{}), c)))))

# what fits Data is Data (Lean: fits2)
def fits_two(+ds: List<&2, Bk.Def>, -U: Bk.Term, -T: Bk.Term, p: TD.FitsD<ds, U, T>, +T1: Bk.Term, +t1: {T == T1 : Bk.Term}, c: TD.ConvD<ds, T1, Th.Term.T2()>) -> TD.ConvD<ds, U, Th.Term.T2()>:
  match p:
    case TD.FitsD.conv{c1}:
      RC.conv(ds, U, T1, Th.Term.T2(), (%t1 : TD.ConvD<ds, U, _>; c1), c)
    case TD.FitsD.typ{+g, +h, f, eU, eT}:
      %Equal.sym(Bk.Term, U, Bk.Term.Typ{g}, eU) : TD.ConvD<ds, _, Th.Term.T2()>
      typ_two(ds, g, h, TD.AboveD.th(ds, g, h, f, g, h, {==}, {==}), RC.same_typ(ds, h, Th.Term.quan(Bk.Quan.Q2{}), at_form(ds, T, Bk.Term.Typ{h}, Th.Term.T2(), T1, t1, eT, c)))
    case TD.FitsD.enu{+ks, +js, es, eU, eT}:
      apart(TD.ConvD<ds, U, Th.Term.T2()>, ds, Bk.Term.Enu{js}, Th.Term.T2(), 3n, 0n, at_form(ds, T, Bk.Term.Enu{js}, Th.Term.T2(), T1, t1, eT, c), {==}, {==}, {==})
    case TD.FitsD.all{+q, +A, +B, +C, +D, pA, pB, eU, eT}:
      apart(TD.ConvD<ds, U, Th.Term.T2()>, ds, Bk.Term.All{q, C, D}, Th.Term.T2(), 1n, 0n, at_form(ds, T, Bk.Term.All{q, C, D}, Th.Term.T2(), T1, t1, eT, c), {==}, {==}, {==})
    case TD.FitsD.trans{+M, p1, p2}:
      fits_two(ds, U, M, p1, M, {==}, fits_two(ds, M, T, p2, T1, t1, c))
