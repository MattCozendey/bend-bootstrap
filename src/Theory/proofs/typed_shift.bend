import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ./subst.bend as Sb
import ./meta_subst.bend as MS
import ./meta_bind.bend as MB
import ./typed_data.bend as TD

# Typing under more binders
# =========================
#
# A typed term stays typed when its context gets more variables, at any place (typed_shift; Lean:
# typed_gen at a renaming). A solver uses typed_weak and typed_up: for the value of a let, which is
# typed outside the binders that come after it, and for a type that was read from a scope. The
# cases of the rules are made by a script from the rules of ../impl.bend, as in typed_subst.bend.

# Contexts
# --------

# the types of xs, before those of G
def Ctx.cat(xs: List<&2, Bk.Term>, G: List<&2, Bk.Term>) -> List<&2, Bk.Term>:
  match xs:
    case Nil{}:
      G
    case Con{x, rest}:
      Con{x, Ctx.cat(rest, G)}

# D is G with the types of n more variables under its first k
type Ins<-n: Nat, -k: Nat, -G: List<&2, Bk.Term>, -D: List<&2, Bk.Term>> is Data:
  Ins.here{xs: List<&2, Bk.Term>, ek: {k == 0n : Nat}, en: {MB.Env.len(xs) == n : Nat}, eD: {D == Ctx.cat(xs, G) : List<&2, Bk.Term>}}
  Ins.under{
    -j: Nat,
    A: Bk.Term,
    -G2: List<&2, Bk.Term>,
    -D2: List<&2, Bk.Term>,
    w: Ins<n, j, G2, D2>,
    ek: {k == 1n+j : Nat},
    eG: {G == Con{A, G2} : List<&2, Bk.Term>},
    eD: {D == Con{Ev.Term.shift(A, n, j), D2} : List<&2, Bk.Term>}
  }

def Or.rfl(m: Maybe<Bk.Term>) -> Bk.Term:
  match m:
    case Some{x}:
      x
    case None{}:
      Bk.Term.Rfl{}

def some_inj(-a: Bk.Term, -b: Bk.Term, e: {Some{a} == Some{b} : Maybe<Bk.Term>}) -> {a == b : Bk.Term}:
  Equal.cong(Maybe<Bk.Term>, Bk.Term, m => Or.rfl(m), Some{a}, Some{b}, e)

# Variables
# ---------

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def succ_inj(-a: Nat, -b: Nat, e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, m => pred(m), 1n+a, 1n+b, e)

def add_one(j: Nat) -> {Nat.add(j, 1n) == 1n+j : Nat}:
  match j:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, m => 1n+m, Nat.add(p, 1n), 1n+p, add_one(p))

# a term moved up by j and then by one is the term moved up by 1 + j
def shift_up(+X: Bk.Term, +j: Nat) -> {Th.Term.up(Ev.Term.shift(X, j, 0n)) == Ev.Term.shift(X, 1n+j, 0n) : Bk.Term}:
  %add_one(j) : {Th.Term.up(Ev.Term.shift(X, j, 0n)) == Ev.Term.shift(X, _, 0n) : Bk.Term}
  MS.shift_merge(X, 0n, j, 0n, 1n)

# a term moved up by one, and then moved from under one binder more
def up_shift(+t: Bk.Term, +n: Nat, +k: Nat) -> {Ev.Term.shift(Th.Term.up(t), n, 1n+k) == Th.Term.up(Ev.Term.shift(t, n, k)) : Bk.Term}:
  %add_one(k) : {Ev.Term.shift(Th.Term.up(t), n, _) == Th.Term.up(Ev.Term.shift(t, n, k)) : Bk.Term}
  MS.shift_shift(t, 1n, 0n, n, k)

def at_succ(lt: Bool, -i: Nat, -n: Nat) -> {1n+Ev.Term.shift.at(lt, i, n) == Ev.Term.shift.at(lt, 1n+i, n) : Nat}:
  match lt:
    case True{}:
      {==}
    case False{}:
      {==}

def get_cat(xs: List<&2, Bk.Term>, -G: List<&2, Bk.Term>, +i: Nat) -> {Th.Ctx.get(G, i) == Th.Ctx.get(Ctx.cat(xs, G), Nat.add(i, MB.Env.len(xs))) : Maybe<Bk.Term>}:
  match xs:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : {Th.Ctx.get(G, i) == Th.Ctx.get(G, _) : Maybe<Bk.Term>}
      {==}
    case Con{x, +rest}:
      %Equal.sym(Nat, Nat.add(i, 1n+MB.Env.len(rest)), 1n+Nat.add(i, MB.Env.len(rest)), K.add.succ(i, MB.Env.len(rest))) : {Th.Ctx.get(G, i) == Th.Ctx.get(Con{x, Ctx.cat(rest, G)}, _) : Maybe<Bk.Term>}
      get_cat(rest, G, i)

# the type B at the place j of D is A, the type at the place i of G, with room made for n
# variables under k: as the types of the two variables
type Moved<-n: Nat, -k: Nat, -D: List<&2, Bk.Term>, -i: Nat, -j: Nat, -A: Bk.Term> is Data:
  Moved{B: Bk.Term, eg: {Th.Ctx.get(D, j) == Some{B} : Maybe<Bk.Term>}, es: {Ev.Term.shift(Ev.Term.shift(A, 1n+i, 0n), n, k) == Ev.Term.shift(B, 1n+j, 0n) : Bk.Term}}

def Ins.get.here(+n: Nat, +i: Nat, +A: Bk.Term, -xs: List<&2, Bk.Term>, -G: List<&2, Bk.Term>, en: {MB.Env.len(xs) == n : Nat}, ec: {Th.Ctx.get(G, i) == Th.Ctx.get(Ctx.cat(xs, G), Nat.add(i, MB.Env.len(xs))) : Maybe<Bk.Term>}, eg: {Th.Ctx.get(G, i) == Some{A} : Maybe<Bk.Term>}) -> Moved<n, 0n, Ctx.cat(xs, G), i, Ev.Term.shift.at(Nat.is_lt(i, 0n), i, n), A>:
  %Sb.not_lt_zero(i) : Moved<n, 0n, Ctx.cat(xs, G), i, Ev.Term.shift.at(_, i, n), A>
  Moved{A, (%en : {Th.Ctx.get(Ctx.cat(xs, G), Nat.add(i, _)) == Some{A} : Maybe<Bk.Term>}; %ec : {_ == Some{A} : Maybe<Bk.Term>}; eg), MS.shift_merge(A, 0n, 1n+i, 0n, n)}

def Ins.get.next(+n: Nat, +j: Nat, +i: Nat, +A: Bk.Term, -X: Bk.Term, -D: List<&2, Bk.Term>, m: Moved<n, j, D, i, Ev.Term.shift.at(Nat.is_lt(i, j), i, n), A>) -> Moved<n, 1n+j, Con{X, D}, 1n+i, Ev.Term.shift.at(Nat.is_lt(1n+i, 1n+j), 1n+i, n), A>:
  match m:
    case Moved{+B, eg, es}:
      %at_succ(Nat.is_lt(i, j), i, n) : Moved<n, 1n+j, Con{X, D}, 1n+i, _, A>
      Moved{B, eg, (
        %shift_up(A, 1n+i) : {Ev.Term.shift(_, n, 1n+j) == Ev.Term.shift(B, 2n+Ev.Term.shift.at(Nat.is_lt(i, j), i, n), 0n) : Bk.Term}
        %shift_up(B, 1n+Ev.Term.shift.at(Nat.is_lt(i, j), i, n)) : {Ev.Term.shift(Th.Term.up(Ev.Term.shift(A, 1n+i, 0n)), n, 1n+j) == _ : Bk.Term}
        %es : {Ev.Term.shift(Th.Term.up(Ev.Term.shift(A, 1n+i, 0n)), n, 1n+j) == Th.Term.up(_) : Bk.Term}
        up_shift(Ev.Term.shift(A, 1n+i, 0n), n, j)
      )}

def zero_succ(-G: Type, -k: Nat, -j: Nat, e: {k == 0n : Nat}, h: {k == 1n+j : Nat}) -> G:
  K.ff(G, Equal.cong(Nat, Bool, m => Nat.is_lt(0n, m), 0n, 1n+j, Equal.trans(Nat, 0n, k, 1n+j, Equal.sym(Nat, k, 0n, e), h)))

# the type of a variable of G is its type in D, moved as the variable is
def Ins.get(+n: Nat, -k: Nat, -G: List<&2, Bk.Term>, -D: List<&2, Bk.Term>, w: Ins<n, k, G, D>, i: Nat, +A: Bk.Term, eg: {Th.Ctx.get(G, i) == Some{A} : Maybe<Bk.Term>}, k1: Nat, e1: {k == k1 : Nat}) -> Moved<n, k1, D, i, Ev.Term.shift.at(Nat.is_lt(i, k1), i, n), A>:
  match w i k1:
    case Ins.here{+xs, ek, en, eD} +i 0n:
      %Equal.sym(List<&2, Bk.Term>, D, Ctx.cat(xs, G), eD) : Moved<n, 0n, _, i, Ev.Term.shift.at(Nat.is_lt(i, 0n), i, n), A>
      Ins.get.here(n, i, A, xs, G, en, get_cat(xs, G, i), eg)
    case Ins.here{+xs, ek, en, eD} +i 1n++p:
      zero_succ(Moved<n, 1n+p, D, i, Ev.Term.shift.at(Nat.is_lt(i, 1n+p), i, n), A>, k, p, ek, e1)
    case Ins.under{j, X, G2, D2, v, ek, eG, eD} +i 0n:
      zero_succ(Moved<n, 0n, D, i, Ev.Term.shift.at(Nat.is_lt(i, 0n), i, n), A>, k, j, e1, ek)
    case Ins.under{j, +X, G2, D2, v, +ek, eG, eD} 0n 1n++p:
      %Equal.sym(List<&2, Bk.Term>, D, Con{Ev.Term.shift(X, n, j), D2}, eD) : Moved<n, 1n+p, _, 0n, 0n, A>
      %Equal.sym(Nat, j, p, succ_inj(j, p, Equal.trans(Nat, 1n+j, k, 1n+p, Equal.sym(Nat, k, 1n+j, ek), e1))) : Moved<n, 1n+p, Con{Ev.Term.shift(X, n, _), D2}, 0n, 0n, A>
      %some_inj(X, A, (%eG : {Th.Ctx.get(_, 0n) == Some{A} : Maybe<Bk.Term>}; eg)) : Moved<n, 1n+p, Con{Ev.Term.shift(X, n, p), D2}, 0n, 0n, _>
      Moved{Ev.Term.shift(X, n, p), {==}, up_shift(X, n, p)}
    case Ins.under{j, X, G2, D2, v, +ek, eG, eD} 1n++i 1n++p:
      %Equal.sym(List<&2, Bk.Term>, D, Con{Ev.Term.shift(X, n, j), D2}, eD) : Moved<n, 1n+p, _, 1n+i, Ev.Term.shift.at(Nat.is_lt(1n+i, 1n+p), 1n+i, n), A>
      Ins.get.next(n, p, i, A, Ev.Term.shift(X, n, j), D2, Ins.get(n, j, G2, D2, v, i, A, (%eG : {Th.Ctx.get(_, 1n+i) == Some{A} : Maybe<Bk.Term>}; eg), p, succ_inj(j, p, Equal.trans(Nat, 1n+j, k, 1n+p, Equal.sym(Nat, k, 1n+j, ek), e1))))

# Term forms
# ----------

def kindof_shift(q: Bk.Quan, -X: Bk.Term, -n: Nat, -k: Nat) -> {Ev.Term.shift(Th.Term.kindof(q, X), n, k) == Th.Term.kindof(q, Ev.Term.shift(X, n, k)) : Bk.Term}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def add_two(j: Nat) -> {Nat.add(j, 2n) == 2n+j : Nat}:
  match j:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, m => 1n+m, Nat.add(p, 2n), 2n+p, add_two(p))

# the motive of a pair match, moved (Lean: tup_sub)
def at_pair_shift(+r: Bk.Quan, +P: Bk.Term, +n: Nat, +k: Nat) -> {Ev.Term.shift(Th.Term.at_pair(r, P), n, 2n+k) == Th.Term.at_pair(r, Ev.Term.shift(P, n, 1n+k)) : Bk.Term}:
  %MS.shift_shift(P, 2n, 1n, n, k) : {Ev.Term.shift(Th.Term.at_pair(r, P), n, 2n+k) == Ev.Term.subst(_, [Bk.Term.Tup{r, Bk.Term.Var{1n}, Bk.Term.Var{0n}}], 0n) : Bk.Term}
  %Equal.sym(Nat, Nat.add(k, 2n), 2n+k, add_two(k)) : {Ev.Term.shift(Th.Term.at_pair(r, P), n, 2n+k) == Ev.Term.subst(Ev.Term.shift(Ev.Term.shift(P, 2n, 1n), n, 1n+_), [Bk.Term.Tup{r, Bk.Term.Var{1n}, Bk.Term.Var{0n}}], 0n) : Bk.Term}
  MS.shift_inst(Ev.Term.shift(P, 2n, 1n), Bk.Term.Tup{r, Bk.Term.Var{1n}, Bk.Term.Var{0n}}, n, 2n+k)

# Typing
# ------

def typed_shift.var(-ds: List<&2, Bk.Def>, -D: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, +dn: Nat, +dk: Nat, +i: Nat, +A: Bk.Term, m: Moved<dn, dk, D, i, Ev.Term.shift.at(Nat.is_lt(i, dk), i, dn), A>, et: {t == Bk.Term.Var{i} : Bk.Term}, eT: {T == Ev.Term.shift(A, 1n+i, 0n) : Bk.Term}) -> TD.TypedD<ds, D, Ev.Term.shift(t, dn, dk), Ev.Term.shift(T, dn, dk)>:
  match m:
    case Moved{+B, eg, es}:
      TD.TypedD.var{Ev.Term.shift.at(Nat.is_lt(i, dk), i, dn), B, eg, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Var{i}, et), Equal.trans(Bk.Term, Ev.Term.shift(T, dn, dk), Ev.Term.shift(Ev.Term.shift(A, 1n+i, 0n), dn, dk), Ev.Term.shift(B, 1n+Ev.Term.shift.at(Nat.is_lt(i, dk), i, dn), 0n), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), T, Ev.Term.shift(A, 1n+i, 0n), eT), es)}

# a typed term stays typed when its context gets n more variables under its first k (Lean:
# typed_gen, at a renaming)
def typed_shift(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, T>, +dn: Nat, +dk: Nat, -D: List<&2, Bk.Term>, +w: Ins<dn, dk, G, D>) -> TD.TypedD<ds, D, Ev.Term.shift(t, dn, dk), Ev.Term.shift(T, dn, dk)>:
  match p:
    case TD.TypedD.var{+i, +A, +eg, +et, +eT}:
      typed_shift.var(ds, D, t, T, dn, dk, i, A, Ins.get(dn, dk, G, D, w, i, A, eg, dk, {==}), et, eT)
    case TD.TypedD.ref{+k, +n, +D0, +v, +o, +eg, +ec, +et, +eT}:
      TD.TypedD.ref{k, n, D0, v, o, eg, ec, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Ref{k}, et), Equal.trans(Bk.Term, Ev.Term.shift(T, dn, dk), Ev.Term.shift(D0, dn, dk), D0, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), T, D0, eT), Equal.sym(Bk.Term, D0, Ev.Term.shift(D0, dn, dk), MS.closed_up(D0, dn, dk, ec)))}
    case TD.TypedD.ann{+x, +pT, +px, +et}:
      TD.TypedD.ann{Ev.Term.shift(x, dn, dk), typed_shift(ds, G, T, Th.Term.T1(), pT, dn, dk, D, w), typed_shift(ds, G, x, T, px, dn, dk, D, w), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Ann{x, T}, et)}
    case TD.TypedD.lett{Bk.Quan.Q0{}, +v, +V, +f, +pv, +pd, +pf, +et}:
      TD.TypedD.lett{Bk.Quan.Q0{}, Ev.Term.shift(v, dn, dk), Ev.Term.shift(V, dn, dk), Ev.Term.shift(f, dn, 1n+dk), typed_shift(ds, G, v, V, pv, dn, dk, D, w), Unit{}, (%MS.shift_inst(f, v, dn, dk) : TD.TypedD<ds, D, _, Ev.Term.shift(T, dn, dk)>; typed_shift(ds, G, Ev.Term.inst(f, v), T, pf, dn, dk, D, w)), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Let{Bk.Quan.Q0{}, v, f}, et)}
    case TD.TypedD.lett{Bk.Quan.Q1{}, +v, +V, +f, +pv, +pd, +pf, +et}:
      TD.TypedD.lett{Bk.Quan.Q1{}, Ev.Term.shift(v, dn, dk), Ev.Term.shift(V, dn, dk), Ev.Term.shift(f, dn, 1n+dk), typed_shift(ds, G, v, V, pv, dn, dk, D, w), Unit{}, (%MS.shift_inst(f, v, dn, dk) : TD.TypedD<ds, D, _, Ev.Term.shift(T, dn, dk)>; typed_shift(ds, G, Ev.Term.inst(f, v), T, pf, dn, dk, D, w)), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Let{Bk.Quan.Q1{}, v, f}, et)}
    case TD.TypedD.lett{Bk.Quan.Q2{}, +v, +V, +f, +pv, +pd, +pf, +et}:
      TD.TypedD.lett{Bk.Quan.Q2{}, Ev.Term.shift(v, dn, dk), Ev.Term.shift(V, dn, dk), Ev.Term.shift(f, dn, 1n+dk), typed_shift(ds, G, v, V, pv, dn, dk, D, w), typed_shift(ds, G, V, Th.Term.T2(), pd, dn, dk, D, w), (%MS.shift_inst(f, v, dn, dk) : TD.TypedD<ds, D, _, Ev.Term.shift(T, dn, dk)>; typed_shift(ds, G, Ev.Term.inst(f, v), T, pf, dn, dk, D, w)), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Let{Bk.Quan.Q2{}, v, f}, et)}
    case TD.TypedD.typ{+q, +pq, +et, +eT}:
      TD.TypedD.typ{Ev.Term.shift(q, dn, dk), typed_shift(ds, G, q, Bk.Term.Enu{Th.Names.quans()}, pq, dn, dk, D, w), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Typ{q}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), T, Th.Term.T1(), eT)}
    case TD.TypedD.min{+a, +b, +pa, +pb, +et, +eT}:
      TD.TypedD.min{Ev.Term.shift(a, dn, dk), Ev.Term.shift(b, dn, dk), typed_shift(ds, G, a, Bk.Term.Enu{Th.Names.quans()}, pa, dn, dk, D, w), typed_shift(ds, G, b, Bk.Term.Enu{Th.Names.quans()}, pb, dn, dk, D, w), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Min{a, b}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), T, Bk.Term.Enu{Th.Names.quans()}, eT)}
    case TD.TypedD.all{+q, +A, +B, +pA, +pB, +et, +eT}:
      TD.TypedD.all{q, Ev.Term.shift(A, dn, dk), Ev.Term.shift(B, dn, 1n+dk), (%kindof_shift(q, Th.Term.T1(), dn, dk) : TD.TypedD<ds, D, Ev.Term.shift(A, dn, dk), _>; typed_shift(ds, G, A, Th.Term.kindof(q, Th.Term.T1()), pA, dn, dk, D, w)), typed_shift(ds, Con{A, G}, B, Th.Term.T1(), pB, dn, 1n+dk, Con{Ev.Term.shift(A, dn, dk), D}, Ins.under{dk, A, G, D, w, {==}, {==}, {==}}), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.All{q, A, B}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), T, Th.Term.T1(), eT)}
    case TD.TypedD.lam{Bk.Quan.Q0{}, +p, +A, +B, +f, +el, +pd, +pf, +et, +eT}:
      TD.TypedD.lam{Bk.Quan.Q0{}, p, Ev.Term.shift(A, dn, dk), Ev.Term.shift(B, dn, 1n+dk), Ev.Term.shift(f, dn, 1n+dk), el, Unit{}, typed_shift(ds, Con{A, G}, f, B, pf, dn, 1n+dk, Con{Ev.Term.shift(A, dn, dk), D}, Ins.under{dk, A, G, D, w, {==}, {==}, {==}}), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Lam{Bk.Quan.Q0{}, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), T, Bk.Term.All{p, A, B}, eT)}
    case TD.TypedD.lam{Bk.Quan.Q1{}, +p, +A, +B, +f, +el, +pd, +pf, +et, +eT}:
      TD.TypedD.lam{Bk.Quan.Q1{}, p, Ev.Term.shift(A, dn, dk), Ev.Term.shift(B, dn, 1n+dk), Ev.Term.shift(f, dn, 1n+dk), el, Unit{}, typed_shift(ds, Con{A, G}, f, B, pf, dn, 1n+dk, Con{Ev.Term.shift(A, dn, dk), D}, Ins.under{dk, A, G, D, w, {==}, {==}, {==}}), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Lam{Bk.Quan.Q1{}, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), T, Bk.Term.All{p, A, B}, eT)}
    case TD.TypedD.lam{Bk.Quan.Q2{}, +p, +A, +B, +f, +el, +pd, +pf, +et, +eT}:
      TD.TypedD.lam{Bk.Quan.Q2{}, p, Ev.Term.shift(A, dn, dk), Ev.Term.shift(B, dn, 1n+dk), Ev.Term.shift(f, dn, 1n+dk), el, typed_shift(ds, G, A, Th.Term.T2(), pd, dn, dk, D, w), typed_shift(ds, Con{A, G}, f, B, pf, dn, 1n+dk, Con{Ev.Term.shift(A, dn, dk), D}, Ins.under{dk, A, G, D, w, {==}, {==}, {==}}), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Lam{Bk.Quan.Q2{}, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), T, Bk.Term.All{p, A, B}, eT)}
    case TD.TypedD.app{+q, +f, +x, +A, +B, +pf, +px, +et, +eT}:
      TD.TypedD.app{q, Ev.Term.shift(f, dn, dk), Ev.Term.shift(x, dn, dk), Ev.Term.shift(A, dn, dk), Ev.Term.shift(B, dn, 1n+dk), typed_shift(ds, G, f, Bk.Term.All{q, A, B}, pf, dn, dk, D, w), typed_shift(ds, G, x, A, px, dn, dk, D, w), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.App{q, f, x}, et), Equal.trans(Bk.Term, Ev.Term.shift(T, dn, dk), Ev.Term.shift(Ev.Term.inst(B, x), dn, dk), Ev.Term.inst(Ev.Term.shift(B, dn, 1n+dk), Ev.Term.shift(x, dn, dk)), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), T, Ev.Term.inst(B, x), eT), MS.shift_inst(B, x, dn, dk))}
    case TD.TypedD.sig{+q, +A, +B, +g, +pA, +pB, +et, +eT}:
      TD.TypedD.sig{q, Ev.Term.shift(A, dn, dk), Ev.Term.shift(B, dn, 1n+dk), Ev.Term.shift(g, dn, dk), (%kindof_shift(q, Bk.Term.Typ{g}, dn, dk) : TD.TypedD<ds, D, Ev.Term.shift(A, dn, dk), _>; typed_shift(ds, G, A, Th.Term.kindof(q, Bk.Term.Typ{g}), pA, dn, dk, D, w)), (%up_shift(g, dn, dk) : TD.TypedD<ds, Con{Ev.Term.shift(A, dn, dk), D}, Ev.Term.shift(B, dn, 1n+dk), Bk.Term.Typ{_}>; typed_shift(ds, Con{A, G}, B, Bk.Term.Typ{Th.Term.up(g)}, pB, dn, 1n+dk, Con{Ev.Term.shift(A, dn, dk), D}, Ins.under{dk, A, G, D, w, {==}, {==}, {==}})), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Sig{q, A, B}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), T, Bk.Term.Typ{g}, eT)}
    case TD.TypedD.tup{+q, +a, +b, +A, +B, +pa, +pb, +et, +eT}:
      TD.TypedD.tup{q, Ev.Term.shift(a, dn, dk), Ev.Term.shift(b, dn, dk), Ev.Term.shift(A, dn, dk), Ev.Term.shift(B, dn, 1n+dk), typed_shift(ds, G, a, A, pa, dn, dk, D, w), (%MS.shift_inst(B, a, dn, dk) : TD.TypedD<ds, D, Ev.Term.shift(b, dn, dk), _>; typed_shift(ds, G, b, Ev.Term.inst(B, a), pb, dn, dk, D, w)), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Tup{q, a, b}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), T, Bk.Term.Sig{q, A, B}, eT)}
    case TD.TypedD.prj{+q, +r, +h, +A, +B, +P, +el, +ph, +et, +eT}:
      TD.TypedD.prj{q, r, Ev.Term.shift(h, dn, dk), Ev.Term.shift(A, dn, dk), Ev.Term.shift(B, dn, 1n+dk), Ev.Term.shift(P, dn, 1n+dk), el, (%at_pair_shift(r, P, dn, dk) : TD.TypedD<ds, D, Ev.Term.shift(h, dn, dk), Bk.Term.All{Ev.Quan.fld(r, q), Ev.Term.shift(A, dn, dk), Bk.Term.All{q, Ev.Term.shift(B, dn, 1n+dk), _}}>; typed_shift(ds, G, h, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Th.Term.at_pair(r, P)}}, ph, dn, dk, D, w)), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Prj{h}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), T, Bk.Term.All{q, Bk.Term.Sig{r, A, B}, P}, eT)}
    case TD.TypedD.enu{+ks, +et, +eT}:
      TD.TypedD.enu{ks, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Enu{ks}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), T, Th.Term.T2(), eT)}
    case TD.TypedD.lab{+k, +ks, +ek, +et, +eT}:
      TD.TypedD.lab{k, ks, ek, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Lab{k}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), T, Bk.Term.Enu{ks}, eT)}
    case TD.TypedD.mat{+q, +k, +ks, +h, +m, +P, +el, +ek, +ph, +pm, +et, +eT}:
      TD.TypedD.mat{q, k, ks, Ev.Term.shift(h, dn, dk), Ev.Term.shift(m, dn, dk), Ev.Term.shift(P, dn, 1n+dk), el, ek, (%MS.shift_inst(P, Bk.Term.Lab{k}, dn, dk) : TD.TypedD<ds, D, Ev.Term.shift(h, dn, dk), _>; typed_shift(ds, G, h, Ev.Term.inst(P, Bk.Term.Lab{k}), ph, dn, dk, D, w)), typed_shift(ds, G, m, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, k)}, P}, pm, dn, dk, D, w), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Mat{k, h, m}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), T, Bk.Term.All{q, Bk.Term.Enu{ks}, P}, eT)}
    case TD.TypedD.efq{+q, +P, +el, +et, +eT}:
      TD.TypedD.efq{q, Ev.Term.shift(P, dn, 1n+dk), el, Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Efq{}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), T, Bk.Term.All{q, Bk.Term.Enu{Nil{}}, P}, eT)}
    case TD.TypedD.eql{+a, +b, +A, +pA, +pa, +pb, +et, +eT}:
      TD.TypedD.eql{Ev.Term.shift(a, dn, dk), Ev.Term.shift(b, dn, dk), Ev.Term.shift(A, dn, dk), typed_shift(ds, G, A, Th.Term.T1(), pA, dn, dk, D, w), typed_shift(ds, G, a, A, pa, dn, dk, D, w), typed_shift(ds, G, b, A, pb, dn, dk, D, w), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Eql{a, b, A}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), T, Th.Term.T2(), eT)}
    case TD.TypedD.rfl{+a, +b, +A, +c, +et, +eT}:
      TD.TypedD.rfl{Ev.Term.shift(a, dn, dk), Ev.Term.shift(b, dn, dk), Ev.Term.shift(A, dn, dk), TD.ConvD.shift(ds, a, b, c, dn, dk), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Rfl{}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), T, Bk.Term.Eql{a, b, A}, eT)}
    case TD.TypedD.rwt{+e, +P, +f, +a, +b, +A, +pe, +pP, +pt, +pf, +et}:
      TD.TypedD.rwt{Ev.Term.shift(e, dn, dk), Ev.Term.shift(P, dn, 2n+dk), Ev.Term.shift(f, dn, dk), Ev.Term.shift(a, dn, dk), Ev.Term.shift(b, dn, dk), Ev.Term.shift(A, dn, dk), typed_shift(ds, G, e, Bk.Term.Eql{a, b, A}, pe, dn, dk, D, w), (%up_shift(a, dn, dk) : TD.TypedD<ds, Con{Bk.Term.Eql{_, Bk.Term.Var{0n}, Th.Term.up(Ev.Term.shift(A, dn, dk))}, Con{Ev.Term.shift(A, dn, dk), D}}, Ev.Term.shift(P, dn, 2n+dk), Th.Term.T1()>; %up_shift(A, dn, dk) : TD.TypedD<ds, Con{Bk.Term.Eql{Ev.Term.shift(Th.Term.up(a), dn, 1n+dk), Bk.Term.Var{0n}, _}, Con{Ev.Term.shift(A, dn, dk), D}}, Ev.Term.shift(P, dn, 2n+dk), Th.Term.T1()>; typed_shift(ds, Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}}, P, Th.Term.T1(), pP, dn, 2n+dk, Con{Ev.Term.shift(Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, dn, 1n+dk), Con{Ev.Term.shift(A, dn, dk), D}}, Ins.under{1n+dk, Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}, Con{Ev.Term.shift(A, dn, dk), D}, Ins.under{dk, A, G, D, w, {==}, {==}, {==}}, {==}, {==}, {==}})), (%up_shift(e, dn, dk) : TD.FitsD<ds, Ev.Term.inst(Ev.Term.inst(Ev.Term.shift(P, dn, 2n+dk), _), Ev.Term.shift(b, dn, dk)), Ev.Term.shift(T, dn, dk)>; %MS.shift_inst(P, Th.Term.up(e), dn, 1n+dk) : TD.FitsD<ds, Ev.Term.inst(_, Ev.Term.shift(b, dn, dk)), Ev.Term.shift(T, dn, dk)>; %MS.shift_inst(Ev.Term.inst(P, Th.Term.up(e)), b, dn, dk) : TD.FitsD<ds, _, Ev.Term.shift(T, dn, dk)>; TD.FitsD.shift(ds, Ev.Term.inst(Ev.Term.inst(P, Th.Term.up(e)), b), T, pt, dn, dk)), (%MS.shift_inst(P, Bk.Term.Rfl{}, dn, 1n+dk) : TD.TypedD<ds, D, Ev.Term.shift(f, dn, dk), Ev.Term.inst(_, Ev.Term.shift(a, dn, dk))>; %MS.shift_inst(Ev.Term.inst(P, Bk.Term.Rfl{}), a, dn, dk) : TD.TypedD<ds, D, Ev.Term.shift(f, dn, dk), _>; typed_shift(ds, G, f, Ev.Term.inst(Ev.Term.inst(P, Bk.Term.Rfl{}), a), pf, dn, dk, D, w)), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, dn, dk), t, Bk.Term.Rwt{e, P, f}, et)}
    case TD.TypedD.conv{+U, +p2, +c}:
      TD.TypedD.conv{Ev.Term.shift(U, dn, dk), typed_shift(ds, G, t, U, p2, dn, dk, D, w), TD.FitsD.shift(ds, U, T, c, dn, dk)}

# under the variables of more types xs, and under one of the type X
def typed_weak(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, +xs: List<&2, Bk.Term>, p: TD.TypedD<ds, G, t, T>) -> TD.TypedD<ds, Ctx.cat(xs, G), Ev.Term.shift(t, MB.Env.len(xs), 0n), Ev.Term.shift(T, MB.Env.len(xs), 0n)>:
  typed_shift(ds, G, t, T, p, MB.Env.len(xs), 0n, Ctx.cat(xs, G), Ins.here{xs, {==}, {==}, {==}})

def typed_up(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, +X: Bk.Term, p: TD.TypedD<ds, G, t, T>) -> TD.TypedD<ds, Con{X, G}, Th.Term.up(t), Th.Term.up(T)>:
  typed_shift(ds, G, t, T, p, 1n, 0n, Con{X, G}, Ins.here{Con{X, Nil{}}, {==}, {==}, {==}})
