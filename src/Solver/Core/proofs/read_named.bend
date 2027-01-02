import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St

import ./known_terms.bend as Kt

import ./read_rel.bend as Rr
import ./read_freeze.bend as Fz
import ../../../Compiler/Prims/proofs/kit.bend as Pr
import ../../../Shared/proofs/split.bend as By
import ./carry.bend as Ca
import ../../../Shared/proofs/bools.bend as Bo
import ./store_labels.bend as Sstore_

# A name more
# ===========

def Named(+N: Mg.Names, k: Mg.Name) -> Mg.Names:
  List.append(&2, Mg.Name, N, [k])

def Rest(N: Mg.Names) -> Mg.Names:
  match N:
    case Nil{}:
      N
    case Con{_, rest}:
      rest

# The numbers that have a name keep it
# ------------------------------------

# the names of any book are known from the start

# A term
# ------

def len_named(M: Mg.Names, -k: Mg.Name) -> {List.length(&2, Mg.Name, Named(M, k)) == 1n+List.length(&2, Mg.Name, M) : Nat}:
  match M:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %len_named(rest, k) : {1n+List.length(&2, Mg.Name, Named(rest, k)) == 1n+_ : Nat}
      {==}

# the names of a book with one more at the end carry what they say
def carried(-N: Mg.Names, no: St.NamesOk<N>, -k: Mg.Name) -> Ca.Carry<N, Named(N, k), Ca.Kept.all{}>:
  match no:
    case St.NamesOk{+k0, +more, +eq, _, _}:
      Ca.Carry{k0, k0, Kt.append.of2(more), [k], eq, (%Equal.sym(Mg.Names, N, Con{k0, Kt.append.of2(more)}, eq) : {Named(_, k) == Con{k0, Named(Kt.append.of2(more), k)} : Mg.Names}; {==}), Ca.Cutter.same{{==}, {==}}}

def is_named(-N: Mg.Names, +no: St.NamesOk<N>, -k: Mg.Name, -w: Mg.Rows, +t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>) -> Mg.Is<Named(N, k), w, t, T>:
  Ca.carry(N, Named(N, k), Ca.Kept.all{}, carried(N, no, k), no, w, t, T, p, {==})

# The state
# ---------
def has_no(M: Mg.Names, +k: Mg.Name, +j: Mg.Name, +h: K.No(Th.Names.has(M, j)), +e: K.No(Sd.Name.is_eq(k, j))) -> K.No(Th.Names.has(Named(M, k), j)):
  match M:
    case Nil{}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, j), False{}, e) : K.No(Bool.or(_, False{}))
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(x, j), False{}, K.or.l(Sd.Name.is_eq(x, j), Th.Names.has(rest, j), h)) : K.No(Bool.or(_, Th.Names.has(Named(rest, k), j)))
      has_no(rest, k, j, K.or.r(Sd.Name.is_eq(x, j), Th.Names.has(rest, j), h), e)

def differ_named(M: Mg.Names, +k: Mg.Name, d: St.Names.Differ(M), +h: K.No(Th.Names.has(M, k))) -> St.Names.Differ(Named(M, k)):
  match M d:
    case Nil{} _:
      Ar.Both{{==}, Unit{}}
    case Con{+x, +rest} Ar.Both{n, d}:
      Ar.Both{has_no(rest, k, x, n, By.bool.of(Sd.Name.is_eq(k, x), b => K.No(b), e => K.ff(K.No(True{}), (%K.or.l(Sd.Name.is_eq(x, k), Th.Names.has(rest, k), h) : {_ == True{} : Bool}; (%Pr.name.eq(k, x, e) : K.Yes(Sd.Name.is_eq(_, k)); Pr.name.refl(k)))), e => {==})), differ_named(rest, k, d, K.or.r(Sd.Name.is_eq(x, k), Th.Names.has(rest, k), h))}

def solid_named(M: Mg.Names, +k: Mg.Name, +h: K.Yes(St.Names.solid(M)), s: K.Yes(Mg.Name.below(k, 0n))) -> K.Yes(St.Names.solid(Named(M, k))):
  match M:
    case Nil{}:
      K.and.i(Mg.Name.below(k, 0n), True{}, s, {==})
    case Con{+x, +rest}:
      K.and.i(Mg.Name.below(x, 0n), St.Names.solid(Named(rest, k)), K.and.l(Mg.Name.below(x, 0n), St.Names.solid(rest), h), solid_named(rest, k, K.and.r(Mg.Name.below(x, 0n), St.Names.solid(rest), h), s))

def append_assoc(xs: Mg.Names, +ys: Mg.Names, +k: Mg.Name) -> {Named(List.append(&2, Mg.Name, xs, ys), k) == List.append(&2, Mg.Name, xs, Named(ys, k)) : Mg.Names}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %append_assoc(rest, ys, k) : {Con{x, Named(List.append(&2, Mg.Name, rest, ys), k)} == Con{x, _} : Mg.Names}
      {==}

def shut_named(-N: Mg.Names, no: St.NamesOk<N>, -k: Mg.Name) -> {St.Shut(Named(N, k)) == St.Shut(N) : Bool}:
  match no:
    case St.NamesOk{k0, more, eq, _, _}:
      %Equal.sym(Mg.Names, N, Con{k0, Kt.append.of2(more)}, eq) : {St.Shut(Named(_, k)) == St.Shut(_) : Bool}
      {==}

def dep_named(-N: Mg.Names, no: St.NamesOk<N>, -ds: List<&2, Bk.Def>, -k: Mg.Name, -j: Mg.Name, -v: Bk.Term, h: St.Dep<N, ds, j, v>) -> St.Dep<Named(N, k), ds, j, v>:
  match h:
    case St.Dep.is{_, T, _, _}:
      h
    case St.Dep.shut{sh, n, T, u, e}:
      St.Dep.shut{(%Equal.sym(Bool, St.Shut(Named(N, k)), St.Shut(N), shut_named(N, no, k)) : K.Yes(_); sh), n, T, u, e}

def rule_named(-N: Mg.Names, +no: St.NamesOk<N>, -ds: List<&2, Bk.Def>, -k: Mg.Name, -j: Mg.Name, -v: Bk.Term, -f: U32, r: St.RuleOk<N, ds, j, v, f>) -> St.RuleOk<Named(N, k), ds, j, v, f>:
  match r:
    case St.RuleOk.none{_}:
      r
    case St.RuleOk.add{_, _, _}:
      r
    case St.RuleOk.double{_, _, _}:
      r
    case St.RuleOk.cmp{_, _, _}:
      r
    case St.RuleOk.sub{_, _, _}:
      r
    case St.RuleOk.mul{_, _, _, _, T, _}:
      r
    case St.RuleOk.nat{ef, ek, ev, e1, e2, e3}:
      St.RuleOk.nat{ef, ek, ev, dep_named(N, no, ds, k, Mg.Names.go(Kt.Kt.names(), 12n), Kt.Kt.inc(), e1), dep_named(N, no, ds, k, Mg.Names.go(Kt.Kt.names(), 13n), Kt.Kt.step(), e2), dep_named(N, no, ds, k, Mg.Names.go(Kt.Kt.names(), 14n), Kt.Kt.u32(0n), e3)}
    case St.RuleOk.wnat{ef, ek, ev, e1, e2}:
      St.RuleOk.wnat{ef, ek, ev, dep_named(N, no, ds, k, Mg.Names.go(Kt.Kt.names(), 13n), Kt.Kt.step(), e1), dep_named(N, no, ds, k, Mg.Names.go(Kt.Kt.names(), 20n), Kt.Kt.wzero(), e2)}
    case St.RuleOk.divmod{ef, ek, ev, e1}:
      St.RuleOk.divmod{ef, ek, ev, dep_named(N, no, ds, k, Mg.Names.go(Kt.Kt.names(), 23n), Kt.Kt.divgo(), e1)}

def def_named(-N: Mg.Names, +no: St.NamesOk<N>, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -k: Mg.Name, +i: U32, -x: S.Def, o: St.DefOk<N, ds, w, i, x>) -> St.DefOk<Named(N, k), ds, w, i, x>:
  match o:
    case St.DefOk.none{_}:
      o
    case St.DefOk.shut{sh, y, +t, b, f, e, j, +T, v, +hk, nz, pl, gi, gb, gj, pt, ct, nt, op}:
      +p = carried(N, no, k)
      +eg = Equal.sym(Mg.Name, Mg.Names.get(Named(N, k), i), Mg.Names.get(N, i), Ca.get(N, Named(N, k), Ca.Kept.all{}, p, i, hk))
      St.DefOk.shut{(%Equal.sym(Bool, St.Shut(Named(N, k)), St.Shut(N), shut_named(N, no, k)) : K.Yes(_); sh), y, t, b, f, e, j, T, v, Ca.has(N, Named(N, k), Ca.Kept.all{}, p, i, hk), nz, pl,
        (%eg : {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{_, T, v, True{}}} : Maybe<&2, Bk.Def>}; gi),
        (%eg : {Ev.Book.get(ds, _) == Some{Bk.Def{_, T, v, True{}}} : Maybe<Bk.Def>}; gb),
        (%eg : {Lv.Book.index(ds, _) == Some{j} : Maybe<&2, Nat>}; gj),
        is_named(N, no, k, w, t, T, pt), ct, nt, op}
    case St.DefOk.out{kc, +hk, no0}:
      +p = carried(N, no, k)
      St.DefOk.out{Equal.trans(Bool, Mg.Names.cut(Named(N, k), i), Mg.Names.cut(N, i), True{}, Ca.cut(N, Named(N, k), Ca.Kept.all{}, p, i, hk), kc), Ca.has(N, Named(N, k), Ca.Kept.all{}, p, i, hk),
        (%Equal.sym(Mg.Name, Mg.Names.get(Named(N, k), i), Mg.Names.get(N, i), Ca.get(N, Named(N, k), Ca.Kept.all{}, p, i, hk)) : {Ev.Book.get(ds, _) == None{} : Maybe<Bk.Def>}; no0)}
    case St.DefOk.some{y, +t, +b, f, e, j, +T, +v, o, +hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, op, ru}:
      +p = carried(N, no, k)
      +eg = Equal.sym(Mg.Name, Mg.Names.get(Named(N, k), i), Mg.Names.get(N, i), Ca.get(N, Named(N, k), Ca.Kept.all{}, p, i, hk))
      St.DefOk.some{y, t, b, f, e, j, T, v, o, Ca.has(N, Named(N, k), Ca.Kept.all{}, p, i, hk), nz, pl,
        (%eg : {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{_, T, v, o}} : Maybe<&2, Bk.Def>}; gi),
        (%eg : {Ev.Book.get(ds, _) == Some{Bk.Def{_, T, v, o}} : Maybe<Bk.Def>}; gb),
        (%eg : {Lv.Book.index(ds, _) == Some{j} : Maybe<&2, Nat>}; gj),
        is_named(N, no, k, w, t, T, pt), is_named(N, no, k, w, b, v, pb), ct, cv, nt, nb, op, (%eg : St.RuleOk<Named(N, k), ds, _, v, U32.shr(f)>; rule_named(N, no, ds, k, Mg.Names.get(N, i), v, U32.shr(f), ru))}

def defs_named(n: Nat, -N: Mg.Names, +no: St.NamesOk<N>, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -k: Mg.Name, -t: Ar.Tree<S.Def>, o: St.DefsOk(N, ds, w, t, n)) -> St.DefsOk(Named(N, k), ds, w, t, n):
  match n o:
    case 0n _:
      Unit{}
    case 1n++p Ar.Both{q, r}:
      Ar.Both{def_named(N, no, ds, w, k, U.U(p), P.At(S.Def, t, U.U(p)), q), defs_named(p, N, no, ds, w, k, t, r)}

# a tree has one depth
def full_one(-T: Data, a: Nat, b: Nat, t: Ar.Tree<T>, f: P.Full(T, a, t), g: P.Full(T, b, t)) -> {a == b : Nat}:
  match a b t f g:
    case 0n 0n _ _ _:
      {==}
    case 0n 1n++q Ar.Leaf{_} _ g:
      Empty.absurd({0n == 1n+q : Nat}, g)
    case 0n 1n++q Ar.Node{_, _} f _:
      Empty.absurd({0n == 1n+q : Nat}, f)
    case 1n++p +v0 Ar.Leaf{_} f _:
      Empty.absurd({1n+p == v0 : Nat}, f)
    case 1n++p 0n Ar.Node{_, _} _ g:
      Empty.absurd({1n+p == 0n : Nat}, g)
    case 1n++p 1n++q Ar.Node{xs, _} Ar.Both{f, _} Ar.Both{g, _}:
      %full_one(T, p, q, xs, f, g) : {1n+p == 1n+_ : Nat}
      {==}
