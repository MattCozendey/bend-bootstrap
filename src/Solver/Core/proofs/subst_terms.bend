import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Shared/proofs/kit.bend as K
import ./meaning.bend as Mg
import ./store.bend as Sl
import ../../../Shared/proofs/table.bend as Tb
import ../../../Theory/proofs/act.bend as At
import ../../../Theory/proofs/meta_subst.bend as MS

# Substitutions and what a term has not
# =====================================

# Numbers
# -------

# Terms
# -----

# with no index from d on, a substitution there changes nothing
def subst_low(+T: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat, +h: K.Yes(Mg.is_le.of2(T, d))) -> {T == Ev.Term.subst(T, es, d) : Bk.Term}:
  %K.add.zero(d) : {T == Ev.Term.subst(T, es, _) : Bk.Term}
  MS.closed_subst(T, d, es, 0n, At.loose_closed(T, d, h))
# Terms by their kinds
# --------------------

# one part, but no run of successors; two; three
def One(k: Nat) -> Bool:
  Nat.is_eq(Mg.Form(k), 1n)

def Two(+k: Nat) -> Bool:
  Bool.or(Nat.is_eq(Mg.Form(k), 3n), Nat.is_eq(Mg.Form(k), 4n))

def Three(k: Nat) -> Bool:
  Nat.is_eq(Mg.Form(k), 5n)

def subst1(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -es: List<&2, Bk.Term>, -d: Nat, f: K.Yes(One(k))) -> {Ev.Term.subst(Mg.Made1(N, k, m, a, X), es, d) == Mg.Made1(N, k, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(k), d))) : Bk.Term}:
  Tb.yes(~One, k => {Ev.Term.subst(Mg.Made1(N, k, m, a, X), es, d) == Mg.Made1(N, k, m, a, Ev.Term.subst(X, es, Nat.add(Sl.Dep(k), d))) : Bk.Term}, k, f, m => {==}, ({==}, ({==}, ({==}, Unit{}))))

def loose1(k: Nat, -N: Mg.Names, -m: U32, -a: U32, +X: Bk.Term, f: K.Yes(One(k))) -> {Mg.Term.loose(Mg.Made1(N, k, m, a, X)) == Sl.sub.Dep(X, k) : Nat}:
  Tb.yes(~One, k => {Mg.Term.loose(Mg.Made1(N, k, m, a, X)) == Sl.sub.Dep(X, k) : Nat}, k, f, m => {==}, ({==}, (Equal.sym(Nat, Nat.sub(Mg.Term.loose(X), 0n), Mg.Term.loose(X), K.sub.zero(Mg.Term.loose(X))), (Equal.sym(Nat, Nat.sub(Mg.Term.loose(X), 0n), Mg.Term.loose(X), K.sub.zero(Mg.Term.loose(X))), Unit{}))))

def lacks1(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -i: Nat, f: K.Yes(One(k))) -> {Mg.Term.lacks(Mg.Made1(N, k, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(k), i)) : Bool}:
  Tb.yes(~One, k => {Mg.Term.lacks(Mg.Made1(N, k, m, a, X), i) == Mg.Term.lacks(X, Nat.add(Sl.Dep(k), i)) : Bool}, k, f, m => {==}, ({==}, ({==}, ({==}, Unit{}))))

def below1(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -l: Nat, f: K.Yes(One(k))) -> {Mg.Term.below(Mg.Made1(N, k, m, a, X), l) == Mg.Term.below(X, l) : Bool}:
  Tb.yes(~One, k => {Mg.Term.below(Mg.Made1(N, k, m, a, X), l) == Mg.Term.below(X, l) : Bool}, k, f, m => {==}, ({==}, ({==}, ({==}, Unit{}))))

def subst2(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, -es: List<&2, Bk.Term>, -d: Nat, f: K.Yes(Two(k))) -> {Ev.Term.subst(Mg.Made2(N, k, m, a, X, Y), es, d) == Mg.Made2(N, k, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(k), d))) : Bk.Term}:
  Tb.yes(~Two, k => {Ev.Term.subst(Mg.Made2(N, k, m, a, X, Y), es, d) == Mg.Made2(N, k, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(k), d))) : Bk.Term}, k, f, m => {==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))

def loose2(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, +Y: Bk.Term, f: K.Yes(Two(k))) -> {Mg.Term.loose(Mg.Made2(N, k, m, a, X, Y)) == Nat.max(Mg.Term.loose(X), Sl.sub.Dep(Y, k)) : Nat}:
  +t2 = K.sub.zero(Mg.Term.loose(Y))
  -t1 = Nat.sub(Mg.Term.loose(Y), 0n)
  Tb.yes(~Two, k => {Mg.Term.loose(Mg.Made2(N, k, m, a, X, Y)) == Nat.max(Mg.Term.loose(X), Sl.sub.Dep(Y, k)) : Nat}, k, f, m => {==}, (Equal.cong(Nat, Nat, y => Nat.max(Mg.Term.loose(X), y), Mg.Term.loose(Y), t1, Equal.sym(Nat, t1, Mg.Term.loose(Y), t2)), (Equal.cong(Nat, Nat, y => Nat.max(Mg.Term.loose(X), y), Mg.Term.loose(Y), t1, Equal.sym(Nat, t1, Mg.Term.loose(Y), t2)), (Equal.cong(Nat, Nat, y => Nat.max(Mg.Term.loose(X), y), Mg.Term.loose(Y), t1, Equal.sym(Nat, t1, Mg.Term.loose(Y), t2)), ({==}, (Equal.cong(Nat, Nat, y => Nat.max(Mg.Term.loose(X), y), Mg.Term.loose(Y), t1, Equal.sym(Nat, t1, Mg.Term.loose(Y), t2)), (Equal.cong(Nat, Nat, y => Nat.max(Mg.Term.loose(X), y), Mg.Term.loose(Y), t1, Equal.sym(Nat, t1, Mg.Term.loose(Y), t2)), (Equal.cong(Nat, Nat, y => Nat.max(Mg.Term.loose(X), y), Mg.Term.loose(Y), t1, Equal.sym(Nat, t1, Mg.Term.loose(Y), t2)), ({==}, ({==}, Unit{}))))))))))

def lacks2(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, -i: Nat, f: K.Yes(Two(k))) -> {Mg.Term.lacks(Mg.Made2(N, k, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(k), i))) : Bool}:
  Tb.yes(~Two, k => {Mg.Term.lacks(Mg.Made2(N, k, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(k), i))) : Bool}, k, f, m => {==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))

def below2(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, -l: Nat, f: K.Yes(Two(k))) -> {Mg.Term.below(Mg.Made2(N, k, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}:
  Tb.yes(~Two, k => {Mg.Term.below(Mg.Made2(N, k, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, k, f, m => {==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))

def subst3(k: Nat, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, -es: List<&2, Bk.Term>, -d: Nat, f: K.Yes(Three(k))) -> {Ev.Term.subst(Mg.Made3(k, X, Y, Z), es, d) == Mg.Made3(k, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(k), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}:
  Tb.yes(~Three, k => {Ev.Term.subst(Mg.Made3(k, X, Y, Z), es, d) == Mg.Made3(k, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(k), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, k, f, m => {==}, ({==}, ({==}, Unit{})))

def loose3(k: Nat, -X: Bk.Term, +Y: Bk.Term, -Z: Bk.Term, f: K.Yes(Three(k))) -> {Mg.Term.loose(Mg.Made3(k, X, Y, Z)) == Nat.max(Nat.max(Mg.Term.loose(X), Sl.sub.Dep(Y, k)), Mg.Term.loose(Z)) : Nat}:
  Tb.yes(~Three, k => {Mg.Term.loose(Mg.Made3(k, X, Y, Z)) == Nat.max(Nat.max(Mg.Term.loose(X), Sl.sub.Dep(Y, k)), Mg.Term.loose(Z)) : Nat}, k, f, m => {==}, ({==}, (Equal.cong(Nat, Nat, y => Nat.max(Nat.max(Mg.Term.loose(X), y), Mg.Term.loose(Z)), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y)))), Unit{})))

def lacks3(k: Nat, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, -i: Nat, f: K.Yes(Three(k))) -> {Mg.Term.lacks(Mg.Made3(k, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(k), i)), Mg.Term.lacks(Z, i))) : Bool}:
  Tb.yes(~Three, k => {Mg.Term.lacks(Mg.Made3(k, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(k), i)), Mg.Term.lacks(Z, i))) : Bool}, k, f, m => {==}, ({==}, ({==}, Unit{})))

def below3(k: Nat, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, -l: Nat, f: K.Yes(Three(k))) -> {Mg.Term.below(Mg.Made3(k, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}:
  Tb.yes(~Three, k => {Mg.Term.below(Mg.Made3(k, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, k, f, m => {==}, ({==}, ({==}, Unit{})))
