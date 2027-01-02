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

def Two.one(k: Nat) -> Bool:
  Two(k)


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
  Tb.yes(~Two.one, k => {Ev.Term.subst(Mg.Made2(N, k, m, a, X, Y), es, d) == Mg.Made2(N, k, m, a, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(k), d))) : Bk.Term}, k, f, m => {==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))
def no(-G: Type, e: {False{} == True{} : Bool}) -> G:
  K.ff(G, e)

def loose2(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, +Y: Bk.Term, f: {Two(k) == True{} : Bool}) -> {Mg.Term.loose(Mg.Made2(N, k, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(k))) : Nat}:
  match k:
    case 0n:
      no({Mg.Term.loose(Mg.Made2(N, 0n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(0n))) : Nat}, f)
    case 1n:
      Equal.cong(Nat, Nat, y => Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
    case 2n:
      Equal.cong(Nat, Nat, y => Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
    case 3n:
      no({Mg.Term.loose(Mg.Made2(N, 3n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(3n))) : Nat}, f)
    case 4n:
      no({Mg.Term.loose(Mg.Made2(N, 4n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(4n))) : Nat}, f)
    case 5n:
      Equal.cong(Nat, Nat, y => Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
    case 6n:
      {==}
    case 7n:
      no({Mg.Term.loose(Mg.Made2(N, 7n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(7n))) : Nat}, f)
    case 8n:
      Equal.cong(Nat, Nat, y => Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
    case 9n:
      no({Mg.Term.loose(Mg.Made2(N, 9n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(9n))) : Nat}, f)
    case 10n:
      no({Mg.Term.loose(Mg.Made2(N, 10n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(10n))) : Nat}, f)
    case 11n:
      Equal.cong(Nat, Nat, y => Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
    case 12n:
      no({Mg.Term.loose(Mg.Made2(N, 12n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(12n))) : Nat}, f)
    case 13n:
      Equal.cong(Nat, Nat, y => Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
    case 14n:
      no({Mg.Term.loose(Mg.Made2(N, 14n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(14n))) : Nat}, f)
    case 15n:
      no({Mg.Term.loose(Mg.Made2(N, 15n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(15n))) : Nat}, f)
    case 16n:
      no({Mg.Term.loose(Mg.Made2(N, 16n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(16n))) : Nat}, f)
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      no({Mg.Term.loose(Mg.Made2(N, 19n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(19n))) : Nat}, f)
    case 20n:
      no({Mg.Term.loose(Mg.Made2(N, 20n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(20n))) : Nat}, f)
    case 21n:
      no({Mg.Term.loose(Mg.Made2(N, 21n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(21n))) : Nat}, f)
    case 22n:
      no({Mg.Term.loose(Mg.Made2(N, 22n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(22n))) : Nat}, f)
    case 23n:
      no({Mg.Term.loose(Mg.Made2(N, 23n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(23n))) : Nat}, f)
    case 24n+j:
      no({Mg.Term.loose(Mg.Made2(N, 24n+j, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(24n+j))) : Nat}, f)

def lacks2(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, -i: Nat, f: {Two(k) == True{} : Bool}) -> {Mg.Term.lacks(Mg.Made2(N, k, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(k), i))) : Bool}:
  match k:
    case 0n:
      no({Mg.Term.lacks(Mg.Made2(N, 0n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(0n), i))) : Bool}, f)
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      no({Mg.Term.lacks(Mg.Made2(N, 3n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(3n), i))) : Bool}, f)
    case 4n:
      no({Mg.Term.lacks(Mg.Made2(N, 4n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(4n), i))) : Bool}, f)
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      no({Mg.Term.lacks(Mg.Made2(N, 7n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(7n), i))) : Bool}, f)
    case 8n:
      {==}
    case 9n:
      no({Mg.Term.lacks(Mg.Made2(N, 9n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(9n), i))) : Bool}, f)
    case 10n:
      no({Mg.Term.lacks(Mg.Made2(N, 10n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(10n), i))) : Bool}, f)
    case 11n:
      {==}
    case 12n:
      no({Mg.Term.lacks(Mg.Made2(N, 12n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(12n), i))) : Bool}, f)
    case 13n:
      {==}
    case 14n:
      no({Mg.Term.lacks(Mg.Made2(N, 14n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(14n), i))) : Bool}, f)
    case 15n:
      no({Mg.Term.lacks(Mg.Made2(N, 15n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(15n), i))) : Bool}, f)
    case 16n:
      no({Mg.Term.lacks(Mg.Made2(N, 16n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(16n), i))) : Bool}, f)
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      no({Mg.Term.lacks(Mg.Made2(N, 19n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(19n), i))) : Bool}, f)
    case 20n:
      no({Mg.Term.lacks(Mg.Made2(N, 20n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(20n), i))) : Bool}, f)
    case 21n:
      no({Mg.Term.lacks(Mg.Made2(N, 21n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(21n), i))) : Bool}, f)
    case 22n:
      no({Mg.Term.lacks(Mg.Made2(N, 22n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(22n), i))) : Bool}, f)
    case 23n:
      no({Mg.Term.lacks(Mg.Made2(N, 23n, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(23n), i))) : Bool}, f)
    case 24n+j:
      no({Mg.Term.lacks(Mg.Made2(N, 24n+j, m, a, X, Y), i) == Bool.and(Mg.Term.lacks(X, i), Mg.Term.lacks(Y, Nat.add(Sl.Dep(24n+j), i))) : Bool}, f)

def below2(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, -l: Nat, f: {Two(k) == True{} : Bool}) -> {Mg.Term.below(Mg.Made2(N, k, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}:
  match k:
    case 0n:
      no({Mg.Term.below(Mg.Made2(N, 0n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      no({Mg.Term.below(Mg.Made2(N, 3n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 4n:
      no({Mg.Term.below(Mg.Made2(N, 4n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      no({Mg.Term.below(Mg.Made2(N, 7n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 8n:
      {==}
    case 9n:
      no({Mg.Term.below(Mg.Made2(N, 9n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 10n:
      no({Mg.Term.below(Mg.Made2(N, 10n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 11n:
      {==}
    case 12n:
      no({Mg.Term.below(Mg.Made2(N, 12n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 13n:
      {==}
    case 14n:
      no({Mg.Term.below(Mg.Made2(N, 14n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 15n:
      no({Mg.Term.below(Mg.Made2(N, 15n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 16n:
      no({Mg.Term.below(Mg.Made2(N, 16n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      no({Mg.Term.below(Mg.Made2(N, 19n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 20n:
      no({Mg.Term.below(Mg.Made2(N, 20n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 21n:
      no({Mg.Term.below(Mg.Made2(N, 21n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 22n:
      no({Mg.Term.below(Mg.Made2(N, 22n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 23n:
      no({Mg.Term.below(Mg.Made2(N, 23n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)
    case 24n+j:
      no({Mg.Term.below(Mg.Made2(N, 24n+j, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f)

def subst3(k: Nat, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, -es: List<&2, Bk.Term>, -d: Nat, f: K.Yes(Three(k))) -> {Ev.Term.subst(Mg.Made3(k, X, Y, Z), es, d) == Mg.Made3(k, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(k), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}:
  Tb.yes(~Three, k => {Ev.Term.subst(Mg.Made3(k, X, Y, Z), es, d) == Mg.Made3(k, Ev.Term.subst(X, es, d), Ev.Term.subst(Y, es, Nat.add(Sl.Dep(k), d)), Ev.Term.subst(Z, es, d)) : Bk.Term}, k, f, m => {==}, ({==}, ({==}, Unit{})))

def loose3(k: Nat, -X: Bk.Term, +Y: Bk.Term, -Z: Bk.Term, f: K.Yes(Three(k))) -> {Mg.Term.loose(Mg.Made3(k, X, Y, Z)) == Nat.max(Nat.max(Mg.Term.loose(X), Sl.sub.Dep(Y, k)), Mg.Term.loose(Z)) : Nat}:
  Tb.yes(~Three, k => {Mg.Term.loose(Mg.Made3(k, X, Y, Z)) == Nat.max(Nat.max(Mg.Term.loose(X), Sl.sub.Dep(Y, k)), Mg.Term.loose(Z)) : Nat}, k, f, m => {==}, ({==}, (Equal.cong(Nat, Nat, y => Nat.max(Nat.max(Mg.Term.loose(X), y), Mg.Term.loose(Z)), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y)))), Unit{})))

def lacks3(k: Nat, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, -i: Nat, f: K.Yes(Three(k))) -> {Mg.Term.lacks(Mg.Made3(k, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(k), i)), Mg.Term.lacks(Z, i))) : Bool}:
  Tb.yes(~Three, k => {Mg.Term.lacks(Mg.Made3(k, X, Y, Z), i) == Bool.and(Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(Y, Nat.add(Sl.Dep(k), i)), Mg.Term.lacks(Z, i))) : Bool}, k, f, m => {==}, ({==}, ({==}, Unit{})))

def below3(k: Nat, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, -l: Nat, f: K.Yes(Three(k))) -> {Mg.Term.below(Mg.Made3(k, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}:
  Tb.yes(~Three, k => {Mg.Term.below(Mg.Made3(k, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, k, f, m => {==}, ({==}, ({==}, Unit{})))
