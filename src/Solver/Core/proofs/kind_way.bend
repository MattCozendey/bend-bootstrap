# The way of a kind
# =================
#
# Each match on the kind of a term goes through a table (S.Kind.way). Here each table is the same as a
# match on the kind as a Nat.

import Base
import ../store.bend as S
import ../eval.bend as E
import ../check.bend as Ch
import ./store_bits.bend as B

# Ch.Check.way, by the kind as a Nat
def Check.old(k: Nat) -> Nat:
  match k:
    case 0n:
      13n
    case 1n:
      14n
    case 2n:
      2n
    case 3n:
      4n
    case 4n:
      14n
    case 5n:
      14n
    case 6n:
      5n
    case 7n:
      8n
    case 8n:
      14n
    case 9n:
      0n
    case 10n:
      7n
    case 11n:
      1n
    case 12n:
      10n
    case 13n:
      3n
    case 14n:
      6n
    case 15n:
      11n
    case 16n:
      4n
    case 17n:
      14n
    case 18n:
      9n
    case 19n:
      14n
    case 20n:
      4n
    case 21n:
      14n
    case 22n:
      12n
    case 23n:
      4n
    case _:
      14n

def check_way(t: U32) -> {Ch.Check.way(S.Ref.kind(t)) == Check.old(U32.to_nat(S.Ref.kind(t))) : Nat}:
  B.eq_kind(+u => Ch.Check.way(u), +n => Check.old(n), t, {==})

# Ch.Infer.way, by the kind as a Nat
def Infer.old(k: Nat) -> Nat:
  match k:
    case 0n:
      11n
    case 1n:
      2n
    case 2n:
      2n
    case 3n:
      1n
    case 4n:
      8n
    case 5n:
      6n
    case 6n:
      12n
    case 7n:
      12n
    case 8n:
      9n
    case 9n:
      12n
    case 10n:
      12n
    case 11n:
      12n
    case 12n:
      11n
    case 13n:
      12n
    case 14n:
      12n
    case 15n:
      11n
    case 16n:
      5n
    case 17n:
      3n
    case 18n:
      12n
    case 19n:
      4n
    case 20n:
      7n
    case 21n:
      10n
    case 22n:
      11n
    case 23n:
      0n
    case _:
      12n

def infer_way(t: U32) -> {Ch.Infer.way(S.Ref.kind(t)) == Infer.old(U32.to_nat(S.Ref.kind(t))) : Nat}:
  B.eq_kind(+u => Ch.Infer.way(u), +n => Infer.old(n), t, {==})

# E.At.way, by the kind as a Nat
def At.old(k: Nat) -> Nat:
  match k:
    case 0n:
      7n
    case 1n:
      7n
    case 2n:
      7n
    case 3n:
      0n
    case 4n:
      2n
    case 5n:
      3n
    case 6n:
      4n
    case 7n:
      5n
    case 8n:
      6n
    case 9n:
      1n
    case 10n:
      1n
    case 11n:
      1n
    case 12n:
      7n
    case 13n:
      7n
    case 14n:
      7n
    case 15n:
      7n
    case 16n:
      7n
    case 17n:
      7n
    case 18n:
      7n
    case 19n:
      7n
    case 20n:
      7n
    case 21n:
      7n
    case 22n:
      7n
    case 23n:
      7n
    case _:
      7n

def at_way(t: U32) -> {E.At.way(S.Ref.kind(t)) == At.old(U32.to_nat(S.Ref.kind(t))) : Nat}:
  B.eq_kind(+u => E.At.way(u), +n => At.old(n), t, {==})

# E.Tree.way, by the kind as a Nat
def Tree.old(k: Nat) -> Nat:
  match k:
    case 0n:
      5n
    case 1n:
      5n
    case 2n:
      1n
    case 3n:
      5n
    case 4n:
      5n
    case 5n:
      5n
    case 6n:
      5n
    case 7n:
      5n
    case 8n:
      5n
    case 9n:
      2n
    case 10n:
      3n
    case 11n:
      0n
    case 12n:
      4n
    case 13n:
      5n
    case 14n:
      5n
    case 15n:
      5n
    case 16n:
      5n
    case 17n:
      5n
    case 18n:
      5n
    case 19n:
      5n
    case 20n:
      5n
    case 21n:
      5n
    case 22n:
      5n
    case 23n:
      5n
    case _:
      5n

def tree_way(t: U32) -> {E.Tree.way(S.Ref.kind(t)) == Tree.old(U32.to_nat(S.Ref.kind(t))) : Nat}:
  B.eq_kind(+u => E.Tree.way(u), +n => Tree.old(n), t, {==})

# E.Shape.of, by the kind as a Nat
def Shape.old(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n:
      2n
    case 2n:
      2n
    case 3n:
      0n
    case 4n:
      0n
    case 5n:
      2n
    case 6n:
      3n
    case 7n:
      9n
    case 8n:
      2n
    case 9n:
      4n
    case 10n:
      5n
    case 11n:
      7n
    case 12n:
      0n
    case 13n:
      2n
    case 14n:
      6n
    case 15n:
      0n
    case 16n:
      0n
    case 17n:
      3n
    case 18n:
      3n
    case 19n:
      5n
    case 20n:
      0n
    case 21n:
      8n
    case 22n:
      0n
    case 23n:
      0n
    case _:
      0n

def shape_way(t: U32) -> {E.Shape.of(S.Ref.kind(t)) == Shape.old(U32.to_nat(S.Ref.kind(t))) : Nat}:
  B.eq_kind(+u => E.Shape.of(u), +n => Shape.old(n), t, {==})
