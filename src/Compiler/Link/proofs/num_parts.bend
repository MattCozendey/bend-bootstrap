# Link: the parts of a program
# ============================
#
# The numbers of a program come in parts, and each part starts where the one before it
# ends (Chain). So the bytes that the linker writes part by part are those of one list of
# all numbers, and the sums of the parts are its sizes.

import Base
import ../../shared/bytes.bend as By
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_func.bend as F
import ./num_cells.bend as C
import ./num_bytes.bend as B
import ./num_slots.bend as L

def Ps() -> Data:
  List<&2, Lk.Part>

# how many numbers there are
def Total(ps: Ps()) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{Lk.Part{_, _, ss}, rest}:
      Nat.add(L.Len(ss), Total(rest))

# the first part starts at the number n, each other one where the one before it ends
def Chain(ps: Ps(), +n: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Lk.Part{_, i, +ss}, rest}:
      K.P2({i == L.U(n) : U32}, Chain(rest, Nat.add(n, L.Len(ss))))

# p holds of the numbers of each part
def Each(ps: Ps(), -p: L.Ss() -> Data) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Lk.Part{_, _, ss}, rest}:
      K.P2(p(ss), Each(rest, p))

def Owned(ps: Ps()) -> Data:
  Each(ps, ss => L.Owned(ss))

# FACT
def len(ps: Ps()) -> {List.length(&2, Nb.Slot, Nb.Parts.slots(ps)) == Total(ps) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, _, +ss}, +rest}:
      %len(rest) : {List.length(&2, Nb.Slot, Nb.Slots.of(ss, Nb.Parts.slots(rest))) == Nat.add(L.Len(ss), _) : Nat}
      L.of.len(ss, Nb.Parts.slots(rest))

# Bytes
# -----

# FACT
def types(ps: Ps(), +r: B.Bs()) -> {Lk.Parts.types(ps, r) == B.Then(Nb.Slots.types(Nb.Parts.slots(ps)), r) : B.Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, _, +ss}, +rest}:
      %Equal.sym(B.Bs(), Lk.Parts.types(rest, r), B.Then(Nb.Slots.types(Nb.Parts.slots(rest)), r), types(rest, r)) : {Lk.Slots.types(ss, _) == B.Then(Nb.Slots.types(Nb.Slots.of(ss, Nb.Parts.slots(rest))), r) : B.Bs()}
      L.types(ss, Nb.Parts.slots(rest), r)

# FACT
def entries(ps: Ps(), +n: Nat, +r: B.Bs(), c: Chain(ps, n)) -> {Lk.Parts.entries(ps, r) == L.Up(Total(ps), n, r) : B.Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      (e, k) = c
      %Equal.sym(U32, i, L.U(n), e) : {Lk.Slots.entries(ss, _, Lk.Parts.entries(rest, r)) == L.Up(Nat.add(L.Len(ss), Total(rest)), n, r) : B.Bs()}
      %Equal.sym(B.Bs(), Lk.Parts.entries(rest, r), L.Up(Total(rest), Nat.add(n, L.Len(ss)), r), entries(rest, Nat.add(n, L.Len(ss)), r, k)) : {Lk.Slots.entries(ss, L.U(n), _) == L.Up(Nat.add(L.Len(ss), Total(rest)), n, r) : B.Bs()}
      Equal.trans(B.Bs(), Lk.Slots.entries(ss, L.U(n), L.Up(Total(rest), Nat.add(n, L.Len(ss)), r)), L.Up(L.Len(ss), n, L.Up(Total(rest), Nat.add(n, L.Len(ss)), r)), L.Up(Nat.add(L.Len(ss), Total(rest)), n, r), L.entries(ss, n, L.Up(Total(rest), Nat.add(n, L.Len(ss)), r)),
        Equal.sym(B.Bs(), L.Up(Nat.add(L.Len(ss), Total(rest)), n, r), L.Up(L.Len(ss), n, L.Up(Total(rest), Nat.add(n, L.Len(ss)), r)), L.up.add(L.Len(ss), Total(rest), n, r)))

# FACT
def names(ps: Ps(), +n: Nat, +r: B.Bs(), c: Chain(ps, n), o: Owned(ps)) -> {Lk.Parts.names(ps, r) == B.Then(Nb.Slots.names(Nb.Parts.slots(ps), L.U(n)), r) : B.Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      (e, k) = c
      (os, ok) = o
      %Equal.sym(U32, i, L.U(n), e) : {Lk.Slots.names(ss, _, Lk.Parts.names(rest, r)) == B.Then(Nb.Slots.names(Nb.Slots.of(ss, Nb.Parts.slots(rest)), L.U(n)), r) : B.Bs()}
      %Equal.sym(B.Bs(), Lk.Parts.names(rest, r), B.Then(Nb.Slots.names(Nb.Parts.slots(rest), L.U(Nat.add(n, L.Len(ss)))), r), names(rest, Nat.add(n, L.Len(ss)), r, k, ok)) :
        {Lk.Slots.names(ss, L.U(n), _) == B.Then(Nb.Slots.names(Nb.Slots.of(ss, Nb.Parts.slots(rest)), L.U(n)), r) : B.Bs()}
      L.names(ss, n, Nb.Parts.slots(rest), r, os)

# FACT
def code(ps: Ps(), +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +ts: Lk.Homes<Ob.Rows>, +t0: Ob.Rows, +r: B.Bs(), h: Each(ps, ss => C.Slots.All(ss, f => L.Rows(rt, qs, l, ts, t0, f)))) ->
  {Lk.Parts.code(ps, ts, t0, r) == Nb.Slots.code(Nb.Parts.slots(ps), rt, qs, l, r) : B.Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, _, +ss}, +rest}:
      (a, k) = h
      %Equal.sym(B.Bs(), Lk.Parts.code(rest, ts, t0, r), Nb.Slots.code(Nb.Parts.slots(rest), rt, qs, l, r), code(rest, rt, qs, l, ts, t0, r, k)) :
        {Lk.Slots.code(ss, ts, t0, _) == Nb.Slots.code(Nb.Slots.of(ss, Nb.Parts.slots(rest)), rt, qs, l, r) : B.Bs()}
      L.code(ss, Nb.Parts.slots(rest), rt, qs, l, ts, t0, r, a)

# Sums
# ----

# the fields of a sum that speak of the module
def Core(s: Lk.Sum) -> Lk.Sum:
  match s:
    case Lk.Sum{z, t, e, m, p, _, _}:
      Lk.Sum{z, t, e, m, p, 0, 0n}

def Plus(a: Lk.Sum, b: Lk.Sum) -> Lk.Sum:
  match a b:
    case Lk.Sum{z, t, e, m, p, _, _} Lk.Sum{y, u, f, n, q, _, _}:
      Lk.Sum{Nat.add(z, y), Nat.add(t, u), Nat.add(e, f), Nat.add(m, n), U32.max(p, q), 0, 0n}

def Zero() -> Lk.Sum:
  Lk.Sum{0n, 0n, 0n, 0n, 0, 0, 0n}

# the sum of all parts
def Sum(ps: Ps()) -> Lk.Sum:
  match ps:
    case Nil{}:
      Zero()
    case Con{Lk.Part{_, +i, +ss}, rest}:
      Plus(Lk.Slots.sum(ss, i), Sum(rest))

def core.add(a: Lk.Sum, b: Lk.Sum) -> {Core(Lk.Sum.add(a, b)) == Plus(Core(a), Core(b)) : Lk.Sum}:
  match a b:
    case Lk.Sum{_, _, _, _, _, _, _} Lk.Sum{_, _, _, _, _, _, _}:
      {==}

def sum.eq(-z: Nat, -t: Nat, -e: Nat, -m: Nat, -p: U32, -y: Nat, -u: Nat, -f: Nat, -n: Nat, -q: U32, hz: {z == y : Nat}, ht: {t == u : Nat}, he: {e == f : Nat}, hm: {m == n : Nat}, hp: {p == q : U32}) ->
  {Lk.Sum{z, t, e, m, p, 0, 0n} == Lk.Sum{y, u, f, n, q, 0, 0n} : Lk.Sum}:
  %hz : {Lk.Sum{z, t, e, m, p, 0, 0n} == Lk.Sum{_, u, f, n, q, 0, 0n} : Lk.Sum}
  %ht : {Lk.Sum{z, t, e, m, p, 0, 0n} == Lk.Sum{z, _, f, n, q, 0, 0n} : Lk.Sum}
  %he : {Lk.Sum{z, t, e, m, p, 0, 0n} == Lk.Sum{z, t, _, n, q, 0, 0n} : Lk.Sum}
  %hm : {Lk.Sum{z, t, e, m, p, 0, 0n} == Lk.Sum{z, t, e, _, q, 0, 0n} : Lk.Sum}
  %hp : {Lk.Sum{z, t, e, m, p, 0, 0n} == Lk.Sum{z, t, e, m, _, 0, 0n} : Lk.Sum}
  {==}

def plus.assoc(a: Lk.Sum, b: Lk.Sum, c: Lk.Sum) -> {Plus(Plus(a, b), c) == Plus(a, Plus(b, c)) : Lk.Sum}:
  match a b c:
    case Lk.Sum{+z, +t, +e, +m, +p, _, _} Lk.Sum{+y, +u, +f, +n, +q, _, _} Lk.Sum{+x, +v, +g, +o, +r, _, _}:
      sum.eq(Nat.add(Nat.add(z, y), x), Nat.add(Nat.add(t, u), v), Nat.add(Nat.add(e, f), g), Nat.add(Nat.add(m, n), o), U32.max(U32.max(p, q), r), Nat.add(z, Nat.add(y, x)), Nat.add(t, Nat.add(u, v)), Nat.add(e, Nat.add(f, g)), Nat.add(m, Nat.add(n, o)), U32.max(p, U32.max(q, r)),
        K.add.assoc(z, y, x), K.add.assoc(t, u, v), K.add.assoc(e, f, g), K.add.assoc(m, n, o), L.max.assoc(p, q, r))

def zero.plus(s: Lk.Sum) -> {Plus(Zero(), s) == Core(s) : Lk.Sum}:
  match s:
    case Lk.Sum{+z, +t, +e, +m, +p, _, _}:
      sum.eq(z, t, e, m, U32.max(0, p), z, t, e, m, p, {==}, {==}, {==}, {==}, L.max.zero(p))

def plus.zero(s: Lk.Sum) -> {Plus(s, Zero()) == Core(s) : Lk.Sum}:
  match s:
    case Lk.Sum{+z, +t, +e, +m, +p, _, _}:
      sum.eq(Nat.add(z, 0n), Nat.add(t, 0n), Nat.add(e, 0n), Nat.add(m, 0n), U32.max(p, 0), z, t, e, m, p, K.add.zero(z), K.add.zero(t), K.add.zero(e), K.add.zero(m), Equal.trans(U32, U32.max(p, 0), U32.max(0, p), p, L.max.comm(p, 0), L.max.zero(p)))

def core.plus(a: Lk.Sum, b: Lk.Sum) -> {Core(Plus(a, b)) == Plus(a, b) : Lk.Sum}:
  match a b:
    case Lk.Sum{_, _, _, _, _, _, _} Lk.Sum{_, _, _, _, _, _, _}:
      {==}

def core.sum(ps: Ps()) -> {Core(Sum(ps)) == Sum(ps) : Lk.Sum}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      core.plus(Lk.Slots.sum(ss, i), Sum(rest))

def sum.zero(+ps: Ps()) -> {Plus(Zero(), Sum(ps)) == Sum(ps) : Lk.Sum}:
  Equal.trans(Lk.Sum, Plus(Zero(), Sum(ps)), Core(Sum(ps)), Sum(ps), zero.plus(Sum(ps)), core.sum(ps))
