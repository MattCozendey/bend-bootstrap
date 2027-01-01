# Link: the parts of a program
# ============================
#
# The numbers of a program come in parts, and each part starts where the one before it
# ends (Chain). So the bytes that the linker writes part by part are those of one list of
# all numbers, and the sums of the parts are its sizes.

import Base
import ../../shared/bytes.bend as By
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/access.bend as A
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../impl.bend as Lk
import ../../../shared/homes.bend as Hm
import ../numbers.bend as Nb
import ./num_tree.bend as R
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

# FACT: full names
def names(ps: Ps(), +n: Nat, +r: B.Bs(), c: Chain(ps, n), o: Owned(ps)) -> {Lk.Parts.names(ps, Lk.Naming.full{}, r) == B.Then(Nb.Slots.names(Nb.Parts.slots(ps), L.U(n)), r) : B.Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      (e, k) = c
      (os, ok) = o
      %Equal.sym(U32, i, L.U(n), e) : {Lk.Slots.names(ss, _, Lk.Parts.names(rest, Lk.Naming.full{}, r)) == B.Then(Nb.Slots.names(Nb.Slots.of(ss, Nb.Parts.slots(rest)), L.U(n)), r) : B.Bs()}
      %Equal.sym(B.Bs(), Lk.Parts.names(rest, Lk.Naming.full{}, r), B.Then(Nb.Slots.names(Nb.Parts.slots(rest), L.U(Nat.add(n, L.Len(ss)))), r), names(rest, Nat.add(n, L.Len(ss)), r, k, ok)) :
        {Lk.Slots.names(ss, L.U(n), _) == B.Then(Nb.Slots.names(Nb.Slots.of(ss, Nb.Parts.slots(rest)), L.U(n)), r) : B.Bs()}
      L.names(ss, n, Nb.Parts.slots(rest), r, os)

# FACT: short names
def short(ps: Ps(), +n: Nat, +l: Lk.Linked, +r: B.Bs(), c: Chain(ps, n), o: Owned(ps)) -> {Lk.Parts.names(ps, Lk.Naming.short{Lk.Linked.members(l)}, r) == B.Then(Nb.Slots.short(Nb.Parts.slots(ps), L.U(n), l), r) : B.Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      (e, k) = c
      (os, ok) = o
      +q = {Lk.Naming.short{Lk.Linked.members(l)} : Lk.Naming}
      %Equal.sym(U32, i, L.U(n), e) : {Lk.Slots.short(ss, _, Lk.Linked.members(l), Lk.Parts.names(rest, q, r)) == B.Then(Nb.Slots.short(Nb.Slots.of(ss, Nb.Parts.slots(rest)), L.U(n), l), r) : B.Bs()}
      %Equal.sym(B.Bs(), Lk.Parts.names(rest, q, r), B.Then(Nb.Slots.short(Nb.Parts.slots(rest), L.U(Nat.add(n, L.Len(ss))), l), r), short(rest, Nat.add(n, L.Len(ss)), l, r, k, ok)) :
        {Lk.Slots.short(ss, L.U(n), Lk.Linked.members(l), _) == B.Then(Nb.Slots.short(Nb.Slots.of(ss, Nb.Parts.slots(rest)), L.U(n), l), r) : B.Bs()}
      L.short(ss, n, Nb.Parts.slots(rest), l, r, os)

# how many bytes the full names of the parts are
def Exact(ps: Ps()) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{Lk.Part{_, i, ss}, rest}:
      Nat.add(L.Exact(ss, i), Exact(rest))

# FACT
def names.size(ps: Ps(), +n: Nat, c: Chain(ps, n), o: Owned(ps)) -> {B.Size(Nb.Slots.names(Nb.Parts.slots(ps), L.U(n))) == Exact(ps) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      (e, k) = c
      (os, ok) = o
      %Equal.sym(U32, i, L.U(n), e) : {B.Size(Nb.Slots.names(Nb.Slots.of(ss, Nb.Parts.slots(rest)), L.U(n))) == Nat.add(L.Exact(ss, _), Exact(rest)) : Nat}
      %names.size(rest, Nat.add(n, L.Len(ss)), k, ok) : {B.Size(Nb.Slots.names(Nb.Slots.of(ss, Nb.Parts.slots(rest)), L.U(n))) == Nat.add(L.Exact(ss, L.U(n)), _) : Nat}
      L.names.size(ss, n, Nb.Parts.slots(rest), os)

# FACT
def short.size(ps: Ps(), +n: Nat, +l: Lk.Linked, c: Chain(ps, n), o: Owned(ps)) -> {B.Size(Nb.Slots.short(Nb.Parts.slots(ps), L.U(n), l)) == Lk.Parts.short.size(ps, Lk.Linked.members(l)) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      (e, k) = c
      (os, ok) = o
      %Equal.sym(U32, i, L.U(n), e) : {B.Size(Nb.Slots.short(Nb.Slots.of(ss, Nb.Parts.slots(rest)), L.U(n), l)) == Nat.add(Lk.Slots.short.size(ss, _, Lk.Linked.members(l)), Lk.Parts.short.size(rest, Lk.Linked.members(l))) : Nat}
      %short.size(rest, Nat.add(n, L.Len(ss)), l, k, ok) : {B.Size(Nb.Slots.short(Nb.Slots.of(ss, Nb.Parts.slots(rest)), L.U(n), l)) == Nat.add(Lk.Slots.short.size(ss, L.U(n), Lk.Linked.members(l)), _) : Nat}
      L.short.size(ss, n, Nb.Parts.slots(rest), l, os)

# FACT
def code(ps: Ps(), +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +ts: Hm.Homes<Ob.Rows>, +t0: Ob.Rows, +r: B.Bs(), h: Each(ps, ss => C.Slots.All(ss, f => L.Rows(rt, qs, l, ts, t0, f)))) ->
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

# the fields of a sum that speak of the module, but for the names
def Core(s: Lk.Sum) -> Lk.Sum:
  match s:
    case Lk.Sum{z, t, e, _, p, _, _}:
      Lk.Sum{z, t, e, 0, p, 0, 0n}

def Plus(a: Lk.Sum, b: Lk.Sum) -> Lk.Sum:
  match a b:
    case Lk.Sum{z, t, e, _, p, _, _} Lk.Sum{y, u, f, _, q, _, _}:
      Lk.Sum{Nat.add(z, y), Nat.add(t, u), Nat.add(e, f), 0, U32.max(p, q), 0, 0n}

def Zero() -> Lk.Sum:
  Lk.Sum{0n, 0n, 0n, 0, 0, 0, 0n}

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

def sum.eq(-z: Nat, -t: Nat, -e: Nat, -p: U32, -y: Nat, -u: Nat, -f: Nat, -q: U32, hz: {z == y : Nat}, ht: {t == u : Nat}, he: {e == f : Nat}, hp: {p == q : U32}) ->
  {Lk.Sum{z, t, e, 0, p, 0, 0n} == Lk.Sum{y, u, f, 0, q, 0, 0n} : Lk.Sum}:
  %hz : {Lk.Sum{z, t, e, 0, p, 0, 0n} == Lk.Sum{_, u, f, 0, q, 0, 0n} : Lk.Sum}
  %ht : {Lk.Sum{z, t, e, 0, p, 0, 0n} == Lk.Sum{z, _, f, 0, q, 0, 0n} : Lk.Sum}
  %he : {Lk.Sum{z, t, e, 0, p, 0, 0n} == Lk.Sum{z, t, _, 0, q, 0, 0n} : Lk.Sum}
  %hp : {Lk.Sum{z, t, e, 0, p, 0, 0n} == Lk.Sum{z, t, e, 0, _, 0, 0n} : Lk.Sum}
  {==}

def plus.assoc(a: Lk.Sum, b: Lk.Sum, c: Lk.Sum) -> {Plus(Plus(a, b), c) == Plus(a, Plus(b, c)) : Lk.Sum}:
  match a b c:
    case Lk.Sum{+z, +t, +e, _, +p, _, _} Lk.Sum{+y, +u, +f, _, +q, _, _} Lk.Sum{+x, +v, +g, _, +r, _, _}:
      sum.eq(Nat.add(Nat.add(z, y), x), Nat.add(Nat.add(t, u), v), Nat.add(Nat.add(e, f), g), U32.max(U32.max(p, q), r), Nat.add(z, Nat.add(y, x)), Nat.add(t, Nat.add(u, v)), Nat.add(e, Nat.add(f, g)), U32.max(p, U32.max(q, r)),
        K.add.assoc(z, y, x), K.add.assoc(t, u, v), K.add.assoc(e, f, g), L.max.assoc(p, q, r))

def zero.plus(s: Lk.Sum) -> {Plus(Zero(), s) == Core(s) : Lk.Sum}:
  match s:
    case Lk.Sum{+z, +t, +e, _, +p, _, _}:
      sum.eq(z, t, e, U32.max(0, p), z, t, e, p, {==}, {==}, {==}, L.max.zero(p))

def plus.zero(s: Lk.Sum) -> {Plus(s, Zero()) == Core(s) : Lk.Sum}:
  match s:
    case Lk.Sum{+z, +t, +e, _, +p, _, _}:
      sum.eq(Nat.add(z, 0n), Nat.add(t, 0n), Nat.add(e, 0n), U32.max(p, 0), z, t, e, p, K.add.zero(z), K.add.zero(t), K.add.zero(e), Equal.trans(U32, U32.max(p, 0), U32.max(0, p), p, L.max.comm(p, 0), L.max.zero(p)))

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

# the largest type of ns, or x
def top.from(ns: L.Ns(), +x: U32) -> {Nb.Slots.top(ns, x) == U32.max(x, Nb.Slots.top(ns, 0)) : U32}:
  match ns:
    case Nil{}:
      Equal.sym(U32, U32.max(x, 0), x, Equal.trans(U32, U32.max(x, 0), U32.max(0, x), x, L.max.comm(x, 0), L.max.zero(x)))
    case Con{+s, +rest}:
      +t = Nb.Body.type(Nb.Slot.body(s))
      +m = Nb.Slots.top(rest, 0)
      Equal.trans(U32, Nb.Slots.top(rest, U32.max(t, x)), U32.max(U32.max(t, x), m), U32.max(x, Nb.Slots.top(rest, U32.max(t, 0))), top.from(rest, U32.max(t, x)),
        (%Equal.sym(U32, Nb.Slots.top(rest, U32.max(t, 0)), U32.max(U32.max(t, 0), m), top.from(rest, U32.max(t, 0))) : {U32.max(U32.max(t, x), m) == U32.max(x, _) : U32};
         (%Equal.sym(U32, U32.max(t, 0), t, Equal.trans(U32, U32.max(t, 0), U32.max(0, t), t, L.max.comm(t, 0), L.max.zero(t))) : {U32.max(U32.max(t, x), m) == U32.max(x, U32.max(_, m)) : U32};
          (%Equal.sym(U32, U32.max(t, x), U32.max(x, t), L.max.comm(t, x)) : {U32.max(_, m) == U32.max(x, U32.max(t, m)) : U32}; L.max.assoc(x, t, m)))))

# the sum that the numbers ns from n on should have
def Sizes(+ns: L.Ns(), +k: Nat, +n: Nat) -> Lk.Sum:
  Lk.Sum{Nb.Slots.size(ns), B.Size(Nb.Slots.types(ns)), B.Size(L.Up(k, n, Nil{})), 0, Nb.Slots.top(ns, 0), 0, 0n}

def sizes.step(+ss: L.Ss(), +ns: L.Ns(), +j: Nat, +n: Nat, +os: L.Owned(ss)) -> {Plus(Lk.Slots.sum(ss, L.U(n)), Sizes(ns, j, Nat.add(n, L.Len(ss)))) == Sizes(Nb.Slots.of(ss, ns), Nat.add(L.Len(ss), j), n) : Lk.Sum}:
  +m = Nat.add(n, L.Len(ss))
  sum.eq(Nat.add(Lk.Slots.size(ss), Nb.Slots.size(ns)), Nat.add(Lk.Slots.types.size(ss), B.Size(Nb.Slots.types(ns))), Nat.add(Lk.Slots.entries.size(ss, L.U(n)), B.Size(L.Up(j, m, Nil{}))), U32.max(Lk.Slots.top(ss), Nb.Slots.top(ns, 0)),
    Nb.Slots.size(Nb.Slots.of(ss, ns)), B.Size(Nb.Slots.types(Nb.Slots.of(ss, ns))), B.Size(L.Up(Nat.add(L.Len(ss), j), n, Nil{})), Nb.Slots.top(Nb.Slots.of(ss, ns), 0),
    Equal.sym(Nat, Nb.Slots.size(Nb.Slots.of(ss, ns)), Nat.add(Lk.Slots.size(ss), Nb.Slots.size(ns)), L.size(ss, ns, os)),
    Equal.sym(Nat, B.Size(Nb.Slots.types(Nb.Slots.of(ss, ns))), Nat.add(Lk.Slots.types.size(ss), B.Size(Nb.Slots.types(ns))), L.types.size(ss, ns)),
    (%Equal.sym(B.Bs(), L.Up(Nat.add(L.Len(ss), j), n, Nil{}), L.Up(L.Len(ss), n, L.Up(j, m, Nil{})), L.up.add(L.Len(ss), j, n, Nil{})) : {Nat.add(Lk.Slots.entries.size(ss, L.U(n)), B.Size(L.Up(j, m, Nil{}))) == B.Size(_) : Nat};
      Equal.sym(Nat, B.Size(L.Up(L.Len(ss), n, L.Up(j, m, Nil{}))), Nat.add(Lk.Slots.entries.size(ss, L.U(n)), B.Size(L.Up(j, m, Nil{}))), L.entries.size(ss, n, L.Up(j, m, Nil{})))),
    (%Equal.sym(U32, Nb.Slots.top(Nb.Slots.of(ss, ns), 0), Nb.Slots.top(ns, U32.max(Lk.Slots.top(ss), 0)), L.top(ss, ns, 0)) : {U32.max(Lk.Slots.top(ss), Nb.Slots.top(ns, 0)) == _ : U32};
      (%Equal.sym(U32, U32.max(Lk.Slots.top(ss), 0), Lk.Slots.top(ss), Equal.trans(U32, U32.max(Lk.Slots.top(ss), 0), U32.max(0, Lk.Slots.top(ss)), Lk.Slots.top(ss), L.max.comm(Lk.Slots.top(ss), 0), L.max.zero(Lk.Slots.top(ss)))) :
      {U32.max(Lk.Slots.top(ss), Nb.Slots.top(ns, 0)) == Nb.Slots.top(ns, _) : U32};
        Equal.sym(U32, Nb.Slots.top(ns, Lk.Slots.top(ss)), U32.max(Lk.Slots.top(ss), Nb.Slots.top(ns, 0)), top.from(ns, Lk.Slots.top(ss))))))

# FACT: the sum of the parts has the sizes of the bytes
def sizes(ps: Ps(), +n: Nat, c: Chain(ps, n), o: Owned(ps)) -> {Sum(ps) == Sizes(Nb.Parts.slots(ps), Total(ps), n) : Lk.Sum}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      (e, k) = c
      (os, ok) = o
      %Equal.sym(U32, i, L.U(n), e) : {Plus(Lk.Slots.sum(ss, _), Sum(rest)) == Sizes(Nb.Slots.of(ss, Nb.Parts.slots(rest)), Nat.add(L.Len(ss), Total(rest)), n) : Lk.Sum}
      %Equal.sym(Lk.Sum, Sum(rest), Sizes(Nb.Parts.slots(rest), Total(rest), Nat.add(n, L.Len(ss))), sizes(rest, Nat.add(n, L.Len(ss)), k, ok)) :
        {Plus(Lk.Slots.sum(ss, L.U(n)), _) == Sizes(Nb.Slots.of(ss, Nb.Parts.slots(rest)), Nat.add(L.Len(ss), Total(rest)), n) : Lk.Sum}
      sizes.step(ss, Nb.Parts.slots(rest), Total(rest), n, os)

# FACT: how many functions there are
def Fill(ps: Ps()) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{Lk.Part{_, _, ss}, rest}:
      Nat.add(L.Fill(ss), Fill(rest))

def count(ps: Ps()) -> {Nb.Slots.count(Nb.Parts.slots(ps)) == Fill(ps) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, _, +ss}, +rest}:
      %count(rest) : {Nb.Slots.count(Nb.Slots.of(ss, Nb.Parts.slots(rest))) == Nat.add(L.Fill(ss), _) : Nat}
      L.count(ss, Nb.Parts.slots(rest))

# Pages as parts
# --------------

# the first number of the page a, when the pages come after r numbers and have 2^w ones
def At(+r: Nat, +w: Nat, a: Nat) -> Nat:
  Nat.add(r, Q.times2(w, a))

def Lay(r: Nat, w: Nat) -> Lk.Layout:
  Lk.Layout{L.U(r), w}

def lay.at(+r: Nat, +w: Nat, +a: Nat) -> {Lk.Layout.at(Lay(r, w), L.U(a)) == L.U(At(r, w, a)) : U32}:
  %Equal.sym(U32, U32.shln(L.U(a), w), L.U(Q.times2(w, a)), Q.u32.shl(w, a)) : {U32.add(L.U(r), _) == L.U(At(r, w, a)) : U32}
  Su.add(r, Q.times2(w, a))

# m more pages
def at.more(+r: Nat, +w: Nat, +a: Nat, +m: Nat) -> {At(r, w, Nat.add(a, m)) == Nat.add(At(r, w, a), Q.times2(w, m)) : Nat}:
  %Equal.sym(Nat, Q.times2(w, Nat.add(a, m)), Nat.add(Q.times2(w, a), Q.times2(w, m)), A.times2.add(w, a, m)) : {Nat.add(r, _) == Nat.add(At(r, w, a), Q.times2(w, m)) : Nat}
  Equal.sym(Nat, Nat.add(Nat.add(r, Q.times2(w, a)), Q.times2(w, m)), Nat.add(r, Nat.add(Q.times2(w, a), Q.times2(w, m))), K.add.assoc(r, Q.times2(w, a), Q.times2(w, m)))

# no page
def none.parts(d: Nat, -a: U32, -y: Lk.Layout, -r: Ps()) -> {Lk.Pages.parts(d, Lk.Pages.none{}, a, y, r) == r : Ps()}:
  match d:
    case 0n:
      {==}
    case 1n+_:
      {==}

def pair.parts(l: Lk.Pages, h: Lk.Pages, +e: Nat, +a: U32, +y: Lk.Layout, +r: Ps()) -> {Lk.Pages.parts(1n+e, Lk.Pages.pair(l, h), a, y, r) == Lk.Pages.parts(e, l, a, y, Lk.Pages.parts(e, h, U32.add(a, U32.shln(1, e)), y, r)) : Ps()}:
  match l h:
    case Lk.Pages.none{} Lk.Pages.none{}:
      %Equal.sym(Ps(), Lk.Pages.parts(e, Lk.Pages.none{}, U32.add(a, U32.shln(1, e)), y, r), r, none.parts(e, U32.add(a, U32.shln(1, e)), y, r)) : {r == Lk.Pages.parts(e, Lk.Pages.none{}, a, y, _) : Ps()}
      Equal.sym(Ps(), Lk.Pages.parts(e, Lk.Pages.none{}, a, y, r), r, none.parts(e, a, y, r))
    case Lk.Pages.none{} Lk.Pages.page{_, _}:
      {==}
    case Lk.Pages.none{} Lk.Pages.node{_, _, _}:
      {==}
    case Lk.Pages.page{_, _} Lk.Pages.none{}:
      {==}
    case Lk.Pages.page{_, _} Lk.Pages.page{_, _}:
      {==}
    case Lk.Pages.page{_, _} Lk.Pages.node{_, _, _}:
      {==}
    case Lk.Pages.node{_, _, _} Lk.Pages.none{}:
      {==}
    case Lk.Pages.node{_, _, _} Lk.Pages.page{_, _}:
      {==}
    case Lk.Pages.node{_, _, _} Lk.Pages.node{_, _, _}:
      {==}

# the parts of a tree whose first page is a
def Of(+d: Nat, t: Lk.Pages, +a: Nat, +y: Lk.Layout, r: Ps()) -> Ps():
  Lk.Pages.parts(d, t, L.U(a), y, r)

# a good tree of the depth 1 + e: first one side, then the other
def node.parts(+e: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, -deep: Nat, +t: Lk.Pages, +r: Ps(), h: {t == Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)) : Lk.Pages}) ->
  {Of(1n+e, t, a, y, r) == Of(e, Lk.Pages.lo(t), a, y, Of(e, Lk.Pages.hi(t), Nat.add(a, R.Two(e)), y, r)) : Ps()}:
  Equal.trans(Ps(), Lk.Pages.parts(1n+e, t, L.U(a), y, r), Lk.Pages.parts(1n+e, Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)), L.U(a), y, r), Of(e, Lk.Pages.lo(t), a, y, Of(e, Lk.Pages.hi(t), Nat.add(a, R.Two(e)), y, r)),
    Equal.cong(Lk.Pages, Ps(), u => Lk.Pages.parts(1n+e, u, L.U(a), y, r), t, Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)), h),
    (%R.two.after(a, e) : {Lk.Pages.parts(1n+e, Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)), L.U(a), y, r) == Of(e, Lk.Pages.lo(t), a, y, Lk.Pages.parts(e, Lk.Pages.hi(t), _, y, r)) : Ps()};
     pair.parts(Lk.Pages.lo(t), Lk.Pages.hi(t), e, L.U(a), y, r)))
