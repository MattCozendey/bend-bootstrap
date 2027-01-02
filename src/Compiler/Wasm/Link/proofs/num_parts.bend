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
import ../../../../Shared/proofs/sums.bend as Su
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_tree.bend as R
import ./num_cells.bend as C
import ./num_bytes.bend as B
import ./num_slots.bend as L
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/double.bend as Dou
import ./terms.bend as Te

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
      K.P2({i == Su.U(n) : U32}, Chain(rest, Nat.add(n, L.Len(ss))))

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
      -t2 = L.Up(Nat.add(L.Len(ss), Total(rest)), n, r)
      +t1 = L.Up(Total(rest), Nat.add(n, L.Len(ss)), r)
      %Equal.sym(U32, i, Su.U(n), e) : {Lk.Slots.entries(ss, _, Lk.Parts.entries(rest, r)) == t2 : B.Bs()}
      %Equal.sym(B.Bs(), Lk.Parts.entries(rest, r), t1, entries(rest, Nat.add(n, L.Len(ss)), r, k)) : {Lk.Slots.entries(ss, Su.U(n), _) == t2 : B.Bs()}
      %Equal.sym(B.Bs(), t2, L.Up(L.Len(ss), n, t1), L.up.add(L.Len(ss), Total(rest), n, r)) : {Lk.Slots.entries(ss, Su.U(n), t1) == _ : B.Bs()}
      L.entries(ss, n, t1)

# FACT: full names
def names(ps: Ps(), +n: Nat, +r: B.Bs(), c: Chain(ps, n), o: Owned(ps)) -> {Lk.Parts.names(ps, Lk.Naming.full{}, r) == B.Then(Nb.Slots.names(Nb.Parts.slots(ps), Su.U(n)), r) : B.Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      (e, k) = c
      (os, ok) = o
      -t1 = B.Then(Nb.Slots.names(Nb.Slots.of(ss, Nb.Parts.slots(rest)), Su.U(n)), r)
      %Equal.sym(U32, i, Su.U(n), e) : {Lk.Slots.names(ss, _, Lk.Parts.names(rest, Lk.Naming.full{}, r)) == t1 : B.Bs()}
      %Equal.sym(B.Bs(), Lk.Parts.names(rest, Lk.Naming.full{}, r), B.Then(Nb.Slots.names(Nb.Parts.slots(rest), Su.U(Nat.add(n, L.Len(ss)))), r), names(rest, Nat.add(n, L.Len(ss)), r, k, ok)) :
        {Lk.Slots.names(ss, Su.U(n), _) == t1 : B.Bs()}
      L.names(ss, n, Nb.Parts.slots(rest), r, os)

# FACT: short names
def short(ps: Ps(), +n: Nat, +l: Lk.Linked, +r: B.Bs(), c: Chain(ps, n), o: Owned(ps)) -> {Lk.Parts.names(ps, Lk.Naming.short{Lk.Linked.members(l)}, r) == B.Then(Nb.Slots.short(Nb.Parts.slots(ps), Su.U(n), l), r) : B.Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      (e, k) = c
      (os, ok) = o
      -t1 = B.Then(Nb.Slots.short(Nb.Slots.of(ss, Nb.Parts.slots(rest)), Su.U(n), l), r)
      +q = {Lk.Naming.short{Lk.Linked.members(l)} : Lk.Naming}
      %Equal.sym(U32, i, Su.U(n), e) : {Lk.Slots.short(ss, _, Lk.Linked.members(l), Lk.Parts.names(rest, q, r)) == t1 : B.Bs()}
      %Equal.sym(B.Bs(), Lk.Parts.names(rest, q, r), B.Then(Nb.Slots.short(Nb.Parts.slots(rest), Su.U(Nat.add(n, L.Len(ss))), l), r), short(rest, Nat.add(n, L.Len(ss)), l, r, k, ok)) :
        {Lk.Slots.short(ss, Su.U(n), Lk.Linked.members(l), _) == t1 : B.Bs()}
      L.short(ss, n, Nb.Parts.slots(rest), l, r, os)

# how many bytes the full names of the parts are
def Exact(ps: Ps()) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{Lk.Part{_, i, ss}, rest}:
      Nat.add(L.Exact(ss, i), Exact(rest))

# FACT
def names.size(ps: Ps(), +n: Nat, c: Chain(ps, n), o: Owned(ps)) -> {Sd.Name.len(Nb.Slots.names(Nb.Parts.slots(ps), Su.U(n))) == Exact(ps) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      (e, k) = c
      (os, ok) = o
      -t1 = Nb.Slots.names(Nb.Slots.of(ss, Nb.Parts.slots(rest)), Su.U(n))
      %Equal.sym(U32, i, Su.U(n), e) : {Sd.Name.len(t1) == Nat.add(L.Exact(ss, _), Exact(rest)) : Nat}
      %names.size(rest, Nat.add(n, L.Len(ss)), k, ok) : {Sd.Name.len(t1) == Nat.add(L.Exact(ss, Su.U(n)), _) : Nat}
      L.names.size(ss, n, Nb.Parts.slots(rest), os)

# FACT
def short.size(ps: Ps(), +n: Nat, +l: Lk.Linked, c: Chain(ps, n), o: Owned(ps)) -> {Sd.Name.len(Nb.Slots.short(Nb.Parts.slots(ps), Su.U(n), l)) == Lk.Parts.short.size(ps, Lk.Linked.members(l)) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      (e, k) = c
      (os, ok) = o
      -t1 = Nb.Slots.short(Nb.Slots.of(ss, Nb.Parts.slots(rest)), Su.U(n), l)
      %Equal.sym(U32, i, Su.U(n), e) : {Sd.Name.len(t1) == Nat.add(Lk.Slots.short.size(ss, _, Lk.Linked.members(l)), Lk.Parts.short.size(rest, Lk.Linked.members(l))) : Nat}
      %short.size(rest, Nat.add(n, L.Len(ss)), l, k, ok) : {Sd.Name.len(t1) == Nat.add(Lk.Slots.short.size(ss, Su.U(n), Lk.Linked.members(l)), _) : Nat}
      L.short.size(ss, n, Nb.Parts.slots(rest), l, os)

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

# the fields of a sum that speak of the module, but for the names
def Core(s: Lk.Sum) -> Lk.Sum:
  match s:
    case Lk.Sum{z, t, e, _, p, _, _}:
      Lk.Sum{z, t, e, 0, p, 0, 0n}

def Core.sum(l: Lk.Linked) -> Lk.Sum:
  Core(Lk.Total.sum(Lk.Linked.total(l)))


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
  -t1: Lk.Sum = Lk.Sum{z, t, e, 0, p, 0, 0n}
  %hz : {t1 == Lk.Sum{_, u, f, 0, q, 0, 0n} : Lk.Sum}
  %ht : {t1 == Lk.Sum{z, _, f, 0, q, 0, 0n} : Lk.Sum}
  %he : {t1 == Lk.Sum{z, t, _, 0, q, 0, 0n} : Lk.Sum}
  %hp : {t1 == Lk.Sum{z, t, e, 0, _, 0, 0n} : Lk.Sum}
  {==}

def plus.assoc(a: Lk.Sum, b: Lk.Sum, c: Lk.Sum) -> {Plus(Plus(a, b), c) == Plus(a, Plus(b, c)) : Lk.Sum}:
  match a b c:
    case Lk.Sum{+z, +t, +e, _, +p, _, _} Lk.Sum{+y, +u, +f, _, +q, _, _} Lk.Sum{+x, +v, +g, _, +r, _, _}:
      sum.eq(Nat.add(Nat.add(z, y), x), Nat.add(Nat.add(t, u), v), Nat.add(Nat.add(e, f), g), U32.max(U32.max(p, q), r), Nat.add(z, Nat.add(y, x)), Nat.add(t, Nat.add(u, v)), Nat.add(e, Nat.add(f, g)), U32.max(p, U32.max(q, r)),
        K.add.assoc(z, y, x), K.add.assoc(t, u, v), K.add.assoc(e, f, g), L.max.assoc(p, q, r))

def plus.zero(s: Lk.Sum) -> {Plus(s, Zero()) == Core(s) : Lk.Sum}:
  match s:
    case Lk.Sum{+z, +t, +e, _, +p, _, _}:
      sum.eq(Nat.add(z, 0n), Nat.add(t, 0n), Nat.add(e, 0n), U32.max(p, 0), z, t, e, p, K.add.zero(z), K.add.zero(t), K.add.zero(e), (%L.max.zero(p) : {U32.max(p, 0) == _ : U32}; L.max.comm(p, 0)))

def core.plus(a: Lk.Sum, b: Lk.Sum) -> {Core(Plus(a, b)) == Plus(a, b) : Lk.Sum}:
  match a b:
    case Lk.Sum{_, _, _, _, _, _, _} Lk.Sum{_, _, _, _, _, _, _}:
      {==}

# the largest type of ns, or x
def top.from(ns: L.Ns(), +x: U32) -> {Nb.Slots.top(ns, x) == U32.max(x, Nb.Slots.top(ns, 0)) : U32}:
  match ns:
    case Nil{}:
      Equal.sym(U32, U32.max(x, 0), x, (%L.max.zero(x) : {U32.max(x, 0) == _ : U32}; L.max.comm(x, 0)))
    case Con{+s, +rest}:
      +t = Nb.Body.type(Nb.Slot.body(s))
      +m = Nb.Slots.top(rest, 0)
      -t1 = U32.max(U32.max(t, x), m)
      Equal.trans(U32, Nb.Slots.top(rest, U32.max(t, x)), t1, U32.max(x, Nb.Slots.top(rest, U32.max(t, 0))), top.from(rest, U32.max(t, x)),
        (%Equal.sym(U32, Nb.Slots.top(rest, U32.max(t, 0)), U32.max(U32.max(t, 0), m), top.from(rest, U32.max(t, 0))) : {t1 == U32.max(x, _) : U32};
         (%Equal.sym(U32, U32.max(t, 0), t, (%L.max.zero(t) : {U32.max(t, 0) == _ : U32}; L.max.comm(t, 0))) : {t1 == U32.max(x, U32.max(_, m)) : U32};
          (%Equal.sym(U32, U32.max(t, x), U32.max(x, t), L.max.comm(t, x)) : {U32.max(_, m) == U32.max(x, U32.max(t, m)) : U32}; L.max.assoc(x, t, m)))))

# the sum that the numbers ns from n on should have
def Sizes(+ns: L.Ns(), +k: Nat, +n: Nat) -> Lk.Sum:
  Lk.Sum{Nb.Slots.size(ns), Sd.Name.len(Nb.Slots.types(ns)), Sd.Name.len(L.Up(k, n, Nil{})), 0, Nb.Slots.top(ns, 0), 0, 0n}

# FACT: the sum of the parts has the sizes of the bytes
def sizes(ps: Ps(), +n: Nat, c: Chain(ps, n), o: Owned(ps)) -> {Sum(ps) == Sizes(Nb.Parts.slots(ps), Total(ps), n) : Lk.Sum}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      (e, k) = c
      (os, ok) = o
      -t1 = Sizes(Nb.Slots.of(ss, Nb.Parts.slots(rest)), Nat.add(L.Len(ss), Total(rest)), n)
      %Equal.sym(U32, i, Su.U(n), e) : {Plus(Lk.Slots.sum(ss, _), Sum(rest)) == t1 : Lk.Sum}
      %Equal.sym(Lk.Sum, Sum(rest), Sizes(Nb.Parts.slots(rest), Total(rest), Nat.add(n, L.Len(ss))), sizes(rest, Nat.add(n, L.Len(ss)), k, ok)) :
        {Plus(Lk.Slots.sum(ss, Su.U(n)), _) == t1 : Lk.Sum}
      -t7 = Nat.add(Lk.Slots.size(ss), Nb.Slots.size(Nb.Parts.slots(rest)))
      -t5 = Nat.add(Lk.Slots.types.size(ss), Sd.Name.len(Nb.Slots.types(Nb.Parts.slots(rest))))
      -t4 = Nb.Slots.of(ss, Nb.Parts.slots(rest))
      +t1 = Lk.Slots.top(ss)
      -t3 = U32.max(t1, Nb.Slots.top(Nb.Parts.slots(rest), 0))
      +m = Nat.add(n, L.Len(ss))
      +t6 = L.Up(Total(rest), m, Nil{})
      -t2 = Nat.add(Lk.Slots.entries.size(ss, Su.U(n)), Sd.Name.len(t6))
      sum.eq(t7, t5, t2, t3, Nb.Slots.size(t4), Sd.Name.len(Nb.Slots.types(t4)), Sd.Name.len(L.Up(Nat.add(L.Len(ss), Total(rest)), n, Nil{})), Nb.Slots.top(t4, 0), Equal.sym(Nat, Nb.Slots.size(t4), t7, L.size(ss, Nb.Parts.slots(rest), os)), Equal.sym(Nat, Sd.Name.len(Nb.Slots.types(t4)), t5, L.types.size(ss, Nb.Parts.slots(rest))), (%Equal.sym(B.Bs(), L.Up(Nat.add(L.Len(ss), Total(rest)), n, Nil{}), L.Up(L.Len(ss), n, t6), L.up.add(L.Len(ss), Total(rest), n, Nil{})) : {t2 == Sd.Name.len(_) : Nat}; Equal.sym(Nat, Sd.Name.len(L.Up(L.Len(ss), n, t6)), t2, L.entries.size(ss, n, t6))), (%Equal.sym(U32, Nb.Slots.top(t4, 0), Nb.Slots.top(Nb.Parts.slots(rest), U32.max(t1, 0)), L.top(ss, Nb.Parts.slots(rest), 0)) : {t3 == _ : U32}; (%Equal.sym(U32, U32.max(t1, 0), t1, (%L.max.zero(t1) : {U32.max(t1, 0) == _ : U32}; L.max.comm(t1, 0))) : {t3 == Nb.Slots.top(Nb.Parts.slots(rest), _) : U32}; Equal.sym(U32, Nb.Slots.top(Nb.Parts.slots(rest), t1), t3, top.from(Nb.Parts.slots(rest), t1)))))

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
  Lk.Layout{Su.U(r), w}

def lay.at(+r: Nat, +w: Nat, +a: Nat) -> {Lk.Layout.at(Lay(r, w), Su.U(a)) == Su.U(At(r, w, a)) : U32}:
  %Equal.sym(U32, U32.shln(Su.U(a), w), Su.U(Q.times2(w, a)), Q.u32.shl(w, a)) : {U32.add(Su.U(r), _) == Su.U(At(r, w, a)) : U32}
  Su.add(r, Q.times2(w, a))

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
      %Equal.sym(Ps(), Lk.Pages.parts(e, l, U32.add(a, U32.shln(1, e)), y, r), r, none.parts(e, U32.add(a, U32.shln(1, e)), y, r)) : {r == Lk.Pages.parts(e, l, a, y, _) : Ps()}
      Equal.sym(Ps(), Lk.Pages.parts(e, l, a, y, r), r, none.parts(e, a, y, r))
    case _ Lk.Pages.page{_, _}:
      {==}
    case _ Lk.Pages.node{_, _, _}:
      {==}
    case Lk.Pages.page{_, _} Lk.Pages.none{}:
      {==}
    case Lk.Pages.node{_, _, _} Lk.Pages.none{}:
      {==}
# the parts of a tree whose first page is a
def Of(+d: Nat, t: Lk.Pages, +a: Nat, +y: Lk.Layout, r: Ps()) -> Ps():
  Lk.Pages.parts(d, t, Su.U(a), y, r)

# a good tree of the depth 1 + e: first one side, then the other
def node.parts(+e: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, -deep: Nat, +t: Lk.Pages, +r: Ps(), h: {t == Te.pair.lo(t) : Lk.Pages}) ->
  {Of(1n+e, t, a, y, r) == Of(e, Lk.Pages.lo(t), a, y, Of(e, Lk.Pages.hi(t), Nat.add(a, R.Two(e)), y, r)) : Ps()}:
  -t1 = Lk.Pages.parts(1n+e, Te.pair.lo(t), Su.U(a), y, r)
  Equal.trans(Ps(), Lk.Pages.parts(1n+e, t, Su.U(a), y, r), t1, Of(e, Lk.Pages.lo(t), a, y, Of(e, Lk.Pages.hi(t), Nat.add(a, R.Two(e)), y, r)),
    (%h : {Lk.Pages.parts(1n+e, t, Su.U(a), y, r) == Lk.Pages.parts(1n+e, _, Su.U(a), y, r) : Ps()}; {==}),
    (%R.two.after(a, e) : {t1 == Of(e, Lk.Pages.lo(t), a, y, Lk.Pages.parts(e, Lk.Pages.hi(t), _, y, r)) : Ps()};
     pair.parts(Lk.Pages.lo(t), Lk.Pages.hi(t), e, Su.U(a), y, r)))
