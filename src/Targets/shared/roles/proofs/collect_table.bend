# roles: the table of the slots after a collection
# ================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../slots.bend as Ss
import ./slots_table.bend as T
import ./collect_heap.bend as Ch
import ./collect_keeps.bend as Ck

def Ws() -> Data:
  List<&2, Nt.Wd>

# some of the words that a memory still has
def words.part(j: Nat, +k: Nat, +a: Nat, +m: Ws(), +n: Ws(), +e: {Hp.Mem.words(Nat.add(j, k), n, a) == Hp.Mem.words(Nat.add(j, k), m, a) : Ws()}) -> {Hp.Mem.words(k, n, Nat.add(j, a)) == Hp.Mem.words(k, m, Nat.add(j, a)) : Ws()}:
  match j e:
    case 0n e:
      e
    case 1n+(+p) +e:
      %K.add.succ(p, a) : {Hp.Mem.words(k, n, _) == Hp.Mem.words(k, m, _) : Ws()}
      words.part(p, k, 1n+a, m, n, Ch.tail.eq(Nat.add(p, k), m, n, a, e))

def words.start(k: Nat, +l: Nat, +a: Nat, +m: Ws(), +n: Ws(), +e: {Hp.Mem.words(Nat.add(k, l), n, a) == Hp.Mem.words(Nat.add(k, l), m, a) : Ws()}) -> {Hp.Mem.words(k, n, a) == Hp.Mem.words(k, m, a) : Ws()}:
  match k e:
    case 0n _:
      {==}
    case 1n+(+p) +e:
      Me.words.eq(Nt.Mem.get(n, a), Nt.Mem.get(m, a), Hp.Mem.words(p, n, 1n+a), Hp.Mem.words(p, m, 1n+a), Ch.head.eq(Nat.add(p, l), m, n, a, e), words.start(p, l, 1n+a, m, n, Ch.tail.eq(Nat.add(p, l), m, n, a, e)))

# the k words from 2 + j on, before the values
def low.part(+s: Ss.Slots, +m: Ws(), +n: Ws(), +j: Nat, +k: Nat, +le: Sp.Le(Nat.add(k, 2n+j), Ss.Slots.values(s)), +h: Ck.Lows(s, m, n)) -> {Hp.Mem.words(k, n, 2n+j) == Hp.Mem.words(k, m, 2n+j) : Ws()}:
  +v = Ss.Slots.values(s)
  +l = Nat.sub(v, Nat.add(k, 2n+j))
  +e = {K.le.sub(Nat.add(k, 2n+j), v, le) : {Nat.add(Nat.add(k, 2n+j), l) == v : Nat}}
  +two = L.lin([k, j, v], L.C{2n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.V{2n}}], (le, Unit{}), {==})
  +f = {K.le.sub(2n, v, two) : {Nat.add(2n, Nat.sub(v, 2n)) == v : Nat}}
  +q = {L.le.anti(Nat.sub(v, 2n), Nat.add(j, Nat.add(k, l)),
    L.lin([Nat.sub(v, 2n), j, k, l, v], L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{4n}}, L.F{L.V{4n}, L.P{L.P{L.V{2n}, L.P{L.C{2n}, L.V{1n}}}, L.V{3n}}}], (L.le.eq(Nat.add(2n, Nat.sub(v, 2n)), v, f), (L.eq.le(v, Nat.add(Nat.add(k, 2n+j), l), e), Unit{})), {==}),
    L.lin([Nat.sub(v, 2n), j, k, l, v], L.P{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}, L.V{0n}, [L.F{L.V{4n}, L.P{L.C{2n}, L.V{0n}}}, L.F{L.P{L.P{L.V{2n}, L.P{L.C{2n}, L.V{1n}}}, L.V{3n}}, L.V{4n}}], (L.eq.le(v, Nat.add(2n, Nat.sub(v, 2n)), f), (L.le.eq(Nat.add(Nat.add(k, 2n+j), l), v, e), Unit{})), {==})) : {Nat.sub(v, 2n) == Nat.add(j, Nat.add(k, l)) : Nat}}
  +g = {(%q : {Hp.Mem.words(_, n, 2n) == Hp.Mem.words(_, m, 2n) : Ws()}; h) : {Hp.Mem.words(Nat.add(j, Nat.add(k, l)), n, 2n) == Hp.Mem.words(Nat.add(j, Nat.add(k, l)), m, 2n) : Ws()}}
  +p = {words.start(k, l, Nat.add(j, 2n), m, n, words.part(j, Nat.add(k, l), 2n, m, n, g)) : {Hp.Mem.words(k, n, Nat.add(j, 2n)) == Hp.Mem.words(k, m, Nat.add(j, 2n)) : Ws()}}
  %K.add.comm(j, 2n) : {Hp.Mem.words(k, n, _) == Hp.Mem.words(k, m, _) : Ws()}
  p

# LEMMA: a word with a number has the same one
def low.word(+s: Ss.Slots, +m: Ws(), +n: Ws(), +j: Nat, +le: Sp.Le(3n+j, Ss.Slots.values(s)), +h: Ck.Lows(s, m, n)) -> {Nt.Mem.get(n, 2n+j) == Nt.Mem.get(m, 2n+j) : Nt.Wd}:
  Ch.head.eq(0n, m, n, 2n+j, low.part(s, m, n, j, 1n, le, h))

# LEMMA: the slots have the same states, and the values that hold the same trees (Ck.New). a: 2 + j, where the states are
def table.of(+xs: T.Slots(), +j: Nat, +c: Nat, +m: Ws(), +n: Ws(), t: T.Table(xs, m, 2n+j, c), +low: Sp.Le(32n, Nat.add(2n+j, c)), +h: Ck.Lows(Ss.Slots{2n+j, c}, m, n)) -> T.Table(Ch.Moved(xs, n, Nat.add(2n+j, c)), n, 2n+j, c):
  (+us, (+lc, +hs)) = t
  +v = Nat.add(2n+j, c)
  +s = {Ss.Slots{2n+j, c} : Ss.Slots}
  +k = T.Len(xs)
  +e = {Ch.moved.len(xs, n, v) : {T.Len(Ch.Moved(xs, n, v)) == k : Nat}}
  +kv = {L.lin([k, j, c], L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{1n}}, L.V{2n}}, [L.F{L.V{0n}, L.V{2n}}], (lc, Unit{}), {==}) : Sp.Le(Nat.add(k, 2n+j), v)}
  ((%Equal.sym(Nat, T.Len(Ch.Moved(xs, n, v)), k, e) : T.Used(n, _); Equal.trans(Nt.Wd, Nt.Mem.get(n, 31n), Nt.Mem.get(m, 31n), Nt.Wd.num{k}, low.word(s, m, n, 29n, low, h), us)),
    ((%Equal.sym(Nat, T.Len(Ch.Moved(xs, n, v)), k, e) : Sp.Le(_, c); lc), Ch.moved.has(xs, m, n, 2n+j, v, low.part(s, m, n, j, k, kv, h), hs)))

# the same for any address a past the first two words
def table.back(+xs: T.Slots(), +c: Nat, +m: Ws(), +n: Ws(), +a: Nat, +two: Sp.Le(2n, a), t: T.Table(xs, m, a, c), low: Sp.Le(32n, Nat.add(a, c)), h: Ck.Lows(Ss.Slots{a, c}, m, n)) -> T.Table(Ch.Moved(xs, n, Nat.add(a, c)), n, a, c):
  +j = Nat.sub(a, 2n)
  +e = {K.le.sub(2n, a, two) : {2n+j == a : Nat}}
  +o = {Equal.sym(Nat, 2n+j, a, e) : {a == 2n+j : Nat}}
  %e : T.Table(Ch.Moved(xs, n, Nat.add(_, c)), n, _, c)
  table.of(xs, j, c, m, n, (%o : T.Table(xs, m, _, c); t), (%o : Sp.Le(32n, Nat.add(_, c)); low), (%o : Ck.Lows(Ss.Slots{_, c}, m, n); h))
