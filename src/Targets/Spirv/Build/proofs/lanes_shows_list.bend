# lanes: the list of watched frames stays when the lane shows
# ===========================================================
#
# The list is before the nursery and before the old space of the lane, and the records are behind its cells: so no word of the list is new. This gives Same.words for ./lanes_shows_watched.bend, and N.Room.now.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_watch.bend as Wa
import ./lanes_records.bend as Rs
import ./lanes_records_all.bend as Ra
import ./lanes_records_kept.bend as Rk
import ./lanes_shows_holds.bend as Sh
import ./lanes_shows_watched.bend as Sw

# A word before the records
# -------------------------

def far(+j: Nat, +a: Nat, +b: Nat, +l: Gc.Le(1n+b, a)) -> {Nat.is_eq(Nat.add(j, a), b) == False{} : Bool}:
  Wa.ne.above(b, Nat.add(j, a), K.le.trans(1n+b, a, Nat.add(j, a), l, K.le.right(j, a)))

def one.miss(e: Rs.One, +a: Nat, +w: Nt.Wd, +b: Nat, +l: Gc.Le(1n+b, a)) -> Wa.Miss(Rk.One.puts(e, a, w), b):
  match e:
    case Rs.One{True{}, True{}, _, _, _, _, _}:
      (far(1n, a, b, l), (far(3n, a, b, l), (far(4n, a, b, l), (far(5n, a, b, l), (far(0n, a, b, l), Unit{})))))
    case Rs.One{True{}, False{}, _, _, _, _, _}:
      Unit{}
    case Rs.One{False{}, _, _, _, _, _, _}:
      Unit{}

def all.miss(es: Rs.Ones(), +a: Nat, +c: Nat, +m0: H.Mem(), +b: Nat, +l: Gc.Le(1n+b, a)) -> Wa.Miss(Rk.All.puts(es, a, c, m0), b):
  match es:
    case Nil{}:
      Unit{}
    case Con{+e, +rest}:
      +w = Nt.Mem.get(m0, c)
      Sh.miss.two(Rk.One.puts(e, a, w), Rk.All.puts(rest, Rs.Next(e, a), 1n+c, m0), b, one.miss(e, a, w, b, l), all.miss(rest, Rs.Next(e, a), 1n+c, m0, b, K.le.trans(1n+b, a, Rs.Next(e, a), l, Rk.next.le(e, a))))

# LEMMA
def before(+es: Rs.Ones(), +a: Nat, +c: Nat, +m: H.Mem(), +b: Nat, +l: Gc.Le(1n+b, a)) -> {Nt.Mem.get(Ra.All.mem(es, a, c, m, m), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  %Equal.sym(H.Mem(), Ra.All.mem(es, a, c, m, m), S.Puts.on(Rk.All.puts(es, a, c, m), m), Rk.all.is(es, a, c, m, m)) : {Nt.Mem.get(_, b) == Nt.Mem.get(m, b) : Nt.Wd}
  Wa.get.other(Rk.All.puts(es, a, c, m), m, b, all.miss(es, a, c, m, b, l))

def words(n: Nat, +es: Rs.Ones(), +a: Nat, +c: Nat, +m: H.Mem(), +b: Nat, +l: Gc.Le(Nat.add(n, b), a)) -> Sw.Same.words(n, m, Ra.All.mem(es, a, c, m, m), b):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (before(es, a, c, m, b, K.le.trans(1n+b, Nat.add(1n+p, b), a, Li.le([p, b], [], Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Unit{}, {==}), l)),
        words(p, es, a, c, m, 1n+b, K.le.trans(Nat.add(p, 1n+b), Nat.add(1n+p, b), a, Li.le([p, b], [], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Unit{}, {==}), l)))

# The places of the list
# ----------------------

# the n words of the list from the word i on end before the nursery
def place(+base: Nat, +i: Nat, +n: Nat, +l: Gc.Le(960n, base), +le: Gc.Le(Nat.add(n, i), 959n)) -> Gc.Le(Nat.add(n, Nat.add(Nat.sub(base, 959n), i)), base):
  +x = Nat.sub(base, 959n)
  %K.le.sub(959n, base, K.le.trans(959n, 960n, base, {==}, l)) : Gc.Le(Nat.add(n, Nat.add(x, i)), _)
  Li.le([n, x, i], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.k{959n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.k{959n}, Li.E.v{1n}}, (le, Unit{}), {==})

# LAW: hp: the free memory of the lane, behind its watched frames. A new space has the same base
def list(+n: Nat, +es: Rs.Ones(), +hp: Nat, +c: Nat, +m: H.Mem(), +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: Gc.Le(960n, base), +bh: Gc.Le(base, hp), +le: Gc.Le(n, 959n)) ->
  Sw.Same.words(n, m, Ra.All.mem(es, hp, c, m, m), S.Space.watch(S.Space{start, lim, base, old, r, y}, 0n)):
  +a = Nat.add(Nat.sub(base, 959n), 0n)
  words(n, es, hp, c, m, a, K.le.trans(Nat.add(n, a), base, hp, place(base, 0n, n, l, (%Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : Gc.Le(_, 959n); le)), bh))

# LAW
def room(+es: Rs.Ones(), +hp: Nat, +c: Nat, +m: H.Mem(), +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +start2: Nat, +lim2: Nat, +old2: Nat, +r2: Gc.Regs, +y2: S.Lay, +n: Nat, +l: Gc.Le(960n, base), +bh: Gc.Le(base, hp), h: N.Room.now(m, S.Space{start, lim, base, old, r, y}, n)) ->
  N.Room.now(Ra.All.mem(es, hp, c, m, m), S.Space{start2, lim2, base, old2, r2, y2}, n):
  (h0, (+x, (h1, hx))) = h
  +k = Ra.All.mem(es, hp, c, m, m)
  +a = Nat.add(Nat.sub(base, 959n), 0n)
  +b = Nat.add(Nat.sub(base, 959n), 958n)
  +u = K.sub.le(a, 1n)
  +la = K.le.trans(1n+a, base, hp, place(base, 0n, 1n, l, {==}), bh)
  (Equal.trans(Nt.Wd, Nt.Mem.get(k, Nat.sub(a, 1n)), Nt.Mem.get(m, Nat.sub(a, 1n)), Nt.Wd.num{n}, before(es, hp, c, m, Nat.sub(a, 1n), K.le.trans(1n+Nat.sub(a, 1n), 1n+a, hp, u, la)), h0),
    (x, (Equal.trans(Nt.Wd, Nt.Mem.get(k, b), Nt.Mem.get(m, b), Nt.Wd.num{x}, before(es, hp, c, m, b, K.le.trans(1n+b, base, hp, place(base, 958n, 1n, l, {==}), bh)), h1), hx)))
