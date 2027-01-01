# The memory of a stop
# ====================
#
# m: the memory as the first lane has it at its call, c: that of the state. The stop reads m with two changes: the last word of the watched frames is 0, and the words of the checkpoint are those of c. The shown cells are the same in m and c already.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Gm
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_apart.bend as Ap
import ./lanes_ground.bend as Gd
import ./lanes_records_stay.bend as Rs
import ./lanes_rest_room.bend as Rr
import ./lanes_halt_masked.bend as Hm
import ./lanes_halt_settle.bend as Hz
import ./lanes_halts_memory.bend as Om
import ./lanes_halts_trees.bend as Ht

def Mem() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# the last word of the watched frames
def Cap(+base: Nat) -> Nat:
  Nat.add(Nat.sub(base, 959n), 958n)

def Zero(+m: Mem(), +base: Nat) -> Mem():
  Nt.Wds.set(m, Cap(base), Nt.Wd.num{0n})

def Mix(+m: Mem(), +c: Mem(), +base: Nat, +o: Nat, +k: Nat) -> Mem():
  Om.Over(Zero(m, base), c, o, k)

# a cell that is not before the word t
def From(ps: Spots(), +t: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, _}, rest}:
      Gc.And(Gc.Le(t, a), From(rest, t))

def cap.is(+base: Nat, +b: Gc.Le(960n, base)) -> {1n+Cap(base) == base : Nat}:
  +q = Nat.sub(base, 960n)
  %Equal.sym(Nat, Nat.sub(base, 959n), 1n+q, Hz.room.at(base, b)) : {1n+Nat.add(_, 958n) == base : Nat}
  %K.add.comm(958n, 1n+q) : {1n+_ == base : Nat}
  %Equal.sym(Nat, Nat.add(958n, 1n+q), 1n+Nat.add(958n, q), K.add.succ(958n, q)) : {1n+_ == base : Nat}
  K.le.sub(960n, base, b)

def cap.low(+base: Nat, +t: Nat, +b: Gc.Le(960n, base), +l: Gc.Le(base, t)) -> Gc.Le(1n+Cap(base), t):
  %Equal.sym(Nat, 1n+Cap(base), base, cap.is(base, b)) : Gc.Le(_, t)
  l

def set.stay(ps: Spots(), +m: Mem(), +c: Mem(), +x: Nat, +w: Nt.Wd, +f: From(ps, 1n+x), h: N.Stay(ps, m, c)) -> N.Stay(ps, Nt.Wds.set(m, x, w), c):
  match ps f h:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{+l, +r} Tuple{e, more}:
      (Equal.trans(Mem(), Hp.Mem.words(n, Nt.Wds.set(m, x, w), a), Hp.Mem.words(n, m, a), Hp.Mem.words(n, c, a), Ap.set.same(m, x, w, a, n, Inr{l}), e), set.stay(rest, m, c, x, w, r, more))

def real.from(ps: Spots(), +y: Rt.Layout, +t: Nat, +l: Gc.Le(t, Rt.Layout.old(y)), h: N.Shown.real(ps, y)) -> From(ps, t):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{_, +g}, more}:
      (K.le.trans(t, Rt.Layout.old(y), a, l, g), real.from(rest, y, t, l, more))

def side(+j: Nat, +a: Nat, +x: Nat, h: Gc.Alt(Gc.Le(1n+x, a), Gc.Le(Nat.add(j, a), x))) -> Gc.Alt(Gc.Le(Nat.add(j, a), x), Gc.Le(1n+x, a)):
  match h:
    case Inl{l}:
      Inr{l}
    case Inr{r}:
      Inl{r}

def two.stay(ps: Spots(), +m: Mem(), +c: Mem(), +x: Nat, +w: Nt.Wd, +o: Nat, +n: Nat, h: Hp.Spots.apart(ps, x, 1n), g: Hp.Spots.same(ps, Nt.Wds.set(m, x, w), Om.Over(Nt.Wds.set(m, x, w), c, o, n))) -> N.Stay(ps, Om.Over(Nt.Wds.set(m, x, w), c, o, n), m):
  match ps h g:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +j}, +rest} Tuple{u, r} Tuple{e, more}:
      (Equal.trans(Mem(), Hp.Mem.words(j, Om.Over(Nt.Wds.set(m, x, w), c, o, n), a), Hp.Mem.words(j, Nt.Wds.set(m, x, w), a), Hp.Mem.words(j, m, a), e, Ap.set.same(m, x, w, a, j, side(j, a, x, u))), two.stay(rest, m, c, x, w, o, n, r, more))

# what is apart from the word x and from the n words at o has the same words
def same.two(+ps: Spots(), +m: Mem(), +c: Mem(), +x: Nat, +w: Nt.Wd, +o: Nat, +n: Nat, +h: Hp.Spots.apart(ps, x, 1n), +g: Hp.Spots.apart(ps, o, n)) -> Hp.Spots.same(ps, m, Om.Over(Nt.Wds.set(m, x, w), c, o, n)):
  Rs.same(ps, Om.Over(Nt.Wds.set(m, x, w), c, o, n), m, two.stay(ps, m, c, x, w, o, n, h, Om.apart(ps, Nt.Wds.set(m, x, w), c, o, n, g)))

# one word of a list of one spot
def word.same(+m: Mem(), +k: Mem(), +a: Nat, h: Hp.Spots.same([Gc.Spot{a, 1n}], m, k)) -> {Nt.Mem.get(k, a) == Nt.Mem.get(m, a) : Nt.Wd}:
  (e, _) = h
  Gd.point(1n, m, k, a, a, e, K.le.refl(a), K.le.refl(1n+a))

def first.same(+m: Mem(), +k: Mem(), +a: Nat, +n: Nat, h: Hp.Spots.same([Gc.Spot{a, n}], m, k)) -> {Hp.Mem.words(n, k, a) == Hp.Mem.words(n, m, a) : Mem()}:
  (e, _) = h
  e

def list.low(+base: Nat, +b: Gc.Le(960n, base)) -> Gc.Le(Nat.add(25n, Nat.sub(base, 960n)), Cap(base)):
  +q = Nat.sub(base, 960n)
  %Equal.sym(Nat, Nat.sub(base, 959n), 1n+q, Hz.room.at(base, b)) : Gc.Le(Nat.add(25n, q), Nat.add(_, 958n))
  %K.add.comm(958n, 1n+q) : Gc.Le(Nat.add(25n, q), _)
  %Equal.sym(Nat, Nat.add(958n, 1n+q), 1n+Nat.add(958n, q), K.add.succ(958n, q)) : Gc.Le(Nat.add(25n, q), _)
  Hz.mono(25n, 959n, q, {==})

def same.word(+a: Nt.Wd, +b: Nt.Wd, +e: {a == b : Nt.Wd}) -> Hm.Same(a, b):
  (Equal.cong(Nt.Wd, Mem(), w => Nt.Flat.ws(w), a, b, e), Equal.cong(Nt.Wd, Nat, w => Nt.Flat.pages(w), a, b, e))

def shown.same(ps: Spots(), +m: Mem(), +c: Mem(), +k: Mem(), h: N.Stay(ps, m, c), g: N.Stay(ps, k, c)) -> Hp.Spots.same(ps, m, k):
  match ps h g:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{e, r} Tuple{f, t}:
      (Equal.trans(Mem(), Hp.Mem.words(n, k, a), Hp.Mem.words(n, c, a), Hp.Mem.words(n, m, a), f, Equal.sym(Mem(), Hp.Mem.words(n, m, a), Hp.Mem.words(n, c, a), e)), shown.same(rest, m, c, k, r, t))

# LEMMA: the memory of a stop has what the call holds
def like(+y: Rt.Layout, +m: Mem(), +c: Mem(), +k: Nat, +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +r: Gc.Regs, +news: Spots(), +olds: Spots(), +shown: Spots(), +b: Gc.Le(960n, base), +lo: Gc.Le(4n, Cap(base)), +bo: Gc.Le(base, Rt.Layout.old(y)), +p1: Gc.Le(Nat.add(k, Rt.Layout.old(y)), start), +p2: Gc.Le(Nat.add(k, Rt.Layout.old(y)), od),
  +ft: S.Space.fit(y, S.Space{start, lim, base, od, r, S.Lay{news, olds}}), +sr: N.Shown.real(shown, y), +sm: N.Stay(shown, m, c)) -> Ht.Like(base, news, olds, shown, m, Mix(m, c, base, Rt.Layout.old(y), k)):
  +o = Rt.Layout.old(y)
  +x = Cap(base)
  +w = {Nt.Wd.num{0n} : Nt.Wd}
  +q = Nat.sub(base, 960n)
  +cl = {cap.low(base, o, b, bo) : Gc.Le(1n+x, o)}
  +xo = {K.le.trans(x, 1n+x, o, K.le.right(1n, x), cl) : Gc.Le(x, o)}
  +ok = {K.le.right(k, o) : Gc.Le(o, Nat.add(k, o))}
  +ll = {list.low(base, b) : Gc.Le(Nat.add(25n, q), x)}
  +g1 = {Ht.lay.past(y, start, lim, base, od, r, news, olds, x, 1n, K.le.trans(1n+x, o, start, cl, K.le.trans(o, Nat.add(k, o), start, ok, p1)), K.le.trans(1n+x, o, od, cl, K.le.trans(o, Nat.add(k, o), od, ok, p2)), ft) : Gc.And(Hp.Spots.apart(news, x, 1n), Hp.Spots.apart(olds, x, 1n))}
  +g2 = {Ht.lay.past(y, start, lim, base, od, r, news, olds, o, k, p1, p2, ft) : Gc.And(Hp.Spots.apart(news, o, k), Hp.Spots.apart(olds, o, k))}
  +e1 = {word.same(m, Mix(m, c, base, o, k), 1n, same.two([Gc.Spot{1n, 1n}], m, c, x, w, o, k, (Inr{K.le.trans(2n, 4n, x, {==}, lo)}, Unit{}), (Inr{K.le.trans(2n, x, o, K.le.trans(2n, 4n, x, {==}, lo), xo)}, Unit{}))) : {Nt.Mem.get(Mix(m, c, base, o, k), 1n) == Nt.Mem.get(m, 1n) : Nt.Wd}}
  ((b, (first.same(m, Mix(m, c, base, o, k), q, 25n, same.two([Gc.Spot{q, 25n}], m, c, x, w, o, k, (Inr{ll}, Unit{}), (Inr{K.le.trans(Nat.add(25n, q), x, o, ll, xo)}, Unit{}))),
      Equal.trans(Nt.Wd, Nt.Mem.get(Mix(m, c, base, o, k), x), Nt.Mem.get(Zero(m, base), x), w, word.same(Zero(m, base), Mix(m, c, base, o, k), x, Om.apart([Gc.Spot{x, 1n}], Zero(m, base), c, o, k, (Inr{cl}, Unit{}))), Gm.get.same(m, x, w)))),
    (same.word(Nt.Mem.get(Mix(m, c, base, o, k), 1n), Nt.Mem.get(m, 1n), e1),
      (first.same(m, Mix(m, c, base, o, k), 2n, 2n, same.two([Gc.Spot{2n, 2n}], m, c, x, w, o, k, (Inr{lo}, Unit{}), (Inr{K.le.trans(4n, x, o, lo, xo)}, Unit{}))),
        (shown.same(shown, m, c, Mix(m, c, base, o, k), sm, Om.stay(shown, Zero(m, base), c, o, k, set.stay(shown, m, c, x, w, real.from(shown, y, 1n+x, cl, sr), sm))),
          (same.two(news, m, c, x, w, o, k, L.fst(Hp.Spots.apart(news, x, 1n), Hp.Spots.apart(olds, x, 1n), g1), L.fst(Hp.Spots.apart(news, o, k), Hp.Spots.apart(olds, o, k), g2)), same.two(olds, m, c, x, w, o, k, L.snd(Hp.Spots.apart(news, x, 1n), Hp.Spots.apart(olds, x, 1n), g1), L.snd(Hp.Spots.apart(news, o, k), Hp.Spots.apart(olds, o, k), g2)))))))
