# The values of the call in the memory of a stop
# ==============================================
#
# m: the memory as the lane has it at its call, k: one with the same cells, where the last word of the watched frames is 0. What the call holds and what the lane watches is the same in k.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Gw
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as Ho
import ./lanes_next_moved.bend as Nx
import ./lanes_ground.bend as Gd
import ./lanes_rest_room.bend as Rr
import ./lanes_halt_masked.bend as Hm
import ./lanes_halt_settle.bend as Hz

def Mem() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Lists() -> Data:
  List<&2, S.Frames()>

# the first word of the frames and the list, and the last word is 0
def Room(+base: Nat, +m: Mem(), +k: Mem()) -> Data:
  Gc.And(Gc.Le(960n, base), Gc.And({Hp.Mem.words(25n, k, Nat.sub(base, 960n)) == Hp.Mem.words(25n, m, Nat.sub(base, 960n)) : Mem()}, {Nt.Mem.get(k, Nat.add(Nat.sub(base, 959n), 958n)) == Nt.Wd.num{0n} : Nt.Wd}))

# what k has of m
def Like(+base: Nat, +news: Spots(), +olds: Spots(), +shown: Spots(), +m: Mem(), +k: Mem()) -> Data:
  Gc.And(Room(base, m, k), Gc.And(Hm.Same(Nt.Mem.get(k, 1n), Nt.Mem.get(m, 1n)), Gc.And({Hp.Mem.words(2n, k, 2n) == Hp.Mem.words(2n, m, 2n) : Mem()}, Gc.And(Hp.Spots.same(shown, m, k), Gc.And(Hp.Spots.same(news, m, k), Hp.Spots.same(olds, m, k))))))

def first(+base: Nat, +m: Mem(), +k: Mem(), +e: {Hp.Mem.words(25n, k, Nat.sub(base, 960n)) == Hp.Mem.words(25n, m, Nat.sub(base, 960n)) : Mem()}) -> {Nt.Mem.get(k, Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n)) == Nt.Mem.get(m, Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n)) : Nt.Wd}:
  +q = Nat.sub(base, 960n)
  %Rr.frame.at(base) : {Nt.Mem.get(k, _) == Nt.Mem.get(m, _) : Nt.Wd}
  Gd.point(25n, m, k, q, q, e, K.le.refl(q), Hz.mono(1n, 25n, q, {==}))

def list(+n: Nat, +base: Nat, +m: Mem(), +k: Mem(), +few: Gc.Le(n, 24n), +b: Gc.Le(960n, base), +e: {Hp.Mem.words(25n, k, Nat.sub(base, 960n)) == Hp.Mem.words(25n, m, Nat.sub(base, 960n)) : Mem()}) -> {Hp.Mem.words(n, k, Nat.add(Nat.sub(base, 959n), 0n)) == Hp.Mem.words(n, m, Nat.add(Nat.sub(base, 959n), 0n)) : Mem()}:
  +q = Nat.sub(base, 960n)
  %Equal.sym(Nat, Nat.add(Nat.sub(base, 959n), 0n), 1n+q, Equal.trans(Nat, Nat.add(Nat.sub(base, 959n), 0n), Nat.sub(base, 959n), 1n+q, K.add.zero(Nat.sub(base, 959n)), Hz.room.at(base, b))) : {Hp.Mem.words(n, k, _) == Hp.Mem.words(n, m, _) : Mem()}
  Gd.part(n, 25n, m, k, q, 1n+q, e, K.le.right(1n, q), (%Equal.sym(Nat, Nat.add(n, 1n+q), 1n+Nat.add(n, q), K.add.succ(n, q)) : Gc.Le(_, Nat.add(25n, q)); Hz.mono(1n+n, 25n, q, few)))

def room.now(+n: Nat, +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +r: Gc.Regs, +ly: S.Lay, +m: Mem(), +k: Mem(), h: N.Room.now(m, S.Space{start, lim, base, o, r, ly}, n), g: Room(base, m, k)) -> N.Room.now(k, S.Space{start, lim, base, o, r, ly}, n):
  (a, (_, (_, (_, +few)))) = h
  (_, (+e, +z)) = g
  (Equal.trans(Nt.Wd, Nt.Mem.get(k, Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n)), Nt.Mem.get(m, Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n)), Nt.Wd.num{n}, first(base, m, k, e), a), (0n, (z, ({==}, few))))

def room.keeps(+start: Nat, +lim: Nat, +base: Nat, +o: Nat, +r: Gc.Regs, +ly: S.Lay, +m: Mem(), +k: Mem(), g: Room(base, m, k)) -> N.Room.keeps(k, S.Space{start, lim, base, o, r, ly}, 0n):
  (_, (_, z)) = g
  z

def holds(+ws: Mem(), +zs: Gc.Tree, +base: Nat, +news: Spots(), +olds: Spots(), +shown: Spots(), +m: Mem(), +k: Mem(), l: Like(base, news, olds, shown, m, k), +f: Ah.Flats(m, N.Pages.most()), h: S.Holds.all(m, S.Lay{news, olds}, shown, zs, ws)) -> S.Holds.all(k, S.Lay{news, olds}, shown, zs, ws):
  (_, (+ar, (+bo, (+s, (+n, +o))))) = l
  Nx.holds.all(m, k, S.Lay{news, olds}, shown, shown, zs, ws, Hz.keeps(m, k, news, olds, shown, bo, s, n, o), Hz.grows(m, k, ar, f), h)

def flats(+base: Nat, +news: Spots(), +olds: Spots(), +shown: Spots(), +m: Mem(), +k: Mem(), l: Like(base, news, olds, shown, m, k), f: Ah.Flats(m, N.Pages.most())) -> Ah.Flats(k, N.Pages.most()):
  (_, (+ar, _)) = l
  Hz.flats(m, k, ar, f)

# LEMMA: the frames xs of the call c with the words ws
def watched(+xs: Lists(), +c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +ws: Mem(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +r: Gc.Regs, +news: Spots(), +olds: Spots(), +shown: Spots(), +m: Mem(), +k: Mem(), +few: Gc.Le(List.length(&2, S.Frames(), xs), 24n), l: Like(base, news, olds, shown, m, k), +f: Ah.Flats(m, N.Pages.most()), +ho: S.Holds.all(m, S.Lay{news, olds}, shown, Ss.Call.trees(c), ws),
  h: N.Watched.at(xs, m, S.Lay{news, olds}, shown, S.Space.watch(S.Space{start, lim, base, od, r, S.Lay{news, olds}}, 0n), N.Call.word(c, ws), List.length(&2, Fl.Frame, S.Call.frames(c)))) -> N.Watched.at(xs, k, S.Lay{news, olds}, shown, S.Space.watch(S.Space{start, lim, base, od, r, S.Lay{news, olds}}, 0n), N.Call.word(c, ws), List.length(&2, Fl.Frame, S.Call.frames(c))):
  ((+b, (+e, _)), (+ar, (+bo, (+s, (+n, +o))))) = l
  Hz.watch(xs, m, k, S.Lay{news, olds}, shown, Nat.add(Nat.sub(base, 959n), 0n), N.Call.word(c, ws), List.length(&2, Fl.Frame, S.Call.frames(c)), Hz.keeps(m, k, news, olds, shown, bo, s, n, o), Hz.grows(m, k, ar, f), Hz.chain(c, good, ws, m, k, news, olds, shown, bo, s, n, o, ho), list(List.length(&2, S.Frames(), xs), base, m, k, few, b, e), h)

# The cells of a lane are past a region before it
# -----------------------------------------------

def fit.le(ps: Spots(), +lo: Nat, +hi: Nat, h: Gc.Spots.fit(ps, lo, hi)) -> Gc.Le(lo, hi):
  match ps h:
    case Nil{} l:
      l
    case Con{Gc.Spot{+b, +j}, +rest} Tuple{_, Tuple{+u, r}}:
      K.le.trans(lo, b, hi, fit.le(rest, lo, b, r), K.le.trans(b, Nat.add(j, b), hi, K.le.right(j, b), u))

def fit.past(ps: Spots(), +lo: Nat, +hi: Nat, +a: Nat, +n: Nat, +t: Gc.Le(Nat.add(n, a), lo), h: Gc.Spots.fit(ps, lo, hi)) -> Hp.Spots.apart(ps, a, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+b, +j}, +rest} Tuple{_, Tuple{_, +r}}:
      (Inl{K.le.trans(Nat.add(n, a), lo, b, t, fit.le(rest, lo, b, r))}, fit.past(rest, lo, b, a, n, t, r))

# LEMMA
def lay.past(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +od: Nat, r: Gc.Regs, +news: Spots(), +olds: Spots(), +a: Nat, +n: Nat, +t1: Gc.Le(Nat.add(n, a), start), +t2: Gc.Le(Nat.add(n, a), od), h: S.Space.fit(y, S.Space{start, lim, base, od, r, S.Lay{news, olds}})) -> Gc.And(Hp.Spots.apart(news, a, n), Hp.Spots.apart(olds, a, n)):
  match r h:
    case Gc.Regs{+hp, _, +from, +to, +top, _, _, _} Tuple{_, Inl{Tuple{_, Tuple{f, Tuple{_, Tuple{g, _}}}}}}:
      (fit.past(news, start, hp, a, n, t1, f), Gw.old.below(from, to, olds, od, top, g, a, n, t2))
    case Gc.Regs{+hp, _, +from, +to, +top, _, _, _} Tuple{_, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{+e, Tuple{g, _}}}}}}}:
      ((%Equal.sym(Spots(), news, Nil{}, e) : Hp.Spots.apart(_, a, n); Unit{}), Gw.old.below(from, to, olds, od, hp, g, a, n, t2))
