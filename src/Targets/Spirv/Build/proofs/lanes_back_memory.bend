# The memory of a lane with new counts
# =====================================
#
# Top writes how many frames the lane watches and how many words a collection may keep. LEMMA words of ./lanes_topped.bend takes a memory that has two numbers there before. The first lane that is back at its place knows only that the high
# halves of the two words are 0 (High): other work was in the same words. LEMMA after: what holds then, for a memory m1 of which the buffer has the places ps (./lanes_looks.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/exp.bend as Ex
import ../../Code/impl.bend as Cd
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_watch.bend as Wa
import ./lanes_frame.bend as Fr
import ./lanes_pop.bend as Po
import ./lanes_told.bend as Td
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_note_run.bend as Nr
import ./lanes_top.bend as Tp
import ./lanes_now.bend as Nw
import ../../Link/proofs/ins_step.bend as In
import ../../Link/proofs/grow.bend as Gw
import ./lanes_topped.bend as Td2
import ./lanes_atop.bend as At
import ./lanes_note_law.bend as Nl
import ./lanes_looks.bend as Lk
import ./lanes_sees.bend as Se

def MU() -> Data:
  Maybe<&2, U32>

# the high half of the word k is 0
def High(+v: Mm.Buffers, +k: Nat) -> Data:
  {Me.Read(v, 1, U32.add(Ls.At(k), 1)) == Some{0} : MU()}

# LEMMA: the low half is written, and now the word is the number x
def put(+m: H.Mem(), +k: Nat, +x: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +p: Nat, +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Gc.Le(1n+k, Q.times2(13n, p)), +fx: {N.fits(Nu.n32(), x) == True{} : Bool}, +e: High(v, k), +h: Lw.Words(m, n, ms, v, 1, 0n)) ->
  Lw.Words(Nt.Wds.set(m, k, Nt.Wd.num{x}), n, ms, St.After([St.Store{1, Ls.At(k), U32.from_nat(x)}], v), 1, 0n):
  +j = Ls.At(k)
  +cs = {[St.Store{1, j, U32.from_nat(x)}] : St.Stores()}
  +t = {(Td2.slot(v, k, p, fq, pg, le), Unit{}) : St.There(cs, v)}
  +ne = Ls.at.ne.next(k, Wa.fits31(k, p, fq, Wa.before(k, Q.times2(13n, p), le)))
  Wa.put(m, k, n, ms, cs, v, p, Nt.Wd.num{x}, t, fq, pg, (({==}, Inl{{==}}), Unit{}), le,
    (U32.from_nat(x), (0, (Gw.num.is(Lw.Marked(n, ms), x, fx),
      (Equal.trans(MU(), Me.Read(St.After(cs, v), 1, j), St.Get(cs, v, 1, j), Some{U32.from_nat(x)}, St.get(cs, v, 1, j, t), (%Equal.sym(Bool, U32.is_eq(j, j), True{}, Q.eq.same(j)) : {Bool.pick(MU(), Bool.and(True{}, _), Some{U32.from_nat(x)}, Me.Read(v, 1, j)) == Some{U32.from_nat(x)} : MU()}; {==})),
        Equal.trans(MU(), Me.Read(St.After(cs, v), 1, U32.add(j, 1)), St.Get(cs, v, 1, U32.add(j, 1)), Some{0}, St.get(cs, v, 1, U32.add(j, 1), t), (%Equal.sym(Bool, U32.is_eq(j, U32.add(j, 1)), False{}, ne) : {Bool.pick(MU(), Bool.and(True{}, _), Some{U32.from_nat(x)}, Me.Read(v, 1, U32.add(j, 1))) == Some{0} : MU()}; e)))))), h)

# the write to the count leaves the high half of the other word
def high.late(+v: Mm.Buffers, +b: Nat, +c: Nat, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Td2.Long(b, q), +e: High(v, Td2.Late(b))) -> High(St.After(Td2.one(b, c), v), Td2.Late(b)):
  +i = U32.add(Ls.At(Td2.Late(b)), 1)
  +cs = {Td2.one(b, c) : St.Stores()}
  +t = {(Td2.slot(v, b, q, fq, pg, Td2.long.low(b, q, le)), Unit{}) : St.There(cs, v)}
  +fl = Wa.fits31(Td2.Late(b), q, fq, Wa.before(Td2.Late(b), Q.times2(13n, q), le))
  +fb = Wa.fits31(b, q, fq, Wa.before(b, Q.times2(13n, q), Td2.long.low(b, q, le)))
  Equal.trans(MU(), Me.Read(St.After(cs, v), 1, i), Me.Read(v, 1, i), Some{0}, St.kept(cs, v, 1, i, t, Wa.snd({St.Not(cs, 1, Ls.At(Td2.Late(b))) == True{} : Bool}, {St.Not(cs, 1, i) == True{} : Bool}, Wa.off(cs, b, Td2.Late(b), fb, fl, Wa.ne.above(b, Td2.Late(b), Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{959n}, Li.E.v{0n}}, Unit{}, {==})), (({==}, Inl{{==}}), Unit{})))), e)

def words(+m: H.Mem(), +b: Nat, +c: Nat, +x: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +p: Nat, +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Td2.Long(b, p), +fc: {N.fits(Nu.n32(), c) == True{} : Bool}, +fx: {N.fits(Nu.n32(), x) == True{} : Bool}, +e: High(v, b), +f: High(v, Td2.Late(b)), +h: Lw.Words(m, n, ms, v, 1, 0n)) ->
  Lw.Words(Td2.Mem(m, b, c, x), n, ms, St.After(Td2.Cs(b, c, x), v), 1, 0n):
  +c1 = {Td2.one(b, c) : St.Stores()}
  +t1 = {(Td2.slot(v, b, p, fq, pg, Td2.long.low(b, p, le)), Unit{}) : St.There(c1, v)}
  put(Nt.Wds.set(m, b, Nt.Wd.num{c}), Td2.Late(b), x, n, ms, St.After(c1, v), p, fq, Td.pages(c1, v, p, t1, pg), le, fx, high.late(v, b, c, p, fq, pg, le, f), put(m, b, c, n, ms, v, p, fq, pg, Td2.long.low(b, p, le), fc, e, h))

# The lane at its place
# ---------------------

def Empty.lay() -> S.Lay:
  S.Lay{Nil{}, Nil{}}

# the word of the arrays
def Flat.spot() -> Gc.Spot:
  Gc.Spot{1n, 1n}

# what the lane looks at: the word of the arrays, the bottom frame, the first k watched frames, and the shown cells ks
def Places(+b: Nat, +k: Nat, +ks: H.Spots()) -> H.Spots():
  Con{Flat.spot(), Con{Se.Bottom(), Con{Gc.Spot{1n+b, k}, ks}}}

# the memory before the two writes, and after them
def Seen(+q: Nat, +b: Nat, +k: Nat, +ks: H.Spots(), +m1: H.Mem()) -> H.Mem():
  Lk.Mem(q, Places(b, k, ks), m1)

def Now(+q: Nat, +b: Nat, +k: Nat, +x: Nat, +ks: H.Spots(), +m1: H.Mem()) -> H.Mem():
  Td2.Mem(Seen(q, b, k, ks, m1), b, k, x)

def low.hit(+b: Nat, +k: Nat, +ks: H.Spots()) -> {Lk.Hits(Places(b, k, ks), Nt.Flat.at()) == True{} : Bool}:
  {==}

def grows(+q: Nat, +b: Nat, +k: Nat, +ks: H.Spots(), +m1: H.Mem(), +le: Gc.Le(2n, Q.times2(13n, q))) -> Ah.Grows(m1, Seen(q, b, k, ks, m1)):
  Inl{Lk.get(q, Places(b, k, ks), m1, Nt.Flat.at(), le, low.hit(b, k, ks))}

# all shown cells are among the places
def inside.more(+q: Nat, qs: H.Spots(), +ps: H.Spots(), +x: Gc.Spot, h: Lk.Inside(q, qs, ps)) -> Lk.Inside(q, qs, Con{x, ps}):
  match qs x h:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Gc.Spot{+c, +k} Tuple{Tuple{e, l}, more}:
      ((Inr{e}, l), inside.more(q, rest, ps, Gc.Spot{c, k}, more))

# each place ends in the first q pages
def Ends(+q: Nat, ks: H.Spots()) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Gc.Le(Nat.add(n, a), Q.times2(13n, q)), Ends(q, rest))

def inside.all(+q: Nat, ks: H.Spots(), h: Ends(q, ks)) -> Lk.Inside(q, ks, ks):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{+l, more}:
      ((Inl{({==}, {==})}, l), inside.more(q, rest, rest, Gc.Spot{a, n}, inside.all(q, rest, more)))

def inside(+q: Nat, +b: Nat, +k: Nat, +ks: H.Spots(), +le: Gc.Le(4n, Q.times2(13n, q)), h: Ends(q, ks)) -> Lk.Inside(q, Con{Se.Bottom(), ks}, Places(b, k, ks)):
  ((Inr{Inl{({==}, {==})}}, le), inside.more(q, ks, Con{Se.Bottom(), Con{Gc.Spot{1n+b, k}, ks}}, Flat.spot(), inside.more(q, ks, Con{Gc.Spot{1n+b, k}, ks}, Se.Bottom(), inside.more(q, ks, ks, Gc.Spot{1n+b, k}, inside.all(q, ks, h)))))

# the word j of the list is among them
def list.hit(+b: Nat, +k: Nat, +ks: H.Spots(), +i: Nat, +lo: Gc.Le(1n+b, i), +hi: Gc.Le(1n+i, Nat.add(k, 1n+b))) -> {Lk.Hits(Places(b, k, ks), i) == True{} : Bool}:
  +h = {K.and.i(Nat.is_le(1n+b, i), Nat.is_le(1n+i, Nat.add(k, 1n+b)), lo, hi) : {Lk.Hit(1n+b, k, i) == True{} : Bool}}
  Lk.hits.on(Lk.Hit(1n, 1n, i), Bool.or(Lk.Hit(2n, 2n, i), Bool.or(Lk.Hit(1n+b, k, i), Lk.Hits(ks, i))), Lk.hits.on(Lk.Hit(2n, 2n, i), Bool.or(Lk.Hit(1n+b, k, i), Lk.Hits(ks, i)), Lk.hits.first(Lk.Hit(1n+b, k, i), Lk.Hits(ks, i), h)))

# the frames that are watched in m1 are so in Seen
def seen(xs: List<&2, S.Frames()>, +q: Nat, +b: Nat, +k: Nat, +ks: H.Spots(), +m1: H.Mem(), +i: Nat, +lo: Gc.Le(1n+b, i), +hi: Gc.Le(Nat.add(List.length(&2, S.Frames(), xs), i), Nat.add(k, 1n+b)), +top: Gc.Le(Nat.add(k, 1n+b), Q.times2(13n, q)),
  +kp: H.Keeps(m1, Empty.lay(), ks, Seen(q, b, k, ks, m1), Empty.lay(), ks), +g: Ah.Grows(m1, Seen(q, b, k, ks, m1)), h: S.Watched.at(xs, m1, Empty.lay(), ks, i)) -> S.Watched.at(xs, Seen(q, b, k, ks, m1), Empty.lay(), ks, i):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+fs, +rest} Tuple{x, more}:
      +m2 = {Seen(q, b, k, ks, m1) : H.Mem()}
      +n = List.length(&2, S.Frames(), rest)
      +one = {K.le.trans(1n+i, 1n+Nat.add(n, i), Nat.add(k, 1n+b), K.le.right(n, i), hi) : Gc.Le(1n+i, Nat.add(k, 1n+b))}
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(m2, i), Nt.Mem.get(m1, i), Lk.get(q, Places(b, k, ks), m1, i, K.le.trans(1n+i, Nat.add(k, 1n+b), Q.times2(13n, q), one, top), list.hit(b, k, ks, i, lo, one))) : S.Holds(m2, Empty.lay(), ks, Re.Frames.tree(fs), _);
        H.keep(m1, Empty.lay(), ks, m2, Empty.lay(), ks, Re.Frames.tree(fs), Nt.Mem.get(m1, i), kp, g, x)),
        seen(rest, q, b, k, ks, m1, 1n+i, K.le.succ(1n+b, i, lo), Wa.up(z => Gc.Le(z, Nat.add(k, 1n+b)), n, i, hi), top, kp, g, more))

# WHAT HOLDS THEN. s: the memory of the lane, with no cell of its own; xs: what it watches
def After(+m2: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +w: Mm.Buffers, +xs: List<&2, S.Frames()>, +k: Nat, +ks: H.Spots(), +s: S.Space) -> Data:
  Gc.And(Nw.Room.now(m2, s, k), Gc.And(S.Watched.at(xs, m2, Empty.lay(), ks, S.Space.watch(s, 0n)), Lw.Words(m2, n, ms, w, 1, 0n)))

def spot.first(+b: Nat) -> {Nat.add(1n+b, 0n) == 1n+b : Nat}:
  K.add.zero(1n+b)

def low.apart(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +hb: Gc.Le(64n, b)) -> Hp.Spots.apart(Wa.Area(S.Space{start, lim, Nat.add(960n, b), old, r, Empty.lay()}), Rt.Bottom.frame(), 2n):
  %Equal.sym(Nat, Nat.sub(b, 0n), b, Nl.sub.none(b)) : Hp.Spots.apart([Gc.Spot{_, S.Watch.words()}], Rt.Bottom.frame(), 2n)
  (Inl{K.le.trans(4n, 64n, b, {==}, hb)}, Unit{})

def add.le(+k: Nat, +n: Nat, +a: Nat, h: Gc.Le(k, n)) -> Gc.Le(Nat.add(k, a), Nat.add(n, a)):
  %K.add.comm(a, k) : Gc.Le(_, Nat.add(n, a))
  %K.add.comm(a, n) : Gc.Le(Nat.add(a, k), _)
  K.le.mono(a, k, n, h)

# LEMMA after. v: the buffers before Top, k: how many frames, x: how much a collection may keep
def after(+q: Nat, +b: Nat, +k: Nat, +x: Nat, +ks: H.Spots(), +m1: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +xs: List<&2, S.Frames()>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b), +hk: Gc.Le(k, 24n), +hx: Gc.Le(x, 24n), +el: {List.length(&2, S.Frames(), xs) == k : Nat},
  +e: High(v, b), +f: High(v, Td2.Late(b)), +t: Se.Spots.told(Places(b, k, ks), n, ms, m1, v), +en: Ends(q, ks), +ap: A.Apart(ks, Wa.Area(S.Space{start, lim, Nat.add(960n, b), old, r, Empty.lay()})), +w: S.Watched.at(xs, m1, Empty.lay(), ks, 1n+b)) ->
  After(Now(q, b, k, x, ks, m1), n, ms, St.After(Td2.Cs(b, k, x), v), xs, k, ks, S.Space{start, lim, Nat.add(960n, b), old, r, Empty.lay()}):
  +p = Q.times2(13n, q)
  +s = {S.Space{start, lim, Nat.add(960n, b), old, r, Empty.lay()} : S.Space}
  +ll = {At.long(b, q, le) : Td2.Long(b, q)}
  +m2 = {Seen(q, b, k, ks, m1) : H.Mem()}
  +vs = {Td2.Puts(b, k, x) : List<&2, S.Put>}
  +l64 = {K.le.trans(64n, b, p, hb, K.le.trans(b, 960n+b, p, K.le.right(960n, b), ll)) : Gc.Le(64n, p)}
  +hi = {K.le.trans(Nat.add(k, 1n+b), Nat.add(24n, 1n+b), 959n+b, add.le(k, 24n, 1n+b, hk), Li.le([b], [], Li.E.a{Li.E.k{25n}, Li.E.v{0n}}, Li.E.a{Li.E.k{959n}, Li.E.v{0n}}, Unit{}, {==})) : Gc.Le(Nat.add(k, 1n+b), 959n+b)}
  +top = {K.le.trans(Nat.add(k, 1n+b), 959n+b, p, hi, K.le.trans(959n+b, 960n+b, p, K.le.succ(959n+b, 959n+b, K.le.refl(959n+b)), ll)) : Gc.Le(Nat.add(k, 1n+b), p)}
  +g1 = {grows(q, b, k, ks, m1, K.le.trans(2n, 64n, p, {==}, l64)) : Ah.Grows(m1, m2)}
  +k1 = {Lk.keeps(q, ks, Places(b, k, ks), m1, inside(q, b, k, ks, K.le.trans(4n, 64n, p, {==}, l64), en)) : H.Keeps(m1, Empty.lay(), ks, m2, Empty.lay(), ks)}
  +w1 = {seen(xs, q, b, k, ks, m1, 1n+b, K.le.refl(1n+b), (%Equal.sym(Nat, List.length(&2, S.Frames(), xs), k, el) : Gc.Le(Nat.add(_, 1n+b), Nat.add(k, 1n+b)); K.le.refl(Nat.add(k, 1n+b))), top, k1, g1, w) : S.Watched.at(xs, m2, Empty.lay(), ks, 1n+b)}
  +k2 = {A.keeps.of(m2, Empty.lay(), ks, ks, Wa.Area(s), (Unit{}, Unit{}), ap, low.apart(start, lim, b, old, r, hb), Kp.more.refl(ks), vs, At.in.area(start, lim, b, old, r, Empty.lay(), k, x)) : H.Keeps(m2, Empty.lay(), ks, Now(q, b, k, x, ks, m1), Empty.lay(), ks)}
  (At.now(Now(q, b, k, x, ks, m1), start, lim, b, old, r, Empty.lay(), k, (K.p2.fst({Nt.Mem.get(Now(q, b, k, x, ks, m1), b) == Nt.Wd.num{k} : Nt.Wd}, {Nt.Mem.get(Now(q, b, k, x, ks, m1), Td2.Late(b)) == Nt.Wd.num{x} : Nt.Wd}, Td2.found(m2, b, k, x)),
      (x, (K.p2.snd({Nt.Mem.get(Now(q, b, k, x, ks, m1), b) == Nt.Wd.num{k} : Nt.Wd}, {Nt.Mem.get(Now(q, b, k, x, ks, m1), Td2.Late(b)) == Nt.Wd.num{x} : Nt.Wd}, Td2.found(m2, b, k, x)), (hx, hk))))),
    ((%Equal.sym(Nat, Nat.add(1n+b, 0n), 1n+b, spot.first(b)) : S.Watched.at(xs, Now(q, b, k, x, ks, m1), Empty.lay(), ks, _);
        Wa.stay(xs, m2, Empty.lay(), ks, vs, 1n+b, k2, At.grows(m2, b, k, x, hb), At.misses(List.length(&2, S.Frames(), xs), b, k, x, 1n+b, K.le.refl(1n+b), (%Equal.sym(Nat, List.length(&2, S.Frames(), xs), k, el) : Gc.Le(Nat.add(_, 1n+b), 959n+b); hi)), w1)),
      words(m2, b, k, x, n, ms, v, q, fq, pg, ll, Td2.small(k, hk), Td2.small(x, hx), e, f, Lk.words(Places(b, k, ks), n, ms, m1, v, q, fq, pg, t))))
