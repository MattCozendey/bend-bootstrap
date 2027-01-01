import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_kept.bend as Ak
import ./lanes_away_words.bend as Wd
import ./lanes_clean_code.bend as Cc
import ./lanes_first_words.bend as Fw
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_owner_last.bend as La
import ./lanes_owner_start.bend as Lo
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw

# When the first lane takes an offer, it sees the registers and the memory that the state has
# ===========================================================================================

def Mu() -> Data:
  Maybe<&2, U32>

# The registers that a lane without a cell has
# --------------------------------------------

def Regs() -> List<&2, U32>:
  [17, 19, 21, 25, 28, 29, 30, 31, 40, 41, 42, 43, 44, 45, 50, 51, 54, 55]

def Same.regs(qs: List<&2, U32>, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{q, rest}:
      Gc.And({Me.Read(v, 0, q) == Me.Read(u, 0, q) : Mu()}, Same.regs(rest, u, v))

def regs.then(qs: List<&2, U32>, +u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, a: Same.regs(qs, u, v), b: Same.regs(qs, v, w)) -> Same.regs(qs, u, w):
  match qs a b:
    case Nil{} _ _:
      Unit{}
    case Con{+q, +rest} Tuple{x, xs} Tuple{y, ys}:
      (Equal.trans(Mu(), Me.Read(w, 0, q), Me.Read(v, 0, q), Me.Read(u, 0, q), y, x), regs.then(rest, u, v, w, xs, ys))

# LEMMA
def idle(+n: Lr.Nums, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +u: Mm.Buffers, +v: Mm.Buffers, r: Same.regs(Regs(), u, v), h: Cc.Idle(n, u, start, lim, base, old, end, next)) -> Cc.Idle(n, v, start, lim, base, old, end, next):
  match r h:
    case Tuple{+r17, Tuple{+r19, Tuple{+r21, Tuple{+r25, Tuple{+r28, Tuple{+r29, Tuple{+r30, Tuple{+r31, Tuple{+r40, Tuple{+r41, Tuple{+r42, Tuple{+r43, Tuple{+r44, Tuple{+r45, Tuple{+r50, Tuple{+r51, Tuple{+r54, Tuple{+r55, _}}}}}}}}}}}}}}}}}} Tuple{Tuple{Tuple{+a1, +a2}, Tuple{Tuple{+b1, +b2}, Tuple{Tuple{+c1, +c2}, Tuple{Tuple{+d1, +d2}, Tuple{+e1, +e2}}}}}, Tuple{Tuple{+nl, Tuple{+nh, Tuple{+ni, Tuple{+n1, +n2}}}}, Tuple{Tuple{+zl, Tuple{+zh, Tuple{+zi, Tuple{+z1, +z2}}}}, Tuple{+h17, Tuple{+h19, Tuple{+h21, +h25}}}}}}:
      (((Equal.trans(Mu(), Me.Read(v, 0, 40), Me.Read(u, 0, 40), Some{Cd.Low8(start)}, r40, a1), Equal.trans(Mu(), Me.Read(v, 0, 41), Me.Read(u, 0, 41), Some{0}, r41, a2)), ((Equal.trans(Mu(), Me.Read(v, 0, 50), Me.Read(u, 0, 50), Some{Cd.Low8(lim)}, r50, b1), Equal.trans(Mu(), Me.Read(v, 0, 51), Me.Read(u, 0, 51), Some{0}, r51, b2)), ((Equal.trans(Mu(), Me.Read(v, 0, 54), Me.Read(u, 0, 54), Some{Cd.Low8(base)}, r54, c1), Equal.trans(Mu(), Me.Read(v, 0, 55), Me.Read(u, 0, 55), Some{0}, r55, c2)), ((Equal.trans(Mu(), Me.Read(v, 0, 42), Me.Read(u, 0, 42), Some{Cd.Low8(old)}, r42, d1), Equal.trans(Mu(), Me.Read(v, 0, 43), Me.Read(u, 0, 43), Some{0}, r43, d2)), (Equal.trans(Mu(), Me.Read(v, 0, 28), Me.Read(u, 0, 28), Some{Cd.Low8(end)}, r28, e1), Equal.trans(Mu(), Me.Read(v, 0, 29), Me.Read(u, 0, 29), Some{0}, r29, e2)))))), ((nl, (nh, (ni, (Equal.trans(Mu(), Me.Read(v, 0, 30), Me.Read(u, 0, 30), Some{nl}, r30, n1), Equal.trans(Mu(), Me.Read(v, 0, 31), Me.Read(u, 0, 31), Some{nh}, r31, n2))))), ((zl, (zh, (zi, (Equal.trans(Mu(), Me.Read(v, 0, 44), Me.Read(u, 0, 44), Some{zl}, r44, z1), Equal.trans(Mu(), Me.Read(v, 0, 45), Me.Read(u, 0, 45), Some{zh}, r45, z2))))), (Equal.trans(Mu(), Me.Read(v, 0, 17), Me.Read(u, 0, 17), Some{0}, r17, h17), (Equal.trans(Mu(), Me.Read(v, 0, 19), Me.Read(u, 0, 19), Some{0}, r19, h19), (Equal.trans(Mu(), Me.Read(v, 0, 21), Me.Read(u, 0, 21), Some{0}, r21, h21), Equal.trans(Mu(), Me.Read(v, 0, 25), Me.Read(u, 0, 25), Some{0}, r25, h25)))))))

def idle.space(+n: Lr.Nums, s: S.Space, +u: Mm.Buffers, +v: Mm.Buffers, +r: Same.regs(Regs(), u, v), h: N.Space.idle(n, u, s)) -> N.Space.idle(n, v, s):
  match s:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{_, _, _, _, _, _, +end, +next}, _}:
      idle(n, start, lim, base, old, end, next, u, v, r, h)

# what the lane wrote when it kept its words
def wrote(+two: Nat, +us: Mm.Buffers, +bs: Mm.Buffers, +sm: Sw.Small(two), +h: Wd.Wrote(two, bs, us)) -> Same.regs(Regs(), us, bs):
  (Wd.same(Fw.Spot.low{17}, two, bs, us, sm, {==}, h), (Wd.same(Fw.Spot.low{19}, two, bs, us, sm, {==}, h), (Wd.same(Fw.Spot.low{21}, two, bs, us, sm, {==}, h), (Wd.same(Fw.Spot.low{25}, two, bs, us, sm, {==}, h), (Wd.same(Fw.Spot.low{28}, two, bs, us, sm, {==}, h), (Wd.same(Fw.Spot.low{29}, two, bs, us, sm, {==}, h), (Wd.same(Fw.Spot.low{30}, two, bs, us, sm, {==}, h), (Wd.same(Fw.Spot.low{31}, two, bs, us, sm, {==}, h), (Wd.same(Fw.Spot.low{40}, two, bs, us, sm, {==}, h), (Wd.same(Fw.Spot.low{41}, two, bs, us, sm, {==}, h), (Wd.same(Fw.Spot.low{42}, two, bs, us, sm, {==}, h), (Wd.same(Fw.Spot.low{43}, two, bs, us, sm, {==}, h), (Wd.same(Fw.Spot.low{44}, two, bs, us, sm, {==}, h), (Wd.same(Fw.Spot.low{45}, two, bs, us, sm, {==}, h), (Wd.same(Fw.Spot.low{50}, two, bs, us, sm, {==}, h), (Wd.same(Fw.Spot.low{51}, two, bs, us, sm, {==}, h), (Wd.same(Fw.Spot.low{54}, two, bs, us, sm, {==}, h), (Wd.same(Fw.Spot.low{55}, two, bs, us, sm, {==}, h), Unit{}))))))))))))))))))

def Frees(qs: List<&2, U32>, +e: Lo.End, +two: Nat) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{q, rest}:
      Gc.And(La.Control.free(e, two, q), Frees(rest, e, two))

def frees(e: Lo.End, +two: Nat) -> Frees(Regs(), e, two):
  match e:
    case Lo.End.many{_, _, _, _, _, _}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))
    case Lo.End.plain{}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))
    case Lo.End.asked{+how, +cl}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))

def near.of(+e: Lo.End, +kk: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: La.Path(two, bs, cs, cs, e, kk, 0n, 0n), f: Frees(Regs(), e, two)) -> Same.regs(Regs(), bs, cs):
  match f:
    case Tuple{+f17, Tuple{+f19, Tuple{+f21, Tuple{+f25, Tuple{+f28, Tuple{+f29, Tuple{+f30, Tuple{+f31, Tuple{+f40, Tuple{+f41, Tuple{+f42, Tuple{+f43, Tuple{+f44, Tuple{+f45, Tuple{+f50, Tuple{+f51, Tuple{+f54, Tuple{+f55, _}}}}}}}}}}}}}}}}}}:
      (La.control(two, bs, cs, cs, e, kk, 0n, 0n, 17, {==}, {==}, f17, p), (La.control(two, bs, cs, cs, e, kk, 0n, 0n, 19, {==}, {==}, f19, p), (La.control(two, bs, cs, cs, e, kk, 0n, 0n, 21, {==}, {==}, f21, p), (La.control(two, bs, cs, cs, e, kk, 0n, 0n, 25, {==}, {==}, f25, p), (La.control(two, bs, cs, cs, e, kk, 0n, 0n, 28, {==}, {==}, f28, p), (La.control(two, bs, cs, cs, e, kk, 0n, 0n, 29, {==}, {==}, f29, p), (La.control(two, bs, cs, cs, e, kk, 0n, 0n, 30, {==}, {==}, f30, p), (La.control(two, bs, cs, cs, e, kk, 0n, 0n, 31, {==}, {==}, f31, p), (La.control(two, bs, cs, cs, e, kk, 0n, 0n, 40, {==}, {==}, f40, p), (La.control(two, bs, cs, cs, e, kk, 0n, 0n, 41, {==}, {==}, f41, p), (La.control(two, bs, cs, cs, e, kk, 0n, 0n, 42, {==}, {==}, f42, p), (La.control(two, bs, cs, cs, e, kk, 0n, 0n, 43, {==}, {==}, f43, p), (La.control(two, bs, cs, cs, e, kk, 0n, 0n, 44, {==}, {==}, f44, p), (La.control(two, bs, cs, cs, e, kk, 0n, 0n, 45, {==}, {==}, f45, p), (La.control(two, bs, cs, cs, e, kk, 0n, 0n, 50, {==}, {==}, f50, p), (La.control(two, bs, cs, cs, e, kk, 0n, 0n, 51, {==}, {==}, f51, p), (La.control(two, bs, cs, cs, e, kk, 0n, 0n, 54, {==}, {==}, f54, p), (La.control(two, bs, cs, cs, e, kk, 0n, 0n, 55, {==}, {==}, f55, p), Unit{}))))))))))))))))))

def near(+e: Lo.End, +kk: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +sm: Sw.Small(two), +n: Ak.Near(e, kk, two, bs, cs)) -> Same.regs(Regs(), bs, cs):
  near.of(e, kk, two, bs, cs, Ak.path(e, kk, two, bs, cs, sm, n), frees(e, two))

def seen.at(+two: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +i: Nat, +hi: Gc.Le(1n+i, 64n), h: S.View.of(cs, 0n, two, v)) -> {Me.Read(v, 0, Gr.U(i)) == Me.Read(cs, 0, U32.add(Gr.U(0n), Gr.U(i))) : Mu()}:
  (+a, _) = h
  Sc.words.at(Sl.Slice.size(two), v, cs, Gr.U(0n), i, K.le.lt(i, Sl.Slice.size(two), K.le.trans(1n+i, 64n, Sl.Slice.size(two), hi, K.le.add(64n, Nat.add(64n, Sl.Slice.links(two))))), a)

# the first lane sees them in its slice
def seen(+two: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +vw: S.View.of(cs, 0n, two, v)) -> Same.regs(Regs(), cs, v):
  (seen.at(two, cs, v, 17n, {==}, vw), (seen.at(two, cs, v, 19n, {==}, vw), (seen.at(two, cs, v, 21n, {==}, vw), (seen.at(two, cs, v, 25n, {==}, vw), (seen.at(two, cs, v, 28n, {==}, vw), (seen.at(two, cs, v, 29n, {==}, vw), (seen.at(two, cs, v, 30n, {==}, vw), (seen.at(two, cs, v, 31n, {==}, vw), (seen.at(two, cs, v, 40n, {==}, vw), (seen.at(two, cs, v, 41n, {==}, vw), (seen.at(two, cs, v, 42n, {==}, vw), (seen.at(two, cs, v, 43n, {==}, vw), (seen.at(two, cs, v, 44n, {==}, vw), (seen.at(two, cs, v, 45n, {==}, vw), (seen.at(two, cs, v, 50n, {==}, vw), (seen.at(two, cs, v, 51n, {==}, vw), (seen.at(two, cs, v, 54n, {==}, vw), (seen.at(two, cs, v, 55n, {==}, vw), Unit{}))))))))))))))))))

# The memory
# ----------

def mem(+e: Lo.End, +kk: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +sm: Sw.Small(two), +n: Ak.Near(e, kk, two, bs, cs)) -> {Me.Read(cs, 1, j) == Me.Read(bs, 1, j) : Mu()}:
  La.memory(two, bs, cs, cs, e, kk, 0n, 0n, 1, j, {==}, Ak.path(e, kk, two, bs, cs, sm, n))

def has(+e: Lo.End, +kk: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +sm: Sw.Small(two), +n: Ak.Near(e, kk, two, bs, cs), +k: Lr.Nums, +w: Nt.Wd, +i: Nat, h: Ls.Has(k, w, bs, 1, i)) -> Ls.Has(k, w, cs, 1, i):
  match h:
    case Tuple{+l, Tuple{+r, Tuple{+z, Tuple{+a, +b}}}}:
      (l, (r, (z, (Equal.trans(Mu(), Me.Read(cs, 1, Ls.At(i)), Me.Read(bs, 1, Ls.At(i)), Some{l}, mem(e, kk, two, bs, cs, Ls.At(i), sm, n), a), Equal.trans(Mu(), Me.Read(cs, 1, U32.add(Ls.At(i), 1)), Me.Read(bs, 1, U32.add(Ls.At(i), 1)), Some{r}, mem(e, kk, two, bs, cs, U32.add(Ls.At(i), 1), sm, n), b)))))

def word.told(q: Maybe<&2, Nt.Wd>, +e: Lo.End, +kk: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +sm: Sw.Small(two), +n: Ak.Near(e, kk, two, bs, cs), +k: Lr.Nums, +ms: Lw.Marks(), +a: Nat, h: Se.Word.told(q, k, ms, bs, a)) -> Se.Word.told(q, k, ms, cs, a):
  match q h:
    case None{} _:
      Unit{}
    case Some{+w} h:
      has(e, kk, two, bs, cs, sm, n, Lw.Marked(k, ms), w, a, h)

def words.told(j: Nat, +e: Lo.End, +kk: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +sm: Sw.Small(two), +n: Ak.Near(e, kk, two, bs, cs), +k: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +a: Nat, h: Se.Words.told(j, k, ms, m, bs, a)) -> Se.Words.told(j, k, ms, m, cs, a):
  match j h:
    case 0n _:
      Unit{}
    case 1n+p Tuple{x, xs}:
      (word.told(Nt.Wds.get(m, a), e, kk, two, bs, cs, sm, n, k, ms, a, x), words.told(p, e, kk, two, bs, cs, sm, n, k, ms, m, 1n+a, xs))

def spots.told(ps: H.Spots(), +e: Lo.End, +kk: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +sm: Sw.Small(two), +n: Ak.Near(e, kk, two, bs, cs), +k: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), h: Se.Spots.told(ps, k, ms, m, bs)) -> Se.Spots.told(ps, k, ms, m, cs):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +j}, rest} Tuple{x, xs}:
      (words.told(j, e, kk, two, bs, cs, sm, n, k, ms, m, a, x), spots.told(rest, e, kk, two, bs, cs, sm, n, k, ms, m, xs))

# From the state to what the first lane sees
# ------------------------------------------

# us: the memory of the state. bs: at the pass. cs: after the boards. v: what the lane sees then
def Ways(+e: Lo.End, +kk: Nat, +two: Nat, +us: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Sw.Small(two), Gc.And(Wd.Wrote(two, bs, us), Gc.And(Ak.Near(e, kk, two, bs, cs), S.View.of(cs, 0n, two, v))))

# LEMMA
def regs(+e: Lo.End, +kk: Nat, +two: Nat, +us: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, h: Ways(e, kk, two, us, bs, cs, v)) -> Same.regs(Regs(), us, v):
  (+sm, (+wr, (+n, +vw))) = h
  regs.then(Regs(), us, cs, v, regs.then(Regs(), us, bs, cs, wrote(two, us, bs, sm, wr), near(e, kk, two, bs, cs, sm, n)), seen(two, cs, v, vw))

def one.of(+cs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, h: S.View.of(cs, 0n, two, v)) -> Sc.Buffer.same(cs, v, 1):
  (_, (_, (+a, _))) = h
  Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 1), Mm.Buffers.at(cs, 1), a)

# LEMMA
def told(+e: Lo.End, +kk: Nat, +two: Nat, +us: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ps: H.Spots(), +k: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), w: Ways(e, kk, two, us, bs, cs, v), h: Se.Spots.told(ps, k, ms, m, us)) -> Se.Spots.told(ps, k, ms, m, v):
  (+sm, (+wr, (+n, +vw))) = w
  Se.spots.same(ps, k, ms, m, cs, v, one.of(cs, two, v, vw), spots.told(ps, e, kk, two, bs, cs, sm, n, k, ms, m, Se.spots.same(ps, k, ms, m, us, bs, Wd.whole(two, bs, us, 1, {==}, wr), h)))

# LEMMA
def word(+e: Lo.End, +kk: Nat, +two: Nat, +us: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +k: Lr.Nums, +x: Nt.Wd, +i: Nat, w: Ways(e, kk, two, us, bs, cs, v), h: Ls.Has(k, x, us, 1, i)) -> Ls.Has(k, x, v, 1, i):
  (+sm, (+wr, (+n, +vw))) = w
  Se.has.same(k, x, cs, v, i, one.of(cs, two, v, vw), has(e, kk, two, bs, cs, sm, n, k, x, i, Se.has.same(k, x, us, bs, i, Wd.whole(two, bs, us, 1, {==}, wr), h)))
