# A walk stays as it is over what the host writes when nobody asked
# =================================================================
#
# Rides of ./lanes_unasked.bend. LEMMA turn: a turn from e that touches none of these words is one from v too, and it leaves such buffers again. LEMMA quiet: the host at the end of a dispatch. LEMMA breaks: an answer to a question, or more
# memory, is one for the walk. LEMMAS both, at, read: what is the same.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Mt
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/together.bend as T
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/wait_host.bend as Wh
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/first_view.bend as Fv
import ../../Machine/proofs/together_writes.bend as Tw
import ../../Machine/proofs/blind.bend as Bl
import ../../Machine/proofs/blind_exact.bend as Bx
import ../../Machine/proofs/host/low.bend as Lo
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_unasked.bend as Qu
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_first_turn.bend as Ft
import ./lanes_solo_first.bend as Fs

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# The words
# ---------

# the words of control that the first module has for its host, and that this model does not write: the status of the run, and its counts
def Hosts() -> Bl.Marks():
  [Bl.Mark{1, 0}, Bl.Mark{46, 0}, Bl.Mark{47, 0}, Bl.Mark{48, 0}, Bl.Mark{49, 0}]

# the turn from vs and e touches none of them
def Blind(+vs: List<&2, U32>, +e: Mm.Buffers) -> Data:
  Gc.And(Bl.Misses(Bl.Touch(Ma.Turn(), 0, vs, e), Qu.Six()), Bl.Misses(Bl.Touch(Ma.Turn(), 0, vs, e), Hosts()))

def step(b: Bool, +r: Bool, +i: U32, +k: U32, -P: U32 -> Data, +e: {U32.is_eq(i, k) == b : Bool}, h: Yes(b || r), p: P(k), f: Yes(r) -> P(i)) -> P(i):
  match b:
    case True{}:
      %Equal.sym(U32, i, k, Q.eq.of(i, k, e)) : P(_)
      p
    case False{}:
      f(h)

def six(+i: U32, -P: U32 -> Data, h: Yes(Qu.Own.is(i)), p2: P(2), p6: P(6), p7: P(7), p8: P(8), p9: P(9), p10: P(10)) -> P(i):
  step(U32.is_eq(i, 2), U32.is_eq(i, 6) || (U32.is_eq(i, 7) || (U32.is_eq(i, 8) || (U32.is_eq(i, 9) || U32.is_eq(i, 10)))), i, 2, P, {==}, h, p2,
    h => step(U32.is_eq(i, 6), U32.is_eq(i, 7) || (U32.is_eq(i, 8) || (U32.is_eq(i, 9) || U32.is_eq(i, 10))), i, 6, P, {==}, h, p6,
      h => step(U32.is_eq(i, 7), U32.is_eq(i, 8) || (U32.is_eq(i, 9) || U32.is_eq(i, 10)), i, 7, P, {==}, h, p7,
        h => step(U32.is_eq(i, 8), U32.is_eq(i, 9) || U32.is_eq(i, 10), i, 8, P, {==}, h, p8,
          h => step(U32.is_eq(i, 9), U32.is_eq(i, 10), i, 9, P, {==}, h, p9,
            h => (%Equal.sym(U32, i, 10, Q.eq.of(i, 10, h)) : P(_); p10))))))

def misses(ms: Bl.Marks(), +ts: T.Touches(), h: Qu.Owns(ms), +g: Bl.Misses(ts, Qu.Six())) -> Bl.Misses(ts, ms):
  match ms h:
    case Nil{} _:
      Unit{}
    case Con{Bl.Mark{+i, _}, +rest} Tuple{a, r}:
      (a2, (a6, (a7, (a8, (a9, (a10, _)))))) = g
      (six(i, k => Bl.Miss(ts, 0, k), a, a2, a6, a7, a8, a9, a10), misses(rest, ts, r, g))

# another word is none of them
def other.if(b: Bool, +i: U32, +j: U32, +e: {U32.is_eq(j, i) == b : Bool}, a: Yes(Qu.Own.is(i)), n: No(Qu.Own.is(j))) -> Yes(Bool.not(b)):
  match b:
    case False{}:
      {==}
    case True{}:
      Sc.no(Qu.Own.is(i), Yes(Bool.not(True{})), a, (%Q.eq.of(j, i, e) : No(Qu.Own.is(_)); n))

def other(ms: Bl.Marks(), +j: U32, h: Qu.Owns(ms), +n: No(Qu.Own.is(j))) -> Bl.Other(ms, 0, j):
  match ms h:
    case Nil{} _:
      Unit{}
    case Con{Bl.Mark{+i, _}, +rest} Tuple{a, r}:
      (other.if(U32.is_eq(j, i), i, j, {==}, a, n), other(rest, j, r, n))

def far.if(b: Bool, +j: U32, +e: {Qu.Own.is(j) == b : Bool}, +h: No(U32.is_lt(j, 11))) -> No(b):
  match b:
    case False{}:
      {==}
    case True{}:
      Sc.no(U32.is_lt(j, 11), No(True{}), six(j, k => Yes(U32.is_lt(k, 11)), e, {==}, {==}, {==}, {==}, {==}, {==}), h)

def far(+n: Nat, +f: S.Yes(Nm.fits(Nu.n32(), n)), h: Gc.Le(11n, n)) -> No(Qu.Own.is(Gr.U(n))):
  far.if(Qu.Own.is(Gr.U(n)), Gr.U(n), {==}, Ft.no.lt(n, 11n, f, {==}, h))

# The marks
# ---------

# a write of the host is one of the model
def puts.of(q: MB(), +m: Mm.Buffers, +i: U32, +x: U32, +e: {Mm.Buffers.at(m, 0) == q : MB()}) -> {Sv.Spirv.with_control(m, i, x) == Tw.Put(m, 0, i, Me.Word.of(x)) : Mm.Buffers}:
  match q x:
    case None{} U32{+w}:
      %Equal.sym(Mm.Buffers, Tw.Put(m, 0, i, w), m, Tw.put.none(m, 0, i, w, e)) : {Sv.Spirv.with_control(m, i, U32{w}) == _ : Mm.Buffers}
      Equal.cong(MB(), Mm.Buffers, z => Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, b => Mm.Buffers.with(m, 0, Sv.Spirv.with_word(b, i, U32{w})), z), m), Mm.Buffers.at(m, 0), None{}, e)
    case Some{+d} U32{+w}:
      %Equal.sym(Mm.Buffers, Tw.Put(m, 0, i, w), Mm.Buffers.with(m, 0, Mm.Buffer.with_word(d, i, w)), Tw.put.some(m, 0, i, w, d, e)) : {Sv.Spirv.with_control(m, i, U32{w}) == _ : Mm.Buffers}
      Equal.cong(MB(), Mm.Buffers, z => Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, b => Mm.Buffers.with(m, 0, Sv.Spirv.with_word(b, i, U32{w})), z), m), Mm.Buffers.at(m, 0), Some{d}, e)

def puts(+m: Mm.Buffers, +i: U32, +x: U32) -> {Sv.Spirv.with_control(m, i, x) == Tw.Put(m, 0, i, Me.Word.of(x)) : Mm.Buffers}:
  puts.of(Mm.Buffers.at(m, 0), m, i, x, {==})

# one more
def Last(ms: Bl.Marks(), +i: U32, +x: U32) -> Bl.Marks():
  match ms:
    case Nil{}:
      [Bl.Mark{i, x}]
    case Con{m, rest}:
      Con{m, Last(rest, i, x)}

def last.on(ms: Bl.Marks(), +m: Mm.Buffers, +i: U32, +x: U32) -> {Bx.On(Last(ms, i, x), m) == Sv.Spirv.with_control(Bx.On(ms, m), i, x) : Mm.Buffers}:
  match ms:
    case Nil{}:
      Equal.sym(Mm.Buffers, Sv.Spirv.with_control(m, i, x), Tw.Put(m, 0, i, Me.Word.of(x)), puts(m, i, x))
    case Con{Bl.Mark{+j, +y}, +rest}:
      last.on(rest, Tw.Put(m, 0, j, Me.Word.of(y)), i, x)

def last.owns(ms: Bl.Marks(), +i: U32, +x: U32, h: Qu.Owns(ms), o: Yes(Qu.Own.is(i))) -> Qu.Owns(Last(ms, i, x)):
  match ms h:
    case Nil{} _:
      (o, Unit{})
    case Con{Bl.Mark{+j, +y}, +rest} Tuple{a, r}:
      (a, last.owns(rest, i, x, r, o))

def on.at(ms: Bl.Marks(), +m: Mm.Buffers, +c: U32, +o: No(U32.is_eq(c, 0))) -> {Mm.Buffers.at(Bx.On(ms, m), c) == Mm.Buffers.at(m, c) : MB()}:
  match ms:
    case Nil{}:
      {==}
    case Con{Bl.Mark{+j, +y}, +rest}:
      Equal.trans(MB(), Mm.Buffers.at(Bx.On(rest, Tw.Put(m, 0, j, Me.Word.of(y))), c), Mm.Buffers.at(Tw.Put(m, 0, j, Me.Word.of(y)), c), Mm.Buffers.at(m, c), on.at(rest, Tw.Put(m, 0, j, Me.Word.of(y)), c, o),
        Tw.put.at(Mm.Buffers.at(m, 0), m, 0, c, j, Me.Word.of(y), o))

# What is the same
# ----------------

# a word of control that is none of them
def read(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +p: Nat, +lt: Yes(Nat.is_lt(p, Sl.Slice.size(two))), +n: No(Qu.Own.is(Gr.U(p))), h: Qu.Rides(two, e, v)) -> {Me.Read(e, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Mu()}:
  match h:
    case Inl{a}:
      %Equal.sym(Mm.Buffers, v, e, a) : {Me.Read(e, 0, Gr.U(p)) == Me.Read(_, 0, Gr.U(p)) : Mu()}
      {==}
    case Inr{Tuple{+ms, Tuple{+o, +vw}}}:
      Equal.trans(Mu(), Me.Read(e, 0, Gr.U(p)), Me.Read(Bx.On(ms, e), 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Equal.sym(Mu(), Me.Read(Bx.On(ms, e), 0, Gr.U(p)), Me.Read(e, 0, Gr.U(p)), Bx.on.read(ms, e, 0, Gr.U(p), other(ms, Gr.U(p), o, n))), Ft.inside(Bx.On(ms, e), v, Sl.Slice.size(two), p, lt, vw))

def low(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +p: Nat, +x: U32, +l: Yes(Nat.is_lt(p, 39n)), +n: No(Qu.Own.is(Gr.U(p))), h: Qu.Rides(two, e, v), a: S.Control.is(e, Gr.U(p), x)) -> S.Control.is(v, Gr.U(p), x):
  Equal.trans(Mu(), Me.Read(v, 0, Gr.U(p)), Me.Read(e, 0, Gr.U(p)), Some{x}, Equal.sym(Mu(), Me.Read(e, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), read(two, e, v, p, K.lt.le.lt(p, 39n, Sl.Slice.size(two), l, {==}), n, h)), a)

def high(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +p: Nat, +x: U32, +l: Yes(Nat.is_lt(p, 39n)), +n: No(Qu.Own.is(Gr.U(p))), h: Qu.Rides(two, e, v), a: S.Control.is(v, Gr.U(p), x)) -> S.Control.is(e, Gr.U(p), x):
  Equal.trans(Mu(), Me.Read(e, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Some{x}, read(two, e, v, p, K.lt.le.lt(p, 39n, Sl.Slice.size(two), l, {==}), n, h), a)

def both(n: Nat, +two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +i: Nat, +f: S.Yes(Nm.fits(Nu.n32(), Sl.Slice.size(two))), +hi: Gc.Le(11n, i), +le: Gc.Le(Nat.add(i, n), Sl.Slice.size(two)), +h: Qu.Rides(two, e, v)) -> S.Words.both(n, e, 0, i, v, 0, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +l2 = {Ft.less(i, p, Sl.Slice.size(two), le) : Gc.Le(Nat.add(i, p), Sl.Slice.size(two))}
      (read(two, e, v, Nat.add(i, p), K.le.lt(Nat.add(i, p), Sl.Slice.size(two), Ft.step(i, p, Sl.Slice.size(two), le)), far(Nat.add(i, p), Nm.fits.le(Nu.n32(), Nat.add(i, p), Sl.Slice.size(two), l2, f), K.le.trans(11n, i, Nat.add(i, p), hi, K.le.add(i, p))), h),
        both(p, two, e, v, i, f, hi, l2, h))

# the words 3 to 5
def three(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +h: Qu.Rides(two, e, v)) -> S.Words.both(3n, e, 0, 3n, v, 0, 3n):
  (read(two, e, v, 5n, {==}, {==}, h), (read(two, e, v, 4n, {==}, {==}, h), (read(two, e, v, 3n, {==}, {==}, h), Unit{})))

# the memory, the arrays and the code
def at(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, h: Qu.Rides(two, e, v)) -> Sc.Shared.same(e, v):
  match h:
    case Inl{a}:
      %Equal.sym(Mm.Buffers, v, e, a) : Sc.Shared.same(e, _)
      ({==}, ({==}, {==}))
    case Inr{Tuple{+ms, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, Tuple{+b, +c}}}}}}}:
      (Equal.trans(MB(), Mm.Buffers.at(e, 1), Mm.Buffers.at(Bx.On(ms, e), 1), Mm.Buffers.at(v, 1), Equal.sym(MB(), Mm.Buffers.at(Bx.On(ms, e), 1), Mm.Buffers.at(e, 1), on.at(ms, e, 1, {==})), a),
        (Equal.trans(MB(), Mm.Buffers.at(e, 2), Mm.Buffers.at(Bx.On(ms, e), 2), Mm.Buffers.at(v, 2), Equal.sym(MB(), Mm.Buffers.at(Bx.On(ms, e), 2), Mm.Buffers.at(e, 2), on.at(ms, e, 2, {==})), b),
          Equal.trans(MB(), Mm.Buffers.at(e, 3), Mm.Buffers.at(Bx.On(ms, e), 3), Mm.Buffers.at(v, 3), Equal.sym(MB(), Mm.Buffers.at(Bx.On(ms, e), 3), Mm.Buffers.at(e, 3), on.at(ms, e, 3, {==})), c)))

# A turn
# ------

def Turn(+vs: List<&2, U32>, +v: Mm.Buffers) -> Mst():
  Me.Code.run(Ma.Turn(), 0, 0, 0, vs, v)

def Moved(+two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +us: List<&2, U32>, +w: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, v2 => Gc.And({Turn(vs, v) == Some{Me.St{us, v2}} : Mst()}, Qu.Rides(two, w, v2)))

def moved.of(+two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +us: List<&2, U32>, +w: Mm.Buffers, +ms: Bl.Marks(), o: Qu.Owns(ms), h: Fv.Ends(Turn(vs, v), Sl.Slice.size(two), v, us, Bx.On(ms, w), 0)) -> Moved(two, vs, v, us, w):
  (+v2, (e, (vw, _))) = h
  (v2, (e, Inr{(ms, (o, vw))}))

def turn.of(+two: Nat, +vs: List<&2, U32>, +e: Mm.Buffers, +v: Mm.Buffers, +us: List<&2, U32>, +w: Mm.Buffers, +f: A.Fits(two), +r: {Turn(vs, e) == Some{Me.St{us, w}} : Mst()}, +b: Bl.Misses(Bl.Touch(Ma.Turn(), 0, vs, e), Qu.Six()), h: Qu.Rides(two, e, v)) -> Moved(two, vs, v, us, w):
  match h:
    case Inl{a}:
      %Equal.sym(Mm.Buffers, v, e, a) : Moved(two, vs, _, us, w)
      (w, (r, Inl{{==}}))
    case Inr{Tuple{+ms, Tuple{+o, +vw}}}:
      +ts = Bl.Touch(Ma.Turn(), 0, vs, e)
      moved.of(two, vs, v, us, w, ms, o, Fv.code(Ma.Turn(), 0, 0, 0, vs, Bx.On(ms, e), v, Sl.Slice.size(two), us, Bx.On(ms, w), 0, A.size.fits(two, f), Sc.turn.local(), vw,
        Bx.exact(Ma.Turn(), 0, 0, 0, vs, e, Me.St{us, w}, ms, r, Bx.far.of(ms, ts, misses(ms, ts, o, b)))))

# LEMMA
def turn(+two: Nat, +vs: List<&2, U32>, +e: Mm.Buffers, +v: Mm.Buffers, +us: List<&2, U32>, +w: Mm.Buffers, +f: A.Fits(two), +r: {Turn(vs, e) == Some{Me.St{us, w}} : Mst()}, +b: Blind(vs, e), h: Qu.Rides(two, e, v)) -> Moved(two, vs, v, us, w):
  turn.of(two, vs, e, v, us, w, f, r, K.p2.fst(Bl.Misses(Bl.Touch(Ma.Turn(), 0, vs, e), Qu.Six()), Bl.Misses(Bl.Touch(Ma.Turn(), 0, vs, e), Hosts()), b), h)

# One after the other
# -------------------

def size.put(+m: Mm.Buffers, +i: U32, +x: U32, +g: Lo.Big(m), +l: Yes(U32.is_lt(i, 127))) -> {W.Size(Sv.Spirv.with_control(m, i, x), 0) == W.Size(m, 0) : Mu()}:
  W.size(m, 0, i, x, Sv.Spirv.with_control(m, i, x), 0, Lo.wrote(m, i, x, g, l))

# the same writes on both
def ons(ms: Bl.Marks(), +d: Mm.Buffers, +v: Mm.Buffers, +size: Nat, +gd: Lo.Big(d), +gv: Lo.Big(v), o: Qu.Owns(ms), h: Sc.View(d, v, Gr.U(0n), size)) -> Sc.View(Bx.On(ms, d), Bx.On(ms, v), Gr.U(0n), size):
  match ms o:
    case Nil{} _:
      h
    case Con{Bl.Mark{+i, +x}, +rest} Tuple{+a, r}:
      +l = {six(i, k => Yes(U32.is_lt(k, 127)), a, {==}, {==}, {==}, {==}, {==}, {==}) : Yes(U32.is_lt(i, 127))}
      %puts(d, i, x) : Sc.View(Bx.On(rest, _), Bx.On(rest, Tw.Put(v, 0, i, Me.Word.of(x))), Gr.U(0n), size)
      %puts(v, i, x) : Sc.View(Bx.On(rest, Sv.Spirv.with_control(d, i, x)), Bx.On(rest, _), Gr.U(0n), size)
      ons(rest, Sv.Spirv.with_control(d, i, x), Sv.Spirv.with_control(v, i, x), size, Lo.big.move(d, Sv.Spirv.with_control(d, i, x), gd, size.put(d, i, x, gd, l)), Lo.big.move(v, Sv.Spirv.with_control(v, i, x), gv, size.put(v, i, x, gv, l)), r,
        A.first.word(v, d, size, i, x, Lo.wrote(d, i, x, gd, l), Lo.wrote(v, i, x, gv, l), h))

def words.then(n: Nat, +a: Mm.Buffers, +b: Mm.Buffers, +c: Mm.Buffers, h: Sc.Words.same(n, a, b, Gr.U(0n)), g: Sc.Words.same(n, b, c, Gr.U(0n))) -> Sc.Words.same(n, a, c, Gr.U(0n)):
  match n h g:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{x, r} Tuple{y, q}:
      (Equal.trans(Mu(), Me.Read(a, 0, Gr.U(p)), Me.Read(b, 0, Gr.U(p)), Me.Read(c, 0, U32.add(Gr.U(0n), Gr.U(p))), (%Fv.zero.add(Gr.U(p)) : {Me.Read(a, 0, Gr.U(p)) == Me.Read(b, 0, _) : Mu()}; x), y), words.then(p, a, b, c, r, q))

def view.then(+size: Nat, +a: Mm.Buffers, +b: Mm.Buffers, +c: Mm.Buffers, h: Sc.View(a, b, Gr.U(0n), size), g: Sc.View(b, c, Gr.U(0n), size)) -> Sc.View(a, c, Gr.U(0n), size):
  (w1, (s1, (a1, (a2, a3)))) = h
  (w2, (_, (b1, (b2, b3)))) = g
  (words.then(size, a, b, c, w1, w2), (s1, (Equal.trans(MB(), Mm.Buffers.at(a, 1), Mm.Buffers.at(b, 1), Mm.Buffers.at(c, 1), a1, b1), (Equal.trans(MB(), Mm.Buffers.at(a, 2), Mm.Buffers.at(b, 2), Mm.Buffers.at(c, 2), a2, b2), Equal.trans(MB(), Mm.Buffers.at(a, 3), Mm.Buffers.at(b, 3), Mm.Buffers.at(c, 3), a3, b3)))))

def Then(ms: Bl.Marks(), +ns: Bl.Marks()) -> Bl.Marks():
  match ms:
    case Nil{}:
      ns
    case Con{m, rest}:
      Con{m, Then(rest, ns)}

def then.on(ms: Bl.Marks(), +ns: Bl.Marks(), +m: Mm.Buffers) -> {Bx.On(Then(ms, ns), m) == Bx.On(ns, Bx.On(ms, m)) : Mm.Buffers}:
  match ms:
    case Nil{}:
      {==}
    case Con{Bl.Mark{+i, +x}, +rest}:
      then.on(rest, ns, Tw.Put(m, 0, i, Me.Word.of(x)))

def then.owns(ms: Bl.Marks(), +ns: Bl.Marks(), h: Qu.Owns(ms), g: Qu.Owns(ns)) -> Qu.Owns(Then(ms, ns)):
  match ms h:
    case Nil{} _:
      g
    case Con{Bl.Mark{+i, +x}, +rest} Tuple{a, r}:
      (a, then.owns(rest, ns, r, g))

def size.word(+m: Mm.Buffers, d: Mm.Buffer, +i: U32, +x: Word(32n)) -> {W.Size(Mm.Buffers.with(m, 0, Mm.Buffer.with_word(d, i, x)), 0) == Some{Mm.Buffer.size(d)} : Mu()}:
  match d:
    case Mm.Buffer{+n, +ws, +cs}:
      Bh.size.at(Mm.Buffers.with(m, 0, Mm.Buffer.with_word(Mm.Buffer{n, ws, cs}, i, x)), 0, Mm.Buffer.with_word(Mm.Buffer{n, ws, cs}, i, x), W.with.same(m, 0, Mm.Buffer.with_word(Mm.Buffer{n, ws, cs}, i, x)))

def size.of(q: MB(), +m: Mm.Buffers, +i: U32, +x: Word(32n), +e: {Mm.Buffers.at(m, 0) == q : MB()}) -> {W.Size(Tw.Put(m, 0, i, x), 0) == W.Size(m, 0) : Mu()}:
  match q:
    case None{}:
      %Equal.sym(Mm.Buffers, Tw.Put(m, 0, i, x), m, Tw.put.none(m, 0, i, x, e)) : {W.Size(_, 0) == W.Size(m, 0) : Mu()}
      {==}
    case Some{+d}:
      %Equal.sym(Mm.Buffers, Tw.Put(m, 0, i, x), Mm.Buffers.with(m, 0, Mm.Buffer.with_word(d, i, x)), Tw.put.some(m, 0, i, x, d, e)) : {W.Size(_, 0) == W.Size(m, 0) : Mu()}
      Equal.trans(Mu(), W.Size(Mm.Buffers.with(m, 0, Mm.Buffer.with_word(d, i, x)), 0), Some{Mm.Buffer.size(d)}, W.Size(m, 0), size.word(m, d, i, x), Equal.sym(Mu(), W.Size(m, 0), Some{Mm.Buffer.size(d)}, Bh.size.at(m, 0, d, e)))

# a buffer is there before a write when it is there after it
def big.back(ms: Bl.Marks(), +m: Mm.Buffers, h: Lo.Big(Bx.On(ms, m))) -> Lo.Big(m):
  match ms h:
    case Nil{} h:
      h
    case Con{Bl.Mark{+i, +x}, +rest} h:
      Lo.big.move(Tw.Put(m, 0, i, Me.Word.of(x)), m, big.back(rest, Tw.Put(m, 0, i, Me.Word.of(x)), h), Equal.sym(Mu(), W.Size(Tw.Put(m, 0, i, Me.Word.of(x)), 0), W.Size(m, 0), size.of(Mm.Buffers.at(m, 0), m, i, Me.Word.of(x), {==})))

# LEMMA
def then(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +f: A.Fits(two), h: Qu.Rides(two, e, v), g: Qu.Rides(two, v, w)) -> Qu.Rides(two, e, w):
  match h g:
    case Inl{+a} g:
      %a : Qu.Rides(two, _, w)
      g
    case Inr{+h} Inl{b}:
      %Equal.sym(Mm.Buffers, w, v, b) : Qu.Rides(two, e, _)
      Inr{h}
    case Inr{Tuple{+ms, Tuple{+o, +vw}}} Inr{Tuple{+ns, Tuple{+p, +vv}}}:
      +gd = {Fs.big(two, v, Bx.On(ms, e), f, vw) : Lo.Big(Bx.On(ms, e))}
      +gv = {big.back(ns, v, Fs.big(two, w, Bx.On(ns, v), f, vv)) : Lo.Big(v)}
      Inr{(Then(ms, ns), (then.owns(ms, ns, o, p), (%Equal.sym(Mm.Buffers, Bx.On(Then(ms, ns), e), Bx.On(ns, Bx.On(ms, e)), then.on(ms, ns, e)) : S.View.of(w, 0n, two, _);
        view.then(Sl.Slice.size(two), Bx.On(ns, Bx.On(ms, e)), Bx.On(ns, v), w, ons(ns, Bx.On(ms, e), v, Sl.Slice.size(two), gd, gv, p, vw), vv))))}

# An answer of the host, or more memory
# -------------------------------------

def At(+e: Mm.Buffers, +v: Mm.Buffers, +b: U32) -> Data:
  {Mm.Buffers.at(e, b) == Mm.Buffers.at(v, b) : MB()}

def size.at(+e: Mm.Buffers, +v: Mm.Buffers, +b: U32, +q: At(e, v, b), +x: Mu(), h: {W.Size(v, b) == x : Mu()}) -> {W.Size(e, b) == x : Mu()}:
  Equal.trans(Mu(), W.Size(e, b), W.Size(v, b), x, Equal.cong(MB(), Mu(), a => W.Size.of(a), Mm.Buffers.at(e, b), Mm.Buffers.at(v, b), q), h)

def words.at(n: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +i: Nat, +q: At(e, v, b), h: S.Words.both(n, v, b, i, w, b, i)) -> S.Words.both(n, e, b, i, w, b, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{x, r}:
      +k = {Gr.U(Nat.add(i, p)) : U32}
      (Equal.trans(Mu(), Me.Read(e, b, k), Me.Read(v, b, k), Me.Read(w, b, k), Equal.cong(MB(), Mu(), d => W.Read.at(d, k), Mm.Buffers.at(e, b), Mm.Buffers.at(v, b), q), x), words.at(p, e, v, w, b, i, q, r))

def longer(+e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +q: At(e, v, b), h: N.Longer(v, w, b)) -> N.Longer(e, w, b):
  (+n, (s, x)) = h
  (n, (size.at(e, v, b, q, Some{n}, s), words.at(U32.to_nat(n), e, v, w, b, 0n, q, x)))

def are(+e: Mm.Buffers, +v: Mm.Buffers, +b: U32, +p: U32, +q: At(e, v, b), h: N.Pages.are(v, b, p)) -> N.Pages.are(e, b, p):
  (l, s) = h
  (l, size.at(e, v, b, q, Some{U32.mul(p, 16384)}, s))

def are.two(+e: Mm.Buffers, +v: Mm.Buffers, +b: U32, +p: U32, +q1: At(e, v, 1), +q2: At(e, v, 2), t: Gc.Alt({b == 1 : U32}, {b == 2 : U32}), +h: N.Pages.are(v, b, p)) -> N.Pages.are(e, b, p):
  match t:
    case Inl{+a}:
      %Equal.sym(U32, b, 1, a) : N.Pages.are(e, _, p)
      are(e, v, 1, p, q1, (%a : N.Pages.are(v, _, p); h))
    case Inr{+a}:
      %Equal.sym(U32, b, 2, a) : N.Pages.are(e, _, p)
      are(e, v, 2, p, q2, (%a : N.Pages.are(v, _, p); h))

def answers(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +h: Qu.Rides(two, e, v), +q1: At(e, v, 1), +q2: At(e, v, 2), a: N.Answer.puts(v, w)) -> N.Answer.puts(e, w):
  match a:
    case Inl{a}:
      Inl{high(two, e, v, 0n, 0, {==}, {==}, h, a)}
    case Inr{Tuple{w5, Inl{Tuple{+b, Tuple{c3, Tuple{+tw, Tuple{said, Tuple{+p, Tuple{w4, Tuple{l, Tuple{+y, Tuple{+p0, Tuple{c4, Tuple{r, x}}}}}}}}}}}}}}:
      Inr{(w5, Inl{(b, (high(two, e, v, 3n, b, {==}, {==}, h, c3), (tw, (said, (p, (w4, (l, (y, (p0, (high(two, e, v, 4n, y, {==}, {==}, h, c4), (are.two(e, v, b, p0, q1, q2, tw, r), x)))))))))))})}
    case Inr{Tuple{w5, Inr{Tuple{w4, Tuple{a1, a2}}}}}:
      Inr{(w5, Inr{(w4, (Equal.trans(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(v, 1), Mm.Buffers.at(e, 1), a1, Equal.sym(MB(), Mm.Buffers.at(e, 1), Mm.Buffers.at(v, 1), q1)), Equal.trans(MB(), Mm.Buffers.at(w, 2), Mm.Buffers.at(v, 2), Mm.Buffers.at(e, 2), a2, Equal.sym(MB(), Mm.Buffers.at(e, 2), Mm.Buffers.at(v, 2), q2))))})}

def known(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +x: U32, +y: U32, +h: Qu.Rides(two, e, v), a: Gc.Alt({x == y : U32}, Gc.Alt(S.Control.is(w, 34, y), Gc.Alt(S.Control.is(w, 34, 0), N.Pages.asked(v, w))))) ->
  Gc.Alt({x == y : U32}, Gc.Alt(S.Control.is(w, 34, y), Gc.Alt(S.Control.is(w, 34, 0), N.Pages.asked(e, w)))):
  match a:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{a}}:
      Inr{Inl{a}}
    case Inr{Inr{Inl{a}}}:
      Inr{Inr{Inl{a}}}
    case Inr{Inr{Inr{Tuple{Tuple{a, b}, c}}}}:
      Inr{Inr{Inr{((high(two, e, v, 0n, 4, {==}, {==}, h, a), high(two, e, v, 3n, 1, {==}, {==}, h, b)), Equal.trans(Mu(), Me.Read(w, 0, 34), Me.Read(v, 0, 34), Me.Read(e, 0, 34), c, Equal.sym(Mu(), Me.Read(e, 0, 34), Me.Read(v, 0, 34), read(two, e, v, 34n, {==}, {==}, h))))}}}

def open(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +h: Qu.Rides(two, e, v), a: N.Status.open(v)) -> N.Status.open(e):
  match a:
    case Inl{a}:
      Inl{high(two, e, v, 0n, 0, {==}, {==}, h, a)}
    case Inr{a}:
      Inr{high(two, e, v, 0n, 4, {==}, {==}, h, a)}

def page(+e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +b: U32, r: {Me.Read(e, 0, i) == Me.Read(v, 0, i) : Mu()}, a: N.Page.puts(v, w, i, b)) -> N.Page.puts(e, w, i, b):
  match a:
    case Inl{a}:
      Inl{Equal.trans(Mu(), Me.Read(w, 0, i), Me.Read(v, 0, i), Me.Read(e, 0, i), a, Equal.sym(Mu(), Me.Read(e, 0, i), Me.Read(v, 0, i), r))}
    case Inr{a}:
      Inr{a}

def breaks.of(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +f: A.Fits(two), +h: Qu.Rides(two, e, v), +se: {W.Size(e, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +sv: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, p: N.Break.puts(v, w, two), q: Sc.Shared.same(e, v)) -> N.Break.puts(e, w, two):
  ((z0, (b, ((an, (+x, (+y, ((a1, a2), (ls, kn))))), (op, (m, (n, (p1, (p2, (l1, (l2, c3)))))))))), (ta, ts)) = p
  (+q1, (+q2, +q3)) = q
  +fs = A.size.fits(two, f)
  +d = Nat.sub(Sl.Slice.size(two), 39n)
  ((z0, (Bh.both.trans(23n, e, v, w, 11n, both(23n, two, e, v, 11n, fs, {==}, {==}, h), b), ((answers(two, e, v, w, h, q1, q2, an), (x, (y, ((are(e, v, 1, x, q1, a1), a2), (ls, known(two, e, v, w, x, y, h, kn)))))), (open(two, e, v, h, op),
    (Bh.both.trans(3n, e, v, w, 35n, both(3n, two, e, v, 35n, fs, {==}, {==}, h), m), (Bh.both.trans(d, e, v, w, 39n, both(d, two, e, v, 39n, fs, {==}, (%Equal.sym(Nat, Nat.add(39n, d), Sl.Slice.size(two), K.le.sub(39n, Sl.Slice.size(two), {==})) : Gc.Le(_, Sl.Slice.size(two)); K.le.refl(Sl.Slice.size(two))), h), n),
      (page(e, v, w, 34, 1, read(two, e, v, 34n, {==}, {==}, h), p1), (page(e, v, w, 38, 2, read(two, e, v, 38n, {==}, {==}, h), p2), (longer(e, v, w, 1, q1, l1), (longer(e, v, w, 2, q2, l2), Equal.trans(MB(), Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(e, 3), c3, Equal.sym(MB(), Mm.Buffers.at(e, 3), Mm.Buffers.at(v, 3), q3)))))))))))), ((%Equal.sym(MB(), Mm.Buffers.at(e, 2), Mm.Buffers.at(v, 2), q2) : {N.Buffer.all(Mm.Buffers.at(w, 2)) == N.Buffer.all(_) : Maybe<&2, Mt.Tree<Word(Nu.n32())>>}; ta), Equal.trans(Mu(), W.Size(w, 0), W.Size(v, 0), W.Size(e, 0), ts, Equal.trans(Mu(), W.Size(v, 0), Some{Gr.U(Sl.Slice.size(two))}, W.Size(e, 0), sv, Equal.sym(Mu(), W.Size(e, 0), Some{Gr.U(Sl.Slice.size(two))}, se)))))

# LEMMA
def breaks(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +f: A.Fits(two), +h: Qu.Rides(two, e, v), +se: {W.Size(e, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +sv: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, p: N.Break.puts(v, w, two)) -> N.Break.puts(e, w, two):
  breaks.of(two, e, v, w, f, h, se, sv, p, at(two, e, v, h))

def one.of(+e: Mm.Buffers, +v: Mm.Buffers, h: Sc.Shared.same(e, v)) -> At(e, v, 1):
  (a, _) = h
  a

def one(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +h: Qu.Rides(two, e, v)) -> At(e, v, 1):
  one.of(e, v, at(two, e, v, h))

def grown(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +h: Qu.Rides(two, e, v), a: N.Break.grown(v, w)) -> N.Break.grown(e, w):
  (z0, (+p, (+q, ((a1, a2), l)))) = a
  (high(two, e, v, 0n, 0, {==}, {==}, h, z0), (p, (q, ((are(e, v, 1, p, one(two, e, v, h), a1), a2), l))))

# LEMMA
def unasked(+e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +r: {Me.Read(e, 0, 0) == Me.Read(v, 0, 0) : Mu()}, h: N.Unasked(v, w)) -> N.Unasked(e, w):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{Equal.trans(Mu(), Me.Read(w, 0, 0), Me.Read(v, 0, 0), Me.Read(e, 0, 0), a, Equal.sym(Mu(), Me.Read(e, 0, 0), Me.Read(v, 0, 0), r))}

def next(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +la: Bool, +b: Bool, +h: Qu.Rides(two, e, v), a: N.Break.next(la, v, w, b)) -> N.Break.next(la, e, w, b):
  match a:
    case Inl{Tuple{a, x}}:
      Inl{(high(two, e, v, 0n, 4, {==}, {==}, h, a), x)}
    case Inr{Tuple{a, Tuple{x, Inl{r}}}}:
      Inr{(grown(two, e, v, w, h, a), (x, Inl{r}))}
    case Inr{Tuple{a, Tuple{x, Inr{Tuple{r, q}}}}}:
      Inr{(grown(two, e, v, w, h, a), (x, Inr{(Bh.both.trans(3n, e, v, w, 3n, three(two, e, v, h), r), unasked(e, v, w, read(two, e, v, 0n, {==}, {==}, h), q))}))}

# The end of a dispatch with no question
# --------------------------------------

# the status is 0 already
def Zero(+m: Mm.Buffers) -> Mm.Buffers:
  Sv.Spirv.with_control(m, 0, 0)

def zero.if(b: Bool, +m: Mm.Buffers, +j: U32, +e: {U32.is_eq(j, 0) == b : Bool}, +i0: W.In(m, 0, 0), +st: S.Control.is(m, 0, 0)) -> {Me.Read(m, 0, j) == Me.Read(Zero(m), 0, j) : Mu()}:
  match b:
    case False{}:
      Equal.sym(Mu(), Me.Read(Zero(m), 0, j), Me.Read(m, 0, j), Wh.kept(m, 0, 0, j, i0, e))
    case True{}:
      %Equal.sym(U32, j, 0, Q.eq.of(j, 0, e)) : {Me.Read(m, 0, _) == Me.Read(Zero(m), 0, _) : Mu()}
      Equal.trans(Mu(), Me.Read(m, 0, 0), Some{0}, Me.Read(Zero(m), 0, 0), st, Equal.sym(Mu(), Me.Read(Zero(m), 0, 0), Some{0}, Bh.zero.read(m, i0)))

def zero.words(n: Nat, +m: Mm.Buffers, +i0: W.In(m, 0, 0), +st: S.Control.is(m, 0, 0)) -> Sc.Words.same(n, m, Zero(m), Gr.U(0n)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      ((%Equal.sym(U32, U32.add(Gr.U(0n), Gr.U(p)), Gr.U(p), Fv.zero.add(Gr.U(p))) : {Me.Read(m, 0, Gr.U(p)) == Me.Read(Zero(m), 0, _) : Mu()}; zero.if(U32.is_eq(Gr.U(p), 0), m, Gr.U(p), {==}, i0, st)), zero.words(p, m, i0, st))

def zero.at(+m: Mm.Buffers, +b: U32, +o: No(U32.is_eq(b, 0))) -> At(m, Zero(m), b):
  Equal.sym(MB(), Mm.Buffers.at(Zero(m), b), Mm.Buffers.at(m, b), Bh.other(m, 0, 0, b, o))

def Regs(z: S.Cpu, +t: U32) -> Bl.Marks():
  match z:
    case S.Cpu{pc, fp, alt, sp, acc}:
      [Bl.Mark{6, pc}, Bl.Mark{7, fp}, Bl.Mark{8, alt}, Bl.Mark{9, sp}, Bl.Mark{10, acc}, Bl.Mark{2, t}]

def regs.owns(z: S.Cpu, +t: U32) -> Qu.Owns(Regs(z, t)):
  match z:
    case S.Cpu{_, _, _, _, _}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))

def regs.on(z: S.Cpu, +t: U32, +v: Mm.Buffers) -> {Bx.On(Regs(z, t), v) == Sv.Spirv.with_control(Fs.Saves(z, v), 2, t) : Mm.Buffers}:
  match z:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      +m1 = Sv.Spirv.with_control(v, 6, pc)
      +m2 = Sv.Spirv.with_control(m1, 7, fp)
      +m3 = Sv.Spirv.with_control(m2, 8, alt)
      +m4 = Sv.Spirv.with_control(m3, 9, sp)
      +m5 = Sv.Spirv.with_control(m4, 10, acc)
      %puts(v, 6, pc) : {Bx.On([Bl.Mark{7, fp}, Bl.Mark{8, alt}, Bl.Mark{9, sp}, Bl.Mark{10, acc}, Bl.Mark{2, t}], _) == Sv.Spirv.with_control(m5, 2, t) : Mm.Buffers}
      %puts(m1, 7, fp) : {Bx.On([Bl.Mark{8, alt}, Bl.Mark{9, sp}, Bl.Mark{10, acc}, Bl.Mark{2, t}], _) == Sv.Spirv.with_control(m5, 2, t) : Mm.Buffers}
      %puts(m2, 8, alt) : {Bx.On([Bl.Mark{9, sp}, Bl.Mark{10, acc}, Bl.Mark{2, t}], _) == Sv.Spirv.with_control(m5, 2, t) : Mm.Buffers}
      %puts(m3, 9, sp) : {Bx.On([Bl.Mark{10, acc}, Bl.Mark{2, t}], _) == Sv.Spirv.with_control(m5, 2, t) : Mm.Buffers}
      %puts(m4, 10, acc) : {Bx.On([Bl.Mark{2, t}], _) == Sv.Spirv.with_control(m5, 2, t) : Mm.Buffers}
      %puts(m5, 2, t) : {_ == Sv.Spirv.with_control(m5, 2, t) : Mm.Buffers}
      {==}

def sized(+two: Nat, +cs: Mm.Buffers, +m: Mm.Buffers, h: S.View.of(cs, 0n, two, m)) -> {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}:
  (_, (s, _)) = h
  s

# LEMMA. The registers z are saved, the status is 0, and t turns come after the next one
def quiet(+two: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +t: U32, +f: A.Fits(two), +g5: Fs.Wrote5(z, v), +h: S.View.of(cs, 0n, two, Fs.Saves(z, v)), +st: S.Control.is(v, 0, 0)) -> Qu.Rides(two, v, Sv.Spirv.with_control(Zero(Fs.Saves(z, v)), 2, t)):
  +m = Fs.Saves(z, v)
  +i0 = {A.in.view(m, cs, two, 0, {==}, f, h) : W.In(m, 0, 0)}
  +g = {Fs.big(two, cs, m, f, h) : Lo.Big(m)}
  +g2 = {Lo.big.move(m, Zero(m), g, size.put(m, 0, 0, g, {==})) : Lo.Big(Zero(m))}
  +s0 = {Equal.trans(Mu(), Me.Read(m, 0, 0), Me.Read(v, 0, 0), Some{0}, Equal.sym(Mu(), Me.Read(v, 0, 0), Me.Read(m, 0, 0), Fs.near(z, v, 0, {==}, {==}, {==}, {==}, {==}, g5)), st) : S.Control.is(m, 0, 0)}
  Inr{(Regs(z, t), (regs.owns(z, t), (%Equal.sym(Mm.Buffers, Bx.On(Regs(z, t), v), Sv.Spirv.with_control(m, 2, t), regs.on(z, t, v)) : S.View.of(Sv.Spirv.with_control(Zero(m), 2, t), 0n, two, _);
    A.first.word(Zero(m), m, Sl.Slice.size(two), 2, t, Lo.wrote(m, 2, t, g, {==}), Lo.wrote(Zero(m), 2, t, g2, {==}), (zero.words(Sl.Slice.size(two), m, i0, s0), (sized(two, cs, m, h), (zero.at(m, 1, {==}), (zero.at(m, 2, {==}), zero.at(m, 3, {==})))))))))}

# The words behind the machine
# ----------------------------

def both.sym(n: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, h: S.Words.both(n, v, 0, i, u, 0, i)) -> S.Words.both(n, u, 0, i, v, 0, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{x, r}:
      +k = {Gr.U(Nat.add(i, p)) : U32}
      (Equal.sym(Mu(), Me.Read(v, 0, k), Me.Read(u, 0, k), x), both.sym(p, v, u, i, r))

# LEMMA. e, w: before and after the turn of the walk; v, u: those of the lane
def links(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +f: A.Fits(two), +h: Qu.Rides(two, e, v), +g: Qu.Rides(two, w, u), b: S.Words.both(128n, e, 0, Sl.Slice.links(two), w, 0, Sl.Slice.links(two))) -> S.Words.both(128n, v, 0, Sl.Slice.links(two), u, 0, Sl.Slice.links(two)):
  +o = Sl.Slice.links(two)
  +fs = A.size.fits(two, f)
  +le = {(%K.add.comm(128n, o) : Gc.Le(_, Sl.Slice.size(two)); K.le.refl(Sl.Slice.size(two))) : Gc.Le(Nat.add(o, 128n), Sl.Slice.size(two))}
  Bh.both.trans(128n, v, e, u, o, both.sym(128n, e, v, o, both(128n, two, e, v, o, fs, {==}, le, h)), Bh.both.trans(128n, e, w, u, o, b, both(128n, two, w, u, o, fs, {==}, le, g)))

# a word that stays
def stays(+e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +r: {Me.Read(e, 0, i) == Me.Read(v, 0, i) : Mu()}, h: N.Word.stays(v, w, i)) -> N.Word.stays(e, w, i):
  Equal.trans(Mu(), Me.Read(w, 0, i), Me.Read(v, 0, i), Me.Read(e, 0, i), h, Equal.sym(Mu(), Me.Read(e, 0, i), Me.Read(v, 0, i), r))

def read.count(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +b: U32, +h: Qu.Rides(two, e, v), t: Gc.Alt({b == 1 : U32}, {b == 2 : U32})) -> {Me.Read(e, 0, N.Served.count(b)) == Me.Read(v, 0, N.Served.count(b)) : Mu()}:
  match t:
    case Inl{+a}:
      %Equal.sym(U32, b, 1, a) : {Me.Read(e, 0, N.Served.count(_)) == Me.Read(v, 0, N.Served.count(_)) : Mu()}
      read(two, e, v, 34n, {==}, {==}, h)
    case Inr{+a}:
      %Equal.sym(U32, b, 2, a) : {Me.Read(e, 0, N.Served.count(_)) == Me.Read(v, 0, N.Served.count(_)) : Mu()}
      read(two, e, v, 38n, {==}, {==}, h)

def served.count(+e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +q: U32, +r: {Me.Read(e, 0, i) == Me.Read(v, 0, i) : Mu()}, k: Gc.Alt(S.Control.is(w, i, q), N.Word.stays(v, w, i))) -> Gc.Alt(S.Control.is(w, i, q), N.Word.stays(e, w, i)):
  match k:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{stays(e, v, w, i, r, a)}

# what the host puts for the first lane, as the lane sees it, is what it puts where the walk ends
def served.pages(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +h: Qu.Rides(two, e, v), +q1: At(e, v, 1), +q2: At(e, v, 2), a: N.Served.pages(v, w)) -> N.Served.pages(e, w):
  (+b, (+y, (+p, (+q, ((+tw, (c3, c4)), ((a1, a2), (((w4, (w5, k)), m)))))))) = a
  (b, (y, (p, (q, ((tw, (high(two, e, v, 3n, b, {==}, {==}, h, c3), high(two, e, v, 4n, y, {==}, {==}, h, c4))), ((are.two(e, v, b, p, q1, q2, tw, a1), a2), ((w4, (w5, served.count(e, v, w, N.Served.count(b), q, read.count(two, e, v, b, h, tw), k))), m)))))))

def served.asks(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +h: Qu.Rides(two, e, v), +q1: At(e, v, 1), +q2: At(e, v, 2), a: Gc.Alt(S.Control.is(v, 0, 0), N.Served.pages(v, w))) -> Gc.Alt(S.Control.is(e, 0, 0), N.Served.pages(e, w)):
  match a:
    case Inl{a}:
      Inl{high(two, e, v, 0n, 0, {==}, {==}, h, a)}
    case Inr{a}:
      Inr{served.pages(two, e, v, w, h, q1, q2, a)}

def served.arrays(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +h: Qu.Rides(two, e, v), +q2: At(e, v, 2), a: Gc.Alt(Gc.And(S.Control.is(v, 0, 4), S.Control.is(v, 3, 2)), Gc.And(N.Size.stays(v, w, 2), N.Word.stays(v, w, 38)))) ->
  Gc.Alt(Gc.And(S.Control.is(e, 0, 4), S.Control.is(e, 3, 2)), Gc.And(N.Size.stays(e, w, 2), N.Word.stays(e, w, 38))):
  match a:
    case Inl{Tuple{a, b}}:
      Inl{(high(two, e, v, 0n, 4, {==}, {==}, h, a), high(two, e, v, 3n, 2, {==}, {==}, h, b))}
    case Inr{Tuple{a, b}}:
      Inr{(Equal.sym(Mu(), W.Size(e, 2), W.Size(w, 2), size.at(e, v, 2, q2, W.Size(w, 2), Equal.sym(Mu(), W.Size(w, 2), W.Size(v, 2), a))), stays(e, v, w, 38, read(two, e, v, 38n, {==}, {==}, h), b))}

def Kept.memory(+v: Mm.Buffers, +w: Mm.Buffers, +p: U32, +q: U32) -> Data:
  Gc.Alt(Gc.And({p == q : U32}, Gc.Alt(N.Word.stays(v, w, 34), S.Control.is(w, 34, q))), Gc.And(S.Yes(U32.is_le(p, q)), Gc.Alt(S.Control.is(w, 34, q), N.Pages.asked(v, w))))

def served.memory(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +p: U32, +q: U32, +h: Qu.Rides(two, e, v), a: Kept.memory(v, w, p, q)) -> Kept.memory(e, w, p, q):
  match a:
    case Inl{Tuple{+x, Inl{a}}}:
      Inl{(x, Inl{stays(e, v, w, 34, read(two, e, v, 34n, {==}, {==}, h), a)})}
    case Inl{Tuple{+x, Inr{a}}}:
      Inl{(x, Inr{a})}
    case Inr{Tuple{x, Inl{a}}}:
      Inr{(x, Inl{a})}
    case Inr{Tuple{x, Inr{Tuple{Tuple{a, b}, c}}}}:
      Inr{(x, Inr{((high(two, e, v, 0n, 4, {==}, {==}, h, a), high(two, e, v, 3n, 1, {==}, {==}, h, b)), stays(e, v, w, 34, read(two, e, v, 34n, {==}, {==}, h), c))})}

def served.of(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +h: Qu.Rides(two, e, v), s: Sc.Shared.same(e, v), a: N.Served(0n, v, w)) -> N.Served(0n, e, w):
  (+q1, (+q2, _)) = s
  ((a0, a5), (as, (ar, (+p, (+q, ((a1, a2), m)))))) = a
  ((stays(e, v, w, 1, read(two, e, v, 1n, {==}, {==}, h), a0), a5), (served.asks(two, e, v, w, h, q1, q2, as), (served.arrays(two, e, v, w, h, q2, ar), (p, (q, ((are(e, v, 1, p, q1, a1), a2), served.memory(two, e, v, w, p, q, h, m)))))))

# LEMMA
def served(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +h: Qu.Rides(two, e, v), a: N.Served(0n, v, w)) -> N.Served(0n, e, w):
  served.of(two, e, v, w, h, at(two, e, v, h), a)
