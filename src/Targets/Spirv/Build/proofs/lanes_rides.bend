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

# the turn from vs and e touches none of them
def Blind(+vs: List<&2, U32>, +e: Mm.Buffers) -> Data:
  Bl.Misses(Bl.Touch(Ma.Turn(), 0, vs, e), Qu.Six())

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

# LEMMA
def turn(+two: Nat, +vs: List<&2, U32>, +e: Mm.Buffers, +v: Mm.Buffers, +us: List<&2, U32>, +w: Mm.Buffers, +f: A.Fits(two), +r: {Turn(vs, e) == Some{Me.St{us, w}} : Mst()}, +b: Blind(vs, e), h: Qu.Rides(two, e, v)) -> Moved(two, vs, v, us, w):
  match h:
    case Inl{a}:
      %Equal.sym(Mm.Buffers, v, e, a) : Moved(two, vs, _, us, w)
      (w, (r, Inl{{==}}))
    case Inr{Tuple{+ms, Tuple{+o, +vw}}}:
      +ts = Bl.Touch(Ma.Turn(), 0, vs, e)
      moved.of(two, vs, v, us, w, ms, o, Fv.code(Ma.Turn(), 0, 0, 0, vs, Bx.On(ms, e), v, Sl.Slice.size(two), us, Bx.On(ms, w), 0, A.size.fits(two, f), Sc.turn.local(), vw,
        Bx.exact(Ma.Turn(), 0, 0, 0, vs, e, Me.St{us, w}, ms, r, Bx.far.of(ms, ts, misses(ms, ts, o, b)))))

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
