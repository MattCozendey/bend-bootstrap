# The first lane parks its place: what the passes leave
# =====================================================
#
# LEMMAS: after enough passes each word of the two frames is in the parked place (got), and no word outside of it changed (buffer, word). The same on the way back.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./floats/numbers.bend as Fn
import ./floats/mul.bend as Fm
import ./operand.bend as O
import ./words.bend as Wo
import ./writes.bend as W
import ./stores.bend as St
import ./lets.bend as Le
import ./passes_step.bend as Ps
import ./passes_count.bend as Pc
import ./park_words.bend as Pw
import ./park_pass.bend as Pp

def Vals() -> Data:
  List<&2, U32>

# passes one after the other
def moved.more(n: Nat, +m: Nat, +out: Bool, +two: Nat, +a: Nat, +k: Nat, +v: Mm.Buffers) -> {Pp.Moved(Nat.add(n, m), out, two, a, k, v) == Pp.Moved(m, out, two, a, Nat.add(n, k), Pp.Moved(n, out, two, a, k, v)) : Mm.Buffers}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %K.add.succ(p, k) : {Pp.Moved(Nat.add(p, m), out, two, a, 1n+k, Pp.Turn(Nat.is_lt(k, Ps.Two(two)), out, two, a, k, v)) == Pp.Moved(m, out, two, a, _, Pp.Moved(p, out, two, a, 1n+k, Pp.Turn(Nat.is_lt(k, Ps.Two(two)), out, two, a, k, v))) : Mm.Buffers}
      moved.more(p, m, out, two, a, 1n+k, Pp.Turn(Nat.is_lt(k, Ps.Two(two)), out, two, a, k, v))

# where a word goes to, and where it comes from
def To.buf(out: Bool) -> U32:
  match out:
    case True{}:
      1
    case False{}:
      0

def From.buf(out: Bool) -> U32:
  match out:
    case True{}:
      0
    case False{}:
      1

def To.at(out: Bool, +two: Nat, +a: Nat) -> Nat:
  match out:
    case True{}:
      Pw.Note0(a)
    case False{}:
      Pw.Frame0(two)

def From.at(out: Bool, +two: Nat, +a: Nat) -> Nat:
  match out:
    case True{}:
      Pw.Frame0(two)
    case False{}:
      Pw.Note0(a)

def step.is(out: Bool, +two: Nat, +a: Nat, +k: Nat, +v: Mm.Buffers) -> {Pp.Step(out, two, a, k, v) == St.Do(v, To.buf(out), Gr.U(Nat.add(To.at(out, two, a), k)), Pw.Val(Me.Read(v, From.buf(out), Gr.U(Nat.add(From.at(out, two, a), k))))) : Mm.Buffers}:
  match out:
    case True{}:
      {==}
    case False{}:
      {==}

def to.in(out: Bool, +v: Mm.Buffers, +two: Nat, +a: Nat, +r: Pp.Rooms(v, two, a), +k: Nat, +lt: Li.Le(1n+k, Ps.Two(two))) -> W.In(v, To.buf(out), Gr.U(Nat.add(To.at(out, two, a), k))):
  match out:
    case True{}:
      Pp.note.in(v, two, a, r, k, Pp.more(two, k, lt))
    case False{}:
      Pp.frame.in(v, two, a, r, k, lt)

def from.in(out: Bool, +v: Mm.Buffers, +two: Nat, +a: Nat, +r: Pp.Rooms(v, two, a), +k: Nat, +lt: Li.Le(1n+k, Ps.Two(two))) -> W.In(v, From.buf(out), Gr.U(Nat.add(From.at(out, two, a), k))):
  match out:
    case True{}:
      Pp.frame.in(v, two, a, r, k, lt)
    case False{}:
      Pp.note.in(v, two, a, r, k, Pp.more(two, k, lt))

def rooms.turn(b: Bool, +out: Bool, +v: Mm.Buffers, +two: Nat, +a: Nat, +k: Nat, +r: Pp.Rooms(v, two, a), +e: {Nat.is_lt(k, Ps.Two(two)) == b : Bool}) -> Pp.Rooms(Pp.Turn(b, out, two, a, k, v), two, a):
  match b:
    case True{}:
      Pp.rooms.step(out, v, two, a, k, r, K.lt.le(k, Ps.Two(two), e))
    case False{}:
      r

# What stays
# ----------

def buf.no(+c: U32, +b: U32, +x: Bool, h: {U32.is_eq(c, b) == False{} : Bool}) -> {Bool.and(U32.is_eq(c, b), x) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(c, b), False{}, h) : {Bool.and(_, x) == False{} : Bool}
  {==}

def word.no(+x: Bool, y: Bool, h: {y == False{} : Bool}) -> {Bool.and(x, y) == False{} : Bool}:
  %Equal.sym(Bool, y, False{}, h) : {Bool.and(x, _) == False{} : Bool}
  K.and.f(x)

def turn.stays(b: Bool, +out: Bool, +two: Nat, +a: Nat, +k: Nat, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a), +c: U32, +i: U32, +e: {Nat.is_lt(k, Ps.Two(two)) == b : Bool}, no: Li.Le(1n+k, Ps.Two(two)) -> {St.Same(To.buf(out), Gr.U(Nat.add(To.at(out, two, a), k)), c, i) == False{} : Bool}) ->
  {Me.Read(Pp.Turn(b, out, two, a, k, v), c, i) == Me.Read(v, c, i) : Maybe<&2, U32>}:
  match b:
    case True{}:
      +lt = K.lt.le(k, Ps.Two(two), e)
      %Equal.sym(Mm.Buffers, Pp.Step(out, two, a, k, v), St.Do(v, To.buf(out), Gr.U(Nat.add(To.at(out, two, a), k)), Pw.Val(Me.Read(v, From.buf(out), Gr.U(Nat.add(From.at(out, two, a), k))))), step.is(out, two, a, k, v)) : {Me.Read(_, c, i) == Me.Read(v, c, i) : Maybe<&2, U32>}
      Pp.stays(v, To.buf(out), Gr.U(Nat.add(To.at(out, two, a), k)), Pw.Val(Me.Read(v, From.buf(out), Gr.U(Nat.add(From.at(out, two, a), k)))), c, i, to.in(out, v, two, a, r, k, lt), no(lt))
    case False{}:
      {==}

# LEMMA: the other buffers do not change
def buffer(n: Nat, +out: Bool, +two: Nat, +a: Nat, +k: Nat, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a), +c: U32, +i: U32, +h: {U32.is_eq(To.buf(out), c) == False{} : Bool}) -> {Me.Read(Pp.Moved(n, out, two, a, k, v), c, i) == Me.Read(v, c, i) : Maybe<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +b = Nat.is_lt(k, Ps.Two(two))
      +u = Pp.Turn(b, out, two, a, k, v)
      Equal.trans(Maybe<&2, U32>, Me.Read(Pp.Moved(p, out, two, a, 1n+k, u), c, i), Me.Read(u, c, i), Me.Read(v, c, i), buffer(p, out, two, a, 1n+k, u, rooms.turn(b, out, v, two, a, k, r, {==}), c, i, h),
        turn.stays(b, out, two, a, k, v, r, c, i, {==}, _ => buf.no(To.buf(out), c, U32.is_eq(Gr.U(Nat.add(To.at(out, two, a), k)), i), h)))

# the word x is before the words that go from k on, or after the last one
def Off(+out: Bool, +two: Nat, +a: Nat, +k: Nat, +x: Nat) -> Data:
  Either<&2, &2, Li.Le(1n+x, Nat.add(To.at(out, two, a), k)), Li.Le(Nat.add(To.at(out, two, a), Ps.Two(two)), x)>

def off.next(+out: Bool, +two: Nat, +a: Nat, +k: Nat, +x: Nat, h: Off(out, two, a, k, x)) -> Off(out, two, a, 1n+k, x):
  match h:
    case Inl{g}:
      Inl{Li.lin([x, To.at(out, two, a), k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, {==}, (g, {==}))}
    case Inr{g}:
      Inr{g}

def eq.flip(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      eq.flip(p, q, h)

def off.ne(+out: Bool, +two: Nat, +a: Nat, +k: Nat, +x: Nat, +lt: Li.Le(1n+k, Ps.Two(two)), h: Off(out, two, a, k, x)) -> {Nat.is_eq(Nat.add(To.at(out, two, a), k), x) == False{} : Bool}:
  match h:
    case Inl{g}:
      eq.flip(x, Nat.add(To.at(out, two, a), k), Pp.lt.ne(x, Nat.add(To.at(out, two, a), k), g))
    case Inr{g}:
      Pp.lt.ne(Nat.add(To.at(out, two, a), k), x, Li.lin([To.at(out, two, a), k, two, x], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}, {==}, (lt, (g, {==}))))

def to.fits(+out: Bool, +two: Nat, +a: Nat, +k: Nat, +ft: Pc.Fits(Nat.add(To.at(out, two, a), Ps.Two(two))), +lt: Li.Le(1n+k, Ps.Two(two))) -> Pc.Fits(Nat.add(To.at(out, two, a), k)):
  N.fits.le(Nu.n32(), Nat.add(To.at(out, two, a), k), Nat.add(To.at(out, two, a), Ps.Two(two)), K.le.mono(To.at(out, two, a), k, Ps.Two(two), K.lt.weak(k, Ps.Two(two), K.le.lt(k, Ps.Two(two), lt))), ft)

def word.first(+out: Bool, +two: Nat, +a: Nat, +k: Nat, +c: U32, +x: Nat, +fx: Pc.Fits(x), +ft: Pc.Fits(Nat.add(To.at(out, two, a), Ps.Two(two))), +h: Off(out, two, a, k, x), +lt: Li.Le(1n+k, Ps.Two(two))) -> {St.Same(To.buf(out), Gr.U(Nat.add(To.at(out, two, a), k)), c, Gr.U(x)) == False{} : Bool}:
  word.no(U32.is_eq(To.buf(out), c), U32.is_eq(Gr.U(Nat.add(To.at(out, two, a), k)), Gr.U(x)), Pp.other.word(Nat.add(To.at(out, two, a), k), x, to.fits(out, two, a, k, ft, lt), fx, off.ne(out, two, a, k, x, lt, h)))

# LEMMA: nor the words of the same buffer outside of the place
def word(n: Nat, +out: Bool, +two: Nat, +a: Nat, +k: Nat, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a), +c: U32, +x: Nat, +fx: Pc.Fits(x), +ft: Pc.Fits(Nat.add(To.at(out, two, a), Ps.Two(two))), +h: Off(out, two, a, k, x)) -> {Me.Read(Pp.Moved(n, out, two, a, k, v), c, Gr.U(x)) == Me.Read(v, c, Gr.U(x)) : Maybe<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +b = Nat.is_lt(k, Ps.Two(two))
      +u = Pp.Turn(b, out, two, a, k, v)
      Equal.trans(Maybe<&2, U32>, Me.Read(Pp.Moved(p, out, two, a, 1n+k, u), c, Gr.U(x)), Me.Read(u, c, Gr.U(x)), Me.Read(v, c, Gr.U(x)), word(p, out, two, a, 1n+k, u, rooms.turn(b, out, v, two, a, k, r, {==}), c, x, fx, ft, off.next(out, two, a, k, x, h)),
        turn.stays(b, out, two, a, k, v, r, c, Gr.U(x), {==}, lt => word.first(out, two, a, k, c, x, fx, ft, h, lt)))

# What came
# ---------

def step.got(+out: Bool, +two: Nat, +a: Nat, +k: Nat, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a), +lt: Li.Le(1n+k, Ps.Two(two))) -> {Me.Read(Pp.Step(out, two, a, k, v), To.buf(out), Gr.U(Nat.add(To.at(out, two, a), k))) == Me.Read(v, From.buf(out), Gr.U(Nat.add(From.at(out, two, a), k))) : Maybe<&2, U32>}:
  +j = Gr.U(Nat.add(To.at(out, two, a), k))
  +i = Gr.U(Nat.add(From.at(out, two, a), k))
  +x = Pw.Val(Me.Read(v, From.buf(out), i))
  %Equal.sym(Mm.Buffers, Pp.Step(out, two, a, k, v), St.Do(v, To.buf(out), j, x), step.is(out, two, a, k, v)) : {Me.Read(_, To.buf(out), j) == Me.Read(v, From.buf(out), i) : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Read(v, From.buf(out), i), Some{x}, Pw.read.some(v, From.buf(out), i, from.in(out, v, two, a, r, k, lt))) : {Me.Read(St.Do(v, To.buf(out), j, x), To.buf(out), j) == _ : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Read(St.Do(v, To.buf(out), j, x), To.buf(out), j), Bool.pick(Maybe<&2, U32>, St.Same(To.buf(out), j, To.buf(out), j), Some{x}, Me.Read(v, To.buf(out), j)), St.get.do(v, To.buf(out), j, x, To.buf(out), j, to.in(out, v, two, a, r, k, lt))) : {_ == Some{x} : Maybe<&2, U32>}
  %Equal.sym(Bool, St.Same(To.buf(out), j, To.buf(out), j), True{}, K.and.i(U32.is_eq(To.buf(out), To.buf(out)), U32.is_eq(j, j), Wo.same(To.buf(out)), Wo.same(j))) : {Bool.pick(Maybe<&2, U32>, _, Some{x}, Me.Read(v, To.buf(out), j)) == Some{x} : Maybe<&2, U32>}
  {==}

def apart(out: Bool) -> {U32.is_eq(To.buf(out), From.buf(out)) == False{} : Bool}:
  match out:
    case True{}:
      {==}
    case False{}:
      {==}

def turn.is(+out: Bool, +two: Nat, +a: Nat, +k: Nat, +v: Mm.Buffers, lt: Li.Le(1n+k, Ps.Two(two))) -> {Pp.Turn(Nat.is_lt(k, Ps.Two(two)), out, two, a, k, v) == Pp.Step(out, two, a, k, v) : Mm.Buffers}:
  %Equal.sym(Bool, Nat.is_lt(k, Ps.Two(two)), True{}, K.le.lt(k, Ps.Two(two), lt)) : {Pp.Turn(_, out, two, a, k, v) == Pp.Step(out, two, a, k, v) : Mm.Buffers}
  {==}

def got.first(+p: Nat, +out: Bool, +two: Nat, +a: Nat, +k: Nat, +j: Nat, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a), +ft: Pc.Fits(Nat.add(To.at(out, two, a), Ps.Two(two))), +e: {j == k : Nat}, +lt: Li.Le(1n+j, Ps.Two(two))) ->
  {Me.Read(Pp.Moved(1n+p, out, two, a, k, v), To.buf(out), Gr.U(Nat.add(To.at(out, two, a), j))) == Me.Read(v, From.buf(out), Gr.U(Nat.add(From.at(out, two, a), j))) : Maybe<&2, U32>}:
  +lk = {(%e : Li.Le(1n+_, Ps.Two(two)); lt) : Li.Le(1n+k, Ps.Two(two))}
  +t = To.at(out, two, a)
  +u = Pp.Step(out, two, a, k, v)
  %Equal.sym(Nat, j, k, e) : {Me.Read(Pp.Moved(1n+p, out, two, a, k, v), To.buf(out), Gr.U(Nat.add(t, _))) == Me.Read(v, From.buf(out), Gr.U(Nat.add(From.at(out, two, a), _))) : Maybe<&2, U32>}
  %Equal.sym(Mm.Buffers, Pp.Turn(Nat.is_lt(k, Ps.Two(two)), out, two, a, k, v), u, turn.is(out, two, a, k, v, lk)) : {Me.Read(Pp.Moved(p, out, two, a, 1n+k, _), To.buf(out), Gr.U(Nat.add(t, k))) == Me.Read(v, From.buf(out), Gr.U(Nat.add(From.at(out, two, a), k))) : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Me.Read(Pp.Moved(p, out, two, a, 1n+k, u), To.buf(out), Gr.U(Nat.add(t, k))), Me.Read(u, To.buf(out), Gr.U(Nat.add(t, k))), Me.Read(v, From.buf(out), Gr.U(Nat.add(From.at(out, two, a), k))),
    word(p, out, two, a, 1n+k, u, Pp.rooms.step(out, v, two, a, k, r, lk), To.buf(out), Nat.add(t, k), to.fits(out, two, a, k, ft, lk), ft, Inl{Li.lin([t, k], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, {==})}),
    step.got(out, two, a, k, v, r, lk))

# LEMMA: the word k + i came
def got(n: Nat, i: Nat, +out: Bool, +two: Nat, +a: Nat, +k: Nat, +j: Nat, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a), +ft: Pc.Fits(Nat.add(To.at(out, two, a), Ps.Two(two))), +e: {j == Nat.add(i, k) : Nat}, +lt: Li.Le(1n+j, Ps.Two(two)), +in: Li.Le(1n+i, n)) ->
  {Me.Read(Pp.Moved(n, out, two, a, k, v), To.buf(out), Gr.U(Nat.add(To.at(out, two, a), j))) == Me.Read(v, From.buf(out), Gr.U(Nat.add(From.at(out, two, a), j))) : Maybe<&2, U32>}:
  match n i:
    case 0n +i0:
      K.ff({Me.Read(v, To.buf(out), Gr.U(Nat.add(To.at(out, two, a), j))) == Me.Read(v, From.buf(out), Gr.U(Nat.add(From.at(out, two, a), j))) : Maybe<&2, U32>}, in)
    case 1n+(+p) 0n:
      got.first(p, out, two, a, k, j, v, r, ft, e, lt)
    case 1n+(+p) 1n+(+h):
      +b = Nat.is_lt(k, Ps.Two(two))
      +u = Pp.Turn(b, out, two, a, k, v)
      Equal.trans(Maybe<&2, U32>, Me.Read(Pp.Moved(p, out, two, a, 1n+k, u), To.buf(out), Gr.U(Nat.add(To.at(out, two, a), j))), Me.Read(u, From.buf(out), Gr.U(Nat.add(From.at(out, two, a), j))), Me.Read(v, From.buf(out), Gr.U(Nat.add(From.at(out, two, a), j))),
        got(p, h, out, two, a, 1n+k, j, u, rooms.turn(b, out, v, two, a, k, r, {==}), ft, (%Equal.sym(Nat, Nat.add(h, 1n+k), 1n+Nat.add(h, k), K.add.succ(h, k)) : {j == _ : Nat}; e), lt, in),
        turn.stays(b, out, two, a, k, v, r, From.buf(out), Gr.U(Nat.add(From.at(out, two, a), j)), {==}, _ => buf.no(To.buf(out), From.buf(out), U32.is_eq(Gr.U(Nat.add(To.at(out, two, a), k)), Gr.U(Nat.add(From.at(out, two, a), j))), apart(out))))
