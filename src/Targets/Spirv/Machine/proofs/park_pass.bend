# The first lane parks its place: a pass that moves words
# =======================================================
#
# Pass (out): from the word k on, at most 8 words of the frames go to the parked place, or come back from it. The variables stay. out: whether they go there.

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

def Vals() -> Data:
  List<&2, U32>

# One word
# --------

def Step(out: Bool, +two: Nat, +a: Nat, +k: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  match out:
    case True{}:
      St.Do(v, 1, Gr.U(Nat.add(Pw.Note0(a), k)), Pw.Val(Me.Read(v, 0, Gr.U(Nat.add(Pw.Frame0(two), k)))))
    case False{}:
      St.Do(v, 0, Gr.U(Nat.add(Pw.Frame0(two), k)), Pw.Val(Me.Read(v, 1, Gr.U(Nat.add(Pw.Note0(a), k)))))

def Turn(b: Bool, +out: Bool, +two: Nat, +a: Nat, +k: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  match b:
    case True{}:
      Step(out, two, a, k, v)
    case False{}:
      v

# n words, those of them that the frames have
def Moved(n: Nat, +out: Bool, +two: Nat, +a: Nat, +k: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  match n:
    case 0n:
      v
    case 1n+p:
      Moved(p, out, two, a, 1n+k, Turn(Nat.is_lt(k, Ps.Two(two)), out, two, a, k, v))

# the words of a parked place, with those of the entries and the registers behind the frames
def NoteEnd(+two: Nat, +a: Nat) -> Nat:
  Nat.add(Pw.Note0(a), Nat.add(Ps.Two(two), 40n))

def Rooms(+v: Mm.Buffers, +two: Nat, +a: Nat) -> Data:
  K.P2(Pw.Room(v, 0, Sl.Slice.size(two)), Pw.Room(v, 1, NoteEnd(two, a)))

def frame.lt(+two: Nat, +k: Nat, lt: Li.Le(1n+k, Ps.Two(two))) -> Li.Le(1n+Nat.add(Pw.Frame0(two), k), Sl.Slice.size(two)):
  Li.lin([two, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, {==}, (lt, {==}))

def note.lt(+two: Nat, +a: Nat, +k: Nat, lt: Li.Le(1n+k, Nat.add(Ps.Two(two), 40n))) -> Li.Le(1n+Nat.add(Pw.Note0(a), k), NoteEnd(two, a)):
  Li.lin([Pw.Note0(a), k, Nat.add(Ps.Two(two), 40n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, {==}, (lt, {==}))

def frame.in(+v: Mm.Buffers, +two: Nat, +a: Nat, r: Rooms(v, two, a), +k: Nat, +lt: Li.Le(1n+k, Ps.Two(two))) -> W.In(v, 0, Gr.U(Nat.add(Pw.Frame0(two), k))):
  (r0, _) = r
  Pw.room.in(v, 0, Sl.Slice.size(two), r0, Nat.add(Pw.Frame0(two), k), frame.lt(two, k, lt))

def note.in(+v: Mm.Buffers, +two: Nat, +a: Nat, r: Rooms(v, two, a), +k: Nat, +lt: Li.Le(1n+k, Nat.add(Ps.Two(two), 40n))) -> W.In(v, 1, Gr.U(Nat.add(Pw.Note0(a), k))):
  (_, r1) = r
  Pw.room.in(v, 1, NoteEnd(two, a), r1, Nat.add(Pw.Note0(a), k), note.lt(two, a, k, lt))

def more(+two: Nat, +k: Nat, lt: Li.Le(1n+k, Ps.Two(two))) -> Li.Le(1n+k, Nat.add(Ps.Two(two), 40n)):
  K.le.trans(1n+k, Ps.Two(two), Nat.add(Ps.Two(two), 40n), lt, K.le.add(Ps.Two(two), 40n))

def rooms.do(+v: Mm.Buffers, +c: U32, +j: U32, +x: U32, +two: Nat, +a: Nat, r: Rooms(v, two, a), +h: W.In(v, c, j)) -> Rooms(St.Do(v, c, j, x), two, a):
  (r0, r1) = r
  (Pw.room.do(v, c, j, x, 0, Sl.Slice.size(two), r0, h), Pw.room.do(v, c, j, x, 1, NoteEnd(two, a), r1, h))

# another word is as it was
def other.word(+x: Nat, +y: Nat, +fx: Pc.Fits(x), +fy: Pc.Fits(y), lt: {Nat.is_eq(x, y) == False{} : Bool}) -> {U32.is_eq(Gr.U(x), Gr.U(y)) == False{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(Gr.U(x), Gr.U(y)), Nat.cmp(x, y), Q.cmp(Nu.n32(), x, y, fx, fy)) : {Cmp.is_eq(_) == False{} : Bool}
  lt

def stays(+v: Mm.Buffers, +c: U32, +j: U32, +x: U32, +b: U32, +i: U32, +h: W.In(v, c, j), +n: {St.Same(c, j, b, i) == False{} : Bool}) -> {Me.Read(St.Do(v, c, j, x), b, i) == Me.Read(v, b, i) : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Read(St.Do(v, c, j, x), b, i), Bool.pick(Maybe<&2, U32>, St.Same(c, j, b, i), Some{x}, Me.Read(v, b, i)), St.get.do(v, c, j, x, b, i, h)) : {_ == Me.Read(v, b, i) : Maybe<&2, U32>}
  %Equal.sym(Bool, St.Same(c, j, b, i), False{}, n) : {Bool.pick(Maybe<&2, U32>, _, Some{x}, Me.Read(v, b, i)) == Me.Read(v, b, i) : Maybe<&2, U32>}
  {==}

def same.no(+c: U32, b: Bool, h: {b == False{} : Bool}) -> {Bool.and(U32.is_eq(c, 0), b) == False{} : Bool}:
  %Equal.sym(Bool, b, False{}, h) : {Bool.and(U32.is_eq(c, 0), _) == False{} : Bool}
  K.and.f(U32.is_eq(c, 0))

# the word At.park is no word of a frame
def link.far(+two: Nat, +k: Nat, +lt: Li.Le(1n+k, Ps.Two(two))) -> Li.Le(1n+Nat.add(Pw.Frame0(two), k), Nat.add(Sl.Slice.links(two), 119n)):
  Li.lin([two, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.k{119n}}, {==}, (lt, {==}))

def link.end(+two: Nat) -> Li.Le(Nat.add(Sl.Slice.links(two), 119n), Sl.Slice.size(two)):
  Li.lin([two], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.k{119n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, {==}, {==})

def lt.ne(a: Nat, b: Nat, h: Li.Le(1n+a, b)) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+(+p) 0n:
      K.ff({Nat.is_eq(1n+p, 0n) == False{} : Bool}, h)
    case 1n+p 1n+q:
      lt.ne(p, q, h)

def link.stays(out: Bool, +v: Mm.Buffers, +two: Nat, +a: Nat, +k: Nat, +r: Rooms(v, two, a), +fs: Pc.Fits(Sl.Slice.size(two)), +lt: Li.Le(1n+k, Ps.Two(two))) -> {Me.Read(Step(out, two, a, k, v), 0, Gr.U(Nat.add(Sl.Slice.links(two), 119n))) == Me.Read(v, 0, Gr.U(Nat.add(Sl.Slice.links(two), 119n))) : Maybe<&2, U32>}:
  match out:
    case True{}:
      stays(v, 1, Gr.U(Nat.add(Pw.Note0(a), k)), Pw.Val(Me.Read(v, 0, Gr.U(Nat.add(Pw.Frame0(two), k)))), 0, Gr.U(Nat.add(Sl.Slice.links(two), 119n)), note.in(v, two, a, r, k, more(two, k, lt)), {==})
    case False{}:
      +x = Nat.add(Pw.Frame0(two), k)
      +y = Nat.add(Sl.Slice.links(two), 119n)
      stays(v, 0, Gr.U(x), Pw.Val(Me.Read(v, 1, Gr.U(Nat.add(Pw.Note0(a), k)))), 0, Gr.U(y), frame.in(v, two, a, r, k, lt),
        other.word(x, y, N.fits.le(Nu.n32(), x, Sl.Slice.size(two), K.lt.weak(x, Sl.Slice.size(two), K.le.lt(x, Sl.Slice.size(two), frame.lt(two, k, lt))), fs), N.fits.le(Nu.n32(), y, Sl.Slice.size(two), link.end(two), fs), lt.ne(x, y, link.far(two, k, lt))))

def rooms.step(out: Bool, +v: Mm.Buffers, +two: Nat, +a: Nat, +k: Nat, +r: Rooms(v, two, a), +lt: Li.Le(1n+k, Ps.Two(two))) -> Rooms(Step(out, two, a, k, v), two, a):
  match out:
    case True{}:
      rooms.do(v, 1, Gr.U(Nat.add(Pw.Note0(a), k)), Pw.Val(Me.Read(v, 0, Gr.U(Nat.add(Pw.Frame0(two), k)))), two, a, r, note.in(v, two, a, r, k, more(two, k, lt)))
    case False{}:
      rooms.do(v, 0, Gr.U(Nat.add(Pw.Frame0(two), k)), Pw.Val(Me.Read(v, 1, Gr.U(Nat.add(Pw.Note0(a), k)))), two, a, r, frame.in(v, two, a, r, k, lt))

# what holds from one word to the next
def Holds(+vs: Vals(), +two: Nat, +a: Nat, +c: Nat, +v: Mm.Buffers) -> Data:
  K.P2(Rooms(v, two, a), Pw.Env(vs, v, two, a, c))

def env.step(+vs: Vals(), +two: Nat, +a: Nat, +c: Nat, +v: Mm.Buffers, +u: Mm.Buffers, e: Pw.Env(vs, v, two, a, c), s: {Me.Read(u, 0, Gr.U(Nat.add(Sl.Slice.links(two), 119n))) == Me.Read(v, 0, Gr.U(Nat.add(Sl.Slice.links(two), 119n))) : Maybe<&2, U32>}) -> Pw.Env(vs, u, two, a, c):
  (x, (y, z)) = e
  (x, (y, Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(Nat.add(Sl.Slice.links(two), 119n))), Me.Read(v, 0, Gr.U(Nat.add(Sl.Slice.links(two), 119n))), Some{Gr.U(Nat.mul(8n, a))}, s, z)))

def holds.turn(b: Bool, +out: Bool, +vs: Vals(), +two: Nat, +a: Nat, +c: Nat, +k: Nat, +v: Mm.Buffers, +fs: Pc.Fits(Sl.Slice.size(two)), h: Holds(vs, two, a, c, v), +e: {Nat.is_lt(k, Ps.Two(two)) == b : Bool}) -> Holds(vs, two, a, c, Turn(b, out, two, a, k, v)):
  match b h:
    case True{} Tuple{+r, ev}:
      +lt = K.lt.le(k, Ps.Two(two), e)
      (rooms.step(out, v, two, a, k, r, lt), env.step(vs, two, a, c, v, Step(out, two, a, k, v), ev, link.stays(out, v, two, a, k, r, fs, lt)))
    case False{} h0:
      h0

# the code of one word, and of eight
def Put(+i: U32) -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(10)), Ma.Put(1, G.Park.word(i), Sh.Exp.at{0, G.Park.local(i)}, Ma.End()), Ma.Put(0, G.Park.local(i), Sh.Exp.at{1, G.Park.word(i)}, Ma.End()), Ma.End()}

def One(+i: U32) -> Sh.Code:
  Sh.Code.if{Ma.Lt(Ma.Add(G.V(G.CH()), G.K(i)), G.Park.frames()), Put(i), Ma.End(), Ma.End()}

def Some.words(n: Nat, +i: Nat) -> Sh.Code:
  match n:
    case 0n:
      Ma.End()
    case 1n+p:
      Sh.Code.if{Sh.Exp.k{1}, One(Gr.U(i)), Ma.End(), Some.words(p, 1n+i)}

# whether the stage says that they go out
def Way(+vs: Vals(), +out: Bool) -> Data:
  Sigma<&2, &2, U32, st => K.P2(Ps.Held(vs, G.Stage(), st), {U32.is_eq(st, 10) == out : Bool})>

def put.arm(out: Bool, +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +c: Nat, +i: Nat, +k: Nat, +v: Mm.Buffers, +f: Pc.Fits(Nat.mul(8n, a)), +ek: {k == Nat.add(c, i) : Nat}, +r: Rooms(v, two, a), +e: Pw.Env(vs, v, two, a, c), +lt: Li.Le(1n+k, Ps.Two(two))) ->
  {Me.Code.run(Ps.Arm(out, Ma.Put(1, G.Park.word(Gr.U(i)), Sh.Exp.at{0, G.Park.local(Gr.U(i))}, Ma.End()), Ma.Put(0, G.Park.local(Gr.U(i)), Sh.Exp.at{1, G.Park.word(Gr.U(i))}, Ma.End())), n, 0, 0, vs, v) == Some{Me.St{vs, Step(out, two, a, k, v)}} : Maybe<&2, Me.St>}:
  match out:
    case True{}:
      Pw.move(0, G.Park.local(Gr.U(i)), 1, G.Park.word(Gr.U(i)), n, vs, v, Gr.U(Nat.add(Pw.Frame0(two), k)), Gr.U(Nat.add(Pw.Note0(a), k)), Pw.frame.at(vs, v, n, two, a, c, e, i, k, ek), Pw.note.at(vs, v, n, two, a, c, e, i, k, f, ek), frame.in(v, two, a, r, k, lt), note.in(v, two, a, r, k, more(two, k, lt)))
    case False{}:
      Pw.move(1, G.Park.word(Gr.U(i)), 0, G.Park.local(Gr.U(i)), n, vs, v, Gr.U(Nat.add(Pw.Note0(a), k)), Gr.U(Nat.add(Pw.Frame0(two), k)), Pw.note.at(vs, v, n, two, a, c, e, i, k, f, ek), Pw.frame.at(vs, v, n, two, a, c, e, i, k, ek), note.in(v, two, a, r, k, more(two, k, lt)), frame.in(v, two, a, r, k, lt))

def put.word(+out: Bool, +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +c: Nat, +i: Nat, +k: Nat, +v: Mm.Buffers, w: Way(vs, out), +f: Pc.Fits(Nat.mul(8n, a)), +ek: {k == Nat.add(c, i) : Nat}, +r: Rooms(v, two, a), +e: Pw.Env(vs, v, two, a, c), +lt: Li.Le(1n+k, Ps.Two(two))) -> {Me.Code.run(Put(Gr.U(i)), n, 0, 0, vs, v) == Some{Me.St{vs, Step(out, two, a, k, v)}} : Maybe<&2, Me.St>}:
  (+st, (+hs, +es)) = w
  +x = {Ma.Put(1, G.Park.word(Gr.U(i)), Sh.Exp.at{0, G.Park.local(Gr.U(i))}, Ma.End()) : Sh.Code}
  +y = {Ma.Put(0, G.Park.local(Gr.U(i)), Sh.Exp.at{1, G.Park.word(Gr.U(i))}, Ma.End()) : Sh.Code}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Put(Gr.U(i)), n, 0, 0, vs, v), Me.Code.run(Ps.Arm(out, x, y), n, 0, 0, vs, v), Some{Me.St{vs, Step(out, two, a, k, v)}},
    Pw.way(Ma.Eq(G.V(G.Stage()), G.K(10)), x, y, n, vs, v, Me.Bit(U32.is_eq(st, 10)), out, Ps.test(Sh.Bin.eq{}, G.Stage(), 10, n, vs, v, st, Me.Bit(U32.is_eq(st, 10)), hs, {==}), Equal.trans(Bool, U32.is_ne(Me.Bit(U32.is_eq(st, 10)), 0), U32.is_eq(st, 10), out, Le.bit.ne(U32.is_eq(st, 10)), es)),
    put.arm(out, vs, n, two, a, c, i, k, v, f, ek, r, e, lt))

def one.arm(b: Bool, +out: Bool, +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +c: Nat, +i: Nat, +k: Nat, +v: Mm.Buffers, +w: Way(vs, out), +f: Pc.Fits(Nat.mul(8n, a)), +ek: {k == Nat.add(c, i) : Nat}, h: Holds(vs, two, a, c, v), +e: {Nat.is_lt(k, Ps.Two(two)) == b : Bool}) ->
  {Me.Code.run(Ps.Arm(b, Put(Gr.U(i)), Ma.End()), n, 0, 0, vs, v) == Some{Me.St{vs, Turn(b, out, two, a, k, v)}} : Maybe<&2, Me.St>}:
  match b h:
    case True{} Tuple{+r, +ev}:
      put.word(out, vs, n, two, a, c, i, k, v, w, f, ek, r, ev, K.lt.le(k, Ps.Two(two), e))
    case False{} _:
      {==}

def one.at(+out: Bool, +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +c: Nat, +i: Nat, +k: Nat, +v: Mm.Buffers, +ek: {k == Nat.add(c, i) : Nat}, +fk: Pc.Fits(k), +ft: Pc.Fits(Ps.Two(two)), h: Holds(vs, two, a, c, v)) -> {Me.Exp.eval(Ma.Lt(Ma.Add(G.V(G.CH()), G.K(Gr.U(i))), G.Park.frames()), n, vs, v) == Some{Me.Bit(Nat.is_lt(k, Ps.Two(two)))} : Maybe<&2, U32>}:
  (_, +ev) = h
  Pw.inside(vs, v, n, two, a, c, ev, i, k, ek, fk, ft)

def one(+out: Bool, +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +c: Nat, +i: Nat, +k: Nat, +v: Mm.Buffers, +w: Way(vs, out), +f: Pc.Fits(Nat.mul(8n, a)), +ek: {k == Nat.add(c, i) : Nat}, +fk: Pc.Fits(k), +ft: Pc.Fits(Ps.Two(two)), +h: Holds(vs, two, a, c, v)) ->
  {Me.Code.run(One(Gr.U(i)), n, 0, 0, vs, v) == Some{Me.St{vs, Turn(Nat.is_lt(k, Ps.Two(two)), out, two, a, k, v)}} : Maybe<&2, Me.St>}:
  +b = Nat.is_lt(k, Ps.Two(two))
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(One(Gr.U(i)), n, 0, 0, vs, v), Me.Code.run(Ps.Arm(b, Put(Gr.U(i)), Ma.End()), n, 0, 0, vs, v), Some{Me.St{vs, Turn(b, out, two, a, k, v)}},
    Pw.way(Ma.Lt(Ma.Add(G.V(G.CH()), G.K(Gr.U(i))), G.Park.frames()), Put(Gr.U(i)), Ma.End(), n, vs, v, Me.Bit(b), b, one.at(out, vs, n, two, a, c, i, k, v, ek, fk, ft, h), Le.bit.ne(b)), one.arm(b, out, vs, n, two, a, c, i, k, v, w, f, ek, h, {==}))

# LEMMA: the words i to i + j of a pass
def words(j: Nat, +out: Bool, +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +c: Nat, +i: Nat, +k: Nat, +v: Mm.Buffers, +w: Way(vs, out), +f: Pc.Fits(Nat.mul(8n, a)), +ek: {k == Nat.add(c, i) : Nat}, +fk: Pc.Fits(Nat.add(j, k)), +fs: Pc.Fits(Sl.Slice.size(two)), +ft: Pc.Fits(Ps.Two(two)), +h: Holds(vs, two, a, c, v)) ->
  {Me.Code.run(Some.words(j, i), n, 0, 0, vs, v) == Some{Me.St{vs, Moved(j, out, two, a, k, v)}} : Maybe<&2, Me.St>}:
  match j:
    case 0n:
      {==}
    case 1n+(+p):
      +b = Nat.is_lt(k, Ps.Two(two))
      +u = Turn(b, out, two, a, k, v)
      +fk1 = N.fits.part(1n+p, Nu.n32(), k, fk)
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Some.words(1n+p, i), n, 0, 0, vs, v), Me.Code.run(Some.words(p, 1n+i), n, 0, 0, vs, u), Some{Me.St{vs, Moved(p, out, two, a, 1n+k, u)}},
        Le.seq(One(Gr.U(i)), Some.words(p, 1n+i), n, vs, v, vs, u, one(out, vs, n, two, a, c, i, k, v, w, f, ek, fk1, ft, h)),
        words(p, out, vs, n, two, a, c, 1n+i, 1n+k, u, w, f, (%Equal.sym(Nat, Nat.add(c, 1n+i), 1n+Nat.add(c, i), K.add.succ(c, i)) : {1n+k == _ : Nat}; Equal.cong(Nat, Nat, z => 1n+z, k, Nat.add(c, i), ek)), (%Equal.sym(Nat, Nat.add(p, 1n+k), 1n+Nat.add(p, k), K.add.succ(p, k)) : Pc.Fits(_); fk), fs, ft, holds.turn(b, out, vs, two, a, c, k, v, fs, h, {==})))

# the eight words of Park.pass
def eight() -> {Some.words(8n, 0n) == G.Each(~(i => One(i)), 8n, 0) : Sh.Code}:
  {==}
