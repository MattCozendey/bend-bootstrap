# The passes of Park while the other lanes write
# ===============================================
#
# park_round.bend runs the passes one after the other. Between two of them the other lanes write too. Others says what they leave: the slice of this lane, its parked place, and the sizes.
# LEMMA passes: each pass runs, whatever the others wrote, and before the last one the lane has moved the same words as alone (At).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/order.bend as Or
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
import ./passes_code.bend as P
import ./park_kept.bend as Pt
import ./park_turn.bend as Tu
import ./park_twin.bend as Tw
import ./park_rows.bend as Pr
import ./park_regs.bend as Re
import ./park_out.bend as Po
import ./park_whole.bend as Pk
import ./park_back.bend as Bk
import ./park_round.bend as Ro

def Vals() -> Data:
  List<&2, U32>

# Words of two buffers that are the same
# --------------------------------------

def MU() -> Data:
  Maybe<&2, U32>

# the n words from the word i of the buffer b of v on are those of the buffer c of w from the word j on
def Both(n: Nat, +v: Mm.Buffers, +b: U32, +i: Nat, +w: Mm.Buffers, +c: U32, +j: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      K.P2({Me.Read(v, b, Gr.U(Nat.add(i, p))) == Me.Read(w, c, Gr.U(Nat.add(j, p))) : MU()}, Both(p, v, b, i, w, c, j))

def both.pick(q: Bool, +p: Nat, +k: Nat, +v: Mm.Buffers, +b: U32, +i: Nat, +w: Mm.Buffers, +c: U32, +j: Nat, +e: {Nat.is_eq(k, p) == q : Bool}, lt: Li.Le(1n+k, 1n+p), h: {Me.Read(v, b, Gr.U(Nat.add(i, p))) == Me.Read(w, c, Gr.U(Nat.add(j, p))) : MU()},
  next: Li.Le(1n+k, p) -> {Me.Read(v, b, Gr.U(Nat.add(i, k))) == Me.Read(w, c, Gr.U(Nat.add(j, k))) : MU()}) -> {Me.Read(v, b, Gr.U(Nat.add(i, k))) == Me.Read(w, c, Gr.U(Nat.add(j, k))) : MU()}:
  match q:
    case True{}:
      %Equal.sym(Nat, k, p, K.eq.nat(k, p, e)) : {Me.Read(v, b, Gr.U(Nat.add(i, _))) == Me.Read(w, c, Gr.U(Nat.add(j, _))) : MU()}
      h
    case False{}:
      next(K.lt.le(k, p, K.lt.before(k, p, K.le.lt(k, 1n+p, lt), e)))

def both.at(n: Nat, +k: Nat, +v: Mm.Buffers, +b: U32, +i: Nat, +w: Mm.Buffers, +c: U32, +j: Nat, h: Both(n, v, b, i, w, c, j), +lt: Li.Le(1n+k, n)) -> {Me.Read(v, b, Gr.U(Nat.add(i, k))) == Me.Read(w, c, Gr.U(Nat.add(j, k))) : MU()}:
  match n h:
    case 0n _:
      K.ff({Me.Read(v, b, Gr.U(Nat.add(i, k))) == Me.Read(w, c, Gr.U(Nat.add(j, k))) : MU()}, lt)
    case 1n+(+p) Tuple{e, r}:
      both.pick(Nat.is_eq(k, p), p, k, v, b, i, w, c, j, {==}, lt, e, g => both.at(p, k, v, b, i, w, c, j, r, g))

def both.refl(n: Nat, +v: Mm.Buffers, +b: U32, +i: Nat) -> Both(n, v, b, i, v, b, i):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      ({==}, both.refl(p, v, b, i))

def both.trans(n: Nat, +v: Mm.Buffers, +b: U32, +i: Nat, +w: Mm.Buffers, +c: U32, +j: Nat, +x: Mm.Buffers, +d: U32, +k: Nat, h: Both(n, v, b, i, w, c, j), g: Both(n, w, c, j, x, d, k)) -> Both(n, v, b, i, x, d, k):
  match n h g:
    case 0n _ _:
      Unit{}
    case 1n+(+p) Tuple{e, r} Tuple{f, s}:
      (Equal.trans(MU(), Me.Read(v, b, Gr.U(Nat.add(i, p))), Me.Read(w, c, Gr.U(Nat.add(j, p))), Me.Read(x, d, Gr.U(Nat.add(k, p))), e, f), both.trans(p, v, b, i, w, c, j, x, d, k, r, s))

def both.sym(n: Nat, +v: Mm.Buffers, +b: U32, +i: Nat, +w: Mm.Buffers, +c: U32, +j: Nat, h: Both(n, v, b, i, w, c, j)) -> Both(n, w, c, j, v, b, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{e, r}:
      (Equal.sym(MU(), Me.Read(v, b, Gr.U(Nat.add(i, p))), Me.Read(w, c, Gr.U(Nat.add(j, p))), e), both.sym(p, v, b, i, w, c, j, r))

# some of the words, from the word s of them on
def both.part(m: Nat, +n: Nat, +s: Nat, +v: Mm.Buffers, +b: U32, +i: Nat, +w: Mm.Buffers, +c: U32, +j: Nat, +h: Both(n, v, b, i, w, c, j), +le: Li.Le(Nat.add(m, s), n)) -> Both(m, v, b, Nat.add(i, s), w, c, Nat.add(j, s)):
  match m:
    case 0n:
      Unit{}
    case 1n+(+p):
      ((%Equal.sym(Nat, Nat.add(Nat.add(i, s), p), Nat.add(i, Nat.add(s, p)), K.add.assoc(i, s, p)) : {Me.Read(v, b, Gr.U(_)) == Me.Read(w, c, Gr.U(Nat.add(Nat.add(j, s), p))) : MU()};
        (%Equal.sym(Nat, Nat.add(Nat.add(j, s), p), Nat.add(j, Nat.add(s, p)), K.add.assoc(j, s, p)) : {Me.Read(v, b, Gr.U(Nat.add(i, Nat.add(s, p)))) == Me.Read(w, c, Gr.U(_)) : MU()};
          both.at(n, Nat.add(s, p), v, b, i, w, c, j, h, (%K.add.comm(p, s) : Li.Le(1n+_, n); le)))),
        both.part(p, n, s, v, b, i, w, c, j, h, K.le.trans(Nat.add(p, s), 1n+Nat.add(p, s), n, K.le.succ(Nat.add(p, s), Nat.add(p, s), K.le.refl(Nat.add(p, s))), le)))

# One write
# ---------

def do.word(+v: Mm.Buffers, +w: Mm.Buffers, +c: U32, +j: U32, +x: U32, +b: U32, +i: U32, +hv: W.In(v, c, j), +hw: W.In(w, c, j), e: {Me.Read(v, b, i) == Me.Read(w, b, i) : MU()}) -> {Me.Read(St.Do(v, c, j, x), b, i) == Me.Read(St.Do(w, c, j, x), b, i) : MU()}:
  %Equal.sym(MU(), Me.Read(St.Do(v, c, j, x), b, i), Bool.pick(MU(), St.Same(c, j, b, i), Some{x}, Me.Read(v, b, i)), St.get.do(v, c, j, x, b, i, hv)) : {_ == Me.Read(St.Do(w, c, j, x), b, i) : MU()}
  %Equal.sym(MU(), Me.Read(St.Do(w, c, j, x), b, i), Bool.pick(MU(), St.Same(c, j, b, i), Some{x}, Me.Read(w, b, i)), St.get.do(w, c, j, x, b, i, hw)) : {Bool.pick(MU(), St.Same(c, j, b, i), Some{x}, Me.Read(v, b, i)) == _ : MU()}
  Equal.cong(MU(), MU(), z => Bool.pick(MU(), St.Same(c, j, b, i), Some{x}, z), Me.Read(v, b, i), Me.Read(w, b, i), e)

def both.do(n: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +i: Nat, +c: U32, +j: U32, +x: U32, +hv: W.In(v, c, j), +hw: W.In(w, c, j), h: Both(n, v, b, i, w, b, i)) -> Both(n, St.Do(v, c, j, x), b, i, St.Do(w, c, j, x), b, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{e, r}:
      (do.word(v, w, c, j, x, b, Gr.U(Nat.add(i, p)), hv, hw, e), both.do(p, v, w, b, i, c, j, x, hv, hw, r))

# The slice and the parked place
# ------------------------------

# how many words the parked place has
def Long(+two: Nat) -> Nat:
  Nat.add(Ps.Two(two), 40n)

def Near(+two: Nat, +a: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  K.P2(Both(Sl.Slice.size(two), v, 0, 0n, w, 0, 0n), Both(Long(two), v, 1, Pw.Note0(a), w, 1, Pw.Note0(a)))

# the sizes of control and of the memory, and the depth of the frames
def Kin(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  K.P2({W.Size(w, 0) == W.Size(v, 0) : MU()}, K.P2({W.Size(w, 1) == W.Size(v, 1) : MU()}, {Me.Read(w, 3, 4) == Me.Read(v, 3, 4) : MU()}))

# what the other lanes leave of the buffers v: w is what this lane finds
def Others(+two: Nat, +a: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  K.P2(Near(two, a, w, v), Kin(v, w))

def near.refl(+two: Nat, +a: Nat, +v: Mm.Buffers) -> Near(two, a, v, v):
  (both.refl(Sl.Slice.size(two), v, 0, 0n), both.refl(Long(two), v, 1, Pw.Note0(a)))

def near.trans(+two: Nat, +a: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +x: Mm.Buffers, h: Near(two, a, v, w), g: Near(two, a, w, x)) -> Near(two, a, v, x):
  (h0, h1) = h
  (g0, g1) = g
  (both.trans(Sl.Slice.size(two), v, 0, 0n, w, 0, 0n, x, 0, 0n, h0, g0), both.trans(Long(two), v, 1, Pw.Note0(a), w, 1, Pw.Note0(a), x, 1, Pw.Note0(a), h1, g1))

def near.do(+two: Nat, +a: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +c: U32, +j: U32, +x: U32, +hv: W.In(v, c, j), +hw: W.In(w, c, j), h: Near(two, a, v, w)) -> Near(two, a, St.Do(v, c, j, x), St.Do(w, c, j, x)):
  (h0, h1) = h
  (both.do(Sl.Slice.size(two), v, w, 0, 0n, c, j, x, hv, hw, h0), both.do(Long(two), v, w, 1, Pw.Note0(a), c, j, x, hv, hw, h1))

def near.slice(+two: Nat, +a: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: Near(two, a, v, w), +y: Nat, +lt: Li.Le(1n+y, Sl.Slice.size(two))) -> {Me.Read(v, 0, Gr.U(y)) == Me.Read(w, 0, Gr.U(y)) : MU()}:
  (h0, _) = h
  both.at(Sl.Slice.size(two), y, v, 0, 0n, w, 0, 0n, h0, lt)

def near.place(+two: Nat, +a: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: Near(two, a, v, w), +y: Nat, +lt: Li.Le(1n+y, Long(two))) -> {Me.Read(v, 1, Gr.U(Nat.add(Pw.Note0(a), y))) == Me.Read(w, 1, Gr.U(Nat.add(Pw.Note0(a), y))) : MU()}:
  (_, h1) = h
  both.at(Long(two), y, v, 1, Pw.Note0(a), w, 1, Pw.Note0(a), h1, lt)

# where a word comes from is in one of them
def near.from(out: Bool, +two: Nat, +a: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: Near(two, a, v, w), +k: Nat, +lt: Li.Le(1n+k, Ps.Two(two))) ->
  {Me.Read(v, Pt.From.buf(out), Gr.U(Nat.add(Pt.From.at(out, two, a), k))) == Me.Read(w, Pt.From.buf(out), Gr.U(Nat.add(Pt.From.at(out, two, a), k))) : MU()}:
  match out:
    case True{}:
      near.slice(two, a, v, w, h, Nat.add(Pw.Frame0(two), k), Pp.frame.lt(two, k, lt))
    case False{}:
      near.place(two, a, v, w, h, k, Pp.more(two, k, lt))

def near.step(+out: Bool, +two: Nat, +a: Nat, +k: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +rv: Pp.Rooms(v, two, a), +rw: Pp.Rooms(w, two, a), +h: Near(two, a, v, w), +lt: Li.Le(1n+k, Ps.Two(two))) -> Near(two, a, Pp.Step(out, two, a, k, v), Pp.Step(out, two, a, k, w)):
  +b = Pt.To.buf(out)
  +j = Gr.U(Nat.add(Pt.To.at(out, two, a), k))
  +i = Gr.U(Nat.add(Pt.From.at(out, two, a), k))
  +x = Pw.Val(Me.Read(v, Pt.From.buf(out), i))
  %Equal.sym(Mm.Buffers, Pp.Step(out, two, a, k, v), St.Do(v, b, j, x), Pt.step.is(out, two, a, k, v)) : Near(two, a, _, Pp.Step(out, two, a, k, w))
  %Equal.sym(Mm.Buffers, Pp.Step(out, two, a, k, w), St.Do(w, b, j, Pw.Val(Me.Read(w, Pt.From.buf(out), i))), Pt.step.is(out, two, a, k, w)) : Near(two, a, St.Do(v, b, j, x), _)
  %near.from(out, two, a, v, w, h, k, lt) : Near(two, a, St.Do(v, b, j, x), St.Do(w, b, j, Pw.Val(_)))
  near.do(two, a, v, w, b, j, x, Pt.to.in(out, v, two, a, rv, k, lt), Pt.to.in(out, w, two, a, rw, k, lt), h)

def near.turn(b: Bool, +out: Bool, +two: Nat, +a: Nat, +k: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +rv: Pp.Rooms(v, two, a), +rw: Pp.Rooms(w, two, a), +h: Near(two, a, v, w), +e: {Nat.is_lt(k, Ps.Two(two)) == b : Bool}) -> Near(two, a, Pp.Turn(b, out, two, a, k, v), Pp.Turn(b, out, two, a, k, w)):
  match b:
    case True{}:
      near.step(out, two, a, k, v, w, rv, rw, h, K.lt.le(k, Ps.Two(two), e))
    case False{}:
      h

# LEMMA: the same words move
def near.moved(n: Nat, +out: Bool, +two: Nat, +a: Nat, +k: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +rv: Pp.Rooms(v, two, a), +rw: Pp.Rooms(w, two, a), +h: Near(two, a, v, w)) -> Near(two, a, Pp.Moved(n, out, two, a, k, v), Pp.Moved(n, out, two, a, k, w)):
  match n:
    case 0n:
      h
    case 1n+(+p):
      +b = Nat.is_lt(k, Ps.Two(two))
      near.moved(p, out, two, a, 1n+k, Pp.Turn(b, out, two, a, k, v), Pp.Turn(b, out, two, a, k, w), Pt.rooms.turn(b, out, v, two, a, k, rv, {==}), Pt.rooms.turn(b, out, w, two, a, k, rw, {==}), near.turn(b, out, two, a, k, v, w, rv, rw, h, {==}))

# Sizes
# -----

def kin.refl(+v: Mm.Buffers) -> Kin(v, v):
  ({==}, ({==}, {==}))

def kin.trans(+v: Mm.Buffers, +w: Mm.Buffers, +x: Mm.Buffers, h: Kin(v, w), g: Kin(w, x)) -> Kin(v, x):
  (h0, (h1, h2)) = h
  (g0, (g1, g2)) = g
  (Equal.trans(MU(), W.Size(x, 0), W.Size(w, 0), W.Size(v, 0), g0, h0), (Equal.trans(MU(), W.Size(x, 1), W.Size(w, 1), W.Size(v, 1), g1, h1), Equal.trans(MU(), Me.Read(x, 3, 4), Me.Read(w, 3, 4), Me.Read(v, 3, 4), g2, h2)))

def room.kin(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +top: Nat, e: {W.Size(w, b) == W.Size(v, b) : MU()}, r: Pw.Room(v, b, top)) -> Pw.Room(w, b, top):
  (+k, (+f, t)) = r
  (k, (Equal.trans(MU(), W.Size(w, b), W.Size(v, b), Some{k}, e, f), t))

def rooms.kin(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +a: Nat, h: Kin(v, w), r: Pp.Rooms(v, two, a)) -> Pp.Rooms(w, two, a):
  (h0, (h1, _)) = h
  (r0, r1) = r
  (room.kin(v, w, 0, Sl.Slice.size(two), h0, r0), room.kin(v, w, 1, Pp.NoteEnd(two, a), h1, r1))

def kin.do(+v: Mm.Buffers, +c: U32, +j: U32, +x: U32, +h: W.In(v, c, j), +nc: {U32.is_eq(c, 3) == False{} : Bool}) -> Kin(v, St.Do(v, c, j, x)):
  (St.do.size(v, c, j, x, 0, h), (St.do.size(v, c, j, x, 1, h), Pp.stays(v, c, j, x, 3, 4, h, Pt.buf.no(c, 3, U32.is_eq(j, 4), nc))))

def to.three(out: Bool) -> {U32.is_eq(Pt.To.buf(out), 3) == False{} : Bool}:
  match out:
    case True{}:
      {==}
    case False{}:
      {==}

def kin.step(+out: Bool, +two: Nat, +a: Nat, +k: Nat, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a), +lt: Li.Le(1n+k, Ps.Two(two))) -> Kin(v, Pp.Step(out, two, a, k, v)):
  +i = Gr.U(Nat.add(Pt.From.at(out, two, a), k))
  %Equal.sym(Mm.Buffers, Pp.Step(out, two, a, k, v), St.Do(v, Pt.To.buf(out), Gr.U(Nat.add(Pt.To.at(out, two, a), k)), Pw.Val(Me.Read(v, Pt.From.buf(out), i))), Pt.step.is(out, two, a, k, v)) : Kin(v, _)
  kin.do(v, Pt.To.buf(out), Gr.U(Nat.add(Pt.To.at(out, two, a), k)), Pw.Val(Me.Read(v, Pt.From.buf(out), i)), Pt.to.in(out, v, two, a, r, k, lt), to.three(out))

def kin.turn(b: Bool, +out: Bool, +two: Nat, +a: Nat, +k: Nat, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a), +e: {Nat.is_lt(k, Ps.Two(two)) == b : Bool}) -> Kin(v, Pp.Turn(b, out, two, a, k, v)):
  match b:
    case True{}:
      kin.step(out, two, a, k, v, r, K.lt.le(k, Ps.Two(two), e))
    case False{}:
      kin.refl(v)

def kin.moved(n: Nat, +out: Bool, +two: Nat, +a: Nat, +k: Nat, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a)) -> Kin(v, Pp.Moved(n, out, two, a, k, v)):
  match n:
    case 0n:
      kin.refl(v)
    case 1n+(+p):
      +b = Nat.is_lt(k, Ps.Two(two))
      +u = Pp.Turn(b, out, two, a, k, v)
      kin.trans(v, u, Pp.Moved(p, out, two, a, 1n+k, u), kin.turn(b, out, two, a, k, v, r, {==}), kin.moved(p, out, two, a, 1n+k, u, Pt.rooms.turn(b, out, v, two, a, k, r, {==})))

# The passes
# ----------

# a word that no pass writes: it is in another buffer than the frames go to, or outside of their place there
def Aside(+out: Bool, +two: Nat, +a: Nat, +c: U32, +x: Nat) -> Data:
  Either<&2, &2, {U32.is_eq(Pt.To.buf(out), c) == False{} : Bool}, Pt.Off(out, two, a, 0n, x)>

def Leaves(+out: Bool, +two: Nat, +a: Nat, +v: Mm.Buffers, +d: Mm.Buffers) -> Type:
  @+c: U32 -> @+x: Nat -> Pc.Fits(x) -> Aside(out, two, a, c, x) -> {Me.Read(d, c, Gr.U(x)) == Me.Read(v, c, Gr.U(x)) : MU()}

# STATEMENT. p passes that are not the last one. The others may write after each of them. E: what is to be said of the last one
def Passes(p: Nat, +out: Bool, +n: U32, +two: Nat, +a: Nat, E: Vals() -> Mm.Buffers -> Type, +vs: Vals(), +v: Mm.Buffers) -> Type:
  match p:
    case 0n:
      E(vs)(v)
    case 1n+(+q):
      Sigma<Vals(), ws => Sigma<Mm.Buffers, d => {Me.Code.run(G.Park.pass(), n, 0, 0, vs, v) == Some{Me.St{ws, d}} : Maybe<&2, Me.St>} & Leaves(out, two, a, v, d) & (@+e: Mm.Buffers -> Others(two, a, d, e) -> Passes(q, out, n, two, a, E, ws, e))>>

# before the last pass, with p passes from the word c on. z: the buffers of a lane that is alone. c1: the word to go on with
def At(+p: Nat, +out: Bool, +two: Nat, +a: Nat, +us: Le.Sets(), +c: Nat, +z: Mm.Buffers, +v: Mm.Buffers, +c1: Nat, +ws: Vals(), +w: Mm.Buffers) -> Data:
  K.P2({c1 == Nat.add(Ro.Words(p), c) : Nat}, K.P2(Ro.Goes(out, ws, two, a, c1, w), K.P2(K.P2(Near(two, a, w, Pp.Moved(Ro.Words(p), out, two, a, c, z)), Kin(v, w)), K.P2(Le.Has.all(us, ws), Le.Room(ws)))))

# the names of us are not the counter
def Names.ok(us: Le.Sets(), +i: U32) -> Bool:
  match us:
    case Nil{}:
      True{}
    case Con{Le.Known{j, _}, rest}:
      Bool.not(U32.is_eq(i, j)) && Names.ok(rest, i)

def not.no(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def has.set(us: Le.Sets(), +vs: Vals(), +i: U32, +x: U32, +o: {Names.ok(us, i) == True{} : Bool}, h: Le.Has.all(us, vs)) -> Le.Has.all(us, Me.With(U32, vs, i, 0, x)):
  match us h:
    case Nil{} _:
      Unit{}
    case Con{Le.Known{+j, +y}, +rest} Tuple{e, es}:
      +oo = o
      (Ps.held.other(vs, i, j, y, x, not.no(U32.is_eq(i, j), K.and.l(Bool.not(U32.is_eq(i, j)), Names.ok(rest, i), oo)), e), has.set(rest, vs, i, x, K.and.r(Bool.not(U32.is_eq(i, j)), Names.ok(rest, i), oo), es))

def room.set(+vs: Vals(), +i: U32, +x: U32, r: Le.Room(vs)) -> Le.Room(Me.With(U32, vs, i, 0, x)):
  Le.room.puts([Le.Known{i, x}], vs, r)

def link.lt(+two: Nat) -> Li.Le(1n+Nat.add(Sl.Slice.links(two), 119n), Sl.Slice.size(two)):
  Po.link.lt(two, 119n, {==})

# the next pass finds what it needs
def goes.others(+out: Bool, +vs: Vals(), +two: Nat, +a: Nat, +c: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: Ro.Goes(out, vs, two, a, c, v), o: Others(two, a, v, w)) -> Ro.Goes(out, vs, two, a, c, w):
  (hw, (r, (x, (y, z)))) = h
  (n, k) = o
  +l = Nat.add(Sl.Slice.links(two), 119n)
  (hw, (rooms.kin(v, w, two, a, k, r), (x, (y, Equal.trans(MU(), Me.Read(w, 0, Gr.U(l)), Me.Read(v, 0, Gr.U(l)), Some{Gr.U(Nat.mul(8n, a))}, near.slice(two, a, w, v, n, l, link.lt(two)), z)))))

def at.next(+p: Nat, +out: Bool, +two: Nat, +a: Nat, +us: Le.Sets(), +c: Nat, +z: Mm.Buffers, +v: Mm.Buffers, +e: Mm.Buffers, +c1: Nat, +ws: Vals(), +w: Mm.Buffers, k: Kin(v, e), h: At(p, out, two, a, us, Nat.add(8n, c), Pp.Moved(8n, out, two, a, c, z), e, c1, ws, w)) -> At(1n+p, out, two, a, us, c, z, v, c1, ws, w):
  (ec, (g, ((ne, kw), r))) = h
  ((%Equal.sym(Nat, Nat.add(Ro.Words(1n+p), c), Nat.add(Ro.Words(p), Nat.add(8n, c)), Ro.words.next(p, c)) : {c1 == _ : Nat}; ec), (g,
    (((%Equal.sym(Mm.Buffers, Pp.Moved(Ro.Words(1n+p), out, two, a, c, z), Pp.Moved(Ro.Words(p), out, two, a, Nat.add(8n, c), Pp.Moved(8n, out, two, a, c, z)), Pt.moved.more(8n, Ro.Words(p), out, two, a, c, z)) : Near(two, a, w, _); ne), kin.trans(v, e, w, k, kw)), r)))

def rooms.goes(+out: Bool, +vs: Vals(), +two: Nat, +a: Nat, +c: Nat, +v: Mm.Buffers, h: Ro.Goes(out, vs, two, a, c, v)) -> Pp.Rooms(v, two, a):
  (_, (r, _)) = h
  r

def rooms.moved(+n: Nat, +out: Bool, +two: Nat, +a: Nat, +k: Nat, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a)) -> Pp.Rooms(Pp.Moved(n, out, two, a, k, v), two, a):
  rooms.kin(v, Pp.Moved(n, out, two, a, k, v), two, a, kin.moved(n, out, two, a, k, v, r), r)

def others.moved(+two: Nat, +a: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +e: Mm.Buffers, +x: Mm.Buffers, k: Kin(v, d), n: Near(two, a, d, x), o: Others(two, a, d, e)) -> K.P2(Near(two, a, e, x), Kin(v, e)):
  (no, ko) = o
  (near.trans(two, a, e, d, x, no, n), kin.trans(v, d, e, k, ko))

def off.from(+out: Bool, +two: Nat, +a: Nat, +c: Nat, +x: Nat, h: Pt.Off(out, two, a, 0n, x)) -> Pt.Off(out, two, a, c, x):
  match h:
    case Inl{g}:
      Inl{K.le.trans(1n+x, Nat.add(Pt.To.at(out, two, a), 0n), Nat.add(Pt.To.at(out, two, a), c), g, K.le.mono(Pt.To.at(out, two, a), 0n, c, K.le.of_zero(c)))}
    case Inr{g}:
      Inr{g}

# where the words go to: there are fits
def To.fit(+out: Bool, +two: Nat, +a: Nat) -> Data:
  Pc.Fits(Nat.add(Pt.To.at(out, two, a), Ps.Two(two)))

def moved.leaves(+m: Nat, +out: Bool, +two: Nat, +a: Nat, +c: Nat, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a), +ft: To.fit(out, two, a), +b: U32, +x: Nat, +fx: Pc.Fits(x), o: Aside(out, two, a, b, x)) -> {Me.Read(Pp.Moved(m, out, two, a, c, v), b, Gr.U(x)) == Me.Read(v, b, Gr.U(x)) : MU()}:
  match o:
    case Inl{g}:
      Pt.buffer(m, out, two, a, c, v, r, b, Gr.U(x), g)
    case Inr{g}:
      Pt.word(m, out, two, a, c, v, r, b, x, fx, ft, off.from(out, two, a, c, x, g))

def passes.next(+p: Nat, +out: Bool, +n: U32, +two: Nat, +a: Nat, -E: Vals() -> Mm.Buffers -> Type, +us: Le.Sets(), +c: Nat, +vs: Vals(), +v: Mm.Buffers, +z: Mm.Buffers, +h: Ro.Goes(out, vs, two, a, c, v), +fi: Ro.Fine(two, a), +ne: Near(two, a, v, z), +rz: Pp.Rooms(z, two, a), +ft: To.fit(out, two, a), +mid: Ro.Middle(1n+p, c, two),
  next: @+e: Mm.Buffers -> K.P2(Near(two, a, e, Pp.Moved(8n, out, two, a, c, z)), Kin(v, e)) -> Ro.Goes(out, Me.With(U32, vs, G.CH(), 0, Gr.U(Nat.add(8n, c))), two, a, Nat.add(8n, c), e) -> Passes(p, out, n, two, a, E, Me.With(U32, vs, G.CH(), 0, Gr.U(Nat.add(8n, c))), e)) -> Passes(1n+p, out, n, two, a, E, vs, v):
  +ws = Me.With(U32, vs, G.CH(), 0, Gr.U(Nat.add(8n, c)))
  +d = Pp.Moved(8n, out, two, a, c, v)
  +rv = {rooms.goes(out, vs, two, a, c, v, h) : Pp.Rooms(v, two, a)}
  (ws, (d, (Ro.one(out, vs, n, two, a, c, v, h, fi, Ro.first.lt(p, c, Ps.Two(two), mid)), (+b => +x => +fx => ox => moved.leaves(8n, out, two, a, c, v, rv, ft, b, x, fx, ox),
    +e => +o => next(e)(others.moved(two, a, v, d, e, Pp.Moved(8n, out, two, a, c, z), kin.moved(8n, out, two, a, c, v, rv), near.moved(8n, out, two, a, c, v, z, rv, rz, ne), o))(goes.others(out, ws, two, a, Nat.add(8n, c), d, e, Ro.goes.next(out, vs, two, a, c, v, h, fi), o))))))

# LEMMA: the passes run, whatever the others write in between. fin: what is proven of the last one, from At
def passes(p: Nat, +out: Bool, +n: U32, +two: Nat, +a: Nat, -E: Vals() -> Mm.Buffers -> Type, +us: Le.Sets(), +c: Nat, +vs: Vals(), +v: Mm.Buffers, +z: Mm.Buffers, +h: Ro.Goes(out, vs, two, a, c, v), +fi: Ro.Fine(two, a), +ne: Near(two, a, v, z), +rz: Pp.Rooms(z, two, a), +ft: To.fit(out, two, a), +mid: Ro.Middle(p, c, two), +hu: Le.Has.all(us, vs), +rv: Le.Room(vs), +o: {Names.ok(us, G.CH()) == True{} : Bool},
  fin: @+c1: Nat -> @+ws: Vals() -> @+w: Mm.Buffers -> At(p, out, two, a, us, c, z, v, c1, ws, w) -> E(ws)(w)) -> Passes(p, out, n, two, a, E, vs, v):
  match p:
    case 0n:
      fin(c)(vs)(v)(({==}, (h, ((ne, kin.refl(v)), (hu, rv)))))
    case 1n+(+q):
      +c8 = Nat.add(8n, c)
      +ws = Me.With(U32, vs, G.CH(), 0, Gr.U(c8))
      +z8 = Pp.Moved(8n, out, two, a, c, z)
      passes.next(q, out, n, two, a, E, us, c, vs, v, z, h, fi, ne, rz, ft, mid, +e => +k => +g =>
        passes(q, out, n, two, a, E, us, c8, ws, e, z8, g, fi, K.p2.fst(Near(two, a, e, z8), Kin(v, e), k), rooms.moved(8n, out, two, a, c, z, rz), ft, (%Ro.words.next(q, c) : Li.Le(1n+_, Ps.Two(two)); mid), has.set(us, vs, G.CH(), Gr.U(c8), o, hu), room.set(vs, G.CH(), Gr.U(c8), rv), o,
          +c1 => +xs => +w => +t => fin(c1)(xs)(w)(at.next(q, out, two, a, us, c, z, v, e, c1, xs, w, K.p2.snd(Near(two, a, e, z8), Kin(v, e), k), t))))
