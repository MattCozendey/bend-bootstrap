# What a lane noted since its call, as a list of writes
# =====================================================
#
# LEMMA notes: Notes.put of lanes_now.bend is Puts of lanes_own_view.bend. LEMMA turn: so one turn of the plain machine on the buffers w of the walk is one on what the lane sees, when it touches only words
# that are the same on both sides; and the notes on its end are what the lane then sees. It is for each code: the turn of the machine, and that of the lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_exp.bend as Xt
import ../../Machine/proofs/together_law.bend as Tl
import ../../Machine/proofs/like_code.bend as Lc
import ../../Machine/proofs/note_code.bend as Nc
import ../../Machine/proofs/group.bend as Sl
import ../../Link/proofs/state.bend as Ls
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_view.bend as O

def Cell(+a: Nat, +i: U32, +x: U32) -> Nc.Note:
  Nc.Note{1, U32.add(Ls.At(a), i), x}

def Halves(ys: N.Halfs(), +a: Nat) -> O.Ps():
  match ys:
    case Nil{}:
      Nil{}
    case Con{N.Half{lo, hi}, rest}:
      Con{Cell(a, 0, lo), Con{Cell(a, 1, hi), Halves(rest, 1n+a)}}

# the words that Notes.put writes
def Notes(ys: N.Halfs(), +n: Nat, +s: S.Space) -> O.Ps():
  match ys:
    case Nil{}:
      Nil{}
    case Con{+h, +rest}:
      List.append(&2, Nc.Note, Halves(Con{h, rest}, S.Space.watch(s, n)), [Cell(Nat.sub(S.Space.watch(s, 0n), 1n), 0, Gr.U(Nat.add(n, 1n+List.length(&2, N.Half, rest))))])

def After(v: O.Ms(), +ps: O.Ps()) -> O.Ms():
  Maybe.bind(&2, Mm.Buffers, Mm.Buffers, v, u => O.Puts(ps, u))

def bind.some(m: O.Ms()) -> {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, u => Some{u}) == m : O.Ms()}:
  match m:
    case None{}:
      {==}
    case Some{_}:
      {==}

def after.nil(v: O.Ms()) -> {v == After(v, Nil{}) : O.Ms()}:
  match v:
    case None{}:
      {==}
    case Some{_}:
      {==}

def after.two.of(m: O.Ms(), +a: Nat, +hi: U32, +ps: O.Ps()) -> {After(Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, w => N.Note.put(a, 1, hi, w)), ps) == Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, u => O.Puts(Con{Cell(a, 1, hi), ps}, u)) : O.Ms()}:
  match m:
    case None{}:
      {==}
    case Some{_}:
      {==}

def after.two(v: O.Ms(), +a: Nat, +lo: U32, +hi: U32, +ps: O.Ps()) ->
  {After(Maybe.bind(&2, Mm.Buffers, Mm.Buffers, v, +u => Maybe.bind(&2, Mm.Buffers, Mm.Buffers, N.Note.put(a, 0, lo, u), w => N.Note.put(a, 1, hi, w))), ps) == After(v, Con{Cell(a, 0, lo), Con{Cell(a, 1, hi), ps}}) : O.Ms()}:
  match v:
    case None{}:
      {==}
    case Some{+u}:
      after.two.of(N.Note.put(a, 0, lo, u), a, hi, ps)

def halves(ys: N.Halfs(), +a: Nat, +v: O.Ms()) -> {N.Halves.put(ys, a, v) == After(v, Halves(ys, a)) : O.Ms()}:
  match ys:
    case Nil{}:
      after.nil(v)
    case Con{N.Half{+lo, +hi}, +rest}:
      +v2 = Maybe.bind(&2, Mm.Buffers, Mm.Buffers, v, +u => Maybe.bind(&2, Mm.Buffers, Mm.Buffers, N.Note.put(a, 0, lo, u), w => N.Note.put(a, 1, hi, w)))
      Equal.trans(O.Ms(), N.Halves.put(rest, 1n+a, v2), After(v2, Halves(rest, 1n+a)), After(v, Con{Cell(a, 0, lo), Con{Cell(a, 1, hi), Halves(rest, 1n+a)}}), halves(rest, 1n+a, v2), after.two(v, a, lo, hi, Halves(rest, 1n+a)))

def puts.app.of(m: O.Ms(), +rest: O.Ps(), +qs: O.Ps(), next: @+u: Mm.Buffers -> {O.Puts(List.append(&2, Nc.Note, rest, qs), u) == After(O.Puts(rest, u), qs) : O.Ms()}) ->
  {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, u => O.Puts(List.append(&2, Nc.Note, rest, qs), u)) == After(Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, u => O.Puts(rest, u)), qs) : O.Ms()}:
  match m:
    case None{}:
      {==}
    case Some{+u}:
      next(u)

def puts.app(ps: O.Ps(), +qs: O.Ps(), +m: Mm.Buffers) -> {O.Puts(List.append(&2, Nc.Note, ps, qs), m) == After(O.Puts(ps, m), qs) : O.Ms()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Nc.Note{+b, +i, +x}, +rest}:
      puts.app.of(Me.Write(m, b, i, x), rest, qs, u => puts.app(rest, qs, u))

def last.one(m: O.Ms(), +a: Nat, +x: U32) -> {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, t => N.Note.put(a, 0, x, t)) == After(m, [Cell(a, 0, x)]) : O.Ms()}:
  match m:
    case None{}:
      {==}
    case Some{+u}:
      Equal.sym(O.Ms(), Maybe.bind(&2, Mm.Buffers, Mm.Buffers, N.Note.put(a, 0, x, u), z => Some{z}), N.Note.put(a, 0, x, u), bind.some(N.Note.put(a, 0, x, u)))

# LEMMA
def notes(ys: N.Halfs(), +n: Nat, +s: S.Space, +w: Mm.Buffers) -> {N.Notes.put(ys, n, s, w) == O.Puts(Notes(ys, n, s), w) : O.Ms()}:
  match ys:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      +hs = Halves(Con{h, rest}, S.Space.watch(s, n))
      +a = Nat.sub(S.Space.watch(s, 0n), 1n)
      +x = Gr.U(Nat.add(n, 1n+List.length(&2, N.Half, rest)))
      +m = N.Halves.put(Con{h, rest}, S.Space.watch(s, n), Some{w})
      K.trans3(O.Ms(), Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, t => N.Note.put(a, 0, x, t)), After(m, [Cell(a, 0, x)]), After(O.Puts(hs, w), [Cell(a, 0, x)]), O.Puts(List.append(&2, Nc.Note, hs, [Cell(a, 0, x)]), w),
        last.one(m, a, x), Equal.cong(O.Ms(), O.Ms(), z => After(z, [Cell(a, 0, x)]), m, O.Puts(hs, w), halves(Con{h, rest}, S.Space.watch(s, n), Some{w})), Equal.sym(O.Ms(), O.Puts(List.append(&2, Nc.Note, hs, [Cell(a, 0, x)]), w), After(O.Puts(hs, w), [Cell(a, 0, x)]), puts.app(hs, [Cell(a, 0, x)], w)))

# One code on both sides
# ----------------------

def Words(+two: Nat) -> Nat:
  Nat.sub(Sl.Slice.links(two), 16n)

# the lane 1 + l sees v where the walk is at w, with ys noted behind n others. The answer of the host is the same on both sides: a walk may end with an answer (N.Break.puts), and then has the one that the lane has
def Sees(+l: Nat, +two: Nat, +ys: N.Halfs(), +n: Nat, +s: S.Space, +w: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, t => K.P2({N.Notes.put(ys, n, s, w) == Some{t} : O.Ms()}, K.P2(O.Answer(t, v), S.View.same(1n+l, t, v, two)))>

# WHAT THE OWNER OF A TURN SHOWS: the words that it touches are none that the lane noted, none of the arrays, and of control only registers, frames and the answer of the host
def Fine(+two: Nat, +ys: N.Halfs(), +n: Nat, +s: S.Space, +ts: T.Touches()) -> Data:
  K.P2(O.Frees(Notes(ys, n, s), ts), O.Touches.own(ts, Words(two)))

def After.sees(+l: Nat, +two: Nat, +ys: N.Halfs(), +n: Nat, +s: S.Space, +ws: List<&2, U32>, +w2: Mm.Buffers, r: Maybe<&2, Me.St>) -> Data:
  Sigma<&2, &2, Mm.Buffers, v2 => K.P2({r == Some{Me.St{ws, v2}} : Maybe<&2, Me.St>}, Sees(l, two, ys, n, s, w2, v2))>

def seen.to(+l: Nat, +two: Nat, +ys: N.Halfs(), +n: Nat, +s: S.Space, +ts: T.Touches(), +w: Mm.Buffers, +v: Mm.Buffers, f: Fine(two, ys, n, s, ts), h: Sees(l, two, ys, n, s, w, v)) -> O.Seen(O.Way{Words(two), Notes(ys, n, s)}, ts, w, v):
  (+t, h1) = h
  (e, a) = h1
  (f, (t, (Equal.trans(O.Ms(), O.Puts(Notes(ys, n, s), w), N.Notes.put(ys, n, s, w), Some{t}, Equal.sym(O.Ms(), N.Notes.put(ys, n, s, w), O.Puts(Notes(ys, n, s), w), notes(ys, n, s, w)), e), a)))

def seen.back(+l: Nat, +two: Nat, +ys: N.Halfs(), +n: Nat, +s: S.Space, +ts: T.Touches(), +w: Mm.Buffers, +v: Mm.Buffers, h: O.Seen(O.Way{Words(two), Notes(ys, n, s)}, ts, w, v)) -> Sees(l, two, ys, n, s, w, v):
  (_, h1) = h
  (+t, h2) = h1
  (e, a) = h2
  (t, (Equal.trans(O.Ms(), N.Notes.put(ys, n, s, w), O.Puts(Notes(ys, n, s), w), Some{t}, notes(ys, n, s, w), e), a))

def turn.of(+l: Nat, +two: Nat, +ys: N.Halfs(), +n: Nat, +s: S.Space, +ts: T.Touches(), +ws: List<&2, U32>, +w2: Mm.Buffers, +r: Maybe<&2, Me.St>, h: Lc.Res(~O.Way, ~O.Seen, O.Way{Words(two), Notes(ys, n, s)}, ts, r, Me.St{ws, w2})) -> After.sees(l, two, ys, n, s, ws, w2, r):
  (+v2, h1) = h
  (e, a) = h1
  (v2, (e, seen.back(l, two, ys, n, s, ts, w2, v2, a)))

# LEMMA
def turn(+l: Nat, +two: Nat, +ys: N.Halfs(), +n: Nat, +s: S.Space, +c: Sh.Code, +vs: List<&2, U32>, +ws: List<&2, U32>, +w: Mm.Buffers, +v: Mm.Buffers, +w2: Mm.Buffers, h: Sees(l, two, ys, n, s, w, v), +run: {Me.Code.run(c, 0, 0, 0, vs, w) == Some{Me.St{ws, w2}} : Maybe<&2, Me.St>},
  +f: Fine(two, ys, n, s, T.Code.touches(c, 0, 0, 0, vs, w))) -> After.sees(l, two, ys, n, s, ws, w2, Me.Code.run(c, 0, 0, 0, vs, v)):
  +ts = T.Code.touches(c, 0, 0, 0, vs, w)
  turn.of(l, two, ys, n, s, ts, ws, w2, Me.Code.run(c, 0, 0, 0, vs, v), O.code(O.Way{Words(two), Notes(ys, n, s)}, c, 0, 0, 0, vs, ts, w, v, Me.St{ws, w2}, run, Tl.subs.all(ts), seen.to(l, two, ys, n, s, ts, w, v, f, h)))
