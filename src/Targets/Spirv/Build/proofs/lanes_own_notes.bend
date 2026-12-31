# What a lane noted since its call, as a list of writes
# =====================================================
#
# LEMMA notes: Notes.put of lanes_now.bend is Puts of lanes_own_view.bend. With it `turn` of lanes_see.bend speaks of the notes of a lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/note_code.bend as Nc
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
