# What a turn reads is there still when the host has answered
# ==========================================================
#
# Between two dispatches the host writes the first words of control, and the words 34 and 38 (N.Break.puts). A turn of a lane does not read these (My.Reads.in). So an instruction that the machine could read before the answer, with its operands
# (Ms.Ins), is there after it.
# LEMMA ins.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/may_loose.bend as Lo
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/step.bend as Ms
import ../../Machine/proofs/back.bend as Bk
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots_host.bend as Bh
import ./lanes_like_host.bend as Lh
import ./lanes_turn_reads.bend as Tr
import ./lanes_over_run.bend as Ov

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Is(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +i: U32) -> Data:
  {Me.Read(v, b, i) == Me.Read(w, b, i) : Mu()}

def far(+k: Nat, +two: Nat, +l: Gc.Le(1n+Nat.add(39n, k), Sl.Slice.size(two))) -> Gc.Le(1n+k, Nat.sub(Sl.Slice.size(two), 39n)):
  Li.le([Nat.mul(32n, two), k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{39n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{128n}, Li.E.a{Li.E.k{128n}, Li.E.v{0n}}}}], Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.a{Li.E.k{217n}, Li.E.v{0n}}, (l, Unit{}), {==})

def less(+k: Nat, +n: Nat, h: Gc.Le(1n+k, n)) -> Yes(Nat.is_lt(k, n)):
  K.le.lt(k, n, h)

# the word x of control
def word(x: Nat, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +h: Yes(My.Reads(Gr.U(x))), +l: Yes(Nat.is_le(1n+x, Sl.Slice.size(two))), +a: S.Words.both(23n, v, 0, 11n, w, 0, 11n), +b: S.Words.both(3n, v, 0, 35n, w, 0, 35n),
  +c: S.Words.both(Nat.sub(Sl.Slice.size(two), 39n), v, 0, 39n, w, 0, 39n)) -> Is(v, w, 0, Gr.U(x)):
  match x h l:
    case 0n h _:
      K.ff(Is(v, w, 0, Gr.U(0n)), h)
    case 1n h _:
      K.ff(Is(v, w, 0, Gr.U(1n)), h)
    case 2n h _:
      K.ff(Is(v, w, 0, Gr.U(2n)), h)
    case 3n h _:
      K.ff(Is(v, w, 0, Gr.U(3n)), h)
    case 4n h _:
      K.ff(Is(v, w, 0, Gr.U(4n)), h)
    case 5n h _:
      K.ff(Is(v, w, 0, Gr.U(5n)), h)
    case 6n h _:
      K.ff(Is(v, w, 0, Gr.U(6n)), h)
    case 7n h _:
      K.ff(Is(v, w, 0, Gr.U(7n)), h)
    case 8n h _:
      K.ff(Is(v, w, 0, Gr.U(8n)), h)
    case 9n h _:
      K.ff(Is(v, w, 0, Gr.U(9n)), h)
    case 10n h _:
      K.ff(Is(v, w, 0, Gr.U(10n)), h)
    case 11n h _:
      Bh.both.at(23n, 0n, v, 0, 11n, w, {==}, a)
    case 12n h _:
      Bh.both.at(23n, 1n, v, 0, 11n, w, {==}, a)
    case 13n h _:
      Bh.both.at(23n, 2n, v, 0, 11n, w, {==}, a)
    case 14n h _:
      Bh.both.at(23n, 3n, v, 0, 11n, w, {==}, a)
    case 15n h _:
      Bh.both.at(23n, 4n, v, 0, 11n, w, {==}, a)
    case 16n h _:
      Bh.both.at(23n, 5n, v, 0, 11n, w, {==}, a)
    case 17n h _:
      Bh.both.at(23n, 6n, v, 0, 11n, w, {==}, a)
    case 18n h _:
      Bh.both.at(23n, 7n, v, 0, 11n, w, {==}, a)
    case 19n h _:
      Bh.both.at(23n, 8n, v, 0, 11n, w, {==}, a)
    case 20n h _:
      Bh.both.at(23n, 9n, v, 0, 11n, w, {==}, a)
    case 21n h _:
      Bh.both.at(23n, 10n, v, 0, 11n, w, {==}, a)
    case 22n h _:
      Bh.both.at(23n, 11n, v, 0, 11n, w, {==}, a)
    case 23n h _:
      Bh.both.at(23n, 12n, v, 0, 11n, w, {==}, a)
    case 24n h _:
      Bh.both.at(23n, 13n, v, 0, 11n, w, {==}, a)
    case 25n h _:
      Bh.both.at(23n, 14n, v, 0, 11n, w, {==}, a)
    case 26n h _:
      Bh.both.at(23n, 15n, v, 0, 11n, w, {==}, a)
    case 27n h _:
      Bh.both.at(23n, 16n, v, 0, 11n, w, {==}, a)
    case 28n h _:
      Bh.both.at(23n, 17n, v, 0, 11n, w, {==}, a)
    case 29n h _:
      Bh.both.at(23n, 18n, v, 0, 11n, w, {==}, a)
    case 30n h _:
      Bh.both.at(23n, 19n, v, 0, 11n, w, {==}, a)
    case 31n h _:
      Bh.both.at(23n, 20n, v, 0, 11n, w, {==}, a)
    case 32n h _:
      Bh.both.at(23n, 21n, v, 0, 11n, w, {==}, a)
    case 33n h _:
      Bh.both.at(23n, 22n, v, 0, 11n, w, {==}, a)
    case 34n h _:
      K.ff(Is(v, w, 0, Gr.U(34n)), h)
    case 35n h _:
      Bh.both.at(3n, 0n, v, 0, 35n, w, {==}, b)
    case 36n h _:
      Bh.both.at(3n, 1n, v, 0, 35n, w, {==}, b)
    case 37n h _:
      Bh.both.at(3n, 2n, v, 0, 35n, w, {==}, b)
    case 38n h _:
      K.ff(Is(v, w, 0, Gr.U(38n)), h)
    case 39n+(+k) _ +l:
      Bh.both.at(Nat.sub(Sl.Slice.size(two), 39n), k, v, 0, 39n, w, less(k, Nat.sub(Sl.Slice.size(two), 39n), far(k, two, l)), c)

def both(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, h: N.Break.puts(v, w, two)) -> Gc.And(S.Words.both(23n, v, 0, 11n, w, 0, 11n), Gc.And(S.Words.both(3n, v, 0, 35n, w, 0, 35n), S.Words.both(Nat.sub(Sl.Slice.size(two), 39n), v, 0, 39n, w, 0, 39n))):
  match h:
    case Tuple{Tuple{_, Tuple{a, Tuple{_, Tuple{_, Tuple{b, Tuple{c, _}}}}}}, _}:
      (a, (b, c))

def long(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, h: N.Break.puts(v, w, two)) -> N.Longer(v, w, 1):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{l, _}}}}}}}}}, _}:
      l

def read.of(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +f: Tr.Fits(two), p: Gc.And(S.Words.both(23n, v, 0, 11n, w, 0, 11n), Gc.And(S.Words.both(3n, v, 0, 35n, w, 0, 35n), S.Words.both(Nat.sub(Sl.Slice.size(two), 39n), v, 0, 39n, w, 0, 39n))), +h: Yes(My.Reads.in(Gr.U(two), i))) -> Is(v, w, 0, i):
  (+a, (+b, +c)) = p
  %Ar.as.nat(i) : Is(v, w, 0, _)
  word(U32.to_nat(i), two, v, w, (%Equal.sym(U32, Gr.U(U32.to_nat(i)), i, Ar.as.nat(i)) : Yes(My.Reads(_)); K.and.l(My.Reads(i), My.Under(Gr.U(two), i), h)),
    K.le.trans(1n+U32.to_nat(i), Sl.Slice.links(two), Sl.Slice.size(two), Tr.under(two, i, f, K.and.r(My.Reads(i), My.Under(Gr.U(two), i), h)), K.le.right(128n, Sl.Slice.links(two))), a, b, c)

# LEMMA
def read(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +f: Tr.Fits(two), +p: N.Break.puts(v, w, two), +h: Yes(My.Reads.in(Gr.U(two), i))) -> Is(v, w, 0, i):
  read.of(two, v, w, i, f, both(v, w, two, p), h)

def at(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, +f: Tr.Fits(two), +p: N.Break.puts(v, w, two), +h: Yes(My.Reads.in(Gr.U(two), i)), r: F.At(v, 0, i, x)) -> F.At(w, 0, i, x):
  %read(two, v, w, i, f, p, h) : {_ == Some{x} : Mu()}
  r

def two.at(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +l: U32, +h: U32, +f: Tr.Fits(two), +p: N.Break.puts(v, w, two), +o: Yes(My.Loads.in(Gr.U(two), i)), r: O.Two(v, 0, i, l, h)) -> O.Two(w, 0, i, l, h):
  (a, b) = r
  (at(two, v, w, i, l, f, p, K.and.l(My.Reads.in(Gr.U(two), i), My.Reads.in(Gr.U(two), U32.add(i, 1)), o), a), at(two, v, w, U32.add(i, 1), h, f, p, K.and.r(My.Reads.in(Gr.U(two), i), My.Reads.in(Gr.U(two), U32.add(i, 1)), o), b))

def mem(+v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, g: N.Longer(v, w, 1), +r: F.At(v, 1, i, x)) -> F.At(w, 1, i, x):
  %Lh.longer.at(v, w, 1, i, g, Lh.in.of.read(v, 1, i, x, r)) : {_ == Some{x} : Mu()}
  r

def code(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +i: U32, +x: U32, +p: N.Break.puts(v, w, two), r: F.At(v, 3, i, x)) -> F.At(w, 3, i, x):
  Bk.told(w, v, i, x, Ov.host.code(v, w, two, p), r)

def arg(o: O.Mode, +two: Nat, +a: U32, +e: U32, +pc: U32, +fp: U32, +v: Mm.Buffers, +w: Mm.Buffers, +l: U32, +h: U32, +f: Tr.Fits(two), +p: N.Break.puts(v, w, two), g: O.Arg(o, Gr.U(two), a, e, pc, fp, v, l, h)) -> O.Arg(o, Gr.U(two), a, e, pc, fp, w, l, h):
  match o g:
    case O.Mode.local{} Tuple{+y, r}:
      (y, two.at(two, v, w, O.Left(U32.add(a, fp), 1n), l, h, f, p, y, r))
    case O.Mode.const{} Tuple{r1, r2}:
      (code(v, w, two, U32.add(pc, a), l, p, r1), code(v, w, two, U32.add(U32.add(pc, a), 1), h, p, r2))
    case O.Mode.cell{+q} Tuple{+y, Tuple{r, Tuple{r1, r2}}}:
      (y, (at(two, v, w, O.Left(U32.add(fp, a), 1n), q, f, p, y, r), (mem(v, w, U32.add(O.Right(q, 2n), O.Left(e, 1n)), l, long(v, w, two, p), r1), mem(v, w, U32.add(U32.add(O.Right(q, 2n), O.Left(e, 1n)), 1), h, long(v, w, two, p), r2))))
    case O.Mode.reg{} Tuple{+y, r}:
      (y, two.at(two, v, w, O.Left(U32.add(a, 0), 1n), l, h, f, p, y, r))

# LEMMA
def ins(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +pc: U32, +fp: U32, +n: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +f: Tr.Fits(two), +p: N.Break.puts(v, w, two), h: Ms.Ins(Gr.U(two), v, pc, fp, n, e, d, xl, xh, yl, yh)) -> Ms.Ins(Gr.U(two), w, pc, fp, n, e, d, xl, xh, yl, yh):
  match h:
    case Tuple{+c, Tuple{+a, Tuple{+b, Tuple{+o, Tuple{+q, Tuple{Tuple{r0, Tuple{r1, Tuple{r2, r3}}}, Tuple{bits, Tuple{x, y}}}}}}}}:
      (c, (a, (b, (o, (q, ((code(v, w, two, pc, c, p, r0), (code(v, w, two, U32.add(pc, 1), a, p, r1), (code(v, w, two, U32.add(pc, 2), b, p, r2), code(v, w, two, U32.add(pc, 3), d, p, r3)))),
        (bits, (arg(o, two, a, e, pc, fp, v, w, xl, xh, f, p, x), arg(q, two, b, e, pc, fp, v, w, yl, yh, f, p, y)))))))))
