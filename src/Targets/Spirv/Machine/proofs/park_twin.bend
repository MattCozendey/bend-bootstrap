# Two copies in one loop
# ======================
#
# A track takes words from one place to another. LEMMA: when no word that is written is one that is still to read, each word of both tracks comes (got), and all else is as it was (stays).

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
import ./park_kept.bend as Pt

# from the word i of the buffer b on, to the word j of the buffer c on
type Track is Data:
  Track{+b: U32, +i: Nat, +c: U32, +j: Nat}

def From.b(t: Track) -> U32:
  match t:
    case Track{b, _, _, _}:
      b

def From.i(t: Track) -> Nat:
  match t:
    case Track{_, i, _, _}:
      i

def To.c(t: Track) -> U32:
  match t:
    case Track{_, _, c, _}:
      c

def To.j(t: Track) -> Nat:
  match t:
    case Track{_, _, _, j}:
      j

def Get.at(+t: Track, +k: Nat, +v: Mm.Buffers) -> Maybe<&2, U32>:
  Me.Read(v, From.b(t), Gr.U(Nat.add(From.i(t), k)))

# the word k
def Go(+t: Track, +k: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  St.Do(v, To.c(t), Gr.U(Nat.add(To.j(t), k)), Pw.Val(Get.at(t, k, v)))

def Twins(n: Nat, +p: Track, +q: Track, +k: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  match n:
    case 0n:
      v
    case 1n+m:
      Twins(m, p, q, 1n+k, Go(q, k, Go(p, k, v)))

# Places
# ------

# the m words from i on in b, and those from j on in c, are others
def Far(+m: Nat, +b: U32, +i: Nat, +c: U32, +j: Nat) -> Data:
  Either<&2, &2, {U32.is_eq(b, c) == False{} : Bool}, Either<&2, &2, Li.Le(Nat.add(i, m), j), Li.Le(Nat.add(j, m), i)>>

def Bounds(+m: Nat, +t: Track, +v: Mm.Buffers) -> Data:
  K.P2(Pw.Room(v, From.b(t), Nat.add(From.i(t), m)), Pw.Room(v, To.c(t), Nat.add(To.j(t), m)))

def Rooms(+m: Nat, +p: Track, +q: Track, +v: Mm.Buffers) -> Data:
  K.P2(Bounds(m, p, v), Bounds(m, q, v))

# the word y of the buffer d is none that t writes from its word k on
def Off(+m: Nat, +t: Track, +k: Nat, +d: U32, +y: Nat) -> Data:
  Either<&2, &2, {U32.is_eq(To.c(t), d) == False{} : Bool}, Either<&2, &2, Li.Le(1n+y, Nat.add(To.j(t), k)), Li.Le(Nat.add(To.j(t), m), y)>>

def off.next(+m: Nat, +t: Track, +k: Nat, +d: U32, +y: Nat, h: Off(m, t, k, d, y)) -> Off(m, t, 1n+k, d, y):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{g}}:
      Inr{Inl{Li.lin([y, To.j(t), k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, {==}, (g, {==}))}}
    case Inr{Inr{g}}:
      Inr{Inr{g}}

def fits.at(+m: Nat, +j: Nat, +k: Nat, +f: Pc.Fits(Nat.add(j, m)), +lt: Li.Le(1n+k, m)) -> Pc.Fits(Nat.add(j, k)):
  N.fits.le(Nu.n32(), Nat.add(j, k), Nat.add(j, m), K.le.mono(j, k, m, K.lt.weak(k, m, K.le.lt(k, m, lt))), f)

def off.same(+m: Nat, +t: Track, +k: Nat, +d: U32, +y: Nat, +ft: Pc.Fits(Nat.add(To.j(t), m)), +fy: Pc.Fits(y), +lt: Li.Le(1n+k, m), h: Off(m, t, k, d, y)) -> {St.Same(To.c(t), Gr.U(Nat.add(To.j(t), k)), d, Gr.U(y)) == False{} : Bool}:
  match h:
    case Inl{e}:
      Pt.buf.no(To.c(t), d, U32.is_eq(Gr.U(Nat.add(To.j(t), k)), Gr.U(y)), e)
    case Inr{Inl{g}}:
      Pt.word.no(U32.is_eq(To.c(t), d), U32.is_eq(Gr.U(Nat.add(To.j(t), k)), Gr.U(y)), Pp.other.word(Nat.add(To.j(t), k), y, fits.at(m, To.j(t), k, ft, lt), fy, Pt.eq.flip(y, Nat.add(To.j(t), k), Pp.lt.ne(y, Nat.add(To.j(t), k), g))))
    case Inr{Inr{g}}:
      Pt.word.no(U32.is_eq(To.c(t), d), U32.is_eq(Gr.U(Nat.add(To.j(t), k)), Gr.U(y)), Pp.other.word(Nat.add(To.j(t), k), y, fits.at(m, To.j(t), k, ft, lt), fy, Pp.lt.ne(Nat.add(To.j(t), k), y,
        Li.lin([To.j(t), k, m, y], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}, {==}, (lt, (g, {==}))))))

# a word x of a far place
def far.off(+m: Nat, +t: Track, +k: Nat, +d: U32, +i: Nat, +x: Nat, +lt: Li.Le(1n+x, m), h: Far(m, To.c(t), To.j(t), d, i)) -> Off(m, t, k, d, Nat.add(i, x)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{g}}:
      Inr{Inr{K.le.trans(Nat.add(To.j(t), m), i, Nat.add(i, x), g, K.le.add(i, x))}}
    case Inr{Inr{g}}:
      Inr{Inl{Li.lin([To.j(t), k, m, i, x], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, (lt, (g, {==})))}}

# its own word x, after it was written
def own.off(+m: Nat, +t: Track, +x: Nat) -> Off(m, t, 1n+x, To.c(t), Nat.add(To.j(t), x)):
  Inr{Inl{Li.lin([To.j(t), x], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, {==})}}

# One word
# --------

def room.fits(+v: Mm.Buffers, +b: U32, +top: Nat, r: Pw.Room(v, b, top)) -> Pc.Fits(top):
  (_, (_, (_, (_, f)))) = r
  f

def inner(+m: Nat, +j: Nat, +k: Nat, h: Li.Le(1n+k, m)) -> Li.Le(1n+Nat.add(j, k), Nat.add(j, m)):
  Li.lin([j, k, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, {==}, (h, {==}))

def to.in(+m: Nat, +t: Track, +k: Nat, +v: Mm.Buffers, b: Bounds(m, t, v), +lt: Li.Le(1n+k, m)) -> W.In(v, To.c(t), Gr.U(Nat.add(To.j(t), k))):
  (_, r) = b
  Pw.room.in(v, To.c(t), Nat.add(To.j(t), m), r, Nat.add(To.j(t), k), inner(m, To.j(t), k, lt))

def from.in(+m: Nat, +t: Track, +k: Nat, +v: Mm.Buffers, b: Bounds(m, t, v), +lt: Li.Le(1n+k, m)) -> W.In(v, From.b(t), Gr.U(Nat.add(From.i(t), k))):
  (r, _) = b
  Pw.room.in(v, From.b(t), Nat.add(From.i(t), m), r, Nat.add(From.i(t), k), inner(m, From.i(t), k, lt))

def to.fits(+m: Nat, +t: Track, +v: Mm.Buffers, b: Bounds(m, t, v)) -> Pc.Fits(Nat.add(To.j(t), m)):
  (_, r) = b
  room.fits(v, To.c(t), Nat.add(To.j(t), m), r)

def from.fits(+m: Nat, +t: Track, +v: Mm.Buffers, b: Bounds(m, t, v)) -> Pc.Fits(Nat.add(From.i(t), m)):
  (r, _) = b
  room.fits(v, From.b(t), Nat.add(From.i(t), m), r)

# the places of the track s are there after a word of t
def bounds.go(+m: Nat, +t: Track, +k: Nat, +v: Mm.Buffers, +s: Track, b: Bounds(m, s, v), +hi: W.In(v, To.c(t), Gr.U(Nat.add(To.j(t), k)))) -> Bounds(m, s, Go(t, k, v)):
  (r, w) = b
  +x = Pw.Val(Get.at(t, k, v))
  (Pw.room.do(v, To.c(t), Gr.U(Nat.add(To.j(t), k)), x, From.b(s), Nat.add(From.i(s), m), r, hi), Pw.room.do(v, To.c(t), Gr.U(Nat.add(To.j(t), k)), x, To.c(s), Nat.add(To.j(s), m), w, hi))

def go.stays(+m: Nat, +t: Track, +k: Nat, +v: Mm.Buffers, +b: Bounds(m, t, v), +d: U32, +y: Nat, +fy: Pc.Fits(y), +lt: Li.Le(1n+k, m), h: Off(m, t, k, d, y)) -> {Me.Read(Go(t, k, v), d, Gr.U(y)) == Me.Read(v, d, Gr.U(y)) : Maybe<&2, U32>}:
  Pp.stays(v, To.c(t), Gr.U(Nat.add(To.j(t), k)), Pw.Val(Get.at(t, k, v)), d, Gr.U(y), to.in(m, t, k, v, b, lt), off.same(m, t, k, d, y, to.fits(m, t, v, b), fy, lt, h))

def go.got(+m: Nat, +t: Track, +k: Nat, +v: Mm.Buffers, +b: Bounds(m, t, v), +lt: Li.Le(1n+k, m)) -> {Me.Read(Go(t, k, v), To.c(t), Gr.U(Nat.add(To.j(t), k))) == Get.at(t, k, v) : Maybe<&2, U32>}:
  +j = Gr.U(Nat.add(To.j(t), k))
  +i = Gr.U(Nat.add(From.i(t), k))
  +x = Pw.Val(Me.Read(v, From.b(t), i))
  %Equal.sym(Maybe<&2, U32>, Me.Read(v, From.b(t), i), Some{x}, Pw.read.some(v, From.b(t), i, from.in(m, t, k, v, b, lt))) : {Me.Read(St.Do(v, To.c(t), j, x), To.c(t), j) == _ : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Read(St.Do(v, To.c(t), j, x), To.c(t), j), Bool.pick(Maybe<&2, U32>, St.Same(To.c(t), j, To.c(t), j), Some{x}, Me.Read(v, To.c(t), j)), St.get.do(v, To.c(t), j, x, To.c(t), j, to.in(m, t, k, v, b, lt))) : {_ == Some{x} : Maybe<&2, U32>}
  %Equal.sym(Bool, St.Same(To.c(t), j, To.c(t), j), True{}, K.and.i(U32.is_eq(To.c(t), To.c(t)), U32.is_eq(j, j), Wo.same(To.c(t)), Wo.same(j))) : {Bool.pick(Maybe<&2, U32>, _, Some{x}, Me.Read(v, To.c(t), j)) == Some{x} : Maybe<&2, U32>}
  {==}

# Both
# ----

def Two(+p: Track, +q: Track, +k: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  Go(q, k, Go(p, k, v))

def rooms.two(+m: Nat, +p: Track, +q: Track, +k: Nat, +v: Mm.Buffers, r: Rooms(m, p, q, v), +lt: Li.Le(1n+k, m)) -> Rooms(m, p, q, Two(p, q, k, v)):
  (+bp, +bq) = r
  +u = Go(p, k, v)
  +ip = to.in(m, p, k, v, bp, lt)
  +bq1 = bounds.go(m, p, k, v, q, bq, ip)
  +iq = to.in(m, q, k, u, bq1, lt)
  (bounds.go(m, q, k, u, p, bounds.go(m, p, k, v, p, bp, ip), iq), bounds.go(m, q, k, u, q, bq1, iq))

def two.stays(+m: Nat, +p: Track, +q: Track, +k: Nat, +v: Mm.Buffers, r: Rooms(m, p, q, v), +d: U32, +y: Nat, +fy: Pc.Fits(y), +lt: Li.Le(1n+k, m), +hp: Off(m, p, k, d, y), +hq: Off(m, q, k, d, y)) -> {Me.Read(Two(p, q, k, v), d, Gr.U(y)) == Me.Read(v, d, Gr.U(y)) : Maybe<&2, U32>}:
  (+bp, +bq) = r
  +u = Go(p, k, v)
  Equal.trans(Maybe<&2, U32>, Me.Read(Two(p, q, k, v), d, Gr.U(y)), Me.Read(u, d, Gr.U(y)), Me.Read(v, d, Gr.U(y)), go.stays(m, q, k, u, bounds.go(m, p, k, v, q, bq, to.in(m, p, k, v, bp, lt)), d, y, fy, lt, hq), go.stays(m, p, k, v, bp, d, y, fy, lt, hp))

def more(+n: Nat, +k: Nat, +m: Nat, h: Li.Le(Nat.add(1n+n, k), m)) -> Li.Le(1n+k, m):
  Li.lin([n, k, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (h, {==}))

def later(+n: Nat, +k: Nat, +m: Nat, h: Li.Le(Nat.add(1n+n, k), m)) -> Li.Le(Nat.add(n, 1n+k), m):
  %Equal.sym(Nat, Nat.add(n, 1n+k), 1n+Nat.add(n, k), K.add.succ(n, k)) : Li.Le(_, m)
  h

# LEMMA: a word that neither track writes
def stays(n: Nat, +m: Nat, +p: Track, +q: Track, +k: Nat, +v: Mm.Buffers, +r: Rooms(m, p, q, v), +d: U32, +y: Nat, +fy: Pc.Fits(y), +le: Li.Le(Nat.add(n, k), m), +hp: Off(m, p, k, d, y), +hq: Off(m, q, k, d, y)) -> {Me.Read(Twins(n, p, q, k, v), d, Gr.U(y)) == Me.Read(v, d, Gr.U(y)) : Maybe<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+h):
      +u = Two(p, q, k, v)
      +lt = more(h, k, m, le)
      Equal.trans(Maybe<&2, U32>, Me.Read(Twins(h, p, q, 1n+k, u), d, Gr.U(y)), Me.Read(u, d, Gr.U(y)), Me.Read(v, d, Gr.U(y)),
        stays(h, m, p, q, 1n+k, u, rooms.two(m, p, q, k, v, r, lt), d, y, fy, later(h, k, m, le), off.next(m, p, k, d, y, hp), off.next(m, q, k, d, y, hq)), two.stays(m, p, q, k, v, r, d, y, fy, lt, hp, hq))

# LEMMA: the places stay there
def rooms(n: Nat, +m: Nat, +p: Track, +q: Track, +k: Nat, +v: Mm.Buffers, +r: Rooms(m, p, q, v), +le: Li.Le(Nat.add(n, k), m)) -> Rooms(m, p, q, Twins(n, p, q, k, v)):
  match n:
    case 0n:
      r
    case 1n+(+h):
      rooms(h, m, p, q, 1n+k, Two(p, q, k, v), rooms.two(m, p, q, k, v, r, more(h, k, m, le)), later(h, k, m, le))

# no word that is written is one of a source, or of the other target
def Apart(+m: Nat, +p: Track, +q: Track) -> Data:
  K.P2(Far(m, To.c(p), To.j(p), To.c(q), To.j(q)), K.P2(Far(m, To.c(q), To.j(q), To.c(p), To.j(p)), K.P2(K.P2(Far(m, To.c(p), To.j(p), From.b(p), From.i(p)), Far(m, To.c(q), To.j(q), From.b(p), From.i(p))), K.P2(Far(m, To.c(p), To.j(p), From.b(q), From.i(q)), Far(m, To.c(q), To.j(q), From.b(q), From.i(q))))))

# the first track, or the second one
def This(b: Bool, +p: Track, +q: Track) -> Track:
  match b:
    case True{}:
      p
    case False{}:
      q

def to.off(b: Bool, +m: Nat, +p: Track, +q: Track, +x: Nat, +lt: Li.Le(1n+x, m), h: Apart(m, p, q)) -> K.P2(Off(m, p, 1n+x, To.c(This(b, p, q)), Nat.add(To.j(This(b, p, q)), x)), Off(m, q, 1n+x, To.c(This(b, p, q)), Nat.add(To.j(This(b, p, q)), x))):
  match b h:
    case True{} Tuple{_, Tuple{+g, _}}:
      (own.off(m, p, x), far.off(m, q, 1n+x, To.c(p), To.j(p), x, lt, g))
    case False{} Tuple{+g, _}:
      (far.off(m, p, 1n+x, To.c(q), To.j(q), x, lt, g), own.off(m, q, x))

def from.off(b: Bool, +m: Nat, +p: Track, +q: Track, +k: Nat, +x: Nat, +lt: Li.Le(1n+x, m), h: Apart(m, p, q)) -> K.P2(Off(m, p, k, From.b(This(b, p, q)), Nat.add(From.i(This(b, p, q)), x)), Off(m, q, k, From.b(This(b, p, q)), Nat.add(From.i(This(b, p, q)), x))):
  match b h:
    case True{} Tuple{_, Tuple{_, Tuple{Tuple{+f, +g}, _}}}:
      (far.off(m, p, k, From.b(p), From.i(p), x, lt, f), far.off(m, q, k, From.b(p), From.i(p), x, lt, g))
    case False{} Tuple{_, Tuple{_, Tuple{_, Tuple{+f, +g}}}}:
      (far.off(m, p, k, From.b(q), From.i(q), x, lt, f), far.off(m, q, k, From.b(q), From.i(q), x, lt, g))

def this.fits(b: Bool, +m: Nat, +p: Track, +q: Track, +v: Mm.Buffers, +x: Nat, +lt: Li.Le(1n+x, m), r: Rooms(m, p, q, v)) -> K.P2(Pc.Fits(Nat.add(From.i(This(b, p, q)), x)), Pc.Fits(Nat.add(To.j(This(b, p, q)), x))):
  match b r:
    case True{} Tuple{+bp, _}:
      (fits.at(m, From.i(p), x, from.fits(m, p, v, bp), lt), fits.at(m, To.j(p), x, to.fits(m, p, v, bp), lt))
    case False{} Tuple{_, +bq}:
      (fits.at(m, From.i(q), x, from.fits(m, q, v, bq), lt), fits.at(m, To.j(q), x, to.fits(m, q, v, bq), lt))

# the word k itself comes
def two.got(b: Bool, +m: Nat, +p: Track, +q: Track, +k: Nat, +v: Mm.Buffers, r: Rooms(m, p, q, v), h: Apart(m, p, q), +lt: Li.Le(1n+k, m)) ->
  {Me.Read(Two(p, q, k, v), To.c(This(b, p, q)), Gr.U(Nat.add(To.j(This(b, p, q)), k))) == Get.at(This(b, p, q), k, v) : Maybe<&2, U32>}:
  match b r h:
    case True{} Tuple{+bp, +bq} Tuple{_, Tuple{+g, _}}:
      +u = Go(p, k, v)
      +y = Nat.add(To.j(p), k)
      Equal.trans(Maybe<&2, U32>, Me.Read(Go(q, k, u), To.c(p), Gr.U(y)), Me.Read(u, To.c(p), Gr.U(y)), Get.at(p, k, v),
        go.stays(m, q, k, u, bounds.go(m, p, k, v, q, bq, to.in(m, p, k, v, bp, lt)), To.c(p), y, fits.at(m, To.j(p), k, to.fits(m, p, v, bp), lt), lt, far.off(m, q, k, To.c(p), To.j(p), k, lt, g)),
        go.got(m, p, k, v, bp, lt))
    case False{} Tuple{+bp, +bq} Tuple{_, Tuple{_, Tuple{_, Tuple{+f, _}}}}:
      +u = Go(p, k, v)
      Equal.trans(Maybe<&2, U32>, Me.Read(Go(q, k, u), To.c(q), Gr.U(Nat.add(To.j(q), k))), Get.at(q, k, u), Get.at(q, k, v),
        go.got(m, q, k, u, bounds.go(m, p, k, v, q, bq, to.in(m, p, k, v, bp, lt)), lt),
        go.stays(m, p, k, v, bp, From.b(q), Nat.add(From.i(q), k), fits.at(m, From.i(q), k, from.fits(m, q, v, bq), lt), lt, far.off(m, p, k, From.b(q), From.i(q), k, lt, f)))

def two.kept(+m: Nat, +p: Track, +q: Track, +k: Nat, +v: Mm.Buffers, +r: Rooms(m, p, q, v), +d: U32, +y: Nat, -z: Nat, f: K.P2(Pc.Fits(y), Pc.Fits(z)), +lt: Li.Le(1n+k, m), h: K.P2(Off(m, p, k, d, y), Off(m, q, k, d, y))) -> {Me.Read(Two(p, q, k, v), d, Gr.U(y)) == Me.Read(v, d, Gr.U(y)) : Maybe<&2, U32>}:
  (+fy, _) = f
  (+hp, +hq) = h
  two.stays(m, p, q, k, v, r, d, y, fy, lt, hp, hq)

def rest.kept(+n: Nat, +m: Nat, +p: Track, +q: Track, +k: Nat, +v: Mm.Buffers, +r: Rooms(m, p, q, v), +d: U32, +y: Nat, -z: Nat, f: K.P2(Pc.Fits(z), Pc.Fits(y)), +le: Li.Le(Nat.add(n, k), m), h: K.P2(Off(m, p, k, d, y), Off(m, q, k, d, y))) -> {Me.Read(Twins(n, p, q, k, v), d, Gr.U(y)) == Me.Read(v, d, Gr.U(y)) : Maybe<&2, U32>}:
  (_, +fy) = f
  (+hp, +hq) = h
  stays(n, m, p, q, k, v, r, d, y, fy, le, hp, hq)

def got.now(+s: Nat, +b: Bool, +m: Nat, +p: Track, +q: Track, +k: Nat, +x: Nat, +v: Mm.Buffers, +r: Rooms(m, p, q, v), +h: Apart(m, p, q), +e: {x == k : Nat}, +le: Li.Le(Nat.add(1n+s, k), m)) ->
  {Me.Read(Twins(1n+s, p, q, k, v), To.c(This(b, p, q)), Gr.U(Nat.add(To.j(This(b, p, q)), x))) == Get.at(This(b, p, q), x, v) : Maybe<&2, U32>}:
  +t = This(b, p, q)
  +u = Two(p, q, k, v)
  +lt = more(s, k, m, le)
  %Equal.sym(Nat, x, k, e) : {Me.Read(Twins(s, p, q, 1n+k, u), To.c(t), Gr.U(Nat.add(To.j(t), _))) == Get.at(t, _, v) : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Me.Read(Twins(s, p, q, 1n+k, u), To.c(t), Gr.U(Nat.add(To.j(t), k))), Me.Read(u, To.c(t), Gr.U(Nat.add(To.j(t), k))), Get.at(t, k, v),
    rest.kept(s, m, p, q, 1n+k, u, rooms.two(m, p, q, k, v, r, lt), To.c(t), Nat.add(To.j(t), k), Nat.add(From.i(t), k), this.fits(b, m, p, q, v, k, lt, r), later(s, k, m, le), to.off(b, m, p, q, k, lt, h)),
    two.got(b, m, p, q, k, v, r, h, lt))

# LEMMA: the word x = k + i of each track comes
def got(n: Nat, i: Nat, +b: Bool, +m: Nat, +p: Track, +q: Track, +k: Nat, +x: Nat, +v: Mm.Buffers, +r: Rooms(m, p, q, v), +h: Apart(m, p, q), +e: {x == Nat.add(i, k) : Nat}, +le: Li.Le(Nat.add(n, k), m), +in: Li.Le(1n+i, n), +lx: Li.Le(1n+x, m)) ->
  {Me.Read(Twins(n, p, q, k, v), To.c(This(b, p, q)), Gr.U(Nat.add(To.j(This(b, p, q)), x))) == Get.at(This(b, p, q), x, v) : Maybe<&2, U32>}:
  match n i:
    case 0n +i0:
      K.ff({Me.Read(v, To.c(This(b, p, q)), Gr.U(Nat.add(To.j(This(b, p, q)), x))) == Get.at(This(b, p, q), x, v) : Maybe<&2, U32>}, in)
    case 1n+(+s) 0n:
      got.now(s, b, m, p, q, k, x, v, r, h, e, le)
    case 1n+(+s) 1n+(+j):
      +t = This(b, p, q)
      +u = Two(p, q, k, v)
      +lt = more(s, k, m, le)
      Equal.trans(Maybe<&2, U32>, Me.Read(Twins(s, p, q, 1n+k, u), To.c(t), Gr.U(Nat.add(To.j(t), x))), Get.at(t, x, u), Get.at(t, x, v),
        got(s, j, b, m, p, q, 1n+k, x, u, rooms.two(m, p, q, k, v, r, lt), h, (%Equal.sym(Nat, Nat.add(j, 1n+k), 1n+Nat.add(j, k), K.add.succ(j, k)) : {x == _ : Nat}; e), later(s, k, m, le), in, lx),
        two.kept(m, p, q, k, v, r, From.b(t), Nat.add(From.i(t), x), Nat.add(To.j(t), x), this.fits(b, m, p, q, v, x, lx, r), lt, from.off(b, m, p, q, k, x, lx, h)))
