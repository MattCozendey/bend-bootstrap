# The first lane parks its place: Park
# ====================================
#
# LEMMA parks: Park of ../group.bend up to Show leaves the buffers Done. The parked place has then the entries (ents), their frames (roots) and the registers (regs); the slice says where it is (link), and the free memory
# starts behind it (free); the other words of the slice stay (slice.kept).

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

def Vals() -> Data:
  List<&2, U32>

# Rooms
# -----

def le.word(+a: Nat, +b: Nat, +fa: Pc.Fits(a), +fb: Pc.Fits(b), le: Li.Le(a, b)) -> {U32.is_le(Gr.U(a), Gr.U(b)) == True{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(Gr.U(a), Gr.U(b)), Nat.cmp(a, b), Q.cmp(Nu.n32(), a, b, fa, fb)) : {Cmp.is_le(_) == True{} : Bool}
  %Equal.sym(Bool, Cmp.is_le(Nat.cmp(a, b)), Nat.is_le(a, b), K.le.cmp(a, b)) : {_ == True{} : Bool}
  le

# fewer words
def room.less(+v: Mm.Buffers, +b: U32, +top: Nat, +low: Nat, r: Pw.Room(v, b, top), +le: Li.Le(low, top)) -> Pw.Room(v, b, low):
  (+n, (e, (g, (c, +f)))) = r
  +fl = N.fits.le(Nu.n32(), low, top, le, f)
  +w = le.word(low, top, fl, f, le)
  (n, (e, (Or.le.trans(Gr.U(low), Gr.U(top), n, w, g), (Or.le.trans(Gr.U(low), Gr.U(top), 1073741824, w, c), fl))))

# the parked place has no word of the frames of the entries
def Away(+two: Nat, +a: Nat, +r: Nat) -> Data:
  Either<&2, &2, Li.Le(Nat.add(r, 16n), Pr.Note1(two, a)), Li.Le(Nat.add(Pr.Note1(two, a), 40n), r)>

# the slice, the parked place and the frames of the entries are there
def Memory(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers) -> Data:
  K.P2(Po.Slice(two, v), K.P2(Re.Place(two, a, 40n, v), Pw.Room(v, 1, Nat.add(r, 16n))))

def note.low(+x: Nat, +m: Nat, +le: Li.Le(m, 24n)) -> Li.Le(Nat.add(Nat.add(x, 16n), m), Nat.add(x, 40n)):
  Li.lin([x, m], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{24n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{16n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{40n}}, {==}, (le, {==}))

def ents.top(+two: Nat) -> Li.Le(Nat.add(Pr.Ent0(two), 16n), Sl.Slice.size(two)):
  Li.lin([two], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.k{64n}}, Li.Ex.k{16n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, {==}, {==})

def tracks(out: Bool, +two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, h: Memory(two, a, r, v)) -> Pr.Both(out, two, a, r, v):
  match out h:
    case True{} Tuple{hs, Tuple{+hp, hr}}:
      ((room.less(v, 0, Sl.Slice.size(two), Nat.add(Pr.Ent0(two), 16n), hs, ents.top(two)), room.less(v, 1, Nat.add(Pr.Note1(two, a), 40n), Nat.add(Pr.Note1(two, a), 16n), hp, K.le.mono(Pr.Note1(two, a), 16n, 40n, {==}))),
        (hr, room.less(v, 1, Nat.add(Pr.Note1(two, a), 40n), Nat.add(Nat.add(Pr.Note1(two, a), 16n), 16n), hp, note.low(Pr.Note1(two, a), 16n, {==}))))
    case False{} Tuple{hs, Tuple{+hp, hr}}:
      ((room.less(v, 1, Nat.add(Pr.Note1(two, a), 40n), Nat.add(Pr.Note1(two, a), 16n), hp, K.le.mono(Pr.Note1(two, a), 16n, 40n, {==})), room.less(v, 0, Sl.Slice.size(two), Nat.add(Pr.Ent0(two), 16n), hs, ents.top(two))),
        (room.less(v, 1, Nat.add(Pr.Note1(two, a), 40n), Nat.add(Nat.add(Pr.Note1(two, a), 16n), 16n), hp, note.low(Pr.Note1(two, a), 16n, {==})), hr))

# the words x and x + 16 of the place, and the frames
def away1(+x: Nat, +r: Nat, h: Either<&2, &2, Li.Le(Nat.add(r, 16n), x), Li.Le(Nat.add(x, 40n), r)>) -> Either<&2, &2, Li.Le(Nat.add(x, 16n), r), Li.Le(Nat.add(r, 16n), x)>:
  match h:
    case Inl{g}:
      Inr{g}
    case Inr{g}:
      Inl{K.le.trans(Nat.add(x, 16n), Nat.add(x, 40n), r, K.le.mono(x, 16n, 40n, {==}), g)}

def away2(+x: Nat, +r: Nat, h: Either<&2, &2, Li.Le(Nat.add(r, 16n), x), Li.Le(Nat.add(x, 40n), r)>) -> Either<&2, &2, Li.Le(Nat.add(Nat.add(x, 16n), 16n), r), Li.Le(Nat.add(r, 16n), Nat.add(x, 16n))>:
  match h:
    case Inl{g}:
      Inr{K.le.trans(Nat.add(r, 16n), x, Nat.add(x, 16n), g, K.le.add(x, 16n))}
    case Inr{g}:
      Inl{K.le.trans(Nat.add(Nat.add(x, 16n), 16n), Nat.add(x, 40n), r, note.low(x, 16n, {==}), g)}

def turn(+x: Nat, +y: Nat, h: Either<&2, &2, Li.Le(Nat.add(x, 16n), y), Li.Le(Nat.add(y, 16n), x)>) -> Either<&2, &2, Li.Le(Nat.add(y, 16n), x), Li.Le(Nat.add(x, 16n), y)>:
  match h:
    case Inl{g}:
      Inr{g}
    case Inr{g}:
      Inl{g}

def apart(out: Bool, +two: Nat, +a: Nat, +r: Nat, +h: Away(two, a, r)) -> Tw.Apart(16n, Pr.Ents(out, two, a), Pr.Roots(out, two, a, r)):
  match out:
    case True{}:
      +x = Pr.Note1(two, a)
      (Inr{Inl{K.le.refl(Nat.add(x, 16n))}}, (Inr{Inr{K.le.refl(Nat.add(x, 16n))}}, ((Inl{{==}}, Inl{{==}}), (Inr{away1(x, r, h)}, Inr{away2(x, r, h)}))))
    case False{}:
      +x = Pr.Note1(two, a)
      (Inl{{==}}, (Inl{{==}}, ((Inl{{==}}, Inr{turn(x, r, away1(x, r, h))}), (Inl{{==}}, Inr{turn(Nat.add(x, 16n), r, away2(x, r, h))}))))

# The buffers after each part
# ---------------------------

def Head1(+two: Nat, +a: Nat, +e: Nat, +w: U32, +v: Mm.Buffers) -> Mm.Buffers:
  Po.Head(two, e, w, a, v)

def Entered(+two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers) -> Mm.Buffers:
  Pr.Copied(16n, True{}, two, a, r, 0n, Head1(two, a, e, w, v))

def Said(+xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers) -> Mm.Buffers:
  Re.Outs(xs, two, a, 32n, Entered(two, a, r, e, w, v))

# where the free memory starts then
def Next(+two: Nat, +a: Nat) -> Nat:
  Nat.add(Nat.add(a, two), 24n)

def Done(+xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers) -> Mm.Buffers:
  Po.D(Said(xs, two, a, r, e, w, v), 16n, Gr.U(Nat.mul(8n, Next(two, a))))

def Eight(+e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32) -> Le.Sets():
  Re.Eight(Gr.U(e), f, rp, rd, fp, al, ac, pc)

def eight.fill(+e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32) -> Re.Fill(Eight(e, f, rp, rd, fp, al, ac, pc), 32n, 40n):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))

def memory.head(+two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, h: Memory(two, a, r, v), +le: Li.Le(e, 8n)) -> Memory(two, a, r, Head1(two, a, e, w, v)):
  (+hs, (hp, hr)) = h
  (Po.head.room(two, e, w, a, v, hs, le, 0, Sl.Slice.size(two), hs), (Po.head.room(two, e, w, a, v, hs, le, 1, Nat.add(Pr.Note1(two, a), 40n), hp), Po.head.room(two, e, w, a, v, hs, le, 1, Nat.add(r, 16n), hr)))

# what stays there, whatever a loop of two tracks writes
def two.room(+m: Nat, +p: Tw.Track, +q: Tw.Track, +k: Nat, +v: Mm.Buffers, h: Tw.Rooms(m, p, q, v), +lt: Li.Le(1n+k, m), +b: U32, +top: Nat, r: Pw.Room(v, b, top)) -> Pw.Room(Tw.Two(p, q, k, v), b, top):
  (+bp, +bq) = h
  +u = Tw.Go(p, k, v)
  +ip = Tw.to.in(m, p, k, v, bp, lt)
  Pw.room.do(u, Tw.To.c(q), Gr.U(Nat.add(Tw.To.j(q), k)), Pw.Val(Tw.Get.at(q, k, u)), b, top, Pw.room.do(v, Tw.To.c(p), Gr.U(Nat.add(Tw.To.j(p), k)), Pw.Val(Tw.Get.at(p, k, v)), b, top, r, ip), Tw.to.in(m, q, k, u, Tw.bounds.go(m, p, k, v, q, bq, ip), lt))

def twins.room(n: Nat, +m: Nat, +p: Tw.Track, +q: Tw.Track, +k: Nat, +v: Mm.Buffers, +h: Tw.Rooms(m, p, q, v), +le: Li.Le(Nat.add(n, k), m), +b: U32, +top: Nat, r: Pw.Room(v, b, top)) -> Pw.Room(Tw.Twins(n, p, q, k, v), b, top):
  match n:
    case 0n:
      r
    case 1n+(+s):
      +lt = Tw.more(s, k, m, le)
      twins.room(s, m, p, q, 1n+k, Tw.Two(p, q, k, v), Tw.rooms.two(m, p, q, k, v, h, lt), Tw.later(s, k, m, le), b, top, two.room(m, p, q, k, v, h, lt, b, top, r))

def memory.rows(+out: Bool, +two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +h: Memory(two, a, r, v)) -> Memory(two, a, r, Pr.Copied(16n, out, two, a, r, 0n, v)):
  (hs, (hp, hr)) = h
  +t = tracks(out, two, a, r, v, h)
  +p = Pr.Ents(out, two, a)
  +q = Pr.Roots(out, two, a, r)
  (twins.room(16n, 16n, p, q, 0n, v, t, {==}, 0, Sl.Slice.size(two), hs), (twins.room(16n, 16n, p, q, 0n, v, t, {==}, 1, Nat.add(Pr.Note1(two, a), 40n), hp), twins.room(16n, 16n, p, q, 0n, v, t, {==}, 1, Nat.add(r, 16n), hr)))

def outs.room(xs: Le.Sets(), +two: Nat, +a: Nat, +j: Nat, +m: Nat, +v: Mm.Buffers, +h: Re.Place(two, a, m, v), g: Re.Fill(xs, j, m), +b: U32, +top: Nat, r: Pw.Room(v, b, top)) -> Pw.Room(Re.Outs(xs, two, a, j, v), b, top):
  match xs g:
    case Nil{} _:
      r
    case Con{Le.Known{_, +x}, +rest} Tuple{+lt, gs}:
      +i = Gr.U(Nat.add(Pr.Note1(two, a), j))
      +hi = Re.place.in(two, a, m, v, h, j, lt)
      outs.room(rest, two, a, 1n+j, m, St.Do(v, 1, i, x), Pw.room.do(v, 1, i, x, 1, Nat.add(Pr.Note1(two, a), m), h, hi), gs, b, top, Pw.room.do(v, 1, i, x, b, top, r, hi))

def memory.outs(+xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, h: Memory(two, a, r, v), +g: Re.Fill(xs, 32n, 40n)) -> Memory(two, a, r, Re.Outs(xs, two, a, 32n, v)):
  (hs, (+hp, hr)) = h
  (outs.room(xs, two, a, 32n, 40n, v, hp, g, 0, Sl.Slice.size(two), hs), (outs.room(xs, two, a, 32n, 40n, v, hp, g, 1, Nat.add(Pr.Note1(two, a), 40n), hp), outs.room(xs, two, a, 32n, 40n, v, hp, g, 1, Nat.add(r, 16n), hr)))

# LEMMA: the memory is there after all of it
def memory.said(+xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, +h: Memory(two, a, r, v), +le: Li.Le(e, 8n), +g: Re.Fill(xs, 32n, 40n)) -> Memory(two, a, r, Said(xs, two, a, r, e, w, v)):
  memory.outs(xs, two, a, r, Entered(two, a, r, e, w, v), memory.rows(True{}, two, a, r, Head1(two, a, e, w, v), memory.head(two, a, r, e, w, v, h, le)), g)

def slice.of(+two: Nat, +a: Nat, -r: Nat, +v: Mm.Buffers, h: Memory(two, a, r, v)) -> Po.Slice(two, v):
  (hs, _) = h
  hs

def place.of(+two: Nat, +a: Nat, -r: Nat, +v: Mm.Buffers, h: Memory(two, a, r, v)) -> Re.Place(two, a, 40n, v):
  (_, (hp, _)) = h
  hp

def free.memory(+two: Nat, +a: Nat, +r: Nat, +u: Mm.Buffers, +x: U32, h: Memory(two, a, r, u), +hi: W.In(u, 0, Gr.U(16n))) -> Memory(two, a, r, Po.D(u, 16n, x)):
  (hs, (hp, hr)) = h
  (Pw.room.do(u, 0, Gr.U(16n), x, 0, Sl.Slice.size(two), hs, hi), (Pw.room.do(u, 0, Gr.U(16n), x, 1, Nat.add(Pr.Note1(two, a), 40n), hp, hi), Pw.room.do(u, 0, Gr.U(16n), x, 1, Nat.add(r, 16n), hr, hi)))

def memory.done(+xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, +h: Memory(two, a, r, v), +le: Li.Le(e, 8n), +g: Re.Fill(xs, 32n, 40n)) -> Memory(two, a, r, Done(xs, two, a, r, e, w, v)):
  +u = Said(xs, two, a, r, e, w, v)
  +x = Gr.U(Nat.mul(8n, Next(two, a)))
  +m = memory.said(xs, two, a, r, e, w, v, h, le, g)
  +hi = Po.slice.in(two, u, slice.of(two, a, r, u, m), 16n, Po.low.in(two, 16n, {==}))
  free.memory(two, a, r, u, x, m, hi)

# The words behind Park
# ---------------------

# after the free memory is said, a word of the parked place is what it was
def note.free(+two: Nat, +a: Nat, +r: Nat, +u: Mm.Buffers, +x: U32, h: Memory(two, a, r, u), +y: U32) -> {Me.Read(Po.D(u, 16n, x), 1, y) == Me.Read(u, 1, y) : Maybe<&2, U32>}:
  Pp.stays(u, 0, Gr.U(16n), x, 1, y, Po.slice.in(two, u, slice.of(two, a, r, u, h), 16n, Po.low.in(two, 16n, {==})), {==})

# a word of the place before the registers
def early(+x: Nat, +i: Nat, +j: Nat, +y: Nat, +e: {y == Nat.add(x, i) : Nat}, lt: Li.Le(1n+i, j)) -> Tw.Off(40n, Tw.Track{1, 0n, 1, x}, j, 1, y):
  %Equal.sym(Nat, y, Nat.add(x, i), e) : Tw.Off(40n, Tw.Track{1, 0n, 1, x}, j, 1, _)
  Inr{Inl{Tw.inner(j, x, i, lt)}}

def wide(+i: Nat, lt: Li.Le(1n+i, 16n)) -> Li.Le(1n+Nat.add(16n, i), 32n):
  Li.lin([i], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{16n}}], Li.Ex.add{Li.Ex.k{17n}, Li.Ex.v{0n}}, Li.Ex.k{32n}, {==}, (lt, {==}))

# LEMMA: the word y of the place before its registers is what the two tracks left there
def note.early(+xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, +h: Memory(two, a, r, v), +le: Li.Le(e, 8n), +g: Re.Fill(xs, 32n, 40n), +i: Nat, +lt: Li.Le(1n+i, 32n), +y: Nat, +ey: {y == Nat.add(Pr.Note1(two, a), i) : Nat}) ->
  {Me.Read(Done(xs, two, a, r, e, w, v), 1, Gr.U(y)) == Me.Read(Entered(two, a, r, e, w, v), 1, Gr.U(y)) : Maybe<&2, U32>}:
  +u = Entered(two, a, r, e, w, v)
  +s = Said(xs, two, a, r, e, w, v)
  +mu = {memory.rows(True{}, two, a, r, Head1(two, a, e, w, v), memory.head(two, a, r, e, w, v, h, le)) : Memory(two, a, r, u)}
  +pu = place.of(two, a, r, u, mu)
  Equal.trans(Maybe<&2, U32>, Me.Read(Done(xs, two, a, r, e, w, v), 1, Gr.U(y)), Me.Read(s, 1, Gr.U(y)), Me.Read(u, 1, Gr.U(y)),
    note.free(two, a, r, s, Gr.U(Nat.mul(8n, Next(two, a))), memory.said(xs, two, a, r, e, w, v, h, le, g), Gr.U(y)),
    Re.outs.stays(xs, two, a, 32n, 40n, u, pu, 1, y, (%Equal.sym(Nat, y, Nat.add(Pr.Note1(two, a), i), ey) : Pc.Fits(_); Re.fits.of(two, a, 40n, u, pu, i, K.le.trans(1n+i, 32n, 40n, lt, {==}))), g, early(Pr.Note1(two, a), i, 32n, y, ey, lt)))

# LEMMA: the 16 words of the entries are in the place
def ents(+xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, +h: Memory(two, a, r, v), +aw: Away(two, a, r), +le: Li.Le(e, 8n), +g: Re.Fill(xs, 32n, 40n), +i: Nat, +lt: Li.Le(1n+i, 16n)) ->
  {Me.Read(Done(xs, two, a, r, e, w, v), 1, Gr.U(Nat.add(Pr.Note1(two, a), i))) == Me.Read(Head1(two, a, e, w, v), 0, Gr.U(Nat.add(Pr.Ent0(two), i))) : Maybe<&2, U32>}:
  +u = Head1(two, a, e, w, v)
  +y = Nat.add(Pr.Note1(two, a), i)
  Equal.trans(Maybe<&2, U32>, Me.Read(Done(xs, two, a, r, e, w, v), 1, Gr.U(y)), Me.Read(Entered(two, a, r, e, w, v), 1, Gr.U(y)), Me.Read(u, 0, Gr.U(Nat.add(Pr.Ent0(two), i))),
    note.early(xs, two, a, r, e, w, v, h, le, g, i, K.le.trans(1n+i, 16n, 32n, lt, {==}), y, {==}),
    Tw.got(16n, i, True{}, 16n, Pr.Ents(True{}, two, a), Pr.Roots(True{}, two, a, r), 0n, i, u, tracks(True{}, two, a, r, u, memory.head(two, a, r, e, w, v, h, le)), apart(True{}, two, a, r, aw), Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)), {==}, lt, lt))

# LEMMA: behind them are the 16 words of their frames
def roots(+xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, +h: Memory(two, a, r, v), +aw: Away(two, a, r), +le: Li.Le(e, 8n), +g: Re.Fill(xs, 32n, 40n), +i: Nat, +lt: Li.Le(1n+i, 16n)) ->
  {Me.Read(Done(xs, two, a, r, e, w, v), 1, Gr.U(Nat.add(Nat.add(Pr.Note1(two, a), 16n), i))) == Me.Read(v, 1, Gr.U(Nat.add(r, i))) : Maybe<&2, U32>}:
  +u = Head1(two, a, e, w, v)
  +y = Nat.add(Nat.add(Pr.Note1(two, a), 16n), i)
  Equal.trans(Maybe<&2, U32>, Me.Read(Done(xs, two, a, r, e, w, v), 1, Gr.U(y)), Me.Read(Entered(two, a, r, e, w, v), 1, Gr.U(y)), Me.Read(v, 1, Gr.U(Nat.add(r, i))),
    note.early(xs, two, a, r, e, w, v, h, le, g, Nat.add(16n, i), wide(i, lt), y, K.add.assoc(Pr.Note1(two, a), 16n, i)),
    Equal.trans(Maybe<&2, U32>, Me.Read(Entered(two, a, r, e, w, v), 1, Gr.U(y)), Me.Read(u, 1, Gr.U(Nat.add(r, i))), Me.Read(v, 1, Gr.U(Nat.add(r, i))),
      Tw.got(16n, i, False{}, 16n, Pr.Ents(True{}, two, a), Pr.Roots(True{}, two, a, r), 0n, i, u, tracks(True{}, two, a, r, u, memory.head(two, a, r, e, w, v, h, le)), apart(True{}, two, a, r, aw), Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)), {==}, lt, lt),
      Po.head.buf(two, e, w, a, v, slice.of(two, a, r, v, h), le, Gr.U(Nat.add(r, i)))))

def says.free(xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +j: Nat, +u: Mm.Buffers, +x: U32, +h: Memory(two, a, r, u), s: Re.Says(xs, two, a, j, u)) -> Re.Says(xs, two, a, j, Po.D(u, 16n, x)):
  match xs s:
    case Nil{} _:
      Unit{}
    case Con{Le.Known{_, +z}, +rest} Tuple{e, es}:
      +y = Gr.U(Nat.add(Pr.Note1(two, a), j))
      (Equal.trans(Maybe<&2, U32>, Me.Read(Po.D(u, 16n, x), 1, y), Me.Read(u, 1, y), Some{z}, note.free(two, a, r, u, x, h, y), e), says.free(rest, two, a, r, 1n+j, u, x, h, es))

# LEMMA: and then the registers
def regs(+xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, +h: Memory(two, a, r, v), +le: Li.Le(e, 8n), +g: Re.Fill(xs, 32n, 40n)) -> Re.Says(xs, two, a, 32n, Done(xs, two, a, r, e, w, v)):
  +u = Entered(two, a, r, e, w, v)
  says.free(xs, two, a, r, 32n, Said(xs, two, a, r, e, w, v), Gr.U(Nat.mul(8n, Next(two, a))), memory.said(xs, two, a, r, e, w, v, h, le, g),
    Re.says(xs, two, a, 32n, 40n, u, place.of(two, a, r, u, memory.rows(True{}, two, a, r, Head1(two, a, e, w, v), memory.head(two, a, r, e, w, v, h, le))), g))

# The slice behind Park
# ---------------------

def said.slice(+xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, +h: Memory(two, a, r, v), +le: Li.Le(e, 8n), +g: Re.Fill(xs, 32n, 40n), +y: Nat, +fy: Pc.Fits(y)) -> {Me.Read(Said(xs, two, a, r, e, w, v), 0, Gr.U(y)) == Me.Read(Head1(two, a, e, w, v), 0, Gr.U(y)) : Maybe<&2, U32>}:
  +v1 = Head1(two, a, e, w, v)
  +v2 = Entered(two, a, r, e, w, v)
  +m1 = memory.head(two, a, r, e, w, v, h, le)
  Equal.trans(Maybe<&2, U32>, Me.Read(Said(xs, two, a, r, e, w, v), 0, Gr.U(y)), Me.Read(v2, 0, Gr.U(y)), Me.Read(v1, 0, Gr.U(y)),
    Re.outs.stays(xs, two, a, 32n, 40n, v2, place.of(two, a, r, v2, memory.rows(True{}, two, a, r, v1, m1)), 0, y, fy, g, Inl{{==}}),
    Tw.stays(16n, 16n, Pr.Ents(True{}, two, a), Pr.Roots(True{}, two, a, r), 0n, v1, tracks(True{}, two, a, r, v1, m1), 0, y, fy, {==}, Inl{{==}}, Inl{{==}}))

# LEMMA: a word of the slice, but for the free memory (16), is as the head left it
def slice.kept(+xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, +h: Memory(two, a, r, v), +le: Li.Le(e, 8n), +g: Re.Fill(xs, 32n, 40n), +y: Nat, +ly: Li.Le(1n+y, Sl.Slice.size(two)), +ne: {Nat.is_eq(16n, y) == False{} : Bool}) ->
  {Me.Read(Done(xs, two, a, r, e, w, v), 0, Gr.U(y)) == Me.Read(Head1(two, a, e, w, v), 0, Gr.U(y)) : Maybe<&2, U32>}:
  +u = Said(xs, two, a, r, e, w, v)
  Equal.trans(Maybe<&2, U32>, Me.Read(Done(xs, two, a, r, e, w, v), 0, Gr.U(y)), Me.Read(u, 0, Gr.U(y)), Me.Read(Head1(two, a, e, w, v), 0, Gr.U(y)),
    Po.near(two, u, slice.of(two, a, r, u, memory.said(xs, two, a, r, e, w, v, h, le, g)), 16n, Gr.U(Nat.mul(8n, Next(two, a))), y, Po.low.in(two, 16n, {==}), ly, ne),
    said.slice(xs, two, a, r, e, w, v, h, le, g, y, Po.fits(two, Po.slice.fits(two, v, slice.of(two, a, r, v, h)), y, ly)))

# LEMMA: the free memory starts behind the place
def free(+xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, +h: Memory(two, a, r, v), +le: Li.Le(e, 8n), +g: Re.Fill(xs, 32n, 40n)) -> {Me.Read(Done(xs, two, a, r, e, w, v), 0, 16) == Some{Gr.U(Nat.mul(8n, Next(two, a)))} : Maybe<&2, U32>}:
  +u = Said(xs, two, a, r, e, w, v)
  Po.got(two, u, slice.of(two, a, r, u, memory.said(xs, two, a, r, e, w, v, h, le, g)), 16n, Gr.U(Nat.mul(8n, Next(two, a))), Po.low.in(two, 16n, {==}))

# The code
# --------

def next.sum(+two: Nat, +a: Nat) -> {Nat.add(Nat.mul(8n, a), Nat.add(Nat.mul(8n, two), 192n)) == Nat.mul(8n, Next(two, a)) : Nat}:
  Li.lineq([two, a], Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{0n}}, Li.Ex.k{192n}}}, Li.Ex.mul{8n, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}, Li.Ex.k{24n}}}, {==})

def eight.times(+x: Nat) -> {Q.times2(3n, x) == Nat.mul(8n, x) : Nat}:
  +e = {Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}} : Li.E}
  %Li.ev.ex(e, [x]) : {_ == Nat.mul(8n, x) : Nat}
  Li.lineq([x], Li.E.ex(e), Li.Ex.mul{8n, Li.Ex.v{0n}}, {==})

def bytes.at(+vs: Vals(), +u: Mm.Buffers, +n: U32, +two: Nat, ht: Ps.Held(vs, Ma.Two(), Gr.U(two))) -> {Me.Exp.eval(G.Park.bytes(), n, vs, u) == Some{Gr.U(Nat.add(Nat.mul(8n, two), 192n))} : Maybe<&2, U32>}:
  Pw.op(Sh.Bin.add{}, Ma.Shl(G.V(Ma.Two()), 3), G.K(192), n, vs, u, Gr.U(Nat.mul(8n, two)), 192, Gr.U(Nat.add(Nat.mul(8n, two), 192n)),
    Pw.op(Sh.Bin.shl{}, G.V(Ma.Two()), G.K(3), n, vs, u, Gr.U(two), 3, Gr.U(Nat.mul(8n, two)), ht, {==},
      Equal.trans(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.shl{}, Gr.U(two), 3), Some{O.Left(Gr.U(two), 3n)}, Some{Gr.U(Nat.mul(8n, two))}, Wo.shl(Gr.U(two), 3),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, O.Left(Gr.U(two), 3n), Gr.U(Nat.mul(8n, two)), Equal.trans(U32, O.Left(Gr.U(two), 3n), Gr.U(Q.times2(3n, two)), Gr.U(Nat.mul(8n, two)), Fn.left(3n, two), Equal.cong(Nat, U32, z => Gr.U(z), Q.times2(3n, two), Nat.mul(8n, two), eight.times(two)))))),
    {==}, Pw.sum(Nat.mul(8n, two), 192n))

def free.at(+vs: Vals(), +u: Mm.Buffers, +n: U32, +two: Nat, +a: Nat, +ht: Ps.Held(vs, Ma.Two(), Gr.U(two)), +h: {Me.Read(u, 0, 16) == Some{Gr.U(Nat.mul(8n, a))} : Maybe<&2, U32>}) -> {Me.Exp.eval(Ma.Add(G.Reg(16), G.Park.bytes()), n, vs, u) == Some{Gr.U(Nat.mul(8n, Next(two, a)))} : Maybe<&2, U32>}:
  %next.sum(two, a) : {Me.Exp.eval(Ma.Add(G.Reg(16), G.Park.bytes()), n, vs, u) == Some{Gr.U(_)} : Maybe<&2, U32>}
  Pw.op(Sh.Bin.add{}, G.Reg(16), G.Park.bytes(), n, vs, u, Gr.U(Nat.mul(8n, a)), Gr.U(Nat.add(Nat.mul(8n, two), 192n)), Gr.U(Nat.add(Nat.mul(8n, a), Nat.add(Nat.mul(8n, two), 192n))), Pr.word(G.K(16), n, vs, u, 0, 16, Gr.U(Nat.mul(8n, a)), {==}, h), bytes.at(vs, u, n, two, ht), Pw.sum(Nat.mul(8n, a), Nat.add(Nat.mul(8n, two), 192n)))

def Rowed(+vs: Vals(), +n: U32, +v1: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat, -r: Nat, +v2: Mm.Buffers) -> Data:
  K.P2({Me.Code.run(Pr.Bodies(16n, True{}, 0n), n, 0, 0, vs, v1) == Some{Me.St{vs, v2}} : Maybe<&2, Me.St>}, Pr.Base(vs, v2, two, a, b))

def ran(+vs: Vals(), +n: U32, +v1: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat, -r: Nat, +v2: Mm.Buffers, h: Rowed(vs, n, v1, two, a, b, r, v2)) -> {Me.Code.run(Pr.Bodies(16n, True{}, 0n), n, 0, 0, vs, v1) == Some{Me.St{vs, v2}} : Maybe<&2, Me.St>}:
  (e, _) = h
  e

def based(+vs: Vals(), +n: U32, +v1: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat, -r: Nat, +v2: Mm.Buffers, h: Rowed(vs, n, v1, two, a, b, r, v2)) -> Pr.Base(vs, v2, two, a, b):
  (_, e) = h
  e

def fits.a(+two: Nat, +a: Nat, +b: Nat, +r: Nat, h: Pr.Nums(two, a, b, r)) -> Pc.Fits(Nat.mul(8n, a)):
  ((f, _), _) = h
  f

def two.of(+vs: Vals(), +v: Mm.Buffers, +two: Nat, +e: Nat, +w: U32, +a: Nat, +b: Nat, h: Po.Before(vs, v, two, e, w, a, b)) -> Ps.Held(vs, Ma.Two(), Gr.U(two)):
  ((g, _), _) = h
  g

def free.was(+vs: Vals(), +v: Mm.Buffers, +two: Nat, +e: Nat, +w: U32, +a: Nat, +b: Nat, h: Po.Before(vs, v, two, e, w, a, b)) -> {Me.Read(v, 0, Gr.U(16n)) == Some{Gr.U(Nat.mul(8n, a))} : Maybe<&2, U32>}:
  (_, (_, (g, _))) = h
  g

# LEMMA: Park comes to Show with the buffers Done, and its variables are as they were
def parks(+vs: Vals(), +n: U32, +v: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat, +r: Nat, +e: Nat, +w: U32, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +hb: Po.Before(vs, v, two, e, w, a, b), +nu: Pr.Nums(two, a, b, r), +h: Memory(two, a, r, v), +le: Li.Le(e, 8n), +hx: Le.Has.all(Eight(e, f, rp, rd, fp, al, ac, pc), vs)) ->
  {Me.Code.run(G.Park(), n, 0, 0, vs, v) == Me.Code.run(Po.Fin(), n, 0, 0, vs, Done(Eight(e, f, rp, rd, fp, al, ac, pc), two, a, r, e, w, v)) : Maybe<&2, Me.St>}:
  +xs = Eight(e, f, rp, rd, fp, al, ac, pc)
  +g = eight.fill(e, f, rp, rd, fp, al, ac, pc)
  +v1 = Head1(two, a, e, w, v)
  +v2 = Entered(two, a, r, e, w, v)
  +v3 = Said(xs, two, a, r, e, w, v)
  +end = Me.Code.run(Po.Fin(), n, 0, 0, vs, Done(xs, two, a, r, e, w, v))
  +hs = slice.of(two, a, r, v, h)
  +m1 = memory.head(two, a, r, e, w, v, h, le)
  +ro = Pr.rows(16n, True{}, vs, n, two, a, b, r, 0n, v1, nu, tracks(True{}, two, a, r, v1, m1), Po.head.base(vs, v, two, e, w, a, b, hb, hs, le), {==})
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Park(), n, 0, 0, vs, v), Me.Code.run(Po.Rows(), n, 0, 0, vs, v1), end, Po.head(vs, n, v, two, e, w, a, b, hb, hs, le),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Po.Rows(), n, 0, 0, vs, v1), Me.Code.run(Po.Regs(), n, 0, 0, vs, v2), end, Le.seq(Pr.Bodies(16n, True{}, 0n), Po.Regs(), n, vs, v1, vs, v2, ran(vs, n, v1, two, a, b, r, v2, ro)),
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Po.Regs(), n, 0, 0, vs, v2), Me.Code.run(Po.Free(), n, 0, 0, vs, v3), end,
        Le.seq(Re.Some.regs(xs, True{}, 32n), Po.Free(), n, vs, v2, vs, v3, Re.out(xs, vs, n, two, a, b, 32n, 40n, v2, hx, fits.a(two, a, b, r, nu), based(vs, n, v1, two, a, b, r, v2, ro), place.of(two, a, r, v2, memory.rows(True{}, two, a, r, v1, m1)), g)),
        Tu.put.of(0, G.K(16), Ma.Add(G.Reg(16), G.Park.bytes()), Po.Fin(), n, vs, v3, 16, Gr.U(Nat.mul(8n, Next(two, a))), {==},
          free.at(vs, v3, n, two, a, two.of(vs, v, two, e, w, a, b, hb), Equal.trans(Maybe<&2, U32>, Me.Read(v3, 0, Gr.U(16n)), Me.Read(v1, 0, Gr.U(16n)), Some{Gr.U(Nat.mul(8n, a))}, said.slice(xs, two, a, r, e, w, v, h, le, g, 16n, {==}),
            Equal.trans(Maybe<&2, U32>, Me.Read(v1, 0, Gr.U(16n)), Me.Read(v, 0, Gr.U(16n)), Some{Gr.U(Nat.mul(8n, a))}, Po.head.kept(two, e, w, a, v, hs, le, 16n, Po.low.in(two, 16n, {==}), Po.low.aside(two, e, 16n, {==})), free.was(vs, v, two, e, w, a, b, hb)))),
          Po.slice.in(two, v3, slice.of(two, a, r, v3, memory.said(xs, two, a, r, e, w, v, h, le, g)), 16n, Po.low.in(two, 16n, {==}))))))
