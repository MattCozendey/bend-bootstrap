# lanes: the first lane parks its place
# =====================================
#
# What Park and its passes (../../Machine/proofs/park_whole.bend, park_round.bend) leave is what the state of lanes_state.bend says of a parked place: Parked.at.
#
# LEMMAS: parked: after the passes on the way out the place is parked, when it was as Park left it before them (Ready). ready: right behind Park it is so.
# outed.slice: the words of the slice stay, but for the word 17.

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
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/floats/mul.bend as Fm
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/passes_step.bend as Ps
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Machine/proofs/passes_code.bend as P
import ../../Machine/proofs/park_kept.bend as Pt
import ../../Machine/proofs/park_turn.bend as Tu
import ../../Machine/proofs/park_twin.bend as Tw
import ../../Machine/proofs/park_rows.bend as Pr
import ../../Machine/proofs/park_regs.bend as Re
import ../../Machine/proofs/park_out.bend as Po
import ../../Machine/proofs/park_whole.bend as Pk
import ../../Machine/proofs/park_back.bend as Bk
import ../../Machine/proofs/park_round.bend as Ro
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/rel.bend as Lr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S

def double.is(+n: Nat) -> {Nat.double(n) == Nat.mul(2n, n) : Nat}:
  +e = {Li.E.d{Li.E.v{0n}} : Li.E}
  %Li.ev.ex(e, [n]) : {_ == Nat.mul(2n, n) : Nat}
  Li.lineq([n], Li.E.ex(e), Li.Ex.mul{2n, Li.Ex.v{0n}}, {==})

# Before the passes
# -----------------

# v has the frames of u, and the parked place has the entries of u and the registers
def Ready(+xs: Le.Sets(), +two: Nat, +a: Nat, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  K.P2(S.Words.both(Ps.Two(two), u, 0, Pw.Frame0(two), v, 0, Pw.Frame0(two)), K.P2(S.Words.both(16n, u, 0, Pr.Ent0(two), v, 1, Pr.Note1(two, a)), Re.Says(xs, two, a, 32n, v)))

def frame.low(+two: Nat, +p: Nat) -> Li.Le(17n, Nat.add(Pw.Frame0(two), p)):
  Li.lin([two, p], Nil{}, Li.Ex.k{17n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, {==}, {==})

def frames.kept(n: Nat, +xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v), +le: Li.Le(e, 8n), +g: Re.Fill(xs, 32n, 40n), +ln: Li.Le(n, Ps.Two(two))) ->
  S.Words.both(n, Pk.Head1(two, a, e, w, v), 0, Pw.Frame0(two), Pk.Done(xs, two, a, r, e, w, v), 0, Pw.Frame0(two)):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      +y = Nat.add(Pw.Frame0(two), p)
      (Equal.sym(Maybe<&2, U32>, Me.Read(Pk.Done(xs, two, a, r, e, w, v), 0, Gr.U(y)), Me.Read(Pk.Head1(two, a, e, w, v), 0, Gr.U(y)), Pk.slice.kept(xs, two, a, r, e, w, v, h, le, g, y, Pp.frame.lt(two, p, ln), Pp.lt.ne(16n, y, frame.low(two, p)))),
        frames.kept(p, xs, two, a, r, e, w, v, h, le, g, K.lt.weak(p, Ps.Two(two), K.le.lt(p, Ps.Two(two), ln))))

def ents.kept(n: Nat, +xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v), +aw: Pk.Away(two, a, r), +le: Li.Le(e, 8n), +g: Re.Fill(xs, 32n, 40n), +ln: Li.Le(n, 16n)) ->
  S.Words.both(n, Pk.Head1(two, a, e, w, v), 0, Pr.Ent0(two), Pk.Done(xs, two, a, r, e, w, v), 1, Pr.Note1(two, a)):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Equal.sym(Maybe<&2, U32>, Me.Read(Pk.Done(xs, two, a, r, e, w, v), 1, Gr.U(Nat.add(Pr.Note1(two, a), p))), Me.Read(Pk.Head1(two, a, e, w, v), 0, Gr.U(Nat.add(Pr.Ent0(two), p))), Pk.ents(xs, two, a, r, e, w, v, h, aw, le, g, p, ln)),
        ents.kept(p, xs, two, a, r, e, w, v, h, aw, le, g, K.lt.weak(p, 16n, K.le.lt(p, 16n, ln))))

# LEMMA: behind Park it is ready. u are the buffers with the head of Park, whose cells and frames are those before it
def ready(+xs: Le.Sets(), +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v), +aw: Pk.Away(two, a, r), +le: Li.Le(e, 8n), +g: Re.Fill(xs, 32n, 40n)) -> Ready(xs, two, a, Pk.Head1(two, a, e, w, v), Pk.Done(xs, two, a, r, e, w, v)):
  (frames.kept(Ps.Two(two), xs, two, a, r, e, w, v, h, le, g, K.le.refl(Ps.Two(two))), (ents.kept(16n, xs, two, a, r, e, w, v, h, aw, le, g, {==}), Pk.regs(xs, two, a, r, e, w, v, h, le, g)))

# The passes
# ----------

def all.rooms(n: Nat, +out: Bool, +two: Nat, +a: Nat, +k: Nat, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a)) -> Pp.Rooms(Pp.Moved(n, out, two, a, k, v), two, a):
  match n:
    case 0n:
      r
    case 1n+(+p):
      +b = Nat.is_lt(k, Ps.Two(two))
      all.rooms(p, out, two, a, 1n+k, Pp.Turn(b, out, two, a, k, v), Pt.rooms.turn(b, out, v, two, a, k, r, {==}))

def slice.of(+two: Nat, +a: Nat, +v: Mm.Buffers, r: Pp.Rooms(v, two, a)) -> Po.Slice(two, v):
  (s, _) = r
  s

# the word 17 is none of the memory
def outed.mem(+q: Nat, +two: Nat, +a: Nat, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a), +y: U32) -> {Me.Read(Ro.Outed(q, two, a, v), 1, y) == Me.Read(Ro.All(q, True{}, two, a, v), 1, y) : Maybe<&2, U32>}:
  +z = Ro.All(q, True{}, two, a, v)
  Pp.stays(z, 0, Gr.U(Po.L(two, 17n)), 0, 1, y, Po.slice.in(two, z, slice.of(two, a, z, all.rooms(Nat.add(Ro.Words(q), 8n), True{}, two, a, 0n, v, r)), Po.L(two, 17n), Po.link.lt(two, 17n, {==})), {==})

# a word of the place behind the frames stays
def outed.note(+q: Nat, +two: Nat, +a: Nat, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a), +i: Nat, +fy: Pc.Fits(Nat.add(Pr.Note1(two, a), 40n)), +lt: Li.Le(1n+i, 40n)) -> {Me.Read(Ro.Outed(q, two, a, v), 1, Gr.U(Nat.add(Pr.Note1(two, a), i))) == Me.Read(v, 1, Gr.U(Nat.add(Pr.Note1(two, a), i))) : Maybe<&2, U32>}:
  +y = Nat.add(Pr.Note1(two, a), i)
  +fn = N.fits.le(Nu.n32(), Pr.Note1(two, a), Nat.add(Pr.Note1(two, a), 40n), K.le.add(Pr.Note1(two, a), 40n), fy)
  Equal.trans(Maybe<&2, U32>, Me.Read(Ro.Outed(q, two, a, v), 1, Gr.U(y)), Me.Read(Ro.All(q, True{}, two, a, v), 1, Gr.U(y)), Me.Read(v, 1, Gr.U(y)), outed.mem(q, two, a, v, r, Gr.U(y)),
    Pt.word(Nat.add(Ro.Words(q), 8n), True{}, two, a, 0n, v, r, 1, y, Tw.fits.at(40n, Pr.Note1(two, a), i, fy, lt), fn, Inr{K.le.add(Pr.Note1(two, a), i)}))

# LEMMA: a word of the slice, but for the word 17
def outed.slice(+q: Nat, +two: Nat, +a: Nat, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a), +y: Nat, +ly: Li.Le(1n+y, Sl.Slice.size(two)), ne: {Nat.is_eq(Po.L(two, 17n), y) == False{} : Bool}) -> {Me.Read(Ro.Outed(q, two, a, v), 0, Gr.U(y)) == Me.Read(v, 0, Gr.U(y)) : Maybe<&2, U32>}:
  +z = Ro.All(q, True{}, two, a, v)
  Equal.trans(Maybe<&2, U32>, Me.Read(Ro.Outed(q, two, a, v), 0, Gr.U(y)), Me.Read(z, 0, Gr.U(y)), Me.Read(v, 0, Gr.U(y)),
    Po.near(two, z, slice.of(two, a, z, all.rooms(Nat.add(Ro.Words(q), 8n), True{}, two, a, 0n, v, r)), Po.L(two, 17n), 0, y, Po.link.lt(two, 17n, {==}), ly, ne),
    Pt.buffer(Nat.add(Ro.Words(q), 8n), True{}, two, a, 0n, v, r, 0, Gr.U(y), {==}))

def frames.out(n: Nat, +q: Nat, +two: Nat, +a: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a), +fn: Pc.Fits(Pr.Note1(two, a)), +en: Ro.Ends(q, two), h: S.Words.both(n, u, 0, Pw.Frame0(two), v, 0, Pw.Frame0(two)), +ln: Li.Le(n, Ps.Two(two))) ->
  S.Words.both(n, u, 0, Pw.Frame0(two), Ro.Outed(q, two, a, v), 1, Pw.Note0(a)):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{+e, hs}:
      +i = Gr.U(Nat.add(Pw.Frame0(two), p))
      +j = Gr.U(Nat.add(Pw.Note0(a), p))
      +z = Ro.All(q, True{}, two, a, v)
      (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, i), Me.Read(v, 0, i), Me.Read(Ro.Outed(q, two, a, v), 1, j), e,
        Equal.sym(Maybe<&2, U32>, Me.Read(Ro.Outed(q, two, a, v), 1, j), Me.Read(v, 0, i), Equal.trans(Maybe<&2, U32>, Me.Read(Ro.Outed(q, two, a, v), 1, j), Me.Read(z, 1, j), Me.Read(v, 0, i), outed.mem(q, two, a, v, r, j), Ro.came(q, True{}, two, a, v, r, fn, en, p, ln)))),
        frames.out(p, q, two, a, u, v, r, fn, en, hs, K.lt.weak(p, Ps.Two(two), K.le.lt(p, Ps.Two(two), ln))))

def ents.out(n: Nat, +q: Nat, +two: Nat, +a: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a), +fy: Pc.Fits(Nat.add(Pr.Note1(two, a), 40n)), h: S.Words.both(n, u, 0, Pr.Ent0(two), v, 1, Pr.Note1(two, a)), +ln: Li.Le(n, 40n)) ->
  S.Words.both(n, u, 0, Pr.Ent0(two), Ro.Outed(q, two, a, v), 1, Pr.Note1(two, a)):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{+e, hs}:
      +i = Gr.U(Nat.add(Pr.Ent0(two), p))
      +j = Gr.U(Nat.add(Pr.Note1(two, a), p))
      (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, i), Me.Read(v, 1, j), Me.Read(Ro.Outed(q, two, a, v), 1, j), e, Equal.sym(Maybe<&2, U32>, Me.Read(Ro.Outed(q, two, a, v), 1, j), Me.Read(v, 1, j), outed.note(q, two, a, v, r, p, fy, ln))),
        ents.out(p, q, two, a, u, v, r, fy, hs, K.lt.weak(p, 40n, K.le.lt(p, 40n, ln))))

def says.out(xs: Le.Sets(), +q: Nat, +two: Nat, +a: Nat, +j: Nat, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a), +fy: Pc.Fits(Nat.add(Pr.Note1(two, a), 40n)), g: Re.Fill(xs, j, 40n), s: Re.Says(xs, two, a, j, v)) -> Re.Says(xs, two, a, j, Ro.Outed(q, two, a, v)):
  match xs g s:
    case Nil{} _ _:
      Unit{}
    case Con{Le.Known{_, +z}, +rest} Tuple{+lt, gs} Tuple{e, es}:
      +y = Gr.U(Nat.add(Pr.Note1(two, a), j))
      (Equal.trans(Maybe<&2, U32>, Me.Read(Ro.Outed(q, two, a, v), 1, y), Me.Read(v, 1, y), Some{z}, outed.note(q, two, a, v, r, j, fy, lt), e), says.out(rest, q, two, a, 1n+j, v, r, fy, gs, es))

# The state
# ---------

def note.index(+two: Nat, +a: Nat) -> {Nat.double(Nat.add(a, two)) == Pr.Note1(two, a) : Nat}:
  %Equal.sym(Nat, Nat.double(Nat.add(a, two)), Nat.mul(2n, Nat.add(a, two)), double.is(Nat.add(a, two))) : {_ == Pr.Note1(two, a) : Nat}
  Li.lineq([two, a], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, {==})

def note.is(+v: Mm.Buffers, +two: Nat, +a: Nat, +i: Nat, +x: U32, h: {Me.Read(v, 1, Gr.U(Nat.add(Pr.Note1(two, a), i))) == Some{x} : Maybe<&2, U32>}) -> S.Note.is(v, Nat.add(a, two), Gr.U(i), x):
  %Equal.sym(U32, Ls.At(Nat.add(a, two)), Gr.U(Nat.double(Nat.add(a, two))), Ls.at.u(Nat.add(a, two))) : {Me.Read(v, 1, U32.add(_, Gr.U(i))) == Some{x} : Maybe<&2, U32>}
  %Equal.sym(Nat, Nat.double(Nat.add(a, two)), Pr.Note1(two, a), note.index(two, a)) : {Me.Read(v, 1, U32.add(Gr.U(_), Gr.U(i))) == Some{x} : Maybe<&2, U32>}
  %Equal.sym(U32, U32.add(Gr.U(Pr.Note1(two, a)), Gr.U(i)), Gr.U(Nat.add(Pr.Note1(two, a), i)), Gr.add.nat(Pr.Note1(two, a), i)) : {Me.Read(v, 1, _) == Some{x} : Maybe<&2, U32>}
  h

def state.words(+two: Nat, +a: Nat, +u: Mm.Buffers, +v: Mm.Buffers, h: S.Words.both(Ps.Two(two), u, 0, Pw.Frame0(two), v, 1, Pw.Note0(a))) -> S.Words.both(Nat.double(two), u, 0, Nat.add(128n, Nat.double(two)), v, 1, Nat.double(a)):
  %Equal.sym(Nat, Nat.double(two), Ps.Two(two), double.is(two)) : S.Words.both(_, u, 0, Nat.add(128n, _), v, 1, Nat.double(a))
  %Equal.sym(Nat, Nat.double(a), Pw.Note0(a), double.is(a)) : S.Words.both(Ps.Two(two), u, 0, Pw.Frame0(two), v, 1, _)
  h

def state.ents(+two: Nat, +a: Nat, +u: Mm.Buffers, +v: Mm.Buffers, h: S.Words.both(16n, u, 0, Pr.Ent0(two), v, 1, Pr.Note1(two, a))) -> S.Words.both(16n, u, 0, Nat.add(Sl.Slice.links(two), 64n), v, 1, Nat.double(Nat.add(a, two))):
  %Equal.sym(Nat, Nat.double(Nat.add(a, two)), Pr.Note1(two, a), note.index(two, a)) : S.Words.both(16n, u, 0, Pr.Ent0(two), v, 1, _)
  h

def state.regs(+two: Nat, +a: Nat, +v: Mm.Buffers, +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, s: Re.Says(Pk.Eight(e, f, rp, rd, fp, al, ac, pc), two, a, 32n, v)) ->
  K.P2(S.Note.is(v, Nat.add(a, two), 36, fp), K.P2(S.Note.is(v, Nat.add(a, two), 37, al), K.P2(S.Note.is(v, Nat.add(a, two), 38, ac), K.P2(S.Note.is(v, Nat.add(a, two), 39, pc), {1 == 1 : U32})))):
  (_, (_, (_, (_, (h4, (h5, (h6, (h7, _)))))))) = s
  (note.is(v, two, a, 36n, fp, h4), (note.is(v, two, a, 37n, al, h5), (note.is(v, two, a, 38n, ac, h6), (note.is(v, two, a, 39n, pc, h7), {==}))))

# LEMMA: after the passes the place is parked. The processor stood at pc with the depth 1
def parked(+bs: S.Blocks(), +nm: Lr.Nums, +ly: Rt.Layout, +top: Nat, +two: Nat, +a: Nat, +q: Nat, +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a), +fy: Pc.Fits(Nat.add(Pr.Note1(two, a), 40n)), +en: Ro.Ends(q, two), h: Ready(Pk.Eight(e, f, rp, rd, fp, al, ac, pc), two, a, u, v)) ->
  S.Parked.at(S.Prog{bs, nm, ly, top, two}, a, S.Cpu{pc, fp, al, 1, ac}, u, Ro.Outed(q, two, a, v)):
  (hf, (he, hs)) = h
  +z = Ro.Outed(q, two, a, v)
  +xs = Pk.Eight(e, f, rp, rd, fp, al, ac, pc)
  +fn = N.fits.le(Nu.n32(), Pr.Note1(two, a), Nat.add(Pr.Note1(two, a), 40n), K.le.add(Pr.Note1(two, a), 40n), fy)
  (state.words(two, a, u, z, frames.out(Ps.Two(two), q, two, a, u, v, r, fn, en, hf, K.le.refl(Ps.Two(two)))), (state.ents(two, a, u, z, ents.out(16n, q, two, a, u, v, r, fy, he, {==})),
    state.regs(two, a, z, e, f, rp, rd, fp, al, ac, pc, says.out(xs, q, two, a, 32n, v, r, fy, Pk.eight.fill(e, f, rp, rd, fp, al, ac, pc), hs))))
