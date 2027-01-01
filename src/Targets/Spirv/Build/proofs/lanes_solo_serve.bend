# The host serves a program that is behind a call
# ===============================================
#
# LEMMA stands: with a break at its end the walk still stands behind the call. LAW serves: the first lane ended a dispatch behind a call, with no question or with one for pages. Then the host goes on, and the next dispatch finds
# its state (Waits of lanes_solo_on.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/wait_host.bend as Wh
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_words.bend as Lw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_unasked.bend as Qu
import ./lanes_rides.bend as Ri
import ./lanes_boots_host.bend as Bh
import ./lanes_solo_first.bend as Fs
import ./lanes_solo_grown.bend as Gn
import ../../Model/proofs/up.bend as Up
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_break.bend as Br
import ./lanes_solo_answer.bend as An
import ./lanes_solo_on.bend as On
import ./lanes_main.bend as Mn
import ../../Model/proofs/pages.bend as Pg
import ./lanes_slide_law.bend as Slw
import ./lanes_scan_state.bend as Sst

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# The state after a break
# -----------------------

def word(q: Maybe<&2, Nt.Wd>, +n: Lr.Nums, +ms: Lw.Marks(), +w: Mm.Buffers, +u: Mm.Buffers, +a: Nat, +g: An.Grows(w, u, 1), h: Se.Word.told(q, n, ms, w, a)) -> Se.Word.told(q, n, ms, u, a):
  match q h:
    case None{} _:
      Unit{}
    case Some{+x} Tuple{+l, Tuple{+k, Tuple{i, Tuple{b, c}}}}:
      (l, (k, (i, (An.keeps(w, u, Ls.At(a), l, g, b), An.keeps(w, u, U32.add(Ls.At(a), 1), k, g, c)))))

def told(+n: Lr.Nums, +ms: Lw.Marks(), +m: Ca.Words(), +x: S.Space, +w: Mm.Buffers, +u: Mm.Buffers, +g: An.Grows(w, u, 1), h: Se.Cells.told(n, ms, w, B.One(m, x))) -> Se.Cells.told(n, ms, u, B.One(m, x)):
  ((a, (b, _)), _) = h
  ((word(Nt.Wds.get(m, 2n), n, ms, w, u, 2n, g, a), (word(Nt.Wds.get(m, 3n), n, ms, w, u, 3n, g, b), Unit{})), Unit{})

def places(g: N.Prog, +m: Ca.Words(), +x: S.Space, +w: Mm.Buffers, +u: Mm.Buffers, l: Br.Longer(w, u), +gr: An.Grows(w, u, 1), h: Ca.Places(g, m, x, w)) -> Ca.Places(g, m, x, u):
  match g h:
    case N.Prog{_, +n, +y, _, _, +ms} Tuple{r, t}:
      (Br.real(y, B.One(m, x), w, u, l, r), told(n, ms, m, x, w, u, gr, t))

# the same memory
def same.of(g: N.Prog, +m: Ca.Words(), +x: S.Space, +e: Mm.Buffers, +w: Mm.Buffers, q: Sc.Shared.same(e, w), h: Ca.Places(g, m, x, e)) -> Ca.Places(g, m, x, w):
  match g q h:
    case N.Prog{_, +n, +y, _, _, +ms} Tuple{+a, _} Tuple{r, t}:
      (Ca.real(y, B.One(m, x), e, w, Equal.cong(MB(), Mu(), d => W.Size.of(d), Mm.Buffers.at(w, 1), Mm.Buffers.at(e, 1), Equal.sym(MB(), Mm.Buffers.at(e, 1), Mm.Buffers.at(w, 1), a)), r), Se.cells.same(n, ms, e, w, B.One(m, x), a, t))

def space(g: N.Prog, +fx: Ss.Fix, +m: Ca.Words(), +x: S.Space, +e: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +gr: An.Grows(w, u, 1), +a: {Me.Read(e, 1, Se.Cap.at(x)) == Me.Read(w, 1, Se.Cap.at(x)) : Mu()}, +f: Sst.Lim(N.Prog.two(g)), b: N.Break.puts(e, u, N.Prog.two(g)), h: Ca.Space(g, fx, m, x, e)) -> Ca.Space(g, fx, m, x, u):
  match g f b h:
    case N.Prog{_, _, _, _, +two, _} f b Tuple{fine, Tuple{Tuple{order, Tuple{room, Tuple{+o, Tuple{l, Tuple{k, +r}}}}}, rest}}:
      (fine, ((order, (room, (o, (Slw.mode.host(two, e, u, o, f, b, l), (k, An.keeps(w, u, Se.Cap.at(x), U32.from_nat(Se.Cap.of(o)), gr, (%a : {_ == Some{U32.from_nat(Se.Cap.of(o))} : Mu()}; r))))))), rest))

def lim(+two: Nat, +f: A.Fits(two)) -> Sst.Lim(two):
  Nm.fits.le(Nu.n32(), 99n+Sl.Slice.links(two), Sl.Slice.size(two), (%K.add.comm(Sl.Slice.links(two), 29n) : Gc.Le(Sl.Slice.links(two), _); K.le.add(Sl.Slice.links(two), 29n)), A.size.fits(two, f))

def walk(+g: N.Prog, +fw: A.Fits(N.Prog.two(g)), +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +e: Mm.Buffers, +u: Mm.Buffers, +p: N.Break.puts(e, u, N.Prog.two(g)), +sv: N.Served(0n, e, u), +st: S.Control.is(e, 0, 4), h: Ca.Walk(g, c, m, x, hs, z, e)) -> Ca.Walk(g, c, m, x, hs, z, u):
  (sc, (+x0, (+u0, (+k, (+j, (+la, (r, n))))))) = h
  (Slw.none.host(N.Prog.two(g), e, u, lim(N.Prog.two(g), fw), sc, p), (x0, (u0, (k, (1n+j, (True{}, (r, Ca.goes.host(j, False{}, la, g, S.Cpu.vars(x0, Gr.U(N.Prog.two(g))), u0, z, e, hs, u, True{}, p, Inl{(st, {==})}, sv, n))))))))

def stands.walk(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +p: N.Break.puts(w, u, N.Prog.two(g)), +sv: N.Served(0n, w, u), +st: S.Control.is(w, 0, 4), +sw: {W.Size(w, 0) == Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))} : Mu()}, l: Br.Longer(w, u), +gr: An.Grows(w, u, 1), h: Ca.Stands.walk(g, fx, s, z, w)) -> Ca.Stands.walk(g, fx, s, z, u):
  (pl, (+c, (+m, (+x, (+hs, (+e, ((a, (b, (o, k))), +rd))))))) = h
  (pl, (c, (m, (x, (hs, (u, ((a, (space(g, fx, m, x, e, w, u, gr, Se.cap.read(e, w, x, Ri.one(N.Prog.two(g), e, w, rd)), lim(N.Prog.two(g), fw), Ri.breaks(N.Prog.two(g), e, w, u, fw, rd, Ca.rides.size(N.Prog.two(g), e, w, rd, sw), sw, p), b), (places(g, m, x, w, u, l, gr, same.of(g, m, x, e, w, Ri.at(N.Prog.two(g), e, w, rd), o)), walk(g, fw, c, m, x, hs, z, e, u, Ri.breaks(N.Prog.two(g), e, w, u, fw, rd, Ca.rides.size(N.Prog.two(g), e, w, rd, sw), sw, p), Ri.served(N.Prog.two(g), e, w, u, rd, sv), Ri.high(N.Prog.two(g), e, w, 0n, 4, {==}, {==}, rd, st), k)))), Inl{{==}})))))))

def quiet.walk(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), q: Qu.Rides(N.Prog.two(g), w, u), h: Ca.Stands.walk(g, fx, s, z, w)) -> Ca.Stands.walk(g, fx, s, z, u):
  (pl, (+c, (+m, (+x, (+hs, (+e, (a, rd))))))) = h
  (pl, (c, (m, (x, (hs, (e, (a, Ri.then(N.Prog.two(g), e, w, u, fw, rd, q))))))))

def whole(+v: Mm.Buffers, +b: U32, +p: U32, h: N.Pages.are(v, b, p)) -> Mn.Whole(v, b):
  (l, s) = h
  (U32.mul(p, 16384), (s, Pg.paged(p, l)))

# the arrays are as long as before, or they have the pages that the program asked for
def whole.arrays(+w: Mm.Buffers, +u: Mm.Buffers, +st: S.Control.is(w, 0, 4), m: Mn.Whole(w, 2), b: Gc.Alt(Gc.And(S.Control.is(w, 0, 4), S.Control.is(w, 3, 2)), Gc.And(N.Size.stays(w, u, 2), N.Word.stays(w, u, 38))), a: Gc.Alt(S.Control.is(w, 0, 0), N.Served.pages(w, u))) -> Mn.Whole(u, 2):
  match b a:
    case Inr{Tuple{e, _}} _:
      Ca.whole.as(w, u, 2, e, m)
    case Inl{_} Inl{z}:
      K.ff(Mn.Whole(u, 2), (%K.some.inj(U32, 4, 0, (%st : {_ == Some{0} : Mu()}; z)) : {U32.is_eq(4, _) == True{} : Bool}; {==}))
    case Inl{Tuple{_, c}} Inr{Tuple{+b, Tuple{+y, Tuple{+p, Tuple{+q, Tuple{Tuple{_, Tuple{+c3, _}}, Tuple{Tuple{_, e}, _}}}}}}}:
      whole(u, 2, q, (%K.some.inj(U32, b, 2, (%c3 : {_ == Some{2} : Mu()}; c)) : N.Pages.are(u, _, q); e))

# the buffers behind an answer
def sized(+two: Nat, +w: Mm.Buffers, +u: Mm.Buffers, +st: S.Control.is(w, 0, 4), +z: {W.Size(u, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, sv: N.Served(0n, w, u), h: Ca.Sized(two, w)) -> Ca.Sized(two, u):
  (_, (a, (b, (_, (+q, ((_, e), _)))))) = sv
  (_, (_, m)) = h
  (z, (whole(u, 1, q, e), whole.arrays(w, u, st, m, b, a)))

def same.sized(+two: Nat, +w: Mm.Buffers, +u: Mm.Buffers, +z: {W.Size(u, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, q: Sc.Shared.same(w, u), h: Ca.Sized(two, w)) -> Ca.Sized(two, u):
  (+a, (+b, _)) = q
  (_, (m1, m2)) = h
  (z, (Ca.whole.as(w, u, 1, Ca.buffer.size(u, w, 1, Equal.sym(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(u, 1), a)), m1), Ca.whole.as(w, u, 2, Ca.buffer.size(u, w, 2, Equal.sym(MB(), Mm.Buffers.at(w, 2), Mm.Buffers.at(u, 2), b)), m2)))

# LEMMA. The question for pages is answered
def stands(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +p: N.Break.puts(w, u, N.Prog.two(g)), +sv: N.Served(0n, w, u), +st: S.Control.is(w, 0, 4), +z0: {W.Size(u, 0) == Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))} : Mu()}, l: Br.Longer(w, u), +gr: An.Grows(w, u, 1), h: Ca.Stands(g, fx, s, z, w)) -> Ca.Stands(g, fx, s, z, u):
  ((co, (+sw, sm)), x) = h
  ((Ca.there(g, fx, w, u, Ca.host.code(N.Prog.two(g), w, u, p), co), sized(N.Prog.two(g), w, u, st, z0, sv, (sw, sm))), stands.walk(g, fx, s, z, w, u, fw, p, sv, st, sw, l, gr, x))

# LEMMA. No question was open
def stands.quiet(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +q: Qu.Rides(N.Prog.two(g), w, u), +z0: {W.Size(u, 0) == Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))} : Mu()}, h: Ca.Stands(g, fx, s, z, w)) -> Ca.Stands(g, fx, s, z, u):
  ((co, sz), x) = h
  ((Ca.there(g, fx, w, u, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 3), Mm.Buffers.at(u, 3), Ca.third.of(w, u, Ri.at(N.Prog.two(g), w, u, q))), co), same.sized(N.Prog.two(g), w, u, z0, Ri.at(N.Prog.two(g), w, u, q), sz)), quiet.walk(g, fx, s, z, w, u, fw, q, x))

# It is a break
# -------------

def first.word(+w: Mm.Buffers, +u: Mm.Buffers, +i: Nat, h: S.Words.both(1n, w, 0, i, u, 0, i)) -> {Me.Read(u, 0, Gr.U(Nat.add(i, 0n))) == Me.Read(w, 0, Gr.U(Nat.add(i, 0n))) : Mu()}:
  (e, _) = h
  Equal.sym(Mu(), Me.Read(w, 0, Gr.U(Nat.add(i, 0n))), Me.Read(u, 0, Gr.U(Nat.add(i, 0n))), e)

# LEMMA. n1, n2: how long the memory and the arrays were
def puts(+as: Bh.Acts(), +z: S.Cpu, +w: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +f: A.Fits(two), +g5: Fs.Wrote5(z, w), +a: Bh.All(as), +h: S.View.of(cs, 0n, two, Fs.Saves(z, w)), z0: S.Control.is(Bh.Acts.do(as, Fs.Saves(z, w)), 0, 0), op: N.Status.open(w),
  an: N.Answer.puts(w, Bh.Acts.do(as, Fs.Saves(z, w))), kn: N.Pages.known(w, Bh.Acts.do(as, Fs.Saves(z, w))), +n1: U32, +n2: U32, +s1: {W.Size(w, 1) == Some{n1} : Mu()}, +s2: {W.Size(w, 2) == Some{n2} : Mu()}, g1: An.Grows(w, Bh.Acts.do(as, Fs.Saves(z, w)), 1), +g2: An.Grows(w, Bh.Acts.do(as, Fs.Saves(z, w)), 2),
  e3: {Mm.Buffers.at(Bh.Acts.do(as, Fs.Saves(z, w)), 3) == Mm.Buffers.at(w, 3) : MB()}, +sw: {W.Size(w, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}) -> N.Break.puts(w, Bh.Acts.do(as, Fs.Saves(z, w)), two):
  +u = Bh.Acts.do(as, Fs.Saves(z, w))
  +q = Sl.Slice.size(two)
  +fq : S.Yes(Nm.fits(Nu.n32(), Nat.add(39n, Nat.sub(q, 39n)))) = (%Equal.sym(Nat, Nat.add(39n, Nat.sub(q, 39n)), q, K.le.sub(39n, q, {==})) : S.Yes(Nm.fits(Nu.n32(), _)); A.size.fits(two, f))
  ((z0, (An.before(22n, w, u, 11n, An.eleven(as, z, w, cs, two, f, g5, a, h), An.words(22n, as, z, w, cs, two, f, 12n, {==}, {==}, g5, a, h)), ((an, kn), (op, (An.words(3n, as, z, w, cs, two, f, 35n, {==}, {==}, g5, a, h), (An.words(Nat.sub(q, 39n), as, z, w, cs, two, f, 39n, {==}, fq, g5, a, h),
    (Inl{first.word(w, u, 34n, An.words(1n, as, z, w, cs, two, f, 34n, {==}, {==}, g5, a, h))}, (Inl{first.word(w, u, 38n, An.words(1n, as, z, w, cs, two, f, 38n, {==}, {==}, g5, a, h))}, (An.grown(w, u, 1, n1, s1, g1), (An.grown(w, u, 2, n2, s2, g2), e3)))))))))), (An.grown.stay(w, u, g2), Equal.trans(Mu(), W.Size(u, 0), Some{Gr.U(q)}, W.Size(w, 0), Ri.sized(two, Bh.Acts.do(as, cs), u, An.view(as, Fs.Saves(z, w), cs, two, f, a, h)), Equal.sym(Mu(), W.Size(w, 0), Some{Gr.U(q)}, sw))))

# What the next dispatch finds
# ----------------------------

def keep.word(+as: Bh.Acts(), +v: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +f: A.Fits(two), +a: Bh.All(as), +h: S.View.of(cs, 0n, two, v), +i: U32, +x: U32, +l: {U32.is_lt(i, 5) == False{} : Bool}, y: S.Control.is(v, i, x)) -> S.Control.is(Bh.Acts.do(as, v), i, x):
  Equal.trans(Mu(), Me.Read(Bh.Acts.do(as, v), 0, i), Me.Read(v, 0, i), Some{x}, Equal.sym(Mu(), Me.Read(v, 0, i), Me.Read(Bh.Acts.do(as, v), 0, i), An.stay(as, v, cs, two, f, i, l, a, h)), y)

def saved(z: S.Cpu, +as: Bh.Acts(), +v: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +f: A.Fits(two), +a: Bh.All(as), +h: S.View.of(cs, 0n, two, v), y: S.Cpu.saved(z, v)) -> S.Cpu.saved(z, Bh.Acts.do(as, v)):
  match z y:
    case S.Cpu{+z1, +z2, +z3, +z4, +z5} Tuple{y1, Tuple{y2, Tuple{y3, Tuple{y4, y5}}}}:
      (keep.word(as, v, cs, two, f, a, h, 6, z1, {==}, y1), (keep.word(as, v, cs, two, f, a, h, 7, z2, {==}, y2), (keep.word(as, v, cs, two, f, a, h, 8, z3, {==}, y3), (keep.word(as, v, cs, two, f, a, h, 9, z4, {==}, y4), keep.word(as, v, cs, two, f, a, h, 10, z5, {==}, y5)))))

# the last two acts of the host: the status is 0, and t turns come after the first one
def End(+t: U32) -> Bh.Acts():
  [Bh.Zero(), Bh.Turns(t)]

def Last(+v: Mm.Buffers, +t: U32) -> Mm.Buffers:
  Sv.Spirv.with_control(B.Served(v), 2, t)

# the words 0 and 2 can be written
def Room(+v: Mm.Buffers) -> Data:
  Gc.And(W.In(v, 0, 0), W.In(B.Served(v), 0, 2))

def room(+v: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +f: A.Fits(two), +h: S.View.of(cs, 0n, two, v)) -> Room(v):
  (A.in.view(v, cs, two, 0, {==}, f, h), A.in.view(B.Served(v), B.Served(cs), two, 2, {==}, f, An.view([Bh.Zero()], v, cs, two, f, ({==}, Unit{}), h)))

def last.zero(+v: Mm.Buffers, +t: U32, r: Room(v)) -> S.Control.is(Last(v, t), 0, 0):
  (i0, i2) = r
  Equal.trans(Mu(), Me.Read(Last(v, t), 0, 0), Me.Read(B.Served(v), 0, 0), Some{0}, Wh.kept(B.Served(v), 2, t, 0, i2, {==}), Bh.zero.read(v, i0))

# any other word
def last.word(+v: Mm.Buffers, +t: U32, +j: U32, +n0: {U32.is_eq(j, 0) == False{} : Bool}, +n2: {U32.is_eq(j, 2) == False{} : Bool}, r: Room(v)) -> {Me.Read(Last(v, t), 0, j) == Me.Read(v, 0, j) : Mu()}:
  (i0, i2) = r
  Equal.trans(Mu(), Me.Read(Last(v, t), 0, j), Me.Read(B.Served(v), 0, j), Me.Read(v, 0, j), Wh.kept(B.Served(v), 2, t, j, i2, n2), Wh.kept(v, 0, 0, j, i0, n0))

def last.other(+v: Mm.Buffers, +t: U32, +c: U32, +o: {U32.is_eq(c, 0) == False{} : Bool}) -> {Mm.Buffers.at(Last(v, t), c) == Mm.Buffers.at(v, c) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(Last(v, t), c), Mm.Buffers.at(B.Served(v), c), Mm.Buffers.at(v, c), Bh.other(B.Served(v), 2, t, c, o), Bh.other(v, 0, 0, c, o))

# No question
# -----------

def low(+z: S.Cpu, +w: Mm.Buffers, +t: U32, +j: U32, +n0: {U32.is_eq(j, 0) == False{} : Bool}, +n2: {U32.is_eq(j, 2) == False{} : Bool}, +r: Room(Fs.Saves(z, w)), e: {Me.Read(w, 0, j) == Me.Read(Fs.Saves(z, w), 0, j) : Mu()}) -> {Me.Read(w, 0, j) == Me.Read(Last(Fs.Saves(z, w), t), 0, j) : Mu()}:
  Equal.trans(Mu(), Me.Read(w, 0, j), Me.Read(Fs.Saves(z, w), 0, j), Me.Read(Last(Fs.Saves(z, w), t), 0, j), e, Equal.sym(Mu(), Me.Read(Last(Fs.Saves(z, w), t), 0, j), Me.Read(Fs.Saves(z, w), 0, j), last.word(Fs.Saves(z, w), t, j, n0, n2, r)))

def beside(+z: S.Cpu, +w: Mm.Buffers, +t: U32, +c: U32, +o: {U32.is_eq(c, 0) == False{} : Bool}) -> {Mm.Buffers.at(w, c) == Mm.Buffers.at(Last(Fs.Saves(z, w), t), c) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(w, c), Mm.Buffers.at(Fs.Saves(z, w), c), Mm.Buffers.at(Last(Fs.Saves(z, w), t), c), Fs.beside(z, w, c, o), Equal.sym(MB(), Mm.Buffers.at(Last(Fs.Saves(z, w), t), c), Mm.Buffers.at(Fs.Saves(z, w), c), last.other(Fs.Saves(z, w), t, c, o)))

# LEMMA
def none(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +w: Mm.Buffers, +cs: Mm.Buffers, +t: U32, +f: A.Fits(N.Prog.two(g)), +g5: Fs.Wrote5(z, w), +h: S.View.of(cs, 0n, N.Prog.two(g), Fs.Saves(z, w)), +st: S.Control.is(w, 0, 0), +n1: U32, +n2: U32, +s1: {W.Size(w, 1) == Some{n1} : Mu()}, +s2: {W.Size(w, 2) == Some{n2} : Mu()},
  n: Ca.Stands(g, fx, s, z, w)) -> On.Waits(g, fx, s, Last(cs, t)):
  +two = N.Prog.two(g)
  +v = Fs.Saves(z, w)
  +u = Last(v, t)
  +a = {({==}, ({==}, Unit{})) : Bh.All(End(t))}
  +r = room(v, cs, two, f, h)
  +st2 = {last.zero(v, t, r) : S.Control.is(u, 0, 0)}
  (z, (u, (stands.quiet(g, fx, s, z, w, u, f, Ri.quiet(two, z, w, cs, t, f, g5, h, st), Ri.sized(two, Bh.Acts.do(End(t), cs), u, An.view(End(t), v, cs, two, f, a, h)), n), (saved(z, End(t), v, cs, two, f, a, h, Fs.saved(z, w, g5)), (An.view(End(t), v, cs, two, f, a, h), st2)))))

# More pages
# ----------

# a buffer of whole pages
def pages.of(+w: Mm.Buffers, +b: U32, +d: Mm.Buffer, +e: {Mm.Buffers.at(w, b) == Some{d} : MB()}, h: Up.Paged(Mm.Buffer.size(d))) -> N.Pages.are(w, b, Sv.Spirv.pages(d)):
  (l, m) = h
  (l, Equal.trans(Mu(), W.Size(w, b), Some{Mm.Buffer.size(d)}, Some{U32.mul(Sv.Spirv.pages(d), 16384)}, Bh.size.at(w, b, d, e), Equal.cong(U32, Mu(), y => Some{y}, Mm.Buffer.size(d), U32.mul(Sv.Spirv.pages(d), 16384), Equal.sym(U32, U32.mul(Sv.Spirv.pages(d), 16384), Mm.Buffer.size(d), m))))

# the arrays are what was asked for, or they stay
def Arrays.as(+w: Mm.Buffers, +u: Mm.Buffers, +a: U32) -> Data:
  Gc.Alt({a == 2 : U32}, {Mm.Buffers.at(w, 2) == Mm.Buffers.at(u, 2) : MB()})

def made.count(+w: Mm.Buffers, +u: Mm.Buffers, +a: U32, +r4: {Me.Read(u, 0, 34) == Me.Read(w, 0, 34) : Mu()}, +r8: {Me.Read(u, 0, 38) == Me.Read(w, 0, 38) : Mu()}, t: Gc.Alt({a == 1 : U32}, {a == 2 : U32})) -> N.Word.stays(w, u, N.Served.count(a)):
  match t:
    case Inl{+e}:
      %Equal.sym(U32, a, 1, e) : N.Word.stays(w, u, N.Served.count(_))
      r4
    case Inr{+e}:
      %Equal.sym(U32, a, 2, e) : N.Word.stays(w, u, N.Served.count(_))
      r8

def made.arrays(+w: Mm.Buffers, +u: Mm.Buffers, +a: U32, +st: S.Control.is(w, 0, 4), +c3: S.Control.is(w, 3, a), +r8: {Me.Read(u, 0, 38) == Me.Read(w, 0, 38) : Mu()}, h: Arrays.as(w, u, a)) ->
  Gc.Alt(Gc.And(S.Control.is(w, 0, 4), S.Control.is(w, 3, 2)), Gc.And(N.Size.stays(w, u, 2), N.Word.stays(w, u, 38))):
  match h:
    case Inl{+e}:
      Inl{(st, (%e : S.Control.is(w, 3, _); c3))}
    case Inr{+e}:
      Inr{(Equal.cong(MB(), Mu(), d => W.Size.of(d), Mm.Buffers.at(u, 2), Mm.Buffers.at(w, 2), Equal.sym(MB(), Mm.Buffers.at(w, 2), Mm.Buffers.at(u, 2), e)), r8)}

def made(+w: Mm.Buffers, +u: Mm.Buffers, +a: U32, +p: U32, +tw: Gc.Alt({a == 1 : U32}, {a == 2 : U32}), +st: S.Control.is(w, 0, 4), +c3: S.Control.is(w, 3, a), mr: N.Pages.more(w, a, p), +up: N.Pages.are(u, a, p), +w4: S.Control.is(u, 4, p), +w5: S.Control.is(u, 5, 0), +r1: N.Word.stays(w, u, 1), +r4: {Me.Read(u, 0, 34) == Me.Read(w, 0, 34) : Mu()}, +r8: {Me.Read(u, 0, 38) == Me.Read(w, 0, 38) : Mu()}, +ar: Arrays.as(w, u, a), +me: N.Served.memory(w, u)) -> N.Served(0n, w, u):
  (+y, (+p0, (c4, (pa, en)))) = mr
  ((r1, w5), (Inr{(a, (y, (p0, (p, ((tw, (c3, c4)), ((pa, up), ((w4, (w5, Inr{made.count(w, u, a, r4, r8, tw)})), en)))))))}, (made.arrays(w, u, a, st, c3, r8, ar), me)))

def Pages(+a: U32, +d: Mm.Buffer, +p: U32, +t: U32) -> Bh.Acts():
  [A.Act.buffer{a, Bh.Page(d, p)}, A.Act.word{4, p}, Bh.Zero(), Bh.Turns(t)]

def control.size(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +w: Mm.Buffers, h: Ca.Stands(g, fx, s, z, w)) -> {W.Size(w, 0) == Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))} : Mu()}:
  ((_, (a, _)), _) = h
  a

def more.of(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +w: Mm.Buffers, +cs: Mm.Buffers, +t: U32, +f: A.Fits(N.Prog.two(g)), +g5: Fs.Wrote5(z, w), +h: S.View.of(cs, 0n, N.Prog.two(g), Fs.Saves(z, w)), +a: U32, +tw: Gc.Alt({a == 1 : U32}, {a == 2 : U32}), +d: Mm.Buffer, +p: U32, +al: Bh.All(Pages(a, d, p, t)), +st: S.Control.is(w, 0, 4), +c3: S.Control.is(w, 3, a),
  +mr: N.Pages.more(w, a, p), +ls: S.Yes(U32.is_lt(p, 65536)), kn: (N.Pages.are(Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t), a, p) -> {Me.Read(Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t), 0, 34) == Me.Read(w, 0, 34) : Mu()} -> Gc.And(N.Pages.known(w, Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t)), N.Served.memory(w, Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t)))), +w4: S.Control.is(Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t), 4, p), +sa: {W.Size(Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t), a) == Some{U32.mul(p, 16384)} : Mu()}, +w5: S.Control.is(Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t), 5, 0), +r1: N.Word.stays(w, Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t), 1), +u3: {Mm.Buffers.at(Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t), 3) == Mm.Buffers.at(w, 3) : MB()},
  +st2: S.Control.is(Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t), 0, 0), +n1: U32, +n2: U32, +s1: {W.Size(w, 1) == Some{n1} : Mu()}, +s2: {W.Size(w, 2) == Some{n2} : Mu()}, +gs: Gc.And(An.Grows(w, Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t), 1), An.Grows(w, Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t), 2)), +ar: Arrays.as(w, Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t), a), +n: Ca.Stands(g, fx, s, z, w)) ->
  On.Waits(g, fx, s, Last(Bh.Acts.do(Bh.More(a, d, p), cs), t)):
  (+g1, +g2) = gs
  +two = N.Prog.two(g)
  +v = Fs.Saves(z, w)
  +u = Last(Bh.Acts.do(Bh.More(a, d, p), v), t)
  +as = Pages(a, d, p, t)
  +r4 = {first.word(w, u, 34n, An.words(1n, as, z, w, cs, two, f, 34n, {==}, {==}, g5, al, h)) : {Me.Read(u, 0, 34) == Me.Read(w, 0, 34) : Mu()}}
  +r8 = {first.word(w, u, 38n, An.words(1n, as, z, w, cs, two, f, 38n, {==}, {==}, g5, al, h)) : {Me.Read(u, 0, 38) == Me.Read(w, 0, 38) : Mu()}}
  +ks = {kn((ls, sa))(r4) : Gc.And(N.Pages.known(w, u), N.Served.memory(w, u))}
  +sv = {made(w, u, a, p, tw, st, c3, mr, (ls, sa), w4, w5, r1, r4, r8, ar, K.p2.snd(N.Pages.known(w, u), N.Served.memory(w, u), ks)) : N.Served(0n, w, u)}
  +q = {puts(as, z, w, cs, two, f, g5, al, h, st2, Inr{st}, Inr{(w5, Inl{(a, (c3, (tw, ((p, (w4, sa)), (p, (w4, (ls, mr)))))))})}, K.p2.fst(N.Pages.known(w, u), N.Served.memory(w, u), ks), n1, n2, s1, s2, g1, g2, u3, control.size(g, fx, s, z, w, n)) : N.Break.puts(w, u, two)}
  (z, (u, (stands(g, fx, s, z, w, u, f, q, sv, st, Ri.sized(two, Bh.Acts.do(as, cs), u, An.view(as, v, cs, two, f, al, h)), An.longer(w, u, n1, s1, g1), g1, n), (saved(z, as, v, cs, two, f, al, h, Fs.saved(z, w, g5)), (An.view(as, v, cs, two, f, al, h), st2)))))

# LEMMA. a: 1 for the memory, 2 for the arrays; b: the other one
def more(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +w: Mm.Buffers, +cs: Mm.Buffers, +t: U32, +f: A.Fits(N.Prog.two(g)), +g5: Fs.Wrote5(z, w), +h: S.View.of(cs, 0n, N.Prog.two(g), Fs.Saves(z, w)), +a: U32, +o: {U32.is_eq(a, 0) == False{} : Bool}, +o1: {U32.is_eq(0, a) == False{} : Bool}, +o3: {U32.is_eq(3, a) == False{} : Bool}, +tw: Gc.Alt({a == 1 : U32}, {a == 2 : U32}),
  +d: Mm.Buffer, +p: U32, +ed: {Mm.Buffers.at(w, a) == Some{d} : MB()}, +le: Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(U32.mul(p, 16384))), +hp: Up.Paged(Mm.Buffer.size(d)), +y: U32, +c4: S.Control.is(w, 4, y), +ls: S.Yes(U32.is_lt(p, 65536)), +en: Gn.Enough(Sv.Spirv.pages(d), y, p), kn: (N.Pages.are(Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t), a, p) -> {Me.Read(Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t), 0, 34) == Me.Read(w, 0, 34) : Mu()} -> Gc.And(N.Pages.known(w, Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t)), N.Served.memory(w, Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t)))),
  +st: S.Control.is(w, 0, 4), +c5: S.Control.is(w, 5, 0), +c3: S.Control.is(w, 3, a), +n1: U32, +n2: U32, +s1: {W.Size(w, 1) == Some{n1} : Mu()}, +s2: {W.Size(w, 2) == Some{n2} : Mu()},
  gs: (An.Grows(w, Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t), a) -> Gc.And(An.Grows(w, Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t), 1), An.Grows(w, Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t), 2))), +ar: Arrays.as(w, Last(Bh.Acts.do(Bh.More(a, d, p), Fs.Saves(z, w)), t), a), n: Ca.Stands(g, fx, s, z, w)) -> On.Waits(g, fx, s, Last(Bh.Acts.do(Bh.More(a, d, p), cs), t)):
  +two = N.Prog.two(g)
  +v = Fs.Saves(z, w)
  +ev = {Equal.trans(MB(), Mm.Buffers.at(v, a), Mm.Buffers.at(w, a), Some{d}, Equal.sym(MB(), Mm.Buffers.at(w, a), Mm.Buffers.at(v, a), Fs.beside(z, w, a, o)), ed) : {Mm.Buffers.at(v, a) == Some{d} : MB()}}
  +v1 = Mm.Buffers.with(v, a, Bh.Page(d, p))
  +v2 = Bh.Acts.do(Bh.More(a, d, p), v)
  +c2 = Bh.Acts.do(Bh.More(a, d, p), cs)
  +u = Last(v2, t)
  +as = Pages(a, d, p, t)
  +al = {(o1, ({==}, ({==}, ({==}, Unit{})))) : Bh.All(as)}
  +h1 = {An.view([A.Act.buffer{a, Bh.Page(d, p)}], v, cs, two, f, (o1, Unit{}), h) : S.View.of(Mm.Buffers.with(cs, a, Bh.Page(d, p)), 0n, two, v1)}
  +h2 = {An.view(Bh.More(a, d, p), v, cs, two, f, (o1, ({==}, Unit{})), h) : S.View.of(c2, 0n, two, v2)}
  +r = room(v2, c2, two, f, h2)
  +st2 = {last.zero(v2, t, r) : S.Control.is(u, 0, 0)}
  +w4 = {Equal.trans(Mu(), Me.Read(u, 0, 4), Me.Read(v2, 0, 4), Some{p}, last.word(v2, t, 4, {==}, {==}, r), W.there(v1, 0, 4, p, v2, Wh.puts(v1, 4, p, A.in.view(v1, Mm.Buffers.with(cs, a, Bh.Page(d, p)), two, 4, {==}, f, h1)))) : S.Control.is(u, 4, p)}
  +ua = {Equal.trans(MB(), Mm.Buffers.at(u, a), Mm.Buffers.at(v2, a), Some{Bh.Page(d, p)}, last.other(v2, t, a, o), Equal.trans(MB(), Mm.Buffers.at(v2, a), Mm.Buffers.at(v1, a), Some{Bh.Page(d, p)}, Bh.other(v1, 4, p, a, o), W.with.same(v, a, Bh.Page(d, p)))) : {Mm.Buffers.at(u, a) == Some{Bh.Page(d, p)} : MB()}}
  +sa = {Equal.trans(Mu(), W.Size(u, a), Some{Mm.Buffer.size(Bh.Page(d, p))}, Some{U32.mul(p, 16384)}, Bh.size.at(u, a, Bh.Page(d, p), ua), Equal.cong(U32, Mu(), y => Some{y}, Mm.Buffer.size(Bh.Page(d, p)), U32.mul(p, 16384), Bh.page.size(d, p))) : {W.Size(u, a) == Some{U32.mul(p, 16384)} : Mu()}}
  +w5 = {Equal.trans(Mu(), Me.Read(u, 0, 5), Me.Read(w, 0, 5), Some{0}, Equal.sym(Mu(), Me.Read(w, 0, 5), Me.Read(u, 0, 5), An.five(as, z, w, cs, two, f, g5, al, h)), c5) : S.Control.is(u, 5, 0)}
  +r1 = {Equal.trans(Mu(), Me.Read(u, 0, 1), Me.Read(v2, 0, 1), Me.Read(w, 0, 1), last.word(v2, t, 1, {==}, {==}, r), Equal.trans(Mu(), Me.Read(v2, 0, 1), Me.Read(v1, 0, 1), Me.Read(w, 0, 1), Wh.kept(v1, 4, p, 1, A.in.view(v1, Mm.Buffers.with(cs, a, Bh.Page(d, p)), two, 4, {==}, f, h1), {==}),
    Equal.trans(Mu(), Me.Read(v1, 0, 1), Me.Read(v, 0, 1), Me.Read(w, 0, 1), Equal.cong(MB(), Mu(), m => W.Read.at(m, 1), Mm.Buffers.at(v1, 0), Mm.Buffers.at(v, 0), W.with.other(v, a, Bh.Page(d, p), 0, o1)), Equal.sym(Mu(), Me.Read(w, 0, 1), Me.Read(v, 0, 1), Fs.near(z, w, 1, {==}, {==}, {==}, {==}, {==}, g5))))) : N.Word.stays(w, u, 1)}
  +u3 = {Equal.trans(MB(), Mm.Buffers.at(u, 3), Mm.Buffers.at(v2, 3), Mm.Buffers.at(w, 3), last.other(v2, t, 3, {==}), Equal.trans(MB(), Mm.Buffers.at(v2, 3), Mm.Buffers.at(v1, 3), Mm.Buffers.at(w, 3), Bh.other(v1, 4, p, 3, {==}), Equal.trans(MB(), Mm.Buffers.at(v1, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(w, 3), W.with.other(v, a, Bh.Page(d, p), 3, o3),
    Equal.sym(MB(), Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), Fs.beside(z, w, 3, {==}))))) : {Mm.Buffers.at(u, 3) == Mm.Buffers.at(w, 3) : MB()}}
  more.of(g, fx, s, z, w, cs, t, f, g5, h, a, tw, d, p, al, st, c3, (y, (Sv.Spirv.pages(d), (c4, (pages.of(w, a, d, ed, hp), en)))), ls, kn, w4, sa, w5, r1, u3, st2, n1, n2, s1, s2, gs(Inr{(d, (p, ((ed, ua), le)))}), ar, n)
