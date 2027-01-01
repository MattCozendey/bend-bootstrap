# What the word 5 of control leaves the same
# ==========================================
#
# Fives of ./lanes_boots.bend: the way ends at e, and the lane has v, which may have another word 5. LEMMA sees: so v is what the lane sees after a turn that wrote nothing (Sees of ./lanes_next_call.bend). LEMMA space: the places of the call are in v too. LEMMA home: the program and the sizes are in e too.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/bits.bend as Bi
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/wait_host.bend as Wh
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/host/low.bend as Lo
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_boots_loop.bend as Blo
import ./lanes_first_turn.bend as Ft
import ./lanes_solo_first.bend as Fs
import ./lanes_done_fives.bend as Fv
import ./lanes_next_call.bend as Nx
import ./lanes_home_cells.bend as Hc
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_state.bend as Ss2

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# e has its words, as v has
def big(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +f: A.Fits(two), h: B.Fives(two, e, v)) -> Lo.Big(e):
  (+x, +vw) = h
  Fv.big.back(e, x, Fs.big(two, v, Fv.Put(e, x), f, vw))

def read.of(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +x: U32, +p: Nat, +g: Lo.Big(e), +lt: S.Yes(Nat.is_lt(p, Sl.Slice.size(two))), +n: {U32.is_eq(Gr.U(p), 5) == False{} : Bool}, +vw: S.View.of(v, 0n, two, Fv.Put(e, x))) -> {Me.Read(e, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Mu()}:
  Equal.trans(Mu(), Me.Read(e, 0, Gr.U(p)), Me.Read(Fv.Put(e, x), 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Equal.sym(Mu(), Me.Read(Fv.Put(e, x), 0, Gr.U(p)), Me.Read(e, 0, Gr.U(p)), Wh.kept(e, 5, x, Gr.U(p), Fv.in.five(e, g), n)), Ft.inside(Fv.Put(e, x), v, Sl.Slice.size(two), p, lt, vw))

# LEMMA
def read(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +p: Nat, +f: A.Fits(two), +lt: S.Yes(Nat.is_lt(p, Sl.Slice.size(two))), +n: {U32.is_eq(Gr.U(p), 5) == False{} : Bool}, +h: B.Fives(two, e, v)) -> {Me.Read(e, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Mu()}:
  (+x, +vw) = h
  read.of(two, e, v, x, p, big(two, e, v, f, (x, vw)), lt, n, vw)

def both(n: Nat, +two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +i: Nat, +f: A.Fits(two), +hi: Gc.Le(6n, i), +le: Gc.Le(Nat.add(i, n), Sl.Slice.size(two)), +h: B.Fives(two, e, v)) -> S.Words.both(n, e, 0, i, v, 0, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +l2 = {Ft.less(i, p, Sl.Slice.size(two), le) : Gc.Le(Nat.add(i, p), Sl.Slice.size(two))}
      (read(two, e, v, Nat.add(i, p), f, K.le.lt(Nat.add(i, p), Sl.Slice.size(two), Ft.step(i, p, Sl.Slice.size(two), le)), Hc.far(Nat.add(i, p), 5n, Nm.fits.le(Nu.n32(), Nat.add(i, p), Sl.Slice.size(two), l2, A.size.fits(two, f)), {==}, K.le.trans(6n, i, Nat.add(i, p), hi, K.le.add(i, p))), h),
        both(p, two, e, v, i, f, hi, l2, h))

def links(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +f: A.Fits(two), +h: B.Fives(two, e, v)) -> S.Words.both(128n, e, 0, Sl.Slice.links(two), v, 0, Sl.Slice.links(two)):
  both(128n, two, e, v, Sl.Slice.links(two), f, {==}, Ss2.tail(two), h)

# the memory, the arrays and the code
def at.of(+e: Mm.Buffers, +v: Mm.Buffers, +x: U32, +b: U32, +o: {U32.is_eq(b, 0) == False{} : Bool}, +a: {Mm.Buffers.at(Fv.Put(e, x), b) == Mm.Buffers.at(v, b) : MB()}) -> {Mm.Buffers.at(e, b) == Mm.Buffers.at(v, b) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(e, b), Mm.Buffers.at(Fv.Put(e, x), b), Mm.Buffers.at(v, b), Equal.sym(MB(), Mm.Buffers.at(Fv.Put(e, x), b), Mm.Buffers.at(e, b), Fv.other(e, x, b, o)), a)

# LEMMA
def at(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, h: B.Fives(two, e, v)) -> Sc.Shared.same(e, v):
  match h:
    case Tuple{+x, Tuple{_, Tuple{_, Tuple{+a, Tuple{+b, +c}}}}}:
      (at.of(e, v, x, 1, {==}, a), (at.of(e, v, x, 2, {==}, b), at.of(e, v, x, 3, {==}, c)))

def at.one(+e: Mm.Buffers, +v: Mm.Buffers, h: Sc.Shared.same(e, v)) -> {Mm.Buffers.at(e, 1) == Mm.Buffers.at(v, 1) : MB()}:
  (a, _) = h
  a

def one(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +h: B.Fives(two, e, v)) -> {Mm.Buffers.at(e, 1) == Mm.Buffers.at(v, 1) : MB()}:
  at.one(e, v, at(two, e, v, h))

def scan(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +f: A.Fits(two), +h: B.Fives(two, e, v)) -> N.Scan.same(e, v, two):
  +o = Sl.Slice.links(two)
  both(4n, two, e, v, Nat.add(o, 96n), f, {==}, K.le.trans(Nat.add(Nat.add(o, 96n), 4n), Nat.add(o, 128n), Sl.Slice.size(two), (%Equal.sym(Nat, Nat.add(Nat.add(o, 96n), 4n), Nat.add(o, 100n), K.add.assoc(o, 96n, 4n)) : Gc.Le(_, Nat.add(o, 128n)); Bi.le.add2(o, 100n, o, 128n, K.le.refl(o), {==})), Ss2.tail(two)), h)

# LEMMA
def sees(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +f: A.Fits(two), +h: B.Fives(two, e, v)) -> Nx.Sees(two, e, v):
  (at(two, e, v, h), (both(Nat.sub(Sl.Slice.links(two), 16n), two, e, v, 16n, f, {==}, K.le.trans(Sl.Slice.links(two), Nat.add(Sl.Slice.links(two), 128n), Sl.Slice.size(two), K.le.add(Sl.Slice.links(two), 128n), Ss2.tail(two)), h),
    (scan(two, e, v, f, h), Equal.sym(Mu(), Me.Read(e, 0, 0), Me.Read(v, 0, 0), read(two, e, v, 0n, f, {==}, {==}, h)))))

# the mode is the same one
def mode(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +f: A.Fits(two), +h: B.Fives(two, e, v)) -> Se.Mode.goes(0n, e, v, two):
  +m => a => Blo.link(two, e, v, 49n, 128n, m, {==}, links(two, e, v, f, h), a)

# LEMMA
def space(+g: N.Prog, +fx: Ss.Fix, +m: Ca.Words(), +x: S.Space, +e: Mm.Buffers, +v: Mm.Buffers, +f: A.Fits(N.Prog.two(g)), +h: B.Fives(N.Prog.two(g), e, v), a: Ca.Space(g, fx, m, x, e)) -> Ca.Space(g, fx, m, x, v):
  Ca.space.link(g, fx, m, x, e, v, Se.cap.read(e, v, x, one(N.Prog.two(g), e, v, h)), links(N.Prog.two(g), e, v, f, h), a)

# What the way has at its end
# ---------------------------

def size.of(+e: Mm.Buffers, +v: Mm.Buffers, +b: U32, +n: Mu(), +q: {Mm.Buffers.at(e, b) == Mm.Buffers.at(v, b) : MB()}, h: {W.Size(v, b) == n : Mu()}) -> {W.Size(e, b) == n : Mu()}:
  Equal.trans(Mu(), W.Size(e, b), W.Size(v, b), n, Equal.cong(MB(), Mu(), a => W.Size.of(a), Mm.Buffers.at(e, b), Mm.Buffers.at(v, b), q), h)

def whole(+e: Mm.Buffers, +v: Mm.Buffers, +b: U32, +q: {Mm.Buffers.at(e, b) == Mm.Buffers.at(v, b) : MB()}, h: B.Whole(v, b)) -> B.Whole(e, b):
  match h:
    case Tuple{+n, Tuple{+s, +p}}:
      (n, (size.of(e, v, b, Some{n}, q, s), p))

def size(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +f: A.Fits(two), h: B.Fives(two, e, v)) -> {W.Size(e, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}:
  (+x, +vw) = h
  Equal.trans(Mu(), W.Size(e, 0), W.Size(Fv.Put(e, x), 0), Some{Gr.U(Sl.Slice.size(two))}, Equal.sym(Mu(), W.Size(Fv.Put(e, x), 0), W.Size(e, 0), Fv.size(e, x, big(two, e, v, f, (x, vw)))), Fv.view.size(two, v, Fv.Put(e, x), vw))

def home.of(+g: N.Prog, +fx: Ss.Fix, +e: Mm.Buffers, +v: Mm.Buffers, s: {W.Size(e, 0) == Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))} : Mu()}, q: Sc.Shared.same(e, v), h: Ca.Home(g, fx, v)) -> Ca.Home(g, fx, e):
  match q h:
    case Tuple{+a, Tuple{+b, +c}} Tuple{co, Tuple{_, Tuple{+mm, +ar}}}:
      (Ca.there(g, fx, v, e, c, co), (s, (whole(e, v, 1, a, mm), whole(e, v, 2, b, ar))))

# LEMMA
def home(+g: N.Prog, +fx: Ss.Fix, +e: Mm.Buffers, +v: Mm.Buffers, +f: A.Fits(N.Prog.two(g)), +h: B.Fives(N.Prog.two(g), e, v), co: Ca.Home(g, fx, v)) -> Ca.Home(g, fx, e):
  home.of(g, fx, e, v, size(N.Prog.two(g), e, v, f, h), at(N.Prog.two(g), e, v, h), co)
