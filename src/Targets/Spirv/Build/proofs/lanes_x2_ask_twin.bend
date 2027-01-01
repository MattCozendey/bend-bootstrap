# X2: buffers that a program of one lane does not tell apart
# ==========================================================
#
# Twin: the same words of control from the fifth one on, the same status, and the same other buffers. The host writes the word 2 (how many turns come), and the program never reads it. LEMMAS way, early: what may come after the one may come after the other.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_first.bend as Fi
import ./lanes_first_turn.bend as Ft
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_solo.bend as So
import ./lanes_control_zero.bend as Ze
import ./lanes_x2_early_moves.bend as Mo

def MU() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# the words of control from the fifth one on, in the slice of the first lane
def Far(+two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers) -> Data:
  S.Words.both(Nat.sub(Sl.Slice.size(two), 5n), v, 0, 5n, v2, 0, 5n)

def Beside(+v: Mm.Buffers, +v2: Mm.Buffers) -> Data:
  Gc.And({Mm.Buffers.at(v, 1) == Mm.Buffers.at(v2, 1) : MB()}, Gc.And({Mm.Buffers.at(v, 2) == Mm.Buffers.at(v2, 2) : MB()}, {Mm.Buffers.at(v, 3) == Mm.Buffers.at(v2, 3) : MB()}))

def Twin(+keep: Bool, +two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers) -> Data:
  Gc.And({Me.Read(v, 0, 0) == Me.Read(v2, 0, 0) : MU()}, Gc.And(Gc.Alt({keep == False{} : Bool}, S.Words.both(2n, v, 0, 3n, v2, 0, 3n)), Gc.And(Far(two, v, v2), Beside(v, v2))))

# A word of the twin
# ------------------

def far(+two: Nat, +j: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +five: Gc.Le(5n, j), +le: Gc.Le(1n+j, Sl.Slice.size(two)), h: Far(two, v, v2)) -> {Me.Read(v, 0, Gr.U(j)) == Me.Read(v2, 0, Gr.U(j)) : MU()}:
  +z = Sl.Slice.size(two)
  +p = Nat.sub(j, 5n)
  +ej = {K.le.sub(5n, j, five) : {Nat.add(5n, p) == j : Nat}}
  +ez = {K.le.sub(5n, z, K.le.trans(5n, j, z, five, K.le.trans(j, 1n+j, z, K.le.right(1n, j), le))) : {Nat.add(5n, Nat.sub(z, 5n)) == z : Nat}}
  +l = {Mo.lt.cut(5n, p, Nat.sub(z, 5n), (%Equal.sym(Nat, Nat.add(5n, p), j, ej) : {Nat.is_lt(_, Nat.add(5n, Nat.sub(z, 5n))) == True{} : Bool}; %Equal.sym(Nat, Nat.add(5n, Nat.sub(z, 5n)), z, ez) : {Nat.is_lt(j, _) == True{} : Bool}; K.le.lt(j, z, le))) : {Nat.is_lt(p, Nat.sub(z, 5n)) == True{} : Bool}}
  %ej : {Me.Read(v, 0, Gr.U(_)) == Me.Read(v2, 0, Gr.U(_)) : MU()}
  Bh.both.at(Nat.sub(z, 5n), p, v, 0, 5n, v2, l, h)

# n words from the word i on
def range(n: Nat, +two: Nat, +i: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +five: Gc.Le(5n, i), +le: Gc.Le(Nat.add(i, n), Sl.Slice.size(two)), +h: Far(two, v, v2)) -> S.Words.both(n, v, 0, i, v2, 0, i):
  match n:
    case 0n:
      Unit{}
    case 1n++q:
      +l = {(%K.add.succ(i, q) : Gc.Le(_, Sl.Slice.size(two)); le) : Gc.Le(1n+Nat.add(i, q), Sl.Slice.size(two))}
      (far(two, Nat.add(i, q), v, v2, K.le.trans(5n, i, Nat.add(i, q), five, K.le.add(i, q)), l, h), range(q, two, i, v, v2, five, K.le.trans(Nat.add(i, q), 1n+Nat.add(i, q), Sl.Slice.size(two), K.le.right(1n, Nat.add(i, q)), l), h))

# a register, which is in the first 128 words
def low(+two: Nat, +j: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +five: Gc.Le(5n, j), +le: Gc.Le(1n+j, 128n), h: Far(two, v, v2)) -> {Me.Read(v, 0, Gr.U(j)) == Me.Read(v2, 0, Gr.U(j)) : MU()}:
  far(two, j, v, v2, five, K.le.trans(1n+j, 128n, Sl.Slice.size(two), le, {==}), h)

# the word j of the links
def link(+two: Nat, +j: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +l: {Nat.is_lt(j, 128n) == True{} : Bool}, h: Far(two, v, v2)) -> {S.Link(v, two, Gr.U(j)) == S.Link(v2, two, Gr.U(j)) : MU()}:
  +o = Sl.Slice.links(two)
  %Equal.sym(U32, U32.add(Gr.U(o), Gr.U(j)), Gr.U(Nat.add(o, j)), Gr.add.nat(o, j)) : {Me.Read(v, 0, _) == Me.Read(v2, 0, _) : MU()}
  far(two, Nat.add(o, j), v, v2, K.le.trans(5n, o, Nat.add(o, j), {==}, K.le.add(o, j)),
    (%K.add.succ(o, j) : Gc.Le(_, Sl.Slice.size(two)); %Equal.sym(Nat, Sl.Slice.size(two), Nat.add(o, 128n), K.add.comm(128n, o)) : Gc.Le(Nat.add(o, 1n+j), _); K.le.mono(o, 1n+j, 128n, K.lt.le(j, 128n, l))), h)

# The state of the program
# ------------------------

# LEMMA: what may come after v2 may come after v
def near(+keep: Bool, +two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +u: Mm.Buffers, +e: B.Same.size(v, v2, 0), tw: Twin(keep, two, v, v2), n: So.Near(keep, two, v2, u)) -> So.Near(keep, two, v, u):
  (f0, (f1, (+fr, (+b1, (b2, b3))))) = tw
  ((e0, sz), (k, ((a1, (a2, (a3, a4))), ((p1, p2), ((l4, lm), (g1, (g2, e3))))))) = n
  +es = {Equal.cong(MB(), MU(), m => W.Size.of(m), Mm.Buffers.at(v, 1), Mm.Buffers.at(v2, 1), b1) : {W.Size(v, 1) == W.Size(v2, 1) : MU()}}
  +z = Sl.Slice.size(two)
  +o = Sl.Slice.links(two)
  +md = {link(two, U32.to_nat(G.At.mode()), v, v2, {==}, fr) : {S.Link(v, two, G.At.mode()) == S.Link(v2, two, G.At.mode()) : MU()}}
  ((Equal.trans(MU(), Me.Read(v, 0, 0), Me.Read(v2, 0, 0), Me.Read(u, 0, 0), f0, e0), B.size.back(v, v2, u, 0, e, sz)),
    (Bh.low.back(keep, v, v2, u, es, f1, k),
      ((Bh.both.trans(18n, v, v2, u, 16n, range(18n, two, 16n, v, v2, {==}, {==}, fr), a1), (Bh.both.trans(3n, v, v2, u, 35n, range(3n, two, 35n, v, v2, {==}, {==}, fr), a2), (Bh.both.trans(7n, v, v2, u, 39n, range(7n, two, 39n, v, v2, {==}, {==}, fr), a3),
          Bh.both.trans(Nat.sub(o, 50n), v, v2, u, 50n, range(Nat.sub(o, 50n), two, 50n, v, v2, {==}, (%Equal.sym(Nat, Nat.add(50n, Nat.sub(o, 50n)), o, K.le.sub(50n, o, {==})) : Gc.Le(_, z); A.link.all(two)), fr), a4)))),
        ((Bh.count.back(Unit, Unit, v, v2, u, low(two, 34n, v, v2, {==}, {==}, fr), es, t => t, p1), Bh.pages.back.of(v, v2, u, 38, 2, low(two, 38n, v, v2, {==}, {==}, fr), p2)),
          ((Bh.both.trans(4n, v, v2, u, Nat.add(o, 96n), range(4n, two, Nat.add(o, 96n), v, v2, K.le.trans(5n, o, Nat.add(o, 96n), {==}, K.le.add(o, 96n)),
                (%Equal.sym(Nat, Nat.add(Nat.add(o, 96n), 4n), Nat.add(o, 100n), K.add.assoc(o, 96n, 4n)) : Gc.Le(_, z); A.link.in(100n, two, {==})), fr), l4), Equal.trans(MU(), S.Link(v, two, G.At.mode()), S.Link(v2, two, G.At.mode()), S.Link(u, two, G.At.mode()), md, lm)),
            (Bh.memory.back(two, v, v2, u, (low(two, U32.to_nat(G.Reg.base()), v, v2, {==}, {==}, fr), md), b1, g1), (Bh.arrays.back(v, v2, u, b2, g2), Equal.trans(MB(), Mm.Buffers.at(v, 3), Mm.Buffers.at(v2, 3), Mm.Buffers.at(u, 3), b3, e3))))))))

# LEMMA
def way(k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +v2: Mm.Buffers, +keep: Bool, +e: B.Same.size(v, v2, 0), +tw: Twin(keep, N.Prog.two(g), v, v2), h: So.Way(k, dr, g, fx, s, keep, o, xs, z, v)) -> So.Way(k, dr, g, fx, s, keep, o, xs, z, v2):
  match k h:
    case 0n x:
      x
    case 1n+p Tuple{t, f}:
      (t, +u => n => f(u)(near(keep, N.Prog.two(g), v, v2, u, e, tw, n)))

# What is true of the buffers
# ---------------------------

def word(+two: Nat, +j: Nat, +x: U32, +v: Mm.Buffers, +v2: Mm.Buffers, +five: Gc.Le(5n, j), +le: Gc.Le(1n+j, 128n), h: Far(two, v, v2), c: S.Control.is(v, Gr.U(j), x)) -> S.Control.is(v2, Gr.U(j), x):
  Equal.trans(MU(), Me.Read(v2, 0, Gr.U(j)), Me.Read(v, 0, Gr.U(j)), Some{x}, Equal.sym(MU(), Me.Read(v, 0, Gr.U(j)), Me.Read(v2, 0, Gr.U(j)), low(two, j, v, v2, five, le, h)), c)

def size(+v: Mm.Buffers, +v2: Mm.Buffers, +b: U32, e: {Mm.Buffers.at(v, b) == Mm.Buffers.at(v2, b) : MB()}) -> {W.Size(v2, b) == W.Size(v, b) : MU()}:
  Equal.cong(MB(), MU(), m => W.Size.of(m), Mm.Buffers.at(v2, b), Mm.Buffers.at(v, b), Equal.sym(MB(), Mm.Buffers.at(v, b), Mm.Buffers.at(v2, b), e))

def count(+two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +h: Far(two, v, v2), q: Beside(v, v2), c: B.Count.zero(v)) -> B.Count.zero(v2):
  match q c:
    case _ Inl{z}:
      Inl{word(two, 40n, 0, v, v2, {==}, {==}, h, z)}
    case Tuple{+q1, Tuple{+q2, _}} Inr{Tuple{z, Tuple{m, a}}}:
      Inr{(word(two, 54n, G.Start.bytes(), v, v2, {==}, {==}, h, z), ((%q1 : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, 128)) == Some{0} : MU()}; m), Bh.arrays.there(v, v2, Equal.sym(MB(), Mm.Buffers.at(v, 2), Mm.Buffers.at(v2, 2), q2), a)))}

def memory(+v: Mm.Buffers, +v2: Mm.Buffers, q: Beside(v, v2), m: B.Memory(v)) -> B.Memory(v2):
  (q1, _) = q
  Bh.memory.size(v2, v, size(v, v2, 1, q1), m)

# as Early.count of lanes_solo.bend
def early.count(+two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +h: Far(two, v, v2), +q: Beside(v, v2), c: So.Early.count(v)) -> So.Early.count(v2):
  match c:
    case Inl{z}:
      Inl{word(two, 54n, 0, v, v2, {==}, {==}, h, z)}
    case Inr{z}:
      Inr{count(two, v, v2, h, q, z)}

def sliced(+two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +e: {W.Size(v2, 0) == W.Size(v, 0) : MU()}, h: So.Sliced(two, v)) -> So.Sliced(two, v2):
  (+n, (s, l)) = h
  (n, (Equal.trans(MU(), W.Size(v2, 0), W.Size(v, 0), Some{n}, e, s), l))

# The slices of the first lane
# ----------------------------

# the word j of the first lane is that of control
def at(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +j: Nat, +le: Gc.Le(1n+j, Sl.Slice.size(two)), h: S.View.of(v, 0n, two, w)) -> {Me.Read(w, 0, Gr.U(j)) == Me.Read(v, 0, Gr.U(j)) : MU()}:
  Ft.inside(w, v, Sl.Slice.size(two), j, K.le.lt(j, Sl.Slice.size(two), le), h)

def views.words(n: Nat, +two: Nat, +i: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +w: Mm.Buffers, +w2: Mm.Buffers, +le: Gc.Le(Nat.add(i, n), Sl.Slice.size(two)), +a: S.View.of(v, 0n, two, w), +b: S.View.of(v2, 0n, two, w2), h: S.Words.both(n, v, 0, i, v2, 0, i)) -> S.Words.both(n, w, 0, i, w2, 0, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n++q Tuple{x, xs}:
      +j = Nat.add(i, q)
      +l = {(%K.add.succ(i, q) : Gc.Le(_, Sl.Slice.size(two)); le) : Gc.Le(1n+j, Sl.Slice.size(two))}
      (Equal.trans(MU(), Me.Read(w, 0, Gr.U(j)), Me.Read(v, 0, Gr.U(j)), Me.Read(w2, 0, Gr.U(j)), at(two, v, w, j, l, a), Equal.trans(MU(), Me.Read(v, 0, Gr.U(j)), Me.Read(v2, 0, Gr.U(j)), Me.Read(w2, 0, Gr.U(j)), x, Equal.sym(MU(), Me.Read(w2, 0, Gr.U(j)), Me.Read(v2, 0, Gr.U(j)), at(two, v2, w2, j, l, b)))),
        views.words(q, two, i, v, v2, w, w2, K.le.trans(j, 1n+j, Sl.Slice.size(two), K.le.right(1n, j), l), a, b, xs))

def views.low(keep: Bool, +two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +w: Mm.Buffers, +w2: Mm.Buffers, +a: S.View.of(v, 0n, two, w), +b: S.View.of(v2, 0n, two, w2), h: Gc.Alt({keep == False{} : Bool}, S.Words.both(2n, v, 0, 3n, v2, 0, 3n))) -> Gc.Alt({keep == False{} : Bool}, S.Words.both(2n, w, 0, 3n, w2, 0, 3n)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{x}:
      Inr{views.words(2n, two, 3n, v, v2, w, w2, {==}, a, b, x)}

def via(+v: Mm.Buffers, +v2: Mm.Buffers, +w: Mm.Buffers, +w2: Mm.Buffers, +b: U32, a: {Mm.Buffers.at(w, b) == Mm.Buffers.at(v, b) : MB()}, h: {Mm.Buffers.at(v, b) == Mm.Buffers.at(v2, b) : MB()}, c: {Mm.Buffers.at(w2, b) == Mm.Buffers.at(v2, b) : MB()}) -> {Mm.Buffers.at(w, b) == Mm.Buffers.at(w2, b) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(w, b), Mm.Buffers.at(v, b), Mm.Buffers.at(w2, b), a, Equal.trans(MB(), Mm.Buffers.at(v, b), Mm.Buffers.at(v2, b), Mm.Buffers.at(w2, b), h, Equal.sym(MB(), Mm.Buffers.at(w2, b), Mm.Buffers.at(v2, b), c)))

def views.three(+v: Mm.Buffers, +v2: Mm.Buffers, +w: Mm.Buffers, +w2: Mm.Buffers, a: Beside(w, v), b: Beside(w2, v2), h: Beside(v, v2)) -> Beside(w, w2):
  (a1, (a2, a3)) = a
  (b1, (b2, b3)) = b
  (h1, (h2, h3)) = h
  (via(v, v2, w, w2, 1, a1, h1, b1), (via(v, v2, w, w2, 2, a2, h2, b2), via(v, v2, w, w2, 3, a3, h3, b3)))

def views.beside(+two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +w: Mm.Buffers, +w2: Mm.Buffers, a: S.View.of(v, 0n, two, w), b: S.View.of(v2, 0n, two, w2), h: Beside(v, v2)) -> Beside(w, w2):
  views.three(v, v2, w, w2, Mo.shared(two, w, v, a), Mo.shared(two, w2, v2, b), h)

# LEMMA: the slices are twins too
def views(+keep: Bool, +two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +w: Mm.Buffers, +w2: Mm.Buffers, +a: S.View.of(v, 0n, two, w), +b: S.View.of(v2, 0n, two, w2), h: Twin(keep, two, v, v2)) -> Twin(keep, two, w, w2):
  (e0, (k, (fr, bs))) = h
  +z = Sl.Slice.size(two)
  (Equal.trans(MU(), Me.Read(w, 0, 0), Me.Read(v, 0, 0), Me.Read(w2, 0, 0), at(two, v, w, 0n, {==}, a), Equal.trans(MU(), Me.Read(v, 0, 0), Me.Read(v2, 0, 0), Me.Read(w2, 0, 0), e0, Equal.sym(MU(), Me.Read(w2, 0, 0), Me.Read(v2, 0, 0), at(two, v2, w2, 0n, {==}, b)))),
    (views.low(keep, two, v, v2, w, w2, a, b, k), (views.words(Nat.sub(z, 5n), two, 5n, v, v2, w, w2, (%Equal.sym(Nat, Nat.add(5n, Nat.sub(z, 5n)), z, K.le.sub(5n, z, {==})) : Gc.Le(_, z); K.le.refl(z)), a, b, fr), views.beside(two, v, v2, w, w2, a, b, bs))))

# Before control has the slices
# -----------------------------

def roomy(+two: Nat, +v: Mm.Buffers, h: So.Sliced(two, v)) -> So.Roomy(two, v):
  (+n, (s, l)) = h
  +x = Sl.Slice.size(two)
  (n, (s, K.le.trans(x, Nat.mul(64n, x), U32.to_nat(n), K.le.add(x, Nat.mul(63n, x)), K.le.trans(Nat.mul(64n, x), Nat.add(Nat.mul(64n, x), 64n), U32.to_nat(n), K.le.add(Nat.mul(64n, x), 64n), l))))

def twin.far(+keep: Bool, +two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, tw: Twin(keep, two, v, v2)) -> Far(two, v, v2):
  (_, (_, (fr, _))) = tw
  fr

def twin.beside(+keep: Bool, +two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, tw: Twin(keep, two, v, v2)) -> Beside(v, v2):
  (_, (_, (_, bs))) = tw
  bs

def begins(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +v2: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +e: {W.Size(v2, 0) == W.Size(v, 0) : MU()}, +tw: Twin(keep, N.Prog.two(g), v, v2), h: So.Begins(k, dr, g, fx, s, keep, o, xs, z, v)) -> So.Begins(k, dr, g, fx, s, keep, o, xs, z, v2):
  (((c, +sl), m), f) = h
  +two = N.Prog.two(g)
  +fr = {twin.far(keep, two, v, v2, tw) : Far(two, v, v2)}
  +bs = {twin.beside(keep, two, v, v2, tw) : Beside(v, v2)}
  +w = Fi.Slice(v, 0n, two)
  +a = {Mo.view(v, two, fw, roomy(two, v, sl)) : S.View.of(v, 0n, two, w)}
  (((count(two, v, v2, fr, bs, c), sliced(two, v, v2, e, sl)), memory(v, v2, bs, m)), +w2 => +b => way(k, dr, g, fx, s, o, xs, z, w, w2, keep, B.size.views(two, v, v2, w, w2, a, b), views(keep, two, v, v2, w, w2, a, b, tw), f(w)(a)))

def begins.if(start: Bool, +k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +v2: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +e: {W.Size(v2, 0) == W.Size(v, 0) : MU()}, +tw: Twin(keep, N.Prog.two(g), v, v2), h: So.Begins.if(start, k, dr, g, fx, s, keep, o, xs, z, v)) -> So.Begins.if(start, k, dr, g, fx, s, keep, o, xs, z, v2):
  match start h:
    case True{} x:
      begins(k, dr, g, fx, s, keep, o, xs, z, v, v2, fw, e, tw, x)
    case False{} x:
      x

# the module did not change yet
def closed(+keep: Bool, +two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, tw: Twin(keep, two, v, v2), wi: S.Control.is(v, G.Wait.wide(), 0)) -> S.Control.is(v2, G.Wait.wide(), 0):
  word(two, U32.to_nat(G.Wait.wide()), 0, v, v2, {==}, {==}, twin.far(keep, two, v, v2, tw), wi)

# as Twin, with what only the start asks for
def Early.twin(+two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers) -> Type:
  Gc.And(Twin(True{}, two, v, v2), {Me.Read(v, 0, 1) == Me.Read(v2, 0, 1) : MU()}) & (Ze.Zeros(v) -> Ze.Zeros(v2))

def twin.keep(+keep: Bool, +two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, tw: Twin(True{}, two, v, v2)) -> Twin(keep, two, v, v2):
  (a, (k, r)) = tw
  (a, (So.low.keep(keep, S.Words.both(2n, v, 0, 3n, v2, 0, 3n), k), r))

# the twin has the memory of v
def whole.twin(+keep: Bool, +two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, tw: Twin(keep, two, v, v2), h: Ze.Whole(Mm.Buffers.at(v, 1))) -> Ze.Whole(Mm.Buffers.at(v2, 1)):
  (_, (_, (_, (b1, _)))) = tw
  %b1 : Ze.Whole(_)
  h

def early.near(+two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +u: Mm.Buffers, +e: B.Same.size(v, v2, 0), +tw: Twin(True{}, two, v, v2), +e1: {Me.Read(v, 0, 1) == Me.Read(v2, 0, 1) : MU()}, zs: Ze.Zeros(v) -> Ze.Zeros(v2), n: So.Early.near(two, v2, u)) -> So.Early.near(two, v, u):
  ((a, b), (g, gw)) = n
  ((near(True{}, two, v, v2, u, e, tw, a), Equal.trans(MU(), Me.Read(v, 0, 1), Me.Read(v2, 0, 1), Me.Read(u, 0, 1), e1, b)), (z => g(zs(z)), w => gw(whole.twin(True{}, two, v, v2, tw, w))))

def early.of(k: Nat, +start: Bool, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +v2: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +e: {W.Size(v2, 0) == W.Size(v, 0) : MU()}, +tw: Twin(True{}, N.Prog.two(g), v, v2), +e1: {Me.Read(v, 0, 1) == Me.Read(v2, 0, 1) : MU()}, zs: Ze.Zeros(v) -> Ze.Zeros(v2), h: So.Early(k, start, dr, g, fx, s, keep, o, xs, z, v)) -> So.Early(k, start, dr, g, fx, s, keep, o, xs, z, v2):
  match k h:
    case 0n x:
      x
    case 1n++p Inl{x}:
      Inl{begins.if(start, 1n+p, dr, g, fx, s, keep, o, xs, z, v, v2, fw, e, twin.keep(keep, N.Prog.two(g), v, v2, tw), x)}
    case 1n++p Inr{Tuple{Tuple{wi, t}, f}}:
      Inr{((closed(True{}, N.Prog.two(g), v, v2, tw, wi), t), +u => n => f(u)(early.near(N.Prog.two(g), v, v2, u, e, tw, e1, zs, n)))}

# LEMMA
def early(k: Nat, +start: Bool, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +v2: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +e: {W.Size(v2, 0) == W.Size(v, 0) : MU()}, t0: Early.twin(N.Prog.two(g), v, v2), h: So.Early(k, start, dr, g, fx, s, keep, o, xs, z, v)) -> So.Early(k, start, dr, g, fx, s, keep, o, xs, z, v2):
  ((+tw, +e1), zs) = t0
  early.of(k, start, dr, g, fx, s, keep, o, xs, z, v, v2, fw, e, tw, e1, zs, h)
