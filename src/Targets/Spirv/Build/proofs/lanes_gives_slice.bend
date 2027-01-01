# The slice of a lane that gave its work up, after its save
# ========================================================
#
# As ./lanes_rests_slice.bend, and the words 17, 20, 21, 44 and 45 of the links can be others too: the lane wrote 17, and it remembers none of what it waited for. LEMMA piece: the piece of a lane that has no task then. Room: what the room of
# a lane without work says.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/slice.bend as Sc
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Code/impl.bend as Cd
import ./lanes_state.bend as S
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ./lanes_now.bend as N
import ./lanes_still.bend as Q
import ./lanes_still_task.bend as T


def Is.link(+q: Nat) -> Bool:
  Nat.is_eq(q, 103n) || (Nat.is_eq(q, 17n) || (Nat.is_eq(q, 20n) || (Nat.is_eq(q, 21n) || (Nat.is_eq(q, 44n) || Nat.is_eq(q, 45n)))))

def Is.cpu(+p: Nat) -> Bool:
  Nat.is_eq(p, 7n) || Nat.is_eq(p, 8n) || Nat.is_eq(p, 10n)

def Is.loose(+links: Nat, +p: Nat) -> Bool:
  Is.link(Nat.sub(p, links)) || Is.cpu(p)

def One.sim(+links: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat) -> Data:
  Gc.Alt(S.Yes(Is.loose(links, p)), Q.Same.at(u, v, p))

def Words(n: Nat, +links: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(One.sim(links, v, u, p), Words(p, links, v, u))

def Sim(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Words(Sl.Slice.size(two), Sl.Slice.links(two), v, u), Sc.Shared.same(u, v))

def word.of(+links: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +nl: {Is.loose(links, p) == False{} : Bool}, h: One.sim(links, v, u, p)) -> Q.Same.at(u, v, p):
  match h:
    case Inl{e}:
      K.ff(Q.Same.at(u, v, p), (%nl : {_ == True{} : Bool}; e))
    case Inr{e}:
      e

def words.if(q: Bool, +n: Nat, +p: Nat, +links: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: {Nat.is_eq(p, n) == q : Bool}, +h: {Nat.is_lt(p, 1n+n) == True{} : Bool}, +x: One.sim(links, v, u, n), next: {Nat.is_lt(p, n) == True{} : Bool} -> One.sim(links, v, u, p)) -> One.sim(links, v, u, p):
  match q:
    case True{}:
      %Equal.sym(Nat, p, n, K.eq.nat(p, n, e)) : One.sim(links, v, u, _)
      x
    case False{}:
      next(K.lt.before(p, n, h, e))

def words(n: Nat, +p: Nat, +links: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +h: {Nat.is_lt(p, n) == True{} : Bool}, w: Words(n, links, v, u)) -> One.sim(links, v, u, p):
  match n w:
    case 0n _:
      K.lt.zero((One.sim(links, v, u, p)), p, h)
    case 1n++n Tuple{+x, +rest}:
      words.if(Nat.is_eq(p, n), n, p, links, v, u, {==}, h, x, g => words(n, p, links, v, u, g, rest))

def same(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +hp: {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}, +nl: {Is.loose(Sl.Slice.links(two), p) == False{} : Bool}, h: Sim(two, v, u)) -> Q.Same.at(u, v, p):
  match h:
    case Tuple{w, _}:
      word.of(Sl.Slice.links(two), v, u, p, nl, words(Sl.Slice.size(two), p, Sl.Slice.links(two), v, u, hp, w))

def link.loose(+two: Nat, +q: Nat, +nl: {Is.link(q) == False{} : Bool}) -> {Is.loose(Sl.Slice.links(two), Nat.add(Sl.Slice.links(two), q)) == False{} : Bool}:
  +z = Sl.Slice.links(two)
  %Equal.sym(Nat, Nat.sub(Nat.add(z, q), z), q, K.sub.add(z, q)) : {Is.link(_) || Is.cpu(Nat.add(z, q)) == False{} : Bool}
  %Equal.sym(Bool, Is.link(q), False{}, nl) : {_ || Is.cpu(Nat.add(z, q)) == False{} : Bool}
  {==}

def link(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +x: U32, +s: Sim(two, v, u), +hq: Gc.Le(1n+q, 128n), +nl: {Is.link(q) == False{} : Bool}, h: S.Link.is(v, two, Gr.U(q), x)) -> S.Link.is(u, two, Gr.U(q), x):
  +z = Sl.Slice.links(two)
  %Gr.nat(z, q) : {Me.Read(u, 0, _) == Some{x} : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(Nat.add(z, q))), Me.Read(v, 0, Gr.U(Nat.add(z, q))), Some{x}, same(two, v, u, Nat.add(z, q), K.le.lt(Nat.add(z, q), Sl.Slice.size(two), Sl.link.word(two, q, hq)), link.loose(two, q, nl), s),
    (%Equal.sym(U32, Gr.U(Nat.add(z, q)), U32.add(Gr.U(z), Gr.U(q)), Gr.nat(z, q)) : {Me.Read(v, 0, _) == Some{x} : Maybe<&2, U32>}; h))

def control(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +x: U32, +s: Sim(two, v, u), +hp: Gc.Le(1n+p, 128n), +nl: {Is.loose(Sl.Slice.links(two), p) == False{} : Bool}, h: S.Control.is(v, Gr.U(p), x)) -> S.Control.is(u, Gr.U(p), x):
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Some{x}, same(two, v, u, p, Q.first.lt(two, p, hp), nl, s), h)

def shared(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, s: Sim(two, v, u)) -> Sc.Shared.same(u, v):
  match s:
    case Tuple{_, e}:
      e

def memory(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, s: Sim(two, v, u)) -> {Mm.Buffers.at(u, 1) == Mm.Buffers.at(v, 1) : Maybe<&2, Mm.Buffer>}:
  match s:
    case Tuple{_, Tuple{e, _}}:
      e

def made(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: U32, +s: Sim(two, v, u), h: N.Made.before(v, two, e)) -> N.Made.before(u, two, e):
  match h:
    case (+x, (a, c)):
      (x, (link(two, v, u, 86n, x, s, {==}, {==}, a), c))

def reg.word(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +j: U32, +p: Nat, +x: U32, +e: {j == Gr.U(p) : U32}, +s: Sim(two, v, u), +hp: Gc.Le(1n+p, 128n), +nl: {Is.loose(Sl.Slice.links(two), p) == False{} : Bool}, h: S.Control.is(v, j, x)) -> S.Control.is(u, j, x):
  %Equal.sym(U32, j, Gr.U(p), e) : S.Control.is(u, _, x)
  control(two, v, u, p, x, s, hp, nl, (%e : S.Control.is(v, _, x); h))

def holds(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +p: Nat, +x: U32, +y: U32, +e: {Ls.At(i) == Gr.U(p) : U32}, +e2: {U32.add(Ls.At(i), 1) == Gr.U(1n+p) : U32}, +s: Sim(two, v, u), +hp: Gc.Le(2n+p, 128n), +n1: {Is.loose(Sl.Slice.links(two), p) == False{} : Bool}, +n2: {Is.loose(Sl.Slice.links(two), 1n+p) == False{} : Bool}, h: Wr.Holds(v, 0, Ls.At(i), x, y)) -> Wr.Holds(u, 0, Ls.At(i), x, y):
  match h:
    case (a, c):
      (reg.word(two, v, u, Ls.At(i), p, x, e, s, K.le.trans(1n+p, 2n+p, 128n, K.le.succ(1n+p, 1n+p, K.le.refl(1n+p)), hp), n1, a), reg.word(two, v, u, U32.add(Ls.At(i), 1), 1n+p, y, e2, s, hp, n2, c))

def has(+n: Lr.Nums, +w: Nt.Wd, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +p: Nat, +e: {Ls.At(i) == Gr.U(p) : U32}, +e2: {U32.add(Ls.At(i), 1) == Gr.U(1n+p) : U32}, +s: Sim(two, v, u), +hp: Gc.Le(2n+p, 128n), +n1: {Is.loose(Sl.Slice.links(two), p) == False{} : Bool}, +n2: {Is.loose(Sl.Slice.links(two), 1n+p) == False{} : Bool}, h: Ls.Has(n, w, v, 0, i)) -> Ls.Has(n, w, u, 0, i):
  match h:
    case (+lo, (+hi, (z, a))):
      (lo, (hi, (z, holds(two, v, u, i, p, lo, hi, e, e2, s, hp, n1, n2, a))))

def adr(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +p: Nat, +a: Nat, +e: {Ls.At(i) == Gr.U(p) : U32}, +e2: {U32.add(Ls.At(i), 1) == Gr.U(1n+p) : U32}, +s: Sim(two, v, u), +hp: Gc.Le(2n+p, 128n), +n1: {Is.loose(Sl.Slice.links(two), p) == False{} : Bool}, +n2: {Is.loose(Sl.Slice.links(two), 1n+p) == False{} : Bool}, h: Cc.Adr(v, i, a)) -> Cc.Adr(u, i, a):
  holds(two, v, u, i, p, Cd.Low8(a), 0, e, e2, s, hp, n1, n2, h)

def regs(+n: Lr.Nums, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +w: Nt.Wd, +s: Sim(two, v, u), h: Cc.Idle(n, v, start, lim, base, old, end, w)) -> Cc.Idle(n, u, start, lim, base, old, end, w):
  match h:
    case ((a1, (a2, (a3, (a4, a5)))), (h1, (h2, (r1, (r2, (r3, r5)))))):
      ((adr(two, v, u, 20n, 40n, start, {==}, {==}, s, {==}, {==}, {==}, a1), (adr(two, v, u, 25n, 50n, lim, {==}, {==}, s, {==}, {==}, {==}, a2), (adr(two, v, u, 27n, 54n, base, {==}, {==}, s, {==}, {==}, {==}, a3), (adr(two, v, u, 21n, 42n, old, {==}, {==}, s, {==}, {==}, {==}, a4), adr(two, v, u, 14n, 28n, end, {==}, {==}, s, {==}, {==}, {==}, a5))))),
        (has(n, w, two, v, u, 15n, 30n, {==}, {==}, s, {==}, {==}, {==}, h1), (has(n, Nt.Wd.num{0n}, two, v, u, 22n, 44n, {==}, {==}, s, {==}, {==}, {==}, h2),
          (control(two, v, u, 17n, 0, s, {==}, {==}, r1), (control(two, v, u, 19n, 0, s, {==}, {==}, r2), (control(two, v, u, 21n, 0, s, {==}, {==}, r3), control(two, v, u, 25n, 0, s, {==}, {==}, r5)))))))

def idle(+n: Lr.Nums, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, x: S.Space, +s: Sim(two, v, u), h: N.Space.idle(n, v, x)) -> N.Space.idle(n, u, x):
  match x h:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{_, _, _, _, _, _, +end, +next}, _} h:
      regs(n, two, v, u, start, lim, base, old, end, next, s, h)

def blank.low(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Sim(two, v, u), h: K.P2(Cc.Read(v, 17, 0), K.P2(Cc.Read(v, 19, 0), K.P2(Cc.Read(v, 21, 0), K.P2(Cc.Read(v, 23, 0), K.P2(Cc.Read(v, 25, 0), Cc.Read(v, 27, 0))))))) -> K.P2(Cc.Read(u, 17, 0), K.P2(Cc.Read(u, 19, 0), K.P2(Cc.Read(u, 21, 0), K.P2(Cc.Read(u, 23, 0), K.P2(Cc.Read(u, 25, 0), Cc.Read(u, 27, 0)))))):
  match h:
    case (a1, (a2, (a3, (a4, (a5, a6))))):
      (control(two, v, u, 17n, 0, m, {==}, {==}, a1), (control(two, v, u, 19n, 0, m, {==}, {==}, a2), (control(two, v, u, 21n, 0, m, {==}, {==}, a3), (control(two, v, u, 23n, 0, m, {==}, {==}, a4), (control(two, v, u, 25n, 0, m, {==}, {==}, a5), control(two, v, u, 27n, 0, m, {==}, {==}, a6))))))

def blank.high(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Sim(two, v, u), h: K.P2(Cc.Read(v, 29, 0), K.P2(Cc.Read(v, 41, 0), K.P2(Cc.Read(v, 43, 0), K.P2(Cc.Read(v, 51, 0), Cc.Read(v, 55, 0)))))) -> K.P2(Cc.Read(u, 29, 0), K.P2(Cc.Read(u, 41, 0), K.P2(Cc.Read(u, 43, 0), K.P2(Cc.Read(u, 51, 0), Cc.Read(u, 55, 0))))):
  match h:
    case (a1, (a2, (a3, (a4, a5)))):
      (control(two, v, u, 29n, 0, m, {==}, {==}, a1), (control(two, v, u, 41n, 0, m, {==}, {==}, a2), (control(two, v, u, 43n, 0, m, {==}, {==}, a3), (control(two, v, u, 51n, 0, m, {==}, {==}, a4), control(two, v, u, 55n, 0, m, {==}, {==}, a5)))))

def blank(+k: Lr.Nums, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +w: Nt.Wd, +m: Sim(two, v, u), h: Fc.Blank(k, v, w)) -> Fc.Blank(k, u, w):
  match h:
    case (h1, (h2, (h3, h4))):
      (has(k, w, two, v, u, 15n, 30n, {==}, {==}, m, {==}, {==}, {==}, h1), (has(k, Nt.Wd.num{0n}, two, v, u, 22n, 44n, {==}, {==}, m, {==}, {==}, {==}, h2), (blank.low(two, v, u, m, h3), blank.high(two, v, u, m, h4))))

def rests(+k: Lr.Nums, ks: S.Cells, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +x: S.Space, +m: Sim(two, v, u), h: N.Room.rests(k, ks, v, x)) -> N.Room.rests(k, ks, u, x):
  match ks h:
    case S.Cells{_, _, _, _} Tuple{a, Tuple{c, Tuple{+p, Tuple{+q, Tuple{d, e}}}}}:
      +i = memory(two, v, u, m)
      (idle(k, two, v, u, x, m, a), (c, (p, (q, (T.has.memory(k, Nt.Wd.num{p}, v, u, Nat.sub(S.Space.watch(x, 0n), 1n), i, d), T.has.memory(k, Nt.Wd.num{q}, v, u, S.Space.watch(x, 958n), i, e))))))

def full(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Sim(two, v, u), h: N.Full.right(two, v)) -> N.Full.right(two, u):
  match h:
    case Inl{a}:
      Inl{link(two, v, u, 87n, 0, m, {==}, {==}, a)}
    case Inr{a}:
      Inr{link(two, v, u, 87n, 1, m, {==}, {==}, a)}

# the room of the lane 1 + i is as that of a lane without work
def Room(+g: N.Prog, +i: Nat, +ks: S.Cells, +v: Mm.Buffers) -> Data:
  Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(ks), 1n+i) == Some{s} : Maybe<&2, S.Space>}, N.Room.rests(N.Prog.nums(g), ks, v, s)))

def room.of(+g: N.Prog, +i: Nat, +ks: S.Cells, +v: Mm.Buffers, +x: S.Space, +a: {S.Spaces.of(N.Cells.lanes(ks), 1n+i) == Some{x} : Maybe<&2, S.Space>}, h: Room(g, i, ks, v)) -> N.Room.rests(N.Prog.nums(g), ks, v, x):
  match h:
    case Tuple{+y, Tuple{+b, r}}:
      +e = {K.some.inj(S.Space, y, x, Equal.trans(Maybe<&2, S.Space>, Some{y}, S.Spaces.of(N.Cells.lanes(ks), 1n+i), Some{x}, Equal.sym(Maybe<&2, S.Space>, S.Spaces.of(N.Cells.lanes(ks), 1n+i), Some{y}, b), a)) : {y == x : S.Space}}
      %e : N.Room.rests(N.Prog.nums(g), ks, v, _)
      r

def piece.room(+g: N.Prog, +i: Nat, +ks: S.Cells, +v: Mm.Buffers, +busy: Bool, +x: S.Space, +a: {S.Spaces.of(N.Cells.lanes(ks), 1n+i) == Some{x} : Maybe<&2, S.Space>}, r: Gc.Alt({busy == False{} : Bool}, Room(g, i, ks, v)), h: Gc.Alt(S.Yes(busy), N.Room.rests(N.Prog.nums(g), ks, v, x))) -> N.Room.rests(N.Prog.nums(g), ks, v, x):
  match r h:
    case _ Inr{b}:
      b
    case Inl{+no} Inl{b}:
      K.ff(N.Room.rests(N.Prog.nums(g), ks, v, x), (%no : {_ == True{} : Bool}; b))
    case Inr{c} Inl{b}:
      room.of(g, i, ks, v, x, a, c)

# LEMMA
def piece(+g: N.Prog, +e: U32, +i: Nat, ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, +busy: Bool, +m: Sim(N.Prog.two(g), v, u), r: Gc.Alt({busy == False{} : Bool}, Room(g, i, ks, v)), h: N.Piece.now(g, e, i, ks, bs, v, p, k, c, busy)) -> N.Piece.now(g, e, i, ks, cs, u, p, k, c, False{}):
  match ks r h:
    case S.Cells{+s1, +s2, +s3, +s4} r Inl{Tuple{Tuple{a, l}, Tuple{+x, Tuple{+a1, Tuple{a2, Tuple{Tuple{a4, o4}, a3}}}}}}:
      Inl{((link(N.Prog.two(g), v, u, 86n, U32.inc(e), m, {==}, {==}, a), l), (x, (a1, (a2, ((control(N.Prog.two(g), v, u, 42n, S.Bytes(N.Space.old(x)), m, {==}, {==}, a4), o4), Inr{rests(N.Prog.nums(g), S.Cells{s1, s2, s3, s4}, N.Prog.two(g), v, u, x, m, piece.room(g, i, S.Cells{s1, s2, s3, s4}, v, busy, x, a1, r, a3))})))))}
    case S.Cells{_, _, _, _} r Inr{Tuple{a, a1}}:
      Inr{(made(N.Prog.two(g), v, u, e, m, a), a1)}
