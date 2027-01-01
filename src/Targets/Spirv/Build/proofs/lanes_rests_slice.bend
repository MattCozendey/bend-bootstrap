# The slice of a lane without work, after its save
# ===============================================
#
# As ./lanes_ready_slice.bend, for a lane that has no work: its save can also write the words 7, 8 and 10 of the machine, which are the ones of a lane that never ran as long as the word 7 is 0, and the link 22. No clause on such a lane speaks of them. LEMMA wide: what
# holds there for one word holds here.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/slice.bend as Sc
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Code/impl.bend as Cd
import ./lanes_state.bend as S
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ./lanes_words.bend as Lw
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_still.bend as Q
import ./lanes_still_lane.bend as L
import ./lanes_still_state.bend as Sa
import ./lanes_still_task.bend as T
import ./lanes_ready_slice.bend as R


# the results, and the link 22: no clause of the state speaks of it, and Top cuts it to the entries
def Is.link(+q: Nat) -> Bool:
  Nat.is_eq(q, 103n) || Nat.is_eq(q, 22n)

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

def entry.word(k: Nat, h: {L.Is.entry(k) == True{} : Bool}) -> {Is.link(Nat.add(64n, k)) == False{} : Bool}:
  match k h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n _:
      {==}
    case 9n _:
      {==}
    case 10n _:
      {==}
    case 11n _:
      {==}
    case 12n _:
      {==}
    case 13n _:
      {==}
    case 14n _:
      {==}
    case 15n _:
      {==}
    case 16n _:
      {==}
    case 17n _:
      {==}
    case 18n+k h:
      K.lt.zero(({Is.link(Nat.add(64n, 18n+k)) == False{} : Bool}), k, h)

def entry(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +k: Nat, +x: U32, +s: Sim(two, v, u), +hk: {L.Is.entry(k) == True{} : Bool}, h: S.Link.is(v, two, Gr.U(Nat.add(64n, k)), x)) -> S.Link.is(u, two, Gr.U(Nat.add(64n, k)), x):
  link(two, v, u, Nat.add(64n, k), x, s, K.le.trans(1n+k, 18n, 64n, K.lt.le(k, 18n, hk), {==}), entry.word(k, hk), h)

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

def none(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Sim(two, v, u), h: N.Offers.none(two, v)) -> N.Offers.none(two, u):
  match h:
    case Tuple{+x, Tuple{+y, Tuple{a, Tuple{c, d}}}}:
      (x, (y, (link(two, v, u, 44n, x, m, {==}, {==}, a), (link(two, v, u, 45n, y, m, {==}, {==}, c), d))))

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

def helper(+k: Lr.Nums, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Sim(two, v, u), h: Fc.Helper(k, v)) -> Fc.Helper(k, u):
  (b, (k0, (k1, (k2, (k3, (k4, (k5, (k6, (k7, (k8, (k9, k10))))))))))) = h
  (blank(k, two, v, u, Nt.Wd.raw{Nil{}}, m, b), (control(two, v, u, 57n, 0, m, {==}, {==}, k0), (control(two, v, u, 64n, 0, m, {==}, {==}, k1), (control(two, v, u, 65n, 0, m, {==}, {==}, k2), (control(two, v, u, 32n, 0, m, {==}, {==}, k3), (control(two, v, u, 33n, 0, m, {==}, {==}, k4), (control(two, v, u, 34n, 0, m, {==}, {==}, k5), (control(two, v, u, 35n, 0, m, {==}, {==}, k6), (control(two, v, u, 36n, 0, m, {==}, {==}, k7), (control(two, v, u, 37n, 0, m, {==}, {==}, k8), (control(two, v, u, 38n, 0, m, {==}, {==}, k9), control(two, v, u, 39n, 0, m, {==}, {==}, k10))))))))))))

def rests(+k: Lr.Nums, ks: S.Cells, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +x: S.Space, +m: Sim(two, v, u), h: N.Room.rests(k, ks, v, x)) -> N.Room.rests(k, ks, u, x):
  match ks h:
    case S.Cells{_, _, _, _} Tuple{a, Tuple{c, Tuple{+p, Tuple{+q, Tuple{d, e}}}}}:
      +i = memory(two, v, u, m)
      (idle(k, two, v, u, x, m, a), (c, (p, (q, (T.has.memory(k, Nt.Wd.num{p}, v, u, Nat.sub(S.Space.watch(x, 0n), 1n), i, d), T.has.memory(k, Nt.Wd.num{q}, v, u, S.Space.watch(x, 958n), i, e))))))

def words.first(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +k: Nat, +x: U32, +m: Sim(two, v, u), +hk: Gc.Le(1n+k, 8n), h: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(k))), x)) -> S.Link.is(u, two, Gr.U(Nat.add(64n, Nat.double(k))), x):
  entry(two, v, u, Nat.double(k), x, m, L.entry.first(Nat.double(k), L.half.fit(k, hk)), h)

def words.second(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +k: Nat, +x: U32, +m: Sim(two, v, u), +hk: Gc.Le(1n+k, 8n), h: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(k))), x)) -> S.Link.is(u, two, Gr.U(Nat.add(65n, Nat.double(k))), x):
  entry(two, v, u, 1n+Nat.double(k), x, m, L.entry.second(Nat.double(k), L.half.fit(k, hk)), h)

def noted.one(+i: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +notes: List<&2, Gc.Spot>, +m: Sim(two, v, u), +hi: Gc.Le(1n+i, 8n), h: Gc.Alt(S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(i))), 0), Gc.Alt(S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(i))), 3), Hp.Ex(Nat, id => Gc.And(S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(i))), S.Bytes(id)), Gc.Spots.has(notes, id, S.Record.words())))))) ->
  Gc.Alt(S.Link.is(u, two, Gr.U(Nat.add(64n, Nat.double(i))), 0), Gc.Alt(S.Link.is(u, two, Gr.U(Nat.add(65n, Nat.double(i))), 3), Hp.Ex(Nat, id => Gc.And(S.Link.is(u, two, Gr.U(Nat.add(64n, Nat.double(i))), S.Bytes(id)), Gc.Spots.has(notes, id, S.Record.words()))))):
  match h:
    case Inl{a}:
      Inl{words.first(two, v, u, i, 0, m, hi, a)}
    case Inr{Inl{a}}:
      Inr{Inl{words.second(two, v, u, i, 3, m, hi, a)}}
    case Inr{Inr{Tuple{+id, Tuple{a, c}}}}:
      Inr{Inr{(id, (words.first(two, v, u, i, S.Bytes(id), m, hi, a), c))}}

def noted(k: Nat, +i: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +notes: List<&2, Gc.Spot>, +m: Sim(two, v, u), +hk: Gc.Le(Nat.add(k, i), 8n), h: N.Entries.noted(k, i, v, two, notes)) -> N.Entries.noted(k, i, u, two, notes):
  match k hk h:
    case 0n _ _:
      Unit{}
    case 1n++p +hk Tuple{a, more}:
      +hi = {K.le.trans(1n+i, 1n+Nat.add(p, i), 8n, K.le.right(p, i), hk) : Gc.Le(1n+i, 8n)}
      (noted.one(i, two, v, u, notes, m, hi, a), noted(p, 1n+i, two, v, u, notes, m, (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : Gc.Le(_, 8n); hk), more))

def free(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +owns: Sa.Nats(), +wants: Sa.Nats(), +said: Sa.Nats(), +e: L.Memory.same(bs, cs), +m: Sim(two, v, u), h: N.Lane.free(two, v, bs, notes, owns, wants, said)) -> N.Lane.free(two, u, cs, notes, owns, wants, said):
  match h:
    case Inl{Tuple{a, Tuple{c, d}}}:
      Inl{(link(two, v, u, 17n, 0, m, {==}, {==}, a), (link(two, v, u, 44n, 0, m, {==}, {==}, c), link(two, v, u, 45n, 0, m, {==}, {==}, d)))}
    case Inr{Tuple{a, Tuple{+no, Tuple{+id, Tuple{+k, Tuple{+a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, Tuple{Tuple{a7, a8}, Tuple{c1, Tuple{Tuple{c2, c3}, Tuple{Tuple{c4, c5}, c6}}}}}}}}}}}}}}}:
      Inr{(link(two, v, u, 17n, 4, m, {==}, {==}, a), (none(two, v, u, m, no), (id, (k, (a1, (link(two, v, u, 20n, Gr.U(1n+k), m, {==}, {==}, a2), (words.first(two, v, u, k, S.Bytes(id), m, a1, a3), (a4, (a5, (a6,
        ((L.note(bs, cs, id, 2, 0, e, a7), L.note(bs, cs, id, 3, 0, e, a8)), (c1, ((Sa.flag(bs, cs, id, 6, e, c2), Sa.flag(bs, cs, id, 7, e, c3)), ((link(two, v, u, 44n, Gr.U(1n+k), m, {==}, {==}, c4), words.second(two, v, u, k, 5, m, a1, c5)),
          noted(1n+k, 0n, two, v, u, notes, m, (%Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : Gc.Le(1n+_, 8n); a1), c6)))))))))))))))}

def piece(+g: N.Prog, +e: U32, +i: Nat, ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, +busy: Bool, +m: Sim(N.Prog.two(g), v, u), h: N.Piece.now(g, e, i, ks, bs, v, p, k, c, busy)) -> N.Piece.now(g, e, i, ks, cs, u, p, k, c, busy):
  match ks h:
    case S.Cells{+s1, +s2, +s3, +s4} Inl{Tuple{Tuple{a, l}, Tuple{+x, Tuple{a1, Tuple{a2, Tuple{Tuple{a4, o4}, Inl{a3}}}}}}}:
      Inl{((link(N.Prog.two(g), v, u, 86n, U32.inc(e), m, {==}, {==}, a), l), (x, (a1, (a2, ((control(N.Prog.two(g), v, u, 42n, S.Bytes(N.Space.old(x)), m, {==}, {==}, a4), o4), Inl{a3})))))}
    case S.Cells{+s1, +s2, +s3, +s4} Inl{Tuple{Tuple{a, l}, Tuple{+x, Tuple{a1, Tuple{a2, Tuple{Tuple{a4, o4}, Inr{a3}}}}}}}:
      Inl{((link(N.Prog.two(g), v, u, 86n, U32.inc(e), m, {==}, {==}, a), l), (x, (a1, (a2, ((control(N.Prog.two(g), v, u, 42n, S.Bytes(N.Space.old(x)), m, {==}, {==}, a4), o4), Inr{rests(N.Prog.nums(g), S.Cells{s1, s2, s3, s4}, N.Prog.two(g), v, u, x, m, a3)})))))}
    case S.Cells{_, _, _, _} Inr{Tuple{a, a1}}:
      Inr{(made(N.Prog.two(g), v, u, e, m, a), a1)}

def has.free(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +owns: Sa.Nats(), +wants: Sa.Nats(), +said: Sa.Nats(), -X: Data, +e: L.Memory.same(bs, cs), +m: Sim(two, v, u), h: Gc.Alt(X, N.Lane.free(two, v, bs, notes, owns, wants, said))) -> Gc.Alt(X, N.Lane.free(two, u, cs, notes, owns, wants, said)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{free(two, v, u, bs, cs, notes, owns, wants, said, e, m, a)}

def full(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Sim(two, v, u), h: N.Full.right(two, v)) -> N.Full.right(two, u):
  match h:
    case Inl{a}:
      Inl{link(two, v, u, 87n, 0, m, {==}, {==}, a)}
    case Inr{a}:
      Inr{link(two, v, u, 87n, 1, m, {==}, {==}, a)}

def or.yes(a: Bool, +b: Bool, h: S.Yes(a)) -> S.Yes(a || b):
  match a h:
    case True{} _:
      {==}
    case False{} h0:
      K.ff(S.Yes(b), h0)

def wide.words(n: Nat, +links: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: R.Words(n, links, v, u)) -> Words(n, links, v, u):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{Inl{a}, more}:
      (Inl{or.yes(Is.link(Nat.sub(p, links)), Is.cpu(p), a)}, wide.words(p, links, v, u, more))
    case 1n++p Tuple{Inr{a}, more}:
      (Inr{a}, wide.words(p, links, v, u, more))

# LEMMA
def wide(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: R.Sim(two, v, u)) -> Sim(two, v, u):
  match h:
    case Tuple{w, e}:
      (wide.words(Sl.Slice.size(two), Sl.Slice.links(two), v, u, w), e)
