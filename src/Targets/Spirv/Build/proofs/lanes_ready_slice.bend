# The slice of a lane, when only the word of its results is new
# =============================================================
#
# A lane that decides hears which results are there (Heard of ../../Machine/group.bend), and its save writes them: the link At.ready. When nothing else changed, each clause of the state on this slice holds as before, but the one that
# speaks of the results (N.Ready.of). So for a lane that waits on, for one that has no work, and for one that goes on. This is the text of ./lanes_still_lane.bend and ./lanes_still_task.bend for this one word.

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

# The words
# ---------

# 22: no clause of the state speaks of this word
def Is.link(+q: Nat) -> Bool:
  Nat.is_eq(q, 103n) || Nat.is_eq(q, 22n)

def Is.loose(+links: Nat, +p: Nat) -> Bool:
  Is.link(Nat.sub(p, links))

def One.sim(+links: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat) -> Data:
  Gc.Alt(S.Yes(Is.loose(links, p)), Q.Same.at(u, v, p))

def Words(n: Nat, +links: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(One.sim(links, v, u, p), Words(p, links, v, u))

# v, u: before and after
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
  %Equal.sym(Nat, Nat.sub(Nat.add(z, q), z), q, K.sub.add(z, q)) : {Is.link(_) == False{} : Bool}
  nl

# A link stays
def link(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +x: U32, +s: Sim(two, v, u), +hq: Gc.Le(1n+q, 128n), +nl: {Is.link(q) == False{} : Bool}, h: S.Link.is(v, two, Gr.U(q), x)) -> S.Link.is(u, two, Gr.U(q), x):
  +z = Sl.Slice.links(two)
  %Gr.nat(z, q) : {Me.Read(u, 0, _) == Some{x} : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(Nat.add(z, q))), Me.Read(v, 0, Gr.U(Nat.add(z, q))), Some{x}, same(two, v, u, Nat.add(z, q), K.le.lt(Nat.add(z, q), Sl.Slice.size(two), Sl.link.word(two, q, hq)), link.loose(two, q, nl), s),
    (%Equal.sym(U32, Gr.U(Nat.add(z, q)), U32.add(Gr.U(z), Gr.U(q)), Gr.nat(z, q)) : {Me.Read(v, 0, _) == Some{x} : Maybe<&2, U32>}; h))

# a word of the machine stays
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

def low.of(+two: Nat, +p: Nat, +h: Gc.Le(1n+p, 64n)) -> {Is.loose(Sl.Slice.links(two), p) == False{} : Bool}:
  +z = Sl.Slice.links(two)
  %Equal.sym(Nat, Nat.sub(p, z), 0n, L.low(p, z, K.le.trans(p, 1n+p, z, K.le.succ(p, p, K.le.refl(p)), K.le.trans(1n+p, 64n, z, h, {==})))) : {Is.link(_) == False{} : Bool}
  {==}

# the first n words, from the word 0 on
def firsts(n: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(two, v, u), +hn: Gc.Le(n, 64n)) -> S.Words.both(n, u, 0, 0n, v, 0, 0n):
  match n hn:
    case 0n _:
      Unit{}
    case 1n++p +hn:
      (same(two, v, u, p, Q.first.lt(two, p, K.le.trans(1n+p, 64n, 128n, hn, {==})), low.of(two, p, hn), s), firsts(p, two, v, u, s, K.le.trans(p, 1n+p, 64n, K.le.succ(p, p, K.le.refl(p)), hn)))

def status(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(two, v, u)) -> Q.Status(v, u, 0n):
  Inl{firsts(5n, two, v, u, s, {==})}

# an answer of the host stands where it was
def answer(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(two, v, u), +i: Maybe<&2, N.Far>, +l: Nat) -> T.Answer(i, l, two, v, u):
  +a = {same(two, v, u, 5n, {==}, low.of(two, 5n, {==}), s) : Q.Same.at(u, v, 5n)}
  +b = {same(two, v, u, 4n, {==}, low.of(two, 4n, {==}), s) : Q.Same.at(u, v, 4n)}
  +c = {same(two, v, u, 3n, {==}, low.of(two, 3n, {==}), s) : Q.Same.at(u, v, 3n)}
  (Inl{((Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, 5), Me.Read(v, 0, 5), a), (Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, 4), Me.Read(v, 0, 4), b), (Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, 3), Me.Read(v, 0, 3), c), Unit{}))), same(two, v, u, 0n, {==}, low.of(two, 0n, {==}), s))}, T.own.same(l, two, v, u, same(two, v, u, 0n, {==}, low.of(two, 0n, {==}), s)))

# The clauses on the slice
# ------------------------

def scan.none(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(two, v, u), h: N.Scan.none(v, two)) -> N.Scan.none(u, two):
  match h:
    case (x, y):
      (link(two, v, u, 96n, 0, s, {==}, {==}, x), link(two, v, u, 97n, 0, s, {==}, {==}, y))

def saved(c: S.Cpu, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(two, v, u), h: S.Cpu.saved(c, v)) -> S.Cpu.saved(c, u):
  match c h:
    case S.Cpu{+a, +f, +g, +p, +k} Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, x5}}}}:
      (control(two, v, u, 6n, a, s, {==}, {==}, x1), (control(two, v, u, 7n, f, s, {==}, {==}, x2), (control(two, v, u, 8n, g, s, {==}, {==}, x3), (control(two, v, u, 9n, p, s, {==}, {==}, x4), control(two, v, u, 10n, k, s, {==}, {==}, x5)))))

def stands(+c: S.Cpu, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(two, v, u), h: S.Cpu.stands(c, v)) -> S.Cpu.stands(c, u):
  match h:
    case Tuple{h1, h2}:
      (saved(c, two, v, u, s, h1), h2)

def own.at(o: Maybe<&2, S.Own>, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(two, v, u), h: S.Own.at(o, v, two)) -> S.Own.at(o, u, two):
  match o h:
    case None{} _:
      Unit{}
    case Some{S.Own{+id, _, _}} Tuple{x, Tuple{y, z}}:
      (link(two, v, u, 64n, S.Bytes(id), s, {==}, {==}, x), (link(two, v, u, 65n, 3, s, {==}, {==}, y), link(two, v, u, 102n, S.Bytes(id), s, {==}, {==}, z)))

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

def pair(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +k: Nat, +x: U32, +y: U32, +s: Sim(two, v, u), +hk: Gc.Le(2n+k, 16n), h: Gc.And(S.Link.is(v, two, Gr.U(Nat.add(64n, k)), x), S.Link.is(v, two, U32.inc(Gr.U(Nat.add(64n, k))), y))) ->
  Gc.And(S.Link.is(u, two, Gr.U(Nat.add(64n, k)), x), S.Link.is(u, two, U32.inc(Gr.U(Nat.add(64n, k))), y)):
  match h:
    case (a, c):
      (entry(two, v, u, k, x, s, L.entry.first(k, hk), a), entry(two, v, u, 1n+k, y, s, L.entry.second(k, hk), c))

def offers(es: L.Entries(), +k: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(two, v, u), +hk: Gc.Le(Nat.add(k, Nat.double(L.Len(es))), 16n), h: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, k)))) -> S.Offers.at(es, u, two, Gr.U(Nat.add(64n, k))):
  match es hk h:
    case Nil{} _ _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} +hk Tuple{x, more}:
      (pair(two, v, u, k, 0, 4, s, L.here(k, L.Len(rest), hk), x),
        L.offers.back(rest, u, two, k, offers(rest, 2n+k, two, v, u, s, (%Equal.sym(Nat, Nat.add(2n+k, Nat.double(L.Len(rest))), Nat.add(k, Nat.double(1n+L.Len(rest))), L.two.more(k, L.Len(rest))) : Gc.Le(_, 16n); hk), L.offers.next(rest, v, two, k, more))))
    case Con{S.Entry{+id, _, +p, _}, +rest} +hk Tuple{x, more}:
      (pair(two, v, u, k, S.Bytes(id), S.Phase.number(p), s, L.here(k, L.Len(rest), hk), x),
        L.offers.back(rest, u, two, k, offers(rest, 2n+k, two, v, u, s, (%Equal.sym(Nat, Nat.add(2n+k, Nat.double(L.Len(rest))), Nat.add(k, Nat.double(1n+L.Len(rest))), L.two.more(k, L.Len(rest))) : Gc.Le(_, 16n); hk), L.offers.next(rest, v, two, k, more))))

def offers.at(+es: L.Entries(), +o: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(two, v, u), +h8: Gc.Le(Nat.add(o, L.Len(es)), 8n), h: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(o))))) -> S.Offers.at(es, u, two, Gr.U(Nat.add(64n, Nat.double(o)))):
  offers(es, Nat.double(o), two, v, u, s, L.fit(o, L.Len(es), h8), h)

def waits(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +own: Maybe<&2, S.Own>, +es: L.Entries(), +id: Nat, +s: Sim(two, v, u), h: N.Waits.at(v, two, own, es, id)) -> N.Waits.at(u, two, own, es, id):
  match h:
    case ((+x, y), (z, (w, (p, q)))):
      +k = Nat.add(S.Own.count(own), L.Len(es))
      ((x, y), (own.at(own, two, v, u, s, z), (offers.at(es, S.Own.count(own), two, v, u, s, K.le.trans(k, 1n+k, 8n, K.le.succ(k, k, K.le.refl(k)), x), w),
        (entry(two, v, u, Nat.double(k), S.Bytes(id), s, L.entry.first(Nat.double(k), L.half.fit(k, x)), p), entry(two, v, u, 1n+Nat.double(k), 5, s, L.entry.second(Nat.double(k), L.half.fit(k, x)), q)))))

def entries.count(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +o: Nat, +es: L.Entries(), +s: Sim(two, v, u), h: N.Entries.count(v, two, o, es)) -> N.Entries.count(u, two, o, es):
  match h:
    case Tuple{+ds, Tuple{+os, Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, Tuple{x5, Tuple{+x, Tuple{x6, Inl{x7}}}}}}}}}}:
      (ds, (os, (x1, (x2, (x3, (x4, (link(two, v, u, 44n, Gr.U(Nat.add(o, L.Len(ds))), s, {==}, {==}, x5), (x, (link(two, v, u, 45n, x, s, {==}, {==}, x6), Inl{x7})))))))))
    case Tuple{+ds, Tuple{+os, Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, Tuple{x5, Tuple{+x, Tuple{x6, Inr{Tuple{x7, Tuple{+y, Tuple{x8, x9}}}}}}}}}}}}}:
      (ds, (os, (x1, (x2, (x3, (x4, (link(two, v, u, 44n, Gr.U(Nat.add(o, L.Len(ds))), s, {==}, {==}, x5), (x, (link(two, v, u, 45n, x, s, {==}, {==}, x6), Inr{(x7, (y, (link(two, v, u, 20n, y, s, {==}, {==}, x8), x9)))})))))))))

def join.now(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +c: Ss.Call, +own: Bool, +xs: List<&2, S.Frames()>, +s: Sim(two, v, u), h: N.Join.now(v, two, c, own, xs)) -> N.Join.now(u, two, c, own, xs):
  match h:
    case Inl{Tuple{x, Tuple{Tuple{+z, Tuple{z1, Tuple{z2, z3}}}, y}}}:
      Inl{(link(two, v, u, 21n, 1, s, {==}, {==}, x), ((z, (link(two, v, u, 20n, z, s, {==}, {==}, z1), (link(two, v, u, 44n, z, s, {==}, {==}, z2), z3))), y))}
    case Inr{Tuple{x, y}}:
      Inr{(link(two, v, u, 21n, 0, s, {==}, {==}, x), y)}

def given(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +es: List<&2, S.Entry>, +s: Sim(two, v, u), h: N.Join.given(v, two, es)) -> N.Join.given(u, two, es):
  match h:
    case Inl{x}:
      Inl{link(two, v, u, 21n, 0, s, {==}, {==}, x)}
    case Inr{y}:
      Inr{y}

def task.words(+own: Maybe<&2, S.Own>, +c: Ss.Call, +w: Nt.Wd, +es: L.Entries(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, cs: S.Cells, +p: S.Space, +s: Sim(two, v, u), h: N.Task.words(own, c, w, es, xs, ys, v, two, cs, p)) -> N.Task.words(own, c, w, es, xs, ys, u, two, cs, p):
  match cs h:
    case S.Cells{+m, +shown, _, _} Tuple{+x1, Tuple{x2, Tuple{x3, Tuple{x4, Tuple{Tuple{x5, y5}, x6}}}}}:
      (entries.count(two, v, u, S.Own.count(own), es, s, x1), (link(two, v, u, 20n, Gr.U(Nat.add(N.Task.count(own, es, xs), List.length(&2, N.Half, ys))), s, {==}, {==}, x2), (own.at(own, two, v, u, s, x3),
        (offers.at(es, S.Own.count(own), two, v, u, s, L.entries.count.eight(v, two, S.Own.count(own), es, x1), x4),
          ((join.now(two, v, u, c, S.Call.is_own(own, c), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(xs))), s, x5), given(two, v, u, es, s, y5)), x6)))))

def place(own: Maybe<&2, S.Own>, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(two, v, u), h: N.Own.place(own, v, two)) -> N.Own.place(own, u, two):
  match own h:
    case None{} h:
      link(two, v, u, 119n, 0, s, {==}, {==}, h)
    case Some{_} h:
      link(two, v, u, 104n, 0, s, {==}, {==}, h)

def made(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: U32, +s: Sim(two, v, u), h: N.Made.before(v, two, e)) -> N.Made.before(u, two, e):
  match h:
    case (+x, (a, c)):
      (x, (link(two, v, u, 86n, x, s, {==}, {==}, a), c))

def low.word(+links: Nat, +p: Nat, +h: Gc.Le(Nat.add(16n, p), links)) -> {Is.loose(links, Nat.add(16n, p)) == False{} : Bool}:
  %Equal.sym(Nat, Nat.sub(Nat.add(16n, p), links), 0n, L.low(Nat.add(16n, p), links, h)) : {Is.link(_) == False{} : Bool}
  {==}

def machine(n: Nat, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(two, v, u), +hn: Gc.Le(Nat.add(16n, n), Sl.Slice.links(two)), h: S.Words.both(n, t, 0, 16n, v, 0, 16n)) -> S.Words.both(n, t, 0, 16n, u, 0, 16n):
  match n hn h:
    case 0n _ _:
      Unit{}
    case 1n++p +hn Tuple{x, more}:
      +i = {Nat.add(16n, p) : Nat}
      +hi = {K.le.trans(1n+i, Nat.add(16n, 1n+p), Sl.Slice.links(two), K.le.refl(1n+i), hn) : Gc.Le(1n+i, Sl.Slice.links(two))}
      +li = {K.le.trans(i, 1n+i, Sl.Slice.links(two), K.le.succ(i, i, K.le.refl(i)), hi) : Gc.Le(i, Sl.Slice.links(two))}
      (Equal.trans(Maybe<&2, U32>, Me.Read(t, 0, Gr.U(i)), Me.Read(v, 0, Gr.U(i)), Me.Read(u, 0, Gr.U(i)), x, Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(i)), Me.Read(v, 0, Gr.U(i)),
          same(two, v, u, i, K.le.lt(i, Sl.Slice.size(two), K.le.trans(1n+i, Sl.Slice.links(two), Sl.Slice.size(two), hi, L.after(two))), low.word(Sl.Slice.links(two), p, li), s))),
        machine(p, two, t, v, u, s, li, more))

def bulk(+two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +s: Sim(two, v, u), +hq: Gc.Le(1n+q, 128n), +nl: {Is.link(q) == False{} : Bool}, h: Q.Same.at(t, v, Nat.add(Sl.Slice.links(two), q))) -> Q.Same.at(t, u, Nat.add(Sl.Slice.links(two), q)):
  +i = Nat.add(Sl.Slice.links(two), q)
  Equal.trans(Maybe<&2, U32>, Me.Read(t, 0, Gr.U(i)), Me.Read(v, 0, Gr.U(i)), Me.Read(u, 0, Gr.U(i)), h, Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(i)), Me.Read(v, 0, Gr.U(i)),
    same(two, v, u, i, K.le.lt(i, Sl.Slice.size(two), Sl.link.word(two, q, hq)), link.loose(two, q, nl), s)))

def bulk.at(+two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +s: Sim(two, v, u), +hq: Gc.Le(1n+Nat.add(96n, p), 128n), +nl: {Is.link(Nat.add(96n, p)) == False{} : Bool}, h: Q.Same.at(t, v, Nat.add(Nat.add(Sl.Slice.links(two), 96n), p))) -> Q.Same.at(t, u, Nat.add(Nat.add(Sl.Slice.links(two), 96n), p)):
  +e = K.add.assoc(Sl.Slice.links(two), 96n, p)
  %Equal.sym(Nat, Nat.add(Nat.add(Sl.Slice.links(two), 96n), p), Nat.add(Sl.Slice.links(two), Nat.add(96n, p)), e) : Q.Same.at(t, u, _)
  bulk(two, t, v, u, Nat.add(96n, p), s, hq, nl, (%e : Q.Same.at(t, v, _); h))

def scan.same(+two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(two, v, u), h: N.Scan.same(t, v, two)) -> N.Scan.same(t, u, two):
  match h:
    case (x3, (x2, (x1, (x0, _)))):
      (bulk.at(two, t, v, u, 3n, s, {==}, {==}, x3), (bulk.at(two, t, v, u, 2n, s, {==}, {==}, x2), (bulk.at(two, t, v, u, 1n, s, {==}, {==}, x1), (bulk.at(two, t, v, u, 0n, s, {==}, {==}, x0), Unit{}))))

def view.same(+l: Nat, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(two, v, u), h: S.View.same(l, t, v, two)) -> S.View.same(l, t, u, two):
  L.view.shared(l, two, t, v, u, shared(two, v, u, s), y => machine(Nat.sub(Sl.Slice.links(two), 16n), two, t, v, u, s, L.rest(two), y), h)

def loads.same(+m: List<&2, Nt.Wd>, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(two, v, u), h: N.Loads.same(m, t, v, two)) -> N.Loads.same(m, t, u, two):
  L.loads.of(m, two, t, v, u, shared(two, v, u, s), y => machine(Nat.sub(Sl.Slice.links(two), 16n), two, t, v, u, s, L.rest(two), y), h)

def mode(l: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(two, v, u)) -> Se.Mode.goes(l, v, u, two):
  match l:
    case 0n:
      +m => h => link(two, v, u, 49n, m, s, {==}, {==}, h)
    case 1n+_:
      Unit{}

def held(+l: Nat, +y: Rt.Layout, +ks: List<&2, Gc.Spot>, +cs: S.Cells, +p: S.Space, +m: List<&2, Nt.Wd>, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(two, v, u), h: Se.Lane.held(l, y, ks, cs, p, m, t, v, two)) -> Se.Lane.held(l, y, ks, cs, p, m, t, u, two):
  L.held.of(l, y, ks, cs, p, m, two, t, v, u, shared(two, v, u, s), w => machine(Nat.sub(Sl.Slice.links(two), 16n), two, t, v, u, s, L.rest(two), w), mode(l, two, v, u, s), h)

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

def space.regs(+n: Lr.Nums, p: S.Space, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(two, v, u), h: N.Space.regs(n, v, p)) -> N.Space.regs(n, u, p):
  match p h:
    case S.Space{+start, _, +base, _, _, _} Tuple{a, c}:
      (has(n, Nt.Wd.adr{start}, two, v, u, 20n, 40n, {==}, {==}, s, {==}, {==}, {==}, a), has(n, Nt.Wd.adr{base}, two, v, u, 27n, 54n, {==}, {==}, s, {==}, {==}, {==}, c))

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

def goes.in(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +s: S.Space, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: List<&2, Gc.Spot>, +j: Nat, +hs: N.Halfs(), +k: Nt.Wd, +last: Bool, +v: Mm.Buffers, +d: Mm.Buffers, +q: Sim(two, v, d), an: Gc.Alt(T.Reads(v, d), {last == False{} : Bool}), ow: T.Own(l, two, v, d), h: T.Goes(bs, n, y, top, two, ms, l, own, c, es, cs, s, x, z, u, w, m, ks, j, hs, k, last, v)) -> T.Goes(bs, n, y, top, two, ms, l, own, c, es, cs, s, x, z, u, w, m, ks, j, hs, k, last, d):
  match h:
    case (a1, (a2, ((a3, ((a4, a5), a6)), (+xs, (+ys, (+t, (a7, (a8, (a9, ((b1, b2), b3)))))))))):
      (a1, (a2, ((stands(z, two, v, d, q, a3), ((T.status(l, two, w, v, d, status(two, v, d, q), ow, +x => a => link(two, v, d, 123n, x, q, {==}, {==}, a), a4), T.unread(last, w, v, d, an, a5)), a6)), (xs, (ys, (t, (a7, (a8, (a9, ((held(l, y, ks, cs, s, m, two, t, v, d, q, b1), scan.same(two, t, v, d, q, b2)),
        task.words(own, c, k, es, xs, ys, two, v, d, Se.Cells.seen(cs, m, ks), s, q, b3)))))))))))

def mode.not(+two: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +q: Sim(two, v, d), h: Hp.Ex(U32, m => Gc.And(S.Link.is(v, two, G.At.mode(), m), {Se.Cap.of(m) == 24n : Nat}))) -> Hp.Ex(U32, m => Gc.And(S.Link.is(d, two, G.At.mode(), m), {Se.Cap.of(m) == 24n : Nat})):
  match h:
    case (+m, (a, e)):
      (m, (link(two, v, d, 49n, m, q, {==}, {==}, a), e))

# nothing is asked and nothing is wished
def silent(+two: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +q: Sim(two, v, d), h: N.Silent(v, two)) -> N.Silent(d, two):
  match h:
    case ((+m, (a, e)), (s, k)):
      ((m, (link(two, v, d, 49n, m, q, {==}, {==}, a), e)), (link(two, v, d, 89n, 0, q, {==}, {==}, s), link(two, v, d, 123n, 0, q, {==}, {==}, k)))

def silent.lane(l: Nat, +two: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +q: Sim(two, v, d), h: N.Silent.lane(l, v, two)) -> N.Silent.lane(l, d, two):
  match l h:
    case 0n h:
      silent(two, v, d, q, h)
    case 1n+_ _:
      Unit{}

def comes.in(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +s: S.Space, +x: S.Cpu, +u: Mm.Buffers, +j: Nat, +k: Nt.Wd, +v: Mm.Buffers, +d: Mm.Buffers, +q: Sim(two, v, d), h: T.Comes(bs, n, y, top, two, ms, l, own, c, es, cs, s, x, u, j, k, v)) -> T.Comes(bs, n, y, top, two, ms, l, own, c, es, cs, s, x, u, j, k, d):
  match h:
    case ((a1, (a2, (a3, (a4, (a5, (a9, aa)))))), (a6, (a7, a8))):
      ((stands(x, two, v, d, q, a1), (loads.same(S.Cells.mem(cs), two, u, v, d, q, a2), (scan.same(two, u, v, d, q, a3), (a4, (mode.not(two, v, d, q, a5), (silent(two, v, d, q, a9), link(two, v, d, 104n, 0, q, {==}, {==}, aa))))))), (a6, (a7, task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, two, v, d, cs, s, q, a8))))

def gathers.in(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +s: S.Space, +x0: S.Cpu, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: List<&2, Gc.Spot>, +j: Nat, +k: Nt.Wd, +last: Bool, +v: Mm.Buffers, +d: Mm.Buffers, +q: Sim(two, v, d), an: Gc.Alt(T.Reads(v, d), {last == False{} : Bool}), ow: T.Own(0n, two, v, d), h: T.Gathers(bs, n, y, top, two, ms, l, own, c, es, cs, s, x0, x, z, u, w, m, ks, j, k, last, v)) -> T.Gathers(bs, n, y, top, two, ms, l, own, c, es, cs, s, x0, x, z, u, w, m, ks, j, k, last, d):
  match h:
    case (a1, (a2, ((a3, (a4, a5)), (+xs, (a7, ((b1, b2), b3)))))):
      (a1, (a2, ((stands(z, two, v, d, q, a3), (T.status(0n, two, w, v, d, status(two, v, d, q), ow, +x => a => link(two, v, d, 123n, x, q, {==}, {==}, a), a4), T.unread(last, w, v, d, an, a5))), (xs, (a7, ((held(0n, y, ks, cs, s, m, two, w, v, d, q, b1), scan.same(two, w, v, d, q, b2)),
        task.words(None{}, c, k, es, xs, Nil{}, two, v, d, Se.Cells.seen(cs, m, ks), s, q, b3)))))))

def arrays(+two: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +q: Sim(two, v, d), h: {Me.Read(v, 2, 0) == Some{0} : Maybe<&2, U32>}) -> {Me.Read(d, 2, 0) == Some{0} : Maybe<&2, U32>}:
  T.arrays.of(v, d, shared(two, v, d, q), h)

def gathers.mode(+two: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +q: Sim(two, v, d), h: N.Gathers.mode(v, two)) -> N.Gathers.mode(d, two):
  match h:
    case (a, (e, (+x, (c, n)))):
      (link(two, v, d, 49n, G.Mode.none(), q, {==}, {==}, a), (arrays(two, v, d, q, e), (x, (link(two, v, d, 55n, x, q, {==}, {==}, c), n))))

def goes(g: N.Prog, +i: Maybe<&2, N.Far>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(N.Prog.two(g), v, u), an: T.Answer(i, l, N.Prog.two(g), v, u), h: N.Lane.goes.far(i, g, l, own, c, es, cs, p, v)) -> N.Lane.goes.far(i, g, l, own, c, es, cs, p, u):
  match g s an h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +s Tuple{an, +ow} Tuple{+x, Tuple{+z, Tuple{+o, Tuple{+w, Tuple{+m, Tuple{+ns, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, Tuple{+ag, a}}}}}}}}}}}:
      (x, (z, (o, (w, (m, (ns, (j, (hs, (k, (last, (ag, T.asked.done(i, l, N.Far.on{ag, j, last}, T.Reads(v, u), Gc.And(N.Roomed(ag, N.Prog{bs, n, y, top, two, ms}, c, p), T.Goes(bs, n, y, top, two, ms, l, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, v)), Gc.And(N.Roomed(ag, N.Prog{bs, n, y, top, two, ms}, c, p), T.Goes(bs, n, y, top, two, ms, l, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, u)), an, d => t => N.Roomed.and(N.Roomed(ag, N.Prog{bs, n, y, top, two, ms}, c, p), T.Goes(bs, n, y, top, two, ms, l, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, v), T.Goes(bs, n, y, top, two, ms, l, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, u), a9 => goes.in(bs, n, y, top, two, ms, l, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, v, u, s, d, ow, a9), t), a))))))))))))

def comes(g: N.Prog, +i: Maybe<&2, N.Far>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(N.Prog.two(g), v, u), h: N.Lane.comes.far(i, g, l, own, c, es, cs, p, v)) -> N.Lane.comes.far(i, g, l, own, c, es, cs, p, u):
  match g s h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +s Tuple{a0, Tuple{+x, Tuple{+o, Tuple{+j, Tuple{+k, a}}}}}:
      (a0, (x, (o, (j, (k, T.asked(i, l, N.Far.to{j}, T.Comes(bs, n, y, top, two, ms, l, own, c, es, cs, p, x, o, j, k, v), T.Comes(bs, n, y, top, two, ms, l, own, c, es, cs, p, x, o, j, k, u), t => comes.in(bs, n, y, top, two, ms, l, own, c, es, cs, p, x, o, j, k, v, u, s, t), a))))))

def gathers(g: N.Prog, +i: Maybe<&2, N.Far>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(N.Prog.two(g), v, u), an: T.Answer(i, l, N.Prog.two(g), v, u), h: N.Lane.gathers.far(i, g, l, own, c, es, cs, p, v)) -> N.Lane.gathers.far(i, g, l, own, c, es, cs, p, u):
  match g s an h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +s Tuple{an, +ow} Tuple{Tuple{+a0, a8}, Tuple{d0, Tuple{+x0, Tuple{+x, Tuple{+z, Tuple{+o, Tuple{+w, Tuple{+m, Tuple{+ns, Tuple{+j, Tuple{+k, Tuple{+last, a}}}}}}}}}}}}:
      ((a0, a8), (gathers.mode(two, v, u, s, d0), (x0, (x, (z, (o, (w, (m, (ns, (j, (k, (last, T.asked.done(i, l, N.Far.gathers{j, last}, T.Reads(v, u), T.Gathers(bs, n, y, top, two, ms, l, own, c, es, cs, p, x0, x, z, o, w, m, ns, j, k, last, v), T.Gathers(bs, n, y, top, two, ms, l, own, c, es, cs, p, x0, x, z, o, w, m, ns, j, k, last, u), an, d => t => gathers.in(bs, n, y, top, two, ms, l, own, c, es, cs, p, x0, x, z, o, w, m, ns, j, k, last, v, u, s, d, (%a0 : T.Own(_, two, v, u); ow), t), a)))))))))))))

def rests(+k: Lr.Nums, ks: S.Cells, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +x: S.Space, +m: Sim(two, v, u), h: N.Room.rests(k, ks, v, x)) -> N.Room.rests(k, ks, u, x):
  match ks h:
    case S.Cells{_, _, _, _} Tuple{a, Tuple{c, Tuple{+p, Tuple{+q, Tuple{d, e}}}}}:
      +i = memory(two, v, u, m)
      (idle(k, two, v, u, x, m, a), (c, (p, (q, (T.has.memory(k, Nt.Wd.num{p}, v, u, Nat.sub(S.Space.watch(x, 0n), 1n), i, d), T.has.memory(k, Nt.Wd.num{q}, v, u, S.Space.watch(x, 958n), i, e))))))

def own.silent(own: Maybe<&2, S.Own>, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(two, v, u), h: N.Own.silent(own, v, two)) -> N.Own.silent(own, u, two):
  match own:
    case None{}:
      Unit{}
    case Some{_}:
      link(two, v, u, 104n, 0, s, {==}, {==}, h)

def leaves(+g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: L.Entries(), +q: Nc.Beside, +fs: S.Frames(), +id: Nat, +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(N.Prog.two(g), v, u), h: N.Lane.leaves(g, l, own, es, q, fs, id, cs, p, v)) -> N.Lane.leaves(g, l, own, es, q, fs, id, cs, p, u):
  match h:
    case Tuple{+x, Tuple{+o, Tuple{+m, Tuple{+ns, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{Tuple{a5, Tuple{b1, b2}}, Tuple{a6, Tuple{Tuple{a7, Tuple{a8, a9}}, Tuple{c1, Tuple{c2, c3}}}}}}}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +k = Gr.U(Nat.add(S.Own.count(own), 1n+L.Len(es)))
      (x, (o, (m, (ns, (held(l, N.Prog.layout(g), ns, cs, p, m, two, o, v, u, s, a1), (scan.same(two, o, v, u, s, a2), (stands(x, two, v, u, s, a3), (a4, ((link(two, v, u, 17n, 4, s, {==}, {==}, a5), (silent.lane(l, two, v, u, s, b1), own.silent(own, two, v, u, s, b2))), (link(two, v, u, 21n, 1, s, {==}, {==}, a6),
        ((link(two, v, u, 20n, k, s, {==}, {==}, a7), (link(two, v, u, 44n, k, s, {==}, {==}, a8), link(two, v, u, 45n, k, s, {==}, {==}, a9))), (waits(two, v, u, own, es, id, s, c1), (space.regs(N.Prog.nums(g), p, two, v, u, s, c2), rests(N.Prog.nums(g), cs, two, v, u, p, s, c3))))))))))))))

# the words of the memory that a clause reads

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

def task.goes(+ix: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: Sa.Nats(), +ks: S.Cells, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +v: Mm.Buffers, +u: Mm.Buffers, +m: Sim(N.Prog.two(g), v, u), rd: N.Ready.of(u, N.Prog.two(g), own, es, said), h: Sa.At.goes(ix, g, e, said, ks, i, own, c, es, v)) -> Sa.At.goes(ix, g, e, said, ks, i, own, c, es, u):
  match h:
    case Tuple{a1, Tuple{Tuple{a2, Tuple{a3, a4}}, Tuple{+p, Tuple{a5, Inl{a6}}}}}:
      (link(N.Prog.two(g), v, u, 47n, e, m, {==}, {==}, a1), ((link(N.Prog.two(g), v, u, 17n, S.Doing(i, own), m, {==}, {==}, a2), (place(own, N.Prog.two(g), v, u, m, a3), rd)), (p, (a5, Inl{goes(g, ix, i, own, c, es, ks, p, v, u, m, answer(N.Prog.two(g), v, u, m, ix, i), a6)}))))
    case Tuple{a1, Tuple{Tuple{a2, Tuple{a3, a4}}, Tuple{+p, Tuple{a5, Inr{Inl{a6}}}}}}:
      (link(N.Prog.two(g), v, u, 47n, e, m, {==}, {==}, a1), ((link(N.Prog.two(g), v, u, 17n, S.Doing(i, own), m, {==}, {==}, a2), (place(own, N.Prog.two(g), v, u, m, a3), rd)), (p, (a5, Inr{Inl{comes(g, ix, i, own, c, es, ks, p, v, u, m, a6)}}))))
    case Tuple{a1, Tuple{Tuple{a2, Tuple{a3, a4}}, Tuple{+p, Tuple{a5, Inr{Inr{a6}}}}}}:
      (link(N.Prog.two(g), v, u, 47n, e, m, {==}, {==}, a1), ((link(N.Prog.two(g), v, u, 17n, S.Doing(i, own), m, {==}, {==}, a2), (place(own, N.Prog.two(g), v, u, m, a3), rd)), (p, (a5, Inr{Inr{gathers(g, ix, i, own, c, es, ks, p, v, u, m, answer(N.Prog.two(g), v, u, m, ix, i), a6)}}))))
