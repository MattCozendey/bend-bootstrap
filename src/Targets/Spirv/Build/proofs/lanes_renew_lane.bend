# The clauses of the state that say something of one lane, when a lane without work begins an epoch
# =================================================================================================
#
# Each def here has the name of a clause of lanes_now.bend or lanes_state.bend, and says that it holds of u when it holds of v. See lanes_renew.bend for Sim and Near.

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
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Code/impl.bend as Cd
import ./lanes_state.bend as S
import ./lanes_clean_code.bend as Cc
import ./lanes_pieces.bend as P
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_renew.bend as Q

# The memory
# ----------

def Memory.same(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  {Mm.Buffers.at(u, 1) == Mm.Buffers.at(v, 1) : Maybe<&2, Mm.Buffer>}

def note(+v: Mm.Buffers, +u: Mm.Buffers, +a: Nat, +i: U32, +x: U32, +e: Memory.same(v, u), h: S.Note.is(v, a, i, x)) -> S.Note.is(u, a, i, x):
  Q.read(v, u, U32.add(Ls.At(a), i), Some{x}, e, h)

def quiet(+v: Mm.Buffers, +u: Mm.Buffers, +id: Nat, +i: U32, +e: Memory.same(v, u), h: N.Word.quiet(v, id, i)) -> N.Word.quiet(u, id, i):
  match h:
    case (+x, (a, b)):
      (x, (note(v, u, id, i, x, e, a), b))

def quiet.of(+v: Mm.Buffers, +u: Mm.Buffers, +id: Nat, +e: Memory.same(v, u), h: N.Record.quiet(v, id)) -> N.Record.quiet(u, id):
  match h:
    case (a, b):
      (quiet(v, u, id, 2, e, a), quiet(v, u, id, 3, e, b))

def quiets(ids: List<&2, Nat>, +vs: List<&2, Nat>, +v: Mm.Buffers, +u: Mm.Buffers, +e: Memory.same(v, u), h: N.Records.quiet(ids, vs, v)) -> N.Records.quiet(ids, vs, u):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, rest} Tuple{Tuple{Inl{a}, Tuple{b, c}}, more}:
      ((Inl{a}, (note(v, u, id, 9, 0, e, b), note(v, u, id, 10, 0, e, c))), quiets(rest, vs, v, u, e, more))
    case Con{+id, rest} Tuple{Tuple{Inr{a}, Tuple{b, c}}, more}:
      ((Inr{quiet.of(v, u, id, e, a)}, (note(v, u, id, 9, 0, e, b), note(v, u, id, 10, 0, e, c))), quiets(rest, vs, v, u, e, more))

def flags(ids: List<&2, Nat>, +ls: List<&2, Nat>, +v: Mm.Buffers, +u: Mm.Buffers, +e: Memory.same(v, u), h: N.Flags.now(ids, ls, v)) -> N.Flags.now(ids, ls, u):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, rest} Tuple{Inl{a}, more}:
      (Inl{a}, flags(rest, ls, v, u, e, more))
    case Con{+id, rest} Tuple{Inr{Tuple{a, b}}, more}:
      (Inr{(note(v, u, id, 6, 0, e, a), note(v, u, id, 7, 0, e, b))}, flags(rest, ls, v, u, e, more))

def left.offer(t: S.Entry, +v: Mm.Buffers, +u: Mm.Buffers, +a: Nat, +e: Memory.same(v, u), h: S.Left.offer(t, v, a)) -> S.Left.offer(t, u, a):
  match t h:
    case S.Entry{+id, _, +p, _} Tuple{x, y}:
      (note(v, u, a, 0, S.Bytes(id), e, x), note(v, u, a, 1, S.Phase.number(p), e, y))
    case S.Entry.closed{_, _} Tuple{x, y}:
      (note(v, u, a, 0, 0, e, x), note(v, u, a, 1, 4, e, y))

def left.offers(es: List<&2, S.Entry>, c: S.Cells, +v: Mm.Buffers, +u: Mm.Buffers, +a: Nat, +e: Memory.same(v, u), h: S.Left.offers(es, c, v, a)) -> S.Left.offers(es, c, u, a):
  match es c h:
    case Nil{} S.Cells{_, _, _, _} _:
      Unit{}
    case Con{+t, rest} S.Cells{+m, +shown, +notes, +ss} Tuple{x, Tuple{y, z}}:
      (x, (left.offer(t, v, u, 1n+a, e, y), left.offers(rest, S.Cells{m, shown, notes, ss}, v, u, 2n+a, e, z)))

def left.at(c: S.Cells, +v: Mm.Buffers, +u: Mm.Buffers, +b: U32, t: S.Task, +e: Memory.same(v, u), h: N.Left.at(c, v, b, t)) -> N.Left.at(c, u, b, t):
  match c t h:
    case S.Cells{+m, +shown, +notes, +ss} S.Task{Some{S.Own{+own, S.Offer{_, +ob}, +ofs}}, _, S.Point.waits{+id, _, +r, +fs}, +es} Tuple{+a, Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, Tuple{x5, Tuple{x6, Tuple{x7, Tuple{x8, Tuple{x9, x10}}}}}}}}}}:
      (a, (x1, (note(v, u, id, U32.add(6, b), 1, e, x2), (note(v, u, id, 8, S.Bytes(a), e, x3), (note(v, u, a, 0, Gr.U(1n+List.length(&2, S.Entry, es)), e, x4), (x5, (x6, (note(v, u, 3n+a, 0, S.Bytes(own), e, x7), (note(v, u, 3n+a, 1, 3, e, x8),
        (left.offers(es, S.Cells{m, shown, notes, ss}, v, u, 4n+a, e, x9), x10))))))))))
    case S.Cells{_, _, _, _} S.Task{None{}, _, _, _} h:
      h
    case S.Cells{_, _, _, _} S.Task{Some{S.Own{_, S.Offer{_, _}, _}}, _, S.Point.call{_}, _} h:
      h

# The words of the lane
# ---------------------

def scan.none(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(False{}, r, two, v, u), h: N.Scan.none(v, two)) -> N.Scan.none(u, two):
  match h:
    case (x, y):
      (Q.link.at(False{}, r, two, v, u, 96n, 0, s, {==}, {==}, x), Q.link.at(False{}, r, two, v, u, 97n, 0, s, {==}, {==}, y))

def saved(c: S.Cpu, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, two, v, u), h: S.Cpu.saved(c, v)) -> S.Cpu.saved(c, u):
  match c h:
    case S.Cpu{+a, +f, +g, +p, +k} Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, x5}}}}:
      (Q.control(b, r, two, v, u, 6n, a, s, {==}, {==}, x1), (Q.control(b, r, two, v, u, 7n, f, s, {==}, {==}, x2), (Q.control(b, r, two, v, u, 8n, g, s, {==}, {==}, x3), (Q.control(b, r, two, v, u, 9n, p, s, {==}, {==}, x4), Q.control(b, r, two, v, u, 10n, k, s, {==}, {==}, x5)))))

def stands(+c: S.Cpu, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, two, v, u), h: S.Cpu.stands(c, v)) -> S.Cpu.stands(c, u):
  match h:
    case Tuple{h1, h2}:
      (saved(c, b, r, two, v, u, s, h1), h2)

def own.at(o: Maybe<&2, S.Own>, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, two, v, u), h: S.Own.at(o, v, two)) -> S.Own.at(o, u, two):
  match o h:
    case None{} _:
      Unit{}
    case Some{S.Own{+id, _, _}} Tuple{x, Tuple{y, z}}:
      (Q.link(b, r, two, v, u, 64n, S.Bytes(id), s, {==}, {==}, x), (Q.link(b, r, two, v, u, 65n, 3, s, {==}, {==}, y), Q.link(b, r, two, v, u, 102n, S.Bytes(id), s, {==}, {==}, z)))

# the words from 64 to 79 stay: those of the entries
def Is.entry(k: Nat) -> Bool:
  Nat.is_lt(k, 16n)

def entry.word(+r: Bool, k: Nat, h: {Is.entry(k) == True{} : Bool}) -> {Q.Is.link(r, Nat.add(64n, k)) == False{} : Bool}:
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
    case 16n+k h:
      K.lt.zero(({Q.Is.link(r, Nat.add(64n, 16n+k)) == False{} : Bool}), k, h)

def entry(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +k: Nat, +x: U32, +s: Q.Sim(b, r, two, v, u), +hk: {Is.entry(k) == True{} : Bool}, h: S.Link.is(v, two, Gr.U(Nat.add(64n, k)), x)) -> S.Link.is(u, two, Gr.U(Nat.add(64n, k)), x):
  Q.link(b, r, two, v, u, Nat.add(64n, k), x, s, K.le.trans(1n+k, 16n, 64n, K.lt.le(k, 16n, hk), {==}), entry.word(r, k, hk), h)

def two.more(+k: Nat, +n: Nat) -> {Nat.add(2n+k, Nat.double(n)) == Nat.add(k, Nat.double(1n+n)) : Nat}:
  Equal.trans(Nat, 2n+Nat.add(k, Nat.double(n)), 1n+Nat.add(k, 1n+Nat.double(n)), Nat.add(k, 2n+Nat.double(n)), Equal.cong(Nat, Nat, x => 1n+x, 1n+Nat.add(k, Nat.double(n)), Nat.add(k, 1n+Nat.double(n)), Equal.sym(Nat, Nat.add(k, 1n+Nat.double(n)), 1n+Nat.add(k, Nat.double(n)), K.add.succ(k, Nat.double(n)))),
    Equal.sym(Nat, Nat.add(k, 2n+Nat.double(n)), 1n+Nat.add(k, 1n+Nat.double(n)), K.add.succ(k, 1n+Nat.double(n))))

def here(+k: Nat, +n: Nat, +h: Gc.Le(Nat.add(k, Nat.double(1n+n)), 16n)) -> Gc.Le(2n+k, 16n):
  K.le.trans(2n+k, Nat.add(k, Nat.double(1n+n)), 16n, (%two.more(k, n) : Gc.Le(2n+k, _); K.le.add(2n+k, Nat.double(n))), h)

def entry.first(+k: Nat, +h: Gc.Le(2n+k, 16n)) -> {Is.entry(k) == True{} : Bool}:
  K.le.lt(k, 16n, K.le.trans(1n+k, 2n+k, 16n, K.le.succ(1n+k, 1n+k, K.le.refl(1n+k)), h))

def entry.second(+k: Nat, +h: Gc.Le(2n+k, 16n)) -> {Is.entry(1n+k) == True{} : Bool}:
  K.le.lt(1n+k, 16n, h)

def next(+k: Nat) -> {U32.inc(Gr.U(Nat.add(64n, k))) == Gr.U(Nat.add(64n, 1n+k)) : U32}:
  {==}

# the words of two entries, from the k-th one on
def pair(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +k: Nat, +x: U32, +y: U32, +s: Q.Sim(b, r, two, v, u), +hk: Gc.Le(2n+k, 16n), h: Gc.And(S.Link.is(v, two, Gr.U(Nat.add(64n, k)), x), S.Link.is(v, two, U32.inc(Gr.U(Nat.add(64n, k))), y))) ->
  Gc.And(S.Link.is(u, two, Gr.U(Nat.add(64n, k)), x), S.Link.is(u, two, U32.inc(Gr.U(Nat.add(64n, k))), y)):
  match h:
    case (a, c):
      (entry(b, r, two, v, u, k, x, s, entry.first(k, hk), a), entry(b, r, two, v, u, 1n+k, y, s, entry.second(k, hk), c))

def step(+k: Nat) -> {U32.add(Gr.U(Nat.add(64n, k)), 2) == Gr.U(Nat.add(64n, 2n+k)) : U32}:
  Equal.trans(U32, U32.add(Gr.U(Nat.add(64n, k)), Gr.U(2n)), Gr.U(Nat.add(Nat.add(64n, k), 2n)), Gr.U(Nat.add(64n, 2n+k)), Equal.sym(U32, Gr.U(Nat.add(Nat.add(64n, k), 2n)), U32.add(Gr.U(Nat.add(64n, k)), Gr.U(2n)), Gr.nat(Nat.add(64n, k), 2n)),
    Equal.cong(Nat, U32, x => Gr.U(x), Nat.add(Nat.add(64n, k), 2n), Nat.add(64n, 2n+k), Equal.cong(Nat, Nat, x => Nat.add(64n, x), Nat.add(k, 2n), 2n+k, K.add.comm(k, 2n))))

def Entries() -> Data:
  List<&2, S.Entry>

def Len(es: Entries()) -> Nat:
  List.length(&2, S.Entry, es)

def offers.next(+es: Entries(), +v: Mm.Buffers, +two: Nat, +k: Nat, h: S.Offers.at(es, v, two, U32.add(Gr.U(Nat.add(64n, k)), 2))) -> S.Offers.at(es, v, two, Gr.U(Nat.add(64n, 2n+k))):
  %step(k) : S.Offers.at(es, v, two, _)
  h

def offers.back(+es: Entries(), +v: Mm.Buffers, +two: Nat, +k: Nat, h: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, 2n+k)))) -> S.Offers.at(es, v, two, U32.add(Gr.U(Nat.add(64n, k)), 2)):
  %Equal.sym(U32, U32.add(Gr.U(Nat.add(64n, k)), 2), Gr.U(Nat.add(64n, 2n+k)), step(k)) : S.Offers.at(es, v, two, _)
  h

def offers(es: Entries(), +k: Nat, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, two, v, u), +hk: Gc.Le(Nat.add(k, Nat.double(Len(es))), 16n), h: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, k)))) -> S.Offers.at(es, u, two, Gr.U(Nat.add(64n, k))):
  match es hk h:
    case Nil{} _ _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} +hk Tuple{x, more}:
      (pair(b, r, two, v, u, k, 0, 4, s, here(k, Len(rest), hk), x),
        offers.back(rest, u, two, k, offers(rest, 2n+k, b, r, two, v, u, s, (%Equal.sym(Nat, Nat.add(2n+k, Nat.double(Len(rest))), Nat.add(k, Nat.double(1n+Len(rest))), two.more(k, Len(rest))) : Gc.Le(_, 16n); hk), offers.next(rest, v, two, k, more))))
    case Con{S.Entry{+id, _, +p, _}, +rest} +hk Tuple{x, more}:
      (pair(b, r, two, v, u, k, S.Bytes(id), S.Phase.number(p), s, here(k, Len(rest), hk), x),
        offers.back(rest, u, two, k, offers(rest, 2n+k, b, r, two, v, u, s, (%Equal.sym(Nat, Nat.add(2n+k, Nat.double(Len(rest))), Nat.add(k, Nat.double(1n+Len(rest))), two.more(k, Len(rest))) : Gc.Le(_, 16n); hk), offers.next(rest, v, two, k, more))))

def double.add(a: Nat, +b: Nat) -> {Nat.double(Nat.add(a, b)) == Nat.add(Nat.double(a), Nat.double(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 2n+x, Nat.double(Nat.add(p, b)), Nat.add(Nat.double(p), Nat.double(b)), double.add(p, b))

# at most 8 entries, with the own work
def fit(+o: Nat, +n: Nat, +h: Gc.Le(Nat.add(o, n), 8n)) -> Gc.Le(Nat.add(Nat.double(o), Nat.double(n)), 16n):
  %double.add(o, n) : Gc.Le(_, 16n)
  K.double.le(Nat.add(o, n), 8n, h)

def offers.at(+es: Entries(), +o: Nat, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, two, v, u), +h8: Gc.Le(Nat.add(o, Len(es)), 8n), h: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(o))))) -> S.Offers.at(es, u, two, Gr.U(Nat.add(64n, Nat.double(o)))):
  offers(es, Nat.double(o), b, r, two, v, u, s, fit(o, Len(es), h8), h)

def half.fit(+k: Nat, +h: Gc.Le(1n+k, 8n)) -> Gc.Le(2n+Nat.double(k), 16n):
  K.double.le(1n+k, 8n, h)

def waits(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +own: Maybe<&2, S.Own>, +es: Entries(), +id: Nat, +s: Q.Sim(b, r, two, v, u), h: N.Waits.at(v, two, own, es, id)) -> N.Waits.at(u, two, own, es, id):
  match h:
    case ((+x, y), (z, (w, (p, q)))):
      +k = Nat.add(S.Own.count(own), Len(es))
      ((x, y), (own.at(own, b, r, two, v, u, s, z), (offers.at(es, S.Own.count(own), b, r, two, v, u, s, K.le.trans(k, 1n+k, 8n, K.le.succ(k, k, K.le.refl(k)), x), w),
        (entry(b, r, two, v, u, Nat.double(k), S.Bytes(id), s, entry.first(Nat.double(k), half.fit(k, x)), p), entry(b, r, two, v, u, 1n+Nat.double(k), 5, s, entry.second(Nat.double(k), half.fit(k, x)), q)))))

def entries.count.eight(+v: Mm.Buffers, +two: Nat, +o: Nat, +es: Entries(), h: N.Entries.count(v, two, o, es)) -> Gc.Le(Nat.add(o, Len(es)), 8n):
  match h:
    case (_, (_, (_, (_, (_, (a, _)))))):
      a

def entries.count(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +o: Nat, +es: Entries(), +s: Q.Sim(False{}, r, two, v, u), h: N.Entries.count(v, two, o, es)) -> N.Entries.count(u, two, o, es):
  match h:
    case Tuple{+ds, Tuple{+os, Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, Tuple{x5, Tuple{+x, Tuple{x6, Inl{x7}}}}}}}}}}:
      (ds, (os, (x1, (x2, (x3, (x4, (Q.link.at(False{}, r, two, v, u, 44n, Gr.U(Nat.add(o, Len(ds))), s, {==}, {==}, x5), (x, (Q.link.at(False{}, r, two, v, u, 45n, x, s, {==}, {==}, x6), Inl{x7})))))))))
    case Tuple{+ds, Tuple{+os, Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, Tuple{x5, Tuple{+x, Tuple{x6, Inr{Tuple{x7, Tuple{+y, Tuple{x8, x9}}}}}}}}}}}}}:
      (ds, (os, (x1, (x2, (x3, (x4, (Q.link.at(False{}, r, two, v, u, 44n, Gr.U(Nat.add(o, Len(ds))), s, {==}, {==}, x5), (x, (Q.link.at(False{}, r, two, v, u, 45n, x, s, {==}, {==}, x6), Inr{(x7, (y, (Q.link.at(False{}, r, two, v, u, 20n, y, s, {==}, {==}, x8), x9)))})))))))))

def join.now(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +c: Ss.Call, +own: Bool, +xs: List<&2, S.Frames()>, +s: Q.Sim(False{}, r, two, v, u), h: N.Join.now(v, two, c, own, xs)) -> N.Join.now(u, two, c, own, xs):
  match h:
    case Inl{Tuple{x, Tuple{Tuple{+z, Tuple{z1, Tuple{z2, z3}}}, y}}}:
      Inl{(Q.link.at(False{}, r, two, v, u, 21n, 1, s, {==}, {==}, x), ((z, (Q.link.at(False{}, r, two, v, u, 20n, z, s, {==}, {==}, z1), (Q.link.at(False{}, r, two, v, u, 44n, z, s, {==}, {==}, z2), z3))), y))}
    case Inr{Tuple{x, y}}:
      Inr{(Q.link.at(False{}, r, two, v, u, 21n, 0, s, {==}, {==}, x), y)}

def given(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +es: List<&2, S.Entry>, +s: Q.Sim(False{}, r, two, v, u), h: N.Join.given(v, two, es)) -> N.Join.given(u, two, es):
  match h:
    case Inl{x}:
      Inl{Q.link.at(False{}, r, two, v, u, 21n, 0, s, {==}, {==}, x)}
    case Inr{y}:
      Inr{y}

def task.words(+own: Maybe<&2, S.Own>, +c: Ss.Call, +w: Nt.Wd, +es: Entries(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, cs: S.Cells, +p: S.Space, +s: Q.Sim(False{}, r, two, v, u), h: N.Task.words(own, c, w, es, xs, ys, v, two, cs, p)) -> N.Task.words(own, c, w, es, xs, ys, u, two, cs, p):
  match cs h:
    case S.Cells{+m, +shown, _, _} Tuple{+x1, Tuple{x2, Tuple{x3, Tuple{x4, Tuple{Tuple{x5, y5}, x6}}}}}:
      (entries.count(False{}, r, two, v, u, S.Own.count(own), es, s, x1), (Q.link.at(False{}, r, two, v, u, 20n, Gr.U(Nat.add(N.Task.count(own, es, xs), List.length(&2, N.Half, ys))), s, {==}, {==}, x2), (own.at(own, False{}, r, two, v, u, s, x3),
        (offers.at(es, S.Own.count(own), False{}, r, two, v, u, s, entries.count.eight(v, two, S.Own.count(own), es, x1), x4),
          ((join.now(False{}, r, two, v, u, c, S.Call.is_own(own, c), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(xs))), s, x5), given(False{}, r, two, v, u, es, s, y5)), x6)))))

def ready(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +own: Maybe<&2, S.Own>, +es: Entries(), +said: List<&2, Nat>, +s: Q.Sim(False{}, r, two, v, u), h: N.Ready.of(v, two, own, es, said)) -> N.Ready.of(u, two, own, es, said):
  match h:
    case (+x, (a, c)):
      (x, (Q.link.at(False{}, r, two, v, u, 103n, x, s, {==}, {==}, a), c))

def place(own: Maybe<&2, S.Own>, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(False{}, r, two, v, u), h: N.Own.place(own, v, two)) -> N.Own.place(own, u, two):
  match own h:
    case None{} h:
      Q.link.at(False{}, r, two, v, u, 119n, 0, s, {==}, {==}, h)
    case Some{_} h:
      Q.link.at(False{}, r, two, v, u, 104n, 0, s, {==}, {==}, h)

def made(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: U32, +s: Q.Sim(b, r, two, v, u), h: N.Made.before(v, two, e)) -> N.Made.before(u, two, e):
  match h:
    case (+x, (a, c)):
      (x, (Q.link(b, r, two, v, u, 86n, x, s, {==}, {==}, a), c))

# The machine and the memory that a lane sees
# -------------------------------------------

def buffer(+t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +k: U32, +e: Sc.Buffer.same(u, v, k), h: Sc.Buffer.same(t, v, k)) -> Sc.Buffer.same(t, u, k):
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(t, k), Mm.Buffers.at(v, k), Mm.Buffers.at(u, k), h, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, k), Mm.Buffers.at(v, k), e))

def back(+v: Mm.Buffers, +u: Mm.Buffers, +k: U32, e: Sc.Buffer.same(u, v, k)) -> Sc.Buffer.same(v, u, k):
  Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, k), Mm.Buffers.at(v, k), e)

def after(+two: Nat) -> Gc.Le(Sl.Slice.links(two), Sl.Slice.size(two)):
  %K.add.comm(Sl.Slice.links(two), 128n) : Gc.Le(Sl.Slice.links(two), _)
  K.le.add(Sl.Slice.links(two), 128n)

def low(a: Nat, b: Nat, h: Gc.Le(a, b)) -> {Nat.sub(a, b) == 0n : Nat}:
  match a b h:
    case 0n 0n _:
      {==}
    case 0n 1n+_ _:
      {==}
    case 1n+a 0n h:
      K.ff(({Nat.sub(1n+a, 0n) == 0n : Nat}), h)
    case 1n+a 1n+b h:
      low(a, b, h)

def low.word(+b: Bool, +r: Bool, +links: Nat, +p: Nat, +h: Gc.Le(Nat.add(16n, p), links)) -> {b && Q.Is.loose(r, links, Nat.add(16n, p)) == False{} : Bool}:
  Q.loose.no(b, Q.Is.loose(r, links, Nat.add(16n, p)), (%Equal.sym(Nat, Nat.sub(Nat.add(16n, p), links), 0n, low(Nat.add(16n, p), links, h)) : {Q.Is.link(r, _) == False{} : Bool}; {==}))

def machine(n: Nat, +b: Bool, +r: Bool, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, two, v, u), +hn: Gc.Le(Nat.add(16n, n), Sl.Slice.links(two)), h: S.Words.both(n, t, 0, 16n, v, 0, 16n)) -> S.Words.both(n, t, 0, 16n, u, 0, 16n):
  match n hn h:
    case 0n _ _:
      Unit{}
    case 1n++p +hn Tuple{x, more}:
      +i = {Nat.add(16n, p) : Nat}
      +hi = {K.le.trans(1n+i, Nat.add(16n, 1n+p), Sl.Slice.links(two), K.le.refl(1n+i), hn) : Gc.Le(1n+i, Sl.Slice.links(two))}
      +li = {K.le.trans(i, 1n+i, Sl.Slice.links(two), K.le.succ(i, i, K.le.refl(i)), hi) : Gc.Le(i, Sl.Slice.links(two))}
      (Equal.trans(Maybe<&2, U32>, Me.Read(t, 0, Gr.U(i)), Me.Read(v, 0, Gr.U(i)), Me.Read(u, 0, Gr.U(i)), x, Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(i)), Me.Read(v, 0, Gr.U(i)),
          Q.same(b, r, two, v, u, i, K.le.lt(i, Sl.Slice.size(two), K.le.trans(1n+i, Sl.Slice.links(two), Sl.Slice.size(two), hi, after(two))), low.word(b, r, Sl.Slice.links(two), p, li), s))),
        machine(p, b, r, two, t, v, u, s, li, more))

def bulk(+b: Bool, +r: Bool, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +s: Q.Sim(b, r, two, v, u), +hq: Gc.Le(1n+q, 128n), +nl: {b && Q.Is.link(r, q) == False{} : Bool}, h: Q.Same.at(t, v, Nat.add(Sl.Slice.links(two), q))) -> Q.Same.at(t, u, Nat.add(Sl.Slice.links(two), q)):
  +i = Nat.add(Sl.Slice.links(two), q)
  Equal.trans(Maybe<&2, U32>, Me.Read(t, 0, Gr.U(i)), Me.Read(v, 0, Gr.U(i)), Me.Read(u, 0, Gr.U(i)), h, Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(i)), Me.Read(v, 0, Gr.U(i)),
    Q.same(b, r, two, v, u, i, K.le.lt(i, Sl.Slice.size(two), Sl.link.word(two, q, hq)), Q.link.loose(b, r, two, q, nl), s)))

# a word of the collector in bulk: the state counts it from another start
def bulk.at(+b: Bool, +r: Bool, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +s: Q.Sim(b, r, two, v, u), +hq: Gc.Le(1n+Nat.add(96n, p), 128n), +nl: {b && Q.Is.link(r, Nat.add(96n, p)) == False{} : Bool}, h: Q.Same.at(t, v, Nat.add(Nat.add(Sl.Slice.links(two), 96n), p))) -> Q.Same.at(t, u, Nat.add(Nat.add(Sl.Slice.links(two), 96n), p)):
  +e = K.add.assoc(Sl.Slice.links(two), 96n, p)
  %Equal.sym(Nat, Nat.add(Nat.add(Sl.Slice.links(two), 96n), p), Nat.add(Sl.Slice.links(two), Nat.add(96n, p)), e) : Q.Same.at(t, u, _)
  bulk(b, r, two, t, v, u, Nat.add(96n, p), s, hq, nl, (%e : Q.Same.at(t, v, _); h))

def scan.same(+b: Bool, +r: Bool, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(False{}, r, two, v, u), h: N.Scan.same(t, v, two)) -> N.Scan.same(t, u, two):
  match h:
    case (x3, (x2, (x1, (x0, _)))):
      (bulk.at(False{}, r, two, t, v, u, 3n, s, {==}, {==}, x3), (bulk.at(False{}, r, two, t, v, u, 2n, s, {==}, {==}, x2), (bulk.at(False{}, r, two, t, v, u, 1n, s, {==}, {==}, x1), (bulk.at(False{}, r, two, t, v, u, 0n, s, {==}, {==}, x0), Unit{}))))

def rest(+two: Nat) -> Gc.Le(Nat.add(16n, Nat.sub(Sl.Slice.links(two), 16n)), Sl.Slice.links(two)):
  K.le.refl(Sl.Slice.links(two))

def view.shared(l: Nat, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, e: Sc.Shared.same(u, v), w: S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), t, 0, 16n, v, 0, 16n) -> S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), t, 0, 16n, u, 0, 16n), h: S.View.same(l, t, v, two)) -> S.View.same(l, t, u, two):
  match l e h:
    case 0n Tuple{+e1, Tuple{+e2, +e3}} Tuple{Tuple{x1, Tuple{x2, x3}}, y}:
      ((buffer(t, v, u, 1, e1, x1), (buffer(t, v, u, 2, e2, x2), buffer(t, v, u, 3, e3, x3))), w(y))
    case 1n+_ Tuple{+e1, Tuple{_, +e3}} Tuple{x1, Tuple{x3, y}}:
      (buffer(t, v, u, 1, e1, x1), (buffer(t, v, u, 3, e3, x3), w(y)))

def view.same(+l: Nat, +b: Bool, +r: Bool, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, two, v, u), h: S.View.same(l, t, v, two)) -> S.View.same(l, t, u, two):
  view.shared(l, two, t, v, u, Q.shared(b, r, two, v, u, s), y => machine(Nat.sub(Sl.Slice.links(two), 16n), b, r, two, t, v, u, s, rest(two), y), h)

# on the way back
def loads.of(+m: List<&2, Nt.Wd>, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, k: Sc.Shared.same(u, v), w: S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), t, 0, 16n, v, 0, 16n) -> S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), t, 0, 16n, u, 0, 16n), h: N.Loads.same(m, t, v, two)) -> N.Loads.same(m, t, u, two):
  match k h:
    case Tuple{+e1, Tuple{+e2, +e3}} Tuple{a, Tuple{b, Tuple{c, d}}}:
      (Se.words.moved(Nat.double(List.length(&2, Nt.Wd, m)), t, v, u, 0n, back(v, u, 1, e1), a), (buffer(t, v, u, 2, e2, b), (buffer(t, v, u, 3, e3, c), w(d))))

def loads.same(+m: List<&2, Nt.Wd>, +b: Bool, +r: Bool, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, two, v, u), h: N.Loads.same(m, t, v, two)) -> N.Loads.same(m, t, u, two):
  loads.of(m, two, t, v, u, Q.shared(b, r, two, v, u, s), y => machine(Nat.sub(Sl.Slice.links(two), 16n), b, r, two, t, v, u, s, rest(two), y), h)

# ./lanes_sees.bend
def held.of(+l: Nat, +y: Rt.Layout, +ks: List<&2, Gc.Spot>, +cs: S.Cells, +p: S.Space, +m: List<&2, Nt.Wd>, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, k: Sc.Shared.same(u, v),
  w: S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), t, 0, 16n, v, 0, 16n) -> S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), t, 0, 16n, u, 0, 16n), md: Se.Mode.goes(l, v, u, two), h: Se.Lane.held(l, y, ks, cs, p, m, t, v, two)) -> Se.Lane.held(l, y, ks, cs, p, m, t, u, two):
  match k:
    case Tuple{e1, Tuple{e2, e3}}:
      Se.held.moved(l, y, ks, cs, p, m, t, v, u, two, back(v, u, 1, e1), back(v, u, 2, e2), back(v, u, 3, e3), w, md, h)

def mode(l: Nat, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, two, v, u)) -> Se.Mode.goes(l, v, u, two):
  match l:
    case 0n:
      +m => h => Q.link(b, r, two, v, u, 49n, m, s, {==}, {==}, h)
    case 1n+_:
      Unit{}

def cap.of(+l: Nat, +two: Nat, +p: S.Space, +v: Mm.Buffers, +u: Mm.Buffers, e: Sc.Shared.same(u, v), md: Se.Mode.goes(l, v, u, two), h: Se.Cap.now(l, p, v, two)) -> Se.Cap.now(l, p, u, two):
  match e:
    case Tuple{+e1, _}:
      Se.cap.same(l, p, v, u, two, back(v, u, 1, e1), md, h)

def cap(+l: Nat, +b: Bool, +r: Bool, +two: Nat, +p: S.Space, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, two, v, u), h: Se.Cap.now(l, p, v, two)) -> Se.Cap.now(l, p, u, two):
  cap.of(l, two, p, v, u, Q.shared(b, r, two, v, u, s), mode(l, b, r, two, v, u, s), h)

def held(+l: Nat, +y: Rt.Layout, +ks: List<&2, Gc.Spot>, +cs: S.Cells, +p: S.Space, +m: List<&2, Nt.Wd>, +b: Bool, +r: Bool, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, two, v, u), h: Se.Lane.held(l, y, ks, cs, p, m, t, v, two)) -> Se.Lane.held(l, y, ks, cs, p, m, t, u, two):
  held.of(l, y, ks, cs, p, m, two, t, v, u, Q.shared(b, r, two, v, u, s), w => machine(Nat.sub(Sl.Slice.links(two), 16n), b, r, two, t, v, u, s, rest(two), w), mode(l, b, r, two, v, u, s), h)

def reg.word(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +j: U32, +p: Nat, +x: U32, +e: {j == Gr.U(p) : U32}, +s: Q.Sim(b, r, two, v, u), +hp: Gc.Le(1n+p, 128n), +nl: {Q.Is.loose(r, Sl.Slice.links(two), p) == False{} : Bool}, h: S.Control.is(v, j, x)) -> S.Control.is(u, j, x):
  %Equal.sym(U32, j, Gr.U(p), e) : S.Control.is(u, _, x)
  Q.control(b, r, two, v, u, p, x, s, hp, nl, (%e : S.Control.is(v, _, x); h))

def holds(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +p: Nat, +x: U32, +y: U32, +e: {Ls.At(i) == Gr.U(p) : U32}, +e2: {U32.add(Ls.At(i), 1) == Gr.U(1n+p) : U32}, +s: Q.Sim(b, r, two, v, u), +hp: Gc.Le(2n+p, 128n), +n1: {Q.Is.loose(r, Sl.Slice.links(two), p) == False{} : Bool}, +n2: {Q.Is.loose(r, Sl.Slice.links(two), 1n+p) == False{} : Bool}, h: W.Holds(v, 0, Ls.At(i), x, y)) -> W.Holds(u, 0, Ls.At(i), x, y):
  match h:
    case (a, c):
      (reg.word(b, r, two, v, u, Ls.At(i), p, x, e, s, K.le.trans(1n+p, 2n+p, 128n, K.le.succ(1n+p, 1n+p, K.le.refl(1n+p)), hp), n1, a), reg.word(b, r, two, v, u, U32.add(Ls.At(i), 1), 1n+p, y, e2, s, hp, n2, c))

def has(+n: Lr.Nums, +w: Nt.Wd, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +p: Nat, +e: {Ls.At(i) == Gr.U(p) : U32}, +e2: {U32.add(Ls.At(i), 1) == Gr.U(1n+p) : U32}, +s: Q.Sim(b, r, two, v, u), +hp: Gc.Le(2n+p, 128n), +n1: {Q.Is.loose(r, Sl.Slice.links(two), p) == False{} : Bool}, +n2: {Q.Is.loose(r, Sl.Slice.links(two), 1n+p) == False{} : Bool}, h: Ls.Has(n, w, v, 0, i)) -> Ls.Has(n, w, u, 0, i):
  match h:
    case (+lo, (+hi, (z, a))):
      (lo, (hi, (z, holds(b, r, two, v, u, i, p, lo, hi, e, e2, s, hp, n1, n2, a))))

def space.regs(+n: Lr.Nums, p: S.Space, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, two, v, u), h: N.Space.regs(n, v, p)) -> N.Space.regs(n, u, p):
  match p h:
    case S.Space{+start, _, +base, _, _, _} Tuple{a, c}:
      (has(n, Nt.Wd.adr{start}, b, r, two, v, u, 20n, 40n, {==}, {==}, s, {==}, {==}, {==}, a), has(n, Nt.Wd.adr{base}, b, r, two, v, u, 27n, 54n, {==}, {==}, s, {==}, {==}, {==}, c))

def adr(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +p: Nat, +a: Nat, +e: {Ls.At(i) == Gr.U(p) : U32}, +e2: {U32.add(Ls.At(i), 1) == Gr.U(1n+p) : U32}, +s: Q.Sim(b, r, two, v, u), +hp: Gc.Le(2n+p, 128n), +n1: {Q.Is.loose(r, Sl.Slice.links(two), p) == False{} : Bool}, +n2: {Q.Is.loose(r, Sl.Slice.links(two), 1n+p) == False{} : Bool}, h: Cc.Adr(v, i, a)) -> Cc.Adr(u, i, a):
  holds(b, r, two, v, u, i, p, Cd.Low8(a), 0, e, e2, s, hp, n1, n2, h)

def regs(+n: Lr.Nums, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +w: Nt.Wd, +s: Q.Sim(b, r, two, v, u), h: Cc.Idle(n, v, start, lim, base, old, end, w)) -> Cc.Idle(n, u, start, lim, base, old, end, w):
  match h:
    case ((a1, (a2, (a3, (a4, a5)))), (h1, (h2, (r1, (r2, (r3, r5)))))):
      ((adr(b, r, two, v, u, 20n, 40n, start, {==}, {==}, s, {==}, {==}, {==}, a1), (adr(b, r, two, v, u, 25n, 50n, lim, {==}, {==}, s, {==}, {==}, {==}, a2), (adr(b, r, two, v, u, 27n, 54n, base, {==}, {==}, s, {==}, {==}, {==}, a3), (adr(b, r, two, v, u, 21n, 42n, old, {==}, {==}, s, {==}, {==}, {==}, a4), adr(b, r, two, v, u, 14n, 28n, end, {==}, {==}, s, {==}, {==}, {==}, a5))))),
        (has(n, w, b, r, two, v, u, 15n, 30n, {==}, {==}, s, {==}, {==}, {==}, h1), (has(n, Nt.Wd.num{0n}, b, r, two, v, u, 22n, 44n, {==}, {==}, s, {==}, {==}, {==}, h2),
          (Q.control(b, r, two, v, u, 17n, 0, s, {==}, {==}, r1), (Q.control(b, r, two, v, u, 19n, 0, s, {==}, {==}, r2), (Q.control(b, r, two, v, u, 21n, 0, s, {==}, {==}, r3), Q.control(b, r, two, v, u, 25n, 0, s, {==}, {==}, r5)))))))

def idle(+n: Lr.Nums, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, x: S.Space, +s: Q.Sim(b, r, two, v, u), h: N.Space.idle(n, v, x)) -> N.Space.idle(n, u, x):
  match x h:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{_, _, _, _, _, _, +end, +next}, _} h:
      regs(n, b, r, two, v, u, start, lim, base, old, end, next, s, h)
