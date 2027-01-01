# The first word of a dispatch
# ============================
#
# The first lane starts with the count of the pages (Started of ./lanes_now.bend). After the act of the host this is the state of ./lanes_grow.bend, To: the question of the lane before says which word it is, if there is one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Model/impl.bend as Sv
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_host.bend as H
import ./lanes_grow.bend as Q

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffers>

# the word, by what the lane asked: a for the program, p and m for its own memory
def Owe(+a: U32, +p: U32, +m: U32) -> Mu():
  Bool.pick(Mu(), Bool.or(U32.is_eq(a, 1), Bool.and(U32.is_eq(a, 0), Bool.or(U32.is_eq(p, 2), U32.is_eq(m, G.Mode.asked())))), Some{34}, Bool.pick(Mu(), U32.is_eq(a, 2), Some{38}, None{}))

def Words(+u: Mm.Buffers, +two: Nat, +a: U32, +p: U32, +m: U32) -> Data:
  Gc.And(S.Link.is(u, two, G.At.asks(), a), Gc.And(S.Link.is(u, two, G.At.short(), p), S.Link.is(u, two, G.At.mode(), m)))

def By(+s: Mu(), +a: Mu(), +p: Mu(), +m: Mu()) -> Mu():
  Bool.pick(Mu(), N.Word.says(s, 0), Bool.pick(Mu(), Bool.or(N.Word.says(a, 1), Bool.and(N.Word.says(a, 0), Bool.or(N.Word.says(p, 2), N.Word.says(m, G.Mode.asked())))), Some{34}, Bool.pick(Mu(), N.Word.says(a, 2), Some{38}, None{})), None{})

def owed(+u: Mm.Buffers, +two: Nat, +a: U32, +p: U32, +m: U32, s: S.Control.is(u, 0, 0), h: Words(u, two, a, p, m)) -> {N.Owed(two, u) == Owe(a, p, m) : Mu()}:
  (ha, (hp, hm)) = h
  %s : {N.Owed(two, u) == By(_, Some{a}, Some{p}, Some{m}) : Mu()}
  %ha : {N.Owed(two, u) == By(Me.Read(u, 0, 0), _, Some{p}, Some{m}) : Mu()}
  %hp : {N.Owed(two, u) == By(Me.Read(u, 0, 0), S.Link(u, two, G.At.asks()), _, Some{m}) : Mu()}
  %hm : {N.Owed(two, u) == By(Me.Read(u, 0, 0), S.Link(u, two, G.At.asks()), S.Link(u, two, G.At.short()), _) : Mu()}
  {==}

def none(+u: Mm.Buffers, +two: Nat, e: {N.Owed(two, u) == None{} : Mu()}) -> {N.Started(two, u) == u : Mm.Buffers}:
  %Equal.sym(Mu(), N.Owed(two, u), None{}, e) : {N.Started.or(N.Started.put(_, u), u) == u : Mm.Buffers}
  {==}

def some(+u: Mm.Buffers, +two: Nat, +j: U32, +k: U32, e: {N.Owed(two, u) == Some{j} : Mu()}, +l: S.Yes(U32.is_lt(j, 127)), +bg: Lo.Big(u), r: S.Control.is(u, 4, k)) -> {N.Started(two, u) == Sv.Spirv.with_control(u, j, k) : Mm.Buffers}:
  %Equal.sym(Mu(), N.Owed(two, u), Some{j}, e) : {N.Started.or(N.Started.put(_, u), u) == Sv.Spirv.with_control(u, j, k) : Mm.Buffers}
  %Equal.sym(Mu(), Me.Read(u, 0, 4), Some{k}, r) : {N.Started.or(Maybe.bind(&2, U32, Mm.Buffers, _, +q => Me.Write(u, 0, j, q)), u) == Sv.Spirv.with_control(u, j, k) : Mm.Buffers}
  %Equal.sym(Mb(), Me.Write(u, 0, j, k), Some{Sv.Spirv.with_control(u, j, k)}, Lo.wrote(u, j, k, bg, l)) : {N.Started.or(_, u) == Sv.Spirv.with_control(u, j, k) : Mm.Buffers}
  {==}

# What was asked
# --------------

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

# nobody asked for pages
def Calm(+a: U32, +p: U32, +m: U32) -> Data:
  Gc.And({a == 0 : U32}, Gc.And(Off(U32.is_eq(p, 2)), Off(U32.is_eq(m, G.Mode.asked()))))

# the lane asked for its own memory
def Own(+a: U32, +p: U32, +m: U32) -> Data:
  Gc.And({a == 0 : U32}, Gc.Alt(Gc.And({m == G.Mode.asked() : U32}, Off(U32.is_eq(p, 2))), Gc.And(Off(U32.is_eq(m, G.Mode.asked())), {p == 2 : U32})))

def owe.calm(+a: U32, +p: U32, +m: U32, h: Calm(a, p, m)) -> {Owe(a, p, m) == None{} : Mu()}:
  (e, (hp, hm)) = h
  %Equal.sym(U32, a, 0, e) : {Owe(_, p, m) == None{} : Mu()}
  %Equal.sym(Bool, U32.is_eq(p, 2), False{}, hp) : {Bool.pick(Mu(), Bool.or(_, U32.is_eq(m, G.Mode.asked())), Some{34}, None{}) == None{} : Mu()}
  %Equal.sym(Bool, U32.is_eq(m, G.Mode.asked()), False{}, hm) : {Bool.pick(Mu(), _, Some{34}, None{}) == None{} : Mu()}
  {==}

def owe.own(+a: U32, +p: U32, +m: U32, h: Own(a, p, m)) -> {Owe(a, p, m) == Some{34} : Mu()}:
  match h:
    case Tuple{+e, Inl{Tuple{+em, hp}}}:
      %Equal.sym(U32, a, 0, e) : {Owe(_, p, m) == Some{34} : Mu()}
      %Equal.sym(U32, m, G.Mode.asked(), em) : {Owe(0, p, _) == Some{34} : Mu()}
      %Equal.sym(Bool, U32.is_eq(p, 2), False{}, hp) : {Bool.pick(Mu(), Bool.or(_, True{}), Some{34}, None{}) == Some{34} : Mu()}
      {==}
    case Tuple{+e, Inr{Tuple{_, +ep}}}:
      %Equal.sym(U32, a, 0, e) : {Owe(_, p, m) == Some{34} : Mu()}
      %Equal.sym(U32, p, 2, ep) : {Owe(0, _, m) == Some{34} : Mu()}
      {==}

def owe.said(+a: U32, +p: U32, +m: U32, h: H.Place(a)) -> {Owe(a, p, m) == Some{N.Served.count(a)} : Mu()}:
  match h:
    case Inl{+e}:
      %Equal.sym(U32, a, 1, e) : {Owe(_, p, m) == Some{N.Served.count(_)} : Mu()}
      {==}
    case Inr{+e}:
      %Equal.sym(U32, a, 2, e) : {Owe(_, p, m) == Some{N.Served.count(_)} : Mu()}
      {==}

# After the act
# -------------

def few(a: U32, h: H.Place(a)) -> S.Yes(U32.is_lt(N.Served.count(a), 127)):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, a, 1, e) : S.Yes(U32.is_lt(N.Served.count(_), 127))
      {==}
    case Inr{+e}:
      %Equal.sym(U32, a, 2, e) : S.Yes(U32.is_lt(N.Served.count(_), 127))
      {==}

def moved(+v: Mm.Buffers, +x: H.Act, +t: Nat, +two: Nat, +a: U32, +p: U32, +m: U32, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +f: H.Fine(v, x), h: Words(v, two, a, p, m)) -> Words(H.To(v, x, t), two, a, p, m):
  (ha, (hp, hm)) = h
  (H.link(v, x, t, two, U32.to_nat(G.At.asks()), a, {==}, fs, f, ha), (H.link(v, x, t, two, U32.to_nat(G.At.short()), p, {==}, fs, f, hp), H.link(v, x, t, two, U32.to_nat(G.At.mode()), m, {==}, fs, f, hm)))

# the answer is in the word 4
def four(+v: Mm.Buffers, +a: U32, +k: U32, +t: Nat, +pa: H.Place(a), +h4: H.Has(v, 4)) -> S.Control.is(H.To(v, H.Act.more{a, k}, t), 4, k):
  +g = {H.Grown(v, a, k) : Mm.Buffers}
  +c4 = {Sv.Spirv.with_control(g, 4, k) : Mm.Buffers}
  +c0 = {Sv.Spirv.with_control(c4, 0, 0) : Mm.Buffers}
  Equal.trans(Mu(), Me.Read(H.To(v, H.Act.more{a, k}, t), 0, 4), Me.Read(c0, 0, 4), Some{k}, H.put.other(c0, 2, U32.from_nat(t), 4, {==}), Equal.trans(Mu(), Me.Read(c0, 0, 4), Me.Read(c4, 0, 4), Some{k}, H.put.other(c4, 0, 0, 4, {==}), H.put.there(g, 4, k, H.grown.has(v, a, k, pa, 4, h4))))

def big(+v: Mm.Buffers, +x: H.Act, +t: Nat, +f: H.Fine(v, x), h: Lo.Big(v)) -> Lo.Big(H.To(v, x, t)):
  (+n, (s, l)) = h
  (n, (Q.size.zero(v, x, t, n, f, s), l))

# LEMMA: nobody asked
def calm(+v: Mm.Buffers, +t: Nat, +two: Nat, +a: U32, +p: U32, +m: U32, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +h0: H.Has(v, 0), +w: Words(v, two, a, p, m), q: Calm(a, p, m)) -> {N.Started(two, H.To(v, H.Act.idle{}, t)) == H.To(v, H.Act.idle{}, t) : Mm.Buffers}:
  +u = {H.To(v, H.Act.idle{}, t) : Mm.Buffers}
  none(u, two, Equal.trans(Mu(), N.Owed(two, u), Owe(a, p, m), None{}, owed(u, two, a, p, m, H.open(v, t, H.Act.idle{}, h0), moved(v, H.Act.idle{}, t, two, a, p, m, fs, Unit{}, w)), owe.calm(a, p, m, q)))

# LEMMA: there is an answer for the buffer b
def more(+v: Mm.Buffers, +b: U32, +k: U32, +t: Nat, +two: Nat, +a: U32, +p: U32, +m: U32, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +pb: H.Place(b), +f: H.Fine(v, H.Act.more{b, k}), +h0: H.Has(v, 0), +h4: H.Has(v, 4), +bg: Lo.Big(v), +w: Words(v, two, a, p, m), q: {Owe(a, p, m) == Some{N.Served.count(b)} : Mu()}) ->
  {N.Started(two, H.To(v, H.Act.more{b, k}, t)) == Q.Say(H.Act.more{b, k}, H.To(v, H.Act.more{b, k}, t)) : Mm.Buffers}:
  +x = {H.Act.more{b, k} : H.Act}
  +u = {H.To(v, x, t) : Mm.Buffers}
  some(u, two, N.Served.count(b), k, Equal.trans(Mu(), N.Owed(two, u), Owe(a, p, m), Some{N.Served.count(b)}, owed(u, two, a, p, m, H.open(v, t, x, H.done.has(v, x, 0, f, h0)), moved(v, x, t, two, a, p, m, fs, f, w)), q), few(b, pb), big(v, x, t, f, bg), four(v, b, k, t, pb, h4))
