import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Model/shared/memory.bend as Mm
import ../../Model/impl.bend as Sv
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/fresh.bend as Fe
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/group.bend as Sl
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_state.bend as S
import ./lanes_host.bend as H
import ./lanes_now.bend as N
import ./lanes_boots_host.bend as Bh
import ./lanes_done_near.bend as Ne

# What a host puts on the way of a lane
# =====================================
#
# Some words of control, and a memory and arrays of its own. So a step of the host on the way can be written down, and each fact of it is one about a list of words

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

type Put is Data:
  Put{at: U32, word: U32}

def Puts() -> Data:
  List<&2, Put>

# the first one counts
def Do(ps: Puts(), +m: Mm.Buffers) -> Mm.Buffers:
  match ps:
    case Nil{}:
      m
    case Con{Put{i, x}, rest}:
      Sv.Spirv.with_control(Do(rest, m), i, x)

def Pick.if(b: Bool, +x: U32, y: Mu()) -> Mu():
  match b:
    case True{}:
      Some{x}
    case False{}:
      y

# the word j, when it was d
def Pick(ps: Puts(), +j: U32, +d: Mu()) -> Mu():
  match ps:
    case Nil{}:
      d
    case Con{Put{i, x}, rest}:
      Pick.if(U32.is_eq(j, i), x, Pick(rest, j, d))

def do.at(ps: Puts(), +m: Mm.Buffers, +b: U32, +h: {U32.is_eq(b, 0) == False{} : Bool}) -> {Mm.Buffers.at(Do(ps, m), b) == Mm.Buffers.at(m, b) : MB()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Put{+i, +x}, +rest}:
      Equal.trans(MB(), Mm.Buffers.at(Sv.Spirv.with_control(Do(rest, m), i, x), b), Mm.Buffers.at(Do(rest, m), b), Mm.Buffers.at(m, b), H.put.at(Do(rest, m), i, x, b, h), do.at(rest, m, b, h))

def do.has(ps: Puts(), +m: Mm.Buffers, +j: U32, +h: H.Has(m, j)) -> H.Has(Do(ps, m), j):
  match ps:
    case Nil{}:
      h
    case Con{Put{+i, +x}, +rest}:
      H.put.has(Do(rest, m), i, x, j, do.has(rest, m, j, h))

def do.one(b: Bool, +m: Mm.Buffers, +i: U32, +x: U32, +j: U32, +y: Mu(), +e: {U32.is_eq(j, i) == b : Bool}, +h: H.Has(m, j), k: {Me.Read(m, 0, j) == y : Mu()}) -> {Me.Read(Sv.Spirv.with_control(m, i, x), 0, j) == Pick.if(b, x, y) : Mu()}:
  match b:
    case True{}:
      +ji = {Q.eq.of(j, i, e) : {j == i : U32}}
      %Equal.sym(U32, j, i, ji) : {Me.Read(Sv.Spirv.with_control(m, i, x), 0, _) == Some{x} : Mu()}
      H.put.there(m, i, x, (%ji : H.Has(m, _); h))
    case False{}:
      Equal.trans(Mu(), Me.Read(Sv.Spirv.with_control(m, i, x), 0, j), Me.Read(m, 0, j), y, H.put.other(m, i, x, j, e), k)

# LEMMA: a word that control has
def do.read(ps: Puts(), +m: Mm.Buffers, +j: U32, +h: H.Has(m, j)) -> {Me.Read(Do(ps, m), 0, j) == Pick(ps, j, Me.Read(m, 0, j)) : Mu()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Put{+i, +x}, +rest}:
      do.one(U32.is_eq(j, i), Do(rest, m), i, x, j, Pick(rest, j, Me.Read(m, 0, j)), {==}, do.has(rest, m, j, h), do.read(rest, m, j, h))

# whether the list has no word j
def Out(ps: Puts(), +j: U32) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Put{i, _}, rest}:
      Bool.not(U32.is_eq(j, i)) && Out(rest, j)

def not.of(b: Bool, h: Yes(Bool.not(b))) -> {b == False{} : Bool}:
  match b h:
    case True{} e:
      K.ff({True{} == False{} : Bool}, e)
    case False{} _:
      {==}

# LEMMA: another word
def do.out(ps: Puts(), +m: Mm.Buffers, +j: U32, +h: Yes(Out(ps, j))) -> {Me.Read(Do(ps, m), 0, j) == Me.Read(m, 0, j) : Mu()}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Put{+i, +x}, +rest} +h0:
      Equal.trans(Mu(), Me.Read(Sv.Spirv.with_control(Do(rest, m), i, x), 0, j), Me.Read(Do(rest, m), 0, j), Me.Read(m, 0, j), H.put.other(Do(rest, m), i, x, j, not.of(U32.is_eq(j, i), K.and.l(Bool.not(U32.is_eq(j, i)), Out(rest, j), h0))), do.out(rest, m, j, K.and.r(Bool.not(U32.is_eq(j, i)), Out(rest, j), h0)))

# A step of the host on both sides
# --------------------------------
def zero.read(+v: Mm.Buffers, +u: Mm.Buffers, +j: U32, +e: {Mm.Buffers.at(v, 0) == Mm.Buffers.at(u, 0) : MB()}) -> {Me.Read(v, 0, j) == Me.Read(u, 0, j) : Mu()}:
  %e : {Me.Read(v, 0, j) == W.Read.at(_, j) : Mu()}
  {==}

# g has the control of m. A word that the list has not is that of m
def out(+ps: Puts(), +g: Mm.Buffers, +m: Mm.Buffers, +j: U32, +e: {Mm.Buffers.at(g, 0) == Mm.Buffers.at(m, 0) : MB()}, +o: Yes(Out(ps, j))) -> {Me.Read(Do(ps, g), 0, j) == Me.Read(m, 0, j) : Mu()}:
  Equal.trans(Mu(), Me.Read(Do(ps, g), 0, j), Me.Read(g, 0, j), Me.Read(m, 0, j), do.out(ps, g, j, o), zero.read(g, m, j, e))

# the n words from i on
def Outs(n: Nat, +i: Nat, +ps: Puts()) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      Out(ps, Gr.U(Nat.add(i, p))) && Outs(p, i, ps)

# the words that no list has are the same behind both
def words(n: Nat, +i: Nat, +ps: Puts(), +qs: Puts(), +g: Mm.Buffers, +h: Mm.Buffers, +m: Mm.Buffers, +u: Mm.Buffers, +eg: {Mm.Buffers.at(g, 0) == Mm.Buffers.at(m, 0) : MB()}, +eh: {Mm.Buffers.at(h, 0) == Mm.Buffers.at(u, 0) : MB()}, +op: Yes(Outs(n, i, ps)), +oq: Yes(Outs(n, i, qs)), w: S.Words.both(n, m, 0, i, u, 0, i)) -> S.Words.both(n, Do(ps, g), 0, i, Do(qs, h), 0, i):
  match n op oq w:
    case 0n _ _ _:
      Unit{}
    case 1n++p +a +b Tuple{+x, xs}:
      +j = Gr.U(Nat.add(i, p))
      (Equal.trans(Mu(), Me.Read(Do(ps, g), 0, j), Me.Read(m, 0, j), Me.Read(Do(qs, h), 0, j), out(ps, g, m, j, eg, K.and.l(Out(ps, j), Outs(p, i, ps), a)), Equal.trans(Mu(), Me.Read(m, 0, j), Me.Read(u, 0, j), Me.Read(Do(qs, h), 0, j), x, Equal.sym(Mu(), Me.Read(Do(qs, h), 0, j), Me.Read(u, 0, j), out(qs, h, u, j, eh, K.and.l(Out(qs, j), Outs(p, i, qs), b))))),
        words(p, i, ps, qs, g, h, m, u, eg, eh, K.and.r(Out(ps, j), Outs(p, i, ps), a), K.and.r(Out(qs, j), Outs(p, i, qs), b), xs))

# and the same as before, on one side
def stay(n: Nat, +i: Nat, +ps: Puts(), +g: Mm.Buffers, +m: Mm.Buffers, +eg: {Mm.Buffers.at(g, 0) == Mm.Buffers.at(m, 0) : MB()}, +op: Yes(Outs(n, i, ps))) -> S.Words.both(n, m, 0, i, Do(ps, g), 0, i):
  match n op:
    case 0n _:
      Unit{}
    case 1n++p +a:
      +j = Gr.U(Nat.add(i, p))
      (Equal.sym(Mu(), Me.Read(Do(ps, g), 0, j), Me.Read(m, 0, j), out(ps, g, m, j, eg, K.and.l(Out(ps, j), Outs(p, i, ps), a))), stay(p, i, ps, g, m, eg, K.and.r(Out(ps, j), Outs(p, i, ps), a)))

# every word of the list is before i
def Before(ps: Puts(), +i: Nat) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Put{k, _}, rest}:
      Nat.is_lt(U32.to_nat(k), i) && Before(rest, i)

def before.out(ps: Puts(), +i: Nat, +j: Nat, +f: Yes(Nu.fits(Nm.n32(), j)), +h: Yes(Before(ps, i)), +l: Yes(Nat.is_le(i, j))) -> Yes(Out(ps, Gr.U(j))):
  match ps h:
    case Nil{} _:
      {==}
    case Con{Put{+k, +x}, +rest} +h0:
      +n = {(%Ar.as.nat(k) : {U32.is_eq(Gr.U(j), _) == False{} : Bool}; H.far.one(U32.to_nat(k), j, Na.to.fits(k), f, K.lt.le.lt(U32.to_nat(k), i, j, K.and.l(Nat.is_lt(U32.to_nat(k), i), Before(rest, i), h0), l))) : {U32.is_eq(Gr.U(j), k) == False{} : Bool}}
      K.and.i(Bool.not(U32.is_eq(Gr.U(j), k)), Out(rest, Gr.U(j)), (%Equal.sym(Bool, U32.is_eq(Gr.U(j), k), False{}, n) : Yes(Bool.not(_)); {==}), before.out(rest, i, j, f, K.and.r(Nat.is_lt(U32.to_nat(k), i), Before(rest, i), h0), l))

# LEMMA: the n words from i on, which are behind all of the list
def before.outs(n: Nat, +i: Nat, +ps: Puts(), +f: Yes(Nu.fits(Nm.n32(), Nat.add(i, n))), +h: Yes(Before(ps, i))) -> Yes(Outs(n, i, ps)):
  match n:
    case 0n:
      {==}
    case 1n++p:
      +f0 = {Nu.fits.le(Nm.n32(), Nat.add(i, p), Nat.add(i, 1n+p), K.le.mono(i, p, 1n+p, K.le.succ(p, p, K.le.refl(p))), f) : Yes(Nu.fits(Nm.n32(), Nat.add(i, p)))}
      K.and.i(Out(ps, Gr.U(Nat.add(i, p))), Outs(p, i, ps), before.out(ps, i, Nat.add(i, p), f0, h, K.le.add(i, p)), before.outs(p, i, ps, f0, h))

def before.le(ps: Puts(), +i: Nat, +k: Nat, +l: Yes(Nat.is_le(i, k)), +h: Yes(Before(ps, i))) -> Yes(Before(ps, k)):
  match ps h:
    case Nil{} _:
      {==}
    case Con{Put{+j, +x}, +rest} +h0:
      K.and.i(Nat.is_lt(U32.to_nat(j), k), Before(rest, k), K.lt.le.lt(U32.to_nat(j), i, k, K.and.l(Nat.is_lt(U32.to_nat(j), i), Before(rest, i), h0), l), before.le(rest, i, k, l, K.and.r(Nat.is_lt(U32.to_nat(j), i), Before(rest, i), h0)))

# The words of control that a turn reads
# --------------------------------------
# those of Dl.Control.kept but for the status and the answer
def Tail(+two: Nat) -> Ck.Spans():
  +o = {Sl.Slice.links(two) : Nat}
  [Ck.Span{16n, 18n}, Ck.Span{35n, 3n}, Ck.Span{39n, 7n}, Ck.Span{50n, Nat.sub(o, 50n)}, Ck.Span{Nat.add(o, 96n), 4n}]

# the list has none of them
def Clear(+ps: Puts()) -> Bool:
  Outs(18n, 16n, ps) && (Outs(3n, 35n, ps) && (Outs(7n, 39n, ps) && Before(ps, 50n)))

def Fits(+two: Nat) -> Data:
  Yes(Nu.fits(Nm.n32(), Nat.add(Sl.Slice.links(two), 100n)))

def links.le(+two: Nat) -> Yes(Nat.is_le(50n, Sl.Slice.links(two))):
  K.le.trans(50n, 128n, Sl.Slice.links(two), {==}, K.le.add(128n, Nat.mul(32n, two)))

def clear.one(+ps: Puts(), +h: Yes(Clear(ps))) -> Yes(Outs(18n, 16n, ps)):
  K.and.l(Outs(18n, 16n, ps), Outs(3n, 35n, ps) && (Outs(7n, 39n, ps) && Before(ps, 50n)), h)

def clear.more(+ps: Puts(), +h: Yes(Clear(ps))) -> Yes(Outs(3n, 35n, ps) && (Outs(7n, 39n, ps) && Before(ps, 50n))):
  K.and.r(Outs(18n, 16n, ps), Outs(3n, 35n, ps) && (Outs(7n, 39n, ps) && Before(ps, 50n)), h)

def clear.two(+ps: Puts(), +h: Yes(Clear(ps))) -> Yes(Outs(3n, 35n, ps)):
  K.and.l(Outs(3n, 35n, ps), Outs(7n, 39n, ps) && Before(ps, 50n), clear.more(ps, h))

def clear.last(+ps: Puts(), +h: Yes(Clear(ps))) -> Yes(Outs(7n, 39n, ps) && Before(ps, 50n)):
  K.and.r(Outs(3n, 35n, ps), Outs(7n, 39n, ps) && Before(ps, 50n), clear.more(ps, h))

def clear.three(+ps: Puts(), +h: Yes(Clear(ps))) -> Yes(Outs(7n, 39n, ps)):
  K.and.l(Outs(7n, 39n, ps), Before(ps, 50n), clear.last(ps, h))

def clear.before(+ps: Puts(), +h: Yes(Clear(ps))) -> Yes(Before(ps, 50n)):
  K.and.r(Outs(7n, 39n, ps), Before(ps, 50n), clear.last(ps, h))

def clear.four(+two: Nat, +ps: Puts(), +f: Fits(two), +h: Yes(Clear(ps))) -> Yes(Outs(Nat.sub(Sl.Slice.links(two), 50n), 50n, ps)):
  +o = Sl.Slice.links(two)
  before.outs(Nat.sub(o, 50n), 50n, ps, (%Equal.sym(Nat, Nat.add(50n, Nat.sub(o, 50n)), o, K.le.sub(50n, o, links.le(two))) : Yes(Nu.fits(Nm.n32(), _)); Nu.fits.le(Nm.n32(), o, Nat.add(o, 100n), K.le.add(o, 100n), f)), clear.before(ps, h))

# n words from the place i behind the links
def clear.link(+two: Nat, +n: Nat, +i: Nat, +ps: Puts(), +f: Fits(two), +l: Yes(Nat.is_le(Nat.add(i, n), 100n)), +h: Yes(Clear(ps))) -> Yes(Outs(n, Nat.add(Sl.Slice.links(two), i), ps)):
  +o = Sl.Slice.links(two)
  before.outs(n, Nat.add(o, i), ps, (%Equal.sym(Nat, Nat.add(Nat.add(o, i), n), Nat.add(o, Nat.add(i, n)), K.add.assoc(o, i, n)) : Yes(Nu.fits(Nm.n32(), _)); Nu.fits.le(Nm.n32(), Nat.add(o, Nat.add(i, n)), Nat.add(o, 100n), K.le.mono(o, Nat.add(i, n), 100n, l), f)), before.le(ps, 50n, Nat.add(o, i), K.le.trans(50n, o, Nat.add(o, i), links.le(two), K.le.add(o, i)), clear.before(ps, h)))

# LEMMA
def tail(+two: Nat, +ps: Puts(), +qs: Puts(), +g: Mm.Buffers, +h: Mm.Buffers, +m: Mm.Buffers, +u: Mm.Buffers, +f: Fits(two), +eg: {Mm.Buffers.at(g, 0) == Mm.Buffers.at(m, 0) : MB()}, +eh: {Mm.Buffers.at(h, 0) == Mm.Buffers.at(u, 0) : MB()}, +cp: Yes(Clear(ps)), +cq: Yes(Clear(qs)), a: Ne.Alls(Tail(two), m, u)) -> Ne.Alls(Tail(two), Do(ps, g), Do(qs, h)):
  (a1, (a2, (a3, (a4, (a5, _))))) = a
  +o = Sl.Slice.links(two)
  (words(18n, 16n, ps, qs, g, h, m, u, eg, eh, clear.one(ps, cp), clear.one(qs, cq), a1), (words(3n, 35n, ps, qs, g, h, m, u, eg, eh, clear.two(ps, cp), clear.two(qs, cq), a2), (words(7n, 39n, ps, qs, g, h, m, u, eg, eh, clear.three(ps, cp), clear.three(qs, cq), a3),
    (words(Nat.sub(o, 50n), 50n, ps, qs, g, h, m, u, eg, eh, clear.four(two, ps, f, cp), clear.four(two, qs, f, cq), a4), (words(4n, Nat.add(o, 96n), ps, qs, g, h, m, u, eg, eh, clear.link(two, 4n, 96n, ps, f, {==}, cp), clear.link(two, 4n, 96n, qs, f, {==}, cq), a5), Unit{})))))

# What holds for the real lane alone: its base, its last word and the spare word
# ------------------------------------------------------------------------------
# LEMMA
def own(+two: Nat, +b: U32, +qs: Puts(), +h: Mm.Buffers, +u: Mm.Buffers, +f: Fits(two), +eh: {Mm.Buffers.at(h, 0) == Mm.Buffers.at(u, 0) : MB()}, +cq: Yes(Clear(qs)), +w: N.Longer(u, Do(qs, h), 1), +eb: S.Control.is(u, G.Reg.base(), b), +t: Ne.Top(Sl.Slice.links(two), u), +c: Ne.Capped(two, b, u)) ->
  Gc.And(S.Control.is(Do(qs, h), G.Reg.base(), b), Gc.And(Ne.Top(Sl.Slice.links(two), Do(qs, h)), Ne.Capped(two, b, Do(qs, h)))):
  +o = Sl.Slice.links(two)
  +s = Do(qs, h)
  ((%Ne.span.at(50n, Nat.sub(o, 50n), u, s, G.Reg.base(), {==}, stay(Nat.sub(o, 50n), 50n, qs, h, u, eh, clear.four(two, qs, f, cq))) : {_ == Some{b} : Mu()}; eb),
    (Ne.top(two, u, s, stay(Nat.sub(o, 50n), 50n, qs, h, u, eh, clear.four(two, qs, f, cq)), t), Ne.capped.of(two, b, u, s, w, Bh.mode.same(two, u, s, stay(1n, Nat.add(o, 49n), qs, h, u, eh, clear.link(two, 1n, 49n, qs, f, {==}, cq))), c)))

# control is as long as before
def do.zero(ps: Puts(), +g: Mm.Buffers) -> {W.Size(Do(ps, g), 0) == W.Size(g, 0) : Mu()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Put{+i, +x}, +rest}:
      Equal.trans(Mu(), W.Size(Sv.Spirv.with_control(Do(rest, g), i, x), 0), W.Size(Do(rest, g), 0), W.Size(g, 0), Fe.size(Do(rest, g), i, x), do.zero(rest, g))
