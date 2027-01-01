import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/nat.bend as Ng
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/memory.bend as Mm
import ../../Model/proofs/up.bend as Up
import ../../Model/proofs/room.bend as Rm
import ../../Model/proofs/slice.bend as Sc
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_boots_host.bend as Bh
import ./lanes_done_like.bend as Dl
import ./lanes_done_near.bend as Ne
import ./lanes_done_put.bend as Pt
import ./lanes_done_give.bend as Gi
import ./lanes_done_state.bend as Ds
import ./lanes_done_answer.bend as An
import ./lanes_done_parts.bend as Dp
import ./lanes_done_bytes.bend as By
import ./lanes_done_served.bend as Se

# The input
# =========
#
# For Done.law. The way m asks for an input, and so does the real lane u. LEMMA input: the host puts the bytes xs in both, and all that holds between two steps holds again

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

def Bs() -> Data:
  List<&2, Word(8n)>

# The memory with the bytes
# -------------------------

def New(+m: Mm.Buffers, +b: Mm.Buffer, +a: U32, +xs: Bs()) -> Mm.Buffers:
  Mm.Buffers.with(m, 1, Sv.Spirv.write(xs, Ln.U32.div4(a), b))

def new.as(+m: Mm.Buffers, +b: Mm.Buffer, +a: U32, +xs: Bs(), +k: U32, +n: {U32.is_eq(k, 1) == False{} : Bool}) -> Se.As(New(m, b, a, xs), m, k):
  W.with.other(m, 1, Sv.Spirv.write(xs, Ln.U32.div4(a), b), k, n)

def new.moves(+m: Mm.Buffers, +b: Mm.Buffer, +a: U32, +xs: Bs(), +e: {Mm.Buffers.at(m, 1) == Some{b} : MB()}) -> Se.Moves(m, New(m, b, a, xs)):
  +d = Sv.Spirv.write(xs, Ln.U32.div4(a), b)
  ((new.as(m, b, a, xs, 0, {==}), new.as(m, b, a, xs, 2, {==})), (new.as(m, b, a, xs, 3, {==}),
    Equal.trans(Mu(), W.Size(New(m, b, a, xs), 1), Some{Mm.Buffer.size(d)}, W.Size(m, 1), Equal.cong(MB(), Mu(), x => W.Size.of(x), Mm.Buffers.at(New(m, b, a, xs), 1), Some{d}, W.with.same(m, 1, d)),
      Equal.trans(Mu(), Some{Mm.Buffer.size(d)}, Some{Mm.Buffer.size(b)}, W.Size(m, 1), Equal.cong(U32, Mu(), n => Some{n}, Mm.Buffer.size(d), Mm.Buffer.size(b), Bh.write.size(xs, Ln.U32.div4(a), b)),
        Equal.sym(Mu(), W.Size(m, 1), Some{Mm.Buffer.size(b)}, Equal.cong(MB(), Mu(), x => W.Size.of(x), Mm.Buffers.at(m, 1), Some{b}, e))))))

def old.read(+m: Mm.Buffers, +b: Mm.Buffer, +i: U32, +e: {Mm.Buffers.at(m, 1) == Some{b} : MB()}) -> {Me.Read(m, 1, i) == By.At(b, i) : Mu()}:
  Equal.cong(MB(), Mu(), x => W.Read.at(x, i), Mm.Buffers.at(m, 1), Some{b}, e)

def new.read(+m: Mm.Buffers, +b: Mm.Buffer, +a: U32, +xs: Bs(), +i: U32) -> {Me.Read(New(m, b, a, xs), 1, i) == By.At(Sv.Spirv.write(xs, Ln.U32.div4(a), b), i) : Mu()}:
  old.read(New(m, b, a, xs), Sv.Spirv.write(xs, Ln.U32.div4(a), b), i, W.with.same(m, 1, Sv.Spirv.write(xs, Ln.U32.div4(a), b)))

# a word before the bytes. Or there are none
def new.out(+m: Mm.Buffers, +b: Mm.Buffer, +a: U32, +xs: Bs(), +i: U32, +e: {Mm.Buffers.at(m, 1) == Some{b} : MB()}, h: Gc.Alt({xs == Nil{} : Bs()}, Yes(Nat.is_lt(U32.to_nat(i), U32.to_nat(Ln.U32.div4(a))))), +f: Yes(Nu.fits(Nm.n32(), Nat.add(U32.to_nat(Ln.U32.div4(a)), Up.Cells(xs))))) -> {Me.Read(New(m, b, a, xs), 1, i) == Me.Read(m, 1, i) : Mu()}:
  match h:
    case Inl{+z}:
      %Equal.sym(Bs(), xs, Nil{}, z) : {Me.Read(New(m, b, a, _), 1, i) == Me.Read(m, 1, i) : Mu()}
      Equal.trans(Mu(), Me.Read(New(m, b, a, Nil{}), 1, i), By.At(b, i), Me.Read(m, 1, i), new.read(m, b, a, Nil{}, i), Equal.sym(Mu(), Me.Read(m, 1, i), By.At(b, i), old.read(m, b, i, e)))
    case Inr{+l}:
      +p = U32.to_nat(Ln.U32.div4(a))
      +w = {(%Ar.as.nat(Ln.U32.div4(a)) : {By.At(Sv.Spirv.write(xs, _, b), i) == By.At(b, i) : Mu()}; By.write.out(xs, p, b, i, l, f)) : {By.At(Sv.Spirv.write(xs, Ln.U32.div4(a), b), i) == By.At(b, i) : Mu()}}
      Equal.trans(Mu(), Me.Read(New(m, b, a, xs), 1, i), By.At(Sv.Spirv.write(xs, Ln.U32.div4(a), b), i), Me.Read(m, 1, i), new.read(m, b, a, xs, i), Equal.trans(Mu(), By.At(Sv.Spirv.write(xs, Ln.U32.div4(a), b), i), By.At(b, i), Me.Read(m, 1, i), w, Equal.sym(Mu(), Me.Read(m, 1, i), By.At(b, i), old.read(m, b, i, e))))

# each word is the same in both
def new.both(+m: Mm.Buffers, +u: Mm.Buffers, +b: Mm.Buffer, +c: Mm.Buffer, +a: U32, +xs: Bs(), +i: U32, +e: {Mm.Buffers.at(m, 1) == Some{b} : MB()}, +g: {Mm.Buffers.at(u, 1) == Some{c} : MB()}, +lo: N.Longer(m, u, 1), +sz: B.Same.size(m, u, 1)) -> {Me.Read(New(m, b, a, xs), 1, i) == Me.Read(New(u, c, a, xs), 1, i) : Mu()}:
  +at = {Equal.trans(Mu(), By.At(b, i), Me.Read(m, 1, i), By.At(c, i), Equal.sym(Mu(), Me.Read(m, 1, i), By.At(b, i), old.read(m, b, i, e)), Equal.trans(Mu(), Me.Read(m, 1, i), Me.Read(u, 1, i), By.At(c, i), By.reads(m, u, i, lo, sz), old.read(u, c, i, g))) : {By.At(b, i) == By.At(c, i) : Mu()}}
  Equal.trans(Mu(), Me.Read(New(m, b, a, xs), 1, i), By.At(Sv.Spirv.write(xs, Ln.U32.div4(a), b), i), Me.Read(New(u, c, a, xs), 1, i), new.read(m, b, a, xs, i),
    Equal.trans(Mu(), By.At(Sv.Spirv.write(xs, Ln.U32.div4(a), b), i), By.At(Sv.Spirv.write(xs, Ln.U32.div4(a), c), i), Me.Read(New(u, c, a, xs), 1, i), By.write.same(xs, Ln.U32.div4(a), b, c, i, at), Equal.sym(Mu(), Me.Read(New(u, c, a, xs), 1, i), By.At(Sv.Spirv.write(xs, Ln.U32.div4(a), c), i), new.read(u, c, a, xs, i))))

def new.words(n: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +b: Mm.Buffer, +c: Mm.Buffer, +a: U32, +xs: Bs(), +e: {Mm.Buffers.at(m, 1) == Some{b} : MB()}, +g: {Mm.Buffers.at(u, 1) == Some{c} : MB()}, +lo: N.Longer(m, u, 1), +sz: B.Same.size(m, u, 1)) -> S.Words.both(n, New(m, b, a, xs), 1, 0n, New(u, c, a, xs), 1, 0n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (new.both(m, u, b, c, a, xs, Gr.U(Nat.add(0n, p)), e, g, lo, sz), new.words(p, m, u, b, c, a, xs, e, g, lo, sz))

def new.longer(+m: Mm.Buffers, +u: Mm.Buffers, +b: Mm.Buffer, +c: Mm.Buffer, +a: U32, +xs: Bs(), +e: {Mm.Buffers.at(m, 1) == Some{b} : MB()}, +g: {Mm.Buffers.at(u, 1) == Some{c} : MB()}, +s: Se.Size(New(m, b, a, xs), m, 1), +lo: N.Longer(m, u, 1), +sz: B.Same.size(m, u, 1)) -> N.Longer(New(m, b, a, xs), New(u, c, a, xs), 1):
  (+n, (+en, _)) = lo
  (n, (Equal.trans(Mu(), W.Size(New(m, b, a, xs), 1), W.Size(m, 1), Some{n}, s, en), new.words(U32.to_nat(n), m, u, b, c, a, xs, e, g, lo, sz)))

# The place of the bytes
# ----------------------

def double.lt(q: Nat, p: Nat) -> {Nat.is_lt(Nat.double(q), Nat.double(p)) == Nat.is_lt(q, p) : Bool}:
  match q p:
    case 0n 0n:
      {==}
    case 0n 1n+b:
      {==}
    case 1n+a 0n:
      {==}
    case 1n+a 1n+b:
      double.lt(a, b)

def four.lt(+q: Nat, +p: Nat) -> {Nat.is_lt(Nat.double(Nat.double(q)), Nat.double(Nat.double(p))) == Nat.is_lt(q, p) : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(q)), Nat.double(Nat.double(p))), Nat.is_lt(Nat.double(q), Nat.double(p)), Nat.is_lt(q, p), double.lt(Nat.double(q), Nat.double(p)), double.lt(q, p))

def far(+a: U32, +al: Yes(Ln.U32.fits(a, 3)), +h: {U32.is_lt(a, 8192) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(Ln.U32.div4(a)), 2048n) == False{} : Bool}:
  +q = U32.to_nat(Ln.U32.div4(a))
  +e = {(%Ng.lt.to(a, 8192) : {_ == False{} : Bool}; h) : {Nat.is_lt(U32.to_nat(a), 8192n) == False{} : Bool}}
  +g = {Equal.trans(Nat, U32.to_nat(a), Nat.mul(4n, q), Nat.double(Nat.double(q)), Rm.aligned(a, al), Equal.sym(Nat, Nat.double(Nat.double(q)), Nat.mul(4n, q), Rm.four(q))) : {U32.to_nat(a) == Nat.double(Nat.double(q)) : Nat}}
  Equal.trans(Bool, Nat.is_lt(q, 2048n), Nat.is_lt(Nat.double(Nat.double(q)), 8192n), False{}, Equal.sym(Bool, Nat.is_lt(Nat.double(Nat.double(q)), 8192n), Nat.is_lt(q, 2048n), four.lt(q, 2048n)), (%g : {Nat.is_lt(_, 8192n) == False{} : Bool}; e))

def has.fits(+b: Mm.Buffer, +a: U32, +k: U32, +h: Yes(Sv.Spirv.has(b, a, k))) -> Yes(Ln.U32.fits(a, 3)):
  +al = Ln.U32.fits(a, 3)
  +one = Bool.not(U32.is_lt(Mm.Buffer.size(b), Ln.U32.div4(a)))
  K.and.l(al, one, K.and.l(Bool.and(al, one), Bool.not(U32.is_lt(U32.mul(U32.sub(Mm.Buffer.size(b), Ln.U32.div4(a)), 4), k)), h))

def nil.of(xs: Bs(), e: {List.length(&2, Word(8n), xs) == 0n : Nat}) -> {xs == Nil{} : Bs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Empty.absurd({Con{x, rest} == Nil{} : Bs()}, K.ft(Empty, Equal.cong(Nat, Bool, n => Nat.is_lt(0n, n), 1n+List.length(&2, Word(8n), rest), 0n, e)))

def nil.k(+xs: Bs(), +ek: {U32.to_nat(U32.from_nat(Dp.Len(xs))) == Dp.Len(xs) : Nat}, +k0: {U32.is_lt(0, U32.from_nat(Dp.Len(xs))) == False{} : Bool}) -> {xs == Nil{} : Bs()}:
  +k = U32.from_nat(Dp.Len(xs))
  +z = {K.le.zero(U32.to_nat(k), K.lt.not(0n, U32.to_nat(k), (%Ng.lt.to(0, k) : {_ == False{} : Bool}; k0))) : {U32.to_nat(k) == 0n : Nat}}
  nil.of(xs, Equal.trans(Nat, Dp.Len(xs), U32.to_nat(k), 0n, Equal.sym(Nat, U32.to_nat(k), Dp.Len(xs), ek), z))

# the word i, below the base of the lane, is before the bytes. Or there are none
def place(+b: Mm.Buffer, +a: U32, +n: U32, +xs: Bs(), +i: U32, +li: Yes(Nat.is_lt(U32.to_nat(i), 2048n)), +ek: {U32.to_nat(U32.from_nat(Dp.Len(xs))) == Dp.Len(xs) : Nat}, +sh: {U32.is_lt(n, U32.from_nat(Dp.Len(xs))) == False{} : Bool}, +h: Yes(Sv.Spirv.has(b, a, U32.from_nat(Dp.Len(xs)))), p: Dp.Past(a, n)) ->
  Gc.Alt({xs == Nil{} : Bs()}, Yes(Nat.is_lt(U32.to_nat(i), U32.to_nat(Ln.U32.div4(a))))):
  match p:
    case Inl{+z}:
      Inl{nil.k(xs, ek, (%z : {U32.is_lt(_, U32.from_nat(Dp.Len(xs))) == False{} : Bool}; sh))}
    case Inr{+g}:
      Inr{K.lt.le.lt(U32.to_nat(i), 2048n, U32.to_nat(Ln.U32.div4(a)), li, K.lt.not(U32.to_nat(Ln.U32.div4(a)), 2048n, far(a, has.fits(b, a, U32.from_nat(Dp.Len(xs)), h), g)))}

# The steps of the host
# ---------------------

# how many bytes the input has
def Say(+xs: Bs()) -> Pt.Puts():
  [Pt.Put{4, U32.from_nat(Dp.Len(xs))}]

def Asks(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Ne.Bond(two, Ds.Base(), True{}, False{}, m, u)

# both are as Served says
def Done(+two: Nat, +u: Mm.Buffers, +a: U32, +n: U32, +xs: Bs(), +w: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, w2 => K.P2(K.P2({Sv.Spirv.put(u, a, n, xs) == Some{w2} : MS()}, B.Count.zero(w2)), Ds.Inv(two, Ds.Base(), True{}, True{}, B.Served(w), B.Served(w2)))>

def zero.eq(+ps: Pt.Puts(), +m: Mm.Buffers, +u: Mm.Buffers, +o: Yes(Pt.Out(ps, 0)), +e: Ne.Eqs(m, u, 0)) -> Ne.Eqs(Pt.Do(ps, m), Pt.Do(ps, u), 0):
  Equal.trans(Mu(), Me.Read(Pt.Do(ps, m), 0, 0), Me.Read(m, 0, 0), Me.Read(Pt.Do(ps, u), 0, 0), Pt.do.out(ps, m, 0, o), Equal.trans(Mu(), Me.Read(m, 0, 0), Me.Read(u, 0, 0), Me.Read(Pt.Do(ps, u), 0, 0), e, Equal.sym(Mu(), Me.Read(Pt.Do(ps, u), 0, 0), Me.Read(u, 0, 0), Pt.do.out(ps, u, 0, o))))

# the host says how many
def said(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +a: U32, +xs: Bs(), +f: Ac.Fits(two), +bm: Lo.Big(m), +bu: Lo.Big(u), +m3: S.Control.is(m, 3, a), +u3: S.Control.is(u, 3, a), +bd: Asks(two, m, u)) -> Asks(two, Pt.Do(Say(xs), m), Pt.Do(Say(xs), u)):
  +k = U32.from_nat(Dp.Len(xs))
  Se.next(two, True{}, False{}, Say(xs), m, u, m, u, Ac.link.fits(100n, two, f, {==}), Se.still(m), Se.still(u), Se.bond.longer(two, True{}, False{}, m, u, bd), {==}, {==}, {==}, {==},
    zero.eq(Say(xs), m, u, {==}, Ds.zero.same(two, True{}, False{}, Ds.Base(), m, u, bd)), Unit{},
    Inr{(Gi.eq.of(Pt.Do(Say(xs), m), Pt.Do(Say(xs), u), 4, k, Gi.word(Say(xs), m, 4, k, bm, {==}, {==}), Gi.word(Say(xs), u, 4, k, bu, {==}, {==})), (Gi.eq.of(Pt.Do(Say(xs), m), Pt.Do(Say(xs), u), 3, a, Gi.word(Say(xs), m, 3, a, bm, {==}, m3), Gi.word(Say(xs), u, 3, a, bu, {==}, u3)), Unit{}))}, Inl{{==}}, bd)

# the lane goes on, and may read the word 4
def goes(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +a: U32, +k: U32, +f: Ac.Fits(two), +g: Ds.Ground(m), +m3: S.Control.is(m, 3, a), +u3: S.Control.is(u, 3, a), +m4: S.Control.is(m, 4, k), +u4: S.Control.is(u, 4, k), +m5: S.Control.is(m, 5, 0), +u5: S.Control.is(u, 5, 0), +bd: Asks(two, m, u)) -> Ds.Inv(two, Ds.Base(), True{}, True{}, B.Served(m), B.Served(u)):
  +z = {Se.Zero() : Pt.Puts()}
  +bm = {Ds.ground.big(m, g) : Lo.Big(m)}
  +bu = {Se.bond.big(two, True{}, False{}, m, u, bd) : Lo.Big(u)}
  ((Se.ground.do(z, m, m, Se.still(m), {==}, g), Gi.word(z, m, 0, 0, bm, {==}, {==})),
    Se.next(two, True{}, True{}, z, m, u, m, u, Ac.link.fits(100n, two, f, {==}), Se.still(m), Se.still(u), Se.bond.longer(two, True{}, False{}, m, u, bd), {==}, {==}, {==}, {==},
      Gi.eq.of(B.Served(m), B.Served(u), 0, 0, Gi.word(z, m, 0, 0, bm, {==}, {==}), Gi.word(z, u, 0, 0, bu, {==}, {==})),
      ((Gi.eq.of(B.Served(m), B.Served(u), 5, 0, Gi.word(z, m, 5, 0, bm, {==}, m5), Gi.word(z, u, 5, 0, bu, {==}, u5)), (Gi.eq.of(B.Served(m), B.Served(u), 4, k, Gi.word(z, m, 4, k, bm, {==}, m4), Gi.word(z, u, 4, k, bu, {==}, u4)), Unit{})), Unit{}),
      Inr{(Gi.eq.of(B.Served(m), B.Served(u), 4, k, Gi.word(z, m, 4, k, bm, {==}, m4), Gi.word(z, u, 4, k, bu, {==}, u4)), (Gi.eq.of(B.Served(m), B.Served(u), 3, a, Gi.word(z, m, 3, a, bm, {==}, m3), Gi.word(z, u, 3, a, bu, {==}, u3)), Unit{}))}, Inr{({==}, Gi.word(z, u, 5, 0, bu, {==}, u5))}, bd))

# a word of control does not see the bytes
def new.word(+m: Mm.Buffers, +b: Mm.Buffer, +a: U32, +xs: Bs(), +i: U32) -> {Me.Read(New(m, b, a, xs), 0, i) == Me.Read(m, 0, i) : Mu()}:
  Se.read.as(New(m, b, a, xs), m, 0, i, new.as(m, b, a, xs, 0, {==}))

def new.is(+m: Mm.Buffers, +b: Mm.Buffer, +a: U32, +xs: Bs(), +i: U32, +x: U32, +e: S.Control.is(m, i, x)) -> S.Control.is(New(m, b, a, xs), i, x):
  Equal.trans(Mu(), Me.Read(New(m, b, a, xs), 0, i), Me.Read(m, 0, i), Some{x}, new.word(m, b, a, xs, i), e)

def new.eqs(+m: Mm.Buffers, +u: Mm.Buffers, +b: Mm.Buffer, +c: Mm.Buffer, +a: U32, +xs: Bs(), +i: U32, +e: Ne.Eqs(m, u, i)) -> Ne.Eqs(New(m, b, a, xs), New(u, c, a, xs), i):
  Equal.trans(Mu(), Me.Read(New(m, b, a, xs), 0, i), Me.Read(m, 0, i), Me.Read(New(u, c, a, xs), 0, i), new.word(m, b, a, xs, i), Equal.trans(Mu(), Me.Read(m, 0, i), Me.Read(u, 0, i), Me.Read(New(u, c, a, xs), 0, i), e, Equal.sym(Mu(), Me.Read(New(u, c, a, xs), 0, i), Me.Read(u, 0, i), new.word(u, c, a, xs, i))))

def size.at(+m: Mm.Buffers, +b: Mm.Buffer, +e: {Mm.Buffers.at(m, 1) == Some{b} : MB()}) -> {W.Size(m, 1) == Some{Mm.Buffer.size(b)} : Mu()}:
  Equal.cong(MB(), Mu(), x => W.Size.of(x), Mm.Buffers.at(m, 1), Some{b}, e)

# the host writes the bytes
def written(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +b: Mm.Buffer, +c: Mm.Buffer, +a: U32, +n: U32, +k: U32, +xs: Bs(), +f: Ac.Fits(two), +e: {Mm.Buffers.at(m, 1) == Some{b} : MB()}, +g: {Mm.Buffers.at(u, 1) == Some{c} : MB()}, +ek: {U32.to_nat(U32.from_nat(Dp.Len(xs))) == Dp.Len(xs) : Nat},
  +sh: {U32.is_lt(n, U32.from_nat(Dp.Len(xs))) == False{} : Bool}, +hm: Yes(Sv.Spirv.has(b, a, U32.from_nat(Dp.Len(xs)))), +hu: Yes(Sv.Spirv.has(c, a, U32.from_nat(Dp.Len(xs)))), +p: Dp.Past(a, n), +m3: S.Control.is(m, 3, a), +u3: S.Control.is(u, 3, a), +m4: S.Control.is(m, 4, k), +u4: S.Control.is(u, 4, k), +bd: Asks(two, m, u)) -> Asks(two, New(m, b, a, xs), New(u, c, a, xs)):
  +lo = {Se.bond.longer(two, True{}, False{}, m, u, bd) : N.Longer(m, u, 1)}
  Se.next(two, True{}, False{}, Nil{}, m, u, New(m, b, a, xs), New(u, c, a, xs), Ac.link.fits(100n, two, f, {==}), new.moves(m, b, a, xs, e), new.moves(u, c, a, xs, g),
    new.longer(m, u, b, c, a, xs, e, g, Se.moves.size(m, New(m, b, a, xs), new.moves(m, b, a, xs, e)), lo, Se.bond.size(two, True{}, False{}, m, u, bd)),
    new.out(u, c, a, xs, Ne.Spare(Ds.Base()), g, place(c, a, n, xs, Ne.Spare(Ds.Base()), {==}, ek, sh, hu, p), Rm.fits(c, a, U32.from_nat(Dp.Len(xs)), xs, ek, hu)), {==}, {==}, {==},
    new.eqs(m, u, b, c, a, xs, 0, Ds.zero.same(two, True{}, False{}, Ds.Base(), m, u, bd)), Unit{},
    Inr{(Gi.eq.of(New(m, b, a, xs), New(u, c, a, xs), 4, k, new.is(m, b, a, xs, 4, k, m4), new.is(u, c, a, xs, 4, k, u4)), (Gi.eq.of(New(m, b, a, xs), New(u, c, a, xs), 3, a, new.is(m, b, a, xs, 3, a, m3), new.is(u, c, a, xs, 3, a, u3)), Unit{}))}, Inl{{==}}, bd)
