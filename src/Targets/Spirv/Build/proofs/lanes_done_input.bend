import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/memory.bend as Mm
import ../../Model/proofs/up.bend as Up
import ../../Model/proofs/room.bend as Rm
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
