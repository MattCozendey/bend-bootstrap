import Base
import ../../../../../Shared/proofs/u32_group.bend as Gr
import ../../../Model/impl.bend as Sv
import ../../../Model/shared/memory.bend as Mm
import ../../../Model/shared/proofs/alone.bend as Al
import ../../../Shader/proofs/meaning.bend as Me
import ../writes.bend as W
import ../wait.bend as Wa
import ../wait_host.bend as Wh
import ./low.bend as Lo
import ./one.bend as On

# Control as a dispatch finds it
# ==============================
#
# The host writes the status 0 and the turns t (Fresh of ./one.bend). The other words are as they were.

def Mu() -> Data:
  Maybe<&2, U32>

def same.size(a: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +j: U32, +x: U32, +e: {Mm.Buffers.at(m, 0) == a : Maybe<&2, Mm.Buffer>}) ->
  {W.Size(Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, b => Mm.Buffers.with(m, 0, Sv.Spirv.with_word(b, j, x)), a), m), 0) == W.Size(m, 0) : Mu()}:
  match a:
    case None{}:
      {==}
    case Some{+d}:
      +d2 = Sv.Spirv.with_word(d, j, x)
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 0), Some{d}, e) : {W.Size.of(Mm.Buffers.at(Mm.Buffers.with(m, 0, Sv.Spirv.with_word(d, j, x)), 0)) == W.Size.of(_) : Mu()}
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.with(m, 0, d2), 0), Some{d2}, W.with.same(m, 0, d2)) : {W.Size.of(_) == Some{Mm.Buffer.size(d)} : Mu()}
      %Wh.word.same(x, d, j) : {Some{Mm.Buffer.size(_)} == Some{Mm.Buffer.size(d)} : Mu()}
      Equal.cong(U32, Mu(), y => Some{y}, Mm.Buffer.size(Mm.Buffer.with_word(d, j, Me.Word.of(x))), Mm.Buffer.size(d), W.word.size(d, j, x))

# LEMMA: control is as long as before
def size(+m: Mm.Buffers, +j: U32, +x: U32) -> {W.Size(Sv.Spirv.with_control(m, j, x), 0) == W.Size(m, 0) : Mu()}:
  same.size(Mm.Buffers.at(m, 0), m, j, x, {==})

def fresh.size(+m: Mm.Buffers, +t: Nat) -> {W.Size(On.Fresh(m, t), 0) == W.Size(m, 0) : Mu()}:
  Equal.trans(Mu(), W.Size(On.Fresh(m, t), 0), W.Size(Sv.Spirv.with_control(m, 0, 0), 0), W.Size(m, 0), size(Sv.Spirv.with_control(m, 0, 0), 2, U32.from_nat(t)), size(m, 0, 0))

def back(+s: Nat, +m: Mm.Buffers, +t: Nat, h: {W.Size(On.Fresh(m, t), 0) == Some{Gr.U(s)} : Mu()}) -> {W.Size(m, 0) == Some{Gr.U(s)} : Mu()}:
  Equal.trans(Mu(), W.Size(m, 0), W.Size(On.Fresh(m, t), 0), Some{Gr.U(s)}, Equal.sym(Mu(), W.Size(On.Fresh(m, t), 0), W.Size(m, 0), fresh.size(m, t)), h)

# LEMMA: the turns are there
def turns(+s: Nat, +m: Mm.Buffers, +t: Nat, +r: Wa.Room(s), +h: {W.Size(On.Fresh(m, t), 0) == Some{Gr.U(s)} : Mu()}) -> {Me.Read(On.Fresh(m, t), 0, 2) == Some{U32.from_nat(t)} : Mu()}:
  +m1 = Sv.Spirv.with_control(m, 0, 0)
  +e = {Equal.trans(Mu(), W.Size(m1, 0), W.Size(m, 0), Some{Gr.U(s)}, size(m, 0, 0), back(s, m, t, h)) : {W.Size(m1, 0) == Some{Gr.U(s)} : Mu()}}
  W.there(m1, 0, 2, U32.from_nat(t), On.Fresh(m, t), Wh.puts(m1, 2, U32.from_nat(t), Wa.room.in(m1, 2n, s, r, e, {==}, {==}, {==})))

# LEMMA: the module that control names is the one that it named
def names(+s: Nat, +m: Mm.Buffers, +t: Nat, +x: U32, +r: Wa.Room(s), +h: {W.Size(On.Fresh(m, t), 0) == Some{Gr.U(s)} : Mu()}, g: {Me.Read(On.Fresh(m, t), 0, 1) == Some{x} : Mu()}) -> {Sv.Spirv.control(m, 1) == x : U32}:
  Lo.control(m, 1, x, Equal.trans(Mu(), Me.Read(m, 0, 1), Me.Read(On.Fresh(m, t), 0, 1), Some{x}, Equal.sym(Mu(), Me.Read(On.Fresh(m, t), 0, 1), Me.Read(m, 0, 1), Wh.next.kept(m, U32.from_nat(t), s, 1, r, back(s, m, t, h), {==}, {==})), g))

def settled.of(q: Maybe<&2, Mm.Buffer>) -> {W.Size.of(Al.Settled(q)) == W.Size.of(q) : Mu()}:
  match q:
    case None{}:
      {==}
    case Some{Mm.Buffer{_, _, _}}:
      {==}

# without the marks it is as long
def settled(+m: Mm.Buffers, +b: U32) -> {W.Size(Mm.Buffers.settle(m), b) == W.Size(m, b) : Mu()}:
  Equal.trans(Mu(), W.Size(Mm.Buffers.settle(m), b), W.Size.of(Al.Settled(Mm.Buffers.at(m, b))), W.Size(m, b), Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), z => W.Size.of(z), Mm.Buffers.at(Mm.Buffers.settle(m), b), Al.Settled(Mm.Buffers.at(m, b)), Al.settle.at(m, b)), settled.of(Mm.Buffers.at(m, b)))
