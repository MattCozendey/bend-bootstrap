# The state lets two lanes owe the two halves of one record, and not the same word
# ================================================================================
#
# A counterexample for Start.law of ./lanes_stay_ways.bend, with N.Echo.now as it is now. Nobody asks for the offer 1000, and it has no value. The half 2 of its record says 3 and the half 3 says 2. The lane 1 owes the half 2 a 2, the lane 2 owes the half 3 a 3.
# N.Echo.now lets each of them through (one, two): it compares no two lanes. In a dispatch that reads the bank 1 the lane 1 writes its word in its first code (now). Then the lane 2 owes a 3, and the other half says 2: N.Echo.now is false for it (not.two), and the state after Start
# has to say it of all lanes. These are the words that the code reads, not a whole state. That no other clause of the state looks at two lanes that owe is by reading, as in ./lanes_touch_twice.bend.
#
# It is true when no two lanes owe the same offer (Sole of ./lanes_touch_record.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as Sr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/lets.bend as L
import ./lanes_jumps_real.bend as Jr
import ./lanes_now.bend as N
import ./lanes_owner_short.bend as Os
import ./lanes_state.bend as S

# two is 8: a slice has 512 words, and the links of the lane l start at 512 l + 384. The record 1000 starts at the word 2000
def Bs() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 3, Mm.Buffer{1024, Jr.Words([Jr.Spot{4, 8}]), Tr.Tree.none{}}), 1, Mm.Buffer{8388608, Jr.Words([Jr.Spot{2002, 3}, Jr.Spot{2003, 2}]), Tr.Tree.none{}}), 0, Mm.Buffer{40960, Jr.Words([Jr.Spot{34, 512},
    Jr.Spot{1000, 8008}, Jr.Spot{1001, 2}, Jr.Spot{1512, 8012}, Jr.Spot{1513, 3}]), Tr.Tree.none{}})

# the word w of control, for which x stands
def Ctl(+bs: Mm.Buffers, +w: U32, +x: U32) -> Data:
  {Me.Read(bs, 0, w) == Some{x} : Maybe<&2, U32>}

def owe() -> Gc.And(Gc.And(Ctl(Bs(), 1000, 8008), Ctl(Bs(), 1001, 2)), Gc.And(Ctl(Bs(), 1512, 8012), Ctl(Bs(), 1513, 3))):
  (({==}, {==}), ({==}, {==}))

# what a lane sees of its own slice, when it owes the word x for the place w
def V(+w: U32, +x: U32) -> Mm.Buffers:
  Mm.Buffers.with(Bs(), 0, Mm.Buffer{512, Jr.Words([Jr.Spot{488, w}, Jr.Spot{489, x}]), Tr.Tree.none{}})

# the lane 1
def one(+t: N.Turn) -> N.Echo.now(t, 1n, 8n, V(8008, 2), Bs(), [Gc.Spot{1000n, 6n}], Nil{}, Nil{}):
  Inr{(1000n, (2, (2, ({==}, ({==}, ((Inl{{==}}, {==}), (Inl{({==}, {==})}, ({==}, Inr{({==}, Inr{{==}})}))))))))}

# the lane 2
def two(+t: N.Turn) -> N.Echo.now(t, 1n, 8n, V(8012, 3), Bs(), [Gc.Spot{1000n, 6n}], Nil{}, Nil{}):
  Inr{(1000n, (3, (3, ({==}, ({==}, ((Inr{{==}}, {==}), (Inl{({==}, {==})}, ({==}, Inl{(({==}, {==}), Inl{{==}})}))))))))}

def Vs() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{G.Base(), 512}, L.Known{Ma.Two(), 8}, L.Known{G.On(), 1}, L.Known{Ma.Run(), 1}, L.Known{G.Me(), 1}, L.Known{G.Bank(), 1}, L.Known{G.Vars(), 4}], Sr.Zeros(90n))

# the words behind Echo of the lane 1
def Us() -> Mm.Buffers:
  N.Started.or(Maybe.bind(&2, Me.St, Mm.Buffers, Me.Code.run(G.Group.slice(G.Echo()), 1, 0, 0, Vs(), Bs()), s => Os.St.bs(s)), Bs())

def now() -> Gc.And(S.Note.is(Us(), 1000n, 2, 2), Gc.And(Ctl(Us(), 1000, 0), Gc.And(Ctl(Us(), 1512, 8012), Ctl(Us(), 1513, 3)))):
  ({==}, ({==}, ({==}, {==})))

def Is(m: Maybe<&2, U32>, +x: U32) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{+y}:
      U32.is_eq(y, x)

# the half 3 is the one that it owes, so the half 2 would have to say 3
def not.half(+i: U32, +x: U32, +e: {Some{3} == Some{x} : Maybe<&2, U32>}, a: {Some{8012} == Some{U32.add(8000, U32.shln(i, 2n))} : Maybe<&2, U32>}, i2: Gc.Alt({i == 2 : U32}, {i == 3 : U32}), h: S.Note.is(Us(), 1000n, U32.sub(5, i), x)) -> Empty:
  match i2:
    case Inl{+q}:
      K.ff(Empty, Equal.sym(Bool, True{}, False{}, Equal.cong(Maybe<&2, U32>, Bool, m => Is(m, 8012), Some{8012}, Some{8008}, (%q : {Some{8012} == Some{U32.add(8000, U32.shln(_, 2n))} : Maybe<&2, U32>}; a))))
    case Inr{+q}:
      K.ff(Empty, Equal.cong(Maybe<&2, U32>, Bool, m => Is(m, 3), Some{2}, Some{3}, (%Equal.sym(U32, 3, x, K.some.inj(U32, 3, x, e)) : {Some{2} == Some{_} : Maybe<&2, U32>}; (%q : S.Note.is(Us(), 1000n, U32.sub(5, _), x); h))))

def not.at(+id: Nat, +i: U32, +x: U32, a: {Some{8012} == Some{U32.add(S.Bytes(id), U32.shln(i, 2n))} : Maybe<&2, U32>}, e: {Some{3} == Some{x} : Maybe<&2, U32>}, i2: Gc.Alt({i == 2 : U32}, {i == 3 : U32}), h: S.Note.is(Us(), id, U32.sub(5, i), x), n: Gc.Spots.has([Gc.Spot{1000n, 6n}], id, S.Record.words())) -> Empty:
  match n:
    case Inl{Tuple{+q, _}}:
      not.half(i, x, e, (%Equal.sym(Nat, 1000n, id, q) : {Some{8012} == Some{U32.add(S.Bytes(_), U32.shln(i, 2n))} : Maybe<&2, U32>}; a), i2, (%Equal.sym(Nat, 1000n, id, q) : S.Note.is(Us(), _, U32.sub(5, i), x); h))
    case Inr{z}:
      z

# LEMMA. The clause is false for the lane 2 behind Start of the lane 1, for any work and any values
def not.two(+t: N.Turn, +ts: List<&2, S.Task>, +said: List<&2, Nat>, h: N.Echo.now(t, 1n, 8n, V(8012, 3), Us(), [Gc.Spot{1000n, 6n}], ts, said)) -> Empty:
  match h:
    case Inl{a}:
      K.ff(Empty, Equal.sym(Bool, True{}, False{}, Equal.cong(Maybe<&2, U32>, Bool, m => Is(m, 8012), Some{8012}, Some{0}, a)))
    case Inr{Tuple{+id, Tuple{+i, Tuple{+x, Tuple{a, Tuple{b, Tuple{Tuple{i2, c}, Tuple{n, _}}}}}}}}:
      not.at(id, i, x, a, b, i2, c, n)
