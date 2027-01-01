# The state lets a lane owe another word than that of the value
# =============================================================
#
# A counterexample for Start.law of ./lanes_stay_ways.bend, with the old text of N.Echo.now, which is Was here. The offer 1000 has a value: both halves of its record say 2 (said). The first lane still owes the half 2 of this record, and the word that it owes is 3: no value.
# Was and N.Echo.first let this through (owes, first): nobody has an offer with this number open, and that no value was said is not asked. Echo of ../../Machine/group.bend, in the first code of a dispatch, writes the 3 (now). Then the half 2 says 3,
# and no lane owes a 2 for it: N.Word.comes of N.Said.now is false (not.said). These are the words that the code reads, not a whole state. That no other clause of the state looks at the owed word is by reading.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as Sr
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as L
import ./lanes_again_now.bend as An
import ./lanes_jumps_real.bend as Jr
import ./lanes_now.bend as N
import ./lanes_owner_short.bend as Os
import ./lanes_state.bend as S

def Mu() -> Data:
  Maybe<&2, U32>

# two is 8: the links of the first lane start at 384. The record 1000 starts at the word 2000
def Bs() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 3, Mm.Buffer{1024, Jr.Words([Jr.Spot{4, 8}]), Tr.Tree.none{}}), 1, Mm.Buffer{8388608, Jr.Words([Jr.Spot{2002, 2}, Jr.Spot{2003, 2}]), Tr.Tree.none{}}), 0, Mm.Buffer{40960, Jr.Words([Jr.Spot{34, 512},
    Jr.Spot{431, 7}, Jr.Spot{488, 8008}, Jr.Spot{489, 3}]), Tr.Tree.none{}})

def Vs() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{Ma.Two(), 8}, L.Known{G.On(), 1}, L.Known{Ma.Run(), 1}, L.Known{G.Bank(), 1}, L.Known{G.Vars(), 4}], Sr.Zeros(90n))

def said() -> Gc.And(N.Word.comes(Bs(), 8n, 7, 0n, 1000n, 2, 2), N.Word.comes(Bs(), 8n, 7, 0n, 1000n, 3, 2)):
  (Inl{{==}}, Inl{{==}})

# N.Echo.now as it was
def Was(+t: N.Turn, +o: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +ts: List<&2, S.Task>, +said: List<&2, Nat>) -> Data:
  Gc.Alt(S.Link.is(v, two, G.At.echo(), 0), Hp.Ex(Nat, id => Hp.Ex(U32, i => Hp.Ex(U32, x => Gc.And(S.Link.is(v, two, G.At.echo(), U32.add(S.Bytes(id), U32.shln(i, 2n))), Gc.And(S.Link.is(v, two, U32.inc(G.At.echo()), x),
    Gc.And(Gc.Alt({i == 2 : U32}, {i == 3 : U32}), Gc.And(Gc.Spots.has(notes, id, S.Record.words()), Gc.And(S.Yes(Bool.not(S.Nats.has(S.Tasks.owns(ts), id))),
      Gc.Alt(Gc.And({x == 3 : U32}, Gc.Alt(S.Yes(Bool.not(S.Nats.has(N.Tasks.open(ts), id))), N.Taken(t, o, bs, id))),
        Gc.Alt(S.Yes(S.Nats.has(said, id)), S.Yes(Bool.not(S.Nats.has(S.Tasks.wants(ts), id))))))))))))))

def owes(+t: N.Turn) -> Was(t, 0n, 8n, Bs(), Bs(), [Gc.Spot{1000n, 6n}], Nil{}, [1000n]):
  Inr{(1000n, (2, (3, ({==}, ({==}, (Inl{{==}}, (Inl{({==}, {==})}, ({==}, Inl{({==}, Inl{{==}})}))))))))}

def first() -> N.Echo.first(0n, Bs(), 8n, 0):
  Inr{(1000n, {==})}

# the words behind Echo
def Us() -> Mm.Buffers:
  N.Started.or(Maybe.bind(&2, Me.St, Mm.Buffers, Me.Code.run(G.Group.slice(G.Echo()), 0, 0, 0, Vs(), Bs()), s => Os.St.bs(s)), Bs())

def now() -> Gc.And(S.Note.is(Us(), 1000n, 2, 3), S.Link.is(Us(), 8n, G.At.echo(), 0)):
  ({==}, {==})

# what the lane l owes, as the code finds it
def Owed(+l: Nat) -> Mu():
  Me.Read(Us(), 0, U32.add(Gr.U(Nat.mul(l, 512n)), U32.add(384, 104)))

def Is(m: Mu(), +x: U32) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{y}:
      U32.is_eq(y, x)

def Nobody(k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++p:
      Bool.not(Is(Owed(p), 8008)) && Nobody(p)

def nobody() -> {Nobody(64n) == True{} : Bool}:
  {==}

def less(p: Nat, l: Nat, h: {Nat.is_le(l, p) == True{} : Bool}, n: {Nat.is_eq(p, l) == False{} : Bool}) -> {Nat.is_le(1n+l, p) == True{} : Bool}:
  match p l h n:
    case 0n 0n h n:
      K.ft({Nat.is_le(1n, 0n) == True{} : Bool}, n)
    case 0n 1n++m h n:
      K.ff({Nat.is_le(2n+m, 0n) == True{} : Bool}, h)
    case 1n++q 0n h n:
      K.le.of_zero(q)
    case 1n++q 1n++m h n:
      less(q, m, h, n)

def not.owed(q: Bool, +p: Nat, +l: Nat, e: {Nat.is_eq(p, l) == q : Bool}, +le: {Nat.is_le(l, p) == True{} : Bool}, +n: {Nobody(1n+p) == True{} : Bool}, +h: {Owed(l) == Some{8008} : Mu()}, next: {Nat.is_le(1n+l, p) == True{} : Bool} -> {Nobody(p) == True{} : Bool} -> Empty) -> Empty:
  match q:
    case True{}:
      +f = {(%K.eq.nat(p, l, e) : {Bool.not(Is(Owed(_), 8008)) == True{} : Bool}; K.and.l(Bool.not(Is(Owed(p), 8008)), Nobody(p), n)) : {Bool.not(Is(Owed(l), 8008)) == True{} : Bool}}
      K.ff(Empty, (%h : {Bool.not(Is(_, 8008)) == True{} : Bool}; f))
    case False{}:
      next(less(p, l, le, e), K.and.r(Bool.not(Is(Owed(p), 8008)), Nobody(p), n))

def none(k: Nat, +l: Nat, +le: {Nat.is_le(1n+l, k) == True{} : Bool}, n: {Nobody(k) == True{} : Bool}, +h: {Owed(l) == Some{8008} : Mu()}) -> Empty:
  match k le n:
    case 0n le n:
      K.ff(Empty, le)
    case 1n++p le +n:
      not.owed(Nat.is_eq(p, l), p, l, {==}, le, n, h, a => b => none(p, l, a, b, h))

def not.said(h: N.Word.comes(Us(), 8n, 7, 0n, 1000n, 2, 2)) -> Empty:
  match h:
    case Inl{a}:
      K.ff(Empty, Equal.cong(Mu(), Bool, m => Is(m, 2), Me.Read(Us(), 1, 2002), Some{2}, a))
    case Inr{Tuple{_, Tuple{+l, Tuple{_, Tuple{+le, Tuple{_, Tuple{Tuple{+v, Tuple{+vw, +x}}, _}}}}}}}:
      none(64n, l, le, nobody(), An.raw(8n, l, Us(), v, 104n, 8008, {==}, vw, x))
