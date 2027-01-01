# The state that M.Answered lets through, and the turn that leaves a wrong count
# ===============================================================================
#
# A counterexample for Way.at(Way.owner{}) of ./lanes_stay_ways.bend with the old text of Answered of ./lanes_main.bend, which is Was here. In the mode asked the lane may not wait for memory of its own too (At.short is not 2): N.Question.now says so. But in the turn of the first lane the state does not say
# Question.now (N.Said.first), and the old Answered dropped this part. Here are words with both, for which it holds (answered). The memory has 512 pages. Owner.start of ../../Machine/group.bend refuses the pieces, asks again, for 1588 pages
# more in the word 4, and then takes this word for the answer of the host: it writes 1588 as the count of the pages (wrong), and no buffer changed its size (size). So N.Counted is false behind it (not.counted), and N.Loaded with it.
# These are the words that the code reads, not a whole state. That no other clause of the state names At.short here is by reading.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as Sr
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/writes.bend as W
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_real_offer.bend as Re
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/shared/tree.bend as Tr
import ./lanes_jumps_real.bend as Jr
import ./lanes_state.bend as S

def Mu() -> Data:
  Maybe<&2, U32>

# two is 8: the links of the first lane start at 384
def Bs() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 3, Mm.Buffer{1024, Jr.Words([Jr.Spot{4, 8}]), Tr.Tree.none{}}), 1, Mm.Buffer{8388608, Tr.Tree.none{}, Tr.Tree.none{}}), 0, Mm.Buffer{40960, Jr.Words([Jr.Spot{3, 1}, Jr.Spot{4, 512}, Jr.Spot{34, 512},
    Jr.Spot{431, 1}, Jr.Spot{433, 3}, Jr.Spot{438, 18}, Jr.Spot{439, 63}, Jr.Spot{473, 2}]), Tr.Tree.none{}})

def Vs() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{Ma.Two(), 8}, L.Known{G.On(), 1}, L.Known{Ma.Run(), 1}, L.Known{G.Mode(), 3}, L.Known{G.Piece(), Pt.Piece.of(0)}, L.Known{G.Vars(), 4}], Sr.Zeros(90n))

def Was(+two: Nat, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Control.is(bs, 0, 0), M.Few(two, bs)), Gc.And(Hp.Ex(U32, m => Hp.Ex(U32, q => Gc.And(S.Link.is(bs, two, G.At.mode(), m), Gc.And(S.Link.is(bs, two, G.At.short(), q),
    Gc.Alt(Gc.And({U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, {U32.is_eq(q, 2) == False{} : Bool}), N.Pages.said(bs, 1)))))), Hp.Ex(U32, i => Gc.And(S.Link.is(bs, two, G.At.asks(), i), Gc.Alt({i == 0 : U32}, N.Pages.said(bs, i))))))

def answered() -> Was(8n, Bs()):
  (({==}, (1, ({==}, {==}))), ((3, (2, ({==}, ({==}, Inr{(512, ({==}, {==}))})))), (0, ({==}, Inl{{==}}))))

def St.bs(s: Me.St) -> Maybe<&2, Mm.Buffers>:
  match s:
    case Me.St{_, bs}:
      Some{bs}

# the words behind the start of the first lane
def Us() -> Mm.Buffers:
  N.Started.or(Maybe.bind(&2, Me.St, Mm.Buffers, Me.Code.run(G.Group.slice(G.Owner.start()), 0, 0, 0, Vs(), Bs()), s => St.bs(s)), Bs())

# it was right before: also with the answer in the word 34
def counted() -> N.Counted(N.Started(8n, Bs())):
  (512, (8388608, ({==}, ({==}, ({==}, {==})))))

def asks() -> Gc.And(S.Control.is(Us(), 0, 4), S.Control.is(Us(), 4, 1588)):
  ({==}, {==})

def wrong() -> S.Control.is(Us(), 34, 1588):
  {==}

def size() -> {W.Size(Us(), 1) == Some{8388608} : Mu()}:
  {==}

def not.counted(h: N.Counted(Us())) -> Empty:
  (+p, (+n, (a, (b, (_, c))))) = h
  +ep = {K.some.inj(U32, p, 1588, Equal.trans(Mu(), Some{p}, Me.Read(Us(), 0, 34), Some{1588}, Equal.sym(Mu(), Me.Read(Us(), 0, 34), Some{p}, a), wrong())) : {p == 1588 : U32}}
  +en = {K.some.inj(U32, n, 8388608, Equal.trans(Mu(), Some{n}, W.Size(Us(), 1), Some{8388608}, Equal.sym(Mu(), W.Size(Us(), 1), Some{n}, b), size())) : {n == 8388608 : U32}}
  +q = {(%ep : {8388608 == U32.mul(_, 16384) : U32}; %en : {_ == U32.mul(p, 16384) : U32}; c) : {8388608 == U32.mul(1588, 16384) : U32}}
  K.ff(Empty, Equal.cong(U32, Bool, z => U32.is_eq(z, 8388608), U32.mul(1588, 16384), 8388608, Equal.sym(U32, 8388608, U32.mul(1588, 16384), q)))
