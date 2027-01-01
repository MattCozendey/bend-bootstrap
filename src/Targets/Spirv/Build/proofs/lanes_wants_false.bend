# Where the law Wants.at of ./lanes_lane_named.bend was false
# ===========================================================
#
# The first lane asks the host for memory: its mode goes from none to asked, and nothing else of these words changes. Two states that Called.at let in have no state behind this. It lets them in no longer: see Less.now of ./lanes_now.bend, and Live of ./lanes_lane_call.bend:
#
#   less   the word At.less is 33. A shift by it is a shift by 1, so the lane asks. But Asked.now wants at most 5 there
#   done   the lane is at its last call, and the variable Aged is 1. So Soon and Bare hold, and the lane asks. But Done.mode lets in only the modes none and new there
#
#   many   what the lane writes for 64 lanes and the word 33: 31 pieces, so it does ask

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/group.bend as G
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_now.bend as N
import ./lanes_state.bend as S

def many() -> {Me.Bin.eval(Sh.Bin.shr{}, 63, U32.and(33, 31)) == Some{31} : Maybe<&2, U32>}:
  {==}

def some(+n: U32, +m: Maybe<&2, U32>, +a: {m == Some{33} : Maybe<&2, U32>}, +b: {m == Some{n} : Maybe<&2, U32>}) -> {33 == n : U32}:
  Equal.cong(Maybe<&2, U32>, U32, x => Maybe.default(&2, U32, x, 33), Some{33}, Some{n}, Equal.trans(Maybe<&2, U32>, Some{33}, m, Some{n}, Equal.sym(Maybe<&2, U32>, m, Some{33}, a), b))

def less(+bs: Mm.Buffers, +two: Nat, +l: S.Link.is(bs, two, G.At.less(), 33), h: N.Asked.now(bs, two, G.Mode.asked())) -> Empty:
  match h:
    case Inl{e}:
      K.ft(Empty, e)
    case Inr{(_, (+n, (_, ((_, +b), (_, (_, +le))))))}:
      K.ff(Empty, (%Equal.sym(U32, 33, n, some(n, S.Link(bs, two, G.At.less()), l, b)) : {Nat.is_le(U32.to_nat(_), 5n) == True{} : Bool}; le))

def other(+m: U32, +x: U32, +t: {U32.is_eq(m, m) == True{} : Bool}, +n: {U32.is_eq(m, x) == False{} : Bool}, e: {m == x : U32}) -> Empty:
  K.ft(Empty, Equal.trans(Bool, True{}, U32.is_eq(m, m), False{}, Equal.sym(Bool, U32.is_eq(m, m), True{}, t), (%Equal.sym(U32, m, x, e) : {U32.is_eq(m, _) == False{} : Bool}; n)))

def done.of(a: Gc.Alt({G.Mode.asked() == G.Mode.none() : U32}, {G.Mode.asked() == G.Mode.new() : U32})) -> Empty:
  match a:
    case Inl{e}:
      other(G.Mode.asked(), G.Mode.none(), {==}, {==}, e)
    case Inr{e}:
      other(G.Mode.asked(), G.Mode.new(), {==}, {==}, e)

def done(+own: Maybe<&2, S.Own>, +h: S.Hand, +v: Fl.Val, +es: List<&2, S.Entry>, +ts: List<&2, S.Task>, a: N.Done.mode(Con{S.Task{own, h, S.Point.call{Ss.Call.done{v}}, es}, ts}, G.Mode.asked())) -> Empty:
  done.of(a)
