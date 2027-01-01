import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/turns.bend as Tu
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F

# The model follows the lane, and the way of the lane is longer
# =============================================================
#
# Follow.law of ./lanes_follow.bend asks that the model is good to the end of the way. Here it may be good for fewer steps: it follows the lane so far. k, ts, gs, xs and m are the same for each number of steps

# the last side is a step of the model
def Solid(ss: F.Sides()) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{F.Side.rest{_}, Nil{}}:
      Empty
    case Con{_, rest}:
      Solid(rest)

# the first j steps of the model from a on are the front of the way as. as2: the acts behind it. waits: an answer of the host waits at the start
def Cuts.at(+j: Nat, +a: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(F.Sides(), ss => Hp.Ex(Tr.Acts(), as2 => Hp.Ex(Bool, last => Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Gc.And(Gc.And({List.append(&2, Tr.Act, F.Lane.acts(ss), as2) == as : Tr.Acts()}, {F.Model.steps(ss) == j : Nat}),
    Gc.And(Solid(ss), F.Par(ss, two, most, waits, last, a, d, v, Mk.Steps(j, a, most), d1, u))))))))

def Cuts(+j: Nat, +a: Md.Cfg, +two: Nat, +most: U32, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Cuts.at(j, a, two, most, False{}, as, d, v)

# LAW, proven in ./lanes_follow_cut_law.bend. The names as in Follow.law
def Follow.cut.law() -> Type:
  @+two: Nat -> @+most: U32 -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+as: Tr.Acts() -> @+d2: S.Cpu -> @+w: Mm.Buffers -> @+hs: N.Halfs() -> @+x: List<&2, Word(8n)> -> @+qs: Md.Bytes() ->
    {U32.to_nat(Gr.U(two)) == two : Nat} -> {Md.Plain(most) == False{} : Bool} -> F.Starts(two, most, v) -> Tr.Track(as, two, d, v, d2, w, hs) -> F.Hosted(as, False{}, most, two, d, v) -> @+group: Bool ->
      Sigma<&2, &1, Nat, k => Sigma<&2, &1, Su.Rounds(), ts => Sigma<&2, &1, List<&2, Maybe<&2, Nat>>, gs => Sigma<&2, &1, Md.Bytes(), xs => Sigma<&2, &1, Mm.Buffers, m => F.Begin(v, m) &
        @+q: Qr.Rule -> @+j: Nat -> {Tu.is_bad(Qr.Steps(q, j, F.From(d, two, m, ts, gs, xs, Con{x, qs}), most)) == False{} : Bool} ->
          Gc.Alt(Cuts(j, F.From(d, two, m, ts, gs, xs, Con{x, qs}), two, most, as, d, v),
            Hp.Ex(Nat, i => Gc.And({j == Nat.add(k, 1n+i) : Nat}, F.Goes.on(group, k, 1n+i, F.From(d, two, m, ts, gs, xs, Con{x, qs}), two, most, as, d, v, d2, w))))>>>>>
