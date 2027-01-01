import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/host/model.bend as Md
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as St
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/block.bend as Lb
import ../../Link/proofs/control.bend as Ct
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_hop.bend as H
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/layout.bend as Ly
import ../../Link/proofs/ruled_ins_hop.bend as Hr
import ../../Link/proofs/ruled_ins_walk.bend as Wr
import ../../Link/proofs/lane_start.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_quits.bend as Qt
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy

# The way of a lane from the first instruction of a function
# ==========================================================
#
# UNFINISHED: Ways.law is a statement without a proof. It is `follows` of ../../Link/proofs/ruled_ins_turns.bend for the way that a lane really makes: a schedule that it has made since the start of a function f, and one that goes on from it. Turns.law of
# ./lanes_turns.bend comes from it for the calls of a program; the functions of the runtime take it as it is.

# f is no function with a mark, and no scan is open. A lane is never where Rt.scan is after some of its rounds, and a scan that starts beside an open one goes on with that one (../../Link/proofs/scan_rounds.bend)
def Fresh(+f: Nt.Fn, +two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And({Ly.Fn.is_bulk(f) == False{} : Bool}, N.Scan.none(v, two))

# the machine z with the slice v is before the first instruction of f, with the words us and the memory st
def Begins(+ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Ls.Stands(ev, st, v), Gc.And(Fresh(f, Nat.double(I.Env.top(ev)), v), Gc.And(I.Env.pe(ev, v), Hp.Ex(Bool, bank => Hp.Ex(U32, at_f => Gc.And(St.Words(us, I.Env.n(ev), v, 0, Fr.Fp(1n, I.Env.top(ev), bank)), Gc.And(Lr.Place.at(I.Env.n(ev), f, at_f),
    {z == S.Cpu{U32.inc(at_f), Gr.U(Fr.Fp(1n, I.Env.top(ev), bank)), Gr.U(Fr.Alt(1n, I.Env.top(ev), bank)), 1, 4294967295} : S.Cpu})))))))

# it is before the return of the word w, in some function
def Returns(+ev: I.Env, +st: I.St, +w: Nt.Wd, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Bool, bank => Hp.Ex(U32, pc => Hp.Ex(Nt.Fn, f => Hp.Ex(Bl.Words(), us => Hp.Ex(U32, kc => Hp.Ex(Cd.Ref, re => Hp.Ex(List<&2, Cd.Instr>, xs =>
    Gc.And({z == S.Cpu{pc, Gr.U(Fr.Fp(1n, I.Env.top(ev), bank)), Gr.U(Fr.Alt(1n, I.Env.top(ev), bank)), 1, 4294967295} : S.Cpu}, Gc.And(H.SI(I.Env.at(ev, f), H.Low(), bank, us, st, v),
      Gc.And(Lb.Block(Con{Cd.Instr{Ma.Op.return{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{0}}, xs}, I.Env.n(I.Env.at(ev, f)), v, pc, kc), Ct.RefHolds(I.Env.two(ev), re, I.Env.n(I.Env.at(ev, f)), w, v, Fr.Fp(1n, I.Env.top(ev), bank))))))))))))

# the lane is where Native goes. two: the width of a frame
def Meets(a: Wk.Aim, +ev: I.Env, +two: Nat, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  match a:
    case Wk.Aim.stop{P.Stop{_, +f, +us, Nt.State{+m, +gs, +pg, _, _}}}:
      Begins(ev, I.St{m, gs, pg}, f, us, z, v)
    case Wk.Aim.last{+w, Nt.State{+m, +gs, +pg, _, _}}:
      Returns(ev, I.St{m, gs, pg}, w, z, v)
    case Wk.Aim.trap{}:
      Qt.Quits(I.Env.n(ev), two, z, v, Nt.Res.trap{})

# another function comes in one step or more, and the last one is a turn with no mark
def Far(a: Wk.Aim, +bs: Tr.Acts()) -> Data:
  match a:
    case Wk.Aim.stop{_}:
      Gc.And(Gc.Le(1n, List.length(&2, Tr.Act, bs)), {Tr.Ends.turn(bs) == True{} : Bool})
    case Wk.Aim.last{_, _}:
      Unit
    case Wk.Aim.trap{}:
      Unit

# along the schedule as from z and v, or a longer one, and with Says on the way
def Reaches(+a: Wk.Aim, +ev: I.Env, +q: Ck.Rule, +ps: Bl.Spots(), +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts()) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(Sy.Along(as, bs), Gc.And(Far(a, bs), Gc.And(Tr.Track(bs, two, z, v, z2, u, hs),
    Gc.And(Meets(a, ev, two, z2, u), Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, two, z, v)))))))))

# LAW, open. l: the lane; c: the code of f; nf: steps of Native. The lane made the steps as since the start of f. Then Native has some answers oks, the same for all aims: where its run under the rule q goes, there the lane is on the way as, or on one that
# goes on from it. gs: the answers of the host that the walk had
def Ways.law() -> Type:
  @+l: Nat -> @+ev: I.Env -> @+st: I.St -> @+f: Nt.Fn -> @+us: Bl.Words() -> @+c: Nt.Ins -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+nf: Nat -> @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() ->
    {I.Env.xs(ev) == Nil{} : Md.Bytes()} -> {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> {Sy.Is.first(l) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> {Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>} ->
      Begins(ev, st, f, us, z, v) -> Tr.Track(as, Nat.double(I.Env.top(ev)), z, v, zh, vh, hh) -> Sy.Hosted(as, False{}, l, Nat.double(I.Env.top(ev)), z, v) -> {Sy.Shut(ps, q) == True{} : Bool} ->
        Sigma<&2, &1, List<&2, Bool>, oks => @+a: Wk.Aim -> Wr.To(q, a, Hr.HopRun(q, nf, c, us, st, ev, oks), I.Env.fs(ev)) -> Reaches(a, ev, q, ps, Nat.double(I.Env.top(ev)), z, v, as)>
