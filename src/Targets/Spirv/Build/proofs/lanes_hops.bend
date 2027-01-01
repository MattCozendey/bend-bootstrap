# The turns of a way, hop by hop of Native
# ========================================
#
# Ways.law of ./lanes_ways.bend says where a way ends and what it touches. Here is what each of its turns is, along the run of Native: inside a function, or the jump to the next one (Hops). Ways.hops.law: the way of Ways.law is so. What the
# state asks of the turns on a way (a jump that is sure, a way back from a collection, the forks) follows from it: ./lanes_hops_*.bend.

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/tagged_hop.bend as Tg
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/may_memory.bend as Mz
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/more.bend as Mo
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Code/impl.bend as Cd
import ../../Link/proofs/asked.bend as Ad
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_hop.bend as Hr
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ../../Link/proofs/ruled_ins_walk.bend as Wr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_ways.bend as Wy
import ./lanes_hops_more.bend as Hm

# One turn
# --------

# the turn touches the words of the memory that the rule q lets it, and the words of control that a turn of a function may touch (Owns of ../../Machine/proofs/host/rule.bend)
def Ruled(+q: Ck.Rule, +us: List<&2, U32>, +m: Mm.Buffers) -> Data:
  Gc.And(My.Yes(Mz.Touches.may(q, Su.Turn.touches(us, m))), My.Yes(Qr.Owns(us, m)))

# the turn begins with turns left, as the machine of the model takes each turn (Full of ../../Machine/proofs/host/sure.bend): without one a jump stops the machine, and the rule lets it be
def Alive(+us: List<&2, U32>) -> Data:
  Gc.And(S.Vars.has(us, Ma.Run(), 1), Hp.Ex(U32, l => Gc.And(S.Vars.has(us, Ma.Left(), l), {U32.is_ne(l, 0) == True{} : Bool})))

# a helper has no host
def Alone(ak: Mo.Asks, +host: Bool) -> Bool:
  match ak:
    case Mo.Asks{_, helper, _, _, _}:
      Mo.Then(helper, Bool.not(host))

# The turn of the lane from d and v to d1 and u, and the same turn on the buffers m of the model. us, ws: the variables before and behind it. Both touch the same words and read the same, so the variables are the same. ak: what each of the two turns does beyond its rule
def Both(+q: Ck.Rule, +ak: Mo.Asks, +two: Nat, +us: List<&2, U32>, +m: Mm.Buffers, +ws: List<&2, U32>, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Tr.From(two, us, d), S.Vars.cpu(ws, d1)), Gc.And(Gc.And(Hp.Ex(Mm.Buffers, m2 => N.Turned(two, us, m, ws, m2)), N.Turned(two, us, v, ws, u)), Gc.And(Gc.And({Su.Turn.touches(us, v) == Su.Turn.touches(us, m) : T.Touches()}, Ruled(q, us, m)), Gc.And(Alive(us), Gc.And({Mo.Turn.more(ak, us, m) == True{} : Bool}, {Mo.Turn.more(ak, us, v) == True{} : Bool})))))

# a turn inside a function goes to no other one: no goto at any depth, and no jump at the depth 1, or it is the trap. And behind it the lane is not at the start of a function at the depth 1, or its run is over (Turn.stays)
def Inside(+q: Ck.Rule, +ak: Mo.Asks, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(List<&2, U32>, us => Hp.Ex(Mm.Buffers, m => Hp.Ex(List<&2, U32>, ws => Gc.And(Both(q, ak, two, us, m, ws, d, v, d1, u), Gc.And({Qr.Hop.may(Iq.Host(q), us, m) == True{} : Bool}, {Mo.Turn.stays(ak, us, m) == True{} : Bool})))))

# the instruction at the machine d is the jump how
def Comes.at(how: Isq.How, +q: Ck.Rule, +n: Lr.Nums, +two: U32, +m: Mm.Buffers, d: S.Cpu) -> Data:
  match d:
    case S.Cpu{+pc, +fp, _, _, _}:
      Isq.How.ins(how, n, two, q, m, pc, fp)

# the turn is the jump how
def Jump(+how: Isq.How, +q: Ck.Rule, +ak: Mo.Asks, +n: Lr.Nums, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(List<&2, U32>, us => Hp.Ex(Mm.Buffers, m => Hp.Ex(List<&2, U32>, ws => Gc.And(Both(q, ak, two, us, m, ws, d, v, d1, u), Comes.at(how, q, n, Gr.U(two), m, d)))))

# One hop of Native
# -----------------

# the run is at the start of the function f with the words us, nf steps are left. oks: what the engine answers from here
type Spot is Data:
  Spot{nf: Nat, f: Nt.Fn, us: List<&2, Nt.Wd>, st: I.St, oks: List<&2, Bool>}

def Spot.run(x: Spot, +c: Nt.Ins, +q: Ck.Rule, +ev: I.Env) -> Nt.Res:
  match x:
    case Spot{nf, _, us, st, oks}:
      Hr.HopRun(q, nf, c, us, st, ev, oks)

# the same with the words that the gotos go by
def Spot.tags(x: Spot, +c: Nt.Ins, +q: Ck.Rule, +ev: I.Env) -> Nt.Res:
  match x:
    case Spot{nf, _, us, st, oks}:
      Hr.TagRun(q, nf, c, us, st, ev, oks)

def Spot.code(x: Spot, +c: Nt.Ins, +q: Ck.Rule, +ev: I.Env) -> Data:
  match x:
    case Spot{_, +f, +us, _, _}:
      {Wr.Code(q, f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>}

def Spot.st(x: Spot) -> I.St:
  match x:
    case Spot{_, _, _, st, _}:
      st

def Spot.f(x: Spot) -> Nt.Fn:
  match x:
    case Spot{_, +f, _, _, _}:
      f

def Spot.stop(x: Spot, +ev: I.Env) -> P.Stop:
  match x:
    case Spot{nf, f, us, st, oks}:
      P.Stop{nf, f, us, I.St.nt(st, ev, oks)}

def Spot.begins(x: Spot, +ev: I.Env, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  match x:
    case Spot{_, +f, +us, +st, _}:
      Wy.Begins(ev, st, f, us, z, v)

# the hop ends with the jump how to the start y: by the number of the function, or by a word x. some says if there are words, and by it the operation is jump_one or jump_two (63, 64) or jump (62), and goto_one (66) or goto (65): How.op and How.code of ../../Link/proofs/ruled_ins_step.bend
def Gone(how: Isq.How, y: Spot, +ev: I.Env, +r: Nt.Res) -> Data:
  match how y:
    case Isq.How.jump{+f, +some} Spot{+p, +g, +vs, +t, +oks}:
      Gc.And(Gc.And({f == Cd.Word32.fn{g} : Cd.Word32}, {some == Isq.How.any(vs) : Bool}), {r == Ho.tail(p, g, vs, I.St.nt(t, ev, oks)) : Nt.Res})
    case Isq.How.goto{+x, +some} Spot{+p, +g, +vs, +t, +oks}:
      Gc.And({some == Isq.How.any(vs) : Bool}, {r == Tg.gone(p, x, g, vs, I.St.nt(t, ev, oks)) : Nt.Res})

# the way ends at the start of a function, or inside the last one
def Over(a: Wk.Aim, +x: Spot, +q: Ck.Rule, +ev: I.Env) -> Data:
  match a:
    case Wk.Aim.stop{+g}:
      {Spot.stop(x, ev) == g : P.Stop}
    case _:
      Hp.Ex(Nt.Ins, c => Gc.And(Spot.code(x, c, q, ev), Wr.To(q, a, Spot.run(x, c, q, ev), I.Env.fs(ev))))

# The way as from d and v, which are in the function at x. Each turn is inside, or it is the jump of this hop, and then the next one begins
def Hops(as: Tr.Acts(), +a: Wk.Aim, +q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +two: Nat, +x: Spot, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Over(a, x, q, ev)
    case Con{Tr.Act.host{+w}, rest}:
      Hops(rest, a, q, ak, ev, two, x, d, w)
    case Con{Tr.Act.bulk{+d1, +u}, rest}:
      Hops(rest, a, q, ak, ev, two, x, d1, u)
    case Con{Tr.Act.turn{}, +rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Gc.Alt(Gc.And(Inside(q, ak, two, d, v, d1, u), Hops(rest, a, q, ak, ev, two, x, d1, u)),
        Hp.Ex(Isq.How, how => Hp.Ex(Spot, y => Hp.Ex(Nt.Ins, c => Gc.And(Gc.And(Spot.code(x, c, q, ev), Gone(how, y, ev, Spot.tags(x, c, q, ev))), Gc.And(Gc.And(Jump(how, q, ak, I.Env.n(I.Env.at(ev, Spot.f(x))), two, d, v, d1, u), Spot.begins(y, ev, d1, u)), Hops(rest, a, q, ak, ev, two, y, d1, u)))))))))

# The law
# -------

# each fork of the way is at an address that the rule names
def Forked.in(+as: List<&2, U32>, hs: N.Halfs()) -> Bool:
  match hs:
    case Nil{}:
      True{}
    case Con{N.Half{lo, _}, rest}:
      My.Among(as, lo) && Forked.in(as, rest)

def Forked(as: Maybe<&2, List<&2, U32>>, +hs: N.Halfs()) -> Data:
  match as:
    case None{}:
      Unit
    case Some{+ls}:
      My.Yes(Forked.in(ls, hs))

# as Reaches of ./lanes_ways.bend, and the way is hop by hop that of Native
def Reaches(+w: Wy.Want, +group: Bool, +a: Wk.Aim, +ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +two: Nat, +x: Spot, +nf: Nat, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(Gc.And(Sy.Along(as, bs), Gc.And(Gc.Le(Wy.Turns(bs), Wy.Most(nf, ev)), Wy.Cells(List.length(&2, Tr.Act, as), bs, group, two, zh, vh))), Gc.And(Wy.Far(a, bs), Gc.And(Tr.Track(bs, two, z, v, z2, u, hs),
    Gc.And(Gc.And(Wy.Meets(a, ev, two, z2, u), Gc.And(Hops(bs, a, q, ak, ev, two, x, z, v), Forked(Iq.Forks(q), hs))), Gc.And(Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, two, z, v), Wy.Want.gets(w, a, ev, two, z, v, bs))))))))))

def Aims.all(+l: Nat, +group: Bool, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +nf: Nat, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +oks: List<&2, Bool>) -> Type:
  @+a: Wk.Aim -> @+w: Wy.Want -> Wy.Want.given(w, a, l, ev, f, us, nf, I.St.nt(st, ev, oks), as) -> Wr.To(q, a, Hr.HopRun(q, nf, c, us, st, ev, oks), I.Env.fs(ev)) -> Ad.Asked(ak, q, Ad.Aim.left(a), nf, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev)) -> Reaches(w, group, a, ev, q, ak, ps, Nat.double(I.Env.top(ev)), Spot{nf, f, us, st, oks}, nf, z, v, as, zh, vh)

# LAW, open: Ways.law with Hops. It asks the same, and that the steps of the model do what ak asks (./lanes_hops_more.bend)
def Ways.hops.law() -> Type:
  @+l: Nat -> @+group: Bool -> @+ev: I.Env -> @+st: I.St -> @+f: Nt.Fn -> @+us: Bl.Words() -> @+c: Nt.Ins -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+nf: Nat -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+ps: Bl.Spots() -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() ->
    {I.Env.xs(ev) == Nil{} : Md.Bytes()} -> {Md.Plain(I.Env.most(ev)) == False{} : Bool} -> {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> {Sy.Is.first(l) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> Wy.Marked(q) -> Iq.Runs(I.Env.fs(ev)) -> {Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>} ->
      Wy.Begins(ev, st, f, us, z, v) -> Tr.Track(as, Nat.double(I.Env.top(ev)), z, v, zh, vh, hh) -> Sy.Hosted(as, False{}, l, Nat.double(I.Env.top(ev)), z, v) -> {Sy.Shut(ps, q) == True{} : Bool} -> Hm.Follows.any(ak, q, ev) -> {Alone(ak, Md.Has.host(I.Env.most(ev))) == True{} : Bool} ->
        Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks) & Aims.all(l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, oks)>
