# Ways.hops.law, from its parts
# =============================
#
# The proof of Ways.hops.law of ./lanes_hops.bend from top to bottom. LEMMA beside.law is the more general Ways.beside.law, with the order of the forks beside the steps of the model and with the arrays of a helper. It takes what is not yet shown as premises, each with its name:
#
#   Start.law   the machine From of ./lanes_follow.bend is at the start of the function, and the lane knows what it has to (Inv)
#   Meet.law    a path of n steps and the way of the lane go together: Joined
#   Bound.law   the number of the turns
#   Far.law     a way to the start of a function ends with a turn
#   Track.law   the way as a walk of the lane, and its forks
#   Said.law    what each step says and touches
#   Gets.law    what the one who asks for the way wants beyond it
#   Flat.law    the arrays of a helper
#   Good.law    the answers of the host on the way are those of the model
#   Falls.law   of ./lanes_hops_walk.bend: where the run falls, the lane says the trap
#
# The walk itself is ./lanes_hops_walk.bend.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_grows.bend as Cg
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/tagged_hop.bend as Tg
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/asked.bend as Ad
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_hop.bend as H
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_hop.bend as Hr
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ../../Link/proofs/ruled_ins_turns.bend as Itq
import ../../Link/proofs/ruled_ins_walk.bend as Wr
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/more.bend as Mo
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/turns.bend as Tu
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ./lanes_block.bend as Bl
import ./lanes_follow.bend as F
import ./lanes_follow_cut.bend as Cu
import ./lanes_follow_cut_law.bend as Cl
import ./lanes_follow_gift.bend as Gf
import ./lanes_framed.bend as Fd
import ./lanes_grow_break.bend as Gb
import ./lanes_hops.bend as Ho
import ./lanes_hops_flat.bend as Fa
import ./lanes_hops_more.bend as Hm
import ./lanes_hops_step.bend as Hq
import ./lanes_hops_walk.bend as Hw
import ./lanes_now.bend as N
import ./lanes_sent.bend as Se
import ./lanes_says.bend as Sy
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy

# The machine at the start
# ------------------------

def One() -> List<&2, Word(8n)>:
  Nil{}

def Reqs() -> Md.Bytes():
  Con{One(), Nil{}}

# the environment of the model: other inputs, and one request
def Env(+ev: I.Env, +xs: Md.Bytes()) -> I.Env:
  Hm.Env.streams(ev, xs, Reqs())

def From(+ev: I.Env, +d: S.Cpu, +m: Mm.Buffers, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes()) -> Md.Cfg:
  F.From(d, Hq.Two(ev), m, ts, gs, xs, Reqs())

# LAW, open, MINE
def Start.law() -> Type:
  @+ev: I.Env -> @+st: I.St -> @+f: Nt.Fn -> @+us: Bl.Words() -> @+c: Nt.Ins -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+q: Ck.Rule -> @+m: Mm.Buffers -> @+ts: Su.Rounds() -> @+gs: List<&2, Maybe<&2, Nat>> -> @+xs: Md.Bytes() ->
    {Md.Plain(I.Env.most(ev)) == False{} : Bool} -> {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> Wy.Marked(q) -> Iq.Runs(I.Env.fs(ev)) -> {Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>} -> Wy.Begins(ev, st, f, us, d, v) -> F.Begin(v, m) -> F.Meets(Hq.Two(ev), I.Env.most(ev), False{}, From(ev, d, m, ts, gs, xs), d, v) ->
      Gc.And(Gc.And(Wr.Fit(q, Env(ev, xs), m), {Wr.Code(q, f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>}), Gc.And(H.Comes(f, us, Env(ev, xs), H.Low(), st, m, gs, From(ev, d, m, ts, gs, xs)), Hq.Inv(ev, False{}, v, From(ev, d, m, ts, gs, xs))))

# LAW, open, MINE: the way may begin
def Ready.law() -> Type:
  @+ev: I.Env -> @+st: I.St -> @+f: Nt.Fn -> @+us: Bl.Words() -> @+d: S.Cpu -> @+v: Mm.Buffers -> Wy.Begins(ev, st, f, us, d, v) -> Gc.And({U32.to_nat(Gr.U(Hq.Two(ev))) == Hq.Two(ev) : Nat}, F.Starts(Hq.Two(ev), I.Env.most(ev), v))

# What the cut of the way says, with q the rule of a hop
# ------------------------------------------------------

def Cut(+ev: I.Env, +q: Ck.Rule, +group: Bool, +k: Nat, +c: Md.Cfg, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Type:
  @+j: Nat -> {Tu.is_bad(Qr.Steps(Iq.Hop(q), j, c, I.Env.most(ev))) == False{} : Bool} ->
    Gc.Alt(Cu.Cuts(j, c, Hq.Two(ev), I.Env.most(ev), as, d, v), Hp.Ex(Nat, i => Gc.And({j == Nat.add(k, 1n+i) : Nat}, F.Goes.on(group, k, 1n+i, c, Hq.Two(ev), I.Env.most(ev), as, d, v, d2, w))))

def Path(+ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +a: Wk.Aim, x: Ho.Spot, +b: Nt.Ins, +n: Nat, +c: Md.Cfg) -> Data:
  match x:
    case Ho.Spot{+nf, +f, +us, +st, +oks}:
      Hm.Path(n, ak, q, a, ev, nf, f, b, us, st, oks, c)

# The path of Native and the way of the lane over the same n steps from c. bs: the acts
def Joined(+ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +a: Wk.Aim, +x: Ho.Spot, +b: Nt.Ins, +n: Nat, +bs: Tr.Acts(), +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(F.Sides(), ss => Hp.Ex(Bool, last => Gc.And(Gc.And({F.Lane.acts(ss) == bs : Tr.Acts()}, {F.Model.steps(ss) == n : Nat}), Gc.And(Path(ev, q, ak, a, x, b, n, c),
    Gc.And(Gc.And(Cu.Solid(ss), F.Par(ss, Hq.Two(ev), I.Env.most(ev), False{}, last, c, d, v, Mk.Steps(n, c, I.Env.most(ev)), d2, w)), F.Hosted(bs, False{}, I.Env.most(ev), Hq.Two(ev), d, v))))))

# behind the first n acts, each answer comes to a lane that asks for pages: none comes of itself
def Late(bs: Tr.Acts(), +n: Nat, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Tr.Act.host{+w}, rest}:
      Gc.And(Bool.pick(Data, Sy.Is.old(n), Unit, S.Control.is(v, 0, 4)), Late(rest, Nat.sub(n, 1n), two, d, w))
    case Con{Tr.Act.bulk{+d1, +u}, rest}:
      Late(rest, Nat.sub(n, 1n), two, d1, u)
    case Con{Tr.Act.turn{}, rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs), Late(rest, Nat.sub(n, 1n), two, d1, u)))))

def Met(+ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +a: Wk.Aim, +x: Ho.Spot, +b: Nt.Ins, +n: Nat, +bs: Tr.Acts(), +group: Bool, +as: Tr.Acts(), +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Data:
  Gc.And(Joined(ev, q, ak, a, x, b, n, bs, c, d, v, d2, w), Gc.And(Sy.Along(as, bs), Gc.And(Wy.Cells(List.length(&2, Tr.Act, as), bs, group, Hq.Two(ev), zh, vh), Late(bs, List.length(&2, Tr.Act, as), Hq.Two(ev), d, v))))

# LAW, open, MINE: the steps of a path are not bad under the rule of a hop, so the cut says what the lane does. Behind the way, the model does not end, and it has not said a request (3)
def Meet.law() -> Type:
  @+ev: I.Env -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+a: Wk.Aim -> @+x: Ho.Spot -> @+b: Nt.Ins -> @+n: Nat -> @+group: Bool -> @+k: Nat -> @+c: Md.Cfg -> @+as: Tr.Acts() -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+zh: S.Cpu -> @+vh: Mm.Buffers ->
    F.Hosted(as, False{}, I.Env.most(ev), Hq.Two(ev), d, v) -> Cut(ev, q, group, k, c, as, d, v, zh, vh) -> Path(ev, q, ak, a, x, b, n, c) ->
      Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, d2 => Hp.Ex(Mm.Buffers, w => Met(ev, q, ak, a, x, b, n, bs, group, as, c, d, v, zh, vh, d2, w))))

# What the way gives
# ------------------

# LAW, open, MINE: Turns counts no answer, and Wy.Most is the larger number
def Bound.law() -> Type:
  @+ev: I.Env -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+a: Wk.Aim -> @+x: Ho.Spot -> @+b: Nt.Ins -> @+n: Nat -> @+nf: Nat -> @+bs: Tr.Acts() -> @+c: Md.Cfg -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+d2: S.Cpu -> @+w: Mm.Buffers ->
    Joined(ev, q, ak, a, x, b, n, bs, c, d, v, d2, w) -> Gc.Le(n, Itq.Most(nf, Wr.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev))) -> Gc.Le(Wy.Turns(bs), Wy.Most(nf, ev))

# LAW, open, HOPS: the last step of a path to another start is a jump, and that is a turn
def Far.law() -> Type:
  @+ev: I.Env -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+a: Wk.Aim -> @+x: Ho.Spot -> @+b: Nt.Ins -> @+n: Nat -> @+bs: Tr.Acts() -> @+c: Md.Cfg -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+d2: S.Cpu -> @+w: Mm.Buffers ->
    Joined(ev, q, ak, a, x, b, n, bs, c, d, v, d2, w) -> Hm.Ends(a, ev, q, n, c) -> Wy.Far(a, bs)

# LAW, open, MINE: Ruled of each turn says that the address of a fork is one that the rule names
def Track.law() -> Type:
  @+ev: I.Env -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+a: Wk.Aim -> @+x: Ho.Spot -> @+b: Nt.Ins -> @+n: Nat -> @+bs: Tr.Acts() -> @+c: Md.Cfg -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+d2: S.Cpu -> @+w: Mm.Buffers ->
    Joined(ev, q, ak, a, x, b, n, bs, c, d, v, d2, w) -> Hq.Inv(ev, False{}, v, c) -> Hp.Ex(N.Halfs(), hs => Gc.And(Tr.Track(bs, Hq.Two(ev), d, v, d2, w, hs), Ho.Forked(Iq.Forks(q), hs)))

# LAW, open, MINE
def Said.law() -> Type:
  @+ev: I.Env -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+ps: Bl.Spots() -> @+a: Wk.Aim -> @+x: Ho.Spot -> @+b: Nt.Ins -> @+n: Nat -> @+bs: Tr.Acts() -> @+as: Tr.Acts() -> @+c: Md.Cfg -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+d2: S.Cpu -> @+w: Mm.Buffers ->
    {Sy.Shut(ps, q) == True{} : Bool} -> Sy.Along(as, bs) -> Late(bs, List.length(&2, Tr.Act, as), Hq.Two(ev), d, v) -> Joined(ev, q, ak, a, x, b, n, bs, c, d, v, d2, w) -> Hq.Inv(ev, False{}, v, c) -> Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, Hq.Two(ev), d, v)

# LAW, open: Want.clear is with the session that has Clear, Counted is MINE
def Gets.law() -> Type:
  @+l: Nat -> @+ev: I.Env -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+a: Wk.Aim -> @+want: Wy.Want -> @+nf: Nat -> @+f: Nt.Fn -> @+us: Bl.Words() -> @+st: I.St -> @+oks: List<&2, Bool> -> @+b: Nt.Ins -> @+n: Nat -> @+bs: Tr.Acts() -> @+as: Tr.Acts() -> @+c: Md.Cfg -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+d2: S.Cpu -> @+w: Mm.Buffers ->
    Wy.Want.given(want, a, l, ev, f, us, nf, I.St.nt(st, ev, oks), as) -> Sy.Along(as, bs) -> Joined(ev, q, ak, a, Ho.Spot{nf, f, us, st, oks}, b, n, bs, c, d, v, d2, w) -> Hq.Inv(ev, False{}, v, c) -> Wy.Want.gets(want, a, ev, Hq.Two(ev), d, v, bs)

# The answers
# -----------

# LAW, open, MINE: each answer on the way gives what it can, so each answer of the model does. Behind the way Quiet says it (lots)
def Good.law() -> Type:
  @+ev: I.Env -> @+q: Ck.Rule -> @+most: U32 -> @+group: Bool -> @+k: Nat -> @+c: Md.Cfg -> @+as: Tr.Acts() -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+zh: S.Cpu -> @+vh: Mm.Buffers ->
    {Md.Plain(I.Env.most(ev)) == False{} : Bool} -> {Md.Has.host(I.Env.most(ev)) == True{} : Bool} -> {U32.is_lt(most, 65536) == True{} : Bool} -> Hq.Inv(ev, False{}, v, c) -> F.Hosted(as, False{}, I.Env.most(ev), Hq.Two(ev), d, v) -> Cut(ev, q, group, k, c, as, d, v, zh, vh) -> Wy.Gives(as, most, Hq.Two(ev), d, v) -> Hm.Gave(q, most, I.Env.most(ev), c)

# What an aim gets, as a law that holds for the order of the forks and for the arrays at once
# --------------------------------------------------------------------------------------------

# the frames that Native makes on the way, or none asked
def Lists() -> Data:
  Maybe<&2, List<&2, Nat>>

# what Runs of ./lanes_hops_more.bend says of the n steps beside the path
def Tells(+x: Lists(), +q: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +st: I.St, +n: Nat, +c: Md.Cfg) -> Data:
  Gc.And(Fd.Ordered(x, I.Env.n(ev), Se.Frames(n, c, I.Env.most(ev))), Gc.And(Hm.Ends(a, ev, q, n, c), Hm.Arrays(a, ev, st, n, c)))

# the acts bs of the lane from d and v are beside steps of the model, and what these push is in the order of x
def Beside(+x: Lists(), +ev: I.Env, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +bs: Tr.Acts(), +d2: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(F.Sides(), ss => Hp.Ex(Md.Cfg, c => Hp.Ex(Md.Cfg, c2 => Hp.Ex(Bool, last => Gc.And({bs == F.Lane.acts(ss) : Tr.Acts()}, Gc.And(F.Par(ss, two, I.Env.most(ev), False{}, last, c, d, v, c2, d2, w), Fd.Ordered(x, I.Env.n(ev), Se.Frames(F.Model.steps(ss), c, I.Env.most(ev)))))))))

# as Reaches of ./lanes_turns_order.bend, with Beside in place of the order of hs
def Reaches(+l: Nat, +x0: Lists(), +w: Wy.Want, +group: Bool, +a: Wk.Aim, +ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +two: Nat, +x: Ho.Spot, +nf: Nat, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(Gc.And(Sy.Along(as, bs), Gc.And(Gc.Le(Wy.Turns(bs), Wy.Most(nf, ev)), Wy.Cells(List.length(&2, Tr.Act, as), bs, group, two, zh, vh))), Gc.And(Wy.Far(a, bs), Gc.And(Tr.Track(bs, two, z, v, z2, u, hs),
    Gc.And(Gc.And(Wy.Meets(a, ev, two, z2, u), Gc.And(Ho.Hops(bs, a, q, ak, ev, two, x, z, v), Gc.And(Ho.Forked(Iq.Forks(q), hs), Beside(x0, ev, two, z, v, bs, z2, u)))), Gc.And(Gc.And(Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, two, z, v), Fa.Flat(l, a, Ho.Spot.st(x), bs, two, z, v)), Wy.Want.gets(w, a, ev, two, z, v, bs))))))))))

def Aims(+l: Nat, +group: Bool, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +nf: Nat, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +oks: List<&2, Bool>) -> Type:
  @+a: Wk.Aim -> @+w: Wy.Want -> @+x: Lists() -> Fd.Asked(x, a, P.Stop{nf, f, us, I.St.nt(st, ev, oks)}, I.Env.fs(ev)) -> Wy.Want.given(w, a, l, ev, f, us, nf, I.St.nt(st, ev, oks), as) -> Wr.To(q, a, Hr.HopRun(q, nf, c, us, st, ev, oks), I.Env.fs(ev)) -> Ad.Asked(ak, q, Ad.Aim.left(a), nf, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev)) ->
    Reaches(l, x, w, group, a, ev, q, ak, ps, Nat.double(I.Env.top(ev)), Ho.Spot{nf, f, us, st, oks}, nf, z, v, as, zh, vh)

# LAW: Ways.order.law of ./lanes_turns_order.bend with Beside. LEMMA beside.law below
def Ways.beside.law() -> Type:
  @+l: Nat -> @+group: Bool -> @+ev: I.Env -> @+st: I.St -> @+f: Nt.Fn -> @+us: Bl.Words() -> @+c: Nt.Ins -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+nf: Nat -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+ps: Bl.Spots() -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() ->
    {I.Env.xs(ev) == Nil{} : Md.Bytes()} -> {Md.Plain(I.Env.most(ev)) == False{} : Bool} -> {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> {Sy.Is.first(l) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> Wy.Marked(q) -> Iq.Runs(I.Env.fs(ev)) -> {Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>} ->
      Wy.Begins(ev, st, f, us, z, v) -> Tr.Track(as, Nat.double(I.Env.top(ev)), z, v, zh, vh, hh) -> Sy.Hosted(as, False{}, l, Nat.double(I.Env.top(ev)), z, v) -> {Sy.Shut(ps, q) == True{} : Bool} -> Hm.Follows.any(ak, q, ev) -> {Ho.Alone(ak, Md.Has.host(I.Env.most(ev))) == True{} : Bool} ->
        Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks) & Aims(l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, oks)>

# LAW, open, MINE: a helper at the next call has the arrays of the start, or a turn that writes in them gives up
def Flat.law() -> Type:
  @+l: Nat -> @+ev: I.Env -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+a: Wk.Aim -> @+x: Ho.Spot -> @+b: Nt.Ins -> @+n: Nat -> @+bs: Tr.Acts() -> @+c: Md.Cfg -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+d2: S.Cpu -> @+w: Mm.Buffers ->
    {Sy.Is.first(l) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> Joined(ev, q, ak, a, x, b, n, bs, c, d, v, d2, w) -> Hq.Inv(ev, False{}, v, c) -> Hm.Arrays(a, ev, Ho.Spot.st(x), n, c) -> Fa.Flat(l, a, Ho.Spot.st(x), bs, Hq.Two(ev), d, v)

# From the environment of the model to that of the lane
# -----------------------------------------------------

def meets.move(a: Wk.Aim, ev: I.Env, +xs: Md.Bytes(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, h: Wy.Meets(a, Env(ev, xs), two, d, v)) -> Wy.Meets(a, ev, two, d, v):
  match a ev:
    case Wk.Aim.stop{P.Stop{_, _, _, Nt.State{_, _, _, _, _}}} I.Env{_, _, _, _, _, _, _, _, _}:
      h
    case Wk.Aim.last{_, Nt.State{_, _, _, _, _}} I.Env{_, _, _, _, _, _, _, _, _}:
      h
    case Wk.Aim.trap{} _:
      h

def over.move(a: Wk.Aim, x: Ho.Spot, +q: Ck.Rule, ev: I.Env, +xs: Md.Bytes(), h: Ho.Over(a, x, q, Env(ev, xs))) -> Ho.Over(a, x, q, ev):
  match a x ev:
    case Wk.Aim.stop{_} Ho.Spot{_, _, _, I.St{_, _, _}, _} I.Env{_, _, _, _, _, _, _, _, _}:
      h
    case Wk.Aim.last{_, _} Ho.Spot{_, _, _, I.St{_, _, _}, _} I.Env{_, _, _, _, _, _, _, _, _}:
      h
    case Wk.Aim.trap{} Ho.Spot{_, _, _, I.St{_, _, _}, _} I.Env{_, _, _, _, _, _, _, _, _}:
      h

def and.in(-A: Data, -B: Data, -C: Data, h: Gc.And(A, B), c: C) -> Gc.And(A, Gc.And(B, C)):
  (a, b) = h
  (a, (b, c))

def JumpTo(+a: Wk.Aim, +q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +two: Nat, +x: Ho.Spot, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +how: Isq.How, +y: Ho.Spot, +c: Nt.Ins) -> Data:
  Gc.And(Gc.And(Ho.Spot.code(x, c, q, ev), Ho.Gone(how, y, ev, Ho.Spot.tags(x, c, q, ev))), Gc.And(Ho.Jump(how, q, ak, I.Env.n(I.Env.at(ev, Ho.Spot.f(x))), two, d, v, d1, u), Ho.Spot.begins(y, ev, d1, u)))

def jump.move(+a: Wk.Aim, +q: Ck.Rule, +ak: Mo.Asks, ev: I.Env, +xs: Md.Bytes(), +two: Nat, x: Ho.Spot, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, how: Isq.How, y: Ho.Spot, +c: Nt.Ins, h: JumpTo(a, q, ak, Env(ev, xs), two, x, d, v, d1, u, how, y, c)) -> JumpTo(a, q, ak, ev, two, x, d, v, d1, u, how, y, c):
  match ev x how y:
    case I.Env{_, _, _, _, _, _, _, _, _} Ho.Spot{_, _, _, I.St{_, _, _}, _} Isq.How.jump{_, _} Ho.Spot{_, _, _, I.St{_, _, _}, _}:
      h
    case I.Env{_, _, _, _, _, _, _, _, _} Ho.Spot{_, _, _, I.St{_, _, _}, _} Isq.How.goto{_, _} Ho.Spot{_, _, _, I.St{_, _, _}, _}:
      h

def hops.move(as: Tr.Acts(), +a: Wk.Aim, +q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +xs: Md.Bytes(), +two: Nat, +x: Ho.Spot, +d: S.Cpu, +v: Mm.Buffers, h: Ho.Hops(as, a, q, ak, Env(ev, xs), two, x, d, v)) -> Ho.Hops(as, a, q, ak, ev, two, x, d, v):
  match as h:
    case Nil{} h0:
      over.move(a, x, q, ev, xs, h0)
    case Con{Tr.Act.host{+w}, +rest} h0:
      hops.move(rest, a, q, ak, ev, xs, two, x, d, w, h0)
    case Con{Tr.Act.bulk{+d1, +u}, +rest} h0:
      hops.move(rest, a, q, ak, ev, xs, two, x, d1, u, h0)
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Inl{Tuple{+i, +h0}}}}:
      (d1, (u, Inl{(i, hops.move(rest, a, q, ak, ev, xs, two, x, d1, u, h0))}))
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Inr{Tuple{+how, Tuple{+y, Tuple{+c, Tuple{+g, Tuple{+j, +h0}}}}}}}}:
      (d1, (u, Inr{(how, (y, (c, and.in(Gc.And(Ho.Spot.code(x, c, q, ev), Ho.Gone(how, y, ev, Ho.Spot.tags(x, c, q, ev))), Gc.And(Ho.Jump(how, q, ak, I.Env.n(I.Env.at(ev, Ho.Spot.f(x))), two, d, v, d1, u), Ho.Spot.begins(y, ev, d1, u)), Ho.Hops(rest, a, q, ak, ev, two, y, d1, u),
        jump.move(a, q, ak, ev, xs, two, x, d, v, d1, u, how, y, c, (g, j)), hops.move(rest, a, q, ak, ev, xs, two, y, d1, u, h0)))))}))

# The host of a lane
# ------------------

def most.of(+most: U32, +host: Bool, ep: {Md.Plain(most) == False{} : Bool}, h: {Md.Has.host(most) == True{} : Bool}) -> {most == 131072 : U32}:
  Q.eq.of(most, 131072, (%ep : {(_ || Md.Gives(most)) == True{} : Bool}; h))

# no memory has 65536 pages, so the two numbers say the same
def granted.cap(+v: Mm.Buffers, +w: Mm.Buffers, h: F.Granted(65536, v, w)) -> F.Granted(131072, v, w):
  (+b, (+y, (+p, (+q, (a, ((+pv, +pw), (r, (_, e)))))))) = h
  (b, (y, (p, (q, (a, ((pv, pw), (r, (Gb.below(q, K.p2.fst({U32.is_lt(q, 65536) == True{} : Bool}, {W.Size(w, b) == Some{U32.mul(q, 16384)} : Maybe<&2, U32>}, pw)), e))))))))

def told.cap(+v: Mm.Buffers, +w: Mm.Buffers, h: Gc.Alt(S.Control.is(v, 0, 0), F.Granted(65536, v, w))) -> Gc.Alt(S.Control.is(v, 0, 0), F.Granted(131072, v, w)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{g}:
      Inr{granted.cap(v, w, g)}

def Count(+most: U32, +v: Mm.Buffers, +w: Mm.Buffers, +p: U32, +q: U32) -> Data:
  Gc.Alt(Gc.And({p == q : U32}, Gc.Alt(F.Word.same(v, w, 34), S.Control.is(w, 34, q))), Gc.And(Gc.Alt(S.Control.is(w, 34, q), Gc.And(F.Wants(v), F.Word.same(v, w, 34))), Gc.And({U32.is_le(p, q) == True{} : Bool}, {U32.is_le(q, Md.Cap(most)) == True{} : Bool})))

def count.cap(+v: Mm.Buffers, +w: Mm.Buffers, +p: U32, +q: U32, +lt: {U32.is_lt(q, 65536) == True{} : Bool}, h: Count(65536, v, w, p, q)) -> Count(131072, v, w, p, q):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{a, Tuple{l, _}}}:
      Inr{(a, (l, Gb.below(q, lt)))}

def answers.cap(+v: Mm.Buffers, +w: Mm.Buffers, h: F.Answers(True{}, 65536, v, w)) -> F.Answers(True{}, 131072, v, w):
  (g, (a, (+p, (+q, ((+pv, +pw), c))))) = h
  (told.cap(v, w, g), (a, (p, (q, ((pv, pw), count.cap(v, w, p, q, K.p2.fst({U32.is_lt(q, 65536) == True{} : Bool}, {W.Size(w, 1) == Some{U32.mul(q, 16384)} : Maybe<&2, U32>}, pw), c))))))

def answers.of(first: Bool, +most: U32, +v: Mm.Buffers, +w: Mm.Buffers, +ep: {Md.Plain(most) == False{} : Bool}, +hf: {first == Md.Has.host(most) : Bool}, h: F.Answers(first, 65536, v, w)) -> F.Answers(first, most, v, w):
  match first hf h:
    case True{} e h0:
      %Equal.sym(U32, most, 131072, most.of(most, True{}, ep, Equal.sym(Bool, True{}, Md.Has.host(most), e))) : F.Answers(True{}, _, v, w)
      answers.cap(v, w, h0)
    case False{} _ h0:
      h0

def most.back() -> {Gr.U(N.Pages.most()) == Gc.Pages.most() : U32}:
  Gf.back(Gc.Pages.most())

def hosted.of(as: Tr.Acts(), +waits: Bool, +l: Nat, +most: U32, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +ep: {Md.Plain(most) == False{} : Bool}, +hf: {Sy.Is.first(l) == Md.Has.host(most) : Bool}, h: Sy.Hosted(as, waits, l, two, d, v)) -> F.Hosted(as, waits, most, two, d, v):
  match as h:
    case Nil{} h0:
      h0
    case Con{Tr.Act.host{+w}, +rest} Tuple{+b, Tuple{Tuple{+n, Tuple{+a, +s}}, +h0}}:
      (b, ((n, ((%hf : F.Answers(_, most, v, w); answers.of(Sy.Is.first(l), most, v, w, ep, hf, (%most.back() : F.Answers(Sy.Is.first(l), _, v, w); a))), s)), hosted.of(rest, b, l, most, two, d, w, ep, hf, h0)))
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{Tuple{+s, _}, +h0}}}}:
      (d1, (u, (gs, (s, hosted.of(rest, False{}, l, most, two, d1, u, ep, hf, h0)))))
    case Con{Tr.Act.bulk{+d1, +u}, +rest} Tuple{+s, +h0}:
      (s, hosted.of(rest, False{}, l, most, two, d1, u, ep, hf, h0))

# The cut, as values: its function is asked two times, for the answers and for each aim
# --------------------------------------------------------------------------------------

def left(-A: Data, -B: @x: A -> Type, h: Sigma<&2, &1, A, x => B(x)>) -> A:
  (x, _) = h
  x

def right(-A: Data, -B: @x: A -> Type, h: Sigma<&2, &1, A, x => B(x)>) -> B(left(A, B, h)):
  match h:
    case Tuple{x, y}:
      y

def Cut5(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +k: Nat, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +m: Mm.Buffers) -> Type:
  F.Begin(v, m) & @+q: Qr.Rule -> @+j: Nat -> {Tu.is_bad(Qr.Steps(q, j, From(ev, d, m, ts, gs, xs), I.Env.most(ev))) == False{} : Bool} ->
    Gc.Alt(Cu.Cuts(j, From(ev, d, m, ts, gs, xs), Hq.Two(ev), I.Env.most(ev), as, d, v), Hp.Ex(Nat, i => Gc.And({j == Nat.add(k, 1n+i) : Nat}, F.Goes.on(group, k, 1n+i, From(ev, d, m, ts, gs, xs), Hq.Two(ev), I.Env.most(ev), as, d, v, d2, w))))

def Cut4(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +k: Nat, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes()) -> Type:
  Sigma<&2, &1, Mm.Buffers, m => Cut5(ev, group, as, d, v, d2, w, k, ts, gs, xs, m)>

def Cut3(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +k: Nat, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>) -> Type:
  Sigma<&2, &1, Md.Bytes(), xs => Cut4(ev, group, as, d, v, d2, w, k, ts, gs, xs)>

def Cut2(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +k: Nat, +ts: Su.Rounds()) -> Type:
  Sigma<&2, &1, List<&2, Maybe<&2, Nat>>, gs => Cut3(ev, group, as, d, v, d2, w, k, ts, gs)>

def Cut1(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +k: Nat) -> Type:
  Sigma<&2, &1, Su.Rounds(), ts => Cut2(ev, group, as, d, v, d2, w, k, ts)>

def Cut0(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Type:
  Sigma<&2, &1, Nat, k => Cut1(ev, group, as, d, v, d2, w, k)>

# what the cut asks for
def Asked(+ev: I.Env, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  Gc.And(Gc.And({U32.to_nat(Gr.U(Hq.Two(ev))) == Hq.Two(ev) : Nat}, F.Starts(Hq.Two(ev), I.Env.most(ev), v)), Gc.And({Md.Plain(I.Env.most(ev)) == False{} : Bool}, Gc.And(Tr.Track(as, Hq.Two(ev), d, v, d2, w, hs), F.Hosted(as, False{}, I.Env.most(ev), Hq.Two(ev), d, v))))

def cut0(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: Asked(ev, as, d, v, d2, w, hs)) -> Cut0(ev, group, as, d, v, d2, w):
  ((e, st), (ep, (tr, ho))) = h
  Cl.follow()(Hq.Two(ev))(I.Env.most(ev))(d)(v)(as)(d2)(w)(hs)(One())(Nil{})(e)(ep)(st)(tr)(ho)(group)

def cut.k(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +h: Asked(ev, as, d, v, d2, w, hs)) -> Nat:
  left(Nat, z => Cut1(ev, group, as, d, v, d2, w, z), cut0(ev, group, as, d, v, d2, w, hs, h))

def cut1(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +h: Asked(ev, as, d, v, d2, w, hs)) -> Cut1(ev, group, as, d, v, d2, w, cut.k(ev, group, as, d, v, d2, w, hs, h)):
  right(Nat, z => Cut1(ev, group, as, d, v, d2, w, z), cut0(ev, group, as, d, v, d2, w, hs, h))

def cut.ts(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +h: Asked(ev, as, d, v, d2, w, hs)) -> Su.Rounds():
  left(Su.Rounds(), z => Cut2(ev, group, as, d, v, d2, w, cut.k(ev, group, as, d, v, d2, w, hs, h), z), cut1(ev, group, as, d, v, d2, w, hs, h))

def cut2(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +h: Asked(ev, as, d, v, d2, w, hs)) -> Cut2(ev, group, as, d, v, d2, w, cut.k(ev, group, as, d, v, d2, w, hs, h), cut.ts(ev, group, as, d, v, d2, w, hs, h)):
  right(Su.Rounds(), z => Cut2(ev, group, as, d, v, d2, w, cut.k(ev, group, as, d, v, d2, w, hs, h), z), cut1(ev, group, as, d, v, d2, w, hs, h))

def cut.gs(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +h: Asked(ev, as, d, v, d2, w, hs)) -> List<&2, Maybe<&2, Nat>>:
  left(List<&2, Maybe<&2, Nat>>, z => Cut3(ev, group, as, d, v, d2, w, cut.k(ev, group, as, d, v, d2, w, hs, h), cut.ts(ev, group, as, d, v, d2, w, hs, h), z), cut2(ev, group, as, d, v, d2, w, hs, h))

def cut3(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +h: Asked(ev, as, d, v, d2, w, hs)) -> Cut3(ev, group, as, d, v, d2, w, cut.k(ev, group, as, d, v, d2, w, hs, h), cut.ts(ev, group, as, d, v, d2, w, hs, h), cut.gs(ev, group, as, d, v, d2, w, hs, h)):
  right(List<&2, Maybe<&2, Nat>>, z => Cut3(ev, group, as, d, v, d2, w, cut.k(ev, group, as, d, v, d2, w, hs, h), cut.ts(ev, group, as, d, v, d2, w, hs, h), z), cut2(ev, group, as, d, v, d2, w, hs, h))

def cut.xs(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +h: Asked(ev, as, d, v, d2, w, hs)) -> Md.Bytes():
  left(Md.Bytes(), z => Cut4(ev, group, as, d, v, d2, w, cut.k(ev, group, as, d, v, d2, w, hs, h), cut.ts(ev, group, as, d, v, d2, w, hs, h), cut.gs(ev, group, as, d, v, d2, w, hs, h), z), cut3(ev, group, as, d, v, d2, w, hs, h))

def cut4(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +h: Asked(ev, as, d, v, d2, w, hs)) -> Cut4(ev, group, as, d, v, d2, w, cut.k(ev, group, as, d, v, d2, w, hs, h), cut.ts(ev, group, as, d, v, d2, w, hs, h), cut.gs(ev, group, as, d, v, d2, w, hs, h), cut.xs(ev, group, as, d, v, d2, w, hs, h)):
  right(Md.Bytes(), z => Cut4(ev, group, as, d, v, d2, w, cut.k(ev, group, as, d, v, d2, w, hs, h), cut.ts(ev, group, as, d, v, d2, w, hs, h), cut.gs(ev, group, as, d, v, d2, w, hs, h), z), cut3(ev, group, as, d, v, d2, w, hs, h))

def cut.m(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +h: Asked(ev, as, d, v, d2, w, hs)) -> Mm.Buffers:
  left(Mm.Buffers, z => Cut5(ev, group, as, d, v, d2, w, cut.k(ev, group, as, d, v, d2, w, hs, h), cut.ts(ev, group, as, d, v, d2, w, hs, h), cut.gs(ev, group, as, d, v, d2, w, hs, h), cut.xs(ev, group, as, d, v, d2, w, hs, h), z), cut4(ev, group, as, d, v, d2, w, hs, h))

def cut5(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +h: Asked(ev, as, d, v, d2, w, hs)) -> Cut5(ev, group, as, d, v, d2, w, cut.k(ev, group, as, d, v, d2, w, hs, h), cut.ts(ev, group, as, d, v, d2, w, hs, h), cut.gs(ev, group, as, d, v, d2, w, hs, h), cut.xs(ev, group, as, d, v, d2, w, hs, h), cut.m(ev, group, as, d, v, d2, w, hs, h)):
  right(Mm.Buffers, z => Cut5(ev, group, as, d, v, d2, w, cut.k(ev, group, as, d, v, d2, w, hs, h), cut.ts(ev, group, as, d, v, d2, w, hs, h), cut.gs(ev, group, as, d, v, d2, w, hs, h), cut.xs(ev, group, as, d, v, d2, w, hs, h), z), cut4(ev, group, as, d, v, d2, w, hs, h))

# the model of the way
def cut.c(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +h: Asked(ev, as, d, v, d2, w, hs)) -> Md.Cfg:
  From(ev, d, cut.m(ev, group, as, d, v, d2, w, hs, h), cut.ts(ev, group, as, d, v, d2, w, hs, h), cut.gs(ev, group, as, d, v, d2, w, hs, h), cut.xs(ev, group, as, d, v, d2, w, hs, h))

def cut.begin.of(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +h: Asked(ev, as, d, v, d2, w, hs), t: Cut5(ev, group, as, d, v, d2, w, cut.k(ev, group, as, d, v, d2, w, hs, h), cut.ts(ev, group, as, d, v, d2, w, hs, h), cut.gs(ev, group, as, d, v, d2, w, hs, h), cut.xs(ev, group, as, d, v, d2, w, hs, h), cut.m(ev, group, as, d, v, d2, w, hs, h))) -> F.Begin(v, cut.m(ev, group, as, d, v, d2, w, hs, h)):
  (b, _) = t
  b

def cut.begin(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +h: Asked(ev, as, d, v, d2, w, hs)) -> F.Begin(v, cut.m(ev, group, as, d, v, d2, w, hs, h)):
  cut.begin.of(ev, group, as, d, v, d2, w, hs, h, cut5(ev, group, as, d, v, d2, w, hs, h))

def cut.fn.of(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +h: Asked(ev, as, d, v, d2, w, hs), +q: Ck.Rule, t: Cut5(ev, group, as, d, v, d2, w, cut.k(ev, group, as, d, v, d2, w, hs, h), cut.ts(ev, group, as, d, v, d2, w, hs, h), cut.gs(ev, group, as, d, v, d2, w, hs, h), cut.xs(ev, group, as, d, v, d2, w, hs, h), cut.m(ev, group, as, d, v, d2, w, hs, h))) -> Cut(ev, q, group, cut.k(ev, group, as, d, v, d2, w, hs, h), cut.c(ev, group, as, d, v, d2, w, hs, h), as, d, v, d2, w):
  (_, f) = t
  f(Iq.Hop(q))

def cut.fn(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +h: Asked(ev, as, d, v, d2, w, hs), +q: Ck.Rule) -> Cut(ev, q, group, cut.k(ev, group, as, d, v, d2, w, hs, h), cut.c(ev, group, as, d, v, d2, w, hs, h), as, d, v, d2, w):
  cut.fn.of(ev, group, as, d, v, d2, w, hs, h, q, cut5(ev, group, as, d, v, d2, w, hs, h))

# Before the first step the model and the lane meet
# ------------------------------------------------

def par.meets(ss: F.Sides(), +two: Nat, +most: U32, +waits: Bool, +last: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, h: F.Par(ss, two, most, waits, last, c, d, v, c2, d2, w)) -> F.Meets(two, most, waits, c, d, v):
  match ss h:
    case Nil{} Tuple{a, _}:
      a
    case Con{F.Side.turn{}, _} Tuple{a, _}:
      a
    case Con{F.Side.bulk{_, _}, _} Tuple{a, _}:
      a
    case Con{F.Side.front{_, _}, _} Tuple{a, _}:
      a
    case Con{F.Side.end{}, _} Tuple{a, _}:
      a
    case Con{F.Side.ask{_, _}, _} Tuple{a, _}:
      a
    case Con{F.Side.rest{_}, _} Tuple{a, _}:
      a

def zero.not(k: Nat, +i: Nat, h: {0n == Nat.add(k, 1n+i) : Nat}) -> Empty:
  match k h:
    case 0n e:
      K.ff(Empty, (%e : {Nat.is_eq(_, 0n) == True{} : Bool}; {==}))
    case 1n+p e:
      K.ff(Empty, (%e : {Nat.is_eq(_, 0n) == True{} : Bool}; {==}))

def first.meets(+ev: I.Env, +q: Ck.Rule, +group: Bool, +k: Nat, +c: Md.Cfg, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, h: Gc.Alt(Cu.Cuts(0n, c, Hq.Two(ev), I.Env.most(ev), as, d, v), Hp.Ex(Nat, i => Gc.And({0n == Nat.add(k, 1n+i) : Nat}, F.Goes.on(group, k, 1n+i, c, Hq.Two(ev), I.Env.most(ev), as, d, v, d2, w))))) -> F.Meets(Hq.Two(ev), I.Env.most(ev), False{}, c, d, v):
  match h:
    case Inl{Tuple{+ss, Tuple{+as2, Tuple{+last, Tuple{+d1, Tuple{+u, Tuple{_, Tuple{_, +p}}}}}}}}:
      par.meets(ss, Hq.Two(ev), I.Env.most(ev), False{}, last, c, d, v, Mk.Steps(0n, c, I.Env.most(ev)), d1, u, p)
    case Inr{Tuple{+i, Tuple{+e, _}}}:
      Empty.absurd(F.Meets(Hq.Two(ev), I.Env.most(ev), False{}, c, d, v), zero.not(k, i, e))

def cut.meets(+ev: I.Env, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +h: Asked(ev, as, d, v, d2, w, hs), +q: Ck.Rule) -> F.Meets(Hq.Two(ev), I.Env.most(ev), False{}, cut.c(ev, group, as, d, v, d2, w, hs, h), d, v):
  first.meets(ev, q, group, cut.k(ev, group, as, d, v, d2, w, hs, h), cut.c(ev, group, as, d, v, d2, w, hs, h), as, d, v, d2, w, cut.fn(ev, group, as, d, v, d2, w, hs, h, q)(0n)({==}))

# What an aim gets
# ----------------

def given.move(want: Wy.Want, +a: Wk.Aim, +l: Nat, +ev: I.Env, +xs: Md.Bytes(), +f: Nt.Fn, +us: Bl.Words(), +nf: Nat, +st: I.St, +oks: List<&2, Bool>, +as: Tr.Acts(), h: Wy.Want.given(want, a, l, ev, f, us, nf, I.St.nt(st, ev, oks), as)) -> Wy.Want.given(want, a, l, Env(ev, xs), f, us, nf, I.St.nt(st, Env(ev, xs), oks), as):
  match want:
    case Wy.Want{None{}, _}:
      h
    case Wy.Want{Some{_}, _}:
      h

def gets.move(want: Wy.Want, +a: Wk.Aim, ev: I.Env, +xs: Md.Bytes(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +bs: Tr.Acts(), h: Wy.Want.gets(want, a, Env(ev, xs), two, d, v, bs)) -> Wy.Want.gets(want, a, ev, two, d, v, bs):
  match want ev:
    case Wy.Want{None{}, _} I.Env{_, _, _, _, _, _, _, _, _}:
      h
    case Wy.Want{Some{_}, _} I.Env{_, _, _, _, _, _, _, _, _}:
      h

def walk.of(+ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +a: Wk.Aim, +nf: Nat, +f: Nt.Fn, +us: Bl.Words(), +st: I.St, +oks: List<&2, Bool>, +b: Nt.Ins, +n: Nat, +bs: Tr.Acts(), +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +hm: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, +ao: {Ho.Alone(ak, Md.Has.host(I.Env.most(ev))) == True{} : Bool}, +hc: {Wr.Code(q, f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>}, +inv: Hq.Inv(ev, False{}, v, c), falls: Hw.Falls.law(), j: Joined(ev, q, ak, a, Ho.Spot{nf, f, us, st, oks}, b, n, bs, c, d, v, d2, w)) -> Hw.Goal(bs, a, q, ak, ev, Ho.Spot{nf, f, us, st, oks}, d, v, d2, w):
  (+ss, (+last, ((+e1, +e2), (+pa, ((_, +par), +ho))))) = j
  %e1 : Hw.Goal(_, a, q, ak, ev, Ho.Spot{nf, f, us, st, oks}, d, v, d2, w)
  Hw.walk(ss, a, ev, q, ak, ep, hm, falls, ao, last, Mk.Steps(n, c, I.Env.most(ev)), d2, w, False{}, nf, f, b, us, st, oks, c, d, v, hc,
    (%Equal.sym(Nat, F.Model.steps(ss), n, e2) : Hm.Path(_, ak, q, a, ev, nf, f, b, us, st, oks, c); pa), par, (%Equal.sym(Tr.Acts(), F.Lane.acts(ss), bs, e1) : F.Hosted(_, False{}, I.Env.most(ev), Hq.Two(ev), d, v); ho), inv)

# the steps of the model beside the way, with what E says of them
def beside(+x: Lists(), +ev: I.Env, +xs: Md.Bytes(), +q: Ck.Rule, +ak: Mo.Asks, +a: Wk.Aim, +y: Ho.Spot, +b: Nt.Ins, +n: Nat, +bs: Tr.Acts(), +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +ec: Fd.Ordered(x, I.Env.n(ev), Se.Frames(n, c, I.Env.most(ev))), j: Joined(Env(ev, xs), q, ak, a, y, b, n, bs, c, d, v, d2, w)) ->
  Beside(x, ev, Hq.Two(ev), d, v, bs, d2, w):
  (+ss, (+last, ((+e1, +e2), (_, ((_, +par), _))))) = j
  (ss, (c, (Mk.Steps(n, c, I.Env.most(ev)), (last, (Equal.sym(Tr.Acts(), F.Lane.acts(ss), bs, e1), (par, (%Equal.sym(Nat, F.Model.steps(ss), n, e2) : Fd.Ordered(x, I.Env.n(ev), Se.Frames(_, c, I.Env.most(ev))); ec)))))))

def reach.end(+x: Lists(), +ev: I.Env, +xs: Md.Bytes(), +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +a: Wk.Aim, +want: Wy.Want, +l: Nat, +group: Bool, +nf: Nat, +f: Nt.Fn, +us: Bl.Words(), +st: I.St, +oks: List<&2, Bool>, +b: Nt.Ins, +d: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +c: Md.Cfg, +n: Nat, +bs: Tr.Acts(), +d2: S.Cpu, +w: Mm.Buffers, +al: Gc.And(Sy.Along(as, bs), Gc.And(Gc.Le(Wy.Turns(bs), Wy.Most(nf, ev)), Wy.Cells(List.length(&2, Tr.Act, as), bs, group, Hq.Two(ev), zh, vh))), +far: Wy.Far(a, bs), +sa: Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, Hq.Two(ev), d, v), +fl: Fa.Flat(l, a, st, bs, Hq.Two(ev), d, v), +ge: Wy.Want.gets(want, a, Env(ev, xs), Hq.Two(ev), d, v, bs),
  be: Beside(x, ev, Hq.Two(ev), d, v, bs, d2, w), t: Hp.Ex(N.Halfs(), hs => Gc.And(Tr.Track(bs, Hq.Two(ev), d, v, d2, w, hs), Ho.Forked(Iq.Forks(q), hs))), g: Hw.Goal(bs, a, q, ak, Env(ev, xs), Ho.Spot{nf, f, us, st, oks}, d, v, d2, w)) -> Reaches(l, x, want, group, a, ev, q, ak, ps, Hq.Two(ev), Ho.Spot{nf, f, us, st, oks}, nf, d, v, as, zh, vh):
  (+hs, (+tk, +fo)) = t
  (+hp, +me) = g
  (bs, (d2, (w, (hs, (al, (far, (tk, ((meets.move(a, ev, xs, Hq.Two(ev), d2, w, me), (hops.move(bs, a, q, ak, ev, xs, Hq.Two(ev), Ho.Spot{nf, f, us, st, oks}, d, v, hp), (fo, be))), ((sa, fl), gets.move(want, a, ev, xs, Hq.Two(ev), d, v, bs, ge))))))))))

def reach.met(+x: Lists(), +ev: I.Env, +xs: Md.Bytes(), +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +a: Wk.Aim, +want: Wy.Want, +l: Nat, +group: Bool, +nf: Nat, +f: Nt.Fn, +us: Bl.Words(), +st: I.St, +oks: List<&2, Bool>, +b: Nt.Ins, +d: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +c: Md.Cfg, +n: Nat, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +hm: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, +ao: {Ho.Alone(ak, Md.Has.host(I.Env.most(ev))) == True{} : Bool}, +hc: {Wr.Code(q, f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>}, +inv: Hq.Inv(Env(ev, xs), False{}, v, c), +le: Gc.Le(n, Itq.Most(nf, Wr.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev))), +sh: {Sy.Shut(ps, q) == True{} : Bool}, +gi: Wy.Want.given(want, a, l, ev, f, us, nf, I.St.nt(st, ev, oks), as), +hl: {Sy.Is.first(l) == Lr.Nums.has_host(I.Env.n(ev)) : Bool},
  +ec: Tells(x, q, a, Env(ev, xs), st, n, c), flat: Flat.law(), bound: Bound.law(), far: Far.law(), track: Track.law(), said: Said.law(), gets: Gets.law(), falls: Hw.Falls.law(), m: Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, d2 => Hp.Ex(Mm.Buffers, w => Met(Env(ev, xs), q, ak, a, Ho.Spot{nf, f, us, st, oks}, b, n, bs, group, as, c, d, v, zh, vh, d2, w))))) -> Reaches(l, x, want, group, a, ev, q, ak, ps, Hq.Two(ev), Ho.Spot{nf, f, us, st, oks}, nf, d, v, as, zh, vh):
  (+or, (+en, +ar)) = ec
  (+bs, (+d2, (+w, (+jo, (+al, (+ce, +la)))))) = m
  reach.end(x, ev, xs, q, ak, ps, a, want, l, group, nf, f, us, st, oks, b, d, v, as, zh, vh, c, n, bs, d2, w, (al, (bound(Env(ev, xs))(q)(ak)(a)(Ho.Spot{nf, f, us, st, oks})(b)(n)(nf)(bs)(c)(d)(v)(d2)(w)(jo)(le), ce)), far(Env(ev, xs))(q)(ak)(a)(Ho.Spot{nf, f, us, st, oks})(b)(n)(bs)(c)(d)(v)(d2)(w)(jo)(en),
    said(Env(ev, xs))(q)(ak)(ps)(a)(Ho.Spot{nf, f, us, st, oks})(b)(n)(bs)(as)(c)(d)(v)(d2)(w)(sh)(al)(la)(jo)(inv), flat(l)(Env(ev, xs))(q)(ak)(a)(Ho.Spot{nf, f, us, st, oks})(b)(n)(bs)(c)(d)(v)(d2)(w)(hl)(jo)(inv)(ar), gets(l)(Env(ev, xs))(q)(ak)(a)(want)(nf)(f)(us)(st)(oks)(b)(n)(bs)(as)(c)(d)(v)(d2)(w)(given.move(want, a, l, ev, xs, f, us, nf, st, oks, as, gi))(al)(jo)(inv),
    beside(x, ev, xs, q, ak, a, Ho.Spot{nf, f, us, st, oks}, b, n, bs, c, d, v, d2, w, or, jo), track(Env(ev, xs))(q)(ak)(a)(Ho.Spot{nf, f, us, st, oks})(b)(n)(bs)(c)(d)(v)(d2)(w)(jo)(inv), walk.of(Env(ev, xs), q, ak, a, nf, f, us, st, oks, b, n, bs, c, d, v, d2, w, ep, hm, ao, hc, inv, falls, jo))

def reach(+x: Lists(), +ev: I.Env, +xs: Md.Bytes(), +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +a: Wk.Aim, +want: Wy.Want, +l: Nat, +group: Bool, +nf: Nat, +f: Nt.Fn, +us: Bl.Words(), +st: I.St, +oks: List<&2, Bool>, +b: Nt.Ins, +d: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +c: Md.Cfg, +k: Nat, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +hm: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, +ao: {Ho.Alone(ak, Md.Has.host(I.Env.most(ev))) == True{} : Bool}, +hc: {Wr.Code(q, f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>}, +inv: Hq.Inv(Env(ev, xs), False{}, v, c), +sh: {Sy.Shut(ps, q) == True{} : Bool}, +ho: F.Hosted(as, False{}, I.Env.most(ev), Hq.Two(ev), d, v), +gi: Wy.Want.given(want, a, l, ev, f, us, nf, I.St.nt(st, ev, oks), as), +hl: {Sy.Is.first(l) == Lr.Nums.has_host(I.Env.n(ev)) : Bool},
  meet: Meet.law(), flat: Flat.law(), bound: Bound.law(), far: Far.law(), track: Track.law(), said: Said.law(), gets: Gets.law(), falls: Hw.Falls.law(), cut: Cut(ev, q, group, k, c, as, d, v, zh, vh), r: Hm.Runs(Itq.Most(nf, Wr.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)), x, ak, q, a, Env(ev, xs), nf, f, b, us, st, oks, c)) -> Reaches(l, x, want, group, a, ev, q, ak, ps, Hq.Two(ev), Ho.Spot{nf, f, us, st, oks}, nf, d, v, as, zh, vh):
  (+n, (+le, (+pa, +ec))) = r
  reach.met(x, ev, xs, q, ak, ps, a, want, l, group, nf, f, us, st, oks, b, d, v, as, zh, vh, c, n, ep, hm, ao, hc, inv, le, sh, gi, hl, ec, flat, bound, far, track, said, gets, falls, meet(Env(ev, xs))(q)(ak)(a)(Ho.Spot{nf, f, us, st, oks})(b)(n)(group)(k)(c)(as)(d)(v)(zh)(vh)(ho)(cut)(pa))

# The whole
# ---------

def hosts(+l: Nat, +most: U32, +hf: {Sy.Is.first(l) == Md.Has.host(most) : Bool}, h: {Sy.Is.first(l) == True{} : Bool}) -> {Md.Has.host(most) == True{} : Bool}:
  %hf : {_ == True{} : Bool}
  h

def whole(+l: Nat, +group: Bool, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +b: Nt.Ins, +d: S.Cpu, +v: Mm.Buffers, +nf: Nat, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +xs: Md.Bytes(), +mm: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +c: Md.Cfg, +k: Nat, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +hm: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, +ao: {Ho.Alone(ak, Md.Has.host(I.Env.most(ev))) == True{} : Bool}, +sh: {Sy.Shut(ps, q) == True{} : Bool}, +ho: F.Hosted(as, False{}, I.Env.most(ev), Hq.Two(ev), d, v), +hf: {Sy.Is.first(l) == Md.Has.host(I.Env.most(ev)) : Bool}, +hl: {Sy.Is.first(l) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, +hc: {Wr.Code(q, f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>}, +inv: Hq.Inv(Env(ev, xs), False{}, v, c),
  meet: Meet.law(), flat: Flat.law(), bound: Bound.law(), far: Far.law(), track: Track.law(), said: Said.law(), gets: Gets.law(), falls: Hw.Falls.law(), good: Good.law(), cut: Cut(ev, q, group, k, c, as, d, v, zh, vh), cut2: Cut(ev, q, group, k, c, as, d, v, zh, vh), t: Sigma<&2, &1, List<&2, Bool>, oks => Hm.Answers(ak, q, Env(ev, xs), nf, f, us, b, st, I.Mch{c, mm, gs}, oks)>) -> Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, ev, st, us, b, d, v, nf, q, as, oks) & Aims(l, group, ev, st, f, us, b, d, v, nf, q, ak, ps, as, zh, vh, oks)>:
  (+oks, (_, (fair, all))) = t
  (oks, (+most => hl => +lt => gi => fair(most)(lt)(good(ev)(q)(most)(group)(k)(c)(as)(d)(v)(zh)(vh)(ep)(hosts(l, I.Env.most(ev), hf, hl))(lt)(inv)(ho)(cut2)(gi)),
    +a => +w => +x => gx => +gi => +go => hk => reach(x, ev, xs, q, ak, ps, a, w, l, group, nf, f, us, st, oks, b, d, v, as, zh, vh, c, k, ep, hm, ao, hc, inv, sh, ho, gi, hl, meet, flat, bound, far, track, said, gets, falls, cut, all(a)(x)(gx)(Wr.bare(q, a, nf, b, us, st, ev, oks, go))(hk))))

def begun(+l: Nat, +group: Bool, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +b: Nt.Ins, +d: S.Cpu, +v: Mm.Buffers, +nf: Nat, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +h: Asked(ev, as, d, v, zh, vh, hh), +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +hm: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, +sh: {Sy.Shut(ps, q) == True{} : Bool}, +ho: F.Hosted(as, False{}, I.Env.most(ev), Hq.Two(ev), d, v), +hf: {Sy.Is.first(l) == Md.Has.host(I.Env.most(ev)) : Bool}, +hl: {Sy.Is.first(l) == Lr.Nums.has_host(I.Env.n(ev)) : Bool},
  meet: Meet.law(), flat: Flat.law(), bound: Bound.law(), far: Far.law(), track: Track.law(), said: Said.law(), gets: Gets.law(), falls: Hw.Falls.law(), good: Good.law(), fo: Hm.Follows.any(ak, q, ev), +ao: {Ho.Alone(ak, Md.Has.host(I.Env.most(ev))) == True{} : Bool}, s: Gc.And(Gc.And(Wr.Fit(q, Env(ev, cut.xs(ev, group, as, d, v, zh, vh, hh, h)), cut.m(ev, group, as, d, v, zh, vh, hh, h)), {Wr.Code(q, f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>}), Gc.And(H.Comes(f, us, Env(ev, cut.xs(ev, group, as, d, v, zh, vh, hh, h)), H.Low(), st, cut.m(ev, group, as, d, v, zh, vh, hh, h), cut.gs(ev, group, as, d, v, zh, vh, hh, h), cut.c(ev, group, as, d, v, zh, vh, hh, h)), Hq.Inv(Env(ev, cut.xs(ev, group, as, d, v, zh, vh, hh, h)), False{}, v, cut.c(ev, group, as, d, v, zh, vh, hh, h))))) -> Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, ev, st, us, b, d, v, nf, q, as, oks) & Aims(l, group, ev, st, f, us, b, d, v, nf, q, ak, ps, as, zh, vh, oks)>:
  ((+fit, +hc), (+co, +inv)) = s
  whole(l, group, ev, st, f, us, b, d, v, nf, q, ak, ps, as, zh, vh, cut.xs(ev, group, as, d, v, zh, vh, hh, h), cut.m(ev, group, as, d, v, zh, vh, hh, h), cut.gs(ev, group, as, d, v, zh, vh, hh, h), cut.c(ev, group, as, d, v, zh, vh, hh, h), cut.k(ev, group, as, d, v, zh, vh, hh, h), ep, hm, ao, sh, ho, hf, hl, hc, inv, meet, flat, bound, far, track, said, gets, falls, good, cut.fn(ev, group, as, d, v, zh, vh, hh, h, q), cut.fn(ev, group, as, d, v, zh, vh, hh, h, q),
    fo(cut.xs(ev, group, as, d, v, zh, vh, hh, h))(Reqs())(nf)(f)(us)(b)(st)(I.Mch{cut.c(ev, group, as, d, v, zh, vh, hh, h), cut.m(ev, group, as, d, v, zh, vh, hh, h), cut.gs(ev, group, as, d, v, zh, vh, hh, h)})(fit)(hc)(co))

def first.host(+l: Nat, +most: U32, +n: Lr.Nums, +hm: {Md.Has.host(most) == Lr.Nums.has_host(n) : Bool}, +hl: {Sy.Is.first(l) == Lr.Nums.has_host(n) : Bool}) -> {Sy.Is.first(l) == Md.Has.host(most) : Bool}:
  %Equal.sym(Bool, Md.Has.host(most), Lr.Nums.has_host(n), hm) : {Sy.Is.first(l) == _ : Bool}
  hl

def ready(+l: Nat, +group: Bool, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +b: Nt.Ins, +d: S.Cpu, +v: Mm.Buffers, +nf: Nat, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +tr: Tr.Track(as, Hq.Two(ev), d, v, zh, vh, hh), +ho: F.Hosted(as, False{}, I.Env.most(ev), Hq.Two(ev), d, v), r: Gc.And({U32.to_nat(Gr.U(Hq.Two(ev))) == Hq.Two(ev) : Nat}, F.Starts(Hq.Two(ev), I.Env.most(ev), v))) -> Asked(ev, as, d, v, zh, vh, hh):
  (r, (ep, (tr, ho)))

def go(+l: Nat, +group: Bool, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +b: Nt.Ins, +d: S.Cpu, +v: Mm.Buffers, +nf: Nat, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +h: Asked(ev, as, d, v, zh, vh, hh), +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +hm: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, +sh: {Sy.Shut(ps, q) == True{} : Bool}, +ho: F.Hosted(as, False{}, I.Env.most(ev), Hq.Two(ev), d, v), +hf: {Sy.Is.first(l) == Md.Has.host(I.Env.most(ev)) : Bool}, +hl: {Sy.Is.first(l) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, +ma: Wy.Marked(q), +ru: Iq.Runs(I.Env.fs(ev)), +wc: {Wk.Code(f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>}, +be: Wy.Begins(ev, st, f, us, d, v), fo: Hm.Follows.any(ak, q, ev), +ao: {Ho.Alone(ak, Md.Has.host(I.Env.most(ev))) == True{} : Bool},
  start: Start.law(), meet: Meet.law(), flat: Flat.law(), bound: Bound.law(), far: Far.law(), track: Track.law(), said: Said.law(), gets: Gets.law(), falls: Hw.Falls.law(), good: Good.law()) -> Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, ev, st, us, b, d, v, nf, q, as, oks) & Aims(l, group, ev, st, f, us, b, d, v, nf, q, ak, ps, as, zh, vh, oks)>:
  begun(l, group, ev, st, f, us, b, d, v, nf, q, ak, ps, as, zh, vh, hh, h, ep, hm, sh, ho, hf, hl, meet, flat, bound, far, track, said, gets, falls, good, fo, ao,
    start(ev)(st)(f)(us)(b)(d)(v)(q)(cut.m(ev, group, as, d, v, zh, vh, hh, h))(cut.ts(ev, group, as, d, v, zh, vh, hh, h))(cut.gs(ev, group, as, d, v, zh, vh, hh, h))(cut.xs(ev, group, as, d, v, zh, vh, hh, h))(ep)(hm)(ma)(ru)(wc)(be)(cut.begin(ev, group, as, d, v, zh, vh, hh, h))(cut.meets(ev, group, as, d, v, zh, vh, hh, h, q)))

def host.of(+l: Nat, +ev: I.Env, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +hm: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, +hl: {Sy.Is.first(l) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, hs: Sy.Hosted(as, False{}, l, Hq.Two(ev), d, v)) -> F.Hosted(as, False{}, I.Env.most(ev), Hq.Two(ev), d, v):
  hosted.of(as, False{}, l, I.Env.most(ev), Hq.Two(ev), d, v, ep, first.host(l, I.Env.most(ev), I.Env.n(ev), hm, hl), hs)

# LAW Ways.beside.law, from its parts
def beside.law(start: Start.law(), begins: Ready.law(), meet: Meet.law(), flat: Flat.law(), bound: Bound.law(), far: Far.law(), track: Track.law(), said: Said.law(), gets: Gets.law(), falls: Hw.Falls.law(), good: Good.law()) -> Ways.beside.law():
  +l => +group => +ev => +st => +f => +us => +b => +d => +v => +nf => +q => +ak => +ps => +as => +zh => +vh => +hh => _ => +ep => +hm => +hl => +ma => +ru => +wc => +be => +tr => +hs => +sh => fo => +ao =>
    go(l, group, ev, st, f, us, b, d, v, nf, q, ak, ps, as, zh, vh, hh, ready(l, group, ev, st, f, us, b, d, v, nf, q, ak, ps, as, zh, vh, hh, ep, tr, host.of(l, ev, as, d, v, ep, hm, hl, hs), begins(ev)(st)(f)(us)(d)(v)(be)), ep, hm, sh, host.of(l, ev, as, d, v, ep, hm, hl, hs), first.host(l, I.Env.most(ev), I.Env.n(ev), hm, hl), hl, ma, ru, wc, be, fo, ao,
      start, meet, flat, bound, far, track, said, gets, falls, good)

# without the order
def reaches(+l: Nat, +w: Wy.Want, +group: Bool, +a: Wk.Aim, +ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +two: Nat, +x: Ho.Spot, +nf: Nat, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, h: Reaches(l, None{}, w, group, a, ev, q, ak, ps, two, x, nf, z, v, as, zh, vh)) -> Ho.Reaches(w, group, a, ev, q, ak, ps, two, x, nf, z, v, as, zh, vh):
  (+bs, (+z2, (+u, (+hs, (h1, (h2, (h3, ((h4, (h5, (h6, _))), ((h7, _), h8))))))))) = h
  (bs, (z2, (u, (hs, (h1, (h2, (h3, ((h4, (h5, h6)), (h7, h8)))))))))

def some(+l: Nat, +group: Bool, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +nf: Nat, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, h: Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks) & Aims(l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, oks)>) -> Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks) & Ho.Aims.all(l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, oks)>:
  (+oks, (fair, go)) = h
  (oks, (fair, +a => +w => hg => ht => hk => reaches(l, w, group, a, ev, q, ak, ps, Nat.double(I.Env.top(ev)), Ho.Spot{nf, f, us, st, oks}, nf, z, v, as, zh, vh, go(a)(w)(None{})(Unit{})(hg)(ht)(hk))))

# LEMMA
def of(way: Ways.beside.law()) -> Ho.Ways.hops.law():
  +l => +group => +ev => +st => +f => +us => +c => +z => +v => +nf => +q => +ak => +ps => +as => +zh => +vh => +hh => p1 => p2 => p3 => p4 => p5 => p6 => p7 => p8 => p9 => p10 => p11 => p12 => p13 =>
    some(l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, way(l)(group)(ev)(st)(f)(us)(c)(z)(v)(nf)(q)(ak)(ps)(as)(zh)(vh)(hh)(p1)(p2)(p3)(p4)(p5)(p6)(p7)(p8)(p9)(p10)(p11)(p12)(p13))

# LAW Ways.hops.law
def hops(start: Start.law(), begins: Ready.law(), meet: Meet.law(), flat: Flat.law(), bound: Bound.law(), far: Far.law(), track: Track.law(), said: Said.law(), gets: Gets.law(), falls: Hw.Falls.law(), good: Good.law()) -> Ho.Ways.hops.law():
  of(beside.law(start, begins, meet, flat, bound, far, track, said, gets, falls, good))
