# The forks of a way are in the order in which Native makes their frames
# ======================================================================
#
# Ways.hops.law of ./lanes_hops.bend says of each fork of a way that its address is one that the rule names. A rule is the same for all turns, so it says neither the order of the forks nor that none comes twice. Order.law is the same law with that clause: lss are the addresses of
# the frames that Native makes, one list for each hop (Logged, by the noted run of ../../../../Compiler/Native/proofs/logged.bend), and the forks that the turns of one hop push are addresses of the list of this hop, each behind the one before (Hops).
#
# A list may have more addresses than there are forks: a frame that no flag names is no fork.

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hc
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/logged.bend as Lg
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_hop.bend as Hr
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ../../Link/proofs/ruled_ins_walk.bend as Wr
import ./lane_ruled.bend as Ru
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_last.bend as La
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_ways.bend as Wy
import ./lanes_hops.bend as Hs

def Adrs() -> Data:
  List<&2, Nat>

def Lists() -> Data:
  List<&2, Adrs()>

# The frames of Native
# --------------------

# One hop: the code c with the words us makes its frames at the addresses as, from the first one on, and goes on as r. A hop that keeps the rule with no frame makes none
def Noted(+as: Adrs(), +n: Nat, +c: Nt.Ins, +us: Bl.Words(), +s: Nt.State, +fs: P.Fs(), +r: Nt.Res) -> Data:
  Gc.Alt(Hp.Ex(Nt.Res, g => Gc.And({Lg.run(n, c, us, s, fs) == Lg.Logs(as, g) : Nt.Res}, {Ru.Hop(g, fs) == r : Nt.Res})),
    Gc.And({as == Nil{} : Adrs()}, {Hc.run(La.Frames.only(Nil{}), n, c, us, s, fs) == r : Nt.Res}))

# The function f with the words us goes on with others, and comes to e. lss: the frames of each hop, one list for each
def Logged(lss: Lists(), +fs: P.Fs(), +n: Nat, +f: Nt.Fn, +us: Bl.Words(), +s: Nt.State, +e: P.Stop) -> Data:
  match lss:
    case Nil{}:
      {P.Stop{n, f, us, s} == e : P.Stop}
    case Con{+as, rest}:
      Hp.Ex(Nt.Ins, c => Hp.Ex(Nat, j => Hp.Ex(Nt.Fn, g => Hp.Ex(Bl.Words(), ws => Hp.Ex(Nt.State, t => Gc.And({Wk.Code(f, us, fs) == Some{c} : Maybe<&2, Nt.Ins>}, Gc.And(Noted(as, n, c, us, s, fs, Ho.tail(j, g, ws, t)), Logged(rest, fs, j, g, ws, t, e))))))))

# what the user shows: the frames of the run to the start of a function. The helpers of the runtime, which the noted run leaves out, make none. Without lists the law is Ways.hops.law
def Given(o: Maybe<&2, Lists()>, a: Wk.Aim, +ev: I.Env, +nf: Nat, +f: Nt.Fn, +us: Bl.Words(), +s: Nt.State) -> Data:
  match o a:
    case None{} _:
      Unit
    case Some{+lss} Wk.Aim.stop{+e}:
      Gc.And(Ru.Stills(Lg.Helpers(), I.Env.fs(ev)), Logged(lss, I.Env.fs(ev), nf, f, us, s, e))
    case Some{_} _:
      Empty

# The forks of the machine
# ------------------------

# a turn pushed the forks gs, one or none: none of the list as is used up, or as up to the address of the fork. ks: what is left of as
def Takes(gs: N.Halfs(), +as: Adrs(), +ks: Adrs()) -> Data:
  match gs:
    case Nil{}:
      {ks == as : Adrs()}
    case Con{N.Half{+lo, _}, Nil{}}:
      Hp.Ex(Adrs(), ps => Hp.Ex(Nat, a => Gc.And({as == List.append(&2, Nat, ps, Con{a, ks}) : Adrs()}, {lo == Cd.Low8(a) : U32})))
    case Con{_, Con{_, _}}:
      Empty

# the same for the list of this hop, the first one of lss
def Pays(+gs: N.Halfs(), lss: Lists(), +kss: Lists()) -> Data:
  match lss:
    case Nil{}:
      Gc.And({gs == Nil{} : N.Halfs()}, {kss == Nil{} : Lists()})
    case Con{+as, +rest}:
      Hp.Ex(Adrs(), ks => Gc.And(Takes(gs, as, ks), {kss == Con{ks, rest} : Lists()}))

def Rest(lss: Lists()) -> Lists():
  match lss:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def Over(o: Maybe<&2, Lists()>, +hs: N.Halfs()) -> Data:
  match o:
    case None{}:
      Unit
    case Some{_}:
      {hs == Nil{} : N.Halfs()}

def Pays.if(o: Maybe<&2, Lists()>, +gs: N.Halfs(), +k: Maybe<&2, Lists()>) -> Data:
  match o:
    case None{}:
      {k == None{} : Maybe<&2, Lists()>}
    case Some{+lss}:
      Hp.Ex(Lists(), kss => Gc.And(Pays(gs, lss, kss), {k == Some{kss} : Maybe<&2, Lists()>}))

def Rest.if(o: Maybe<&2, Lists()>) -> Maybe<&2, Lists()>:
  match o:
    case None{}:
      None{}
    case Some{lss}:
      Some{Rest(lss)}

# As Hops of ./lanes_hops.bend, and each turn pushes forks of the list of its hop (Pays). hs: the forks of the way as from here. o: the lists of the hops from here; the first one has what the turns of this hop left
def Hops(as: Tr.Acts(), +o: Maybe<&2, Lists()>, +hs: N.Halfs(), +a: Wk.Aim, +q: Ck.Rule, +ev: I.Env, +two: Nat, +x: Hs.Spot, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Gc.And(Over(o, hs), Hs.Over(a, x, q, ev))
    case Con{Tr.Act.host{+w}, rest}:
      Hops(rest, o, hs, a, q, ev, two, x, d, w)
    case Con{Tr.Act.bulk{+d1, +u}, rest}:
      Hops(rest, o, hs, a, q, ev, two, x, d1, u)
    case Con{Tr.Act.turn{}, +rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Hp.Ex(N.Halfs(), ks => Hp.Ex(Maybe<&2, Lists()>, k => Gc.And(Gc.And(Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs), Gc.And({hs == List.append(&2, N.Half, gs, ks) : N.Halfs()}, Pays.if(o, gs, k))),
        Gc.Alt(Gc.And(Hs.Inside(q, two, d, v, d1, u), Hops(rest, k, ks, a, q, ev, two, x, d1, u)),
          Hp.Ex(Isq.How, how => Hp.Ex(Hs.Spot, y => Hp.Ex(Nt.Ins, c => Gc.And(Gc.And(Hs.Spot.code(x, c, q, ev), Hs.Gone(how, y, ev, Hs.Spot.tags(x, c, q, ev))), Gc.And(Gc.And(Hs.Jump(how, q, I.Env.n(I.Env.at(ev, Hs.Spot.f(x))), two, d, v, d1, u), Hs.Spot.begins(y, ev, d1, u)),
            Hops(rest, Rest.if(k), ks, a, q, ev, two, y, d1, u)))))))))))))

# The law
# -------

# as Reaches of ./lanes_hops.bend, with these Hops
def Reaches(+o: Maybe<&2, Lists()>, +w: Wy.Want, +group: Bool, +a: Wk.Aim, +ev: I.Env, +q: Ck.Rule, +ps: Bl.Spots(), +two: Nat, +x: Hs.Spot, +nf: Nat, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(Gc.And(Sy.Along(as, bs), Gc.And(Gc.Le(Wy.Turns(bs), Wy.Most(nf, ev)), Wy.Cells(List.length(&2, Tr.Act, as), bs, group, two, zh, vh))), Gc.And(Wy.Far(a, bs), Gc.And(Tr.Track(bs, two, z, v, z2, u, hs),
    Gc.And(Gc.And(Wy.Meets(a, ev, two, z2, u), Gc.And(Hops(bs, o, hs, a, q, ev, two, x, z, v), Hs.Forked(Iq.Forks(q), hs))), Gc.And(Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, two, z, v), Wy.Want.gets(w, a, ev, two, z, v, bs))))))))))

def Aims.all(+l: Nat, +group: Bool, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +nf: Nat, +q: Ck.Rule, +ps: Bl.Spots(), +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +oks: List<&2, Bool>) -> Type:
  @+a: Wk.Aim -> @+w: Wy.Want -> @+o: Maybe<&2, Lists()> -> Wy.Want.given(w, a, l, ev, f, us, nf, I.St.nt(st, ev, oks), as) -> Given(o, a, ev, nf, f, us, I.St.nt(st, ev, oks)) -> Wr.To(q, a, Hr.HopRun(q, nf, c, us, st, ev, oks), I.Env.fs(ev)) ->
    Reaches(o, w, group, a, ev, q, ps, Nat.double(I.Env.top(ev)), Hs.Spot{nf, f, us, st, oks}, nf, z, v, as, zh, vh)

# LAW, open: Ways.hops.law with the order of the forks. It asks the same
def Order.law() -> Type:
  @+l: Nat -> @+group: Bool -> @+ev: I.Env -> @+st: I.St -> @+f: Nt.Fn -> @+us: Bl.Words() -> @+c: Nt.Ins -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+nf: Nat -> @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() ->
    {I.Env.xs(ev) == Nil{} : Md.Bytes()} -> {Md.Plain(I.Env.most(ev)) == False{} : Bool} -> {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> {Sy.Is.first(l) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> Wy.Marked(q) -> Iq.Runs(I.Env.fs(ev)) -> {Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>} ->
      Wy.Begins(ev, st, f, us, z, v) -> Tr.Track(as, Nat.double(I.Env.top(ev)), z, v, zh, vh, hh) -> Sy.Hosted(as, False{}, l, Nat.double(I.Env.top(ev)), z, v) -> {Sy.Shut(ps, q) == True{} : Bool} ->
        Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks) & Aims.all(l, group, ev, st, f, us, c, z, v, nf, q, ps, as, zh, vh, oks)>
