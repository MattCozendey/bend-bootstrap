# Ways.hops.law, from its parts
# =============================
#
# The proof of Ways.hops.law of ./lanes_hops.bend from top to bottom. LEMMA law takes what is not yet shown as premises, each with its name:
#
#   Fine.law    the answers of Native are fair when the host gives what it can (Follows.more of ./lanes_hops_more.bend does not say it)
#   Start.law   the machine From of ./lanes_follow.bend is at the start of the function, and the lane knows what it has to (Inv)
#   Meet.law    a path of n steps and the way of the lane go together: Joined
#   Bound.law   the number of the turns
#   Far.law     a way to the start of a function ends with a turn
#   Track.law   the way as a walk of the lane, and its forks
#   Said.law    what each step says and touches
#   Gets.law    what the one who asks for the way wants beyond it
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
import ./lanes_grow_break.bend as Gb
import ./lanes_hops.bend as Ho
import ./lanes_hops_more.bend as Hm
import ./lanes_hops_step.bend as Hq
import ./lanes_hops_walk.bend as Hw
import ./lanes_now.bend as N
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
    {Md.Plain(I.Env.most(ev)) == False{} : Bool} -> {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> Wy.Marked(q) -> Iq.Runs(I.Env.fs(ev)) -> {Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>} -> Wy.Begins(ev, st, f, us, d, v) -> F.Begin(v, m) ->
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

def Met(+ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +a: Wk.Aim, +x: Ho.Spot, +b: Nt.Ins, +n: Nat, +bs: Tr.Acts(), +group: Bool, +as: Tr.Acts(), +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Data:
  Gc.And(Joined(ev, q, ak, a, x, b, n, bs, c, d, v, d2, w), Gc.And(Sy.Along(as, bs), Wy.Cells(List.length(&2, Tr.Act, as), bs, group, Hq.Two(ev), zh, vh)))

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

def run(x: Ho.Spot, +b: Nt.Ins, +q: Ck.Rule, +ev: I.Env, +a: Wk.Aim) -> Data:
  Wr.To(q, a, Ho.Spot.run(x, b, q, ev), I.Env.fs(ev))

# LAW, open, MINE: a path to another start has a jump, its last step is one, and that is a turn
def Far.law() -> Type:
  @+ev: I.Env -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+a: Wk.Aim -> @+x: Ho.Spot -> @+b: Nt.Ins -> @+n: Nat -> @+bs: Tr.Acts() -> @+c: Md.Cfg -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+d2: S.Cpu -> @+w: Mm.Buffers ->
    Joined(ev, q, ak, a, x, b, n, bs, c, d, v, d2, w) -> run(x, b, q, ev, a) -> Wy.Far(a, bs)

# LAW, open, MINE: Ruled of each turn says that the address of a fork is one that the rule names
def Track.law() -> Type:
  @+ev: I.Env -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+a: Wk.Aim -> @+x: Ho.Spot -> @+b: Nt.Ins -> @+n: Nat -> @+bs: Tr.Acts() -> @+c: Md.Cfg -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+d2: S.Cpu -> @+w: Mm.Buffers ->
    Joined(ev, q, ak, a, x, b, n, bs, c, d, v, d2, w) -> Hq.Inv(ev, False{}, v, c) -> Hp.Ex(N.Halfs(), hs => Gc.And(Tr.Track(bs, Hq.Two(ev), d, v, d2, w, hs), Ho.Forked(Iq.Forks(q), hs)))

# LAW, open, MINE
def Said.law() -> Type:
  @+ev: I.Env -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+ps: Bl.Spots() -> @+a: Wk.Aim -> @+x: Ho.Spot -> @+b: Nt.Ins -> @+n: Nat -> @+bs: Tr.Acts() -> @+as: Tr.Acts() -> @+c: Md.Cfg -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+d2: S.Cpu -> @+w: Mm.Buffers ->
    {Sy.Shut(ps, q) == True{} : Bool} -> Sy.Along(as, bs) -> Joined(ev, q, ak, a, x, b, n, bs, c, d, v, d2, w) -> Hq.Inv(ev, False{}, v, c) -> Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, Hq.Two(ev), d, v)

# LAW, open: Want.clear is with the session that has Clear, Counted is MINE
def Gets.law() -> Type:
  @+l: Nat -> @+ev: I.Env -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+a: Wk.Aim -> @+want: Wy.Want -> @+nf: Nat -> @+f: Nt.Fn -> @+us: Bl.Words() -> @+st: I.St -> @+oks: List<&2, Bool> -> @+b: Nt.Ins -> @+n: Nat -> @+bs: Tr.Acts() -> @+as: Tr.Acts() -> @+c: Md.Cfg -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+d2: S.Cpu -> @+w: Mm.Buffers ->
    Wy.Want.given(want, a, l, ev, f, us, nf, I.St.nt(st, ev, oks), as) -> Sy.Along(as, bs) -> Joined(ev, q, ak, a, Ho.Spot{nf, f, us, st, oks}, b, n, bs, c, d, v, d2, w) -> Hq.Inv(ev, False{}, v, c) -> Wy.Want.gets(want, a, ev, Hq.Two(ev), d, v, bs)

# The answers
# -----------

# the program said a request for pages at c, and behind it the host has given them, when there is room below most
def Fills.at(+most: U32, c: Md.Cfg, c1: Md.Cfg) -> Type:
  match c c1:
    case Md.Cfg.on{+us, +m, +b, +r} Md.Cfg.on{_, +m1, _, _}:
      F.Over(Md.Cfg.on{us, m, b, r}, 4) -> Wy.Fills(most, m, m1)
    case _ _:
      Unit

def Good(+q: Ck.Rule, +most: U32, +cap: U32, +c: Md.Cfg) -> Type:
  @+j: Nat -> {Tu.is_bad(Qr.Steps(Iq.Hop(q), 1n+j, c, cap)) == False{} : Bool} -> Fills.at(most, Mk.Steps(j, c, cap), Mk.Steps(1n+j, c, cap))

def Follows.fair(+ak: Mo.Asks, +q: Ck.Rule, +ev: I.Env) -> Type:
  @+nf: Nat -> @+f: Nt.Fn -> @+us: List<&2, Nt.Wd> -> @+b: Nt.Ins -> @+st: I.St -> @+mc: I.Mch -> Wr.Fit(q, ev, I.Mch.m(mc)) -> {Wr.Code(q, f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>} -> H.Comes(f, us, ev, H.Low(), st, I.Mch.m(mc), I.Mch.gs(mc), I.Mch.cfg(mc)) ->
    Sigma<&2, &1, List<&2, Bool>, oks => (@+most: U32 -> {U32.is_lt(most, 65536) == True{} : Bool} -> Good(q, most, I.Env.most(ev), I.Mch.cfg(mc)) -> Cg.Fair(q, U32.to_nat(most), nf, b, us, I.St.nt(st, ev, oks), I.Env.fs(ev))) &
      (@+a: Wk.Aim -> Wr.To(q, a, Tg.Plain(Hr.TagRun(q, nf, b, us, st, ev, oks)), I.Env.fs(ev)) -> Hm.Runs(Itq.Most(nf, Wr.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)), ak, q, a, ev, nf, f, b, us, st, oks, I.Mch.cfg(mc)))>

# LAW, open, STATE: Follows.more must say it itself, for its answers are not free (None of Md.Says says nothing of them where the host gives)
def Fine.law() -> Type:
  @+ak: Mo.Asks -> @+q: Ck.Rule -> @+ev: I.Env -> Hm.Follows.any(ak, q, ev) -> @+xs: Md.Bytes() -> Follows.fair(ak, q, Env(ev, xs))

# LAW, open, STATE: each answer on the way gives what it can, so each answer of the model does. Gives must say also that the program knew the number of the pages when it asked: the model has the pages that it knows of
def Good.law() -> Type:
  @+ev: I.Env -> @+q: Ck.Rule -> @+most: U32 -> @+group: Bool -> @+k: Nat -> @+c: Md.Cfg -> @+as: Tr.Acts() -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+zh: S.Cpu -> @+vh: Mm.Buffers ->
    {U32.is_lt(most, 65536) == True{} : Bool} -> Hq.Inv(ev, False{}, v, c) -> F.Hosted(as, False{}, I.Env.most(ev), Hq.Two(ev), d, v) -> Cut(ev, q, group, k, c, as, d, v, zh, vh) -> Wy.Gives(as, most, Hq.Two(ev), d, v) -> Good(q, most, I.Env.most(ev), c)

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
    case I.Env{_, _, _, _, _, _, _, _, _} Ho.Spot{_, _, _, I.St{_, _, _}, _} Isq.How.jump{_} Ho.Spot{_, _, _, I.St{_, _, _}, _}:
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
