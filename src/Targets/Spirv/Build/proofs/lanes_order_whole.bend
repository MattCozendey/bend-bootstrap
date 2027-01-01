import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/tagged_hop.bend as Tg
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_hop.bend as H
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_hop.bend as Hr
import ../../Link/proofs/ruled_ins_turns.bend as Itq
import ../../Link/proofs/ruled_ins_walk.bend as Wr
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/more.bend as Mo
import ../../Model/shared/memory.bend as Mm
import ./lanes_block.bend as Bl
import ./lanes_follow.bend as F
import ./lanes_hops.bend as Hs
import ./lanes_framed.bend as Fd
import ./lanes_hops_more.bend as Hm
import ./lanes_now.bend as N
import ./lanes_order_frames.bend as Fm
import ./lanes_sent.bend as Se
import ./lanes_says.bend as Sy
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_turns_order.bend as Oo
import ./lanes_ways.bend as Wy
import Base

# The forks of a way in their order: the whole law, and what it takes
# ===================================================================
#
# Ways.order.law of ./lanes_turns_order.bend speaks of the answers of the collector that Follows.any gives (./lanes_hops_more.bend). Nothing says which answers these are, so the order of the forks that another proof shows with its own answers cannot be joined to them. So the order has to stand there,
# at the same answers and the same steps:
#
#   Follows.sent      TEXT: Follows.any as it was before the order came into it, and for each list as that Native makes on the way to a stop (Asked), the frames that these steps of the model make (Frames of ./lanes_sent.bend) are some of as in this order
#   Ways.with.law     OPEN: Ways.hops.law with any clause E on the steps of the model, when Follows gives it there (Follows.with). The way of the lane goes beside these steps (Par). The proof does not look at E
#
# LEMMA order: Ways.order.law with Follows.sent in place of Follows.any, from Ways.with.law alone.
#
# Follows.more now says the order itself, with more premises, so Follows.with does not fit it: the order for that text comes from ./lanes_hops_law.bend.

# A clause on the steps
# ---------------------

# what the user says of x, for the way from the stop to the aim in the program
def Given(-X: Data) -> Type:
  X -> Wk.Aim -> P.Stop -> P.Fs() -> Data

# what is known then of the steps of the model from the machine, so many of them
def Clause(-X: Data) -> Type:
  X -> Lr.Nums -> Nat -> Md.Cfg -> U32 -> Data

def Runs.with(-X: Data, -E: Clause(X), +x: X, +k: Nat, +ak: Mo.Asks, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg) -> Data:
  Sigma<&2, &2, Nat, n => K.P2(Li.Le(n, k), K.P2(Hm.Path(n, ak, nr, a, ev, nf, f0, b, us, st, oks, c), E(x)(I.Env.n(ev))(n)(c)(I.Env.most(ev))))>

# as Follows.more of ./lanes_hops_more.bend
def Follows.with(-X: Data, -G: Given(X), -E: Clause(X), +ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env) -> Type:
  @+nf: Nat -> @+f: Nt.Fn -> @+us: List<&2, Nt.Wd> -> @+b: Nt.Ins -> @+st: I.St -> @+mc: I.Mch -> Wr.Fit(nr, ev, I.Mch.m(mc)) -> {Wr.Code(nr, f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>} -> H.Comes(f, us, ev, H.Low(), st, I.Mch.m(mc), I.Mch.gs(mc), I.Mch.cfg(mc)) ->
    Sigma<&2, &1, List<&2, Bool>, oks => Ce.P2T(Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks), @+a: Wk.Aim -> @+x: X -> G(x)(a)(P.Stop{nf, f, us, I.St.nt(st, ev, oks)})(I.Env.fs(ev)) -> Wr.To(nr, a, Tg.Plain(Hr.TagRun(nr, nf, b, us, st, ev, oks)), I.Env.fs(ev)) ->
      Runs.with(X, E, x, Itq.Most(nf, Wr.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)), ak, nr, a, ev, nf, f, b, us, st, oks, I.Mch.cfg(mc)))>

def Follows.with.any(-X: Data, -G: Given(X), -E: Clause(X), +ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env) -> Type:
  @+xs: Md.Bytes() -> @+qs: Md.Bytes() -> Follows.with(X, G, E, ak, nr, Hm.Env.streams(ev, xs, qs))

# The way with the clause
# -----------------------

# the acts bs of the lane from z and v are beside steps of the model of which E speaks
def Beside(-X: Data, -E: Clause(X), +x: X, +ev: I.Env, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +bs: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(F.Sides(), ss => Hp.Ex(Md.Cfg, c => Hp.Ex(Md.Cfg, c2 => Hp.Ex(Bool, last => Gc.And({bs == F.Lane.acts(ss) : Tr.Acts()}, Gc.And(F.Par(ss, two, I.Env.most(ev), False{}, last, c, z, v, c2, z2, u), E(x)(I.Env.n(ev))(F.Model.steps(ss))(c)(I.Env.most(ev))))))))

# as Reaches of ./lanes_hops.bend, with one clause more at the end of the turns
def Reaches(-X: Data, -E: Clause(X), +x0: X, +w: Wy.Want, +group: Bool, +a: Wk.Aim, +ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +two: Nat, +x: Hs.Spot, +nf: Nat, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(Gc.And(Sy.Along(as, bs), Gc.And(Gc.Le(Wy.Turns(bs), Wy.Most(nf, ev)), Wy.Cells(List.length(&2, Tr.Act, as), bs, group, two, zh, vh))), Gc.And(Wy.Far(a, bs), Gc.And(Tr.Track(bs, two, z, v, z2, u, hs),
    Gc.And(Gc.And(Wy.Meets(a, ev, two, z2, u), Gc.And(Hs.Hops(bs, a, q, ak, ev, two, x, z, v), Gc.And(Hs.Forked(Iq.Forks(q), hs), Beside(X, E, x0, ev, two, z, v, bs, z2, u)))), Gc.And(Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, two, z, v), Wy.Want.gets(w, a, ev, two, z, v, bs))))))))))

def Aims.with(-X: Data, -G: Given(X), -E: Clause(X), +l: Nat, +group: Bool, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +nf: Nat, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +oks: List<&2, Bool>) -> Type:
  @+a: Wk.Aim -> @+w: Wy.Want -> @+x: X -> G(x)(a)(P.Stop{nf, f, us, I.St.nt(st, ev, oks)})(I.Env.fs(ev)) -> Wy.Want.given(w, a, l, ev, f, us, nf, I.St.nt(st, ev, oks), as) -> Wr.To(q, a, Hr.HopRun(q, nf, c, us, st, ev, oks), I.Env.fs(ev)) -> Reaches(X, E, x, w, group, a, ev, q, ak, ps, Nat.double(I.Env.top(ev)), Hs.Spot{nf, f, us, st, oks}, nf, z, v, as, zh, vh)

# LAW, open: Ways.hops.law of ./lanes_hops.bend with the clause
def Ways.with.law() -> Type:
  @-X: Data -> @-G: Given(X) -> @-E: Clause(X) -> @+l: Nat -> @+group: Bool -> @+ev: I.Env -> @+st: I.St -> @+f: Nt.Fn -> @+us: Bl.Words() -> @+c: Nt.Ins -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+nf: Nat -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+ps: Bl.Spots() -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() ->
    {I.Env.xs(ev) == Nil{} : Md.Bytes()} -> {Md.Plain(I.Env.most(ev)) == False{} : Bool} -> {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> {Sy.Is.first(l) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> Wy.Marked(q) -> Iq.Runs(I.Env.fs(ev)) -> {Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>} ->
      Wy.Begins(ev, st, f, us, z, v) -> Tr.Track(as, Nat.double(I.Env.top(ev)), z, v, zh, vh, hh) -> Sy.Hosted(as, False{}, l, Nat.double(I.Env.top(ev)), z, v) -> {Sy.Shut(ps, q) == True{} : Bool} -> Follows.with.any(X, G, E, ak, q, ev) ->
        Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks) & Aims.with(X, G, E, l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, oks)>

# The order
# ---------

def Lists() -> Data:
  Maybe<&2, List<&2, Nat>>

def Sent(+as: Lists(), +n: Lr.Nums, +k: Nat, +c: Md.Cfg, +most: U32) -> Data:
  Fd.Ordered(as, n, Se.Frames(k, c, most))

def Asked(+as: Lists(), +a: Wk.Aim, +g: P.Stop, +fs: P.Fs()) -> Data:
  Fd.Asked(as, a, g, fs)

# TEXT for Follows.any of ./lanes_hops_more.bend
def Follows.sent(+ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env) -> Type:
  Follows.with.any(Lists(), as => a => g => fs => Asked(as, a, g, fs), as => n => k => c => most => Sent(as, n, k, c, most), ak, nr, ev)

# Ways.order.law of ./lanes_turns_order.bend with this text
def Ways.sent.law() -> Type:
  @+l: Nat -> @+group: Bool -> @+ev: I.Env -> @+st: I.St -> @+f: Nt.Fn -> @+us: Bl.Words() -> @+c: Nt.Ins -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+nf: Nat -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+ps: Bl.Spots() -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() ->
    {I.Env.xs(ev) == Nil{} : Md.Bytes()} -> {Md.Plain(I.Env.most(ev)) == False{} : Bool} -> {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> {Sy.Is.first(l) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> Wy.Marked(q) -> Iq.Runs(I.Env.fs(ev)) -> {Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>} ->
      Wy.Begins(ev, st, f, us, z, v) -> Tr.Track(as, Nat.double(I.Env.top(ev)), z, v, zh, vh, hh) -> Sy.Hosted(as, False{}, l, Nat.double(I.Env.top(ev)), z, v) -> {Sy.Shut(ps, q) == True{} : Bool} -> Follows.sent(ak, q, ev) ->
        Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks) & Oo.Aims.all(l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, oks)>

def order.part(as: Lists(), +n: Lr.Nums, +ks: N.Halfs(), +hs: N.Halfs(), h: Fd.Ordered(as, n, ks), p: Fm.Part(hs, ks)) -> Fd.Ordered(as, n, hs):
  match as h:
    case None{} _:
      Unit{}
    case Some{+ls} o:
      Fm.pushed(ls, n, ks, hs, o, p)

def ordered(+as: Lists(), +ev: I.Env, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +bs: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), t: Tr.Track(bs, two, z, v, z2, u, hs), h: Beside(Lists(), x => n => k => c => most => Sent(x, n, k, c, most), as, ev, two, z, v, bs, z2, u)) -> Fd.Ordered(as, I.Env.n(ev), hs):
  (+ss, (+c, (+c2, (+last, (+e, (+p, +o)))))) = h
  order.part(as, I.Env.n(ev), Se.Frames(F.Model.steps(ss), c, I.Env.most(ev)), hs, o, Fm.forks(ss, two, I.Env.most(ev), False{}, last, c, z, v, c2, z2, u, hs, p, (%e : Tr.Track(_, two, z, v, z2, u, hs); t)))

def reaches(+as0: Lists(), +w: Wy.Want, +group: Bool, +a: Wk.Aim, +ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +two: Nat, +x: Hs.Spot, +nf: Nat, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers,
  h: Reaches(Lists(), y => n => k => c => most => Sent(y, n, k, c, most), as0, w, group, a, ev, q, ak, ps, two, x, nf, z, v, as, zh, vh)) -> Oo.Reaches(as0, w, group, a, ev, q, ak, ps, two, x, nf, z, v, as, zh, vh):
  (+bs, (+z2, (+u, (+hs, (h1, (h2, (+h3, ((h4, (h5, (h6, h7))), h8)))))))) = h
  (bs, (z2, (u, (hs, (h1, (h2, (h3, ((h4, (h5, (h6, ordered(as0, ev, two, z, v, bs, z2, u, hs, h3, h7)))), h8))))))))

def all(+l: Nat, +group: Bool, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +nf: Nat, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +oks: List<&2, Bool>, fair: Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks),
  go: Aims.with(Lists(), x => a => g => fs => Asked(x, a, g, fs), x => n => k => c1 => most => Sent(x, n, k, c1, most), l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, oks)) -> Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks) & Oo.Aims.all(l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, oks):
  (fair, +a => +w => +as0 => hi => hg => ht => reaches(as0, w, group, a, ev, q, ak, ps, Nat.double(I.Env.top(ev)), Hs.Spot{nf, f, us, st, oks}, nf, z, v, as, zh, vh, go(a)(w)(as0)(hi)(hg)(ht)))

def some(+l: Nat, +group: Bool, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +nf: Nat, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers,
  h: Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks) & Aims.with(Lists(), x => a => g => fs => Asked(x, a, g, fs), x => n => k => c1 => most => Sent(x, n, k, c1, most), l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, oks)>) ->
  Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks) & Oo.Aims.all(l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, oks)>:
  (+oks, (fair, go)) = h
  (oks, all(l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, oks, fair, go))

# LEMMA
def order(way: Ways.with.law()) -> Ways.sent.law():
  +l => +group => +ev => +st => +f => +us => +c => +z => +v => +nf => +q => +ak => +ps => +as => +zh => +vh => +hh => p1 => p2 => p3 => p4 => p5 => p6 => p7 => p8 => p9 => p10 => p11 => p12 =>
    some(l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh,
      way(Lists())(x => a => g => fs => Asked(x, a, g, fs))(x => n => k => c1 => most => Sent(x, n, k, c1, most))(l)(group)(ev)(st)(f)(us)(c)(z)(v)(nf)(q)(ak)(ps)(as)(zh)(vh)(hh)(p1)(p2)(p3)(p4)(p5)(p6)(p7)(p8)(p9)(p10)(p11)(p12))
