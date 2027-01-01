# What each turn of a hop does beyond its rule
# ============================================
#
# For Ways.hops.law of ./lanes_hops.bend. Turn.more and Turn.stays of ../../Machine/proofs/host/more.bend speak of one turn. Follows.more says them of the steps of the model along the run of Native: it is `follows` of ../../Link/proofs/ruled_ins_turns.bend, whose path says at each step also More.at. Without a proof yet: the law takes it as
# a premise. What is on words of the turn holds where the run of Native has the right words: Asked of ../../Link/proofs/asked.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/tagged_hop.bend as Tg
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/host/kept.bend as Kt
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/more.bend as Mo
import ../../Machine/proofs/host/sure.bend as Su
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_hop.bend as H
import ../../Link/proofs/asked.bend as Ad
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_hop.bend as Hq
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ../../Link/proofs/ruled_ins_turns.bend as Itq
import ../../Link/proofs/ruled_ins_walk.bend as Wkq
import ../../Link/proofs/layout.bend as Ly
import ../../Link/impl.bend as Lk
import ../../../shared/place.bend as Pl
import ../../Code/impl.bend as Cd
import ../../../../Compiler/Native/proofs/checked_grows.bend as Cg
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/turn_memory.bend as Mt
import ../../Machine/proofs/host/turns.bend as Tu
import ./lanes_follow.bend as F
import ./lanes_framed.bend as Fd
import ./lanes_sent.bend as Se
import ./lanes_state.bend as S
import ./lanes_bulk_touches.bend as Bo
import ./lanes_ways.bend as Wy

# The steps
# ---------

# what the turn from us and m does. inside: it is no jump of Native
def Turn.more(inside: Bool, +ak: Mo.Asks, +us: List<&2, U32>, +m: Mm.Buffers) -> Data:
  match inside:
    case True{}:
      Gc.And({Mo.Turn.more(ak, us, m) == True{} : Bool}, {Mo.Turn.stays(ak, us, m) == True{} : Bool})
    case False{}:
      {Mo.Turn.more(ak, us, m) == True{} : Bool}

# and behind an answer of the host of many lanes it puts the number of the pages away, as no other turn does
def Turn.does(inside: Bool, +ak: Mo.Asks, +us: List<&2, U32>, +m: Mm.Buffers, +most: U32) -> Data:
  Gc.And(Turn.more(inside, ak, us, m), Gc.Alt({Md.Gives(most) == False{} : Bool}, {Mo.Turn.tells(us, m) == True{} : Bool}))

# the step from c is one of the operation with a mark, or the end of a dispatch, or such a turn
# at a mark the frame is one of the slice with the eight words that a turn with cells uses, and the third word of the mark is 0 (gap 4 of handover/gaps/HOPS.txt)
def Cells(+us: List<&2, U32>, +m: Mm.Buffers) -> Data:
  Hp.Ex(U32, pc => Gc.And(S.Vars.has(us, Ma.Pc(), pc), Gc.Alt({Mo.Is(Me.Read(m, 3, pc), 189) == False{} : Bool},
    Hp.Ex(Nat, g => Gc.And(Gc.And(S.Vars.has(us, Ma.Fp(), Bo.Frame(g)), Bo.Room(g, Mk.Two.of(us))), {Me.Read(m, 3, U32.add(pc, 2)) == Some{0} : Maybe<&2, U32>})))))

# a dispatch of a function ends with no request (3): only the start and the turn ask for one
def No.request(+us: List<&2, U32>, +m: Mm.Buffers) -> Data:
  {Bool.and(F.Is.over(Me.At(U32, us, Ma.Run(), 0)), Mo.Is(Me.Read(m, 0, 0), 3)) == False{} : Bool}

def More.at(+inside: Bool, +ak: Mo.Asks, +c: Md.Cfg, +most: U32) -> Data:
  match c:
    case Md.Cfg.on{+us, +m, +b, +r}:
      Gc.And(Gc.Alt({Mk.Cfg.mark(Md.Cfg.on{us, m, b, r}) == True{} : Bool}, Gc.Alt({Me.At(U32, us, Ma.Run(), 0) == Some{0} : Maybe<&2, U32>}, Turn.does(inside, ak, Su.Full(Su.Short(us, most), us), Su.Turn.sees(Su.Full(Su.Short(us, most), us), m, r, most), most))), Gc.And(Cells(us, m), No.request(us, m)))
    case _:
      Unit

# The path
# --------

# Path of ruled_ins_turns.bend with More.at
def Path(n: Nat, +ak: Mo.Asks, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg) -> Data:
  match n:
    case 0n:
      Itq.End(nr, a, ev, nf, f0, b, us, st, oks, c)
    case 1n+m:
      Either<&2, &2, K.P2(K.P2({Kt.Step.kept(Iq.Host(nr), c, I.Env.most(ev)) == True{} : Bool}, More.at(True{}, ak, c, I.Env.most(ev))), Path(m, ak, nr, a, ev, nf, f0, b, us, st, oks, Mk.Step(c, I.Env.most(ev)))),
        Sigma<&2, &2, Nat, p => Sigma<&2, &2, Isq.How, how => Sigma<&2, &2, Nt.Fn, g => Sigma<&2, &2, List<&2, Nt.Wd>, vs => Sigma<&2, &2, I.St, t => Sigma<&2, &2, List<&2, Bool>, oks2 => Sigma<&2, &2, Nt.Ins, b2 =>
          K.P2(K.P2(Itq.Jumps(nr, ev, nf, f0, b, us, st, oks, c, p, how, g, vs, t, oks2, b2), More.at(False{}, ak, c, I.Env.most(ev))), Path(m, ak, nr, a, ev, p, g, b2, vs, t, oks2, Mk.Step(c, I.Env.most(ev))))>>>>>>>>

# the last of the n steps from c is a jump of Native
def Jumped(+ev: I.Env, +nr: Ck.Rule, +n: Nat, +c: Md.Cfg) -> Data:
  Hp.Ex(Nat, p => Hp.Ex(Isq.How, how => Hp.Ex(Nt.Fn, f => Gc.And({n == 1n+p : Nat}, Itq.Ins.at(how, nr, I.Env.at(ev, f), Mk.Steps(p, c, I.Env.most(ev)))))))

# the way to a stop ends with the jump to it, and not in the function that begins there
def Ends(a: Wk.Aim, +ev: I.Env, +nr: Ck.Rule, +n: Nat, +c: Md.Cfg) -> Data:
  match a:
    case Wk.Aim.stop{_}:
      Jumped(ev, nr, n, c)
    case _:
      Unit

# the lane takes a turn at c, and its instruction writes a word of the arrays
def Sets(c: Md.Cfg) -> Data:
  match c:
    case Md.Cfg.on{+us, +m, _, _}:
      Hp.Ex(Ck.Rule, zo => Hp.Ex(U32, two => Hp.Ex(U32, pc => Hp.Ex(U32, fp => Hp.Ex(U32, e => Hp.Ex(U32, d => Hp.Ex(U32, xl => Hp.Ex(U32, xh => Hp.Ex(U32, yl => Hp.Ex(U32, yh =>
        Gc.And(Gc.And(S.Vars.has(us, Ma.Run(), 1), Gc.And(S.Vars.has(us, Ma.Two(), two), Gc.And(S.Vars.has(us, Ma.Pc(), pc), S.Vars.has(us, Ma.Fp(), fp)))), Mt.Ins(two, zo, m, pc, fp, Ma.Op.number(Ma.Op.flat_set{}), e, d, xl, xh, yl, yh))))))))))))
    case _:
      Empty

# without a host: the arrays at the stop are those of the start, or one of the n steps writes in them. The host gives no pages there, so no other instruction changes their cell
def Arrays(a: Wk.Aim, +ev: I.Env, +st: I.St, +n: Nat, +c: Md.Cfg) -> Data:
  match a:
    case Wk.Aim.stop{P.Stop{_, _, _, Nt.State{+m, _, _, _, _}}}:
      Gc.Alt({Lr.Nums.has_host(I.Env.n(ev)) == True{} : Bool}, Gc.Alt({Nt.Mem.get(m, Nt.Flat.at()) == Nt.Mem.get(I.St.ws(st), Nt.Flat.at()) : Nt.Wd}, Hp.Ex(Nat, i => Gc.And(Gc.Lt(i, n), Sets(Mk.Steps(i, c, I.Env.most(ev)))))))
    case _:
      Unit

# The steps to the aim. as0: the frames that Native makes on the way, or nothing: what these steps push are some of them in this order
def Runs(+k: Nat, +as0: Maybe<&2, List<&2, Nat>>, +ak: Mo.Asks, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg) -> Data:
  Sigma<&2, &2, Nat, n => K.P2(Li.Le(n, k), K.P2(Path(n, ak, nr, a, ev, nf, f0, b, us, st, oks, c), Gc.And(Fd.Ordered(as0, I.Env.n(ev), Se.Frames(n, c, I.Env.most(ev))), Gc.And(Ends(a, ev, nr, n, c), Arrays(a, ev, st, n, c)))))>

# The answers
# -----------

# c asks for y pages of the buffer b, where p are, and behind the answer q are there. They are all given, or there is no room below room for y more than q. It is q, and not p: the host of the first lane may have given pages that the program does not know of
def Gave.at(+room: U32, c: Md.Cfg, c1: Md.Cfg) -> Type:
  match c c1:
    case Md.Cfg.on{+us, +m, +b, +r} Md.Cfg.on{_, +m1, _, _}:
      F.Over(Md.Cfg.on{us, m, b, r}, 4) -> Hp.Ex(U32, a => Hp.Ex(U32, y => Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(S.Control.is(m, 3, a), S.Control.is(m, 4, y)), Gc.And(Gc.And(F.Pages(m, a, p), F.Pages(m1, a, q)),
        Gc.Alt(Gc.Lt(U32.to_nat(room), Nat.add(U32.to_nat(q), U32.to_nat(y))), Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(q)))))))))
    case _ _:
      Unit

# so it is at each step from c that is not bad, up to the first request (3)
def Gave(+nr: Ck.Rule, +room: U32, +most: U32, +c: Md.Cfg) -> Type:
  @+j: Nat -> {Tu.is_bad(Qr.Steps(Iq.Hop(nr), 1n+j, c, most)) == False{} : Bool} -> @none: (@+i: Nat -> Gc.Le(i, j) -> F.Over(Mk.Steps(i, c, most), 3) -> Empty) -> Gave.at(room, Mk.Steps(j, c, most), Mk.Steps(1n+j, c, most))

# What the answers oks of Native are: those of the host where it says them, and fair when the host gives what it can. And the steps to each aim
def Answers(+ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +mc: I.Mch, +oks: List<&2, Bool>) -> Type:
  Ce.P2T(Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks), (@+room: U32 -> {U32.is_lt(room, 65536) == True{} : Bool} -> Gave(nr, room, I.Env.most(ev), I.Mch.cfg(mc)) -> Cg.Fair(nr, U32.to_nat(room), nf, b, us, I.St.nt(st, ev, oks), I.Env.fs(ev))) &
    (@+a: Wk.Aim -> @+as0: Maybe<&2, List<&2, Nat>> -> Fd.Asked(as0, a, P.Stop{nf, f, us, I.St.nt(st, ev, oks)}, I.Env.fs(ev)) -> Wkq.To(nr, a, Tg.Plain(Hq.TagRun(nr, nf, b, us, st, ev, oks)), I.Env.fs(ev)) -> Ad.Asked(ak, nr, Ad.Aim.left(a), nf, b, us, I.St.nt(st, ev, oks), I.Env.fs(ev)) ->
      Runs(Itq.Most(nf, Wkq.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)), as0, ak, nr, a, ev, nf, f, b, us, st, oks, I.Mch.cfg(mc))))

# OPEN, a premise of Ways.hops.law: the steps of `follows` do what ak asks. All that is said of the answers stands here, since they are chosen here
def Follows.more(+ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env) -> Type:
  @+nf: Nat -> @+f: Nt.Fn -> @+us: List<&2, Nt.Wd> -> @+b: Nt.Ins -> @+st: I.St -> @+mc: I.Mch -> Wkq.Fit(nr, ev, I.Mch.m(mc)) -> {Wkq.Code(nr, f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>} -> H.Comes(f, us, ev, H.Low(), st, I.Mch.m(mc), I.Mch.gs(mc), I.Mch.cfg(mc)) ->
    Sigma<&2, &1, List<&2, Bool>, oks => Answers(ak, nr, ev, nf, f, us, b, st, mc, oks)>

# the same with other inputs and requests
def Env.streams(+ev: I.Env, +xs: Md.Bytes(), +qs: Md.Bytes()) -> I.Env:
  I.Env{I.Env.c(ev), I.Env.ds(ev), I.Env.top(ev), I.Env.ps(ev), I.Env.ls(ev), xs, qs, I.Env.most(ev), I.Env.ms(ev)}

def Follows.any(+ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env) -> Type:
  @+xs: Md.Bytes() -> @+qs: Md.Bytes() -> Follows.more(ak, nr, Env.streams(ev, xs, qs))

# Where the functions start
# -------------------------

def Start(at: Maybe<&2, U32>, rest: Mo.Vs()) -> Mo.Vs():
  match at:
    case Some{a}:
      Con{U32.inc(a), rest}
    case None{}:
      rest

def Starts(fs: List<&2, Nt.Fun>, +ps: Pl.Places) -> Mo.Vs():
  match fs:
    case Nil{}:
      Nil{}
    case Con{Nt.Fun{f, _, _}, rest}:
      Start(Pl.Places.get(ps, Lk.Fn.key(f), 5), Starts(rest, ps))

# none of ss is in the len words from a on, but for the one behind the first of them
def Clear(ss: Mo.Vs(), +a: Nat, +len: Nat) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{+s, rest}:
      Bool.not(Nat.is_lt(1n+a, U32.to_nat(s)) && Nat.is_lt(U32.to_nat(s), Nat.add(len, a))) && Clear(rest, a, len)

def Laid.at(at: Maybe<&2, U32>, +len: Nat, +ss: Mo.Vs()) -> Bool:
  match at:
    case Some{a}:
      Clear(ss, U32.to_nat(a), len)
    case None{}:
      True{}

# nothing to keep away from
def laid.one(at: Maybe<&2, U32>, +len: Nat) -> {Laid.at(at, len, Nil{}) == True{} : Bool}:
  match at:
    case Some{_}:
      {==}
    case None{}:
      {==}

# no function starts inside the code of a function. The places that the linker gives are so; I.Env.pe says it not
def Laid(bs: List<&2, Cd.Body>, +ps: Pl.Places, +ss: Mo.Vs()) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{Cd.Body{f, _, _, ws}, rest}:
      Laid.at(Pl.Places.get(ps, Lk.Fn.key(f), 5), List.length(&2, Cd.Word32, ws), ss) && Laid(rest, ps, ss)

def Apart(+ev: I.Env, +ss: Mo.Vs()) -> Data:
  {Laid(Ly.Source.here(I.Env.n(ev), I.Env.c(ev)), I.Env.ps(ev), ss) == True{} : Bool}

def both(+a: Bool, b: Bool, h: {a == True{} : Bool}, g: {b == True{} : Bool}) -> {(a && b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {(_ && b) == True{} : Bool}
  g

def laid.none(bs: List<&2, Cd.Body>, +ps: Pl.Places) -> {Laid(bs, ps, Nil{}) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{+f, _, _, +ws}, +rest}:
      both(Laid.at(Pl.Places.get(ps, Lk.Fn.key(f), 5), List.length(&2, Cd.Word32, ws), Nil{}), Laid(rest, ps, Nil{}), laid.one(Pl.Places.get(ps, Lk.Fn.key(f), 5), List.length(&2, Cd.Word32, ws)), laid.none(rest, ps))

# LAW, open: the steps do what ak asks. A helper has no host. q is also the rule that says which flags the lane may load. A walk takes Starts of its program for ss
def Follows.law() -> Type:
  @+ev: I.Env -> @+q: Ck.Rule -> @+helper: Bool -> @+count: Maybe<&2, Nat> -> @+ss: Mo.Vs() -> @+words: Bool -> {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> Wy.Marked(q) -> Iq.Runs(I.Env.fs(ev)) -> Apart(ev, ss) -> {Mo.Then(helper, Bool.not(Md.Has.host(I.Env.most(ev)))) == True{} : Bool} ->
    Follows.any(Mo.Asks{q, helper, count, ss, words}, q, ev)

# A walk that needs nothing of the words
# --------------------------------------

def Asks.plain(+q: Ck.Rule) -> Mo.Asks:
  Mo.Asks{q, False{}, None{}, Nil{}, False{}}

# LEMMA
def plain(more: Follows.law(), +ev: I.Env, +q: Ck.Rule, +h: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, +m: Wy.Marked(q), +r: Iq.Runs(I.Env.fs(ev))) -> Follows.any(Asks.plain(q), q, ev):
  more(ev)(q)(False{})(None{})(Nil{})(False{})(h)(m)(r)(laid.none(Ly.Source.here(I.Env.n(ev), I.Env.c(ev)), I.Env.ps(ev)))({==})
