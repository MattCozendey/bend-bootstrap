# The run of a lane passes Asked: the whole law from its parts
# ============================================================
#
# FACT asked: Asked.law of ./lanes_hops_asked.bend, with the premise Fits of ./lanes_hops_asked_case.bend (without it the law is false), from five laws, one for each clause of ../../Link/proofs/asked.bend. Each says it of the same three runs (Ways): to the next call, to the end, and to Rt.output.
#   Sets.law     a helper       what goes into a register
#   Zero.law     a helper       nothing goes to the word 0, and as Count.law
#   Ends.law     the first lane the end of the memory
#   Count.law    the first lane what goes to the word that counts the watched frames
#   Frames.law   each lane      where the frames are
# UNFINISHED: these five are open.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/passes.bend as Ps
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../Machine/proofs/host/more.bend as Mo
import ../../Link/proofs/asked.bend as Ad
import ./lane_named.bend as Nm
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_state.bend as S
import ./lanes_turns.bend as Tu
import ./lanes_hops_asked.bend as As
import ./lanes_hops_asked_case.bend as Ac
import ./lanes_hops_asked_walk.bend as Aw

# The premises
# ------------

# the word that counts the watched frames
def Tally(+s: S.Space) -> Nat:
  Nat.sub(S.Space.watch(s, 0n), 1n)

# the lane l in the space s is at the call c, with the words ws, in the function o
def At(+l: Nat, +y: Rt.Layout, +cs: S.Cells, +s: S.Space, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go) -> Data:
  Gc.And(Gc.And(Nm.Fix.fine(x), Gc.And(Bl.Fix.lanes(x), Gc.And(Bl.Where.fine(p, zs), Bl.Where.is(l, y, cs, s, p)))), Gc.And(Gc.And(As.Regs.start(l, Bl.Lane.state(p, h)), Ac.Fits(l, x, s)),
    Gc.And(Gc.And(Ss.T(Rd.Call.goes(c)), {Ss.Call.is_good(c) == True{} : Bool}), Gc.And(Gc.And(Bl.Lane.tight(x, p, h, zs), Bl.Lane.all(p, h, Ss.Call.trees(c), ws)),
      Gc.And({Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, {Ss.Go.suits(o, c) == True{} : Bool})))))

# The runs
# --------

# as Run of ./lanes_hops_asked.bend, for the part pt
def Run(+pt: Aw.Part, +q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +j: Maybe<&2, Nat>) -> Type:
  @+f: Nt.Fn -> @+b: Nt.Ins -> {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>} -> {Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>} -> Aw.T(Ad.Here(j, n) || Aw.Walk(pt, q, n, b, j, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)))

def Next(+pt: Aw.Part, +q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> Type:
  @+j: Nat -> @+o2: Ss.Go -> @+us: Bl.Words() -> @+k: Ss.Here -> Kr.Goes.kept(q, x, p, h, n, o, ws, j, o2, us, k) -> Tu.Near.call(x, p, h, n, o, ws, j, o2, us, k) -> Run(pt, q, x, p, h, n, o, ws, Some{j})

def End(l: Nat, +pt: Aw.Part, +q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> Type:
  @+r: Nt.Res -> {l == 0n : Nat} -> Kr.Ends.kept(q, x, p, h, n, o, ws, r) -> Tu.Near.end(x, p, h, n, o, ws, r) -> Run(pt, q, x, p, h, n, o, ws, None{})

def Output(+pt: Aw.Part, +q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> Type:
  @+r: Nt.Res -> @+f: Nt.Fn -> @+b: Nt.Ins -> @+i: Nat -> @+us: Bl.Words() -> @+t: Nt.State -> Tu.Near.end(x, p, h, n, o, ws, r) -> {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>} -> {Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>} ->
    Pc.Passes(q, n, b, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x), Ps.Stop{i, Nt.Fn.rt{Sl.Rt.output()}, us, t}) -> Run(pt, q, x, p, h, n, o, ws, Some{i})

def Ways(+l: Nat, +pt: Aw.Part, +q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> Type:
  Next(pt, q, x, p, h, n, o, ws) & (End(l, pt, q, x, p, h, n, o, ws) & Output(pt, q, x, p, h, n, o, ws))

# The five laws
# -------------

# LAW, open
def Sets.law() -> Type:
  @+i: Nat -> @+y: Rt.Layout -> @+cs: S.Cells -> @+s: S.Space -> @+n9: Nat -> @+x: Ss.Fix -> @+p: Bl.Where -> @+h: Ss.Here -> @+zs: Gc.Tree -> @+c: Ss.Call -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat ->
    At(1n+i, y, cs, s, x, p, h, zs, c, ws, o) -> Ways(1n+i, Aw.Part.sets{}, Kr.Rule(n9, x, p), x, p, h, n, o, ws)

# LAW, open
def Zero.law() -> Type:
  @+i: Nat -> @+y: Rt.Layout -> @+cs: S.Cells -> @+s: S.Space -> @+n9: Nat -> @+x: Ss.Fix -> @+p: Bl.Where -> @+h: Ss.Here -> @+zs: Gc.Tree -> @+c: Ss.Call -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat ->
    At(1n+i, y, cs, s, x, p, h, zs, c, ws, o) -> Ways(1n+i, Aw.Part.zero{Tally(s)}, Kr.Rule(n9, x, p), x, p, h, n, o, ws)

# LAW, open
def Ends.law() -> Type:
  @+y: Rt.Layout -> @+cs: S.Cells -> @+s: S.Space -> @+n9: Nat -> @+x: Ss.Fix -> @+p: Bl.Where -> @+h: Ss.Here -> @+zs: Gc.Tree -> @+c: Ss.Call -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat ->
    At(0n, y, cs, s, x, p, h, zs, c, ws, o) -> Ways(0n, Aw.Part.ends{}, Kr.Rule(n9, x, p), x, p, h, n, o, ws)

# LAW, open
def Count.law() -> Type:
  @+y: Rt.Layout -> @+cs: S.Cells -> @+s: S.Space -> @+n9: Nat -> @+x: Ss.Fix -> @+p: Bl.Where -> @+h: Ss.Here -> @+zs: Gc.Tree -> @+c: Ss.Call -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat ->
    At(0n, y, cs, s, x, p, h, zs, c, ws, o) -> Ways(0n, Aw.Part.count{Tally(s)}, Kr.Rule(n9, x, p), x, p, h, n, o, ws)

# LAW, open
def Frames.law() -> Type:
  @+l: Nat -> @+y: Rt.Layout -> @+cs: S.Cells -> @+s: S.Space -> @+n9: Nat -> @+x: Ss.Fix -> @+p: Bl.Where -> @+h: Ss.Here -> @+zs: Gc.Tree -> @+c: Ss.Call -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat ->
    At(l, y, cs, s, x, p, h, zs, c, ws, o) -> Ways(l, Aw.Part.frames{Kr.Rule(n9, x, p)}, Kr.Rule(n9, x, p), x, p, h, n, o, ws)

# The whole law
# -------------

# LAW: Asked.law of ./lanes_hops_asked.bend, with Fits
def Asked.law() -> Type:
  @+l: Nat -> @+y: Rt.Layout -> @+cs: S.Cells -> @+s: S.Space -> @+ss: Mo.Vs() -> @+n9: Nat -> @+x: Ss.Fix -> @+p: Bl.Where -> @+h: Ss.Here -> @+zs: Gc.Tree -> @+c: Ss.Call -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat ->
    Nm.Fix.fine(x) -> Bl.Fix.lanes(x) -> Bl.Where.fine(p, zs) -> Bl.Where.is(l, y, cs, s, p) -> As.Regs.start(l, Bl.Lane.state(p, h)) -> Ac.Fits(l, x, s) -> Ss.T(Rd.Call.goes(c)) -> {Ss.Call.is_good(c) == True{} : Bool} -> Bl.Lane.tight(x, p, h, zs) -> Bl.Lane.all(p, h, Ss.Call.trees(c), ws) ->
    {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>} -> {Ss.Go.suits(o, c) == True{} : Bool} ->
    As.Next(As.Lane.asks(l, s, Kr.Rule(n9, x, p), ss), Kr.Rule(n9, x, p), x, p, h, n, o, ws) & (As.End(l, As.Lane.asks(l, s, Kr.Rule(n9, x, p), ss), Kr.Rule(n9, x, p), x, p, h, n, o, ws) & As.Output(As.Lane.asks(l, s, Kr.Rule(n9, x, p), ss), Kr.Rule(n9, x, p), x, p, h, n, o, ws))

# what three parts make of a run
def both(b: Bool, +hp: Bool, +a: Nat, +zo: Ck.Rule, +ss: Mo.Vs(), +nr: Ck.Rule, +n: Nat, +c: Nt.Ins, +j: Maybe<&2, Nat>, +ls: Ad.Wds(), +t: Nt.State, +fs: Ps.Fs(), e1: Aw.T(b || Aw.Walk(Aw.Regs(hp), nr, n, c, j, ls, t, fs)), e2: Aw.T(b || Aw.Walk(Aw.Words(hp, a), nr, n, c, j, ls, t, fs)), e3: Aw.T(b || Aw.Walk(Aw.Part.frames{zo}, nr, n, c, j, ls, t, fs))) ->
  Aw.T(b || Ad.Run.asked(Aw.Ask(hp, a, zo, ss), nr, n, c, j, ls, t, fs)):
  match b:
    case True{}:
      {==}
    case False{}:
      Aw.join(hp, a, zo, ss, nr, n, c, j, ls, t, fs, e1, e2, e3)

def run(+hp: Bool, +a: Nat, +q: Ck.Rule, +ss: Mo.Vs(), +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +j: Maybe<&2, Nat>, r1: Run(Aw.Regs(hp), q, x, p, h, n, o, ws, j), r2: Run(Aw.Words(hp, a), q, x, p, h, n, o, ws, j), r3: Run(Aw.Part.frames{q}, q, x, p, h, n, o, ws, j)) ->
  As.Run(Aw.Ask(hp, a, q, ss), q, x, p, h, n, o, ws, j):
  +f => +b => +e1 => +e2 => both(Ad.Here(j, n), hp, a, q, ss, q, n, b, j, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x), r1(f)(b)(e1)(e2), r2(f)(b)(e1)(e2), r3(f)(b)(e1)(e2))

def ways(+l: Nat, +hp: Bool, +a: Nat, +q: Ck.Rule, +ss: Mo.Vs(), +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), w1: Ways(l, Aw.Regs(hp), q, x, p, h, n, o, ws), w2: Ways(l, Aw.Words(hp, a), q, x, p, h, n, o, ws), w3: Ways(l, Aw.Part.frames{q}, q, x, p, h, n, o, ws)) ->
  As.Next(Aw.Ask(hp, a, q, ss), q, x, p, h, n, o, ws) & (As.End(l, Aw.Ask(hp, a, q, ss), q, x, p, h, n, o, ws) & As.Output(Aw.Ask(hp, a, q, ss), q, x, p, h, n, o, ws)):
  (n1, (e1, u1)) = w1
  (n2, (e2, u2)) = w2
  (n3, (e3, u3)) = w3
  (+j => +o2 => +us => +k => +g => +r => run(hp, a, q, ss, x, p, h, n, o, ws, Some{j}, n1(j)(o2)(us)(k)(g)(r), n2(j)(o2)(us)(k)(g)(r), n3(j)(o2)(us)(k)(g)(r)),
    (+r => +z => +g => +v => run(hp, a, q, ss, x, p, h, n, o, ws, None{}, e1(r)(z)(g)(v), e2(r)(z)(g)(v), e3(r)(z)(g)(v)),
      +r => +f => +b => +i => +us => +t => +v => +nm => +cd => +g => run(hp, a, q, ss, x, p, h, n, o, ws, Some{i}, u1(r)(f)(b)(i)(us)(t)(v)(nm)(cd)(g), u2(r)(f)(b)(i)(us)(t)(v)(nm)(cd)(g), u3(r)(f)(b)(i)(us)(t)(v)(nm)(cd)(g))))

def by(l: Nat, sets: Sets.law(), zero: Zero.law(), ends: Ends.law(), count: Count.law(), frames: Frames.law(), +y: Rt.Layout, +cs: S.Cells, +s: S.Space, +ss: Mo.Vs(), +n9: Nat, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +at: At(l, y, cs, s, x, p, h, zs, c, ws, o)) ->
  As.Next(As.Lane.asks(l, s, Kr.Rule(n9, x, p), ss), Kr.Rule(n9, x, p), x, p, h, n, o, ws) & (As.End(l, As.Lane.asks(l, s, Kr.Rule(n9, x, p), ss), Kr.Rule(n9, x, p), x, p, h, n, o, ws) & As.Output(As.Lane.asks(l, s, Kr.Rule(n9, x, p), ss), Kr.Rule(n9, x, p), x, p, h, n, o, ws)):
  match l at:
    case 0n +st:
      ways(0n, False{}, Tally(s), Kr.Rule(n9, x, p), ss, x, p, h, n, o, ws, ends(y)(cs)(s)(n9)(x)(p)(h)(zs)(c)(ws)(o)(n)(st), count(y)(cs)(s)(n9)(x)(p)(h)(zs)(c)(ws)(o)(n)(st), frames(0n)(y)(cs)(s)(n9)(x)(p)(h)(zs)(c)(ws)(o)(n)(st))
    case 1n+(+i) +st:
      ways(1n+i, True{}, Tally(s), Kr.Rule(n9, x, p), ss, x, p, h, n, o, ws, sets(i)(y)(cs)(s)(n9)(x)(p)(h)(zs)(c)(ws)(o)(n)(st), zero(i)(y)(cs)(s)(n9)(x)(p)(h)(zs)(c)(ws)(o)(n)(st), frames(1n+i)(y)(cs)(s)(n9)(x)(p)(h)(zs)(c)(ws)(o)(n)(st))

# FACT: the law from its five parts
def asked(sets: Sets.law(), zero: Zero.law(), ends: Ends.law(), count: Count.law(), frames: Frames.law()) -> Asked.law():
  +l => +y => +cs => +s => +ss => +n9 => +x => +p => +h => +zs => +c => +ws => +o => +n => +a1 => +a2 => +a3 => +a4 => +a5 => +a6 => +a7 => +a8 => +a9 => +b1 => +b2 => +b3 =>
    by(l, sets, zero, ends, count, frames, y, cs, s, ss, n9, x, p, h, zs, c, ws, o, n, ((a1, (a2, (a3, a4))), ((a5, a6), ((a7, a8), ((a9, b1), (b2, b3))))))
