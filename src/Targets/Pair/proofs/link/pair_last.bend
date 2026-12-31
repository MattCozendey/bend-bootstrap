# A step of the pair without a choice left
# ========================================
#
# This is what P5 of a pair that is main needs of the link. Without a choice the pair looks at main first, gives no call to the outside, and gives up nothing. So main runs at the end of the step, or
# one number falls. It can fall only finitely often, and each step of main is one that main has not left any more. So main comes to its end.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./rows.bend as R
import ./line.bend as Ln
import ./supply.bend as Su
import ./says_law.bend as Sl
import ./pair_state.bend as Ps
import ./pair_parts.bend as Pp

# The step of role two, when main does not run
# --------------------------------------------

type Two is Data:
  # its message
  Two.told{ps: List<&2, L.Part>, ns: List<&2, Ro.Note>, last: Ro.Last, q: Maybe<&2, L.Body>}
  # it ended
  Two.died{}

# l: the link after the take
def two.at(+l: L.Link, x: Two) -> L.Link:
  match x:
    case Two.told{ps, ns, last, q}:
      L.Link.told(l, L.Who.two{}, ps, ns, last, q)
    case Two.died{}:
      L.Link.died(l, L.Who.two{})

def two(+l: L.Link, x: Two) -> L.Link:
  two.at(L.Link.taken(l, L.Who.two{}), x)

# from l to m by the act x, that is not a step of main
def Did.act(x: L.Acting, -m: L.Link) -> Data:
  match x:
    case L.Acting{+l, L.Act.take{L.Who.two{}}}:
      Sigma<&2, &2, Two, y => {two(l, y) == m : L.Link}>
    case L.Acting{+l, L.Act.wake{+c}}:
      {L.Link.wake(l, c) == m : L.Link}
    case L.Acting{+l, L.Act.idle{}}:
      {l == m : L.Link}
    case L.Acting{_, L.Act.take{_}}:
      Empty

# has_user: the row had the word of the user, so nobody is taken
def Did(has_user: Bool, +l: L.Link, -m: L.Link) -> Data:
  match has_user:
    case True{}:
      {l == m : L.Link}
    case False{}:
      Did.act(L.Link.act(l, L.Who.one{}), m)

# the pair starts both roles, and speaks
def closing(+l: L.Link, +is_last: Bool) -> L.Link:
  L.Link.with_gone(Pp.Out.link(L.Link.out_of(Pp.Launch.link(L.Link.launch(Pp.Launch.link(L.Link.launch(l, L.Who.two{})), L.Who.one{})), is_last)), Nil{})

# after the acts, without a choice
def ends(+l: L.Link) -> L.Link:
  closing(L.Link.clean(l), True{})

def named(ss: List<&2, Ro.Say<T.Bytes()>>, +h: Pp.Heap()) -> Ne.Says<T.Bytes()>:
  Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{h, Nil{}})

# What is known
# -------------
#
# Start and Mid of pair_state.bend without the tokens, which the values need, and not this

def Sure(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk) -> Data:
  K.P2(Sl.Stands(f), K.P2({R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, K.P2(Su.Fa(R.Fix.main(f) && I.s.dead(R.Fix.l0(f), L.Who.one{})),
    K.P2(Ps.Seat(R.Fix.l0(f), R.Fix.d(f), L.Who.one{}, a), Ps.Seat(R.Fix.l0(f), R.Fix.d(f), L.Who.two{}, b)))))

def Starts(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk) -> Data:
  K.P2(Sure(f, a, b), K.P2({L.Side.user(L.Link.side(R.Fix.l0(f), L.Who.one{})) == None{} : Maybe<&2, Ro.Say<L.Body>>}, W.Asked(R.Fix.l0(f), a, R.Fix.t(f))))

# without a request, main and the outside wait for the same
def Owed(+f: R.Fix, +a: Ro.Talk, ask: Maybe<&2, L.Body>) -> Data:
  match ask:
    case None{}:
      W.Asked(R.Fix.l0(f), a, R.Fix.t(f))
    case Some{_}:
      Unit

def Mids(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk) -> Data:
  K.P2(Sure(f, a, b), K.P2({W.wait(R.Fix.t(f)) == Ro.Wait.none{} : Ro.Wait}, K.P2({I.asked(R.Fix.l0(f)) == Nil{} : L.Us()}, K.P2(Ln.Speaks(Sl.first(f, a), L.Side.user(L.Link.side(R.Fix.l0(f), L.Who.one{}))), Owed(f, a, L.Link.ask(R.Fix.l0(f)))))))

# The number
# ----------

# rank is at most `most` between two steps
def Bound(~rank: L.Link -> Nat, ~most: Nat) -> Type:
  @+f: R.Fix -> @+a: Ro.Talk -> @+b: Ro.Talk -> Starts(f, a, b) -> {Nat.is_le(rank(R.Fix.l0(f)), most) == True{} : Bool}

# f: the state at the start, x: the one after the acts, where l0 is the link and t the talk after the row. Main does not run at the start, and is not taken. a, b and a2, b2: the talks of the roles
def Falls(~rank: L.Link -> Nat) -> Type:
  @+f: R.Fix -> @+x: R.Fix -> @+a: Ro.Talk -> @+b: Ro.Talk -> @+a2: Ro.Talk -> @+b2: Ro.Talk -> @+ss: List<&2, Ro.Say<T.Bytes()>> -> @+cs: List<&2, Ro.Claim> ->
    {R.Fix.main(f) == True{} : Bool} -> Starts(f, a, b) -> {I.s.runs(R.Fix.l0(f), L.Who.one{}) == False{} : Bool} ->
    {Ro.Says.hear(ss, True{}, R.Fix.ns(f), R.Fix.t(f)) == Some{Ro.Heard{R.Fix.t(x), cs}} : Maybe<&2, Ro.Heard>} ->
    Did(Ne.Says.has_user(T.Bytes(), ss), Sl.said(named(ss, Sl.heap(f)), L.Link.next(R.Fix.l0(f), Nil{})), R.Fix.l0(x)) -> {R.Fix.main(x) == True{} : Bool} -> Mids(x, a2, b2) ->
    {I.s.runs(ends(R.Fix.l0(x)), L.Who.one{}) || Nat.is_lt(rank(ends(R.Fix.l0(x))), rank(R.Fix.l0(f))) == True{} : Bool}
