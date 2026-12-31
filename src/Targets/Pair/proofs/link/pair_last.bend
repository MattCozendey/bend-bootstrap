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
import ./says_law.bend as Sl
import ./pair_parts.bend as Pp

# The step of role two, when main does not run
# --------------------------------------------

type Two is Data:
  # its message
  Two.told{ps: List<&2, L.Part>, ns: List<&2, Ro.Note>, last: Ro.Last, q: Maybe<&2, L.Body>}
  # it ended
  Two.died{}

def two(+l: L.Link, x: Two) -> L.Link:
  match x:
    case Two.told{ps, ns, last, q}:
      L.Link.told(L.Link.taken(l, L.Who.two{}), L.Who.two{}, ps, ns, last, q)
    case Two.died{}:
      L.Link.died(L.Link.taken(l, L.Who.two{}), L.Who.two{})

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

# after the acts: the pair cleans, starts both roles, and speaks
def ends(+l: L.Link) -> L.Link:
  L.Link.with_gone(Pp.Out.link(L.Link.out_of(Pp.Launch.link(L.Link.launch(Pp.Launch.link(L.Link.launch(L.Link.clean(l), L.Who.two{})), L.Who.one{})), True{})), Nil{})

def named(ss: List<&2, Ro.Say<T.Bytes()>>, +h: Pp.Heap()) -> Ne.Says<T.Bytes()>:
  Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{h, Nil{}})

# The number
# ----------

# rank is below most between two steps
def Bound(~rank: L.Link -> Nat, ~most: Nat) -> Type:
  @+e: Pp.Env -> @+t: Ro.Talk -> @+l: L.Link -> @+h: Pp.Heap() -> @+a: Ro.Talk -> @+b: Ro.Talk -> Pp.Begin(e, t, l, h, a, b) -> {Nat.is_le(rank(l), most) == True{} : Bool}

# main does not run at the start of the step, nor in it. h1: the bodies after the row, k: those after the acts. a: the talk of main, that did not change
def Falls(~rank: L.Link -> Nat) -> Type:
  @+e: Pp.Env -> @+t: Ro.Talk -> @+l: L.Link -> @+h: Pp.Heap() -> @+a: Ro.Talk -> @+b: Ro.Talk -> @+ss: List<&2, Ro.Say<T.Bytes()>> -> @+u: Ro.Talk -> @+cs: List<&2, Ro.Claim> -> @+m: L.Link -> @+k: Pp.Heap() -> @+b2: Ro.Talk ->
    {Pp.Env.main(e) == True{} : Bool} -> Pp.Begin(e, t, l, h, a, b) -> {I.s.runs(l, L.Who.one{}) == False{} : Bool} ->
    {Ro.Says.hear(ss, Pp.Env.main(e), Pp.Env.ns(e), t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>} -> Ro.Claims.hold(Pp.Env.r(e), cs) ->
    Did(Ne.Says.has_user(T.Bytes(), ss), Sl.said(named(ss, h), L.Link.next(l, Nil{})), m) -> Pp.Good(e, u, m, k, a, b2) ->
    {I.s.runs(ends(m), L.Who.one{}) || Nat.is_lt(rank(ends(m)), rank(l)) == True{} : Bool}
