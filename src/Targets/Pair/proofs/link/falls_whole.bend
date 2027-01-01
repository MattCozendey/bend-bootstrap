# A whole step of the pair has no more turns at its end, when nobody made a new call
# ==================================================================================
#
# End.law of goes.bend lets a message say nothing when the turns got less. This says that it happens only finitely often in a row: from l on at most Sz.turns(l) times,
# until a role offers a call (a fork in its message) or the outside does (a submit in its row).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./marks.bend as Ma
import ./sizes.bend as Sz
import ./turns.bend as Tu
import ./goes_on.bend as On
import ./falls.bend as F
import ./falls_row.bend as R
import ./falls_step.bend as S

# what a take does. v: who is looked at first. w: the role that was taken in, or ended
type Take is Data:
  Take.told{v: L.Who, w: L.Who, ps: List<&2, L.Part>, ns: List<&2, Ro.Note>, last: Ro.Last, q: Maybe<&2, L.Body>}
  Take.died{v: L.Who, w: L.Who}
  Take.lost{w: L.Who}
  Take.wake{v: L.Who, c: U32}
  Take.idle{v: L.Who}

def take(t: Take, +l: L.Link) -> L.Link:
  match t:
    case Take.told{+v, +w, +ps, +ns, +x, +q}:
      L.Link.told(L.Link.taken(On.looked(l, v), w), w, ps, ns, x, q)
    case Take.died{+v, +w}:
      L.Link.died(L.Link.taken(On.looked(l, v), w), w)
    case Take.lost{+w}:
      L.Link.died(l, w)
    case Take.wake{+v, +c}:
      L.Link.wake(On.looked(l, v), c)
    case Take.idle{+v}:
      On.looked(l, v)

def takes(ts: List<&2, Take>, l: L.Link) -> L.Link:
  match ts:
    case Nil{}:
      l
    case Con{+t, +rest}:
      takes(rest, take(t, l))

def Take.is_quiet(t: Take) -> Data:
  match t:
    case Take.told{_, _, _, ns, _, _}:
      F.NoForks(ns)
    case Take.died{_, _}:
      Unit
    case Take.lost{_}:
      Unit
    case Take.wake{_, _}:
      Unit
    case Take.idle{_}:
      Unit

def Quiet(ts: List<&2, Take>) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+t, rest}:
      K.P2(Take.is_quiet(t), Quiet(rest))

# from the row of the outside to the message of the pair
def step(+ws: List<&2, L.Who>, +ss: List<&2, Ro.Say<L.Body>>, +ts: List<&2, Take>, +cs: List<&2, On.Cell>, +is_last: Bool, +l: L.Link) -> L.Out:
  L.Link.out_of(R.Launch.link(L.Link.launch(R.Launch.link(L.Link.launch(L.Link.clean(On.give_ups(cs, takes(ts, L.Link.says(ss, L.Link.next(l, ws))))), L.Who.two{})), L.Who.one{})), is_last)

def Step.law(+ws: List<&2, L.Who>, +ss: List<&2, Ro.Say<L.Body>>, +ts: List<&2, Take>, +cs: List<&2, On.Cell>, +is_last: Bool, +l: L.Link) -> Type:
  F.NoSubmits(ss) -> Quiet(ts) -> Tu.Le(Sz.turns(R.Out.link(step(ws, ss, ts, cs, is_last, l))), Sz.turns(l))

def took(t: Take, +v: Ma.Calls(), +l: L.Link, h: F.Falls(v, l), q: Take.is_quiet(t)) -> F.Falls(v, take(t, l)):
  match t:
    case Take.told{+a, +w, +ps, +ns, +x, +y}:
      F.told(v, L.Link.taken(On.looked(l, a), w), w, ps, ns, x, y, F.taken(v, On.looked(l, a), w, S.act(v, l, a, h)), q)
    case Take.died{+a, +w}:
      S.died(v, L.Link.taken(On.looked(l, a), w), w, F.taken(v, On.looked(l, a), w, S.act(v, l, a, h)))
    case Take.lost{+w}:
      S.died(v, l, w, h)
    case Take.wake{+a, +c}:
      S.wake(v, On.looked(l, a), c, S.act(v, l, a, h))
    case Take.idle{+a}:
      S.act(v, l, a, h)

def tooks(ts: List<&2, Take>, +v: Ma.Calls(), +l: L.Link, h: F.Falls(v, l), q: Quiet(ts)) -> F.Falls(v, takes(ts, l)):
  match ts q:
    case Nil{} _:
      h
    case Con{+t, +rest} Tuple{a, b}:
      tooks(rest, v, take(t, l), took(t, v, l, h, a), b)

def gives(cs: List<&2, On.Cell>, +v: Ma.Calls(), +l: L.Link, h: F.Falls(v, l)) -> F.Falls(v, On.give_ups(cs, l)):
  match cs:
    case Nil{}:
      h
    case Con{On.Cell{+w, +k}, +rest}:
      gives(rest, v, L.Link.give_up(l, w, k), S.give_up(v, l, w, k, h))

# LAW
def whole(+ws: List<&2, L.Who>, +ss: List<&2, Ro.Say<L.Body>>, +ts: List<&2, Take>, +cs: List<&2, On.Cell>, +is_last: Bool, +l: L.Link) -> Step.law(ws, ss, ts, cs, is_last, l):
  p => q =>
    +v = {L.Link.calls(l) : Ma.Calls()}
    +a = {L.Link.says(ss, L.Link.next(l, ws)) : L.Link}
    +b = {takes(ts, a) : L.Link}
    +c = {L.Link.clean(On.give_ups(cs, b)) : L.Link}
    +d = {R.Launch.link(L.Link.launch(c, L.Who.two{})) : L.Link}
    +e = {R.Launch.link(L.Link.launch(d, L.Who.one{})) : L.Link}
    S.less(l, R.Out.link(L.Link.out_of(e, is_last)), R.out_of(v, e, is_last, R.launch(v, d, L.Who.one{}, R.launch(v, c, L.Who.two{}, S.clean(v, On.give_ups(cs, b), gives(cs, v, b, tooks(ts, v, a, F.says(ss, v, L.Link.next(l, ws), F.next(v, l, ws, S.start(l)), p), q)))))))
