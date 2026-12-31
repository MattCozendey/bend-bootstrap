# The step of a pair
# ==================
#
# The words of the law of the step of nest.bend. n: how many steps more the roles are right for.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../../shared/reach.bend as Rc
import ../../Model/host.bend as H
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./rows.bend as R
import ./pair_state.bend as Ps
import ./pair_sight.bend as Sh

# no trace is known, so no step must come far
def free() -> Ro.Due:
  Ro.Due{False{}, 0n, 0n, 0n}

def free.all(cap: Nat) -> Ps.Dues:
  Ps.Dues{free(), free(), free(), cap}

# How many steps a role has left
# ------------------------------

# at most so many, when we count them
def Top(tp: Maybe<&2, Nat>, -i: Nat) -> Data:
  match tp:
    case Some{+j}:
      {Nat.is_le(i, j) == True{} : Bool}
    case None{}:
      Unit

# from n on, and at most tp
def In(-n: Nat, tp: Maybe<&2, Nat>, -i: Nat) -> Data:
  K.P2({Nat.is_le(n, i) == True{} : Bool}, Top(tp, i))

# main that is due can have no step left: then it has nothing more to do. So we count its steps from above, and ask for none
def low(main: Bool, d: Ro.Due, n: Nat) -> Nat:
  match main d:
    case True{} Ro.Due{True{}, _, _, _}:
      0n
    case _ _:
      n

# A role
# ------

# x is right after the talk t, for n steps or more
def Ready(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: Rc.Reach, ~takes: Rc.Reach,
  +n: Nat, +tp: Maybe<&2, Nat>, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: Bo.Names, +x: X, +t: Ro.Talk) -> Type:
  Sigma<Nat, i => In(n, tp, i) & Ro.Role.goes(~X, ~read, ~drive, ~gives, ~takes, i, r, main, due, ns, x, t)>

# x hears the row now, and u is the talk after it
def Busy(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: Rc.Reach, ~takes: Rc.Reach,
  +n: Nat, +tp: Maybe<&2, Nat>, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: Bo.Names, +x: X, +row: T.Bytes(), +u: Ro.Talk) -> Type:
  Sigma<Ro.Talk, t => Sigma<List<&2, Ro.Say<T.Bytes()>>, ss => Sigma<List<&2, Ro.Claim>, cs => {Ro.Says.hear(ss, main, ns, t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>} & Ro.Claims.hold(r, cs) & {row == Ro.Says.bytes(ss) : T.Bytes()} & Ps.Fits(due, Ro.size(row)) &
    Ready(~X, ~read, ~drive, ~gives, ~takes, n, tp, r, main, due, ns, x, t)>>>

# a role that ended does nothing. k: the steps of a role that runs, n: of one that waits
def Does(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: Rc.Reach, ~takes: Rc.Reach,
  is_dead: Bool, runs: Bool, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: Bo.Names, +x: X, h: Ne.Held, +u: Ro.Talk) -> Type:
  match is_dead runs h:
    case True{} _ _:
      Unit
    case False{} True{} Ne.Held{lent, +row}:
      {lent == Ro.Talk.lent(u) : List<&2, Ro.Spot>} & Busy(~X, ~read, ~drive, ~gives, ~takes, k, tp, r, main, due, ns, x, row, u)
    case False{} False{} Ne.Held{lent, _}:
      {lent == Ro.Talk.lent(u) : List<&2, Ro.Spot>} & Ready(~X, ~read, ~drive, ~gives, ~takes, n, tp, r, main, due, ns, x, u)

# The pair
# --------

# what is known of the link, the outside and the two talks
def Known() -> Type:
  R.Fix -> Ro.Talk -> Ro.Talk -> Type

def fix(+r: Ro.Run, +main: Bool, +ns: Bo.Names, +t: Ro.Talk, +l: L.Link, h: Ne.Heap<T.Bytes()>, +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks()) -> R.Fix:
  match h:
    case Ne.Heap{names, b}:
      R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, b}

# what role one sees (pair_sight.bend), when it is the main of a main pair
def Eyes(b: Bool, +l: L.Link) -> Data:
  match b:
    case True{}:
      Sh.Sight(l)
    case False{}:
      Unit

# the pair between two steps
def Begin(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk) -> Type:
  Ps.Start(f, a, b) & Eyes(R.Fix.main(f), R.Fix.l0(f))

# x is right after the talk t. tp: at most so many steps of the first role are left. k: the steps of a role that runs, n: of one that waits. Is: Start or Mid of pair_state.bend
def Stands(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach,
  -Is: Known(), +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +r: Ro.Run, +main: Bool, +dues: Ps.Dues, +ns: Bo.Names, x: Ne.Both<A, B>, +t: Ro.Talk) -> Type:
  match x:
    case Ne.Both{+a, +b, +l, +h, +xa, +xb, _}:
      Sigma<Ro.Talk, ta => Sigma<Ro.Talk, tb => Sigma<I.Items(), d => Sigma<I.Ranks(), g => Sigma<I.Ranks(), z => Sigma<I.Ranks(), o => Is(fix(r, main, ns, t, l, h, d, g, z, o))(ta)(tb) & Ps.Sized(dues, h, l) &
        Does(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, I.s.dead(l, L.Who.one{}), I.s.runs(l, L.Who.one{}), low(main, Ps.Dues.one(dues), k), low(main, Ps.Dues.one(dues), n), tp, r, main, Ps.Dues.one(dues), ns, a, xa, ta) &
        Does(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, I.s.dead(l, L.Who.two{}), I.s.runs(l, L.Who.two{}), k, n, None{}, r, False{}, Ps.Dues.two(dues), ns, b, xb, tb)>>>>>>

# The law
# -------

# LAW, not proven yet: a pair that is right hears a right row. Then it gives no forbidden write, it ends as a role may, or its message is right and the pair is right after it, for one step less
def Law(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach) -> Type:
  @+n: Nat -> @+r: Ro.Run -> @+main: Bool -> @+dues: Ps.Dues -> @+ns: Bo.Names -> @+x: Ne.Both<A, B> -> @+t: Ro.Talk -> @+f: Nat -> @+live: H.Live -> @+mapped: Bool -> @+ss: List<&2, Ro.Say<T.Bytes()>> -> @+u: Ro.Talk -> @+cs: List<&2, Ro.Claim> ->
    Ps.Covers(dues) -> Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a => b => Begin(w, a, b), 1n+n, 1n+n, None{}, r, main, dues, ns, x, t) ->
    {Ro.Says.hear(ss, main, ns, t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>} -> Ro.Claims.hold(r, cs) -> Ro.Due.is_met(Ps.Dues.all(dues), f, Ro.size(Ro.Says.bytes(ss))) ->
    Ro.Pulse.is_right(~Ne.Both<A, B>, ~Ne.Both.read(~A, ~B), Ne.Both.drive(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, live, mapped, f, x, Ro.Says.bytes(ss)), r, main, Ps.Dues.all(dues), ns, u,
      y => v => Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a => b => Begin(w, a, b), n, n, None{}, r, main, dues, ns, y, v))
