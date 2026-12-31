# What a take leaves of a pair
# ============================
#
# LAW take: a pair that is known (Known of link/pair_step.bend) is known after it takes in a step of a role, or it ends. pair_step.bend says of the same step only
# what the whole step of the pair gives. The coordinator needs what is there between two takes (Took.keeps of top_facts.bend).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as Rc
import ../Model/host.bend as H
import ../role.bend as Ro
import ../read.bend as Rd
import ../link.bend as L
import ../nest.bend as Ne
import ./link/inv.bend as I
import ./link/message.bend as Ms
import ./link/pair_state.bend as Ps
import ./link/pair_law.bend as Pl
import ./link/pair_parts.bend as Pp
import ./link/pair_step.bend as St

# A role that ends
# ----------------

# what a take leaves. n: a role that waits has n steps more, one that runs has 1n+n
def Then(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +e: Pp.Env, +t: Ro.Talk, m: Maybe<&2, H.Pulse<Ne.Both<A, B>>>) -> Type:
  match m:
    case Some{H.Pulse.reply{+x, _}}:
      St.Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, x)
    case Some{H.Pulse.end{_, _}}:
      Unit
    case None{}:
      Empty

# what the pair does after
def More(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +k: Nat, +n: Nat, +e: Pp.Env, +t: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B)) -> Type:
  @+x: Ne.Both<A, B> -> St.Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, e, t, x) -> Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, next(x))

def take.ends.if.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), over: Bool, +k: Nat, +n: Nat, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ta: Ro.Talk, +tb: Ro.Talk, +o: Oc.Outcome, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +eo: {Pp.Env.main(e) || Ne.Outcome.is_short(o) == over : Bool}, hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, e, t, next), gd: {Pp.Env.main(e) == False{} : Bool} -> St.Good(e, t, L.Link.died(l, L.Who.one{}), h, ta, tb), q: St.Facts(e, l, ta, t), so: St.Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, e, b, hb, tb)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.end.if(~A, ~B, over, Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.one{}, o, next)):
  match over:
    case True{}:
      Unit{}
    case False{}:
      hn(Ne.Both{a, b, L.Link.died(l, L.Who.one{}), h, ha, hb, cs})(St.died.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, k, n, e, t, a, b, l, h, ha, hb, cs, ta, tb, gd(St.or.left(Pp.Env.main(e), Ne.Outcome.is_short(o), eo)), q, so))

# LAW: role one ended with o
def take.ends.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), +k: Nat, +n: Nat, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ta: Ro.Talk, +tb: Ro.Talk, +o: Oc.Outcome, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, e, t, next), gd: {Pp.Env.main(e) == False{} : Bool} -> St.Good(e, t, L.Link.died(l, L.Who.one{}), h, ta, tb), +q: St.Facts(e, l, ta, t), so: St.Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, e, b, hb, tb)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.end(~A, ~B, Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.one{}, o, next)):
  %Equal.sym(Bool, L.Link.main(l), Pp.Env.main(e), St.main.is(e, l, ta, t, q)) : Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.end.if(~A, ~B, (_ && True{}) || Ne.Outcome.is_short(o), Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.one{}, o, next))
  %Equal.sym(Bool, Pp.Env.main(e) && True{}, Pp.Env.main(e), St.and.true(Pp.Env.main(e))) : Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.end.if(~A, ~B, _ || Ne.Outcome.is_short(o), Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.one{}, o, next))
  take.ends.if.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, Pp.Env.main(e) || Ne.Outcome.is_short(o), k, n, e, t, a, b, l, h, ha, hb, cs, ta, tb, o, next, {==}, hn, gd, q, so)

# The step of role one
# ---------------------

# the message is read back
def take.reply.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), +k: Nat, +n: Nat, +j: Nat, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +bs: T.Bytes(), +l: L.Link, +h: Pp.Heap(), +lent: List<&2, Ro.Spot>, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ta: Ro.Talk, +tb: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +hj: {Nat.is_le(n, j) == True{} : Bool}, +el: {lent == Ro.Talk.lent(ta) : List<&2, Ro.Spot>},
  hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, e, t, next), +l0: L.Link, +was: St.Was(l0, l, h, L.Who.one{}), g: St.Good(e, t, l0, h, ta, tb), +q: St.Facts(e, l, ta, t), +hr: {I.s.runs(l, L.Who.one{}) == False{} : Bool}, so: St.Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, e, b, hb, tb),
  z: Ro.Pulse.is_right(~A, ~read_a, Some{H.Pulse.reply{a, bs}}, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), ta, y => v => Ro.Role.goes(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, j, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), y, v))) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Tell.heard(~A, ~B, ~A, ~read_a, Rd.Tell.read(bs), a, Ne.Both{a, b, l, h, Ne.Held{lent, Nil{}}, hb, cs}, L.Who.one{}, next)):
  match z:
    case Tuple{+m, Tuple{+eb, Tuple{+kp, r}}}:
      %Equal.sym(Maybe<&2, Ro.Tell>, Rd.Tell.read(bs), Some{m}, (%Equal.sym(T.Bytes(), bs, Ro.Tell.bytes(m), eb) : {Rd.Tell.read(_) == Some{m} : Maybe<&2, Ro.Tell>}; Ms.tell.back(m))) :
        Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Tell.heard(~A, ~B, ~A, ~read_a, _, a, Ne.Both{a, b, l, h, Ne.Held{lent, Nil{}}, hb, cs}, L.Who.one{}, next))
      hn(Ne.Both.told(~A, ~B, ~A, ~read_a, m, a, Ne.Both{a, b, l, h, Ne.Held{lent, Nil{}}, hb, cs}, L.Who.one{}))(St.told.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, k, n, j, e, t, l, h, m, a, b, lent, hb, cs, ta, tb, hj, el, l0, was, g, q, hr, (%eb : St.Kept.by(Pp.Env.one(e), _, m); kp), so, r))

# LAW: the pulse of role one is taken in
def take.pulse.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), p: Maybe<&2, H.Pulse<A>>, +k: Nat, +n: Nat, +j: Nat, +e: Pp.Env, +t: Ro.Talk, +b: B, +l: L.Link, +h: Pp.Heap(), +lent: List<&2, Ro.Spot>, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ta: Ro.Talk, +tb: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +hj: {Nat.is_le(n, j) == True{} : Bool}, +el: {lent == Ro.Talk.lent(ta) : List<&2, Ro.Spot>},
  hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, e, t, next), +l0: L.Link, +was: St.Was(l0, l, h, L.Who.one{}), g: St.Good(e, t, l0, h, ta, tb), +q: St.Facts(e, l, ta, t), +hr: {I.s.runs(l, L.Who.one{}) == False{} : Bool}, so: St.Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, e, b, hb, tb),
  z: Ro.Pulse.is_right(~A, ~read_a, p, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), ta, y => v => Ro.Role.goes(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, j, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), y, v))) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.taken(~A, ~B, ~A, ~read_a, p, y => Ne.Both{y, b, l, h, Ne.Held{lent, Nil{}}, hb, cs}, L.Who.one{}, next)):
  match p:
    case None{}:
      Empty.absurd(Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, None{}), z)
    case Some{H.Pulse.end{+a, +o}}:
      take.ends.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, k, n, e, t, a, b, l, h, Ne.Held{lent, Nil{}}, hb, cs, ta, tb, o, next, hn, hl => St.fell.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, e, t, l0, l, h, ta, tb, hl, was, g), q, so)
    case Some{H.Pulse.reply{+a, +bs}}:
      take.reply.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, k, n, j, e, t, a, b, bs, l, h, lent, hb, cs, ta, tb, next, hj, el, hn, l0, was, g, q, hr, so, z)
def take.ends.if.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), over: Bool, +k: Nat, +n: Nat, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ta: Ro.Talk, +tb: Ro.Talk, +o: Oc.Outcome, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +eo: {False{} || Ne.Outcome.is_short(o) == over : Bool}, hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, e, t, next), gd: {False{} == False{} : Bool} -> St.Good(e, t, L.Link.died(l, L.Who.two{}), h, ta, tb), q: St.Facts(e, l, ta, t), so: St.Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, e, a, ha, ta)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.end.if(~A, ~B, over, Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.two{}, o, next)):
  match over:
    case True{}:
      Unit{}
    case False{}:
      hn(Ne.Both{a, b, L.Link.died(l, L.Who.two{}), h, ha, hb, cs})(St.died.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, k, n, e, t, a, b, l, h, ha, hb, cs, ta, tb, gd(St.or.left(False{}, Ne.Outcome.is_short(o), eo)), q, so))

# LAW: role two ended with o
def take.ends.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), +k: Nat, +n: Nat, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ta: Ro.Talk, +tb: Ro.Talk, +o: Oc.Outcome, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, e, t, next), gd: {False{} == False{} : Bool} -> St.Good(e, t, L.Link.died(l, L.Who.two{}), h, ta, tb), +q: St.Facts(e, l, ta, t), so: St.Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, e, a, ha, ta)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.end(~A, ~B, Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.two{}, o, next)):
  %Equal.sym(Bool, L.Link.main(l), Pp.Env.main(e), St.main.is(e, l, ta, t, q)) : Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.end.if(~A, ~B, (_ && False{}) || Ne.Outcome.is_short(o), Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.two{}, o, next))
  %Equal.sym(Bool, Pp.Env.main(e) && False{}, False{}, St.and.false(Pp.Env.main(e))) : Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.end.if(~A, ~B, _ || Ne.Outcome.is_short(o), Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.two{}, o, next))
  take.ends.if.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, False{} || Ne.Outcome.is_short(o), k, n, e, t, a, b, l, h, ha, hb, cs, ta, tb, o, next, {==}, hn, gd, q, so)

# The step of role two
# ---------------------

# the message is read back
def take.reply.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), +k: Nat, +n: Nat, +j: Nat, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +bs: T.Bytes(), +l: L.Link, +h: Pp.Heap(), +lent: List<&2, Ro.Spot>, +ha: Ne.Held, +cs: List<&2, Ne.Choice>, +ta: Ro.Talk, +tb: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +hj: {Nat.is_le(n, j) == True{} : Bool}, +el: {lent == Ro.Talk.lent(tb) : List<&2, Ro.Spot>},
  hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, e, t, next), +l0: L.Link, +was: St.Was(l0, l, h, L.Who.two{}), g: St.Good(e, t, l0, h, ta, tb), +q: St.Facts(e, l, ta, t), +hr: {I.s.runs(l, L.Who.two{}) == False{} : Bool}, so: St.Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, e, a, ha, ta),
  z: Ro.Pulse.is_right(~B, ~read_b, Some{H.Pulse.reply{b, bs}}, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), tb, y => v => Ro.Role.goes(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, j, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), y, v))) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Tell.heard(~A, ~B, ~B, ~read_b, Rd.Tell.read(bs), b, Ne.Both{a, b, l, h, ha, Ne.Held{lent, Nil{}}, cs}, L.Who.two{}, next)):
  match z:
    case Tuple{+m, Tuple{+eb, Tuple{+kp, r}}}:
      %Equal.sym(Maybe<&2, Ro.Tell>, Rd.Tell.read(bs), Some{m}, (%Equal.sym(T.Bytes(), bs, Ro.Tell.bytes(m), eb) : {Rd.Tell.read(_) == Some{m} : Maybe<&2, Ro.Tell>}; Ms.tell.back(m))) :
        Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Tell.heard(~A, ~B, ~B, ~read_b, _, b, Ne.Both{a, b, l, h, ha, Ne.Held{lent, Nil{}}, cs}, L.Who.two{}, next))
      hn(Ne.Both.told(~A, ~B, ~B, ~read_b, m, b, Ne.Both{a, b, l, h, ha, Ne.Held{lent, Nil{}}, cs}, L.Who.two{}))(St.told.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, k, n, j, e, t, l, h, m, a, b, lent, ha, cs, ta, tb, hj, el, l0, was, g, q, hr, (%eb : St.Kept.by(Pp.Env.two(e), _, m); kp), so, r))

# LAW: the pulse of role two is taken in
def take.pulse.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), p: Maybe<&2, H.Pulse<B>>, +k: Nat, +n: Nat, +j: Nat, +e: Pp.Env, +t: Ro.Talk, +a: A, +l: L.Link, +h: Pp.Heap(), +lent: List<&2, Ro.Spot>, +ha: Ne.Held, +cs: List<&2, Ne.Choice>, +ta: Ro.Talk, +tb: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +hj: {Nat.is_le(n, j) == True{} : Bool}, +el: {lent == Ro.Talk.lent(tb) : List<&2, Ro.Spot>},
  hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, e, t, next), +l0: L.Link, +was: St.Was(l0, l, h, L.Who.two{}), g: St.Good(e, t, l0, h, ta, tb), +q: St.Facts(e, l, ta, t), +hr: {I.s.runs(l, L.Who.two{}) == False{} : Bool}, so: St.Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, e, a, ha, ta),
  z: Ro.Pulse.is_right(~B, ~read_b, p, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), tb, y => v => Ro.Role.goes(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, j, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), y, v))) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.taken(~A, ~B, ~B, ~read_b, p, y => Ne.Both{a, y, l, h, ha, Ne.Held{lent, Nil{}}, cs}, L.Who.two{}, next)):
  match p:
    case None{}:
      Empty.absurd(Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, None{}), z)
    case Some{H.Pulse.end{+b, +o}}:
      take.ends.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, k, n, e, t, a, b, l, h, ha, Ne.Held{lent, Nil{}}, cs, ta, tb, o, next, hn, hl => St.fell.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, e, t, l0, l, h, ta, tb, hl, was, g), q, so)
    case Some{H.Pulse.reply{+b, +bs}}:
      take.reply.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, k, n, j, e, t, a, b, bs, l, h, lent, ha, cs, ta, tb, next, hj, el, hn, l0, was, g, q, hr, so, z)

def take.step.at.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), +n: Nat, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +lent: List<&2, Ro.Spot>, +row: T.Bytes(), +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +f: Nat, +n0: Nat, +hf: Ps.Met(Pp.Env.all(e), f, n0), +live: H.Live, +mapped: Bool, +ta: Ro.Talk, +tb: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +el: {lent == Ro.Talk.lent(ta) : List<&2, Ro.Spot>}, +hp: {I.s.runs(l, L.Who.one{}) == True{} : Bool},
  hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, next), +q: St.Facts(e, l, ta, t), +c: St.Went.one(l, L.Link.taken(l, L.Who.one{})), so: St.Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, 1n+n, n, e, b, hb, tb), g: St.Good(e, t, l, h, ta, tb),
  z: Sigma<Nat, j => {Nat.is_le(n, j) == True{} : Bool} & Ro.Pulse.is_right(~A, ~read_a, drive_a(Ne.Live.of(live, Ro.Lent.by(gives_a, lent)))(Ne.Mapped.of(takes_a, mapped))(f)(a)(row), Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), ta,
    y => v => Ro.Role.goes(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, j, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), y, v))>) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.taken(~A, ~B, ~A, ~read_a, drive_a(Ne.Live.of(live, Ro.Lent.by(gives_a, lent)))(Ne.Mapped.of(takes_a, mapped))(f)(a)(row), y => Ne.Both{y, b, L.Link.taken(l, L.Who.one{}), h, Ne.Held{lent, Nil{}}, hb, cs}, L.Who.one{}, next)):
  match z:
    case Tuple{+j, Tuple{+hj, r}}:
      +m = {L.Link.taken(l, L.Who.one{}) : L.Link}
      +o = {St.taken.off(l, m, L.Who.one{}, {I.s.dead(m, L.Who.one{}) == I.s.dead(l, L.Who.one{}) : Bool}, c) : St.Off(l, m, L.Who.one{})}
      take.pulse.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, drive_a(Ne.Live.of(live, Ro.Lent.by(gives_a, lent)))(Ne.Mapped.of(takes_a, mapped))(f)(a)(row), 1n+n, n, j, e, t, b, m, h, lent, hb, cs, ta, tb, next, hj, el, hn, l, Tuple{{==}, Tuple{hp, St.second.on({L.Link.main(m) == L.Link.main(l) : Bool}, l, m, K.P2({I.s.runs(m, L.Who.one{}) == False{} : Bool}, K.P2({I.s.dead(m, L.Who.one{}) == I.s.dead(l, L.Who.one{}) : Bool}, K.P2(Pp.Flags(l, m, L.Who.two{}), Pp.Flags(l, m, L.Who.out{})))), c)}}, g, St.facts.one(e, l, m, ta, t, o, q), St.went.runs.one(l, m, c),
        St.side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, m, 1n+n, n, e, b, hb, tb, St.off.other(l, m, L.Who.one{}, o), so), r)

def take.split.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), +n: Nat, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +lent: List<&2, Ro.Spot>, +row: T.Bytes(), +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +f: Nat, +n0: Nat, +hf: Ps.Met(Pp.Env.all(e), f, n0), +live: H.Live, +mapped: Bool, +ta: Ro.Talk, +tb: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +hp: {I.s.runs(l, L.Who.one{}) == True{} : Bool},
  hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, next), g: St.Good(e, t, l, h, ta, tb), +q: St.Facts(e, l, ta, t), so: St.Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, 1n+n, n, e, b, hb, tb), s: {lent == Ro.Talk.lent(ta) : List<&2, Ro.Spot>} & Pl.Busy(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, 1n+n, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), a, row, ta)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.taken(~A, ~B, ~A, ~read_a, drive_a(Ne.Live.of(live, Ro.Lent.by(gives_a, lent)))(Ne.Mapped.of(takes_a, mapped))(f)(a)(row), y => Ne.Both{y, b, L.Link.taken(l, L.Who.one{}), h, Ne.Held{lent, Nil{}}, hb, cs}, L.Who.one{}, next)):
  match s:
    case Tuple{+el, bz}:
      take.step.at.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, n, e, t, a, b, l, h, lent, row, hb, cs, f, n0, hf, live, mapped, ta, tb, next, el, hp, hn, q, St.p.taken.calm(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps)(l)(L.Who.one{})(Unit{}), so,
        g,
        St.busy.step(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, n, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), a, row, ta, f, live, mapped, lent, el, Pp.Env.all(e), Ps.Dues.cap(Pp.Env.d(e)), n0, St.covers.one(Pp.Env.d(e), St.facts.covers(e, l, ta, t, q)), hf, bz))
def take.step.at.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), +n: Nat, +e: Pp.Env, +t: Ro.Talk, +b: B, +a: A, +l: L.Link, +h: Pp.Heap(), +lent: List<&2, Ro.Spot>, +row: T.Bytes(), +ha: Ne.Held, +cs: List<&2, Ne.Choice>, +f: Nat, +n0: Nat, +hf: Ps.Met(Pp.Env.all(e), f, n0), +live: H.Live, +mapped: Bool, +ta: Ro.Talk, +tb: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +el: {lent == Ro.Talk.lent(tb) : List<&2, Ro.Spot>}, +hp: {I.s.runs(l, L.Who.two{}) == True{} : Bool},
  hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, next), +q: St.Facts(e, l, ta, t), +c: St.Went.two(l, L.Link.taken(l, L.Who.two{})), so: St.Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, 1n+n, n, e, a, ha, ta), g: St.Good(e, t, l, h, ta, tb),
  z: Sigma<Nat, j => {Nat.is_le(n, j) == True{} : Bool} & Ro.Pulse.is_right(~B, ~read_b, drive_b(Ne.Live.of(live, Ro.Lent.by(gives_b, lent)))(Ne.Mapped.of(takes_b, mapped))(f)(b)(row), Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), tb,
    y => v => Ro.Role.goes(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, j, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), y, v))>) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.taken(~A, ~B, ~B, ~read_b, drive_b(Ne.Live.of(live, Ro.Lent.by(gives_b, lent)))(Ne.Mapped.of(takes_b, mapped))(f)(b)(row), y => Ne.Both{a, y, L.Link.taken(l, L.Who.two{}), h, ha, Ne.Held{lent, Nil{}}, cs}, L.Who.two{}, next)):
  match z:
    case Tuple{+j, Tuple{+hj, r}}:
      +m = {L.Link.taken(l, L.Who.two{}) : L.Link}
      +o = {St.taken.off(l, m, L.Who.two{}, {I.s.dead(m, L.Who.two{}) == I.s.dead(l, L.Who.two{}) : Bool}, c) : St.Off(l, m, L.Who.two{})}
      take.pulse.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, drive_b(Ne.Live.of(live, Ro.Lent.by(gives_b, lent)))(Ne.Mapped.of(takes_b, mapped))(f)(b)(row), 1n+n, n, j, e, t, a, m, h, lent, ha, cs, ta, tb, next, hj, el, hn, l, Tuple{{==}, Tuple{hp, St.second.on({L.Link.main(m) == L.Link.main(l) : Bool}, l, m, K.P2({I.s.runs(m, L.Who.two{}) == False{} : Bool}, K.P2({I.s.dead(m, L.Who.two{}) == I.s.dead(l, L.Who.two{}) : Bool}, K.P2(Pp.Flags(l, m, L.Who.one{}), Pp.Flags(l, m, L.Who.out{})))), c)}}, g, St.facts.two(e, l, m, ta, t, o, q), St.went.runs.two(l, m, c),
        St.side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, m, 1n+n, n, e, a, ha, ta, St.off.other(l, m, L.Who.two{}, o), so), r)

def take.split.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), +n: Nat, +e: Pp.Env, +t: Ro.Talk, +b: B, +a: A, +l: L.Link, +h: Pp.Heap(), +lent: List<&2, Ro.Spot>, +row: T.Bytes(), +ha: Ne.Held, +cs: List<&2, Ne.Choice>, +f: Nat, +n0: Nat, +hf: Ps.Met(Pp.Env.all(e), f, n0), +live: H.Live, +mapped: Bool, +ta: Ro.Talk, +tb: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +hp: {I.s.runs(l, L.Who.two{}) == True{} : Bool},
  hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, next), g: St.Good(e, t, l, h, ta, tb), +q: St.Facts(e, l, ta, t), so: St.Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, 1n+n, n, e, a, ha, ta), s: {lent == Ro.Talk.lent(tb) : List<&2, Ro.Spot>} & Pl.Busy(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, 1n+n, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), b, row, tb)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.taken(~A, ~B, ~B, ~read_b, drive_b(Ne.Live.of(live, Ro.Lent.by(gives_b, lent)))(Ne.Mapped.of(takes_b, mapped))(f)(b)(row), y => Ne.Both{a, y, L.Link.taken(l, L.Who.two{}), h, ha, Ne.Held{lent, Nil{}}, cs}, L.Who.two{}, next)):
  match s:
    case Tuple{+el, bz}:
      take.step.at.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, n, e, t, b, a, l, h, lent, row, ha, cs, f, n0, hf, live, mapped, ta, tb, next, el, hp, hn, q, St.p.taken.calm(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps)(l)(L.Who.two{})(Unit{}), so,
        g,
        St.busy.step(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, n, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), b, row, tb, f, live, mapped, lent, el, Pp.Env.all(e), Ps.Dues.cap(Pp.Env.d(e)), n0, St.covers.two(Pp.Env.d(e), St.facts.covers(e, l, ta, t, q)), hf, bz))

# The acts
# --------

def take.act.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), x: Ne.Both<A, B>, +n: Nat, +e: Pp.Env, +t: Ro.Talk, +f: Nat, +n0: Nat, +hf: Ps.Met(Pp.Env.all(e), f, n0), +live: H.Live, +mapped: Bool, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +hp: {I.s.runs(Ne.Both.link(~A, ~B, x), L.Who.one{}) == True{} : Bool}, hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, next), s: St.Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, x)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.act(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, L.Act.take{L.Who.one{}}, x, f, live, mapped, next)):
  match x s:
    case Ne.Both{+a, +b, +l, +h, Ne.Held{+lent, +row}, Ne.Held{+lb, +rb}, +cs} Tuple{+ta, Tuple{+tb, Tuple{g, Tuple{+q, Tuple{sa, sb}}}}}:
      take.split.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, n, e, t, a, b, l, h, lent, row, Ne.Held{lb, rb}, cs, f, n0, hf, live, mapped, ta, tb, next, hp, hn, g, q, sb, St.does.busy(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, I.s.dead(l, L.Who.one{}), I.s.runs(l, L.Who.one{}), 1n+n, n, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), a, lent, row, ta, hp, St.facts.alive.one(e, l, ta, t, q), sa))
def take.act.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), x: Ne.Both<A, B>, +n: Nat, +e: Pp.Env, +t: Ro.Talk, +f: Nat, +n0: Nat, +hf: Ps.Met(Pp.Env.all(e), f, n0), +live: H.Live, +mapped: Bool, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +hp: {I.s.runs(Ne.Both.link(~A, ~B, x), L.Who.two{}) == True{} : Bool}, hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, next), s: St.Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, x)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.act(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, L.Act.take{L.Who.two{}}, x, f, live, mapped, next)):
  match x s:
    case Ne.Both{+a, +b, +l, +h, +ha, Ne.Held{+lent, +row}, +cs} Tuple{+ta, Tuple{+tb, Tuple{g, Tuple{+q, Tuple{sa, sb}}}}}:
      take.split.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, n, e, t, b, a, l, h, lent, row, ha, cs, f, n0, hf, live, mapped, ta, tb, next, hp, hn, g, q, sa, St.does.busy(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, I.s.dead(l, L.Who.two{}), I.s.runs(l, L.Who.two{}), 1n+n, n, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), b, lent, row, tb, hp, St.facts.alive.two(e, l, ta, t, q), sb))

def take.act.wake(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), +x: Ne.Both<A, B>, +c: U32, +n: Nat, +e: Pp.Env, +t: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, next), s: St.Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, x)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, next(Ne.Both.with_link(~A, ~B, x, L.Link.wake(Ne.Both.link(~A, ~B, x), c)))):
  hn(Ne.Both.with_link(~A, ~B, x, L.Link.wake(Ne.Both.link(~A, ~B, x), c)))(St.moves(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, x, L.Link.wake(Ne.Both.link(~A, ~B, x), c), St.p.wake.calm(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps)(Ne.Both.link(~A, ~B, x))(c), +h => +a => +b => g => St.p.wake(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps)(e)(t)(Ne.Both.link(~A, ~B, x))(h)(a)(b)(c)(g), s))

def take.act(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), w: L.Act, +x: Ne.Both<A, B>, +n: Nat, +e: Pp.Env, +t: Ro.Talk, +f: Nat, +n0: Nat, +hf: Ps.Met(Pp.Env.all(e), f, n0), +live: H.Live, +mapped: Bool, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), tk: Pp.Takes(L.Acting{Ne.Both.link(~A, ~B, x), w}), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, next), s: St.Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, x)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.act(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w, x, f, live, mapped, next)):
  match w tk:
    case L.Act.take{L.Who.one{}} hp:
      take.act.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, x, n, e, t, f, n0, hf, live, mapped, next, hp, hn, s)
    case L.Act.take{L.Who.two{}} hp:
      take.act.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, x, n, e, t, f, n0, hf, live, mapped, next, hp, hn, s)
    case L.Act.take{L.Who.out{}} no:
      Empty.absurd(Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.act(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, L.Act.take{L.Who.out{}}, x, f, live, mapped, next)), no)
    case L.Act.wake{+c} _:
      take.act.wake(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, x, c, n, e, t, next, hn, s)
    case L.Act.idle{} _:
      hn(x)(s)

def take.acting(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), y: L.Acting, x: Ne.Both<A, B>, +n: Nat, +e: Pp.Env, +t: Ro.Talk, +f: Nat, +n0: Nat, +hf: Ps.Met(Pp.Env.all(e), f, n0), +live: H.Live, +mapped: Bool, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), tk: Pp.Takes(y), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, next), s: St.Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, Ne.Both.with_link(~A, ~B, x, Pp.act.link(y)))) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.acting(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, y, x, f, live, mapped, next)):
  match y x:
    case L.Acting{+l, +w} Ne.Both{+a, +b, _, +h, +ha, +hb, +cs}:
      take.act(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, w, Ne.Both{a, b, l, h, ha, hb, cs}, n, e, t, f, n0, hf, live, mapped, next, tk, hn, s)

def take.does(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), +w: L.Who, +x: Ne.Both<A, B>, +n: Nat, +e: Pp.Env, +t: Ro.Talk, +f: Nat, +n0: Nat, +hf: Ps.Met(Pp.Env.all(e), f, n0), +live: H.Live, +mapped: Bool, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, next), s: {I.s.runs(Ne.Both.link(~A, ~B, x), L.Who.out{}) == False{} : Bool} & St.Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, x)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.acting(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, L.Link.act(Ne.Both.link(~A, ~B, x), w), x, f, live, mapped, next)):
  match s:
    case Tuple{+ro, s1}:
      +l = {Ne.Both.link(~A, ~B, x) : L.Link}
      +c = {St.p.act.calm(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps)(l)(w)(ro) : K.P2(Pp.Calm(l, Pp.act.link(L.Link.act(l, w))), Pp.Takes(L.Link.act(l, w)))}
      take.acting(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, L.Link.act(l, w), x, n, e, t, f, n0, hf, live, mapped, next, St.p2.snd(Pp.Calm(l, Pp.act.link(L.Link.act(l, w))), Pp.Takes(L.Link.act(l, w)), c), hn,
        St.moves(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, x, Pp.act.link(L.Link.act(l, w)), St.p2.fst(Pp.Calm(l, Pp.act.link(L.Link.act(l, w))), Pp.Takes(L.Link.act(l, w)), c), +h => +a => +b => g => St.p.act(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps)(e)(t)(l)(h)(a)(b)(w)(g), s1))

# the machine of role one is lost
def take.lost.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), x: Ne.Both<A, B>, +n: Nat, +e: Pp.Env, +t: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, next), s: St.Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, x)) -> Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.end(~A, ~B, x, L.Who.one{}, Oc.Outcome.no_result{}, next)):
  match x s:
    case Ne.Both{+a, +b, +l, +h, +ha, +hb, +cs} Tuple{+ta, Tuple{+tb, Tuple{g, Tuple{+q, Tuple{sa, sb}}}}}:
      take.ends.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, 1n+n, n, e, t, a, b, l, h, ha, hb, cs, ta, tb, Oc.Outcome.no_result{}, next, hn, hl => St.dies.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, e, t, l, h, ta, tb, hl, g), q, sb)
# the machine of role two is lost
def take.lost.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), x: Ne.Both<A, B>, +n: Nat, +e: Pp.Env, +t: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, next), s: St.Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, x)) -> Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.end(~A, ~B, x, L.Who.two{}, Oc.Outcome.no_result{}, next)):
  match x s:
    case Ne.Both{+a, +b, +l, +h, +ha, +hb, +cs} Tuple{+ta, Tuple{+tb, Tuple{g, Tuple{+q, Tuple{sa, sb}}}}}:
      take.ends.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, 1n+n, n, e, t, a, b, l, h, ha, hb, cs, ta, tb, Oc.Outcome.no_result{}, next, hn, hl => St.dies.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, e, t, l, h, ta, tb, hl, g), q, sa)

# LAW: one take
def take(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), tk: Ne.Take, +f: Nat, +n0: Nat, +x: Ne.Both<A, B>, +n: Nat, +e: Pp.Env, +hf: Ps.Met(Pp.Env.all(e), f, n0), +t: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, next), s: St.Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, x)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, e, t, Ne.Both.take(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, tk, f, x, next)):
  match tk:
    case Ne.Take{L.Who.one{}, _, _, True{}}:
      take.lost.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, x, n, e, t, next, hn, s)
    case Ne.Take{L.Who.two{}, _, _, True{}}:
      take.lost.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, x, n, e, t, next, hn, s)
    case Ne.Take{L.Who.one{}, +live, +mapped, False{}}:
      take.does(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, L.Who.one{}, x, n, e, t, f, n0, hf, live, mapped, next, hn, St.known.out(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, x, s))
    case Ne.Take{L.Who.two{}, +live, +mapped, False{}}:
      take.does(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, L.Who.two{}, x, n, e, t, f, n0, hf, live, mapped, next, hn, St.known.out(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, x, s))
    case Ne.Take{L.Who.out{}, +live, +mapped, _}:
      take.does(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~ps, L.Who.out{}, x, n, e, t, f, n0, hf, live, mapped, next, hn, St.known.out(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, e, t, x, s))
