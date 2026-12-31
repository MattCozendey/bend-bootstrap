# The step of a pair is right
# ===========================
#
# Written by mkpairstep.py. The parts of pair_parts.bend, one after the other: the pair hears a row, takes in the steps of the roles, starts their next steps, and speaks. When a number is the last one, nothing is known of the link any more. Then the
# pair ends after the step, whatever the roles do.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../../shared/outcome.bend as Oc
import ../../../shared/reach.bend as Rc
import ../../Model/host.bend as H
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../read.bend as Rd
import ../../../../Session/impl.bend as Sn
import ../../link.bend as L
import ../../nest.bend as Ne
import ../live_fair.bend as Lf
import ./inv.bend as I
import ./whole.bend as W
import ./free.bend as Fr
import ./gets.bend as Ge
import ./rows.bend as R
import ./row_start.bend as Rw
import ./roles.bend as Rk
import ./supply.bend as Su
import ./row_submit.bend as Sm
import ./grows.bend as Gr
import ./grows_bodies.bend as Gb
import ./commands.bend as Cm
import ./message.bend as Ms
import ./says_law.bend as Sl
import ./pair_state.bend as Ps
import ./pair_law.bend as Pl
import ./pair_parts.bend as Pp
import ./pair_talk.bend as Pt
import ./pair_last.bend as La
import ./pair_end.bend as En
import ./pair_sight.bend as Sh
import ./pair_waits.bend as W8
import ./pair_calm.bend as Jc
import ./told_calm.bend as Jm
import ./told_pair.bend as Jt
import ./pair_told_sight.bend as Ts
import ./pair_p_hear.bend as Jh
import ./pair_p_small.bend as Js
import ./pair_p_ended.bend as Jd
import ./pair_p_launch.bend as Jn
import ./pair_say.bend as Jy

# The parts
# ---------

def p.hear(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach) -> Pp.Hear(Unit{}):
  Jh.hear()

def p.hear.calm(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach) -> Pp.Hear.calm(Unit{}):
  Jc.Hear.calm(Unit{})

def p.act.calm(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach) -> Pp.Act.calm(Unit{}):
  Jc.Act.calm(Unit{})

def p.wake.calm(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach) -> Pp.Wake.calm(Unit{}):
  Jc.Wake.calm(Unit{})

def p.died.calm(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach) -> Pp.Died.calm(Unit{}):
  Jc.Died.calm(Unit{})

def p.taken.calm(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach) -> Pp.Taken.calm(Unit{}):
  Jc.Taken.calm(Unit{})

def p.told.calm(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach) -> Pp.Told.calm(Unit{}):
  Jm.proven(Unit{})

def p.give.calm(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach) -> Pp.Give.calm(Unit{}):
  Jc.Give.calm(Unit{})

def p.clean.calm(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach) -> Pp.Clean.calm(Unit{}):
  Jc.Clean.calm(Unit{})

def p.launch(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach) -> Pp.Launch(Unit{}):
  Jn.proven(Unit{})

def p.launch.full(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach) -> Pp.Launch.full(Unit{}):
  Jc.Launch.full(Unit{})

def p.say(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach) -> Pp.Say(Unit{}):
  Jy.Say(Unit{})

def p.say.full(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach) -> Pp.Say.full(Unit{}):
  Jc.Say.full(Unit{})

# No number is given twice
# ------------------------

def Unless(b: Bool, P: Type) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      P

def full(l: L.Link, h: Pp.Heap()) -> Bool:
  L.Link.is_full(l) || Ne.Heap.is_full(T.Bytes(), h)

def eyes.map(b: Bool, +l: L.Link, +m: L.Link, f: {b == True{} : Bool} -> Sh.Sight(l) -> Sh.Sight(m), h: Pl.Eyes(b, l)) -> Pl.Eyes(b, m):
  match b:
    case True{}:
      f({==})(h)
    case False{}:
      Unit{}

# the state in a step, with what main sees
def Right(-M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk) -> Type:
  Pp.Good(e, t, l, h, a, b) & Pl.Eyes(Pp.Env.main(e), l) & M

def r.act(-M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, g: Right(M, e, t, l, h, a, b)) -> Right(M, e, t, Pp.act.link(L.Link.act(l, w)), h, a, b):
  match g:
    case Tuple{x, Tuple{y, mm}}:
      Tuple{Js.act()(e)(t)(l)(h)(a)(b)(w)(x), Tuple{eyes.map(Pp.Env.main(e), l, Pp.act.link(L.Link.act(l, w)), _ => z => Sh.act(l, w, z), y), mm}}

def r.wake(-M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, +c: U32, g: Right(M, e, t, l, h, a, b)) -> Right(M, e, t, L.Link.wake(l, c), h, a, b):
  match g:
    case Tuple{x, Tuple{y, mm}}:
      Tuple{Js.wakes()(e)(t)(l)(h)(a)(b)(c)(x), Tuple{eyes.map(Pp.Env.main(e), l, L.Link.wake(l, c), _ => z => Sh.wake(l, c, z), y), mm}}

def r.give(-M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +c: U32, g: Right(M, e, t, l, h, a, b)) -> Right(M, e, t, L.Link.give_up(l, w, c), h, a, b):
  match g:
    case Tuple{x, Tuple{y, mm}}:
      Tuple{Js.give()(e)(t)(l)(h)(a)(b)(w)(c)(x), Tuple{eyes.map(Pp.Env.main(e), l, L.Link.give_up(l, w, c), _ => z => Sh.give_up(l, w, c, z), y), mm}}

def r.clean(-M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, g: Right(M, e, t, l, h, a, b)) -> Right(M, e, t, L.Link.clean(l), h, a, b):
  match g:
    case Tuple{x, Tuple{y, mm}}:
      Tuple{Js.clean()(e)(t)(l)(h)(a)(b)(x), Tuple{eyes.map(Pp.Env.main(e), l, L.Link.clean(l), _ => z => Sh.clean(l, z), y), mm}}

def r.died(-M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, i: Rk.is.role(w), hl: {Pp.leads(e, w) == False{} : Bool}, g: Right(M, e, t, l, h, a, b)) -> Right(M, e, t, L.Link.died(l, w), h, a, b):
  match g:
    case Tuple{x, Tuple{y, mm}}:
      Tuple{Jd.died()(e)(t)(l)(h)(a)(b)(w)(i)(hl)(x), Tuple{eyes.map(Pp.Env.main(e), l, L.Link.died(l, w), _ => z => Sh.died(l, w, z), y), mm}}

def r.fell(-M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, i: Rk.is.role(w), hl: {Pp.leads(e, w) == False{} : Bool}, hr: {I.s.runs(l, w) == True{} : Bool}, g: Right(M, e, t, l, h, a, b)) -> Right(M, e, t, L.Link.died(L.Link.taken(l, w), w), h, a, b):
  match g:
    case Tuple{x, Tuple{y, mm}}:
      Tuple{Js.fell()(e)(t)(l)(h)(a)(b)(w)(i)(hl)(hr)(x), Tuple{eyes.map(Pp.Env.main(e), l, L.Link.died(L.Link.taken(l, w), w), _ => z => Sh.died(L.Link.taken(l, w), w, Sh.taken(l, w, z)), y), mm}}

def and.unit(-P: (Ro.Talk -> Type), -Q: (Ro.Talk -> Data), -R: (Ro.Talk -> Type), h: Sigma<Ro.Talk, v => P(v) & Q(v) & R(v)>) -> Sigma<Ro.Talk, v => P(v) & Q(v) & R(v) & Unit>:
  match h:
    case Tuple{+v, Tuple{p, Tuple{q, r}}}:
      Tuple{v, Tuple{p, Tuple{q, Tuple{r, Unit{}}}}}

def told.eyes(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, c: Bool, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +m: Ro.Tell, +y: X, -N: (Ro.Talk -> Type), i: Rk.is.role(w), g: Pp.Good(e, t, l, h, a, b), +hr: {I.s.runs(l, w) == True{} : Bool},
  fr: Pp.Free(Pp.Now.l(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w)), Pp.Now.h(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w))), kp: {Ro.Due.is_kept(Pp.due(e, w), Nat.add(Ro.size(Ro.Tell.bytes(m)), Ro.Tell.size(m))) == True{} : Bool}, z: Ro.Tell.is_right(~X, ~read, m, Pp.Env.r(e), Pp.leads(e, w), Pp.Env.ns(e), y, Pp.pick(w, a, b), N), ey: Pl.Eyes(c, l)) ->
  Sigma<Ro.Talk, v => N(v) & {Ro.Talk.lent(v) == Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(Pp.pick(w, a, b))) : List<&2, Ro.Spot>} & Pp.Good(e, t, Pp.Now.l(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w)), Pp.Now.h(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w)), Pp.put.one(w, a, v), Pp.put.two(w, b, v)) & Pl.Eyes(c, Pp.Now.l(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w)))>:
  match c:
    case True{}:
      Ts.proven(~X, ~read)(e)(t)(l)(h)(a)(b)(w)(m)(y)(N)(i)(g)(hr)(fr)(kp)(z)(ey)
    case False{}:
      and.unit(N, v => {Ro.Talk.lent(v) == Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(Pp.pick(w, a, b))) : List<&2, Ro.Spot>}, v => Pp.Good(e, t, Pp.Now.l(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w)), Pp.Now.h(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w)), Pp.put.one(w, a, v), Pp.put.two(w, b, v)), Jt.proven(~X, ~read)(e)(t)(l)(h)(a)(b)(w)(m)(y)(N)(i)(g)(hr)(fr)(kp)(z))

def and.memo(-P: (Ro.Talk -> Type), -Q: (Ro.Talk -> Data), -R: (Ro.Talk -> Type), -E: Data, -M: Data, h: Sigma<Ro.Talk, v => P(v) & Q(v) & R(v) & E>, mm: M) -> Sigma<Ro.Talk, v => P(v) & Q(v) & R(v) & E & M>:
  match h:
    case Tuple{+v, Tuple{p, Tuple{q, Tuple{r, y}}}}:
      Tuple{v, Tuple{p, Tuple{q, Tuple{r, Tuple{y, mm}}}}}

def r.told(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +m: Ro.Tell, +y: X, -N: (Ro.Talk -> Type), i: Rk.is.role(w), g: Right(M, e, t, l, h, a, b), +hr: {I.s.runs(l, w) == True{} : Bool},
  fr: Pp.Free(Pp.Now.l(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w)), Pp.Now.h(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w))), kp: {Ro.Due.is_kept(Pp.due(e, w), Nat.add(Ro.size(Ro.Tell.bytes(m)), Ro.Tell.size(m))) == True{} : Bool}, z: Ro.Tell.is_right(~X, ~read, m, Pp.Env.r(e), Pp.leads(e, w), Pp.Env.ns(e), y, Pp.pick(w, a, b), N)) ->
  Sigma<Ro.Talk, v => N(v) & {Ro.Talk.lent(v) == Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(Pp.pick(w, a, b))) : List<&2, Ro.Spot>} & Right(M, e, t, Pp.Now.l(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w)), Pp.Now.h(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w)), Pp.put.one(w, a, v), Pp.put.two(w, b, v))>:
  match g:
    case Tuple{g0, Tuple{ey, mm}}:
      and.memo(N, v => {Ro.Talk.lent(v) == Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(Pp.pick(w, a, b))) : List<&2, Ro.Spot>}, v => Pp.Good(e, t, Pp.Now.l(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w)), Pp.Now.h(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w)), Pp.put.one(w, a, v), Pp.put.two(w, b, v)), Pl.Eyes(Pp.Env.main(e), Pp.Now.l(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w))), M, told.eyes(~X, ~read, Pp.Env.main(e), e, t, l, h, a, b, w, m, y, N, i, g0, hr, fr, kp, z, ey), mm)

# what the caller of the step can know of the state after the row
def Memo(+e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap()) -> Data:
  K.P2(En.Between(e, t, l, h), Pl.Eyes(Pp.Env.main(e), l))

def memo.put(+e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, g: Pp.Good(e, t, l, h, a, b), +ey: Pl.Eyes(Pp.Env.main(e), l)) -> Right(Memo(e, t, l, h), e, t, l, h, a, b):
  En.split(Pp.Good(e, t, l, h, a, b), En.Between(e, t, l, h), Right(Memo(e, t, l, h), e, t, l, h, a, b), En.good.of(e, t, l, h, a, b, g), g1 => +q => Tuple{g1, Tuple{ey, Tuple{q, ey}}})

# as long as there are numbers
def Good(-M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +ta: Ro.Talk, +tb: Ro.Talk) -> Type:
  Unless(full(l, h), Right(M, e, t, l, h, ta, tb))

def or.no(a: Bool, b: Bool, h: {a || b == False{} : Bool}) -> K.P2(Su.Fa(a), Su.Fa(b)):
  match a:
    case True{}:
      K.ft(K.P2(Su.Fa(True{}), Su.Fa(b)), h)
    case False{}:
      Tuple{{==}, h}

def or.both(a: Bool, -b: Bool, x: Su.Fa(a), y: Su.Fa(b)) -> {a || b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({True{} || b == False{} : Bool}, x)
    case False{}:
      y

def back.at(+l: L.Link, +h: Pp.Heap(), +m: L.Link, +k: Pp.Heap(), on: Gr.On(l, m), oh: Gb.On(T.Bytes(), h, k), e: K.P2(Su.Fa(L.Link.is_full(m)), Su.Fa(Ne.Heap.is_full(T.Bytes(), k)))) -> Pp.Free(l, h):
  match e:
    case Tuple{x, y}:
      or.both(L.Link.is_full(l), Ne.Heap.is_full(T.Bytes(), h), Gr.not_full(l, m, on, x), Gb.not_full(T.Bytes(), h, k, oh, y))

# LAW: no last number at the end, so there was none before
def full.back(+l: L.Link, +h: Pp.Heap(), +m: L.Link, +k: Pp.Heap(), on: Gr.On(l, m), oh: Gb.On(T.Bytes(), h, k), e: Pp.Free(m, k)) -> Pp.Free(l, h):
  back.at(l, h, m, k, on, oh, or.no(L.Link.is_full(m), Ne.Heap.is_full(T.Bytes(), k), e))

def good.open(b: Bool, -P: Type, e: {b == False{} : Bool}, g: Unless(b, P)) -> P:
  match b:
    case True{}:
      K.ft(P, e)
    case False{}:
      g

def good.if(b: Bool, -M: Data, +e: Pp.Env, -t: Ro.Talk, -u: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +m: L.Link, +k: Pp.Heap(), -ta: Ro.Talk, -tb: Ro.Talk, -va: Ro.Talk, -vb: Ro.Talk, on: Gr.On(l, m), oh: Gb.On(T.Bytes(), h, k), +eb: {full(m, k) == b : Bool},
  f: Pp.Free(m, k) -> Right(M, e, t, l, h, ta, tb) -> Right(M, e, u, m, k, va, vb), g: Good(M, e, t, l, h, ta, tb)) -> Unless(b, Right(M, e, u, m, k, va, vb)):
  match b:
    case True{}:
      Unit{}
    case False{}:
      f(eb)(good.open(full(l, h), Right(M, e, t, l, h, ta, tb), full.back(l, h, m, k, on, oh, eb), g))

# from one state to the next
def good(-M: Data, +e: Pp.Env, -t: Ro.Talk, -u: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +m: L.Link, +k: Pp.Heap(), -ta: Ro.Talk, -tb: Ro.Talk, -va: Ro.Talk, -vb: Ro.Talk, on: Gr.On(l, m), oh: Gb.On(T.Bytes(), h, k),
  f: Pp.Free(m, k) -> Right(M, e, t, l, h, ta, tb) -> Right(M, e, u, m, k, va, vb), g: Good(M, e, t, l, h, ta, tb)) -> Good(M, e, u, m, k, va, vb):
  good.if(full(m, k), M, e, t, u, l, h, m, k, ta, tb, va, vb, on, oh, {==}, f, g)

# What is known always
# --------------------

# a role that ended does not run
def Alive(-l: L.Link, -v: L.Who) -> Data:
  Su.Fa(I.s.dead(l, v) && I.s.runs(l, v))

# main that runs asked nothing that the outside does not know
def Asked(b: Bool, -ta: Ro.Talk, -t: Ro.Talk) -> Data:
  match b:
    case True{}:
      {W.asked(ta) == W.asked(t) : List<&2, T.Bytes()>}
    case False{}:
      Unit

def Facts(-e: Pp.Env, +l: L.Link, -ta: Ro.Talk, -t: Ro.Talk) -> Data:
  K.P2({L.Link.main(l) == Pp.Env.main(e) : Bool}, K.P2(Alive(l, L.Who.one{}), K.P2(Alive(l, L.Who.two{}), K.P2({I.s.runs(l, L.Who.out{}) == False{} : Bool}, K.P2(Ps.Covers(Pp.Env.d(e)), Asked(I.s.runs(l, L.Who.one{}), ta, t))))))

def alive.flags(-l: L.Link, -m: L.Link, -v: L.Who, f: Pp.Flags(l, m, v), h: Alive(l, v)) -> Alive(m, v):
  match f:
    case Tuple{r, d}:
      %Equal.sym(Bool, I.s.runs(m, v), I.s.runs(l, v), r) : Su.Fa(I.s.dead(m, v) && _)
      %Equal.sym(Bool, I.s.dead(m, v), I.s.dead(l, v), d) : Su.Fa(_ && I.s.runs(l, v))
      h

def out.flags(-l: L.Link, -m: L.Link, f: Pp.Flags(l, m, L.Who.out{}), h: {I.s.runs(l, L.Who.out{}) == False{} : Bool}) -> {I.s.runs(m, L.Who.out{}) == False{} : Bool}:
  match f:
    case Tuple{r, _}:
      Equal.trans(Bool, I.s.runs(m, L.Who.out{}), I.s.runs(l, L.Who.out{}), False{}, r, h)

def asked.flags(-l: L.Link, -m: L.Link, -ta: Ro.Talk, -t: Ro.Talk, f: Pp.Flags(l, m, L.Who.one{}), h: Asked(I.s.runs(l, L.Who.one{}), ta, t)) -> Asked(I.s.runs(m, L.Who.one{}), ta, t):
  match f:
    case Tuple{r, _}:
      %Equal.sym(Bool, I.s.runs(m, L.Who.one{}), I.s.runs(l, L.Who.one{}), r) : Asked(_, ta, t)
      h

def facts(-e: Pp.Env, -l: L.Link, -m: L.Link, -ta: Ro.Talk, -t: Ro.Talk, +c: Pp.Calm(l, m), h: Facts(e, l, ta, t)) -> Facts(e, m, ta, t):
  match c h:
    case Tuple{+em, Tuple{_, Tuple{+f1, Tuple{+f2, f3}}}} Tuple{e0, Tuple{a1, Tuple{a2, Tuple{o, Tuple{cv, q}}}}}:
      Tuple{Equal.trans(Bool, L.Link.main(m), L.Link.main(l), Pp.Env.main(e), em, e0), Tuple{alive.flags(l, m, L.Who.one{}, f1, a1), Tuple{alive.flags(l, m, L.Who.two{}, f2, a2), Tuple{out.flags(l, m, f3, o), Tuple{cv, asked.flags(l, m, ta, t, f1, q)}}}}}

def calm.on(-l: L.Link, -m: L.Link, c: Pp.Calm(l, m)) -> Gr.On(l, m):
  match c:
    case Tuple{_, Tuple{x, _}}:
      x

def calm.one(-l: L.Link, -m: L.Link, c: Pp.Calm(l, m)) -> Pp.Flags(l, m, L.Who.one{}):
  match c:
    case Tuple{_, Tuple{_, Tuple{x, _}}}:
      x

def calm.two(-l: L.Link, -m: L.Link, c: Pp.Calm(l, m)) -> Pp.Flags(l, m, L.Who.two{}):
  match c:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}:
      x

def facts.covers(-e: Pp.Env, -l: L.Link, -ta: Ro.Talk, -t: Ro.Talk, q: Facts(e, l, ta, t)) -> Ps.Covers(Pp.Env.d(e)):
  match q:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}}:
      x

# The dues
# --------

def covers.one(d: Ps.Dues, h: Ps.Covers(d)) -> Ps.Covers.role(Ps.Dues.all(d), Ps.Dues.one(d), Ps.Dues.cap(d)):
  match d h:
    case Ps.Dues{_, _, _, _} Tuple{x, _}:
      x

def covers.two(d: Ps.Dues, h: Ps.Covers(d)) -> Ps.Covers.role(Ps.Dues.all(d), Ps.Dues.two(d), Ps.Dues.cap(d)):
  match d h:
    case Ps.Dues{_, _, _, _} Tuple{_, Tuple{x, _}}:
      x

def due.role(all: Ro.Due, d: Ro.Due, -cap: Nat, h: Ps.Covers.role(all, d, cap)) -> {Ro.Due.is_due(all) == Ro.Due.is_due(d) : Bool}:
  match all d h:
    case Ro.Due{False{}, _, _, _} Ro.Due{False{}, _, _, _} _:
      {==}
    case Ro.Due{True{}, _, _, _} Ro.Due{True{}, _, _, _} _:
      {==}
    case Ro.Due{True{}, _, _, _} Ro.Due{False{}, _, _, _} no:
      Empty.absurd({True{} == False{} : Bool}, no)
    case Ro.Due{False{}, _, _, _} Ro.Due{True{}, _, _, _} no:
      Empty.absurd({False{} == True{} : Bool}, no)

def both.so(a: Bool, -b: Bool, x: {a == True{} : Bool}, y: {b == True{} : Bool}) -> {a && b == True{} : Bool}:
  match a:
    case True{}:
      y
    case False{}:
      x

def fits.met(d: Ro.Due, +f: Nat, +n: Nat, h: Ps.Met(d, f, n)) -> Ps.Fits(d, n):
  match d:
    case Ro.Due{True{}, +fuel, +long, _}:
      K.and.r(Nat.is_le(fuel, f), Nat.is_le(n, long), h)
    case Ro.Due{False{}, _, _, _}:
      Unit{}

def met.of(d: Ro.Due, -f: Nat, -n: Nat, h: Ro.Due.is_met(d, f, n)) -> Ps.Met(d, f, n):
  match d:
    case Ro.Due{True{}, _, _, _}:
      h
    case Ro.Due{False{}, _, _, _}:
      Unit{}

# LAW: the fuel of the pair is enough for the row of the role
def met.role(all: Ro.Due, d: Ro.Due, -cap: Nat, +f: Nat, +n0: Nat, +n: Nat, cv: Ps.Covers.role(all, d, cap), hf: Ps.Met(all, f, n0), z: Ps.Fits(d, n)) -> Ro.Due.is_met(d, f, n):
  match all d cv:
    case Ro.Due{False{}, _, _, _} Ro.Due{False{}, _, _, _} _:
      Unit{}
    case Ro.Due{True{}, +g, +to, _} Ro.Due{True{}, +fuel, +long, _} Tuple{a, _}:
      both.so(Nat.is_le(fuel, f), Nat.is_le(n, long), K.le.trans(fuel, g, f, a, K.and.l(Nat.is_le(g, f), Nat.is_le(n0, to), hf)), z)
    case Ro.Due{True{}, _, _, _} Ro.Due{False{}, _, _, _} no:
      Unit{}
    case Ro.Due{False{}, _, _, _} Ro.Due{True{}, +fuel, +long, _} no:
      Empty.absurd({Nat.is_le(fuel, f) && Nat.is_le(n, long) == True{} : Bool}, no)

# The pair
# --------

def Lo.one(+e: Pp.Env, n: Nat) -> Nat:
  Pl.low(Pp.Env.main(e), Pp.Env.one(e), n)

def Lo.two(e: Pp.Env, n: Nat) -> Nat:
  n

# tp: at most so many steps are left to role one
def Side_a(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +l: L.Link, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +e: Pp.Env, +a: A, +ha: Ne.Held, +ta: Ro.Talk) -> Type:
  Pl.Does(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, I.s.dead(l, L.Who.one{}), I.s.runs(l, L.Who.one{}), Lo.one(e, k), Lo.one(e, n), tp, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), a, ha, ta)

def Side_b(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +l: L.Link, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +e: Pp.Env, +b: B, +hb: Ne.Held, +tb: Ro.Talk) -> Type:
  Pl.Does(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, I.s.dead(l, L.Who.two{}), I.s.runs(l, L.Who.two{}), k, n, None{}, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), b, hb, tb)

# in a step: t is the talk of the outside after its row. k: the steps of a role that runs, n: of one that waits
def Known(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, x: Ne.Both<A, B>) -> Type:
  match x:
    case Ne.Both{+a, +b, +l, +h, +ha, +hb, +cs}:
      Sigma<Ro.Talk, ta => Sigma<Ro.Talk, tb => Good(M, e, t, l, h, ta, tb) & Facts(e, l, ta, t) & {cs == cr : List<&2, Ne.Choice>} & Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, tp, e, a, ha, ta) & Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, tp, e, b, hb, tb)>>

# what the step gives. N: what is so after the message, for the pair and the talk of the outside then
def Then(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, N: (Ne.Both<A, B> -> Ro.Talk -> Type), +e: Pp.Env, +t: Ro.Talk, m: Maybe<&2, H.Pulse<Ne.Both<A, B>>>) -> Type:
  Ro.Pulse.is_right(~Ne.Both<A, B>, ~Ne.Both.read(~A, ~B), m, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.all(e), Pp.Env.ns(e), t, N)

def side_a(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +l: L.Link, +m: L.Link, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +e: Pp.Env, +a: A, +ha: Ne.Held, +ta: Ro.Talk, f: Pp.Flags(l, m, L.Who.one{}), s: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, tp, e, a, ha, ta)) -> Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, n, tp, e, a, ha, ta):
  match f:
    case Tuple{r, d}:
      %Equal.sym(Bool, I.s.runs(m, L.Who.one{}), I.s.runs(l, L.Who.one{}), r) : Pl.Does(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, I.s.dead(m, L.Who.one{}), _, Lo.one(e, k), Lo.one(e, n), tp, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), a, ha, ta)
      %Equal.sym(Bool, I.s.dead(m, L.Who.one{}), I.s.dead(l, L.Who.one{}), d) : Pl.Does(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, _, I.s.runs(l, L.Who.one{}), Lo.one(e, k), Lo.one(e, n), tp, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), a, ha, ta)
      s

def side_b(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +l: L.Link, +m: L.Link, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +e: Pp.Env, +b: B, +hb: Ne.Held, +tb: Ro.Talk, f: Pp.Flags(l, m, L.Who.two{}), s: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, tp, e, b, hb, tb)) -> Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, n, tp, e, b, hb, tb):
  match f:
    case Tuple{r, d}:
      %Equal.sym(Bool, I.s.runs(m, L.Who.two{}), I.s.runs(l, L.Who.two{}), r) : Pl.Does(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, I.s.dead(m, L.Who.two{}), _, k, n, None{}, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), b, hb, tb)
      %Equal.sym(Bool, I.s.dead(m, L.Who.two{}), I.s.dead(l, L.Who.two{}), d) : Pl.Does(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, _, I.s.runs(l, L.Who.two{}), k, n, None{}, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), b, hb, tb)
      s

# the link goes from l to m, and no talk sees it
def moves(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, x: Ne.Both<A, B>, +m: L.Link, +c: Pp.Calm(Ne.Both.link(~A, ~B, x), m), f: @+h: Pp.Heap() -> @+a: Ro.Talk -> @+b: Ro.Talk -> Right(M, e, t, Ne.Both.link(~A, ~B, x), h, a, b) -> Right(M, e, t, m, h, a, b),
  s: Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, x)) -> Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, Ne.Both.with_link(~A, ~B, x, m)):
  match x s:
    case Ne.Both{+a, +b, +l, +h, +ha, +hb, +cs} Tuple{+ta, Tuple{+tb, Tuple{g, Tuple{+q, Tuple{+ec, Tuple{sa, sb}}}}}}:
      Tuple{ta, Tuple{tb, Tuple{good(M, e, t, t, l, h, m, h, ta, tb, ta, tb, calm.on(l, m, c), Gb.self(T.Bytes(), h), _ => f(h)(ta)(tb), g), Tuple{facts(e, l, m, ta, t, c, q),
        Tuple{ec, Tuple{side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, m, k, n, tp, e, a, ha, ta, calm.one(l, m, c), sa), side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, m, k, n, tp, e, b, hb, tb, calm.two(l, m, c), sb)}}}}}}

def p2.fst(-P: Data, -Q: Data, h: K.P2(P, Q)) -> P:
  match h:
    case Tuple{x, _}:
      x

def p2.snd(-P: Data, -Q: Data, h: K.P2(P, Q)) -> Q:
  match h:
    case Tuple{_, x}:
      x

# Fewer steps
# -----------

def le.back(+n: Nat, +i: Nat, h: {Nat.is_le(1n+n, i) == True{} : Bool}) -> {Nat.is_le(n, i) == True{} : Bool}:
  K.le.trans(n, 1n+n, i, K.le.succ(n, n, K.le.refl(n)), h)

def ready.less(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: Rc.Reach, ~takes: Rc.Reach, +k: Nat, +n: Nat, +lv: Ps.Le(n, k), +tp: Maybe<&2, Nat>, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: Bo.Names, +x: X, +t: Ro.Talk, h: Pl.Ready(~X, ~read, ~drive, ~gives, ~takes, k, tp, r, main, due, ns, x, t)) -> Pl.Ready(~X, ~read, ~drive, ~gives, ~takes, n, tp, r, main, due, ns, x, t):
  match h:
    case Tuple{+i, Tuple{Tuple{l, tt}, g}}:
      Tuple{i, Tuple{Tuple{K.le.trans(n, k, i, lv, l), tt}, g}}

def busy.less(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: Rc.Reach, ~takes: Rc.Reach, +k: Nat, +n: Nat, +lv: Ps.Le(n, k), +tp: Maybe<&2, Nat>, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: Bo.Names, +x: X, +row: T.Bytes(), +u: Ro.Talk, h: Pl.Busy(~X, ~read, ~drive, ~gives, ~takes, k, tp, r, main, due, ns, x, row, u)) -> Pl.Busy(~X, ~read, ~drive, ~gives, ~takes, n, tp, r, main, due, ns, x, row, u):
  match h:
    case Tuple{+t, Tuple{+ss, Tuple{+cs, Tuple{e, Tuple{c, Tuple{w, Tuple{z, g}}}}}}}:
      Tuple{t, Tuple{ss, Tuple{cs, Tuple{e, Tuple{c, Tuple{w, Tuple{z, ready.less(~X, ~read, ~drive, ~gives, ~takes, k, n, lv, tp, r, main, due, ns, x, t, g)}}}}}}}

# a role that waits has one step more
def does.low(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: Rc.Reach, ~takes: Rc.Reach, d: Bool, p: Bool, +k: Nat, +n: Nat, +k2: Nat, +n2: Nat, +lk: Ps.Le(k2, k), +ln: Ps.Le(n2, n), +tp: Maybe<&2, Nat>, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: Bo.Names, +x: X, h: Ne.Held, +u: Ro.Talk, s: Pl.Does(~X, ~read, ~drive, ~gives, ~takes, d, p, k, n, tp, r, main, due, ns, x, h, u)) -> Pl.Does(~X, ~read, ~drive, ~gives, ~takes, d, p, k2, n2, tp, r, main, due, ns, x, h, u):
  match d p h s:
    case True{} _ _ _:
      Unit{}
    case False{} True{} Ne.Held{_, +row} Tuple{e, g}:
      Tuple{e, busy.less(~X, ~read, ~drive, ~gives, ~takes, k, k2, lk, tp, r, main, due, ns, x, row, u, g)}
    case False{} False{} Ne.Held{_, _} Tuple{e, g}:
      Tuple{e, ready.less(~X, ~read, ~drive, ~gives, ~takes, n, n2, ln, tp, r, main, due, ns, x, u, g)}

def one.more(+n: Nat) -> Ps.Le(n, 1n+n):
  K.le.succ(n, n, K.le.refl(n))

def low.le(main: Bool, d: Ro.Due, +a: Nat, +b: Nat, h: Ps.Le(a, b)) -> Ps.Le(Pl.low(main, d, a), Pl.low(main, d, b)):
  match main d:
    case True{} Ro.Due{True{}, _, _, _}:
      {==}
    case True{} Ro.Due{False{}, _, _, _}:
      h
    case False{} Ro.Due{_, _, _, _}:
      h

def prev(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+m:
      m

# one step less is left
def down(tp: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match tp:
    case Some{j}:
      Some{prev(j)}
    case None{}:
      None{}

def low.down(main: Bool, d: Ro.Due, +n: Nat) -> Ps.Le(Pl.low(main, d, n), prev(Pl.low(main, d, 1n+n))):
  match main d:
    case True{} Ro.Due{True{}, _, _, _}:
      {==}
    case True{} Ro.Due{False{}, _, _, _}:
      K.le.refl(n)
    case False{} Ro.Due{_, _, _, _}:
      K.le.refl(n)

# without a step left only a main that is due can be there
def Zero(k: Nat, -main: Bool, -d: Ro.Due) -> Data:
  match k:
    case 0n:
      K.P2({main == True{} : Bool}, {Ro.Due.is_due(d) == True{} : Bool})
    case 1n+_:
      Unit

def low.zero(main: Bool, d: Ro.Due, +n: Nat) -> Zero(Pl.low(main, d, 1n+n), main, d):
  match main d:
    case True{} Ro.Due{True{}, _, _, _}:
      Tuple{{==}, {==}}
    case True{} Ro.Due{False{}, _, _, _}:
      Unit{}
    case False{} Ro.Due{_, _, _, _}:
      Unit{}

def top.down(tp: Maybe<&2, Nat>, +j: Nat, h: Pl.Top(tp, 1n+j)) -> Pl.Top(down(tp), j):
  match tp:
    case None{}:
      Unit{}
    case Some{0n}:
      K.ff(Ps.Le(j, 0n), h)
    case Some{1n+(+m)}:
      h

def in.down(k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +j: Nat, +lv: Ps.Le(n, prev(k)), h: Pl.In(k, tp, 1n+j)) -> Pl.In(n, down(tp), j):
  match k h:
    case 0n Tuple{_, tt}:
      Tuple{K.le.trans(n, 0n, j, lv, K.le.of_zero(j)), top.down(tp, j, tt)}
    case 1n+(+m) Tuple{l, tt}:
      Tuple{K.le.trans(n, m, j, lv, l), top.down(tp, j, tt)}

def end.over.is(main: Bool, d: Ro.Due, -t: Ro.Talk, em: {main == True{} : Bool}, ed: {Ro.Due.is_due(d) == True{} : Bool}, h: {Bool.not(main) || Bool.not(Ro.Due.is_due(d)) || Ro.Talk.is_over(t) == True{} : Bool}) -> Pt.Over(t):
  match main d:
    case True{} Ro.Due{True{}, _, _, _}:
      h
    case True{} Ro.Due{False{}, _, _, _}:
      K.ff(Pt.Over(t), ed)
    case False{} Ro.Due{_, _, _, _}:
      K.ff(Pt.Over(t), em)

# LAW: a role that hears a row has a step left
def none.left(k: Nat, -G: Type, +main: Bool, +d: Ro.Due, +ss: List<&2, Ro.Say<T.Bytes()>>, +ns: Bo.Names, +t: Ro.Talk, -u: Ro.Heard, l: Ps.Le(k, 0n), z: Zero(k, main, d), he: {Ro.Says.hear(ss, main, ns, t) == Some{u} : Maybe<&2, Ro.Heard>}, h: {Bool.not(main) || Bool.not(Ro.Due.is_due(d)) || Ro.Talk.is_over(t) == True{} : Bool}) -> G:
  match k z:
    case 1n+_ _:
      K.ff(G, l)
    case 0n Tuple{+em, ed}:
      K.none.some(Ro.Heard, G, u, Equal.trans(Maybe<&2, Ro.Heard>, None{}, Ro.Says.hear(ss, True{}, ns, t), Some{u}, Equal.sym(Maybe<&2, Ro.Heard>, Ro.Says.hear(ss, True{}, ns, t), None{}, Pt.over.none(ss, ns, t, end.over.is(main, d, t, em, ed, h))), (%em : {Ro.Says.hear(ss, _, ns, t) == Some{u} : Maybe<&2, Ro.Heard>}; he)))

# and one that runs too
def less(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +tp: Maybe<&2, Nat>, +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, x: Ne.Both<A, B>, s: Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cr, M, e, t, x)) -> Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, n, tp, cr, M, e, t, x):
  match x s:
    case Ne.Both{+a, +b, +l, +h, +ha, +hb, +cs} Tuple{+ta, Tuple{+tb, Tuple{g, Tuple{+q, Tuple{+ec, Tuple{sa, sb}}}}}}:
      Tuple{ta, Tuple{tb, Tuple{g, Tuple{q, Tuple{ec, Tuple{does.low(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, I.s.dead(l, L.Who.one{}), I.s.runs(l, L.Who.one{}), Lo.one(e, 1n+n), Lo.one(e, n), Lo.one(e, n), Lo.one(e, n), low.le(Pp.Env.main(e), Pp.Env.one(e), n, 1n+n, one.more(n)), K.le.refl(Lo.one(e, n)), tp, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), a, ha, ta, sa), does.low(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, I.s.dead(l, L.Who.two{}), I.s.runs(l, L.Who.two{}), 1n+n, n, n, n, one.more(n), K.le.refl(n), None{}, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), b, hb, tb, sb)}}}}}}

# The row of the outside
# ----------------------

def dead.pick(d: Bool, r: Bool, +a: Bool, +b: Bool, +c: Bool, +o: Bool, h: Su.Tr2(Tt.so(d && True{}, Bool.not(a) && (Bool.not(b) && (Bool.not(c) && (Bool.not(o) && Bool.not(r))))))) -> Su.Fa(d && r):
  match d r:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      K.ff(Su.Fa(True{}), K.and.r(Bool.not(o), False{}, K.and.r(Bool.not(c), Bool.not(o) && False{}, K.and.r(Bool.not(b), Bool.not(c) && (Bool.not(o) && False{}), K.and.r(Bool.not(a), Bool.not(b) && (Bool.not(c) && (Bool.not(o) && False{})), h)))))

def dead.runs(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +v: L.Who, +sp: W.Spots(y => I.Local(l, d, g, I.X.none(), y))) -> Alive(l, v):
  dead.pick(I.s.dead(l, v), I.s.runs(l, v), I.s.cell(l, v, 0, 0), I.s.key(l, v, 0, 0), I.s.open(l, v, 0, 0), I.s.work(l, v, 0), Ge.dead(l, d, g, I.X.none(), sp, v, 0, 0, 0))

def not.so(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# what is always so at the start
def Seen(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk) -> Type:
  K.P2({L.Link.main(R.Fix.l0(f)) == R.Fix.main(f) : Bool}, K.P2(Alive(R.Fix.l0(f), L.Who.one{}), K.P2(Alive(R.Fix.l0(f), L.Who.two{}), K.P2({I.s.runs(R.Fix.l0(f), L.Who.out{}) == False{} : Bool}, {W.asked(a) == W.asked(R.Fix.t(f)) : List<&2, T.Bytes()>})))) & Ps.Start(f, a, b)

def start.facts(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, h: Ps.Start(f, a, b)) -> Seen(f, a, b):
  match h:
    case Tuple{Tuple{tk, Tuple{Tuple{+fl, Tuple{k1, Tuple{k2, Tuple{k3, +aw}}}}, Tuple{+em, x}}}, Tuple{u, Tuple{q1, Tuple{+q2, q3}}}}:
      +sp = {Fr.fine.spots(R.Fix.l0(f), Rw.base(f), Nil{}, 0n, 0n, fl) : W.Spots(y => I.Local(R.Fix.l0(f), R.Fix.d(f), R.Fix.g(f), I.X.none(), y))}
      Tuple{Tuple{Equal.sym(Bool, R.Fix.main(f), L.Link.main(R.Fix.l0(f)), em), Tuple{dead.runs(R.Fix.l0(f), R.Fix.d(f), R.Fix.g(f), L.Who.one{}, sp), Tuple{dead.runs(R.Fix.l0(f), R.Fix.d(f), R.Fix.g(f), L.Who.two{}, sp), Tuple{not.so(I.s.runs(R.Fix.l0(f), L.Who.out{}), Sm.runs.no(L.Link.side(R.Fix.l0(f), L.Who.out{}), aw)), q2}}}},
        Tuple{Tuple{tk, Tuple{Tuple{fl, Tuple{k1, Tuple{k2, Tuple{k3, aw}}}}, Tuple{em, x}}}, Tuple{u, Tuple{q1, Tuple{q2, q3}}}}}

def asked.start(b: Bool, -ta: Ro.Talk, -t: Ro.Talk, -u: Ro.Talk, h: {W.asked(ta) == W.asked(t) : List<&2, T.Bytes()>}, g: {W.asked(u) == W.asked(t) : List<&2, T.Bytes()>}) -> Asked(b, ta, u):
  match b:
    case True{}:
      Equal.trans(List<&2, T.Bytes()>, W.asked(ta), W.asked(t), W.asked(u), h, Equal.sym(List<&2, T.Bytes()>, W.asked(u), W.asked(t), g))
    case False{}:
      Unit{}

def same.asked(-t: Ro.Talk, -u: Ro.Talk, h: Pt.Same(t, u)) -> {W.asked(u) == W.asked(t) : List<&2, T.Bytes()>}:
  match h:
    case Tuple{_, x}:
      x

def same.lent(-t: Ro.Talk, -u: Ro.Talk, h: Pt.Same(t, u)) -> {Ro.Talk.lent(u) == Ro.Talk.lent(t) : List<&2, Ro.Spot>}:
  match h:
    case Tuple{x, _}:
      x

def begin.if(b: Bool, -P: Type, f: {b == False{} : Bool} -> P) -> Unless(b, P):
  match b:
    case True{}:
      Unit{}
    case False{}:
      f({==})

# the names of the row are given, and the link heard it
def heard.at(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, x: Ne.Says<T.Bytes()>, +n: Nat, +tp: Maybe<&2, Nat>, +e: Pp.Env, -t: Ro.Talk, +u: Ro.Talk, +a: A, +b: B, +l: L.Link, +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ps0: List<&2, L.Who>, +ta: Ro.Talk, +tb: Ro.Talk, +q: Facts(e, l, ta, u),
  f: Pp.Free(Sl.said(x, L.Link.next(l, ps0)), Sl.heap.of(x)) -> Right(Memo(e, u, Sl.said(x, L.Link.next(l, ps0)), Sl.heap.of(x)), e, u, Sl.said(x, L.Link.next(l, ps0)), Sl.heap.of(x), ta, tb), sa: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, 1n+n, n, tp, e, a, ha, ta), sb: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, 1n+n, n, tp, e, b, hb, tb), -h: Pp.Heap(), -rest: List<&2, Ne.Choice>) ->
  Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cs, Memo(e, u, Ne.Both.link(~A, ~B, Ne.Row.heard(~A, ~B, x, Ne.Both{a, b, l, h, ha, hb, rest}, ps0, cs)), Ne.Both.heap(~A, ~B, Ne.Row.heard(~A, ~B, x, Ne.Both{a, b, l, h, ha, hb, rest}, ps0, cs))), e, u, Ne.Row.heard(~A, ~B, x, Ne.Both{a, b, l, h, ha, hb, rest}, ps0, cs)):
  match x:
    case Ne.Says{+k, +ss}:
      +m = {L.Link.says(ss, L.Link.next(l, ps0)) : L.Link}
      +c = {p.hear.calm(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)(l)(ss)(ps0) : Pp.Calm(l, m)}
      Tuple{ta, Tuple{tb, Tuple{begin.if(full(m, k), Right(Memo(e, u, m, k), e, u, m, k, ta, tb), f), Tuple{facts(e, l, m, ta, u, c, q), Tuple{{==}, Tuple{side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, m, 1n+n, n, tp, e, a, ha, ta, calm.one(l, m, c), sa), side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, m, 1n+n, n, tp, e, b, hb, tb, calm.two(l, m, c), sb)}}}}}}

def heard.on(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +tp: Maybe<&2, Nat>, +r: Ro.Run, +main: Bool, +dd: Ps.Dues, +ns: Bo.Names, +t: Ro.Talk, +u: Ro.Talk, +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>, +a: A, +b: B, +l: L.Link, +names: L.Supply, +bs: L.Dict(T.Bytes()), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ps0: List<&2, L.Who>, +ta: Ro.Talk, +tb: Ro.Talk,
  +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks(), sf: Seen(R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs}, ta, tb), sm: Ps.Sized(dd, Ne.Heap{names, bs}, l), +ey: Pl.Eyes(main, l), +cv: Ps.Covers(dd), hz: Ps.Fits(Ps.Dues.all(dd), Ro.size(Ro.Says.bytes(ss))), sa: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, 1n+n, 1n+n, tp, Pp.Env{r, main, ns, dd}, a, ha, ta), sb: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, 1n+n, 1n+n, tp, Pp.Env{r, main, ns, dd}, b, hb, tb),
  +he: {Ro.Says.hear(ss, main, ns, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, hc: Ro.Claims.hold(r, cl), -rest: List<&2, Ne.Choice>) ->
  Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cs, Memo(Pp.Env{r, main, ns, dd}, u, Ne.Both.link(~A, ~B, Ne.Row.heard(~A, ~B, Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Ne.Heap{names, bs}, Nil{}}), Ne.Both{a, b, l, Ne.Heap{names, bs}, ha, hb, rest}, ps0, cs)), Ne.Both.heap(~A, ~B, Ne.Row.heard(~A, ~B, Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Ne.Heap{names, bs}, Nil{}}), Ne.Both{a, b, l, Ne.Heap{names, bs}, ha, hb, rest}, ps0, cs))), Pp.Env{r, main, ns, dd}, u, Ne.Row.heard(~A, ~B, Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Ne.Heap{names, bs}, Nil{}}), Ne.Both{a, b, l, Ne.Heap{names, bs}, ha, hb, rest}, ps0, cs)):
  match sf:
    case Tuple{Tuple{em, Tuple{a1, Tuple{a2, Tuple{ro, +q}}}}, s1}:
      heard.at(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Ne.Heap{names, bs}, Nil{}}), n, tp, Pp.Env{r, main, ns, dd}, t, u, a, b, l, ha, hb, cs, ps0, ta, tb,
        Tuple{em, Tuple{a1, Tuple{a2, Tuple{ro, Tuple{cv, asked.start(I.s.runs(l, L.Who.one{}), ta, t, u, q, same.asked(t, u, Pt.heard(ss, main, ns, t, u, cl, he)))}}}}},
        fr => memo.put(Pp.Env{r, main, ns, dd}, u, Sl.said(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Ne.Heap{names, bs}, Nil{}}), L.Link.next(l, ps0)), Sl.heap.of(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Ne.Heap{names, bs}, Nil{}})), ta, tb, p.hear(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)(Pp.Env{r, main, ns, dd})(t)(l)(Ne.Heap{names, bs})(ta)(tb)(ss)(ps0)(u)(cl)(Tuple{d, Tuple{g, Tuple{z, Tuple{o, Tuple{s1, sm}}}}})(he)(hc)(hz)(fr), eyes.map(main, l, Sl.said(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Ne.Heap{names, bs}, Nil{}}), L.Link.next(l, ps0)), em1 => y => Sh.said(ss, L.Link.next(l, ps0), Ne.Heap{names, bs}, ns, t, Ro.Heard{u, cl}, (%em1 : {Ro.Says.hear(ss, _, ns, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}; he), Sh.next(l, ps0, y)), ey)),
        does.low(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, I.s.dead(l, L.Who.one{}), I.s.runs(l, L.Who.one{}), Pl.low(main, Ps.Dues.one(dd), 1n+n), Pl.low(main, Ps.Dues.one(dd), 1n+n), Pl.low(main, Ps.Dues.one(dd), 1n+n), Pl.low(main, Ps.Dues.one(dd), n), K.le.refl(Pl.low(main, Ps.Dues.one(dd), 1n+n)), low.le(main, Ps.Dues.one(dd), n, 1n+n, one.more(n)), tp, r, main, Ps.Dues.one(dd), ns, a, ha, ta, sa), does.low(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, I.s.dead(l, L.Who.two{}), I.s.runs(l, L.Who.two{}), 1n+n, 1n+n, 1n+n, n, K.le.refl(1n+n), one.more(n), None{}, r, False{}, Ps.Dues.two(dd), ns, b, hb, tb, sb), Ne.Heap{names, bs}, rest)

def heard(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +tp: Maybe<&2, Nat>, +r: Ro.Run, +main: Bool, +dd: Ps.Dues, +ns: Bo.Names, +t: Ro.Talk, +u: Ro.Talk, +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>, x: Ne.Both<A, B>, +cs: List<&2, Ne.Choice>, +ps0: List<&2, L.Who>,
  s: Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a => b => Pl.Begin(w, a, b), 1n+n, 1n+n, tp, r, main, dd, ns, x, t), +cv: Ps.Covers(dd), hz: Ps.Fits(Ps.Dues.all(dd), Ro.size(Ro.Says.bytes(ss))), +he: {Ro.Says.hear(ss, main, ns, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, hc: Ro.Claims.hold(r, cl)) ->
  Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cs, Memo(Pp.Env{r, main, ns, dd}, u, Ne.Both.link(~A, ~B, Ne.Row.heard(~A, ~B, Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Ne.Both.heap(~A, ~B, x), Nil{}}), x, ps0, cs)), Ne.Both.heap(~A, ~B, Ne.Row.heard(~A, ~B, Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Ne.Both.heap(~A, ~B, x), Nil{}}), x, ps0, cs))), Pp.Env{r, main, ns, dd}, u, Ne.Row.heard(~A, ~B, Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Ne.Both.heap(~A, ~B, x), Nil{}}), x, ps0, cs)):
  match x s:
    case Ne.Both{+a, +b, +l, Ne.Heap{+names, +bs}, +ha, +hb, +rest} Tuple{+ta, Tuple{+tb, Tuple{+d, Tuple{+g, Tuple{+z, Tuple{+o, Tuple{Tuple{s1, +ey}, Tuple{sm, Tuple{sa, sb}}}}}}}}}:
      heard.on(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, r, main, dd, ns, t, u, ss, cl, a, b, l, names, bs, ha, hb, cs, ps0, ta, tb, d, g, z, o, start.facts(R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs}, ta, tb, s1), sm, ey, cv, hz, sa, sb, he, hc, rest)

# A step of a role
# ----------------

# the row of a role that runs. After its step it is right for n steps or more
def busy.goes(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: Rc.Reach, ~takes: Rc.Reach, +i: Nat, +k: Nat, +n: Nat, +lv: Ps.Le(n, prev(k)), +tp: Maybe<&2, Nat>, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: Bo.Names, +x: X, +zr: Zero(k, main, due), +t: Ro.Talk, +u: Ro.Talk, +ss: List<&2, Ro.Say<T.Bytes()>>, +cs: List<&2, Ro.Claim>,
  +f: Nat, +live: H.Live, +mapped: Bool, +lent: List<&2, Ro.Spot>, +el: {lent == Ro.Talk.lent(t) : List<&2, Ro.Spot>}, he: {Ro.Says.hear(ss, main, ns, t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}, hc: Ro.Claims.hold(r, cs), hz: Ro.Due.is_met(due, f, Ro.size(Ro.Says.bytes(ss))), l: Pl.In(k, tp, i),
  g: Ro.Role.goes(~X, ~read, ~drive, ~gives, ~takes, i, r, main, due, ns, x, t)) ->
  Sigma<Nat, j => Pl.In(n, down(tp), j) & Ro.Pulse.is_right(~X, ~read, drive(Ne.Live.of(live, Ro.Lent.by(gives, lent)))(Ne.Mapped.of(takes, mapped))(f)(x)(Ro.Says.bytes(ss)), r, main, due, ns, u,
    y => v => Ro.Role.goes(~X, ~read, ~drive, ~gives, ~takes, j, r, main, due, ns, y, v))>:
  match i:
    case 0n:
      none.left(k, Sigma<Nat, j => Pl.In(n, down(tp), j) & Ro.Pulse.is_right(~X, ~read, drive(Ne.Live.of(live, Ro.Lent.by(gives, lent)))(Ne.Mapped.of(takes, mapped))(f)(x)(Ro.Says.bytes(ss)), r, main, due, ns, u,
    y => v => Ro.Role.goes(~X, ~read, ~drive, ~gives, ~takes, j, r, main, due, ns, y, v))>, main, due, ss, ns, t, Ro.Heard{u, cs}, p2.fst(Ps.Le(k, 0n), Pl.Top(tp, 0n), l), zr, he, g)
    case 1n+(+j):
      Tuple{j, Tuple{in.down(k, n, tp, j, lv, l), g(f)(Ne.Live.of(live, Ro.Lent.by(gives, lent)))(Ne.Mapped.of(takes, mapped))(ss)(u)(cs)(he)(hc)(hz)((%el : Ro.Live.is_fair(Ne.Live.of(live, Ro.Lent.by(gives, lent)), Ro.Lent.by(gives, _)); Lf.live(live, Ro.Lent.by(gives, lent))))(Lf.mapped(takes, mapped))}}

def busy.step(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: Rc.Reach, ~takes: Rc.Reach, +k: Nat, +n: Nat, +lv: Ps.Le(n, prev(k)), +tp: Maybe<&2, Nat>, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: Bo.Names, +x: X, +zr: Zero(k, main, due), +row: T.Bytes(), +u: Ro.Talk,
  +f: Nat, +live: H.Live, +mapped: Bool, +lent: List<&2, Ro.Spot>, +el: {lent == Ro.Talk.lent(u) : List<&2, Ro.Spot>}, +all: Ro.Due, +cap: Nat, +n0: Nat, +cv: Ps.Covers.role(all, due, cap), +hf: Ps.Met(all, f, n0), h: Pl.Busy(~X, ~read, ~drive, ~gives, ~takes, k, tp, r, main, due, ns, x, row, u)) ->
  Sigma<Nat, j => Pl.In(n, down(tp), j) & Ro.Pulse.is_right(~X, ~read, drive(Ne.Live.of(live, Ro.Lent.by(gives, lent)))(Ne.Mapped.of(takes, mapped))(f)(x)(row), r, main, due, ns, u,
    y => v => Ro.Role.goes(~X, ~read, ~drive, ~gives, ~takes, j, r, main, due, ns, y, v))>:
  match h:
    case Tuple{+t, Tuple{+ss, Tuple{+cs, Tuple{+he, Tuple{hc, Tuple{+w, Tuple{+z, Tuple{+i, Tuple{+l, g}}}}}}}}}:
      %Equal.sym(T.Bytes(), row, Ro.Says.bytes(ss), w) : Sigma<Nat, j => Pl.In(n, down(tp), j) & Ro.Pulse.is_right(~X, ~read, drive(Ne.Live.of(live, Ro.Lent.by(gives, lent)))(Ne.Mapped.of(takes, mapped))(f)(x)(_), r, main, due, ns, u,
    y => v => Ro.Role.goes(~X, ~read, ~drive, ~gives, ~takes, j, r, main, due, ns, y, v))>
      busy.goes(~X, ~read, ~drive, ~gives, ~takes, i, k, n, lv, tp, r, main, due, ns, x, zr, t, u, ss, cs, f, live, mapped, lent, Equal.trans(List<&2, Ro.Spot>, lent, Ro.Talk.lent(u), Ro.Talk.lent(t), el, same.lent(t, u, Pt.heard(ss, main, ns, t, u, cs, he))), he, hc, met.role(all, due, cap, f, n0, Ro.size(Ro.Says.bytes(ss)), cv, hf, (%w : Ps.Fits(due, Ro.size(_)); z)), l, g)

# a role that runs
def does.busy(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: Rc.Reach, ~takes: Rc.Reach, d: Bool, p: Bool, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: Bo.Names, +x: X, +lent: List<&2, Ro.Spot>, +row: T.Bytes(), +u: Ro.Talk,
  hp: {p == True{} : Bool}, ha: Su.Fa(d && p), s: Pl.Does(~X, ~read, ~drive, ~gives, ~takes, d, p, k, n, tp, r, main, due, ns, x, Ne.Held{lent, row}, u)) -> {lent == Ro.Talk.lent(u) : List<&2, Ro.Spot>} & Pl.Busy(~X, ~read, ~drive, ~gives, ~takes, k, tp, r, main, due, ns, x, row, u):
  match d p s:
    case False{} True{} s1:
      s1
    case _ False{} _:
      K.ff({lent == Ro.Talk.lent(u) : List<&2, Ro.Spot>} & Pl.Busy(~X, ~read, ~drive, ~gives, ~takes, k, tp, r, main, due, ns, x, row, u), hp)
    case True{} True{} _:
      K.ft({lent == Ro.Talk.lent(u) : List<&2, Ro.Spot>} & Pl.Busy(~X, ~read, ~drive, ~gives, ~takes, k, tp, r, main, due, ns, x, row, u), ha)

def alive.no(d: Bool, p: Bool, hp: {p == True{} : Bool}, ha: Su.Fa(d && p)) -> {d == False{} : Bool}:
  match d p:
    case False{} _:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, hp)
    case True{} True{}:
      ha

def fst(-P: Type, -Q: Data, h: P & Q) -> P:
  match h:
    case Tuple{x, _}:
      x

# after the step of the role is taken in
# --------------------------------------

def off(d: Bool, -p: Bool, h: {p == False{} : Bool}) -> Su.Fa(d && p):
  match d:
    case True{}:
      h
    case False{}:
      {==}

def Unless.data(b: Bool, P: Data) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      P

def data.open(b: Bool, -P: Data, e: {b == False{} : Bool}, g: Unless.data(b, P)) -> P:
  match b:
    case True{}:
      K.ft(P, e)
    case False{}:
      g

def not.asked(b: Bool, -ta: Ro.Talk, -t: Ro.Talk, h: {b == False{} : Bool}) -> Asked(b, ta, t):
  match b:
    case True{}:
      K.ft(Asked(True{}, ta, t), h)
    case False{}:
      Unit{}

# the link m is l without the step of w
def Off(-l: L.Link, -m: L.Link, w: L.Who) -> Data:
  K.P2({L.Link.main(m) == L.Link.main(l) : Bool}, K.P2({I.s.runs(m, w) == False{} : Bool}, K.P2(Pp.Flags(l, m, L.Who.other(w)), Pp.Flags(l, m, L.Who.out{}))))

def facts.one(-e: Pp.Env, +l: L.Link, +m: L.Link, -ta: Ro.Talk, -t: Ro.Talk, o: Off(l, m, L.Who.one{}), h: Facts(e, l, ta, t)) -> Facts(e, m, ta, t):
  match o h:
    case Tuple{em, Tuple{+r, Tuple{f2, f3}}} Tuple{e0, Tuple{_, Tuple{a2, Tuple{o3, Tuple{cv, _}}}}}:
      Tuple{Equal.trans(Bool, L.Link.main(m), L.Link.main(l), Pp.Env.main(e), em, e0), Tuple{off(I.s.dead(m, L.Who.one{}), I.s.runs(m, L.Who.one{}), r), Tuple{alive.flags(l, m, L.Who.two{}, f2, a2), Tuple{out.flags(l, m, f3, o3), Tuple{cv, not.asked(I.s.runs(m, L.Who.one{}), ta, t, r)}}}}}

def facts.two(-e: Pp.Env, +l: L.Link, +m: L.Link, -ta: Ro.Talk, -t: Ro.Talk, o: Off(l, m, L.Who.two{}), h: Facts(e, l, ta, t)) -> Facts(e, m, ta, t):
  match o h:
    case Tuple{em, Tuple{+r, Tuple{+f1, f3}}} Tuple{e0, Tuple{a1, Tuple{_, Tuple{o3, Tuple{cv, q}}}}}:
      Tuple{Equal.trans(Bool, L.Link.main(m), L.Link.main(l), Pp.Env.main(e), em, e0), Tuple{alive.flags(l, m, L.Who.one{}, f1, a1), Tuple{off(I.s.dead(m, L.Who.two{}), I.s.runs(m, L.Who.two{}), r), Tuple{out.flags(l, m, f3, o3), Tuple{cv, asked.flags(l, m, ta, t, f1, q)}}}}}

def off.other(-l: L.Link, -m: L.Link, -w: L.Who, o: Off(l, m, w)) -> Pp.Flags(l, m, L.Who.other(w)):
  match o:
    case Tuple{_, Tuple{_, Tuple{f, _}}}:
      f

def taken.off(-l: L.Link, -m: L.Link, -w: L.Who, -D: Data, c: K.P2({L.Link.main(m) == L.Link.main(l) : Bool}, K.P2(Gr.On(l, m), K.P2({I.s.runs(m, w) == False{} : Bool}, K.P2(D, K.P2(Pp.Flags(l, m, L.Who.other(w)), Pp.Flags(l, m, L.Who.out{}))))))) -> Off(l, m, w):
  match c:
    case Tuple{a, Tuple{_, Tuple{b, Tuple{_, f}}}}:
      Tuple{a, Tuple{b, f}}

def second.on(-P: Data, -l: L.Link, -m: L.Link, -Q: Data, c: K.P2(P, K.P2(Gr.On(l, m), Q))) -> Gr.On(l, m):
  match c:
    case Tuple{_, Tuple{x, _}}:
      x

def died.off(-l: L.Link, -m: L.Link, -w: L.Who, c: K.P2({L.Link.main(m) == L.Link.main(l) : Bool}, K.P2(Gr.On(l, m), K.P2({I.s.dead(m, w) == True{} : Bool}, K.P2({I.s.runs(m, w) == False{} : Bool}, K.P2(Pp.Flags(l, m, L.Who.other(w)), Pp.Flags(l, m, L.Who.out{}))))))) -> Off(l, m, w):
  match c:
    case Tuple{a, Tuple{_, Tuple{_, Tuple{b, f}}}}:
      Tuple{a, Tuple{b, f}}

def died.dead(-l: L.Link, -m: L.Link, -w: L.Who, -Q: Data, c: K.P2({L.Link.main(m) == L.Link.main(l) : Bool}, K.P2(Gr.On(l, m), K.P2({I.s.dead(m, w) == True{} : Bool}, Q)))) -> {I.s.dead(m, w) == True{} : Bool}:
  match c:
    case Tuple{_, Tuple{_, Tuple{b, _}}}:
      b

# nothing is asked of a role that ended
def does.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: Rc.Reach, ~takes: Rc.Reach, d: Bool, +p: Bool, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: Bo.Names, +x: X, h: Ne.Held, +u: Ro.Talk, hd: {d == True{} : Bool}) ->
  Pl.Does(~X, ~read, ~drive, ~gives, ~takes, d, p, k, n, tp, r, main, due, ns, x, h, u):
  match d:
    case True{}:
      Unit{}
    case False{}:
      K.ff(Pl.Does(~X, ~read, ~drive, ~gives, ~takes, False{}, p, k, n, tp, r, main, due, ns, x, h, u), hd)

# a role that waits now
def does.ready(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: Rc.Reach, ~takes: Rc.Reach, d: Bool, p: Bool, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: Bo.Names, +x: X, +lent: List<&2, Ro.Spot>, +row: T.Bytes(), +u: Ro.Talk,
  hp: {p == False{} : Bool}, el: {lent == Ro.Talk.lent(u) : List<&2, Ro.Spot>}, g: Pl.Ready(~X, ~read, ~drive, ~gives, ~takes, n, tp, r, main, due, ns, x, u)) -> Pl.Does(~X, ~read, ~drive, ~gives, ~takes, d, p, k, n, tp, r, main, due, ns, x, Ne.Held{lent, row}, u):
  match d p:
    case True{} _:
      Unit{}
    case False{} False{}:
      Tuple{el, g}
    case False{} True{}:
      K.ft(Pl.Does(~X, ~read, ~drive, ~gives, ~takes, False{}, True{}, k, n, tp, r, main, due, ns, x, Ne.Held{lent, row}, u), hp)

# l is the link l0 after the take of w
def Was(-l0: L.Link, -l: L.Link, -h: Pp.Heap(), w: L.Who) -> Data:
  K.P2({L.Link.taken(l0, w) == l : L.Link}, K.P2({I.s.runs(l0, w) == True{} : Bool}, Gr.On(l0, l)))

def was.free(+l0: L.Link, +l: L.Link, +h: Pp.Heap(), -w: L.Who, was: Was(l0, l, h, w), fr: Pp.Free(l, h)) -> Pp.Free(l0, h):
  match was:
    case Tuple{_, Tuple{_, on}}:
      full.back(l0, h, l, h, on, Gb.self(T.Bytes(), h), fr)

# The message of a role
# ---------------------

def Kept.by(d: Ro.Due, -bs: T.Bytes(), +m: Ro.Tell) -> Data:
  {Ro.Due.is_kept(d, Nat.add(Ro.size(bs), Ro.Tell.size(m))) == True{} : Bool}

# the message is not longer than the due allows
def Keeps(d: Ro.Due, +m: Ro.Tell) -> Data:
  Kept.by(d, Ro.Tell.bytes(m), m)

def Now.on(-l: L.Link, -h: Pp.Heap(), x: Pp.Now) -> Data:
  match x:
    case Pp.Now{+m, k}:
      K.P2(Pp.Calm(l, m), Gb.On(T.Bytes(), h, k))

def now.parts.on(p: Ne.Parts<T.Bytes()>, +l: L.Link, -h: Pp.Heap(), w: L.Who, ns: List<&2, Ro.Note>, last: Ro.Last, q: Maybe<&2, L.Body>, c: @+l: L.Link -> @+w: L.Who -> @+ps: List<&2, L.Part> -> @+ns: List<&2, Ro.Note> -> @+last: Ro.Last -> @+q: Maybe<&2, L.Body> -> Pp.Calm(l, L.Link.told(l, w, ps, ns, last, q)),
  g: Gb.On(T.Bytes(), h, Gb.Parts.heap(T.Bytes(), p))) -> Now.on(l, h, Pp.now.parts(p, l, w, ns, last, q)):
  match p:
    case Ne.Parts{_, +ps}:
      Tuple{c(l)(w)(ps)(ns)(last)(q), g}

def now.asked.on(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, k: Ne.Asked<T.Bytes()>, +y: X, +l: L.Link, +h: Pp.Heap(), w: L.Who, +es: List<&2, Ro.Entry>, ns: List<&2, Ro.Note>, last: Ro.Last, c: @+l: L.Link -> @+w: L.Who -> @+ps: List<&2, L.Part> -> @+ns: List<&2, Ro.Note> -> @+last: Ro.Last -> @+q: Maybe<&2, L.Body> -> Pp.Calm(l, L.Link.told(l, w, ps, ns, last, q)),
  g: Gb.On(T.Bytes(), h, Gb.Asked.heap(T.Bytes(), k))) -> Now.on(l, h, Pp.now.asked(~X, ~read, k, y, l, w, es, ns, last)):
  match k:
    case Ne.Asked{+h1, +q}:
      now.parts.on(Ne.Parts.name(~T.Bytes(), ~X, ~read, ~Nil{}, es, y, Ne.Parts{h1, Nil{}}), l, h, w, ns, last, q, c, Gb.then(T.Bytes(), h, h1, Gb.Parts.heap(T.Bytes(), Ne.Parts.name(~T.Bytes(), ~X, ~read, ~Nil{}, es, y, Ne.Parts{h1, Nil{}})), g, Gb.parts(~T.Bytes(), ~X, ~read, ~Nil{}, es, y, Ne.Parts{h1, Nil{}})))

def now.on(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, m: Ro.Tell, +y: X, +l: L.Link, +h: Pp.Heap(), +w: L.Who, c: @+l: L.Link -> @+w: L.Who -> @+ps: List<&2, L.Part> -> @+ns: List<&2, Ro.Note> -> @+last: Ro.Last -> @+q: Maybe<&2, L.Body> -> Pp.Calm(l, L.Link.told(l, w, ps, ns, last, q))) -> Now.on(l, h, Pp.now(~X, ~read, m, y, l, h, w)):
  match m:
    case Ro.Tell{+es, +ns, +last}:
      now.asked.on(~X, ~read, Ne.Last.name(~T.Bytes(), ~X, ~read, ~Nil{}, last, y, h), y, l, h, w, es, ns, last, c, Gb.last(~T.Bytes(), ~X, ~read, ~Nil{}, last, y, h))

def now.calm(-l: L.Link, -h: Pp.Heap(), x: Pp.Now, o: Now.on(l, h, x)) -> Pp.Calm(l, Pp.Now.l(x)):
  match x o:
    case Pp.Now{_, _} Tuple{c, _}:
      c

def now.bodies(-l: L.Link, -h: Pp.Heap(), x: Pp.Now, o: Now.on(l, h, x)) -> Gb.On(T.Bytes(), h, Pp.Now.h(x)):
  match x o:
    case Pp.Now{_, _} Tuple{_, g}:
      g

def flags.runs(-l: L.Link, -m: L.Link, -v: L.Who, f: Pp.Flags(l, m, v)) -> {I.s.runs(m, v) == I.s.runs(l, v) : Bool}:
  match f:
    case Tuple{r, _}:
      r

def lent.eq(+m: Ro.Tell, -a: List<&2, Ro.Spot>, -b: List<&2, Ro.Spot>, -v: List<&2, Ro.Spot>, e: {a == b : List<&2, Ro.Spot>}, ev: {v == Ne.Entries.lend(Pp.entries(m), b) : List<&2, Ro.Spot>}) -> {Ne.Entries.lend(Pp.entries(m), a) == v : List<&2, Ro.Spot>}:
  Equal.trans(List<&2, Ro.Spot>, Ne.Entries.lend(Pp.entries(m), a), Ne.Entries.lend(Pp.entries(m), b), v, Equal.cong(List<&2, Ro.Spot>, List<&2, Ro.Spot>, z => Ne.Entries.lend(Pp.entries(m), z), a, b, e), Equal.sym(List<&2, Ro.Spot>, v, Ne.Entries.lend(Pp.entries(m), b), ev))

# another talk of a main that does not run
def facts.talk(-e: Pp.Env, +m: L.Link, -ta: Ro.Talk, -t: Ro.Talk, -v: Ro.Talk, hr: {I.s.runs(m, L.Who.one{}) == False{} : Bool}, h: Facts(e, m, ta, t)) -> Facts(e, m, v, t):
  match h:
    case Tuple{a, Tuple{b, Tuple{c, Tuple{d, Tuple{cv, _}}}}}:
      Tuple{a, Tuple{b, Tuple{c, Tuple{d, Tuple{cv, not.asked(I.s.runs(m, L.Who.one{}), v, t, hr)}}}}}

def told.facts.one(-e: Pp.Env, +l: L.Link, +m: L.Link, -ta: Ro.Talk, -t: Ro.Talk, -v: Ro.Talk, +c: Pp.Calm(l, m), hr: {I.s.runs(l, L.Who.one{}) == False{} : Bool}, q: Facts(e, l, ta, t)) -> Facts(e, m, v, t):
  facts.talk(e, m, ta, t, v, Equal.trans(Bool, I.s.runs(m, L.Who.one{}), I.s.runs(l, L.Who.one{}), False{}, flags.runs(l, m, L.Who.one{}, calm.one(l, m, c)), hr), facts(e, l, m, ta, t, c, q))

def told.facts.two(-e: Pp.Env, +l: L.Link, +m: L.Link, -ta: Ro.Talk, -t: Ro.Talk, +c: Pp.Calm(l, m), -hr: {I.s.runs(l, L.Who.two{}) == False{} : Bool}, q: Facts(e, l, ta, t)) -> Facts(e, m, ta, t):
  facts(e, l, m, ta, t, c, q)

# the pair after the message m of role one
def with.one(~A: Data, ~B: Data, x: Pp.Now, a: A, b: B, ha: Ne.Held, hb: Ne.Held, cs: List<&2, Ne.Choice>) -> Ne.Both<A, B>:
  match x:
    case Pp.Now{l, h}:
      Ne.Both{a, b, l, h, ha, hb, cs}

def parts.one(~A: Data, ~B: Data, p: Ne.Parts<T.Bytes()>, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +es: List<&2, Ro.Entry>, -ns: List<&2, Ro.Note>, -last: Ro.Last, -q: Maybe<&2, L.Body>) ->
  {Ne.Parts.told(~A, ~B, p, Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.one{}, es, ns, last, q) == with.one(~A, ~B, Pp.now.parts(p, l, L.Who.one{}, ns, last, q), a, b, Ne.Held.lend(ha, es), hb, cs) : Ne.Both<A, B>}:
  match p:
    case Ne.Parts{_, _}:
      {==}

def asked.one(~A: Data, ~B: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, k: Ne.Asked<T.Bytes()>, +y: X, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +es: List<&2, Ro.Entry>, -ns: List<&2, Ro.Note>, -last: Ro.Last) ->
  {Ne.Asked.told(~A, ~B, ~X, ~read, k, y, Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.one{}, es, ns, last) == with.one(~A, ~B, Pp.now.asked(~X, ~read, k, y, l, L.Who.one{}, es, ns, last), a, b, Ne.Held.lend(ha, es), hb, cs) : Ne.Both<A, B>}:
  match k:
    case Ne.Asked{+h1, +q}:
      parts.one(~A, ~B, Ne.Parts.name(~T.Bytes(), ~X, ~read, ~Nil{}, es, y, Ne.Parts{h1, Nil{}}), a, b, l, h, ha, hb, cs, es, ns, last, q)

def told.is.one(~A: Data, ~B: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, m: Ro.Tell, +y: X, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>) ->
  {Ne.Both.told(~A, ~B, ~X, ~read, m, y, Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.one{}) == with.one(~A, ~B, Pp.now(~X, ~read, m, y, l, h, L.Who.one{}), a, b, Ne.Held.lend(ha, Pp.entries(m)), hb, cs) : Ne.Both<A, B>}:
  match m:
    case Ro.Tell{+es, +ns, +last}:
      asked.one(~A, ~B, ~X, ~read, Ne.Last.name(~T.Bytes(), ~X, ~read, ~Nil{}, last, y, h), y, a, b, l, h, ha, hb, cs, es, ns, last)

def with.put.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, x: Pp.Now, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ec: {cs == cr : List<&2, Ne.Choice>}, +ta: Ro.Talk, +tb: Ro.Talk, g: Good(M, e, t, Pp.Now.l(x), Pp.Now.h(x), ta, tb), +q: Facts(e, Pp.Now.l(x), ta, t), sa: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, Pp.Now.l(x), k, n, tp, e, a, ha, ta), sb: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, Pp.Now.l(x), k, n, tp, e, b, hb, tb)) ->
  Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, with.one(~A, ~B, x, a, b, ha, hb, cs)):
  match x:
    case Pp.Now{+l, +h}:
      Tuple{ta, Tuple{tb, Tuple{g, Tuple{q, Tuple{ec, Tuple{sa, sb}}}}}}

# what a message leaves: the talk v after it, for which the role is right
def Left.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +tp: Maybe<&2, Nat>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +m: Ro.Tell, +y: A, +ta: Ro.Talk, +tb: Ro.Talk, x: Pp.Now) -> Type:
  Sigma<Ro.Talk, v => Pl.Ready(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, Lo.one(e, n), tp, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), y, v) & {Ro.Talk.lent(v) == Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(ta)) : List<&2, Ro.Spot>} & Good(M, e, t, Pp.Now.l(x), Pp.Now.h(x), v, tb)>

def Message.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +j: Nat, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +m: Ro.Tell, +y: A, +ta: Ro.Talk, +tb: Ro.Talk) -> Type:
  Pp.Free(Pp.Now.l(Pp.now(~A, ~read_a, m, y, l, h, L.Who.one{})), Pp.Now.h(Pp.now(~A, ~read_a, m, y, l, h, L.Who.one{}))) -> Keeps(Pp.Env.one(e), m) -> Ro.Tell.is_right(~A, ~read_a, m, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.ns(e), y, ta, v => Ro.Role.goes(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, j, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), y, v)) ->
    Sigma<Ro.Talk, v => Ro.Role.goes(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, j, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), y, v) & {Ro.Talk.lent(v) == Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(ta)) : List<&2, Ro.Spot>} &
      Right(M, e, t, Pp.Now.l(Pp.now(~A, ~read_a, m, y, l, h, L.Who.one{})), Pp.Now.h(Pp.now(~A, ~read_a, m, y, l, h, L.Who.one{})), v, tb)>

def left.good.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +j: Nat, +tp: Maybe<&2, Nat>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +m: Ro.Tell, +y: A, +ta: Ro.Talk, +tb: Ro.Talk, +x: Pp.Now, +hj: Pl.In(Lo.one(e, n), tp, j), +en: {full(Pp.Now.l(x), Pp.Now.h(x)) == False{} : Bool},
  z: Sigma<Ro.Talk, v => Ro.Role.goes(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, j, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), y, v) & {Ro.Talk.lent(v) == Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(ta)) : List<&2, Ro.Spot>} & Right(M, e, t, Pp.Now.l(x), Pp.Now.h(x), v, tb)>) -> Left.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, M, e, t, l, h, m, y, ta, tb, x):
  match z:
    case Tuple{+v, Tuple{g, Tuple{el, s}}}:
      Tuple{v, Tuple{Tuple{j, Tuple{hj, g}}, Tuple{el, (%Equal.sym(Bool, full(Pp.Now.l(x), Pp.Now.h(x)), False{}, en) : Unless(_, Right(M, e, t, Pp.Now.l(x), Pp.Now.h(x), v, tb)); s)}}}

def left.full.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +j: Nat, +tp: Maybe<&2, Nat>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +m: Ro.Tell, +y: A, +ta: Ro.Talk, +tb: Ro.Talk, +x: Pp.Now, +hj: Pl.In(Lo.one(e, n), tp, j), +en: {full(Pp.Now.l(x), Pp.Now.h(x)) == True{} : Bool},
  z: Pt.Next(v => Ro.Role.goes(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, j, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), y, v), Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(ta)))) -> Left.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, M, e, t, l, h, m, y, ta, tb, x):
  match z:
    case Tuple{+v, Tuple{g, el}}:
      Tuple{v, Tuple{Tuple{j, Tuple{hj, g}}, Tuple{el, (%Equal.sym(Bool, full(Pp.Now.l(x), Pp.Now.h(x)), True{}, en) : Unless(_, Right(M, e, t, Pp.Now.l(x), Pp.Now.h(x), v, tb)); Unit{})}}}

# the part of the message, for the link l after the take
def part.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +j: Nat, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l0: L.Link, +l: L.Link, +h: Pp.Heap(), +m: Ro.Tell, +y: A, +ta: Ro.Talk, +tb: Ro.Talk, was: Was(l0, l, h, L.Who.one{}), g: Right(M, e, t, l0, h, ta, tb)) -> Message.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, j, M, e, t, l, h, m, y, ta, tb):
  match was:
    case Tuple{el, Tuple{hr, _}}:
      %el : Message.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, j, M, e, t, _, h, m, y, ta, tb)
      fr => kp => z => r.told(~A, ~read_a, M, e, t, l0, h, ta, tb, L.Who.one{}, m, y, v => Ro.Role.goes(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, j, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), y, v), Unit{}, g, hr, fr, kp, z)

def left.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, b0: Bool, +n: Nat, +j: Nat, +tp: Maybe<&2, Nat>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +m: Ro.Tell, +y: A, +ta: Ro.Talk, +tb: Ro.Talk, +hj: Pl.In(Lo.one(e, n), tp, j), +on: Now.on(l, h, Pp.now(~A, ~read_a, m, y, l, h, L.Who.one{})), +en: {full(Pp.Now.l(Pp.now(~A, ~read_a, m, y, l, h, L.Who.one{})), Pp.Now.h(Pp.now(~A, ~read_a, m, y, l, h, L.Who.one{}))) == b0 : Bool},
  +l0: L.Link, +was: Was(l0, l, h, L.Who.one{}), g: Good(M, e, t, l0, h, ta, tb), +kp: Keeps(Pp.Env.one(e), m), z: Ro.Tell.is_right(~A, ~read_a, m, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.ns(e), y, ta, v => Ro.Role.goes(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, j, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), y, v))) ->
  Left.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, M, e, t, l, h, m, y, ta, tb, Pp.now(~A, ~read_a, m, y, l, h, L.Who.one{})):
  match b0:
    case True{}:
      left.full.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, j, tp, M, e, t, l, h, m, y, ta, tb, Pp.now(~A, ~read_a, m, y, l, h, L.Who.one{}), hj, en, Pt.message(~A, ~read_a, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.ns(e), m, y, ta, v => Ro.Role.goes(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, j, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), y, v), z))
    case False{}:
      +x = {Pp.now(~A, ~read_a, m, y, l, h, L.Who.one{}) : Pp.Now}
      +fr = {full.back(l, h, Pp.Now.l(x), Pp.Now.h(x), calm.on(l, Pp.Now.l(x), now.calm(l, h, x, on)), now.bodies(l, h, x, on), en) : Pp.Free(l, h)}
      left.good.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, j, tp, M, e, t, l, h, m, y, ta, tb, x, hj, en, part.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, j, M, e, t, l0, l, h, m, y, ta, tb, was, good.open(full(l0, h), Right(M, e, t, l0, h, ta, tb), was.free(l0, l, h, L.Who.one{}, was, fr), g))(en)(kp)(z))

def told.put.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +m: Ro.Tell, +a: A, +b: B, +lent: List<&2, Ro.Spot>, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ec: {cs == cr : List<&2, Ne.Choice>}, +ta: Ro.Talk, +tb: Ro.Talk, +x: Pp.Now, +c: Pp.Calm(l, Pp.Now.l(x)), +el: {lent == Ro.Talk.lent(ta) : List<&2, Ro.Spot>},
  +q: Facts(e, l, ta, t), +hr: {I.s.runs(l, L.Who.one{}) == False{} : Bool}, so: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, tp, e, b, hb, tb), ex: {x == Pp.now(~A, ~read_a, m, a, l, h, L.Who.one{}) : Pp.Now}, z: Left.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, M, e, t, l, h, m, a, ta, tb, x)) ->
  Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, Ne.Both.told(~A, ~B, ~A, ~read_a, m, a, Ne.Both{a, b, l, h, Ne.Held{lent, Nil{}}, hb, cs}, L.Who.one{})):
  match z:
    case Tuple{+v, Tuple{g, Tuple{ev, s}}}:
      +n1 = {Pp.Now.l(x) : L.Link}
      +hm = {Equal.trans(Bool, I.s.runs(n1, L.Who.one{}), I.s.runs(l, L.Who.one{}), False{}, flags.runs(l, n1, L.Who.one{}, calm.one(l, n1, c)), hr) : {I.s.runs(n1, L.Who.one{}) == False{} : Bool}}
      %Equal.sym(Ne.Both<A, B>, Ne.Both.told(~A, ~B, ~A, ~read_a, m, a, Ne.Both{a, b, l, h, Ne.Held{lent, Nil{}}, hb, cs}, L.Who.one{}), with.one(~A, ~B, Pp.now(~A, ~read_a, m, a, l, h, L.Who.one{}), a, b, Ne.Held{Ne.Entries.lend(Pp.entries(m), lent), Nil{}}, hb, cs),
        told.is.one(~A, ~B, ~A, ~read_a, m, a, a, b, l, h, Ne.Held{lent, Nil{}}, hb, cs)) : Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, _)
      %ex : Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, with.one(~A, ~B, _, a, b, Ne.Held{Ne.Entries.lend(Pp.entries(m), lent), Nil{}}, hb, cs))
      with.put.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, x, k, n, tp, cr, M, e, t, a, b, Ne.Held{Ne.Entries.lend(Pp.entries(m), lent), Nil{}}, hb, cs, ec, v, tb, s, told.facts.one(e, l, n1, ta, t, v, c, hr, q),
        does.ready(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, I.s.dead(n1, L.Who.one{}), I.s.runs(n1, L.Who.one{}), Lo.one(e, k), Lo.one(e, n), tp, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), a, Ne.Entries.lend(Pp.entries(m), lent), Nil{}, v, hm, lent.eq(m, lent, Ro.Talk.lent(ta), Ro.Talk.lent(v), el, ev), g), side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, n1, k, n, tp, e, b, hb, tb, calm.two(l, n1, c), so))

# LAW: the pair took in the message of role one
def told.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +k: Nat, +n: Nat, +j: Nat, +tp: Maybe<&2, Nat>, +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +m: Ro.Tell, +a: A, +b: B, +lent: List<&2, Ro.Spot>, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ec: {cs == cr : List<&2, Ne.Choice>}, +ta: Ro.Talk, +tb: Ro.Talk, +hj: Pl.In(Lo.one(e, n), tp, j), +el: {lent == Ro.Talk.lent(ta) : List<&2, Ro.Spot>},
  +l0: L.Link, +was: Was(l0, l, h, L.Who.one{}), g: Good(M, e, t, l0, h, ta, tb), +q: Facts(e, l, ta, t), +hr: {I.s.runs(l, L.Who.one{}) == False{} : Bool}, +kp: Keeps(Pp.Env.one(e), m), so: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, tp, e, b, hb, tb),
  z: Ro.Tell.is_right(~A, ~read_a, m, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.ns(e), a, ta, v => Ro.Role.goes(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, j, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), a, v))) ->
  Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, Ne.Both.told(~A, ~B, ~A, ~read_a, m, a, Ne.Both{a, b, l, h, Ne.Held{lent, Nil{}}, hb, cs}, L.Who.one{})):
  +x = {Pp.now(~A, ~read_a, m, a, l, h, L.Who.one{}) : Pp.Now}
  +on = {now.on(~A, ~read_a, m, a, l, h, L.Who.one{}, p.told.calm(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)) : Now.on(l, h, x)}
  told.put.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, l, h, m, a, b, lent, hb, cs, ec, ta, tb, x, now.calm(l, h, x, on), el, q, hr, so, {==}, left.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, full(Pp.Now.l(x), Pp.Now.h(x)), n, j, tp, M, e, t, l, h, m, a, ta, tb, hj, on, {==}, l0, was, g, kp, z))
# the pair after the message m of role two
def with.two(~A: Data, ~B: Data, x: Pp.Now, a: A, b: B, ha: Ne.Held, hb: Ne.Held, cs: List<&2, Ne.Choice>) -> Ne.Both<A, B>:
  match x:
    case Pp.Now{l, h}:
      Ne.Both{a, b, l, h, ha, hb, cs}

def parts.two(~A: Data, ~B: Data, p: Ne.Parts<T.Bytes()>, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +es: List<&2, Ro.Entry>, -ns: List<&2, Ro.Note>, -last: Ro.Last, -q: Maybe<&2, L.Body>) ->
  {Ne.Parts.told(~A, ~B, p, Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.two{}, es, ns, last, q) == with.two(~A, ~B, Pp.now.parts(p, l, L.Who.two{}, ns, last, q), a, b, ha, Ne.Held.lend(hb, es), cs) : Ne.Both<A, B>}:
  match p:
    case Ne.Parts{_, _}:
      {==}

def asked.two(~A: Data, ~B: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, k: Ne.Asked<T.Bytes()>, +y: X, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +es: List<&2, Ro.Entry>, -ns: List<&2, Ro.Note>, -last: Ro.Last) ->
  {Ne.Asked.told(~A, ~B, ~X, ~read, k, y, Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.two{}, es, ns, last) == with.two(~A, ~B, Pp.now.asked(~X, ~read, k, y, l, L.Who.two{}, es, ns, last), a, b, ha, Ne.Held.lend(hb, es), cs) : Ne.Both<A, B>}:
  match k:
    case Ne.Asked{+h1, +q}:
      parts.two(~A, ~B, Ne.Parts.name(~T.Bytes(), ~X, ~read, ~Nil{}, es, y, Ne.Parts{h1, Nil{}}), a, b, l, h, ha, hb, cs, es, ns, last, q)

def told.is.two(~A: Data, ~B: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, m: Ro.Tell, +y: X, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>) ->
  {Ne.Both.told(~A, ~B, ~X, ~read, m, y, Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.two{}) == with.two(~A, ~B, Pp.now(~X, ~read, m, y, l, h, L.Who.two{}), a, b, ha, Ne.Held.lend(hb, Pp.entries(m)), cs) : Ne.Both<A, B>}:
  match m:
    case Ro.Tell{+es, +ns, +last}:
      asked.two(~A, ~B, ~X, ~read, Ne.Last.name(~T.Bytes(), ~X, ~read, ~Nil{}, last, y, h), y, a, b, l, h, ha, hb, cs, es, ns, last)

def with.put.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, x: Pp.Now, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ec: {cs == cr : List<&2, Ne.Choice>}, +ta: Ro.Talk, +tb: Ro.Talk, g: Good(M, e, t, Pp.Now.l(x), Pp.Now.h(x), ta, tb), +q: Facts(e, Pp.Now.l(x), ta, t), sa: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, Pp.Now.l(x), k, n, tp, e, a, ha, ta), sb: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, Pp.Now.l(x), k, n, tp, e, b, hb, tb)) ->
  Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, with.two(~A, ~B, x, a, b, ha, hb, cs)):
  match x:
    case Pp.Now{+l, +h}:
      Tuple{ta, Tuple{tb, Tuple{g, Tuple{q, Tuple{ec, Tuple{sa, sb}}}}}}

# what a message leaves: the talk v after it, for which the role is right
def Left.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +tp: Maybe<&2, Nat>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +m: Ro.Tell, +y: B, +ta: Ro.Talk, +tb: Ro.Talk, x: Pp.Now) -> Type:
  Sigma<Ro.Talk, v => Pl.Ready(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, Lo.two(e, n), None{}, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), y, v) & {Ro.Talk.lent(v) == Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(tb)) : List<&2, Ro.Spot>} & Good(M, e, t, Pp.Now.l(x), Pp.Now.h(x), ta, v)>

def Message.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +j: Nat, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +m: Ro.Tell, +y: B, +ta: Ro.Talk, +tb: Ro.Talk) -> Type:
  Pp.Free(Pp.Now.l(Pp.now(~B, ~read_b, m, y, l, h, L.Who.two{})), Pp.Now.h(Pp.now(~B, ~read_b, m, y, l, h, L.Who.two{}))) -> Keeps(Pp.Env.two(e), m) -> Ro.Tell.is_right(~B, ~read_b, m, Pp.Env.r(e), False{}, Pp.Env.ns(e), y, tb, v => Ro.Role.goes(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, j, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), y, v)) ->
    Sigma<Ro.Talk, v => Ro.Role.goes(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, j, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), y, v) & {Ro.Talk.lent(v) == Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(tb)) : List<&2, Ro.Spot>} &
      Right(M, e, t, Pp.Now.l(Pp.now(~B, ~read_b, m, y, l, h, L.Who.two{})), Pp.Now.h(Pp.now(~B, ~read_b, m, y, l, h, L.Who.two{})), ta, v)>

def left.good.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +j: Nat, +tp: Maybe<&2, Nat>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +m: Ro.Tell, +y: B, +ta: Ro.Talk, +tb: Ro.Talk, +x: Pp.Now, +hj: Pl.In(Lo.two(e, n), None{}, j), +en: {full(Pp.Now.l(x), Pp.Now.h(x)) == False{} : Bool},
  z: Sigma<Ro.Talk, v => Ro.Role.goes(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, j, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), y, v) & {Ro.Talk.lent(v) == Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(tb)) : List<&2, Ro.Spot>} & Right(M, e, t, Pp.Now.l(x), Pp.Now.h(x), ta, v)>) -> Left.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, M, e, t, l, h, m, y, ta, tb, x):
  match z:
    case Tuple{+v, Tuple{g, Tuple{el, s}}}:
      Tuple{v, Tuple{Tuple{j, Tuple{hj, g}}, Tuple{el, (%Equal.sym(Bool, full(Pp.Now.l(x), Pp.Now.h(x)), False{}, en) : Unless(_, Right(M, e, t, Pp.Now.l(x), Pp.Now.h(x), ta, v)); s)}}}

def left.full.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +j: Nat, +tp: Maybe<&2, Nat>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +m: Ro.Tell, +y: B, +ta: Ro.Talk, +tb: Ro.Talk, +x: Pp.Now, +hj: Pl.In(Lo.two(e, n), None{}, j), +en: {full(Pp.Now.l(x), Pp.Now.h(x)) == True{} : Bool},
  z: Pt.Next(v => Ro.Role.goes(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, j, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), y, v), Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(tb)))) -> Left.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, M, e, t, l, h, m, y, ta, tb, x):
  match z:
    case Tuple{+v, Tuple{g, el}}:
      Tuple{v, Tuple{Tuple{j, Tuple{hj, g}}, Tuple{el, (%Equal.sym(Bool, full(Pp.Now.l(x), Pp.Now.h(x)), True{}, en) : Unless(_, Right(M, e, t, Pp.Now.l(x), Pp.Now.h(x), ta, v)); Unit{})}}}

# the part of the message, for the link l after the take
def part.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +j: Nat, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l0: L.Link, +l: L.Link, +h: Pp.Heap(), +m: Ro.Tell, +y: B, +ta: Ro.Talk, +tb: Ro.Talk, was: Was(l0, l, h, L.Who.two{}), g: Right(M, e, t, l0, h, ta, tb)) -> Message.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, j, M, e, t, l, h, m, y, ta, tb):
  match was:
    case Tuple{el, Tuple{hr, _}}:
      %el : Message.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, j, M, e, t, _, h, m, y, ta, tb)
      fr => kp => z => r.told(~B, ~read_b, M, e, t, l0, h, ta, tb, L.Who.two{}, m, y, v => Ro.Role.goes(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, j, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), y, v), Unit{}, g, hr, fr, kp, z)

def left.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, b0: Bool, +n: Nat, +j: Nat, +tp: Maybe<&2, Nat>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +m: Ro.Tell, +y: B, +ta: Ro.Talk, +tb: Ro.Talk, +hj: Pl.In(Lo.two(e, n), None{}, j), +on: Now.on(l, h, Pp.now(~B, ~read_b, m, y, l, h, L.Who.two{})), +en: {full(Pp.Now.l(Pp.now(~B, ~read_b, m, y, l, h, L.Who.two{})), Pp.Now.h(Pp.now(~B, ~read_b, m, y, l, h, L.Who.two{}))) == b0 : Bool},
  +l0: L.Link, +was: Was(l0, l, h, L.Who.two{}), g: Good(M, e, t, l0, h, ta, tb), +kp: Keeps(Pp.Env.two(e), m), z: Ro.Tell.is_right(~B, ~read_b, m, Pp.Env.r(e), False{}, Pp.Env.ns(e), y, tb, v => Ro.Role.goes(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, j, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), y, v))) ->
  Left.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, M, e, t, l, h, m, y, ta, tb, Pp.now(~B, ~read_b, m, y, l, h, L.Who.two{})):
  match b0:
    case True{}:
      left.full.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, j, tp, M, e, t, l, h, m, y, ta, tb, Pp.now(~B, ~read_b, m, y, l, h, L.Who.two{}), hj, en, Pt.message(~B, ~read_b, Pp.Env.r(e), False{}, Pp.Env.ns(e), m, y, tb, v => Ro.Role.goes(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, j, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), y, v), z))
    case False{}:
      +x = {Pp.now(~B, ~read_b, m, y, l, h, L.Who.two{}) : Pp.Now}
      +fr = {full.back(l, h, Pp.Now.l(x), Pp.Now.h(x), calm.on(l, Pp.Now.l(x), now.calm(l, h, x, on)), now.bodies(l, h, x, on), en) : Pp.Free(l, h)}
      left.good.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, j, tp, M, e, t, l, h, m, y, ta, tb, x, hj, en, part.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, j, M, e, t, l0, l, h, m, y, ta, tb, was, good.open(full(l0, h), Right(M, e, t, l0, h, ta, tb), was.free(l0, l, h, L.Who.two{}, was, fr), g))(en)(kp)(z))

def told.put.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +m: Ro.Tell, +a: A, +b: B, +lent: List<&2, Ro.Spot>, +ha: Ne.Held, +cs: List<&2, Ne.Choice>, +ec: {cs == cr : List<&2, Ne.Choice>}, +ta: Ro.Talk, +tb: Ro.Talk, +x: Pp.Now, +c: Pp.Calm(l, Pp.Now.l(x)), +el: {lent == Ro.Talk.lent(tb) : List<&2, Ro.Spot>},
  +q: Facts(e, l, ta, t), +hr: {I.s.runs(l, L.Who.two{}) == False{} : Bool}, so: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, tp, e, a, ha, ta), ex: {x == Pp.now(~B, ~read_b, m, b, l, h, L.Who.two{}) : Pp.Now}, z: Left.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, M, e, t, l, h, m, b, ta, tb, x)) ->
  Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, Ne.Both.told(~A, ~B, ~B, ~read_b, m, b, Ne.Both{a, b, l, h, ha, Ne.Held{lent, Nil{}}, cs}, L.Who.two{})):
  match z:
    case Tuple{+v, Tuple{g, Tuple{ev, s}}}:
      +n1 = {Pp.Now.l(x) : L.Link}
      +hm = {Equal.trans(Bool, I.s.runs(n1, L.Who.two{}), I.s.runs(l, L.Who.two{}), False{}, flags.runs(l, n1, L.Who.two{}, calm.two(l, n1, c)), hr) : {I.s.runs(n1, L.Who.two{}) == False{} : Bool}}
      %Equal.sym(Ne.Both<A, B>, Ne.Both.told(~A, ~B, ~B, ~read_b, m, b, Ne.Both{a, b, l, h, ha, Ne.Held{lent, Nil{}}, cs}, L.Who.two{}), with.two(~A, ~B, Pp.now(~B, ~read_b, m, b, l, h, L.Who.two{}), a, b, ha, Ne.Held{Ne.Entries.lend(Pp.entries(m), lent), Nil{}}, cs),
        told.is.two(~A, ~B, ~B, ~read_b, m, b, a, b, l, h, ha, Ne.Held{lent, Nil{}}, cs)) : Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, _)
      %ex : Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, with.two(~A, ~B, _, a, b, ha, Ne.Held{Ne.Entries.lend(Pp.entries(m), lent), Nil{}}, cs))
      with.put.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, x, k, n, tp, cr, M, e, t, a, b, ha, Ne.Held{Ne.Entries.lend(Pp.entries(m), lent), Nil{}}, cs, ec, ta, v, s, told.facts.two(e, l, n1, ta, t, c, hr, q),
        side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, n1, k, n, tp, e, a, ha, ta, calm.one(l, n1, c), so),
          does.ready(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, I.s.dead(n1, L.Who.two{}), I.s.runs(n1, L.Who.two{}), k, n, None{}, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), b, Ne.Entries.lend(Pp.entries(m), lent), Nil{}, v, hm, lent.eq(m, lent, Ro.Talk.lent(tb), Ro.Talk.lent(v), el, ev), g))

# LAW: the pair took in the message of role two
def told.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +k: Nat, +n: Nat, +j: Nat, +tp: Maybe<&2, Nat>, +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +m: Ro.Tell, +a: A, +b: B, +lent: List<&2, Ro.Spot>, +ha: Ne.Held, +cs: List<&2, Ne.Choice>, +ec: {cs == cr : List<&2, Ne.Choice>}, +ta: Ro.Talk, +tb: Ro.Talk, +hj: Pl.In(Lo.two(e, n), None{}, j), +el: {lent == Ro.Talk.lent(tb) : List<&2, Ro.Spot>},
  +l0: L.Link, +was: Was(l0, l, h, L.Who.two{}), g: Good(M, e, t, l0, h, ta, tb), +q: Facts(e, l, ta, t), +hr: {I.s.runs(l, L.Who.two{}) == False{} : Bool}, +kp: Keeps(Pp.Env.two(e), m), so: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, tp, e, a, ha, ta),
  z: Ro.Tell.is_right(~B, ~read_b, m, Pp.Env.r(e), False{}, Pp.Env.ns(e), b, tb, v => Ro.Role.goes(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, j, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), b, v))) ->
  Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, Ne.Both.told(~A, ~B, ~B, ~read_b, m, b, Ne.Both{a, b, l, h, ha, Ne.Held{lent, Nil{}}, cs}, L.Who.two{})):
  +x = {Pp.now(~B, ~read_b, m, b, l, h, L.Who.two{}) : Pp.Now}
  +on = {now.on(~B, ~read_b, m, b, l, h, L.Who.two{}, p.told.calm(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)) : Now.on(l, h, x)}
  told.put.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, l, h, m, a, b, lent, ha, cs, ec, ta, tb, x, now.calm(l, h, x, on), el, q, hr, so, {==}, left.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, full(Pp.Now.l(x), Pp.Now.h(x)), n, j, tp, M, e, t, l, h, m, b, ta, tb, hj, on, {==}, l0, was, g, kp, z))

# A role that ends
# ----------------

# what the pair does after
def More(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +k: Nat, +n: Nat, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B)) -> Type:
  @+tq: Maybe<&2, Nat> -> @+x: Ne.Both<A, B> -> Ev(tq)(Ne.Both.link(~A, ~B, x)) -> Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tq, cr, M, e, t, x) -> Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, next(x))

# What a take did
# ---------------

# y: the act, tp: the steps that role one had left, tq: those that it has now, m: the link after it
def Went.act(y: L.Acting, tp: Maybe<&2, Nat>, tq: Maybe<&2, Nat>, m: L.Link) -> Data:
  match y:
    case L.Acting{_, L.Act.take{L.Who.one{}}}:
      {down(tp) == tq : Maybe<&2, Nat>}
    case L.Acting{+l, L.Act.take{L.Who.two{}}}:
      K.P2({tp == tq : Maybe<&2, Nat>}, La.Did.act(L.Acting{l, L.Act.take{L.Who.two{}}}, m))
    case L.Acting{_, L.Act.take{L.Who.out{}}}:
      Empty
    case L.Acting{+l, L.Act.wake{+c}}:
      K.P2({tp == tq : Maybe<&2, Nat>}, La.Did.act(L.Acting{l, L.Act.wake{c}}, m))
    case L.Acting{+l, L.Act.idle{}}:
      K.P2({tp == tq : Maybe<&2, Nat>}, La.Did.act(L.Acting{l, L.Act.idle{}}, m))

def Went.take(tk: Ne.Take, l: L.Link, tp: Maybe<&2, Nat>, tq: Maybe<&2, Nat>, m: L.Link) -> Data:
  match tk:
    case Ne.Take{L.Who.one{}, _, _, True{}}:
      {tp == tq : Maybe<&2, Nat>}
    case Ne.Take{L.Who.two{}, _, _, True{}}:
      {tp == tq : Maybe<&2, Nat>}
    case Ne.Take{L.Who.one{}, _, _, False{}}:
      Went.act(L.Link.act(l, L.Who.one{}), tp, tq, m)
    case Ne.Take{L.Who.two{}, _, _, False{}}:
      Went.act(L.Link.act(l, L.Who.two{}), tp, tq, m)
    case Ne.Take{L.Who.out{}, _, _, _}:
      Went.act(L.Link.act(l, L.Who.out{}), tp, tq, m)

# tq is not more than tp
def Fewer(tp: Maybe<&2, Nat>, tq: Maybe<&2, Nat>) -> Data:
  match tp tq:
    case Some{+a} Some{+b}:
      Ps.Le(b, a)
    case None{} None{}:
      Unit
    case _ _:
      Empty

# all takes: exactly what one alone did, and only the count for more
def Went(ts: List<&2, Ne.Take>, l: L.Link, tp: Maybe<&2, Nat>, tq: Maybe<&2, Nat>, m: L.Link) -> Data:
  match ts:
    case Nil{}:
      K.P2({tp == tq : Maybe<&2, Nat>}, {l == m : L.Link})
    case Con{tk, Nil{}}:
      Went.take(tk, l, tp, tq, m)
    case Con{_, Con{_, _}}:
      Fewer(tp, tq)

def fewer.self(tp: Maybe<&2, Nat>) -> Fewer(tp, tp):
  match tp:
    case Some{+j}:
      K.le.refl(j)
    case None{}:
      Unit{}

def fewer.eq(+tp: Maybe<&2, Nat>, -tq: Maybe<&2, Nat>, e: {tp == tq : Maybe<&2, Nat>}) -> Fewer(tp, tq):
  %e : Fewer(tp, _)
  fewer.self(tp)

def fewer.then(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>, c: Maybe<&2, Nat>, h: Fewer(a, b), g: Fewer(b, c)) -> Fewer(a, c):
  match a b c h g:
    case Some{+x} Some{+y} Some{+z} +h1 +g1:
      K.le.trans(z, y, x, g1, h1)
    case None{} None{} None{} _ _:
      Unit{}
    case Some{+x} None{} +c1 no _:
      Empty.absurd(Fewer(Some{x}, c1), no)
    case None{} Some{_} +c1 no _:
      Empty.absurd(Fewer(None{}, c1), no)
    case Some{+x} Some{_} None{} _ no:
      Empty.absurd(Fewer(Some{x}, None{}), no)
    case None{} None{} Some{+z} _ no:
      Empty.absurd(Fewer(None{}, Some{z}), no)

def prev.le(j: Nat) -> Ps.Le(prev(j), j):
  match j:
    case 0n:
      {==}
    case 1n+(+m):
      one.more(m)

def fewer.down(tp: Maybe<&2, Nat>) -> Fewer(tp, down(tp)):
  match tp:
    case Some{+j}:
      prev.le(j)
    case None{}:
      Unit{}

def act.fewer(y: L.Acting, +tp: Maybe<&2, Nat>, -tq: Maybe<&2, Nat>, -m: L.Link, w: Went.act(y, tp, tq, m)) -> Fewer(tp, tq):
  match y w:
    case L.Acting{_, L.Act.take{L.Who.one{}}} e:
      %e : Fewer(tp, _)
      fewer.down(tp)
    case L.Acting{_, L.Act.take{L.Who.two{}}} Tuple{e, _}:
      fewer.eq(tp, tq, e)
    case L.Acting{_, L.Act.take{L.Who.out{}}} no:
      Empty.absurd(Fewer(tp, tq), no)
    case L.Acting{_, L.Act.wake{_}} Tuple{e, _}:
      fewer.eq(tp, tq, e)
    case L.Acting{_, L.Act.idle{}} Tuple{e, _}:
      fewer.eq(tp, tq, e)

def take.fewer(tk: Ne.Take, +l: L.Link, +tp: Maybe<&2, Nat>, -tq: Maybe<&2, Nat>, -m: L.Link, w: Went.take(tk, l, tp, tq, m)) -> Fewer(tp, tq):
  match tk:
    case Ne.Take{L.Who.one{}, _, _, True{}}:
      fewer.eq(tp, tq, w)
    case Ne.Take{L.Who.two{}, _, _, True{}}:
      fewer.eq(tp, tq, w)
    case Ne.Take{L.Who.one{}, _, _, False{}}:
      act.fewer(L.Link.act(l, L.Who.one{}), tp, tq, m, w)
    case Ne.Take{L.Who.two{}, _, _, False{}}:
      act.fewer(L.Link.act(l, L.Who.two{}), tp, tq, m, w)
    case Ne.Take{L.Who.out{}, _, _, _}:
      act.fewer(L.Link.act(l, L.Who.out{}), tp, tq, m, w)

def went.fewer(ts: List<&2, Ne.Take>, +l: L.Link, +tp: Maybe<&2, Nat>, -tq: Maybe<&2, Nat>, -m: L.Link, w: Went(ts, l, tp, tq, m)) -> Fewer(tp, tq):
  match ts w:
    case Nil{} Tuple{e, _}:
      fewer.eq(tp, tq, e)
    case Con{+tk, Nil{}} +v:
      take.fewer(tk, l, tp, tq, m, v)
    case Con{_, Con{_, _}} +v:
      v

def went.con(rest: List<&2, Ne.Take>, +tk: Ne.Take, +l: L.Link, +tp: Maybe<&2, Nat>, +tq: Maybe<&2, Nat>, +m: L.Link, +tr: Maybe<&2, Nat>, -k: L.Link, w: Went.take(tk, l, tp, tq, m), v: Went(rest, m, tq, tr, k)) -> Went(Con{tk, rest}, l, tp, tr, k):
  match rest v:
    case Nil{} Tuple{e, g}:
      %e : Went.take(tk, l, tp, _, k)
      %g : Went.take(tk, l, tp, tq, _)
      w
    case Con{+tj, +r} +v1:
      fewer.then(tp, tq, tr, take.fewer(tk, l, tp, tq, m, w), went.fewer(Con{tj, r}, m, tq, tr, k, v1))

# the message of role two is one of Two
def told.parts(~A: Data, ~B: Data, p: Ne.Parts<T.Bytes()>, -P: (L.Link -> Data), +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +last: Ro.Last, +q: Maybe<&2, L.Body>, pe: @+y: La.Two -> P(La.two.at(l, y))) ->
  P(Ne.Both.link(~A, ~B, Ne.Parts.told(~A, ~B, p, Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.two{}, es, ns, last, q))):
  match p:
    case Ne.Parts{_, +ps}:
      pe(La.Two.told{ps, ns, last, q})

def told.asked(~A: Data, ~B: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, k: Ne.Asked<T.Bytes()>, +y: X, -P: (L.Link -> Data), +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +last: Ro.Last, pe: @+y: La.Two -> P(La.two.at(l, y))) ->
  P(Ne.Both.link(~A, ~B, Ne.Asked.told(~A, ~B, ~X, ~read, k, y, Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.two{}, es, ns, last))):
  match k:
    case Ne.Asked{+h1, +q}:
      told.parts(~A, ~B, Ne.Parts.name(~T.Bytes(), ~X, ~read, ~Nil{}, es, y, Ne.Parts{h1, Nil{}}), P, a, b, l, h, ha, hb, cs, es, ns, last, q, pe)

def told.link(~A: Data, ~B: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, m: Ro.Tell, +y: X, -P: (L.Link -> Data), +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, pe: @+y: La.Two -> P(La.two.at(l, y))) ->
  P(Ne.Both.link(~A, ~B, Ne.Both.told(~A, ~B, ~X, ~read, m, y, Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.two{}))):
  match m:
    case Ro.Tell{+es, +ns, +last}:
      told.asked(~A, ~B, ~X, ~read, Ne.Last.name(~T.Bytes(), ~X, ~read, ~Nil{}, last, y, h), y, P, a, b, l, h, ha, hb, cs, es, ns, last, pe)

# what the step of a role makes of the link l, that is the one after the take
def By.one(-P: (L.Link -> Data), -l: L.Link) -> Type:
  @+m: L.Link -> P(m)

def By.two(-P: (L.Link -> Data), -l: L.Link) -> Type:
  @+y: La.Two -> P(La.two.at(l, y))

# what the end of main says is what the end of the pair says
def end.same(o: Oc.Outcome, r: Ro.Run, main: Bool, +dw: Bool, a: Ro.Talk, t: Ro.Talk, e: {W.asked(a) == W.asked(t) : List<&2, T.Bytes()>}, h: Ro.End.is_right(o, r, main, dw, a)) -> Ro.End.is_right(o, r, main, dw, t):
  match o r a t:
    case Oc.Outcome.halt{+qs, +out} Ro.Run{+q, +p, +i, +rs} Ro.Talk{_, _, _, _, _, _, _, +x} Ro.Talk{_, _, _, _, _, _, _, +y}:
      %e : {main == True{} : Bool} & {qs == Nil{} : List<&2, T.Bytes()>} & Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{Sn.Session.Trace.halt{_, out}} : Maybe<&2, Sn.Session.Trace>}>
      h
    case Oc.Outcome.yield{_} Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _}:
      h
    case Oc.Outcome.unsupported{} Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _}:
      h
    case Oc.Outcome.not_done{} Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _}:
      h
    case Oc.Outcome.out_of_memory{} Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _}:
      Unit{}
    case Oc.Outcome.out_of_stack{} Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _}:
      Unit{}
    case Oc.Outcome.refused{} Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _}:
      Unit{}
    case Oc.Outcome.no_result{} Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _}:
      Unit{}
    case Oc.Outcome.trap{} Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _}:
      Unit{}

def end.none(r: Ro.Run, -main: Bool, -dw: Bool, t: Ro.Talk) -> Ro.End.is_right(Oc.Outcome.no_result{}, r, main, dw, t):
  match r t:
    case Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _}:
      Unit{}

# the fuel was too small for the role, so for the pair
def end.short(o: Oc.Outcome, r: Ro.Run, -main: Bool, -b: Bool, -dw: Bool, -a: Ro.Talk, t: Ro.Talk, x: {Ne.Outcome.is_short(o) == True{} : Bool}, h: Ro.End.is_right(o, r, b, dw, a)) -> Ro.End.is_right(o, r, main, dw, t):
  match o r t:
    case Oc.Outcome.not_done{} Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _}:
      h
    case Oc.Outcome.halt{+qs, +out} +r0 +t0:
      K.ff(Ro.End.is_right(Oc.Outcome.halt{qs, out}, r0, main, dw, t0), x)
    case Oc.Outcome.yield{+qs} +r0 +t0:
      K.ff(Ro.End.is_right(Oc.Outcome.yield{qs}, r0, main, dw, t0), x)
    case Oc.Outcome.unsupported{} +r0 +t0:
      K.ff(Ro.End.is_right(Oc.Outcome.unsupported{}, r0, main, dw, t0), x)
    case Oc.Outcome.out_of_memory{} +r0 +t0:
      K.ff(Ro.End.is_right(Oc.Outcome.out_of_memory{}, r0, main, dw, t0), x)
    case Oc.Outcome.out_of_stack{} +r0 +t0:
      K.ff(Ro.End.is_right(Oc.Outcome.out_of_stack{}, r0, main, dw, t0), x)
    case Oc.Outcome.refused{} +r0 +t0:
      K.ff(Ro.End.is_right(Oc.Outcome.refused{}, r0, main, dw, t0), x)
    case Oc.Outcome.no_result{} +r0 +t0:
      K.ff(Ro.End.is_right(Oc.Outcome.no_result{}, r0, main, dw, t0), x)
    case Oc.Outcome.trap{} +r0 +t0:
      K.ff(Ro.End.is_right(Oc.Outcome.trap{}, r0, main, dw, t0), x)

# only main has this
def So.lead(b: Bool, P: Data) -> Data:
  match b:
    case True{}:
      P
    case False{}:
      Unit

def lead.open(b: Bool, -P: Data, e: {b == True{} : Bool}, h: So.lead(b, P)) -> P:
  match b:
    case True{}:
      h
    case False{}:
      K.ff(P, e)

def end.lead(o: Oc.Outcome, r: Ro.Run, +b: Bool, +main: Bool, +dw: Bool, +a: Ro.Talk, +t: Ro.Talk, +e: {b == True{} : Bool}, +em: {main == b : Bool}, q: So.lead(b, {W.asked(a) == W.asked(t) : List<&2, T.Bytes()>}), h: Ro.End.is_right(o, r, b, dw, a)) -> Ro.End.is_right(o, r, main, dw, t):
  %Equal.sym(Bool, main, b, em) : Ro.End.is_right(o, r, _, dw, t)
  end.same(o, r, b, dw, a, t, lead.open(b, {W.asked(a) == W.asked(t) : List<&2, T.Bytes()>}, e, q), h)

def or.left(a: Bool, -b: Bool, h: {a || b == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

# the pair ends with its main, or because the fuel is too small
def end.over(b: Bool, o: Oc.Outcome, r: Ro.Run, +main: Bool, +dw: Bool, +a: Ro.Talk, +t: Ro.Talk, em: {b == True{} : Bool} -> {main == b : Bool}, x: {b || Ne.Outcome.is_short(o) == True{} : Bool}, q: So.lead(b, {W.asked(a) == W.asked(t) : List<&2, T.Bytes()>}), h: Ro.End.is_right(o, r, b, dw, a)) -> Ro.End.is_right(o, r, main, dw, t):
  match b:
    case True{}:
      end.lead(o, r, True{}, main, dw, a, t, {==}, em({==}), q, h)
    case False{}:
      end.short(o, r, main, False{}, dw, a, t, x, h)

def and.true(a: Bool) -> {a && True{} == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def and.false(a: Bool) -> {a && False{} == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def main.is(-e: Pp.Env, -l: L.Link, -ta: Ro.Talk, -t: Ro.Talk, q: Facts(e, l, ta, t)) -> {L.Link.main(l) == Pp.Env.main(e) : Bool}:
  match q:
    case Tuple{x, _}:
      x

def died.on.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +l: L.Link) -> Gr.On(l, L.Link.died(l, L.Who.one{})):
  +m = {L.Link.died(l, L.Who.one{}) : L.Link}
  second.on({L.Link.main(m) == L.Link.main(l) : Bool}, l, m, K.P2({I.s.dead(m, L.Who.one{}) == True{} : Bool}, K.P2({I.s.runs(m, L.Who.one{}) == False{} : Bool}, K.P2(Pp.Flags(l, m, L.Who.two{}), Pp.Flags(l, m, L.Who.out{})))), p.died.calm(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)(l)(L.Who.one{})(Unit{}))

# the machine is lost
def dies.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +ta: Ro.Talk, +tb: Ro.Talk, +hl: {Pp.Env.main(e) == False{} : Bool}, g: Good(M, e, t, l, h, ta, tb)) -> Good(M, e, t, L.Link.died(l, L.Who.one{}), h, ta, tb):
  good(M, e, t, t, l, h, L.Link.died(l, L.Who.one{}), h, ta, tb, ta, tb, died.on.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l), Gb.self(T.Bytes(), h), _ => x => r.died(M, e, t, l, h, ta, tb, L.Who.one{}, Unit{}, hl, x), g)

# its step ended it
def fell.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l0: L.Link, +l: L.Link, +h: Pp.Heap(), +ta: Ro.Talk, +tb: Ro.Talk, +hl: {Pp.Env.main(e) == False{} : Bool}, was: Was(l0, l, h, L.Who.one{}), g: Good(M, e, t, l0, h, ta, tb)) -> Good(M, e, t, L.Link.died(l, L.Who.one{}), h, ta, tb):
  match was:
    case Tuple{el, Tuple{+hr, on}}:
      good(M, e, t, t, l0, h, L.Link.died(l, L.Who.one{}), h, ta, tb, ta, tb, Gr.then(l0, l, L.Link.died(l, L.Who.one{}), on, died.on.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l)), Gb.self(T.Bytes(), h),
        _ => x => (%el : Right(M, e, t, L.Link.died(_, L.Who.one{}), h, ta, tb); r.fell(M, e, t, l0, h, ta, tb, L.Who.one{}, Unit{}, hl, hr, x)), g)

# LAW: role one ended, and the pair lives on
def died.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ec: {cs == cr : List<&2, Ne.Choice>}, +ta: Ro.Talk, +tb: Ro.Talk, gd: Good(M, e, t, L.Link.died(l, L.Who.one{}), h, ta, tb), q: Facts(e, l, ta, t), so: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, tp, e, b, hb, tb)) ->
  Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, Ne.Both{a, b, L.Link.died(l, L.Who.one{}), h, ha, hb, cs}):
  +m = {L.Link.died(l, L.Who.one{}) : L.Link}
  +c = {p.died.calm(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)(l)(L.Who.one{})(Unit{}) :
    K.P2({L.Link.main(m) == L.Link.main(l) : Bool}, K.P2(Gr.On(l, m), K.P2({I.s.dead(m, L.Who.one{}) == True{} : Bool}, K.P2({I.s.runs(m, L.Who.one{}) == False{} : Bool}, K.P2(Pp.Flags(l, m, L.Who.two{}), Pp.Flags(l, m, L.Who.out{}))))))}
  +o = {died.off(l, m, L.Who.one{}, c) : Off(l, m, L.Who.one{})}
  +d = {died.dead(l, m, L.Who.one{}, K.P2({I.s.runs(m, L.Who.one{}) == False{} : Bool}, K.P2(Pp.Flags(l, m, L.Who.two{}), Pp.Flags(l, m, L.Who.out{}))), c) : {I.s.dead(m, L.Who.one{}) == True{} : Bool}}
  Tuple{ta, Tuple{tb, Tuple{gd,
    Tuple{facts.one(e, l, m, ta, t, o, q), Tuple{ec, Tuple{does.dead(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, I.s.dead(m, L.Who.one{}), I.s.runs(m, L.Who.one{}), Lo.one(e, k), Lo.one(e, n), tp, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), a, ha, ta, d), side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, m, k, n, tp, e, b, hb, tb, off.other(l, m, L.Who.one{}, o), so)}}}}}}
def died.on.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +l: L.Link) -> Gr.On(l, L.Link.died(l, L.Who.two{})):
  +m = {L.Link.died(l, L.Who.two{}) : L.Link}
  second.on({L.Link.main(m) == L.Link.main(l) : Bool}, l, m, K.P2({I.s.dead(m, L.Who.two{}) == True{} : Bool}, K.P2({I.s.runs(m, L.Who.two{}) == False{} : Bool}, K.P2(Pp.Flags(l, m, L.Who.one{}), Pp.Flags(l, m, L.Who.out{})))), p.died.calm(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)(l)(L.Who.two{})(Unit{}))

# the machine is lost
def dies.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +ta: Ro.Talk, +tb: Ro.Talk, +hl: {False{} == False{} : Bool}, g: Good(M, e, t, l, h, ta, tb)) -> Good(M, e, t, L.Link.died(l, L.Who.two{}), h, ta, tb):
  good(M, e, t, t, l, h, L.Link.died(l, L.Who.two{}), h, ta, tb, ta, tb, died.on.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l), Gb.self(T.Bytes(), h), _ => x => r.died(M, e, t, l, h, ta, tb, L.Who.two{}, Unit{}, hl, x), g)

# its step ended it
def fell.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l0: L.Link, +l: L.Link, +h: Pp.Heap(), +ta: Ro.Talk, +tb: Ro.Talk, +hl: {False{} == False{} : Bool}, was: Was(l0, l, h, L.Who.two{}), g: Good(M, e, t, l0, h, ta, tb)) -> Good(M, e, t, L.Link.died(l, L.Who.two{}), h, ta, tb):
  match was:
    case Tuple{el, Tuple{+hr, on}}:
      good(M, e, t, t, l0, h, L.Link.died(l, L.Who.two{}), h, ta, tb, ta, tb, Gr.then(l0, l, L.Link.died(l, L.Who.two{}), on, died.on.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l)), Gb.self(T.Bytes(), h),
        _ => x => (%el : Right(M, e, t, L.Link.died(_, L.Who.two{}), h, ta, tb); r.fell(M, e, t, l0, h, ta, tb, L.Who.two{}, Unit{}, hl, hr, x)), g)

# LAW: role two ended, and the pair lives on
def died.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ec: {cs == cr : List<&2, Ne.Choice>}, +ta: Ro.Talk, +tb: Ro.Talk, gd: Good(M, e, t, L.Link.died(l, L.Who.two{}), h, ta, tb), q: Facts(e, l, ta, t), so: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, tp, e, a, ha, ta)) ->
  Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, Ne.Both{a, b, L.Link.died(l, L.Who.two{}), h, ha, hb, cs}):
  +m = {L.Link.died(l, L.Who.two{}) : L.Link}
  +c = {p.died.calm(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)(l)(L.Who.two{})(Unit{}) :
    K.P2({L.Link.main(m) == L.Link.main(l) : Bool}, K.P2(Gr.On(l, m), K.P2({I.s.dead(m, L.Who.two{}) == True{} : Bool}, K.P2({I.s.runs(m, L.Who.two{}) == False{} : Bool}, K.P2(Pp.Flags(l, m, L.Who.one{}), Pp.Flags(l, m, L.Who.out{}))))))}
  +o = {died.off(l, m, L.Who.two{}, c) : Off(l, m, L.Who.two{})}
  +d = {died.dead(l, m, L.Who.two{}, K.P2({I.s.runs(m, L.Who.two{}) == False{} : Bool}, K.P2(Pp.Flags(l, m, L.Who.one{}), Pp.Flags(l, m, L.Who.out{}))), c) : {I.s.dead(m, L.Who.two{}) == True{} : Bool}}
  Tuple{ta, Tuple{tb, Tuple{gd,
    Tuple{facts.two(e, l, m, ta, t, o, q), Tuple{ec, Tuple{side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, m, k, n, tp, e, a, ha, ta, off.other(l, m, L.Who.two{}, o), so), does.dead(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, I.s.dead(m, L.Who.two{}), I.s.runs(m, L.Who.two{}), k, n, None{}, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), b, hb, tb, d)}}}}}}

def ends.if.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, over: Bool, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ec: {cs == cr : List<&2, Ne.Choice>}, +ta: Ro.Talk, +tb: Ro.Talk, +o: Oc.Outcome, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +eo: {Pp.Env.main(e) || Ne.Outcome.is_short(o) == over : Bool},
  ho: {Pp.Env.main(e) || Ne.Outcome.is_short(o) == True{} : Bool} -> Ro.End.is_right(o, Pp.Env.r(e), Pp.Env.main(e), Ro.Due.is_due(Pp.Env.all(e)), t), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, Ev, N, cr, M, e, t, next), +pe: Ev(tp)(L.Link.died(l, L.Who.one{})), gd: {Pp.Env.main(e) == False{} : Bool} -> Good(M, e, t, L.Link.died(l, L.Who.one{}), h, ta, tb), q: Facts(e, l, ta, t), so: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, tp, e, b, hb, tb)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.end.if(~A, ~B, over, Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.one{}, o, next)):
  match over:
    case True{}:
      ho(eo)
    case False{}:
      hn(tp)(Ne.Both{a, b, L.Link.died(l, L.Who.one{}), h, ha, hb, cs})(pe)(died.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, a, b, l, h, ha, hb, cs, ec, ta, tb, gd(or.left(Pp.Env.main(e), Ne.Outcome.is_short(o), eo)), q, so))

# LAW: role one ended with o
def ends.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ec: {cs == cr : List<&2, Ne.Choice>}, +ta: Ro.Talk, +tb: Ro.Talk, +o: Oc.Outcome, -next: Ne.Both<A, B> -> Ne.Pulses(A, B),
  ho: {Pp.Env.main(e) || Ne.Outcome.is_short(o) == True{} : Bool} -> Ro.End.is_right(o, Pp.Env.r(e), Pp.Env.main(e), Ro.Due.is_due(Pp.Env.all(e)), t), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, Ev, N, cr, M, e, t, next), +pe: Ev(tp)(L.Link.died(l, L.Who.one{})), gd: {Pp.Env.main(e) == False{} : Bool} -> Good(M, e, t, L.Link.died(l, L.Who.one{}), h, ta, tb), +q: Facts(e, l, ta, t), so: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, tp, e, b, hb, tb)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.end(~A, ~B, Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.one{}, o, next)):
  %Equal.sym(Bool, L.Link.main(l), Pp.Env.main(e), main.is(e, l, ta, t, q)) : Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.end.if(~A, ~B, (_ && True{}) || Ne.Outcome.is_short(o), Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.one{}, o, next))
  %Equal.sym(Bool, Pp.Env.main(e) && True{}, Pp.Env.main(e), and.true(Pp.Env.main(e))) : Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.end.if(~A, ~B, _ || Ne.Outcome.is_short(o), Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.one{}, o, next))
  ends.if.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, Pp.Env.main(e) || Ne.Outcome.is_short(o), k, n, tp, Ev, N, cr, M, e, t, a, b, l, h, ha, hb, cs, ec, ta, tb, o, next, {==}, ho, hn, pe, gd, q, so)

# The step of role one
# ---------------------

# m is l after the step
def Went.one(-l: L.Link, -m: L.Link) -> Data:
  K.P2({L.Link.main(m) == L.Link.main(l) : Bool}, K.P2(Gr.On(l, m), K.P2({I.s.runs(m, L.Who.one{}) == False{} : Bool}, K.P2({I.s.dead(m, L.Who.one{}) == I.s.dead(l, L.Who.one{}) : Bool}, K.P2(Pp.Flags(l, m, L.Who.two{}), Pp.Flags(l, m, L.Who.out{}))))))

def went.runs.one(-l: L.Link, -m: L.Link, c: Went.one(l, m)) -> {I.s.runs(m, L.Who.one{}) == False{} : Bool}:
  match c:
    case Tuple{_, Tuple{_, Tuple{x, _}}}:
      x

# the message is read back
def reply.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +k: Nat, +n: Nat, +j: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +bs: T.Bytes(), +l: L.Link, +h: Pp.Heap(), +lent: List<&2, Ro.Spot>, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ec: {cs == cr : List<&2, Ne.Choice>}, +ta: Ro.Talk, +tb: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +hj: Pl.In(Lo.one(e, n), tp, j), +el: {lent == Ro.Talk.lent(ta) : List<&2, Ro.Spot>},
  hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, Ev, N, cr, M, e, t, next), pe: By.one(Ev(tp), l), +l0: L.Link, +was: Was(l0, l, h, L.Who.one{}), g: Good(M, e, t, l0, h, ta, tb), +q: Facts(e, l, ta, t), +hr: {I.s.runs(l, L.Who.one{}) == False{} : Bool}, so: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, tp, e, b, hb, tb),
  z: Ro.Pulse.is_right(~A, ~read_a, Some{H.Pulse.reply{a, bs}}, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), ta, y => v => Ro.Role.goes(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, j, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), y, v))) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Tell.heard(~A, ~B, ~A, ~read_a, Rd.Tell.read(bs), a, Ne.Both{a, b, l, h, Ne.Held{lent, Nil{}}, hb, cs}, L.Who.one{}, next)):
  match z:
    case Tuple{+m, Tuple{+eb, Tuple{+kp, r}}}:
      %Equal.sym(Maybe<&2, Ro.Tell>, Rd.Tell.read(bs), Some{m}, (%Equal.sym(T.Bytes(), bs, Ro.Tell.bytes(m), eb) : {Rd.Tell.read(_) == Some{m} : Maybe<&2, Ro.Tell>}; Ms.tell.back(m))) :
        Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Tell.heard(~A, ~B, ~A, ~read_a, _, a, Ne.Both{a, b, l, h, Ne.Held{lent, Nil{}}, hb, cs}, L.Who.one{}, next))
      hn(tp)(Ne.Both.told(~A, ~B, ~A, ~read_a, m, a, Ne.Both{a, b, l, h, Ne.Held{lent, Nil{}}, hb, cs}, L.Who.one{}))(pe(Ne.Both.link(~A, ~B, Ne.Both.told(~A, ~B, ~A, ~read_a, m, a, Ne.Both{a, b, l, h, Ne.Held{lent, Nil{}}, hb, cs}, L.Who.one{}))))(told.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, j, tp, cr, M, e, t, l, h, m, a, b, lent, hb, cs, ec, ta, tb, hj, el, l0, was, g, q, hr, (%eb : Kept.by(Pp.Env.one(e), _, m); kp), so, r))

# LAW: the pulse of role one is taken in
def pulse.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, p: Maybe<&2, H.Pulse<A>>, +k: Nat, +n: Nat, +j: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +b: B, +l: L.Link, +h: Pp.Heap(), +lent: List<&2, Ro.Spot>, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ec: {cs == cr : List<&2, Ne.Choice>}, +ta: Ro.Talk, +tb: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +hj: Pl.In(Lo.one(e, n), tp, j), +el: {lent == Ro.Talk.lent(ta) : List<&2, Ro.Spot>},
  +qa: So.lead(Pp.Env.main(e), {W.asked(ta) == W.asked(t) : List<&2, T.Bytes()>}), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, Ev, N, cr, M, e, t, next), pe: By.one(Ev(tp), l), +l0: L.Link, +was: Was(l0, l, h, L.Who.one{}), g: Good(M, e, t, l0, h, ta, tb), +q: Facts(e, l, ta, t), +hr: {I.s.runs(l, L.Who.one{}) == False{} : Bool}, so: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, tp, e, b, hb, tb),
  z: Ro.Pulse.is_right(~A, ~read_a, p, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), ta, y => v => Ro.Role.goes(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, j, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), y, v))) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.taken(~A, ~B, ~A, ~read_a, p, y => Ne.Both{y, b, l, h, Ne.Held{lent, Nil{}}, hb, cs}, L.Who.one{}, next)):
  match p:
    case None{}:
      Empty.absurd(Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, None{}), z)
    case Some{H.Pulse.end{+a, +o}}:
      ends.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, Ev, N, cr, M, e, t, a, b, l, h, Ne.Held{lent, Nil{}}, hb, cs, ec, ta, tb, o, next, x => (%Equal.sym(Bool, Ro.Due.is_due(Pp.Env.all(e)), Ro.Due.is_due(Pp.Env.one(e)), due.role(Pp.Env.all(e), Pp.Env.one(e), Ps.Dues.cap(Pp.Env.d(e)), covers.one(Pp.Env.d(e), facts.covers(e, l, ta, t, q)))) : Ro.End.is_right(o, Pp.Env.r(e), Pp.Env.main(e), _, t);
        end.over(Pp.Env.main(e), o, Pp.Env.r(e), Pp.Env.main(e), Ro.Due.is_due(Pp.Env.one(e)), ta, t, _ => {==}, x, qa, z)), hn, pe(L.Link.died(l, L.Who.one{})), hl => fell.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, M, e, t, l0, l, h, ta, tb, hl, was, g), q, so)
    case Some{H.Pulse.reply{+a, +bs}}:
      reply.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, j, tp, Ev, N, cr, M, e, t, a, b, bs, l, h, lent, hb, cs, ec, ta, tb, next, hj, el, hn, pe, l0, was, g, q, hr, so, z)
def ends.if.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, over: Bool, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ec: {cs == cr : List<&2, Ne.Choice>}, +ta: Ro.Talk, +tb: Ro.Talk, +o: Oc.Outcome, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +eo: {False{} || Ne.Outcome.is_short(o) == over : Bool},
  ho: {False{} || Ne.Outcome.is_short(o) == True{} : Bool} -> Ro.End.is_right(o, Pp.Env.r(e), Pp.Env.main(e), Ro.Due.is_due(Pp.Env.all(e)), t), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, Ev, N, cr, M, e, t, next), +pe: Ev(tp)(L.Link.died(l, L.Who.two{})), gd: {False{} == False{} : Bool} -> Good(M, e, t, L.Link.died(l, L.Who.two{}), h, ta, tb), q: Facts(e, l, ta, t), so: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, tp, e, a, ha, ta)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.end.if(~A, ~B, over, Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.two{}, o, next)):
  match over:
    case True{}:
      ho(eo)
    case False{}:
      hn(tp)(Ne.Both{a, b, L.Link.died(l, L.Who.two{}), h, ha, hb, cs})(pe)(died.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, a, b, l, h, ha, hb, cs, ec, ta, tb, gd(or.left(False{}, Ne.Outcome.is_short(o), eo)), q, so))

# LAW: role two ended with o
def ends.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ec: {cs == cr : List<&2, Ne.Choice>}, +ta: Ro.Talk, +tb: Ro.Talk, +o: Oc.Outcome, -next: Ne.Both<A, B> -> Ne.Pulses(A, B),
  ho: {False{} || Ne.Outcome.is_short(o) == True{} : Bool} -> Ro.End.is_right(o, Pp.Env.r(e), Pp.Env.main(e), Ro.Due.is_due(Pp.Env.all(e)), t), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, Ev, N, cr, M, e, t, next), +pe: Ev(tp)(L.Link.died(l, L.Who.two{})), gd: {False{} == False{} : Bool} -> Good(M, e, t, L.Link.died(l, L.Who.two{}), h, ta, tb), +q: Facts(e, l, ta, t), so: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, tp, e, a, ha, ta)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.end(~A, ~B, Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.two{}, o, next)):
  %Equal.sym(Bool, L.Link.main(l), Pp.Env.main(e), main.is(e, l, ta, t, q)) : Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.end.if(~A, ~B, (_ && False{}) || Ne.Outcome.is_short(o), Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.two{}, o, next))
  %Equal.sym(Bool, Pp.Env.main(e) && False{}, False{}, and.false(Pp.Env.main(e))) : Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.end.if(~A, ~B, _ || Ne.Outcome.is_short(o), Ne.Both{a, b, l, h, ha, hb, cs}, L.Who.two{}, o, next))
  ends.if.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, False{} || Ne.Outcome.is_short(o), k, n, tp, Ev, N, cr, M, e, t, a, b, l, h, ha, hb, cs, ec, ta, tb, o, next, {==}, ho, hn, pe, gd, q, so)

# The step of role two
# ---------------------

# m is l after the step
def Went.two(-l: L.Link, -m: L.Link) -> Data:
  K.P2({L.Link.main(m) == L.Link.main(l) : Bool}, K.P2(Gr.On(l, m), K.P2({I.s.runs(m, L.Who.two{}) == False{} : Bool}, K.P2({I.s.dead(m, L.Who.two{}) == I.s.dead(l, L.Who.two{}) : Bool}, K.P2(Pp.Flags(l, m, L.Who.one{}), Pp.Flags(l, m, L.Who.out{}))))))

def went.runs.two(-l: L.Link, -m: L.Link, c: Went.two(l, m)) -> {I.s.runs(m, L.Who.two{}) == False{} : Bool}:
  match c:
    case Tuple{_, Tuple{_, Tuple{x, _}}}:
      x

# the message is read back
def reply.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +k: Nat, +n: Nat, +j: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +bs: T.Bytes(), +l: L.Link, +h: Pp.Heap(), +lent: List<&2, Ro.Spot>, +ha: Ne.Held, +cs: List<&2, Ne.Choice>, +ec: {cs == cr : List<&2, Ne.Choice>}, +ta: Ro.Talk, +tb: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +hj: Pl.In(Lo.two(e, n), None{}, j), +el: {lent == Ro.Talk.lent(tb) : List<&2, Ro.Spot>},
  hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, Ev, N, cr, M, e, t, next), pe: By.two(Ev(tp), l), +l0: L.Link, +was: Was(l0, l, h, L.Who.two{}), g: Good(M, e, t, l0, h, ta, tb), +q: Facts(e, l, ta, t), +hr: {I.s.runs(l, L.Who.two{}) == False{} : Bool}, so: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, tp, e, a, ha, ta),
  z: Ro.Pulse.is_right(~B, ~read_b, Some{H.Pulse.reply{b, bs}}, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), tb, y => v => Ro.Role.goes(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, j, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), y, v))) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Tell.heard(~A, ~B, ~B, ~read_b, Rd.Tell.read(bs), b, Ne.Both{a, b, l, h, ha, Ne.Held{lent, Nil{}}, cs}, L.Who.two{}, next)):
  match z:
    case Tuple{+m, Tuple{+eb, Tuple{+kp, r}}}:
      %Equal.sym(Maybe<&2, Ro.Tell>, Rd.Tell.read(bs), Some{m}, (%Equal.sym(T.Bytes(), bs, Ro.Tell.bytes(m), eb) : {Rd.Tell.read(_) == Some{m} : Maybe<&2, Ro.Tell>}; Ms.tell.back(m))) :
        Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Tell.heard(~A, ~B, ~B, ~read_b, _, b, Ne.Both{a, b, l, h, ha, Ne.Held{lent, Nil{}}, cs}, L.Who.two{}, next))
      hn(tp)(Ne.Both.told(~A, ~B, ~B, ~read_b, m, b, Ne.Both{a, b, l, h, ha, Ne.Held{lent, Nil{}}, cs}, L.Who.two{}))(told.link(~A, ~B, ~B, ~read_b, m, b, Ev(tp), a, b, l, h, ha, Ne.Held{lent, Nil{}}, cs, pe))(told.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, j, tp, cr, M, e, t, l, h, m, a, b, lent, ha, cs, ec, ta, tb, hj, el, l0, was, g, q, hr, (%eb : Kept.by(Pp.Env.two(e), _, m); kp), so, r))

# LAW: the pulse of role two is taken in
def pulse.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, p: Maybe<&2, H.Pulse<B>>, +k: Nat, +n: Nat, +j: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +a: A, +l: L.Link, +h: Pp.Heap(), +lent: List<&2, Ro.Spot>, +ha: Ne.Held, +cs: List<&2, Ne.Choice>, +ec: {cs == cr : List<&2, Ne.Choice>}, +ta: Ro.Talk, +tb: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +hj: Pl.In(Lo.two(e, n), None{}, j), +el: {lent == Ro.Talk.lent(tb) : List<&2, Ro.Spot>},
  +qa: So.lead(False{}, {W.asked(tb) == W.asked(t) : List<&2, T.Bytes()>}), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, Ev, N, cr, M, e, t, next), pe: By.two(Ev(tp), l), +l0: L.Link, +was: Was(l0, l, h, L.Who.two{}), g: Good(M, e, t, l0, h, ta, tb), +q: Facts(e, l, ta, t), +hr: {I.s.runs(l, L.Who.two{}) == False{} : Bool}, so: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, k, n, tp, e, a, ha, ta),
  z: Ro.Pulse.is_right(~B, ~read_b, p, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), tb, y => v => Ro.Role.goes(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, j, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), y, v))) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.taken(~A, ~B, ~B, ~read_b, p, y => Ne.Both{a, y, l, h, ha, Ne.Held{lent, Nil{}}, cs}, L.Who.two{}, next)):
  match p:
    case None{}:
      Empty.absurd(Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, None{}), z)
    case Some{H.Pulse.end{+b, +o}}:
      ends.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, Ev, N, cr, M, e, t, a, b, l, h, ha, Ne.Held{lent, Nil{}}, cs, ec, ta, tb, o, next, x => (%Equal.sym(Bool, Ro.Due.is_due(Pp.Env.all(e)), Ro.Due.is_due(Pp.Env.two(e)), due.role(Pp.Env.all(e), Pp.Env.two(e), Ps.Dues.cap(Pp.Env.d(e)), covers.two(Pp.Env.d(e), facts.covers(e, l, ta, t, q)))) : Ro.End.is_right(o, Pp.Env.r(e), Pp.Env.main(e), _, t);
        end.over(False{}, o, Pp.Env.r(e), Pp.Env.main(e), Ro.Due.is_due(Pp.Env.two(e)), tb, t, y => K.ff({Pp.Env.main(e) == False{} : Bool}, y), x, qa, z)), hn, pe(La.Two.died{}), hl => fell.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, M, e, t, l0, l, h, ta, tb, hl, was, g), q, so)
    case Some{H.Pulse.reply{+b, +bs}}:
      reply.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, j, tp, Ev, N, cr, M, e, t, a, b, bs, l, h, lent, ha, cs, ec, ta, tb, next, hj, el, hn, pe, l0, was, g, q, hr, so, z)

def one.asked(b: Bool, -r: Bool, -ta: Ro.Talk, -t: Ro.Talk, hr: {r == True{} : Bool}, h: Asked(r, ta, t)) -> So.lead(b, {W.asked(ta) == W.asked(t) : List<&2, T.Bytes()>}):
  match b:
    case True{}:
      %hr : Asked(_, ta, t)
      h
    case False{}:
      Unit{}

def facts.asked(-e: Pp.Env, -l: L.Link, -ta: Ro.Talk, -t: Ro.Talk, q: Facts(e, l, ta, t)) -> Asked(I.s.runs(l, L.Who.one{}), ta, t):
  match q:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, x}}}}}:
      x

def facts.alive.one(-e: Pp.Env, -l: L.Link, -ta: Ro.Talk, -t: Ro.Talk, q: Facts(e, l, ta, t)) -> Alive(l, L.Who.one{}):
  match q:
    case Tuple{_, Tuple{x, _}}:
      x

def facts.alive.two(-e: Pp.Env, -l: L.Link, -ta: Ro.Talk, -t: Ro.Talk, q: Facts(e, l, ta, t)) -> Alive(l, L.Who.two{}):
  match q:
    case Tuple{_, Tuple{_, Tuple{x, _}}}:
      x

def facts.out(-e: Pp.Env, -l: L.Link, -ta: Ro.Talk, -t: Ro.Talk, q: Facts(e, l, ta, t)) -> {I.s.runs(l, L.Who.out{}) == False{} : Bool}:
  match q:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}:
      x

def step.at.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +lent: List<&2, Ro.Spot>, +row: T.Bytes(), +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ec: {cs == cr : List<&2, Ne.Choice>}, +f: Nat, +n0: Nat, +hf: Ps.Met(Pp.Env.all(e), f, n0), +live: H.Live, +mapped: Bool, +ta: Ro.Talk, +tb: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +el: {lent == Ro.Talk.lent(ta) : List<&2, Ro.Spot>}, +hp: {I.s.runs(l, L.Who.one{}) == True{} : Bool},
  hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, Ev, N, cr, M, e, t, next), pe: By.one(Ev(down(tp)), L.Link.taken(l, L.Who.one{})), +q: Facts(e, l, ta, t), +c: Went.one(l, L.Link.taken(l, L.Who.one{})), so: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, 1n+n, n, tp, e, b, hb, tb), g: Good(M, e, t, l, h, ta, tb),
  z: Sigma<Nat, j => Pl.In(Lo.one(e, n), down(tp), j) & Ro.Pulse.is_right(~A, ~read_a, drive_a(Ne.Live.of(live, Ro.Lent.by(gives_a, lent)))(Ne.Mapped.of(takes_a, mapped))(f)(a)(row), Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), ta,
    y => v => Ro.Role.goes(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, j, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), y, v))>) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.taken(~A, ~B, ~A, ~read_a, drive_a(Ne.Live.of(live, Ro.Lent.by(gives_a, lent)))(Ne.Mapped.of(takes_a, mapped))(f)(a)(row), y => Ne.Both{y, b, L.Link.taken(l, L.Who.one{}), h, Ne.Held{lent, Nil{}}, hb, cs}, L.Who.one{}, next)):
  match z:
    case Tuple{+j, Tuple{+hj, r}}:
      +m = {L.Link.taken(l, L.Who.one{}) : L.Link}
      +o = {taken.off(l, m, L.Who.one{}, {I.s.dead(m, L.Who.one{}) == I.s.dead(l, L.Who.one{}) : Bool}, c) : Off(l, m, L.Who.one{})}
      pulse.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, drive_a(Ne.Live.of(live, Ro.Lent.by(gives_a, lent)))(Ne.Mapped.of(takes_a, mapped))(f)(a)(row), 1n+n, n, j, down(tp), Ev, N, cr, M, e, t, b, m, h, lent, hb, cs, ec, ta, tb, next, hj, el, one.asked(Pp.Env.main(e), I.s.runs(l, L.Who.one{}), ta, t, hp, facts.asked(e, l, ta, t, q)), hn, pe, l, Tuple{{==}, Tuple{hp, second.on({L.Link.main(m) == L.Link.main(l) : Bool}, l, m, K.P2({I.s.runs(m, L.Who.one{}) == False{} : Bool}, K.P2({I.s.dead(m, L.Who.one{}) == I.s.dead(l, L.Who.one{}) : Bool}, K.P2(Pp.Flags(l, m, L.Who.two{}), Pp.Flags(l, m, L.Who.out{})))), c)}}, g, facts.one(e, l, m, ta, t, o, q), went.runs.one(l, m, c),
        side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, m, 1n+n, n, tp, e, b, hb, tb, off.other(l, m, L.Who.one{}, o), so), r)

def split.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +lent: List<&2, Ro.Spot>, +row: T.Bytes(), +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ec: {cs == cr : List<&2, Ne.Choice>}, +f: Nat, +n0: Nat, +hf: Ps.Met(Pp.Env.all(e), f, n0), +live: H.Live, +mapped: Bool, +ta: Ro.Talk, +tb: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +hp: {I.s.runs(l, L.Who.one{}) == True{} : Bool},
  hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, Ev, N, cr, M, e, t, next), pe: By.one(Ev(down(tp)), L.Link.taken(l, L.Who.one{})), g: Good(M, e, t, l, h, ta, tb), +q: Facts(e, l, ta, t), so: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, 1n+n, n, tp, e, b, hb, tb), s: {lent == Ro.Talk.lent(ta) : List<&2, Ro.Spot>} & Pl.Busy(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, Lo.one(e, 1n+n), tp, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), a, row, ta)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.taken(~A, ~B, ~A, ~read_a, drive_a(Ne.Live.of(live, Ro.Lent.by(gives_a, lent)))(Ne.Mapped.of(takes_a, mapped))(f)(a)(row), y => Ne.Both{y, b, L.Link.taken(l, L.Who.one{}), h, Ne.Held{lent, Nil{}}, hb, cs}, L.Who.one{}, next)):
  match s:
    case Tuple{+el, bz}:
      step.at.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, Ev, N, cr, M, e, t, a, b, l, h, lent, row, hb, cs, ec, f, n0, hf, live, mapped, ta, tb, next, el, hp, hn, pe, q, p.taken.calm(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)(l)(L.Who.one{})(Unit{}), so,
        g,
        busy.step(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, Lo.one(e, 1n+n), Lo.one(e, n), low.down(Pp.Env.main(e), Pp.Env.one(e), n), tp, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), a, low.zero(Pp.Env.main(e), Pp.Env.one(e), n), row, ta, f, live, mapped, lent, el, Pp.Env.all(e), Ps.Dues.cap(Pp.Env.d(e)), n0, covers.one(Pp.Env.d(e), facts.covers(e, l, ta, t, q)), hf, bz))
def step.at.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +b: B, +a: A, +l: L.Link, +h: Pp.Heap(), +lent: List<&2, Ro.Spot>, +row: T.Bytes(), +ha: Ne.Held, +cs: List<&2, Ne.Choice>, +ec: {cs == cr : List<&2, Ne.Choice>}, +f: Nat, +n0: Nat, +hf: Ps.Met(Pp.Env.all(e), f, n0), +live: H.Live, +mapped: Bool, +ta: Ro.Talk, +tb: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +el: {lent == Ro.Talk.lent(tb) : List<&2, Ro.Spot>}, +hp: {I.s.runs(l, L.Who.two{}) == True{} : Bool},
  hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, Ev, N, cr, M, e, t, next), pe: By.two(Ev(tp), L.Link.taken(l, L.Who.two{})), +q: Facts(e, l, ta, t), +c: Went.two(l, L.Link.taken(l, L.Who.two{})), so: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, 1n+n, n, tp, e, a, ha, ta), g: Good(M, e, t, l, h, ta, tb),
  z: Sigma<Nat, j => Pl.In(Lo.two(e, n), None{}, j) & Ro.Pulse.is_right(~B, ~read_b, drive_b(Ne.Live.of(live, Ro.Lent.by(gives_b, lent)))(Ne.Mapped.of(takes_b, mapped))(f)(b)(row), Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), tb,
    y => v => Ro.Role.goes(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, j, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), y, v))>) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.taken(~A, ~B, ~B, ~read_b, drive_b(Ne.Live.of(live, Ro.Lent.by(gives_b, lent)))(Ne.Mapped.of(takes_b, mapped))(f)(b)(row), y => Ne.Both{a, y, L.Link.taken(l, L.Who.two{}), h, ha, Ne.Held{lent, Nil{}}, cs}, L.Who.two{}, next)):
  match z:
    case Tuple{+j, Tuple{+hj, r}}:
      +m = {L.Link.taken(l, L.Who.two{}) : L.Link}
      +o = {taken.off(l, m, L.Who.two{}, {I.s.dead(m, L.Who.two{}) == I.s.dead(l, L.Who.two{}) : Bool}, c) : Off(l, m, L.Who.two{})}
      pulse.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, drive_b(Ne.Live.of(live, Ro.Lent.by(gives_b, lent)))(Ne.Mapped.of(takes_b, mapped))(f)(b)(row), 1n+n, n, j, tp, Ev, N, cr, M, e, t, a, m, h, lent, ha, cs, ec, ta, tb, next, hj, el, Unit{}, hn, pe, l, Tuple{{==}, Tuple{hp, second.on({L.Link.main(m) == L.Link.main(l) : Bool}, l, m, K.P2({I.s.runs(m, L.Who.two{}) == False{} : Bool}, K.P2({I.s.dead(m, L.Who.two{}) == I.s.dead(l, L.Who.two{}) : Bool}, K.P2(Pp.Flags(l, m, L.Who.one{}), Pp.Flags(l, m, L.Who.out{})))), c)}}, g, facts.two(e, l, m, ta, t, o, q), went.runs.two(l, m, c),
        side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, m, 1n+n, n, tp, e, a, ha, ta, off.other(l, m, L.Who.two{}, o), so), r)

def split.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +b: B, +a: A, +l: L.Link, +h: Pp.Heap(), +lent: List<&2, Ro.Spot>, +row: T.Bytes(), +ha: Ne.Held, +cs: List<&2, Ne.Choice>, +ec: {cs == cr : List<&2, Ne.Choice>}, +f: Nat, +n0: Nat, +hf: Ps.Met(Pp.Env.all(e), f, n0), +live: H.Live, +mapped: Bool, +ta: Ro.Talk, +tb: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +hp: {I.s.runs(l, L.Who.two{}) == True{} : Bool},
  hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, Ev, N, cr, M, e, t, next), pe: By.two(Ev(tp), L.Link.taken(l, L.Who.two{})), g: Good(M, e, t, l, h, ta, tb), +q: Facts(e, l, ta, t), so: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, 1n+n, n, tp, e, a, ha, ta), s: {lent == Ro.Talk.lent(tb) : List<&2, Ro.Spot>} & Pl.Busy(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, Lo.two(e, 1n+n), None{}, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), b, row, tb)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.taken(~A, ~B, ~B, ~read_b, drive_b(Ne.Live.of(live, Ro.Lent.by(gives_b, lent)))(Ne.Mapped.of(takes_b, mapped))(f)(b)(row), y => Ne.Both{a, y, L.Link.taken(l, L.Who.two{}), h, ha, Ne.Held{lent, Nil{}}, cs}, L.Who.two{}, next)):
  match s:
    case Tuple{+el, bz}:
      step.at.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, Ev, N, cr, M, e, t, b, a, l, h, lent, row, ha, cs, ec, f, n0, hf, live, mapped, ta, tb, next, el, hp, hn, pe, q, p.taken.calm(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)(l)(L.Who.two{})(Unit{}), so,
        g,
        busy.step(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, Lo.two(e, 1n+n), Lo.two(e, n), K.le.refl(n), None{}, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), b, Unit{}, row, tb, f, live, mapped, lent, el, Pp.Env.all(e), Ps.Dues.cap(Pp.Env.d(e)), n0, covers.two(Pp.Env.d(e), facts.covers(e, l, ta, t, q)), hf, bz))

# The acts
# --------


def act.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, x: Ne.Both<A, B>, +n: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +f: Nat, +n0: Nat, +hf: Ps.Met(Pp.Env.all(e), f, n0), +live: H.Live, +mapped: Bool, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +hp: {I.s.runs(Ne.Both.link(~A, ~B, x), L.Who.one{}) == True{} : Bool}, hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, Ev, N, cr, M, e, t, next), pe: By.one(Ev(down(tp)), L.Link.taken(Ne.Both.link(~A, ~B, x), L.Who.one{})), s: Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cr, M, e, t, x)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.act(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, L.Act.take{L.Who.one{}}, x, f, live, mapped, next)):
  match x s:
    case Ne.Both{+a, +b, +l, +h, Ne.Held{+lent, +row}, Ne.Held{+lb, +rb}, +cs} Tuple{+ta, Tuple{+tb, Tuple{g, Tuple{+q, Tuple{+ec, Tuple{sa, sb}}}}}}:
      split.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, Ev, N, cr, M, e, t, a, b, l, h, lent, row, Ne.Held{lb, rb}, cs, ec, f, n0, hf, live, mapped, ta, tb, next, hp, hn, pe, g, q, sb, does.busy(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, I.s.dead(l, L.Who.one{}), I.s.runs(l, L.Who.one{}), Lo.one(e, 1n+n), Lo.one(e, n), tp, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), a, lent, row, ta, hp, facts.alive.one(e, l, ta, t, q), sa))
def act.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, x: Ne.Both<A, B>, +n: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +f: Nat, +n0: Nat, +hf: Ps.Met(Pp.Env.all(e), f, n0), +live: H.Live, +mapped: Bool, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), +hp: {I.s.runs(Ne.Both.link(~A, ~B, x), L.Who.two{}) == True{} : Bool}, hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, Ev, N, cr, M, e, t, next), pe: By.two(Ev(tp), L.Link.taken(Ne.Both.link(~A, ~B, x), L.Who.two{})), s: Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cr, M, e, t, x)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.act(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, L.Act.take{L.Who.two{}}, x, f, live, mapped, next)):
  match x s:
    case Ne.Both{+a, +b, +l, +h, +ha, Ne.Held{+lent, +row}, +cs} Tuple{+ta, Tuple{+tb, Tuple{g, Tuple{+q, Tuple{+ec, Tuple{sa, sb}}}}}}:
      split.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, Ev, N, cr, M, e, t, b, a, l, h, lent, row, ha, cs, ec, f, n0, hf, live, mapped, ta, tb, next, hp, hn, pe, g, q, sa, does.busy(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, I.s.dead(l, L.Who.two{}), I.s.runs(l, L.Who.two{}), Lo.two(e, 1n+n), Lo.two(e, n), None{}, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), b, lent, row, tb, hp, facts.alive.two(e, l, ta, t, q), sb))

def link.with(~A: Data, ~B: Data, x: Ne.Both<A, B>, -l: L.Link) -> {Ne.Both.link(~A, ~B, Ne.Both.with_link(~A, ~B, x, l)) == l : L.Link}:
  match x:
    case Ne.Both{_, _, _, _, _, _, _}:
      {==}

def act.wake(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +x: Ne.Both<A, B>, +c: U32, +n: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, Ev, N, cr, M, e, t, next), +pe: Ev(tp)(L.Link.wake(Ne.Both.link(~A, ~B, x), c)), s: Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cr, M, e, t, x)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, next(Ne.Both.with_link(~A, ~B, x, L.Link.wake(Ne.Both.link(~A, ~B, x), c)))):
  hn(tp)(Ne.Both.with_link(~A, ~B, x, L.Link.wake(Ne.Both.link(~A, ~B, x), c)))((%Equal.sym(L.Link, Ne.Both.link(~A, ~B, Ne.Both.with_link(~A, ~B, x, L.Link.wake(Ne.Both.link(~A, ~B, x), c))), L.Link.wake(Ne.Both.link(~A, ~B, x), c), link.with(~A, ~B, x, L.Link.wake(Ne.Both.link(~A, ~B, x), c))) : Ev(tp)(_); pe))(moves(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cr, M, e, t, x, L.Link.wake(Ne.Both.link(~A, ~B, x), c), p.wake.calm(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)(Ne.Both.link(~A, ~B, x))(c), +h => +a => +b => g => r.wake(M, e, t, Ne.Both.link(~A, ~B, x), h, a, b, c, g), s))

def act(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, w: L.Act, +x: Ne.Both<A, B>, +n: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +f: Nat, +n0: Nat, +hf: Ps.Met(Pp.Env.all(e), f, n0), +live: H.Live, +mapped: Bool, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), tk: Pp.Takes(L.Acting{Ne.Both.link(~A, ~B, x), w}), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, Ev, N, cr, M, e, t, next), pt: @+tq: Maybe<&2, Nat> -> @+m: L.Link -> Went.act(L.Acting{Ne.Both.link(~A, ~B, x), w}, tp, tq, m) -> Ev(tq)(m), s: Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cr, M, e, t, x)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.act(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w, x, f, live, mapped, next)):
  match w tk:
    case L.Act.take{L.Who.one{}} hp:
      act.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, x, n, tp, Ev, N, cr, M, e, t, f, n0, hf, live, mapped, next, hp, hn, +m => pt(down(tp))(m)({==}), s)
    case L.Act.take{L.Who.two{}} hp:
      act.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, x, n, tp, Ev, N, cr, M, e, t, f, n0, hf, live, mapped, next, hp, hn, +y => pt(tp)(La.two(Ne.Both.link(~A, ~B, x), y))(Tuple{{==}, (y, {==})}), s)
    case L.Act.take{L.Who.out{}} no:
      Empty.absurd(Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.act(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, L.Act.take{L.Who.out{}}, x, f, live, mapped, next)), no)
    case L.Act.wake{+c} _:
      act.wake(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, x, c, n, tp, Ev, N, cr, M, e, t, next, hn, pt(tp)(L.Link.wake(Ne.Both.link(~A, ~B, x), c))(Tuple{{==}, {==}}), s)
    case L.Act.idle{} _:
      hn(tp)(x)(pt(tp)(Ne.Both.link(~A, ~B, x))(Tuple{{==}, {==}}))(s)

def acting(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, y: L.Acting, x: Ne.Both<A, B>, +n: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +f: Nat, +n0: Nat, +hf: Ps.Met(Pp.Env.all(e), f, n0), +live: H.Live, +mapped: Bool, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), tk: Pp.Takes(y), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, Ev, N, cr, M, e, t, next), pt: @+tq: Maybe<&2, Nat> -> @+m: L.Link -> Went.act(y, tp, tq, m) -> Ev(tq)(m), s: Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cr, M, e, t, Ne.Both.with_link(~A, ~B, x, Pp.act.link(y)))) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.acting(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, y, x, f, live, mapped, next)):
  match y x:
    case L.Acting{+l, +w} Ne.Both{+a, +b, _, +h, +ha, +hb, +cs}:
      act(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w, Ne.Both{a, b, l, h, ha, hb, cs}, n, tp, Ev, N, cr, M, e, t, f, n0, hf, live, mapped, next, tk, hn, pt, s)

def known.out(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, -k: Nat, -n: Nat, +tp: Maybe<&2, Nat>, +cr: List<&2, Ne.Choice>, -M: Data, -e: Pp.Env, -t: Ro.Talk, x: Ne.Both<A, B>, s: Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, x)) -> {I.s.runs(Ne.Both.link(~A, ~B, x), L.Who.out{}) == False{} : Bool} & Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, x):
  match x s:
    case Ne.Both{+a, +b, +l, +h, +ha, +hb, +cs} Tuple{+ta, Tuple{+tb, Tuple{g, Tuple{+q, Tuple{+ec, Tuple{sa, sb}}}}}}:
      Tuple{facts.out(e, l, ta, t, q), Tuple{ta, Tuple{tb, Tuple{g, Tuple{q, Tuple{ec, Tuple{sa, sb}}}}}}}

def does(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +w: L.Who, +x: Ne.Both<A, B>, +n: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +f: Nat, +n0: Nat, +hf: Ps.Met(Pp.Env.all(e), f, n0), +live: H.Live, +mapped: Bool, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, Ev, N, cr, M, e, t, next), pt: @+tq: Maybe<&2, Nat> -> @+m: L.Link -> Went.act(L.Link.act(Ne.Both.link(~A, ~B, x), w), tp, tq, m) -> Ev(tq)(m), s: {I.s.runs(Ne.Both.link(~A, ~B, x), L.Who.out{}) == False{} : Bool} & Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cr, M, e, t, x)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.acting(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, L.Link.act(Ne.Both.link(~A, ~B, x), w), x, f, live, mapped, next)):
  match s:
    case Tuple{+ro, s1}:
      +l = {Ne.Both.link(~A, ~B, x) : L.Link}
      +c = {p.act.calm(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)(l)(w)(ro) : K.P2(Pp.Calm(l, Pp.act.link(L.Link.act(l, w))), Pp.Takes(L.Link.act(l, w)))}
      acting(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, L.Link.act(l, w), x, n, tp, Ev, N, cr, M, e, t, f, n0, hf, live, mapped, next, p2.snd(Pp.Calm(l, Pp.act.link(L.Link.act(l, w))), Pp.Takes(L.Link.act(l, w)), c), hn, pt,
        moves(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cr, M, e, t, x, Pp.act.link(L.Link.act(l, w)), p2.fst(Pp.Calm(l, Pp.act.link(L.Link.act(l, w))), Pp.Takes(L.Link.act(l, w)), c), +h => +a => +b => g => r.act(M, e, t, l, h, a, b, w, g), s1))

# the machine of role one is lost
def lost.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, x: Ne.Both<A, B>, +n: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, Ev, N, cr, M, e, t, next), +pe: Ev(tp)(L.Link.died(Ne.Both.link(~A, ~B, x), L.Who.one{})), s: Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cr, M, e, t, x)) -> Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.end(~A, ~B, x, L.Who.one{}, Oc.Outcome.no_result{}, next)):
  match x s:
    case Ne.Both{+a, +b, +l, +h, +ha, +hb, +cs} Tuple{+ta, Tuple{+tb, Tuple{g, Tuple{+q, Tuple{+ec, Tuple{sa, sb}}}}}}:
      ends.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, Ev, N, cr, M, e, t, a, b, l, h, ha, hb, cs, ec, ta, tb, Oc.Outcome.no_result{}, next, _ => end.none(Pp.Env.r(e), Pp.Env.main(e), Ro.Due.is_due(Pp.Env.all(e)), t), hn, pe, hl => dies.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, M, e, t, l, h, ta, tb, hl, g), q, sb)
# the machine of role two is lost
def lost.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, x: Ne.Both<A, B>, +n: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, Ev, N, cr, M, e, t, next), +pe: Ev(tp)(L.Link.died(Ne.Both.link(~A, ~B, x), L.Who.two{})), s: Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cr, M, e, t, x)) -> Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.end(~A, ~B, x, L.Who.two{}, Oc.Outcome.no_result{}, next)):
  match x s:
    case Ne.Both{+a, +b, +l, +h, +ha, +hb, +cs} Tuple{+ta, Tuple{+tb, Tuple{g, Tuple{+q, Tuple{+ec, Tuple{sa, sb}}}}}}:
      ends.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, Ev, N, cr, M, e, t, a, b, l, h, ha, hb, cs, ec, ta, tb, Oc.Outcome.no_result{}, next, _ => end.none(Pp.Env.r(e), Pp.Env.main(e), Ro.Due.is_due(Pp.Env.all(e)), t), hn, pe, hl => dies.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, M, e, t, l, h, ta, tb, hl, g), q, sa)

# LAW: one take
def take(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, tk: Ne.Take, +f: Nat, +n0: Nat, +x: Ne.Both<A, B>, +n: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +hf: Ps.Met(Pp.Env.all(e), f, n0), +t: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B), hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, Ev, N, cr, M, e, t, next), pt: @+tq: Maybe<&2, Nat> -> @+m: L.Link -> Went.take(tk, Ne.Both.link(~A, ~B, x), tp, tq, m) -> Ev(tq)(m), s: Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cr, M, e, t, x)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.take(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, tk, f, x, next)):
  match tk:
    case Ne.Take{L.Who.one{}, _, _, True{}}:
      lost.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, x, n, tp, Ev, N, cr, M, e, t, next, hn, pt(tp)(L.Link.died(Ne.Both.link(~A, ~B, x), L.Who.one{}))({==}), s)
    case Ne.Take{L.Who.two{}, _, _, True{}}:
      lost.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, x, n, tp, Ev, N, cr, M, e, t, next, hn, pt(tp)(L.Link.died(Ne.Both.link(~A, ~B, x), L.Who.two{}))({==}), s)
    case Ne.Take{L.Who.one{}, +live, +mapped, False{}}:
      does(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, L.Who.one{}, x, n, tp, Ev, N, cr, M, e, t, f, n0, hf, live, mapped, next, hn, pt, known.out(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cr, M, e, t, x, s))
    case Ne.Take{L.Who.two{}, +live, +mapped, False{}}:
      does(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, L.Who.two{}, x, n, tp, Ev, N, cr, M, e, t, f, n0, hf, live, mapped, next, hn, pt, known.out(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cr, M, e, t, x, s))
    case Ne.Take{L.Who.out{}, +live, +mapped, _}:
      does(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, L.Who.out{}, x, n, tp, Ev, N, cr, M, e, t, f, n0, hf, live, mapped, next, hn, pt, known.out(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cr, M, e, t, x, s))

# LAW: all takes, one after the other
def takes(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ts: List<&2, Ne.Take>, +f: Nat, +n0: Nat, +x: Ne.Both<A, B>, +n: Nat, +tp: Maybe<&2, Nat>, -Ev: (Maybe<&2, Nat> -> L.Link -> Data), -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +hf: Ps.Met(Pp.Env.all(e), f, n0), +t: Ro.Talk, -next: Ne.Both<A, B> -> Ne.Pulses(A, B),
  hn: More(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, Ev, N, cr, M, e, t, next), pt: @+tq: Maybe<&2, Nat> -> @+m: L.Link -> Went(ts, Ne.Both.link(~A, ~B, x), tp, tq, m) -> Ev(tq)(m), s: Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cr, M, e, t, x)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.takes(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ts, f, x, next)):
  match ts:
    case Nil{}:
      hn(tp)(x)(pt(tp)(Ne.Both.link(~A, ~B, x))(Tuple{{==}, {==}}))(s)
    case Con{+tk, +rest}:
      take(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, tk, f, n0, x, n, tp, tq => m => Went.take(tk, Ne.Both.link(~A, ~B, x), tp, tq, m), N, cr, M, e, hf, t, y => Ne.Both.takes(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, rest, f, y, next),
        +tq => +y => +w => s1 => takes(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, rest, f, n0, y, n, tq, Ev, N, cr, M, e, hf, t, next, hn, +tr => +m => v => pt(tr)(m)(went.con(rest, tk, Ne.Both.link(~A, ~B, x), tp, tq, Ne.Both.link(~A, ~B, y), tr, m, w, v)), s1), +tq => +m => w => w, s)

# Before the pair speaks
# ----------------------

# b: whether the last number is given
def Fits(-b: Bool, -l: L.Link, -h: Pp.Heap()) -> Data:
  {full(l, h) == b : Bool}

def with.self(~A: Data, ~B: Data, x: Ne.Both<A, B>) -> {x == Ne.Both.with_link(~A, ~B, x, Ne.Both.link(~A, ~B, x)) : Ne.Both<A, B>}:
  match x:
    case Ne.Both{_, _, _, _, _, _, _}:
      {==}

def give.next(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +es: List<&2, Ne.Evict>, -k: Nat, -n: Nat, +tp: Maybe<&2, Nat>, +cr: List<&2, Ne.Choice>, -M: Data, -e: Pp.Env, -t: Ro.Talk, x: Ne.Both<A, B>, -m: L.Link, s: Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, Ne.Both.with_link(~A, ~B, Ne.Both.with_link(~A, ~B, x, m), Ne.Evicts.give_up(es, Ne.Both.link(~A, ~B, Ne.Both.with_link(~A, ~B, x, m)))))) ->
  Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, Ne.Both.with_link(~A, ~B, x, Ne.Evicts.give_up(es, m))):
  match x:
    case Ne.Both{_, _, _, _, _, _, _}:
      s

def give.all(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, es: List<&2, Ne.Evict>, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +x: Ne.Both<A, B>, s: Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, x)) -> Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, Ne.Both.with_link(~A, ~B, x, Ne.Evicts.give_up(es, Ne.Both.link(~A, ~B, x)))):
  match es:
    case Nil{}:
      %with.self(~A, ~B, x) : Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, _)
      s
    case Con{Ne.Evict{+w, +c}, +rest}:
      +l = {Ne.Both.link(~A, ~B, x) : L.Link}
      +m = {L.Link.give_up(l, w, c) : L.Link}
      give.next(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, rest, k, n, tp, cr, M, e, t, x, m, give.all(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, rest, k, n, tp, cr, M, e, t, Ne.Both.with_link(~A, ~B, x, m), moves(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, x, m, p.give.calm(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)(l)(w)(c), +h => +a => +b => g => r.give(M, e, t, l, h, a, b, w, c, g), s)))

# The next steps of the roles start
# ---------------------------------

# the state while the pair starts them. No number is given here, so it does not matter whether the last one is gone
def Stage(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +tp: Maybe<&2, Nat>, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held) -> Type:
  Sigma<Ro.Talk, ta => Sigma<Ro.Talk, tb => Pp.Good(e, t, l, h, ta, tb) & Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, n, n, tp, e, a, ha, ta) & Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, n, n, tp, e, b, hb, tb)>>

def Launch.row(w: L.Launch) -> Maybe<&2, List<&2, Ro.Say<L.Body>>>:
  match w:
    case L.Launch{_, r}:
      r

def No.word(-l: L.Link, -v: L.Who) -> Data:
  {I.s.word(l, v) == False{} : Bool}

# the row goes to a role that waited
def does.start(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: Rc.Reach, ~takes: Rc.Reach, d: Bool, p: Bool, d2: Bool, p2: Bool, +n: Nat, +tp: Maybe<&2, Nat>, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: Bo.Names, +x: X, x1: Ne.Held, +u: Ro.Talk, +v: Ro.Talk, +ss: List<&2, Ro.Say<L.Body>>, +h: Pp.Heap(), +cs: List<&2, Ro.Claim>,
  hd: {d == False{} : Bool}, hp: {p == False{} : Bool}, hd2: {d2 == False{} : Bool}, hp2: {p2 == True{} : Bool}, +he: {Ro.Says.hear(Ne.Says.of(~T.Bytes(), ~Nil{}, ss, h), main, ns, u) == Some{Ro.Heard{v, cs}} : Maybe<&2, Ro.Heard>}, hc: Ro.Claims.hold(r, cs), hz: Ps.Fits(due, Ro.size(Ro.Says.bytes(Ne.Says.of(~T.Bytes(), ~Nil{}, ss, h)))),
  s: Pl.Does(~X, ~read, ~drive, ~gives, ~takes, d, p, n, n, tp, r, main, due, ns, x, x1, u)) -> Pl.Does(~X, ~read, ~drive, ~gives, ~takes, d2, p2, n, n, tp, r, main, due, ns, x, Ne.Held.start(Some{ss}, x1, h), v):
  match d p d2 p2 x1 s:
    case False{} False{} False{} True{} Ne.Held{+lent, _} Tuple{el, g}:
      Tuple{Equal.trans(List<&2, Ro.Spot>, lent, Ro.Talk.lent(u), Ro.Talk.lent(v), el, Equal.sym(List<&2, Ro.Spot>, Ro.Talk.lent(v), Ro.Talk.lent(u), same.lent(u, v, Pt.heard(Ne.Says.of(~T.Bytes(), ~Nil{}, ss, h), main, ns, u, v, cs, he)))),
        Tuple{u, Tuple{Ne.Says.of(~T.Bytes(), ~Nil{}, ss, h), Tuple{cs, Tuple{he, Tuple{hc, Tuple{{==}, Tuple{hz, g}}}}}}}}
    case True{} +p0 +d3 +p3 +x0 _:
      K.ft(Pl.Does(~X, ~read, ~drive, ~gives, ~takes, d3, p3, n, n, tp, r, main, due, ns, x, Ne.Held.start(Some{ss}, x0, h), v), hd)
    case False{} True{} +d3 +p3 +x0 _:
      K.ft(Pl.Does(~X, ~read, ~drive, ~gives, ~takes, d3, p3, n, n, tp, r, main, due, ns, x, Ne.Held.start(Some{ss}, x0, h), v), hp)
    case False{} False{} True{} +p3 +x0 _:
      K.ft(Pl.Does(~X, ~read, ~drive, ~gives, ~takes, True{}, p3, n, n, tp, r, main, due, ns, x, Ne.Held.start(Some{ss}, x0, h), v), hd2)
    case False{} False{} False{} False{} +x0 _:
      K.ff(Pl.Does(~X, ~read, ~drive, ~gives, ~takes, False{}, False{}, n, n, tp, r, main, due, ns, x, Ne.Held.start(Some{ss}, x0, h), v), hp2)

def start.none(x: Ne.Held, -h: Pp.Heap()) -> {x == Ne.Held.start(None{}, x, h) : Ne.Held}:
  match x:
    case Ne.Held{_, _}:
      {==}

# LAW: role one starts, or not
def launched.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, w: L.Launch, +n: Nat, +tp: Maybe<&2, Nat>, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +ta: Ro.Talk, +tb: Ro.Talk, g: Pp.Launched(e, t, l, h, ta, tb, L.Who.one{}, w), sa: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, n, n, tp, e, a, ha, ta), sb: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, n, n, tp, e, b, hb, tb)) ->
  Stage(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, t, a, b, Pp.Launch.link(w), h, Ne.Held.start(Launch.row(w), ha, h), hb) & No.word(Pp.Launch.link(w), L.Who.one{}):
  match w g:
    case L.Launch{+m, None{}} Tuple{g1, Tuple{nw, Tuple{+f1, +f2}}}:
      Tuple{(%start.none(ha, h) : Stage(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, t, a, b, m, h, _, hb); Tuple{ta, Tuple{tb, Tuple{g1, Tuple{side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, m, n, n, tp, e, a, ha, ta, f1, sa), side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, m, n, n, tp, e, b, hb, tb, f2, sb)}}}}), nw}
    case L.Launch{+m, Some{+ss}} Tuple{+v, Tuple{+cs, Tuple{+he, Tuple{hc, Tuple{hz, Tuple{g1, Tuple{nw, Tuple{+fo, Tuple{r0, Tuple{d0, Tuple{r1, d1}}}}}}}}}}}:
      Tuple{Tuple{v, Tuple{tb, Tuple{g1, Tuple{does.start(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, I.s.dead(l, L.Who.one{}), I.s.runs(l, L.Who.one{}), I.s.dead(m, L.Who.one{}), I.s.runs(m, L.Who.one{}), Lo.one(e, n), tp, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.one(e), Pp.Env.ns(e), a, ha, ta, v, ss, h, cs, d0, r0, d1, r1, he, hc, hz, sa), side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, m, n, n, tp, e, b, hb, tb, fo, sb)}}}}, nw}

def launch.one(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +tp: Maybe<&2, Nat>, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cv: Ps.Covers(Pp.Env.d(e)), s: Stage(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, t, a, b, l, h, ha, hb)) ->
  Stage(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, t, a, b, Pp.Launch.link(L.Link.launch(l, L.Who.one{})), h, Ne.Held.start(Launch.row(L.Link.launch(l, L.Who.one{})), ha, h), hb) & No.word(Pp.Launch.link(L.Link.launch(l, L.Who.one{})), L.Who.one{}):
  match s:
    case Tuple{+ta, Tuple{+tb, Tuple{g, Tuple{sa, sb}}}}:
      launched.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, L.Link.launch(l, L.Who.one{}), n, tp, e, t, a, b, l, h, ha, hb, ta, tb, p.launch(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)(e)(cv)(t)(l)(h)(ta)(tb)(L.Who.one{})(Unit{})(g), sa, sb)

def launch.is.one(~A: Data, ~B: Data, w: L.Launch, -a: A, -b: B, -l: L.Link, +h: Pp.Heap(), -ha: Ne.Held, -hb: Ne.Held, -cs: List<&2, Ne.Choice>) ->
  {Ne.Launch.one(~A, ~B, w, Ne.Both{a, b, l, h, ha, hb, cs}) == Ne.Both{a, b, Pp.Launch.link(w), h, Ne.Held.start(Launch.row(w), ha, h), hb, cs} : Ne.Both<A, B>}:
  match w:
    case L.Launch{_, _}:
      {==}
# LAW: role two starts, or not
def launched.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, w: L.Launch, +n: Nat, +tp: Maybe<&2, Nat>, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +ta: Ro.Talk, +tb: Ro.Talk, g: Pp.Launched(e, t, l, h, ta, tb, L.Who.two{}, w), sa: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, n, n, tp, e, a, ha, ta), sb: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, n, n, tp, e, b, hb, tb)) ->
  Stage(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, t, a, b, Pp.Launch.link(w), h, ha, Ne.Held.start(Launch.row(w), hb, h)) & No.word(Pp.Launch.link(w), L.Who.two{}):
  match w g:
    case L.Launch{+m, None{}} Tuple{g1, Tuple{nw, Tuple{+f1, +f2}}}:
      Tuple{(%start.none(hb, h) : Stage(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, t, a, b, m, h, ha, _); Tuple{ta, Tuple{tb, Tuple{g1, Tuple{side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, m, n, n, tp, e, a, ha, ta, f1, sa), side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, m, n, n, tp, e, b, hb, tb, f2, sb)}}}}), nw}
    case L.Launch{+m, Some{+ss}} Tuple{+v, Tuple{+cs, Tuple{+he, Tuple{hc, Tuple{hz, Tuple{g1, Tuple{nw, Tuple{+fo, Tuple{r0, Tuple{d0, Tuple{r1, d1}}}}}}}}}}}:
      Tuple{Tuple{ta, Tuple{v, Tuple{g1, Tuple{side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, m, n, n, tp, e, a, ha, ta, fo, sa),
        does.start(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, I.s.dead(l, L.Who.two{}), I.s.runs(l, L.Who.two{}), I.s.dead(m, L.Who.two{}), I.s.runs(m, L.Who.two{}), n, None{}, Pp.Env.r(e), False{}, Pp.Env.two(e), Pp.Env.ns(e), b, hb, tb, v, ss, h, cs, d0, r0, d1, r1, he, hc, hz, sb)}}}}, nw}

def launch.two(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +tp: Maybe<&2, Nat>, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cv: Ps.Covers(Pp.Env.d(e)), s: Stage(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, t, a, b, l, h, ha, hb)) ->
  Stage(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, t, a, b, Pp.Launch.link(L.Link.launch(l, L.Who.two{})), h, ha, Ne.Held.start(Launch.row(L.Link.launch(l, L.Who.two{})), hb, h)) & No.word(Pp.Launch.link(L.Link.launch(l, L.Who.two{})), L.Who.two{}):
  match s:
    case Tuple{+ta, Tuple{+tb, Tuple{g, Tuple{sa, sb}}}}:
      launched.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, L.Link.launch(l, L.Who.two{}), n, tp, e, t, a, b, l, h, ha, hb, ta, tb, p.launch(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)(e)(cv)(t)(l)(h)(ta)(tb)(L.Who.two{})(Unit{})(g), sa, sb)

def launch.is.two(~A: Data, ~B: Data, w: L.Launch, -a: A, -b: B, -l: L.Link, +h: Pp.Heap(), -ha: Ne.Held, -hb: Ne.Held, -cs: List<&2, Ne.Choice>) ->
  {Ne.Launch.two(~A, ~B, w, Ne.Both{a, b, l, h, ha, hb, cs}) == Ne.Both{a, b, Pp.Launch.link(w), h, ha, Ne.Held.start(Launch.row(w), hb, h), cs} : Ne.Both<A, B>}:
  match w:
    case L.Launch{_, _}:
      {==}

# The message to the outside
# --------------------------

def end.full(r: Ro.Run, -main: Bool, -dw: Bool, t: Ro.Talk) -> Ro.End.is_right(Oc.Outcome.out_of_memory{}, r, main, dw, t):
  match r t:
    case Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _}:
      Unit{}

def entries.none(~X: Data, ~Y: Data, ~rx: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~ry: Y -> Nat -> Nat -> Maybe<&2, T.Bytes()>, es: List<&2, Ro.Entry>, -ns: Bo.Names, -x: X, -y: Y) -> {Ro.Entries.read(~X, ~rx, es, ns, x, None{}) == Ro.Entries.read(~Y, ~ry, es, ns, y, None{}) : Maybe<&2, Ro.Sent>}:
  match es:
    case Nil{}:
      {==}
    case Con{Ro.Entry.block{Ro.Spot{_, _}, _, _}, _}:
      {==}
    case Con{Ro.Entry.retire{_}, _}:
      {==}

# the pair reads what its heap reads
def entries.pair(~A: Data, ~B: Data, es: List<&2, Ro.Entry>, +ns: Bo.Names, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, s: Maybe<&2, Ro.Sent>) ->
  {Ro.Entries.read(~Ne.Both<A, B>, ~Ne.Both.read(~A, ~B), es, ns, Ne.Both{a, b, l, h, ha, hb, cs}, s) == Ro.Entries.read(~Pp.Heap(), ~Pp.look, es, ns, h, s) : Maybe<&2, Ro.Sent>}:
  match es s:
    case Nil{} Some{_}:
      {==}
    case Nil{} None{}:
      {==}
    case Con{Ro.Entry.block{Ro.Spot{+x, +n}, +k, +kids}, +rest} Some{Ro.Sent{+sent, +lent}}:
      entries.pair(~A, ~B, rest, ns, a, b, l, h, ha, hb, cs, Ro.Sent.with(Con{Ro.Spot{x, n}, lent}, Ro.Blocks.add(ns, sent, k, kids, Ro.Bytes.exact(Pp.look(h, x, n), n))))
    case Con{Ro.Entry.retire{+k}, +rest} Some{Ro.Sent{+sent, +lent}}:
      entries.pair(~A, ~B, rest, ns, a, b, l, h, ha, hb, cs, Some{Ro.Sent{Ro.Table.del(~Bo.Item, sent, k), lent}})
    case Con{+en, +rest} None{}:
      entries.none(~Ne.Both<A, B>, ~Pp.Heap(), ~Ne.Both.read(~A, ~B), ~Pp.look, Con{en, rest}, ns, Ne.Both{a, b, l, h, ha, hb, cs}, h)

def tell.pair(~A: Data, ~B: Data, w: Ro.Tell, +r: Ro.Run, +main: Bool, +ns: Bo.Names, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +t: Ro.Talk, -N: (Ro.Talk -> Type), z: Ro.Tell.is_right(~Pp.Heap(), ~Pp.look, w, r, main, ns, h, t, N)) ->
  Ro.Tell.is_right(~Ne.Both<A, B>, ~Ne.Both.read(~A, ~B), w, r, main, ns, Ne.Both{a, b, l, h, ha, hb, cs}, t, N):
  match w z:
    case Ro.Tell{+es, +nt, Ro.Last.go{}} Tuple{+s, Tuple{e, n}}:
      Tuple{s, Tuple{Equal.trans(Maybe<&2, Ro.Sent>, Ro.Entries.read(~Ne.Both<A, B>, ~Ne.Both.read(~A, ~B), es, ns, Ne.Both{a, b, l, h, ha, hb, cs}, Some{Ro.Talk.sent(t)}), Ro.Entries.read(~Pp.Heap(), ~Pp.look, es, ns, h, Some{Ro.Talk.sent(t)}), Some{s}, entries.pair(~A, ~B, es, ns, a, b, l, h, ha, hb, cs, Some{Ro.Talk.sent(t)}), e), n}}
    case Ro.Tell{+es, +nt, Ro.Last.ask{Ro.Spot{+x, +m}}} Tuple{+s, Tuple{e, n}}:
      Tuple{s, Tuple{Equal.trans(Maybe<&2, Ro.Sent>, Ro.Entries.read(~Ne.Both<A, B>, ~Ne.Both.read(~A, ~B), es, ns, Ne.Both{a, b, l, h, ha, hb, cs}, Some{Ro.Talk.sent(t)}), Ro.Entries.read(~Pp.Heap(), ~Pp.look, es, ns, h, Some{Ro.Talk.sent(t)}), Some{s}, entries.pair(~A, ~B, es, ns, a, b, l, h, ha, hb, cs, Some{Ro.Talk.sent(t)}), e), n}}
    case Ro.Tell{+es, +nt, Ro.Last.wait{+ts}} Tuple{+s, Tuple{e, n}}:
      Tuple{s, Tuple{Equal.trans(Maybe<&2, Ro.Sent>, Ro.Entries.read(~Ne.Both<A, B>, ~Ne.Both.read(~A, ~B), es, ns, Ne.Both{a, b, l, h, ha, hb, cs}, Some{Ro.Talk.sent(t)}), Ro.Entries.read(~Pp.Heap(), ~Pp.look, es, ns, h, Some{Ro.Talk.sent(t)}), Some{s}, entries.pair(~A, ~B, es, ns, a, b, l, h, ha, hb, cs, Some{Ro.Talk.sent(t)}), e), n}}

def fix.is(e: Pp.Env, -t: Ro.Talk, -l: L.Link, h: Pp.Heap(), -d: I.Items(), -g: I.Ranks(), -z: I.Ranks(), -o: I.Ranks()) -> {Pp.fix(e, t, l, h, d, g, z, o) == Pl.fix(Pp.Env.r(e), Pp.Env.main(e), Pp.Env.ns(e), t, l, h, d, g, z, o) : R.Fix}:
  match e h:
    case Pp.Env{_, _, _, _} Ne.Heap{_, _}:
      {==}

def gone.side(m: L.Link, v: L.Who) -> {L.Link.side(L.Link.with_gone(m, Nil{}), v) == L.Link.side(m, v) : L.Side}:
  match m v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def gone.flags(+m: L.Link, +v: L.Who) -> Pp.Flags(m, L.Link.with_gone(m, Nil{}), v):
  Tuple{Equal.cong(L.Side, Bool, z => L.Side.runs(z), L.Link.side(L.Link.with_gone(m, Nil{}), v), L.Link.side(m, v), gone.side(m, v)), Equal.cong(L.Side, Bool, z => L.Side.is_dead(z), L.Link.side(L.Link.with_gone(m, Nil{}), v), L.Link.side(m, v), gone.side(m, v))}

def flags.then(-l: L.Link, -m: L.Link, -n: L.Link, -v: L.Who, a: Pp.Flags(l, m, v), b: Pp.Flags(m, n, v)) -> Pp.Flags(l, n, v):
  match a b:
    case Tuple{r1, d1} Tuple{r2, d2}:
      Tuple{Equal.trans(Bool, I.s.runs(n, v), I.s.runs(m, v), I.s.runs(l, v), r2, r1), Equal.trans(Bool, I.s.dead(n, v), I.s.dead(m, v), I.s.dead(l, v), d2, d1)}

def Out.tell(o: L.Out) -> Ro.Tell:
  match o:
    case L.Out{_, w}:
      w

# l: the link after the clean. What is known at the end of the step: the two links after a start, and that the outside waits when the message says so
def Ended(+e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +is_last: Bool, +v: Ro.Talk) -> Data:
  K.P2(En.Between(e, t, Pp.Launch.link(L.Link.launch(l, L.Who.two{})), h), K.P2(En.Between(e, t, Pp.Launch.link(L.Link.launch(Pp.Launch.link(L.Link.launch(l, L.Who.two{})), L.Who.one{})), h),
    W8.Waits(W8.Tell.stops(Out.tell(L.Link.out_of(Pp.Launch.link(L.Link.launch(Pp.Launch.link(L.Link.launch(l, L.Who.two{})), L.Who.one{})), is_last))), v)))

# Z: what is known then. The pair y after the message, that stands with the link w, and has the choices cs left
def Fin(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +tp: Maybe<&2, Nat>, -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +e: Pp.Env, -w: L.Link, -cs: List<&2, Ne.Choice>, -Z: (Ro.Talk -> Data)) -> Type:
  @+y: Ne.Both<A, B> -> @+v: Ro.Talk -> K.P2({Ne.Both.link(~A, ~B, y) == w : L.Link}, {Ne.Both.choices(~A, ~B, y) == cs : List<&2, Ne.Choice>}) -> Z(v) -> Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w1 => x1 => y1 => Pl.Begin(w1, x1, y1), n, n, tp, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.d(e), Pp.Env.ns(e), y, v) -> N(y)(v)

def begin.put(e: Pp.Env, +t: Ro.Talk, +l: L.Link, h: Pp.Heap(), +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks(), +a: Ro.Talk, +b: Ro.Talk, s: Ps.Start(Pp.fix(e, t, l, h, d, g, z, o), a, b), ey: Pl.Eyes(Pp.Env.main(e), l)) -> Pl.Begin(Pl.fix(Pp.Env.r(e), Pp.Env.main(e), Pp.Env.ns(e), t, l, h, d, g, z, o), a, b):
  match e h:
    case Pp.Env{_, _, _, _} Ne.Heap{_, _}:
      Tuple{s, ey}

# the pair between two steps
def begun(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +tp: Maybe<&2, Nat>, +e: Pp.Env, +v: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ta: Ro.Talk, +tb: Ro.Talk, g: Pp.Begin(e, v, l, h, ta, tb), ey: Pl.Eyes(Pp.Env.main(e), l), sa: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, n, n, tp, e, a, ha, ta), sb: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, n, n, tp, e, b, hb, tb)) ->
  Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => x => y => Pl.Begin(w, x, y), n, n, tp, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.d(e), Pp.Env.ns(e), Ne.Both{a, b, l, h, ha, hb, cs}, v):
  match g:
    case Tuple{+d, Tuple{+x, Tuple{+z, Tuple{+o, Tuple{s, sm}}}}}:
      Tuple{ta, Tuple{tb, Tuple{d, Tuple{x, Tuple{z, Tuple{o, Tuple{begin.put(e, v, l, h, d, x, z, o, ta, tb, s, ey), Tuple{sm, Tuple{sa, sb}}}}}}}}}

def talk.put(-N: (Ro.Talk -> Type), -b: Bool, +v: Ro.Talk, +y: Ro.Talk, p: W8.And(b, u => {v == u : Ro.Talk})(y), f: W8.Waits(b, v) -> N(v)) -> N(y):
  match p:
    case Tuple{+q, w}:
      %q : N(_)
      f((%Equal.sym(Ro.Talk, v, y, q) : W8.Waits(b, _); w))

def pulse.out(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, over: Bool, +n: Nat, +tp: Maybe<&2, Nat>, -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +m: L.Link, +w: Ro.Tell, +k: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +l: L.Link, +ta: Ro.Talk, +tb: Ro.Talk, +v: Ro.Talk,
  hN: Fin(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, N, e, L.Link.with_gone(m, Nil{}), cs, u => W8.Waits(W8.Tell.stops(w), u)), ey: Pl.Eyes(Pp.Env.main(e), L.Link.with_gone(m, Nil{})), z: (@-M: (Ro.Talk -> Type) -> M(v) -> Ro.Tell.is_right(~Pp.Heap(), ~Pp.look, w, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.ns(e), k, t, M)), g: Pp.Begin(e, v, L.Link.with_gone(m, Nil{}), k, ta, tb), +kp: Keeps(Pp.Env.all(e), w), +f1: Pp.Flags(l, m, L.Who.one{}), +f2: Pp.Flags(l, m, L.Who.two{}), sa: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, n, n, tp, e, a, ha, ta), sb: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, n, n, tp, e, b, hb, tb)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Some{Bool.pick(H.Pulse<Ne.Both<A, B>>, over, H.Pulse.end{Ne.Both{a, b, L.Link.with_gone(m, Nil{}), k, ha, hb, cs}, Oc.Outcome.out_of_memory{}}, H.Pulse.reply{Ne.Both{a, b, L.Link.with_gone(m, Nil{}), k, ha, hb, cs}, Ro.Tell.bytes(w)})}):
  match over:
    case True{}:
      end.full(Pp.Env.r(e), Pp.Env.main(e), Ro.Due.is_due(Pp.Env.all(e)), t)
    case False{}:
      +l2 = {L.Link.with_gone(m, Nil{}) : L.Link}
      Tuple{w, Tuple{{==}, Tuple{kp, tell.pair(~A, ~B, w, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.ns(e), a, b, l2, k, ha, hb, cs, t, y => N(Ne.Both{a, b, l2, k, ha, hb, cs})(y),
        Pt.tell.map(~Pp.Heap(), ~Pp.look, w, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.ns(e), k, t, W8.And(W8.Tell.stops(w), u => {v == u : Ro.Talk}), y => N(Ne.Both{a, b, l2, k, ha, hb, cs})(y),
          +y => p => talk.put(y1 => N(Ne.Both{a, b, l2, k, ha, hb, cs})(y1), W8.Tell.stops(w), v, y, p, wt => hN(Ne.Both{a, b, l2, k, ha, hb, cs})(v)(Tuple{{==}, {==}})(wt)(begun(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, v, a, b, l2, k, ha, hb, cs, ta, tb, g, ey,
          side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, l2, n, n, tp, e, a, ha, ta, flags.then(l, m, l2, L.Who.one{}, f1, gone.flags(m, L.Who.one{})), sa), side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, l2, n, n, tp, e, b, hb, tb, flags.then(l, m, l2, L.Who.two{}, f2, gone.flags(m, L.Who.two{})), sb)))),
          W8.tell.waits(~Pp.Heap(), ~Pp.look, w, Pp.Env.r(e), Pp.Env.main(e), Pp.Env.ns(e), k, t, u => {v == u : Ro.Talk}, z(u => {v == u : Ro.Talk})({==}))))}}}

def out(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, o: L.Out, +n: Nat, +tp: Maybe<&2, Nat>, -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +ta: Ro.Talk, +tb: Ro.Talk, hN: Fin(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, N, e, L.Link.with_gone(Pp.Out.link(o), Nil{}), cs, v => W8.Waits(W8.Tell.stops(Out.tell(o)), v)), ey: Pl.Eyes(Pp.Env.main(e), L.Link.with_gone(Pp.Out.link(o), Nil{})), z: Pp.Sent(e, t, l, h, ta, tb, o), sa: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, n, n, tp, e, a, ha, ta), sb: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, n, n, tp, e, b, hb, tb)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Out.pulse(~A, ~B, o, Ne.Both{a, b, l, h, ha, hb, cs})):
  match o z:
    case L.Out{+m, +w} Tuple{+v, Tuple{z1, Tuple{g, Tuple{+kp, Tuple{+f1, +f2}}}}}:
      +k = {Ne.Heap.free(~T.Bytes(), L.Link.gone(m), h) : Pp.Heap()}
      pulse.out(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, L.Link.is_full(m) || Ne.Heap.is_full(T.Bytes(), k), n, tp, N, e, t, a, b, m, w, k, ha, hb, cs, l, ta, tb, v, hN, ey, z1, g, kp, f1, f2, sa, sb)

def out.set(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +tp: Maybe<&2, Nat>, -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +is_last: Bool, +cv: Ps.Covers(Pp.Env.d(e)), hN: Fin(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, N, e, L.Link.with_gone(Pp.Out.link(L.Link.out_of(l, is_last)), Nil{}), cs, v => W8.Waits(W8.Tell.stops(Out.tell(L.Link.out_of(l, is_last))), v)), +ey: Pl.Eyes(Pp.Env.main(e), l), s: Stage(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, t, a, b, l, h, ha, hb) & No.word(l, L.Who.one{})) -> Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.out(~A, ~B, Ne.Both{a, b, l, h, ha, hb, cs}, is_last)):
  match s:
    case Tuple{Tuple{+ta, Tuple{+tb, Tuple{g, Tuple{sa, sb}}}}, nw}:
      out(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, L.Link.out_of(l, is_last), n, tp, N, e, t, a, b, l, h, ha, hb, cs, ta, tb, hN, eyes.map(Pp.Env.main(e), l, L.Link.with_gone(Pp.Out.link(L.Link.out_of(l, is_last)), Nil{}), _ => y => Sh.with_gone(Pp.Out.link(L.Link.out_of(l, is_last)), Nil{}, Sh.out_of(l, is_last, y)), ey), p.say(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)(e)(cv)(t)(l)(h)(ta)(tb)(is_last)(g)(nw), sa, sb)

# The last number is given
# ------------------------

def full.on(+l: L.Link, +h: Pp.Heap(), +m: L.Link, +k: Pp.Heap(), on: Gr.On(l, m), oh: Gb.On(T.Bytes(), h, k), hf: {full(l, h) == True{} : Bool}, b: Bool, +eb: {full(m, k) == b : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Bool, False{}, full(l, h), True{}, Equal.sym(Bool, full(l, h), False{}, full.back(l, h, m, k, on, oh, eb)), hf)

def over.out(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, o: L.Out, +n: Nat, -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, on: Gr.On(l, Pp.Out.link(o)), hf: {full(l, h) == True{} : Bool}) -> Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Out.pulse(~A, ~B, o, Ne.Both{a, b, l, h, ha, hb, cs})):
  match o:
    case L.Out{+m, +w}:
      +k = {Ne.Heap.free(~T.Bytes(), L.Link.gone(m), h) : Pp.Heap()}
      %Equal.sym(Bool, full(m, k), True{}, full.on(l, h, m, k, on, Gb.free(~T.Bytes(), L.Link.gone(m), h), hf, full(m, k), {==})) :
        Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Some{Bool.pick(H.Pulse<Ne.Both<A, B>>, _, H.Pulse.end{Ne.Both{a, b, L.Link.with_gone(m, Nil{}), k, ha, hb, cs}, Oc.Outcome.out_of_memory{}}, H.Pulse.reply{Ne.Both{a, b, L.Link.with_gone(m, Nil{}), k, ha, hb, cs}, Ro.Tell.bytes(w)})})
      end.full(Pp.Env.r(e), Pp.Env.main(e), Ro.Due.is_due(Pp.Env.all(e)), t)

# The pair speaks
# ---------------

def stage.of(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +tp: Maybe<&2, Nat>, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, s: Stage(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, t, a, b, l, h, ha, hb)) -> Stage(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, t, a, b, l, h, ha, hb) & En.Between(e, t, l, h):
  match s:
    case Tuple{+ta, Tuple{+tb, Tuple{g, Tuple{sa, sb}}}}:
      En.split(Pp.Good(e, t, l, h, ta, tb), En.Between(e, t, l, h), Stage(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, t, a, b, l, h, ha, hb) & En.Between(e, t, l, h), En.good.of(e, t, l, h, ta, tb, g), g1 => +q => Tuple{Tuple{ta, Tuple{tb, Tuple{g1, Tuple{sa, sb}}}}, q})

def says.go(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +tp: Maybe<&2, Nat>, -N: (Ne.Both<A, B> -> Ro.Talk -> Type), -M: Data, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +is_last: Bool, +cv: Ps.Covers(Pp.Env.d(e)), +ta: Ro.Talk, +tb: Ro.Talk, hN: Fin(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, N, e, La.closing(l, is_last), cs, v => Ended(e, t, l, h, is_last, v)), g: Right(M, e, t, l, h, ta, tb), sa: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, n, n, tp, e, a, ha, ta), sb: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, n, n, tp, e, b, hb, tb)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.out(~A, ~B, Ne.Both{a, b, Pp.Launch.link(L.Link.launch(Pp.Launch.link(L.Link.launch(l, L.Who.two{})), L.Who.one{})), h, Ne.Held.start(Launch.row(L.Link.launch(Pp.Launch.link(L.Link.launch(l, L.Who.two{})), L.Who.one{})), ha, h), Ne.Held.start(Launch.row(L.Link.launch(l, L.Who.two{})), hb, h), cs}, is_last)):
  match g:
    case Tuple{g0, Tuple{+ey, _}}:
      +m = {Pp.Launch.link(L.Link.launch(l, L.Who.two{})) : L.Link}
      +m2 = {Pp.Launch.link(L.Link.launch(m, L.Who.one{})) : L.Link}
      +h2 = {Ne.Held.start(Launch.row(L.Link.launch(l, L.Who.two{})), hb, h) : Ne.Held}
      +h1 = {Ne.Held.start(Launch.row(L.Link.launch(m, L.Who.one{})), ha, h) : Ne.Held}
      +ey1 = {eyes.map(Pp.Env.main(e), l, m2, _ => y => Sh.launch(m, L.Who.one{}, Sh.launch(l, L.Who.two{}, y)), ey) : Pl.Eyes(Pp.Env.main(e), m2)}
      En.split(Stage(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, t, a, b, m, h, ha, h2), En.Between(e, t, m, h), Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.out(~A, ~B, Ne.Both{a, b, m2, h, h1, h2, cs}, is_last)),
        stage.of(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, t, a, b, m, h, ha, h2, fst(Stage(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, t, a, b, m, h, ha, h2), No.word(m, L.Who.two{}), launch.two(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, t, a, b, l, h, ha, hb, cv, Tuple{ta, Tuple{tb, Tuple{g0, Tuple{sa, sb}}}}))),
        s1 => +b1 => En.split(Stage(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, t, a, b, m2, h, h1, h2), No.word(m2, L.Who.one{}), Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.out(~A, ~B, Ne.Both{a, b, m2, h, h1, h2, cs}, is_last)), launch.one(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, t, a, b, m, h, ha, h2, cv, s1),
          s2 => +nw => En.split(Stage(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, t, a, b, m2, h, h1, h2), En.Between(e, t, m2, h), Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.out(~A, ~B, Ne.Both{a, b, m2, h, h1, h2, cs}, is_last)), stage.of(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, e, t, a, b, m2, h, h1, h2, s2),
            s3 => +b2 => out.set(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, N, e, t, a, b, m2, h, h1, h2, cs, is_last, cv, +y => +v => q => wt => s4 => hN(y)(v)(q)(Tuple{b1, Tuple{b2, wt}})(s4), ey1, Tuple{s3, nw}))))

def says.on(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, over: Bool, +n: Nat, +tp: Maybe<&2, Nat>, -N: (Ne.Both<A, B> -> Ro.Talk -> Type), -M: Data, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +is_last: Bool, +ef: {full(l, h) == over : Bool}, +cv: Ps.Covers(Pp.Env.d(e)), +ta: Ro.Talk, +tb: Ro.Talk, hN: {full(l, h) == False{} : Bool} -> Fin(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, N, e, La.closing(l, is_last), cs, v => Ended(e, t, l, h, is_last, v)), g: Unless(over, Right(M, e, t, l, h, ta, tb)), sa: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, n, n, tp, e, a, ha, ta), sb: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, n, n, tp, e, b, hb, tb)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.out(~A, ~B, Ne.Both{a, b, Pp.Launch.link(L.Link.launch(Pp.Launch.link(L.Link.launch(l, L.Who.two{})), L.Who.one{})), h, Ne.Held.start(Launch.row(L.Link.launch(Pp.Launch.link(L.Link.launch(l, L.Who.two{})), L.Who.one{})), ha, h), Ne.Held.start(Launch.row(L.Link.launch(l, L.Who.two{})), hb, h), cs}, is_last)):
  match over:
    case True{}:
      +m = {Pp.Launch.link(L.Link.launch(l, L.Who.two{})) : L.Link}
      +k = {Pp.Launch.link(L.Link.launch(m, L.Who.one{})) : L.Link}
      over.out(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, L.Link.out_of(k, is_last), n, N, e, t, a, b, k, h, Ne.Held.start(Launch.row(L.Link.launch(m, L.Who.one{})), ha, h), Ne.Held.start(Launch.row(L.Link.launch(l, L.Who.two{})), hb, h), cs, p.say.full(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)(k)(is_last),
        full.on(l, h, k, h, Gr.then(l, m, k, p.launch.full(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)(l)(L.Who.two{}), p.launch.full(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)(m)(L.Who.one{})), Gb.self(T.Bytes(), h), ef, full(k, h), {==}))
    case False{}:
      says.go(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, N, M, e, t, a, b, l, h, ha, hb, cs, is_last, cv, ta, tb, hN(ef), g, sa, sb)

def says.at(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, over: Bool, +n: Nat, +tp: Maybe<&2, Nat>, -N: (Ne.Both<A, B> -> Ro.Talk -> Type), -M: Data, +e: Pp.Env, +t: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +ha: Ne.Held, +hb: Ne.Held, +cs: List<&2, Ne.Choice>, +is_last: Bool, +ef: {full(l, h) == over : Bool}, +cv: Ps.Covers(Pp.Env.d(e)), +ta: Ro.Talk, +tb: Ro.Talk, hN: {full(l, h) == False{} : Bool} -> Fin(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, N, e, La.closing(l, is_last), cs, v => Ended(e, t, l, h, is_last, v)), g: Unless(over, Right(M, e, t, l, h, ta, tb)), sa: Side_a(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, n, n, tp, e, a, ha, ta), sb: Side_b(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, l, n, n, tp, e, b, hb, tb)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.out(~A, ~B, Ne.Both.one(~A, ~B, Ne.Both.two(~A, ~B, Ne.Both{a, b, l, h, ha, hb, cs})), is_last)):
  +w2 = {L.Link.launch(l, L.Who.two{}) : L.Launch}
  +m = {Pp.Launch.link(w2) : L.Link}
  +h2 = {Ne.Held.start(Launch.row(w2), hb, h) : Ne.Held}
  +w1 = {L.Link.launch(m, L.Who.one{}) : L.Launch}
  +h1 = {Ne.Held.start(Launch.row(w1), ha, h) : Ne.Held}
  %Equal.sym(Ne.Both<A, B>, Ne.Both.two(~A, ~B, Ne.Both{a, b, l, h, ha, hb, cs}), Ne.Both{a, b, m, h, ha, h2, cs}, launch.is.two(~A, ~B, w2, a, b, l, h, ha, hb, cs)) : Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.out(~A, ~B, Ne.Both.one(~A, ~B, _), is_last))
  %Equal.sym(Ne.Both<A, B>, Ne.Both.one(~A, ~B, Ne.Both{a, b, m, h, ha, h2, cs}), Ne.Both{a, b, Pp.Launch.link(w1), h, h1, h2, cs}, launch.is.one(~A, ~B, w1, a, b, m, h, ha, h2, cs)) : Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.out(~A, ~B, _, is_last))
  says.on(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, over, n, tp, N, M, e, t, a, b, l, h, ha, hb, cs, is_last, ef, cv, ta, tb, hN, g, sa, sb)

# LAW: the pair gives up some blocks, starts the roles and speaks
def says(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, x: Ne.Both<A, B>, +es: List<&2, Ne.Evict>, +is_last: Bool, +n: Nat, +tp: Maybe<&2, Nat>, -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, hN: {full(L.Link.clean(Ne.Evicts.give_up(es, Ne.Both.link(~A, ~B, x))), Ne.Both.heap(~A, ~B, x)) == False{} : Bool} -> Fin(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, N, e, La.closing(L.Link.clean(Ne.Evicts.give_up(es, Ne.Both.link(~A, ~B, x))), is_last), Ne.Both.choices(~A, ~B, x), v => Ended(e, t, L.Link.clean(Ne.Evicts.give_up(es, Ne.Both.link(~A, ~B, x))), Ne.Both.heap(~A, ~B, x), is_last, v)), s: Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, n, tp, cr, M, e, t, Ne.Both.with_link(~A, ~B, x, L.Link.clean(Ne.Evicts.give_up(es, Ne.Both.link(~A, ~B, x)))))) -> Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.say(~A, ~B, x, es, is_last)):
  match x s:
    case Ne.Both{+a, +b, +l, +h, +ha, +hb, +cs} Tuple{+ta, Tuple{+tb, Tuple{g, Tuple{+q, Tuple{+ec, Tuple{sa, sb}}}}}}:
      +m = {L.Link.clean(Ne.Evicts.give_up(es, l)) : L.Link}
      says.at(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, full(m, h), n, tp, N, M, e, t, a, b, m, h, ha, hb, cs, is_last, {==}, facts.covers(e, m, ta, t, q), ta, tb, hN, g, sa, sb)

def cleaned(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, x: Ne.Both<A, B>, +m: L.Link, +n: Nat, +tp: Maybe<&2, Nat>, +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, s: Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, n, tp, cr, M, e, t, Ne.Both.with_link(~A, ~B, x, m))) -> Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, n, tp, cr, M, e, t, Ne.Both.with_link(~A, ~B, x, L.Link.clean(m))):
  match x:
    case Ne.Both{+a, +b, +l, +h, +ha, +hb, +cs}:
      moves(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, n, tp, cr, M, e, t, Ne.Both{a, b, m, h, ha, hb, cs}, L.Link.clean(m), p.clean.calm(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)(m), +k => +c => +d => g => r.clean(M, e, t, m, k, c, d, g), s)

# The step
# --------

def say.last(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +es: List<&2, Ne.Evict>, +is_last: Bool, +n: Nat, +tp: Maybe<&2, Nat>, -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +x: Ne.Both<A, B>, hN: {full(L.Link.clean(Ne.Evicts.give_up(es, Ne.Both.link(~A, ~B, x))), Ne.Both.heap(~A, ~B, x)) == False{} : Bool} -> Fin(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, N, e, La.closing(L.Link.clean(Ne.Evicts.give_up(es, Ne.Both.link(~A, ~B, x))), is_last), Ne.Both.choices(~A, ~B, x), v => Ended(e, t, L.Link.clean(Ne.Evicts.give_up(es, Ne.Both.link(~A, ~B, x))), Ne.Both.heap(~A, ~B, x), is_last, v)), s: Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cr, M, e, t, x)) -> Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.say(~A, ~B, x, es, is_last)):
  says(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, x, es, is_last, n, tp, N, cr, M, e, t, hN, cleaned(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, x, Ne.Evicts.give_up(es, Ne.Both.link(~A, ~B, x)), n, tp, cr, M, e, t, give.all(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, es, n, n, tp, cr, M, e, t, x, less(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, cr, M, e, t, x, s))))

# what is done with the state after the takes. y: that state, tq: the steps that role one has left then. The caller looks at it, gives it back, and says what is so after the message
def Rest(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, nx: Ne.Next, +n: Nat, +tp: Maybe<&2, Nat>, -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +e: Pp.Env, +t: Ro.Talk, x: Ne.Says<T.Bytes()>, +y: Ne.Both<A, B>) -> Type:
  match nx x:
    case Ne.Next{Ne.Choice{+ts, +ps0, +es}, +is_last, +rest} +w:
      @+tq: Maybe<&2, Nat> -> @+z: Ne.Both<A, B> -> Went(ts, Ne.Both.link(~A, ~B, Ne.Row.heard(~A, ~B, w, y, ps0, rest)), tp, tq, Ne.Both.link(~A, ~B, z)) -> Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tq, rest, Memo(e, t, Ne.Both.link(~A, ~B, Ne.Row.heard(~A, ~B, w, y, ps0, rest)), Ne.Both.heap(~A, ~B, Ne.Row.heard(~A, ~B, w, y, ps0, rest))), e, t, z) ->
        Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tq, rest, Memo(e, t, Ne.Both.link(~A, ~B, Ne.Row.heard(~A, ~B, w, y, ps0, rest)), Ne.Both.heap(~A, ~B, Ne.Row.heard(~A, ~B, w, y, ps0, rest))), e, t, z) & ({full(L.Link.clean(Ne.Evicts.give_up(es, Ne.Both.link(~A, ~B, z))), Ne.Both.heap(~A, ~B, z)) == False{} : Bool} -> Fin(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tq, N, e, La.closing(L.Link.clean(Ne.Evicts.give_up(es, Ne.Both.link(~A, ~B, z))), is_last), Ne.Both.choices(~A, ~B, z), v => Ended(e, t, L.Link.clean(Ne.Evicts.give_up(es, Ne.Both.link(~A, ~B, z))), Ne.Both.heap(~A, ~B, z), is_last, v)))

def say.rest(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +es: List<&2, Ne.Evict>, +is_last: Bool, +n: Nat, +tp: Maybe<&2, Nat>, -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, +x: Ne.Both<A, B>, s: Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+n, n, tp, cr, M, e, t, x) & ({full(L.Link.clean(Ne.Evicts.give_up(es, Ne.Both.link(~A, ~B, x))), Ne.Both.heap(~A, ~B, x)) == False{} : Bool} -> Fin(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, N, e, La.closing(L.Link.clean(Ne.Evicts.give_up(es, Ne.Both.link(~A, ~B, x))), is_last), Ne.Both.choices(~A, ~B, x), v => Ended(e, t, L.Link.clean(Ne.Evicts.give_up(es, Ne.Both.link(~A, ~B, x))), Ne.Both.heap(~A, ~B, x), is_last, v)))) -> Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, e, t, Ne.Both.say(~A, ~B, x, es, is_last)):
  match s:
    case Tuple{k, hN}:
      say.last(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, es, is_last, n, tp, N, cr, M, e, t, x, hN, k)

def next.at(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, nx: Ne.Next, +n: Nat, +tp: Maybe<&2, Nat>, -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +r: Ro.Run, +main: Bool, +dd: Ps.Dues, +ns: Bo.Names, +t: Ro.Talk, +u: Ro.Talk, +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>, +x: Ne.Both<A, B>, +f: Nat, +hf: Ps.Met(Ps.Dues.all(dd), f, Ro.size(Ro.Says.bytes(ss))),
  hr: Rest(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, nx, n, tp, N, Pp.Env{r, main, ns, dd}, u, Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Ne.Both.heap(~A, ~B, x), Nil{}}), x),
  s: Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a => b => Pl.Begin(w, a, b), 1n+n, 1n+n, tp, r, main, dd, ns, x, t), +cv: Ps.Covers(dd), +he: {Ro.Says.hear(ss, main, ns, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, hc: Ro.Claims.hold(r, cl)) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, Pp.Env{r, main, ns, dd}, u, Ne.Both.next(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, nx, ss, f, x)):
  match nx hr:
    case Ne.Next{Ne.Choice{+ts, +ps0, +es}, +is_last, +rest} hr1:
      +x1 = {Ne.Row.heard(~A, ~B, Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Ne.Both.heap(~A, ~B, x), Nil{}}), x, ps0, rest) : Ne.Both<A, B>}
      takes(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ts, f, Ro.size(Ro.Says.bytes(ss)), x1, n, tp, tq => m => Went(ts, Ne.Both.link(~A, ~B, x1), tp, tq, m), N, rest, Memo(Pp.Env{r, main, ns, dd}, u, Ne.Both.link(~A, ~B, x1), Ne.Both.heap(~A, ~B, x1)), Pp.Env{r, main, ns, dd}, hf, u, y => Ne.Both.say(~A, ~B, y, es, is_last),
        +tq => +y => +w => s1 => say.rest(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, es, is_last, n, tq, N, rest, Memo(Pp.Env{r, main, ns, dd}, u, Ne.Both.link(~A, ~B, x1), Ne.Both.heap(~A, ~B, x1)), Pp.Env{r, main, ns, dd}, u, y, hr1(tq)(y)(w)(s1)), +tq => +m => w => w,
        heard(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, tp, r, main, dd, ns, t, u, ss, cl, x, rest, ps0, s, cv, fits.met(Ps.Dues.all(dd), f, Ro.size(Ro.Says.bytes(ss)), hf), he, hc))

# LAW: a step of the pair, with a count of the steps that role one has left, and with what the takes did
def whole(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +tp: Maybe<&2, Nat>, -N: (Ne.Both<A, B> -> Ro.Talk -> Type), +r: Ro.Run, +main: Bool, +dd: Ps.Dues, +ns: Bo.Names, +x: Ne.Both<A, B>, +t: Ro.Talk, +f: Nat, +live: H.Live, +mapped: Bool, +ss: List<&2, Ro.Say<T.Bytes()>>, +u: Ro.Talk, +cs: List<&2, Ro.Claim>, +cv: Ps.Covers(dd),
  hr: Rest(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, Ne.Next.of(Ne.Both.choices(~A, ~B, x), Ne.Says.has_user(T.Bytes(), ss)), n, tp, N, Pp.Env{r, main, ns, dd}, u, Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Ne.Both.heap(~A, ~B, x), Nil{}}), x),
  s: Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a => b => Pl.Begin(w, a, b), 1n+n, 1n+n, tp, r, main, dd, ns, x, t), +he: {Ro.Says.hear(ss, main, ns, t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}, hc: Ro.Claims.hold(r, cs), hf: Ro.Due.is_met(Ps.Dues.all(dd), f, Ro.size(Ro.Says.bytes(ss)))) ->
  Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, Pp.Env{r, main, ns, dd}, u, Ne.Both.drive(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, live, mapped, f, x, Ro.Says.bytes(ss))):
  %Equal.sym(Maybe<&2, Rd.Says()>, Rd.Says.all(Ro.Says.bytes(ss)), Some{ss}, Cm.says.back(ss)) : Then(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, N, Pp.Env{r, main, ns, dd}, u, Ne.Both.hear(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, _, f, x))
  next.at(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, Ne.Next.of(Ne.Both.choices(~A, ~B, x), Ne.Says.has_user(T.Bytes(), ss)), n, tp, N, r, main, dd, ns, t, u, ss, cs, x, f, met.of(Ps.Dues.all(dd), f, Ro.size(Ro.Says.bytes(ss)), hf), hr, s, cv, he, hc)

# without a count
def plain.top(tq: Maybe<&2, Nat>, h: Fewer(None{}, tq)) -> {tq == None{} : Maybe<&2, Nat>}:
  match tq h:
    case None{} _:
      {==}
    case Some{+j} no:
      Empty.absurd({Some{j} == None{} : Maybe<&2, Nat>}, no)

def After(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +r: Ro.Run, +main: Bool, +dd: Ps.Dues, +ns: Bo.Names, +y: Ne.Both<A, B>, +v: Ro.Talk) -> Type:
  Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a => b => Pl.Begin(w, a, b), n, n, None{}, r, main, dd, ns, y, v)

def rest.plain(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, nx: Ne.Next, +n: Nat, +r: Ro.Run, +main: Bool, +dd: Ps.Dues, +ns: Bo.Names, +t: Ro.Talk, x: Ne.Says<T.Bytes()>, +y: Ne.Both<A, B>) ->
  Rest(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, nx, n, None{}, z => v => After(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, r, main, dd, ns, z, v), Pp.Env{r, main, ns, dd}, t, x, y):
  match nx x:
    case Ne.Next{Ne.Choice{+ts, +ps0, +es}, +is_last, +rest} +w:
      +tq => +z => +g => s => Tuple{s, _ => +y1 => +v => _ => _ => s1 => (%plain.top(tq, went.fewer(ts, Ne.Both.link(~A, ~B, Ne.Row.heard(~A, ~B, w, y, ps0, rest)), None{}, tq, Ne.Both.link(~A, ~B, z), g)) : Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w1 => a => b => Pl.Begin(w1, a, b), n, n, _, r, main, dd, ns, y1, v); s1)}

# LAW: Law of pair_law.bend
def step(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach) -> Pl.Law(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b):
  +n => +r => +main => +dd => +ns => +x => +t => +f => +live => +mapped => +ss => +u => +cs => +cv => s => +he => hc => hf =>
    whole(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, None{}, z => v => After(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, r, main, dd, ns, z, v), r, main, dd, ns, x, t, f, live, mapped, ss, u, cs, cv, rest.plain(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, Ne.Next.of(Ne.Both.choices(~A, ~B, x), Ne.Says.has_user(T.Bytes(), ss)), n, r, main, dd, ns, u, Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Ne.Both.heap(~A, ~B, x), Nil{}}), x), s, he, hc, hf)
