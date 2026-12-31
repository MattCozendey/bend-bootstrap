# A pair that is main comes to its end
# ====================================
#
# Written by mkpairstep.py. P5 of a main pair, from the parts of a step and from the number of pair_last.bend. Each step of the pair is a choice less, a step of main less, or the link is worth less.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Session/impl.bend as Sn
import ../../../shared/target.bend as T
import ../../../shared/reach.bend as Rc
import ../../Model/host.bend as H
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./rows.bend as R
import ./supply.bend as Su
import ./says_law.bend as Sl
import ./dues.bend as Du
import ./talks.bend as Ta
import ./grows_bodies.bend as Gb
import ./pair_state.bend as Ps
import ./pair_law.bend as Pl
import ./pair_parts.bend as Pp
import ./pair_talk.bend as Pt
import ./pair_last.bend as La
import ./pair_end.bend as En
import ./pair_step.bend as St
import ./pair_role.bend as Pr
import ./outs_hear.bend as Oh
import ./outs.bend as Tu
import ./held.bend as Hl
import ./finds.bend as Fi
import ./goes.bend as Go
import ./ones.bend as On1
import ./pair_look.bend as Lo
import ./pair_user.bend as Us
import ./pair_waits.bend as W8
import ./pair_falls.bend as Pf
import ./pair_bound.bend as Bd

# What a state says, as data
# --------------------------

def Opens(+r: Ro.Run, +ns: Bo.Names, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap()) -> Data:
  Sigma<&2, &2, I.Items(), d => Sigma<&2, &2, I.Ranks(), g => Sigma<&2, &2, I.Ranks(), z => Sigma<&2, &2, I.Ranks(), o => Sigma<&2, &2, Ro.Talk, a => Sigma<&2, &2, Ro.Talk, b => La.Starts(Pl.fix(r, True{}, ns, t, l, h, d, g, z, o), a, b)>>>>>>

def stands.of(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +tp: Maybe<&2, Nat>, +r: Ro.Run, +dd: Ps.Dues, +ns: Bo.Names, x: Ne.Both<A, B>, +t: Ro.Talk, s: Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a => b => Pl.Begin(w, a, b), n, n, tp, r, True{}, dd, ns, x, t)) ->
  Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a => b => Pl.Begin(w, a, b), n, n, tp, r, True{}, dd, ns, x, t) & Opens(r, ns, t, Ne.Both.link(~A, ~B, x), Ne.Both.heap(~A, ~B, x)):
  match x s:
    case Ne.Both{+a, +b, +l, +h, +xa, +xb, +cs} Tuple{+ta, Tuple{+tb, Tuple{+d, Tuple{+g, Tuple{+z, Tuple{+o, Tuple{Tuple{s0, +ey}, m}}}}}}}:
      +f = {Pl.fix(r, True{}, ns, t, l, h, d, g, z, o) : R.Fix}
      En.split(Ps.Start(f, ta, tb), La.Starts(f, ta, tb), Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a1 => b1 => Pl.Begin(w, a1, b1), n, n, tp, r, True{}, dd, ns, Ne.Both{a, b, l, h, xa, xb, cs}, t) & Opens(r, ns, t, l, h), En.starts.of(f, ta, tb, s0),
        s1 => +q => Tuple{Tuple{ta, Tuple{tb, Tuple{d, Tuple{g, Tuple{z, Tuple{o, Tuple{Tuple{s1, ey}, m}}}}}}}, Tuple{d, Tuple{g, Tuple{z, Tuple{o, Tuple{ta, Tuple{tb, q}}}}}}})

def unless.get(b: Bool, -D: Data, e: {b == False{} : Bool}, u: W.Unless(b, D)) -> D:
  match b:
    case True{}:
      K.ft(D, e)
    case False{}:
      u

def good.if(b: Bool, -M: Data, -e: Pp.Env, -t: Ro.Talk, -l: L.Link, -h: Pp.Heap(), -a: Ro.Talk, -b1: Ro.Talk, s: St.Unless(b, St.Right(M, e, t, l, h, a, b1))) -> St.Unless(b, St.Right(M, e, t, l, h, a, b1)) & W.Unless(b, M):
  match b s:
    case True{} _:
      Tuple{Unit{}, Unit{}}
    case False{} Tuple{g, Tuple{ey, +mm}}:
      Tuple{Tuple{g, Tuple{ey, mm}}, mm}

# what the step remembers of the state after the row, as long as there are numbers
def known.of(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +k: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +cr: List<&2, Ne.Choice>, -M: Data, +e: Pp.Env, +t: Ro.Talk, x: Ne.Both<A, B>, s: St.Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, x)) ->
  St.Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, x) & K.P2(W.Unless(St.full(Ne.Both.link(~A, ~B, x), Ne.Both.heap(~A, ~B, x)), M), {Ne.Both.choices(~A, ~B, x) == cr : List<&2, Ne.Choice>}):
  match x s:
    case Ne.Both{+a, +b, +l, +h, +xa, +xb, +cs} Tuple{+ta, Tuple{+tb, Tuple{gd, Tuple{+fc, Tuple{+ec, Tuple{sa, sb}}}}}}:
      En.split(St.Good(M, e, t, l, h, ta, tb), W.Unless(St.full(l, h), M), St.Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, k, n, tp, cr, M, e, t, Ne.Both{a, b, l, h, xa, xb, cs}) & K.P2(W.Unless(St.full(l, h), M), {cs == cr : List<&2, Ne.Choice>}), good.if(St.full(l, h), M, e, t, l, h, ta, tb, gd),
        g1 => +q => Tuple{Tuple{ta, Tuple{tb, Tuple{g1, Tuple{fc, Tuple{ec, Tuple{sa, sb}}}}}}, Tuple{q, ec}})

# there are numbers at the end, so there were some
def mid.open(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, -D: Data, +l: L.Link, +h: Pp.Heap(), -Q: Data, mc: K.P2(W.Unless(St.full(l, h), D), Q), ef: {St.full(L.Link.clean(l), h) == False{} : Bool}) -> K.P2(D, Q):
  match mc:
    case Tuple{x, y}:
      Tuple{unless.get(St.full(l, h), D, St.full.back(l, h, L.Link.clean(l), h, St.calm.on(l, L.Link.clean(l), St.p.clean.calm(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)(l)), Gb.self(T.Bytes(), h), ef), x), y}

# Main has a step left
# --------------------

def seat.waits(-X: Data, -Y: Data, s: K.P2(X, Y)) -> Y:
  match s:
    case Tuple{_, y}:
      y

# a main that is over hears no row, and then the outside gives none
def over.hears(+r: Ro.Run, +ns: Bo.Names, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks(), +a: Ro.Talk, +b: Ro.Talk, +ss: List<&2, Ro.Say<T.Bytes()>>, -u: Ro.Heard, -G: Type,
  st: La.Starts(Pl.fix(r, True{}, ns, t, l, h, d, g, z, o), a, b), he: {Ro.Says.hear(ss, True{}, ns, t) == Some{u} : Maybe<&2, Ro.Heard>}, ho: Pt.Over(a)) -> G:
  match h st:
    case Ne.Heap{_, _} Tuple{Tuple{_, Tuple{_, Tuple{fa, Tuple{se, _}}}}, Tuple{hu, ak}}:
      K.none.some(Ro.Heard, G, u, Equal.trans(Maybe<&2, Ro.Heard>, None{}, Ro.Says.hear(ss, True{}, ns, t), Some{u}, Equal.sym(Maybe<&2, Ro.Heard>, Ro.Says.hear(ss, True{}, ns, t), None{},
        Pt.over.none(ss, ns, t, En.over.up(l, a, t, ak, ho, hu, seat.waits(Ta.Talks(l, d, L.Who.one{}, a), {I.is.waiting(I.s.runs(l, L.Who.one{}), L.Side.wait(L.Link.side(l, L.Who.one{})), W.wait(a), W.open(a), l) == True{} : Bool},
          unless.get(I.s.dead(l, L.Who.one{}), K.P2(Ta.Talks(l, d, L.Who.one{}, a), {I.is.waiting(I.s.runs(l, L.Who.one{}), L.Side.wait(L.Link.side(l, L.Who.one{})), W.wait(a), W.open(a), l) == True{} : Bool}), fa, se))))), he))

# i: the steps that the role is right for, j: at most so many are left
def one.left(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: Rc.Reach, ~takes: Rc.Reach,
  i: Nat, +n: Nat, +j: Nat, +r: Ro.Run, +due: Ro.Due, +ns: Bo.Names, +x: X, +t: Ro.Talk, hd: {Ro.Due.is_due(due) == True{} : Bool}, no: Pt.Over(t) -> Empty, hi: Pl.In(n, Some{j}, i), g: Ro.Role.goes(~X, ~read, ~drive, ~gives, ~takes, i, r, True{}, due, ns, x, t)) ->
  Pl.Ready(~X, ~read, ~drive, ~gives, ~takes, n, Some{j}, r, True{}, due, ns, x, t) & Ps.Le(1n, j):
  match i hi:
    case 0n +h0:
      Empty.absurd(Pl.Ready(~X, ~read, ~drive, ~gives, ~takes, n, Some{j}, r, True{}, due, ns, x, t) & Ps.Le(1n, j), no(St.end.over.is(True{}, due, t, {==}, hd, g)))
    case 1n+(+i1) Tuple{+h1, +h2}:
      Tuple{Tuple{1n+i1, Tuple{Tuple{h1, h2}, g}}, K.le.trans(1n, 1n+i1, j, K.le.of_zero(i1), h2)}

def has.step(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: Rc.Reach, ~takes: Rc.Reach,
  is_dead: Bool, runs: Bool, +k: Nat, +n: Nat, +j: Nat, +r: Ro.Run, +due: Ro.Due, +ns: Bo.Names, +x: X, h: Ne.Held, +u: Ro.Talk, ed: {is_dead == False{} : Bool}, hd: {Ro.Due.is_due(due) == True{} : Bool}, no: Pt.Over(u) -> Empty,
  s: Pl.Does(~X, ~read, ~drive, ~gives, ~takes, is_dead, runs, k, n, Some{j}, r, True{}, due, ns, x, h, u)) -> Pl.Does(~X, ~read, ~drive, ~gives, ~takes, is_dead, runs, k, n, Some{j}, r, True{}, due, ns, x, h, u) & Ps.Le(1n, j):
  match is_dead runs h s:
    case True{} +r1 +h1 _:
      K.ft(Pl.Does(~X, ~read, ~drive, ~gives, ~takes, True{}, r1, k, n, Some{j}, r, True{}, due, ns, x, h1, u) & Ps.Le(1n, j), ed)
    case False{} True{} Ne.Held{+lent, +row} Tuple{+el, Tuple{+t, Tuple{+ss, Tuple{+cs, Tuple{+he, Tuple{hc, Tuple{+rw, Tuple{+ft, Tuple{+i, Tuple{+hi, g}}}}}}}}}}:
      En.split(Pl.Ready(~X, ~read, ~drive, ~gives, ~takes, k, Some{j}, r, True{}, due, ns, x, t), Ps.Le(1n, j), Pl.Does(~X, ~read, ~drive, ~gives, ~takes, False{}, True{}, k, n, Some{j}, r, True{}, due, ns, x, Ne.Held{lent, row}, u) & Ps.Le(1n, j),
        one.left(~X, ~read, ~drive, ~gives, ~takes, i, k, j, r, due, ns, x, t, hd, ho => K.none.some(Ro.Heard, Empty, Ro.Heard{u, cs}, Equal.trans(Maybe<&2, Ro.Heard>, None{}, Ro.Says.hear(ss, True{}, ns, t), Some{Ro.Heard{u, cs}}, Equal.sym(Maybe<&2, Ro.Heard>, Ro.Says.hear(ss, True{}, ns, t), None{}, Pt.over.none(ss, ns, t, ho)), he)), hi, g),
        q => +hj => Tuple{Tuple{el, Tuple{t, Tuple{ss, Tuple{cs, Tuple{he, Tuple{hc, Tuple{rw, Tuple{ft, q}}}}}}}}, hj})
    case False{} False{} Ne.Held{+lent, +row} Tuple{+el, Tuple{+i, Tuple{+hi, g}}}:
      En.split(Pl.Ready(~X, ~read, ~drive, ~gives, ~takes, n, Some{j}, r, True{}, due, ns, x, u), Ps.Le(1n, j), Pl.Does(~X, ~read, ~drive, ~gives, ~takes, False{}, False{}, k, n, Some{j}, r, True{}, due, ns, x, Ne.Held{lent, row}, u) & Ps.Le(1n, j),
        one.left(~X, ~read, ~drive, ~gives, ~takes, i, n, j, r, due, ns, x, u, hd, no, hi, g), q => +hj => Tuple{Tuple{el, q}, hj})

def starts.lives(+r: Ro.Run, +ns: Bo.Names, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks(), +a: Ro.Talk, +b: Ro.Talk, st: La.Starts(Pl.fix(r, True{}, ns, t, l, h, d, g, z, o), a, b)) -> {I.s.dead(l, L.Who.one{}) == False{} : Bool}:
  match h st:
    case Ne.Heap{_, _} Tuple{Tuple{_, Tuple{_, Tuple{fa, _}}}, _}:
      fa

# LAW: when a main pair hears a row, main has a step left
def start.of(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +j: Nat, +r: Ro.Run, +dd: Ps.Dues, +ns: Bo.Names, x: Ne.Both<A, B>, +t: Ro.Talk, +ss: List<&2, Ro.Say<T.Bytes()>>, +u: Ro.Heard, +he: {Ro.Says.hear(ss, True{}, ns, t) == Some{u} : Maybe<&2, Ro.Heard>}, hd: {Ro.Due.is_due(Ps.Dues.one(dd)) == True{} : Bool},
  s: Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a => b => Pl.Begin(w, a, b), n, n, Some{j}, r, True{}, dd, ns, x, t)) -> Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a => b => Pl.Begin(w, a, b), n, n, Some{j}, r, True{}, dd, ns, x, t) & K.P2(Opens(r, ns, t, Ne.Both.link(~A, ~B, x), Ne.Both.heap(~A, ~B, x)), Ps.Le(1n, j)):
  match x s:
    case Ne.Both{+a, +b, +l, +h, +xa, +xb, +cs} Tuple{+ta, Tuple{+tb, Tuple{+d, Tuple{+g, Tuple{+z, Tuple{+o, Tuple{Tuple{s0, +ey}, Tuple{+sm, Tuple{da, db}}}}}}}}}:
      +f = {Pl.fix(r, True{}, ns, t, l, h, d, g, z, o) : R.Fix}
      +k = {Pl.low(True{}, Ps.Dues.one(dd), n) : Nat}
      En.split(Ps.Start(f, ta, tb), La.Starts(f, ta, tb), Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a1 => b1 => Pl.Begin(w, a1, b1), n, n, Some{j}, r, True{}, dd, ns, Ne.Both{a, b, l, h, xa, xb, cs}, t) & K.P2(Opens(r, ns, t, l, h), Ps.Le(1n, j)), En.starts.of(f, ta, tb, s0),
        s1 => +q => En.split(Pl.Does(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, I.s.dead(l, L.Who.one{}), I.s.runs(l, L.Who.one{}), k, k, Some{j}, r, True{}, Ps.Dues.one(dd), ns, a, xa, ta), Ps.Le(1n, j),
          Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a1 => b1 => Pl.Begin(w, a1, b1), n, n, Some{j}, r, True{}, dd, ns, Ne.Both{a, b, l, h, xa, xb, cs}, t) & K.P2(Opens(r, ns, t, l, h), Ps.Le(1n, j)),
          has.step(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, I.s.dead(l, L.Who.one{}), I.s.runs(l, L.Who.one{}), k, k, j, r, Ps.Dues.one(dd), ns, a, xa, ta, starts.lives(r, ns, t, l, h, d, g, z, o, ta, tb, q), hd, ho => over.hears(r, ns, t, l, h, d, g, z, o, ta, tb, ss, u, Empty, q, he, ho), da),
          da1 => +hj => Tuple{Tuple{ta, Tuple{tb, Tuple{d, Tuple{g, Tuple{z, Tuple{o, Tuple{Tuple{s1, ey}, Tuple{sm, Tuple{da1, db}}}}}}}}}, Tuple{Tuple{d, Tuple{g, Tuple{z, Tuple{o, Tuple{ta, Tuple{tb, q}}}}}}, hj}}))

# The number of a pair
# --------------------

# cs: the choices that are left, j: the steps of main that are left, w: whether the pair waits
def Phi(+k: Nat, cs: List<&2, Ne.Choice>, j: Nat, +w: Bool, +l: L.Link) -> Nat:
  En.left(k, Nat.add(List.length(&2, Ne.Choice, cs), j), En.mark(I.s.runs(l, L.Who.one{}), Pf.rank(w, l)))

# the pair is right, and n steps are enough
def Inv(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +k: Nat, +r: Ro.Run, +dd: Ps.Dues, +ns: Bo.Names, +y: Ne.Both<A, B>, +v: Ro.Talk) -> Type:
  Sigma<Nat, j => Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a => b => Pl.Begin(w, a, b), n, n, Some{j}, r, True{}, dd, ns, y, v) & Ps.Le(Phi(k, Ne.Both.choices(~A, ~B, y), j, Oh.waits(v), Ne.Both.link(~A, ~B, y)), n)>

def most.names(+w: Bool, +l1: L.Link, +l: L.Link, +m: Nat, el: {l1 == l : L.Link}, h: Tu.Le(Pf.rank(w, l1), m)) -> Ps.Le(Pf.rank(w, l), m):
  %el : Ps.Le(Pf.rank(w, _), m)
  h

def rank.most(+k: Nat, ek: {Bd.most(Hl.top()) == k : Nat}, +r: Ro.Run, +ns: Bo.Names, +t: Ro.Talk, +l: L.Link, h: Pp.Heap(), q: Opens(r, ns, t, l, h), +w: Bool) -> Ps.Le(Pf.rank(w, l), k):
  match h q:
    case Ne.Heap{+nm, +hb} Tuple{+d, Tuple{+g, Tuple{+z, Tuple{+o, Tuple{+a, Tuple{+b, st}}}}}}:
      %ek : Ps.Le(Pf.rank(w, l), _)
      most.names(w, R.Fix.l0(R.Fix{r, True{}, t, l, L.Who.out{}, d, g, z, o, ns, nm, hb}), l, Bd.most(Hl.top()), {==}, Bd.starts(w, R.Fix{r, True{}, t, l, L.Who.out{}, d, g, z, o, ns, nm, hb}, a, b, st))

# LAW: a choice or a step of main less
def inv.less(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +m: Nat, +k: Nat, +ek: {Bd.most(Hl.top()) == k : Nat}, +r: Ro.Run, +dd: Ps.Dues, +ns: Bo.Names, +y: Ne.Both<A, B>, +v: Ro.Talk, +j: Nat, +b: Nat, +q: Nat,
  s: Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a1 => b1 => Pl.Begin(w, a1, b1), m, m, Some{j}, r, True{}, dd, ns, y, v), +hb: Ps.Le(1n+Nat.add(List.length(&2, Ne.Choice, Ne.Both.choices(~A, ~B, y)), j), b), +le: Ps.Le(En.left(k, b, q), 1n+m)) -> Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, r, dd, ns, y, v):
  +l = {Ne.Both.link(~A, ~B, y) : L.Link}
  +a = {Nat.add(List.length(&2, Ne.Choice, Ne.Both.choices(~A, ~B, y)), j) : Nat}
  En.split(Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a1 => b1 => Pl.Begin(w, a1, b1), m, m, Some{j}, r, True{}, dd, ns, y, v), Opens(r, ns, v, l, Ne.Both.heap(~A, ~B, y)), Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, r, dd, ns, y, v), stands.of(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, Some{j}, r, dd, ns, y, v, s),
    s1 => +o => Tuple{j, Tuple{s1, K.le.trans(1n+En.left(k, a, En.mark(I.s.runs(l, L.Who.one{}), Pf.rank(Oh.waits(v), l))), En.left(k, b, q), 1n+m,
      En.left.less(k, a, b, En.mark(I.s.runs(l, L.Who.one{}), Pf.rank(Oh.waits(v), l)), q, hb, En.mark.most(I.s.runs(l, L.Who.one{}), Pf.rank(Oh.waits(v), l), k, rank.most(k, ek, r, ns, v, l, Ne.Both.heap(~A, ~B, y), o, Oh.waits(v)))), le)}})

def to.top(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, -tp: Maybe<&2, Nat>, -tq: Maybe<&2, Nat>, +r: Ro.Run, +dd: Ps.Dues, +ns: Bo.Names, +y: Ne.Both<A, B>, +v: Ro.Talk, e: {tp == tq : Maybe<&2, Nat>}, s: Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a => b => Pl.Begin(w, a, b), n, n, tq, r, True{}, dd, ns, y, v)) -> Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a => b => Pl.Begin(w, a, b), n, n, tp, r, True{}, dd, ns, y, v):
  %Equal.sym(Maybe<&2, Nat>, tp, tq, e) : Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a => b => Pl.Begin(w, a, b), n, n, _, r, True{}, dd, ns, y, v)
  s

# there was a choice
def more.at(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, tq: Maybe<&2, Nat>, +cs: List<&2, Ne.Choice>, +m: Nat, +k: Nat, +ek: {Bd.most(Hl.top()) == k : Nat}, +r: Ro.Run, +dd: Ps.Dues, +ns: Bo.Names, +y: Ne.Both<A, B>, +v: Ro.Talk, +j: Nat, +q: Nat, h: St.Fewer(Some{j}, tq), ec: {Ne.Both.choices(~A, ~B, y) == cs : List<&2, Ne.Choice>},
  s: Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a1 => b1 => Pl.Begin(w, a1, b1), m, m, tq, r, True{}, dd, ns, y, v), +le: Ps.Le(En.left(k, 1n+Nat.add(List.length(&2, Ne.Choice, cs), j), q), 1n+m)) -> Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, r, dd, ns, y, v):
  match tq h:
    case Some{+j2} +hf:
      inv.less(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, ek, r, dd, ns, y, v, j2, 1n+Nat.add(List.length(&2, Ne.Choice, cs), j), q, s, (%Equal.sym(List<&2, Ne.Choice>, Ne.Both.choices(~A, ~B, y), cs, ec) : Ps.Le(1n+Nat.add(List.length(&2, Ne.Choice, _), j2), 1n+Nat.add(List.length(&2, Ne.Choice, cs), j)); K.le.mono(List.length(&2, Ne.Choice, cs), j2, j, hf)), le)
    case None{} no:
      Empty.absurd(Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, r, dd, ns, y, v), no)

# Without a choice
# ----------------

# a message that waits leaves an outside that waits
def tell.same(o: L.Out) -> {W8.Tell.stops(St.Out.tell(o)) == Pf.Out.waits(o) : Bool}:
  match o:
    case L.Out{_, Ro.Tell{_, _, Ro.Last.go{}}}:
      {==}
    case L.Out{_, Ro.Tell{_, _, Ro.Last.ask{_}}}:
      {==}
    case L.Out{_, Ro.Tell{_, _, Ro.Last.wait{_}}}:
      {==}

def bit.mono(b: Bool, w: Bool, f: Bool, h: {Tt.so(b, w) == True{} : Bool}) -> Ps.Le(I.one_if(Bool.not(w || f)), I.one_if(Bool.not(b || f))):
  match b w f:
    case True{} False{} +g:
      K.ff(Ps.Le(I.one_if(Bool.not(g)), 0n), h)
    case True{} True{} _:
      {==}
    case False{} True{} +g:
      K.le.of_zero(I.one_if(Bool.not(g)))
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def order.mono(+n: Nat, +w: Nat, +b: Nat, +z1: Nat, +z2: Nat, h: Ps.Le(z1, z2)) -> Ps.Le(Hl.order(n, w, b, z1), Hl.order(n, w, b, z2)):
  K.le.mono(Nat.mul(w, Hl.wide(n)), Nat.add(Nat.add(b, b), z1), Nat.add(Nat.add(b, b), z2), K.le.mono(Nat.add(b, b), z1, z2, h))

# a pair that waits is not worth more
def rank.mono(+b: Bool, +w: Bool, +l: L.Link, h: {Tt.so(b, w) == True{} : Bool}) -> Ps.Le(Pf.rank(w, l), Pf.rank(b, l)):
  order.mono(Hl.top(), Tu.of(l), Hl.of(l), I.one_if(Bool.not(w || Fi.Finds(l))), I.one_if(Bool.not(b || Fi.Finds(l))), bit.mono(b, w, Fi.Finds(l), h))

# the message starts nobody
def out.runs(+l: L.Link) -> {I.s.runs(Pf.out(l), L.Who.one{}) == I.s.runs(l, L.Who.one{}) : Bool}:
  +o = {Pp.Out.link(L.Link.out_of(l, True{})) : L.Link}
  Lo.runs.eq(l, L.Link.with_gone(o, Nil{}), L.Who.one{}, On1.same(l, L.Link.with_gone(o, Nil{}), On1.then(l, o, L.Link.with_gone(o, Nil{}), On1.row.out_of(l, True{}), Us.gone.on(o))))

def or.right(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

# a fact on links and a talk, for others that are the same: a name is changed for its value where both are variables, or the kernel computes the ranks
def falls.names(+z1: L.Link, +z: L.Link, +t1: Ro.Talk, +t: Ro.Talk, +l1: L.Link, +l: L.Link, ez: {z1 == z : L.Link}, et: {t1 == t : Ro.Talk}, el: {l1 == l : L.Link},
  h: {Nat.is_lt(Pf.rank(Pf.Out.waits(L.Link.out_of(z1, True{})), Pf.out(z1)), Pf.rank(Oh.waits(t1), l1)) == True{} : Bool}) -> {Nat.is_lt(Pf.rank(Pf.Out.waits(L.Link.out_of(z, True{})), Pf.out(z)), Pf.rank(Oh.waits(t), l)) == True{} : Bool}:
  %ez : {Nat.is_lt(Pf.rank(Pf.Out.waits(L.Link.out_of(_, True{})), Pf.out(_)), Pf.rank(Oh.waits(t), l)) == True{} : Bool}
  %et : {Nat.is_lt(Pf.rank(Pf.Out.waits(L.Link.out_of(z1, True{})), Pf.out(z1)), Pf.rank(Oh.waits(_), l)) == True{} : Bool}
  %el : {Nat.is_lt(Pf.rank(Pf.Out.waits(L.Link.out_of(z1, True{})), Pf.out(z1)), Pf.rank(Oh.waits(t1), _)) == True{} : Bool}
  h

def ends.is(+x: L.Link) -> {Pf.out(Pp.Launch.link(L.Link.launch(Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})), L.Who.one{}))) == La.ends(x) : L.Link}:
  {==}

# p: the link after the row, x: the one after the acts
def rank.falls(+r: Ro.Run, +dd: Ps.Dues, +ns: Bo.Names, +t: Ro.Talk, +u: Ro.Talk, +l: L.Link, h: Pp.Heap(), +p: L.Link, hp: Pp.Heap(), +x: L.Link, hz: Pp.Heap(), +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>, st: Opens(r, ns, t, l, h), mm: St.Memo(Pp.Env{r, True{}, ns, dd}, u, p, hp),
  by: En.Between(Pp.Env{r, True{}, ns, dd}, u, Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})), hz), bz: En.Between(Pp.Env{r, True{}, ns, dd}, u, Pp.Launch.link(L.Link.launch(Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})), L.Who.one{})), hz), he: {Ro.Says.hear(ss, True{}, ns, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, eu: {Ne.Says.has_user(T.Bytes(), ss) == False{} : Bool}, +e1: {Sl.said(La.named(ss, h), L.Link.next(l, Nil{})) == p : L.Link},
  +di: La.Did.act(L.Link.act(p, L.Who.one{}), x), +hn: {I.s.runs(Pp.Launch.link(L.Link.launch(Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})), L.Who.one{})), L.Who.one{}) == False{} : Bool}) -> {Nat.is_lt(Pf.rank(Pf.Out.waits(L.Link.out_of(Pp.Launch.link(L.Link.launch(Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})), L.Who.one{})), True{})), Pf.out(Pp.Launch.link(L.Link.launch(Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})), L.Who.one{})))), Pf.rank(Oh.waits(t), l)) == True{} : Bool}:
  match h hp hz st mm by bz:
    case Ne.Heap{+nm, +hb} Ne.Heap{+nm1, +hb1} Ne.Heap{+nm2, +hb2} Tuple{+d, Tuple{+g, Tuple{+z, Tuple{+o, Tuple{+a, Tuple{+b, s}}}}}} Tuple{Tuple{+d1, Tuple{+g1, Tuple{+z1, Tuple{+o1, Tuple{+a1, Tuple{+b1, s1}}}}}}, sg} Tuple{+d2, Tuple{+g2, Tuple{+z2, Tuple{+o2, Tuple{+a2, Tuple{+b2, s2}}}}}} Tuple{+d3, Tuple{+g3, Tuple{+z3, Tuple{+o3, Tuple{+a3, Tuple{+b3, s3}}}}}}:
      +y = {Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})) : L.Link}
      falls.names(Pf.l0(R.Fix{r, True{}, u, Pp.Launch.link(L.Link.launch(y, L.Who.one{})), L.Who.out{}, d3, g3, z3, o3, ns, nm2, hb2}), Pp.Launch.link(L.Link.launch(y, L.Who.one{})), R.Fix.t(R.Fix{r, True{}, t, l, L.Who.out{}, d, g, z, o, ns, nm, hb}), t, Pf.l0(R.Fix{r, True{}, t, l, L.Who.out{}, d, g, z, o, ns, nm, hb}), l, {==}, {==}, {==},
        Pf.falls(Unit{})(R.Fix{r, True{}, t, l, L.Who.out{}, d, g, z, o, ns, nm, hb})(R.Fix{r, True{}, u, p, L.Who.out{}, d1, g1, z1, o1, ns, nm1, hb1})(x)(R.Fix{r, True{}, u, y, L.Who.out{}, d2, g2, z2, o2, ns, nm2, hb2})(R.Fix{r, True{}, u, Pp.Launch.link(L.Link.launch(y, L.Who.one{})), L.Who.out{}, d3, g3, z3, o3, ns, nm2, hb2})(a)(b)(a1)(b1)(a2)(b2)(a3)(b3)(ss)(s)(
        (%Equal.sym(Maybe<&2, Ro.Heard>, Ro.Says.hear(ss, True{}, ns, t), Some{Ro.Heard{u, cl}}, he) : {Maybe.is_some(&2, Ro.Heard, _) == True{} : Bool}; {==}))(eu)(e1)({==})(s1)(sg)(di)({==})({==})(s2)(En.launch.no(y, hn))({==})({==})(s3)(hn))

# LAW: main did not run and is not taken, and then the link is worth less
def ends.falls(+k0: Bool, +r: Ro.Run, +dd: Ps.Dues, +ns: Bo.Names, +t: Ro.Talk, +u: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +p: L.Link, +hp: Pp.Heap(), +x: L.Link, +hz: Pp.Heap(), +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>, +v: Ro.Talk, st: Opens(r, ns, t, l, h), mm: St.Memo(Pp.Env{r, True{}, ns, dd}, u, p, hp),
  en: St.Ended(Pp.Env{r, True{}, ns, dd}, u, L.Link.clean(x), hz, True{}, v), he: {Ro.Says.hear(ss, True{}, ns, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, eu: {Ne.Says.has_user(T.Bytes(), ss) == False{} : Bool}, +e1: {Sl.said(La.named(ss, h), L.Link.next(l, Nil{})) == p : L.Link},
  +di: La.Did.act(L.Link.act(p, L.Who.one{}), x), +hk: {I.s.runs(Pp.Launch.link(L.Link.launch(Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})), L.Who.one{})), L.Who.one{}) == k0 : Bool}) -> {I.s.runs(La.ends(x), L.Who.one{}) || Nat.is_lt(Pf.rank(Oh.waits(v), La.ends(x)), Pf.rank(Oh.waits(t), l)) == True{} : Bool}:
  match k0 en:
    case True{} _:
      %Equal.sym(Bool, I.s.runs(La.ends(x), L.Who.one{}), True{}, Equal.trans(Bool, I.s.runs(La.ends(x), L.Who.one{}), I.s.runs(Pp.Launch.link(L.Link.launch(Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})), L.Who.one{})), L.Who.one{}), True{}, out.runs(Pp.Launch.link(L.Link.launch(Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})), L.Who.one{}))), hk)) : {_ || Nat.is_lt(Pf.rank(Oh.waits(v), La.ends(x)), Pf.rank(Oh.waits(t), l)) == True{} : Bool}
      {==}
    case False{} Tuple{by, Tuple{bz, wv}}:
      +o = {L.Link.out_of(Pp.Launch.link(L.Link.launch(Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})), L.Who.one{})), True{}) : L.Out}
      +n = {La.ends(x) : L.Link}
      or.right(I.s.runs(n, L.Who.one{}), Nat.is_lt(Pf.rank(Oh.waits(v), n), Pf.rank(Oh.waits(t), l)),
        K.le.lt.lt(Pf.rank(Oh.waits(v), n), Pf.rank(Pf.Out.waits(o), n), Pf.rank(Oh.waits(t), l), rank.mono(Pf.Out.waits(o), Oh.waits(v), n, (%tell.same(o) : {Tt.so(_, Oh.waits(v)) == True{} : Bool}; wv)),
          (%ends.is(x) : {Nat.is_lt(Pf.rank(Pf.Out.waits(o), _), Pf.rank(Oh.waits(t), l)) == True{} : Bool};
            rank.falls(r, dd, ns, t, u, l, h, p, hp, x, hz, ss, cl, st, mm, by, bz, he, eu, e1, di, hk))))

def inv.link(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +m: Nat, +k: Nat, +ek: {Bd.most(Hl.top()) == k : Nat}, +r: Ro.Run, +dd: Ps.Dues, +ns: Bo.Names, +t: Ro.Talk, +u: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +y: Ne.Both<A, B>, +v: Ro.Talk, +j: Nat, +p: L.Link, +hp: Pp.Heap(), +x: L.Link, +hz: Pp.Heap(), +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>, ec: {Ne.Both.choices(~A, ~B, y) == Nil{} : List<&2, Ne.Choice>}, el: {Ne.Both.link(~A, ~B, y) == La.ends(x) : L.Link}, hr: {I.s.runs(l, L.Who.one{}) == False{} : Bool},
  hf: {I.s.runs(La.ends(x), L.Who.one{}) || Nat.is_lt(Pf.rank(Oh.waits(v), La.ends(x)), Pf.rank(Oh.waits(t), l)) == True{} : Bool}, s: Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a1 => b1 => Pl.Begin(w, a1, b1), m, m, Some{j}, r, True{}, dd, ns, y, v), le: Ps.Le(Phi(k, Nil{}, j, Oh.waits(t), l), 1n+m)) -> Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, r, dd, ns, y, v):
  +n = {La.ends(x) : L.Link}
  +w = {Oh.waits(v) : Bool}
  +q = {Pf.rank(Oh.waits(t), l) : Nat}
  Tuple{j, Tuple{s, (%Equal.sym(List<&2, Ne.Choice>, Ne.Both.choices(~A, ~B, y), Nil{}, ec) : Ps.Le(Phi(k, _, j, w, Ne.Both.link(~A, ~B, y)), m);
    %Equal.sym(L.Link, Ne.Both.link(~A, ~B, y), n, el) : Ps.Le(Phi(k, Nil{}, j, w, _), m);
    K.le.trans(1n+Phi(k, Nil{}, j, w, n), En.left(k, j, 2n+q), 1n+m, En.left.link(k, j, En.mark(I.s.runs(n, L.Who.one{}), Pf.rank(w, n)), 2n+q, En.mark.falls(I.s.runs(n, L.Who.one{}), Pf.rank(w, n), q, hf)),
      (%hr : Ps.Le(En.left(k, j, En.mark(_, q)), 1n+m); le)))}}

def prev.less(j: Nat, h: Ps.Le(1n, j)) -> Ps.Le(1n+St.prev(j), j):
  match j:
    case 0n:
      h
    case 1n+(+i):
      K.le.refl(1n+i)

def last.link(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +tq: Maybe<&2, Nat>, -kb: L.Acting, +m: Nat, +k: Nat, +ek: {Bd.most(Hl.top()) == k : Nat}, +r: Ro.Run, +dd: Ps.Dues, +ns: Bo.Names, +t: Ro.Talk, +u: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +y: Ne.Both<A, B>, +v: Ro.Talk, +j: Nat, +p: L.Link, +hp: Pp.Heap(), +x: L.Link, +hz: Pp.Heap(), +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>,
  ea: {L.Link.act(p, L.Who.one{}) == kb : L.Acting}, eo: {En.is.one(kb) == False{} : Bool}, et: {Some{j} == tq : Maybe<&2, Nat>}, di: La.Did.act(L.Link.act(p, L.Who.one{}), x), +eu: {Ne.Says.has_user(T.Bytes(), ss) == False{} : Bool},
  +e1: {Sl.said(La.named(ss, h), L.Link.next(l, Nil{})) == p : L.Link}, +er: {I.s.runs(p, L.Who.one{}) == I.s.runs(l, L.Who.one{}) : Bool}, +hj: Ps.Le(1n, j),
  +st: Opens(r, ns, t, l, h), +mm: St.Memo(Pp.Env{r, True{}, ns, dd}, u, p, hp), +he: {Ro.Says.hear(ss, True{}, ns, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, +ec: {Ne.Both.choices(~A, ~B, y) == Nil{} : List<&2, Ne.Choice>}, +el: {Ne.Both.link(~A, ~B, y) == La.ends(x) : L.Link}, +en: St.Ended(Pp.Env{r, True{}, ns, dd}, u, L.Link.clean(x), hz, True{}, v), s: Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a1 => b1 => Pl.Begin(w, a1, b1), m, m, tq, r, True{}, dd, ns, y, v), +le: Ps.Le(Phi(k, Nil{}, j, Oh.waits(t), l), 1n+m)) -> Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, r, dd, ns, y, v):
  +hr = {(%er : {_ == False{} : Bool}; En.act.runs(p, Equal.trans(Bool, En.is.one(L.Link.act(p, L.Who.one{})), En.is.one(kb), False{}, Equal.cong(L.Acting, Bool, k1 => En.is.one(k1), L.Link.act(p, L.Who.one{}), kb, ea), eo))) : {I.s.runs(l, L.Who.one{}) == False{} : Bool}}
  inv.link(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, ek, r, dd, ns, t, u, l, h, y, v, j, p, hp, x, hz, ss, cl, ec, el, hr, ends.falls(I.s.runs(Pp.Launch.link(L.Link.launch(Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})), L.Who.one{})), L.Who.one{}), r, dd, ns, t, u, l, h, p, hp, x, hz, ss, cl, v, st, mm, en, he, eu, e1, di, {==}), to.top(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, Some{j}, tq, r, dd, ns, y, v, et, s), le)

# the row has no word of the user. ka: the act
def last.act(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ka: L.Acting, +tq: Maybe<&2, Nat>, +m: Nat, +k: Nat, +ek: {Bd.most(Hl.top()) == k : Nat}, +r: Ro.Run, +dd: Ps.Dues, +ns: Bo.Names, +t: Ro.Talk, +u: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +y: Ne.Both<A, B>, +v: Ro.Talk, +j: Nat, +p: L.Link, +hp: Pp.Heap(), +x: L.Link, +hz: Pp.Heap(), +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>,
  +ea: {L.Link.act(p, L.Who.one{}) == ka : L.Acting}, g: St.Went.act(ka, Some{j}, tq, x), +eu: {Ne.Says.has_user(T.Bytes(), ss) == False{} : Bool}, +e1: {Sl.said(La.named(ss, h), L.Link.next(l, Nil{})) == p : L.Link}, +er: {I.s.runs(p, L.Who.one{}) == I.s.runs(l, L.Who.one{}) : Bool}, +hj: Ps.Le(1n, j),
  +st: Opens(r, ns, t, l, h), +mm: St.Memo(Pp.Env{r, True{}, ns, dd}, u, p, hp), +he: {Ro.Says.hear(ss, True{}, ns, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, +ec: {Ne.Both.choices(~A, ~B, y) == Nil{} : List<&2, Ne.Choice>}, +el: {Ne.Both.link(~A, ~B, y) == La.ends(x) : L.Link}, +en: St.Ended(Pp.Env{r, True{}, ns, dd}, u, L.Link.clean(x), hz, True{}, v), s: Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a1 => b1 => Pl.Begin(w, a1, b1), m, m, tq, r, True{}, dd, ns, y, v), +le: Ps.Le(Phi(k, Nil{}, j, Oh.waits(t), l), 1n+m)) -> Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, r, dd, ns, y, v):
  match ka g:
    case L.Acting{_, L.Act.take{L.Who.one{}}} e:
      inv.less(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, ek, r, dd, ns, y, v, St.prev(j), j, En.mark(I.s.runs(l, L.Who.one{}), Pf.rank(Oh.waits(t), l)), to.top(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, Some{St.prev(j)}, tq, r, dd, ns, y, v, e, s),
        (%Equal.sym(List<&2, Ne.Choice>, Ne.Both.choices(~A, ~B, y), Nil{}, ec) : Ps.Le(1n+Nat.add(List.length(&2, Ne.Choice, _), St.prev(j)), j); prev.less(j, hj)), le)
    case L.Acting{_, L.Act.take{L.Who.out{}}} no:
      Empty.absurd(Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, r, dd, ns, y, v), no)
    case L.Acting{+la, L.Act.take{L.Who.two{}}} Tuple{+et, +dd1}:
      last.link(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, tq, L.Acting{la, L.Act.take{L.Who.two{}}}, m, k, ek, r, dd, ns, t, u, l, h, y, v, j, p, hp, x, hz, ss, cl, ea, {==}, et, (%Equal.sym(L.Acting, L.Link.act(p, L.Who.one{}), L.Acting{la, L.Act.take{L.Who.two{}}}, ea) : La.Did.act(_, x); dd1), eu, e1, er, hj, st, mm, he, ec, el, en, s, le)
    case L.Acting{+la, L.Act.wake{+c}} Tuple{+et, +dd1}:
      last.link(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, tq, L.Acting{la, L.Act.wake{c}}, m, k, ek, r, dd, ns, t, u, l, h, y, v, j, p, hp, x, hz, ss, cl, ea, {==}, et, (%Equal.sym(L.Acting, L.Link.act(p, L.Who.one{}), L.Acting{la, L.Act.wake{c}}, ea) : La.Did.act(_, x); dd1), eu, e1, er, hj, st, mm, he, ec, el, en, s, le)
    case L.Acting{+la, L.Act.idle{}} Tuple{+et, +dd1}:
      last.link(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, tq, L.Acting{la, L.Act.idle{}}, m, k, ek, r, dd, ns, t, u, l, h, y, v, j, p, hp, x, hz, ss, cl, ea, {==}, et, (%Equal.sym(L.Acting, L.Link.act(p, L.Who.one{}), L.Acting{la, L.Act.idle{}}, ea) : La.Did.act(_, x); dd1), eu, e1, er, hj, st, mm, he, ec, el, en, s, le)

def runs.no(+ss: List<&2, Ro.Say<T.Bytes()>>, +ns: Bo.Names, +r: Ro.Run, +t: Ro.Talk, +l: L.Link, h: Pp.Heap(), +u: Ro.Heard, st: Opens(r, ns, t, l, h), he: {Ro.Says.hear(ss, True{}, ns, t) == Some{u} : Maybe<&2, Ro.Heard>}, eu: {Ne.Says.has_user(T.Bytes(), ss) == True{} : Bool}) -> {I.s.runs(l, L.Who.one{}) == False{} : Bool}:
  match h st:
    case Ne.Heap{_, _} Tuple{+d, Tuple{+g, Tuple{+z, Tuple{+o, Tuple{+a, Tuple{+b, Tuple{_, Tuple{_, ak}}}}}}}}:
      En.not.true(I.s.runs(l, L.Who.one{}), hr => Equal.trans(Bool, True{}, Ne.Says.has_user(T.Bytes(), ss), False{}, Equal.sym(Bool, Ne.Says.has_user(T.Bytes(), ss), True{}, eu), En.user.none(ss, ns, t, u, En.runs.quiet(l, a, t, ak, hr), he)))

def last.at(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +tq: Maybe<&2, Nat>, +m: Nat, +k: Nat, +ek: {Bd.most(Hl.top()) == k : Nat}, +r: Ro.Run, +dd: Ps.Dues, +ns: Bo.Names, +t: Ro.Talk, +u: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +y: Ne.Both<A, B>, +v: Ro.Talk, +j: Nat, +p: L.Link, +hp: Pp.Heap(), +z: Ne.Both<A, B>, +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>, g: St.Went.act(L.Link.act(p, L.Who.one{}), Some{j}, tq, Ne.Both.link(~A, ~B, z)), e1: {Sl.said(La.named(ss, h), L.Link.next(l, Nil{})) == p : L.Link}, eu: {Ne.Says.has_user(T.Bytes(), ss) == False{} : Bool},
  er: {I.s.runs(p, L.Who.one{}) == I.s.runs(l, L.Who.one{}) : Bool}, hj: Ps.Le(1n, j), st: Opens(r, ns, t, l, h), mc: K.P2(St.Memo(Pp.Env{r, True{}, ns, dd}, u, p, hp), {Ne.Both.choices(~A, ~B, z) == Nil{} : List<&2, Ne.Choice>}), he: {Ro.Says.hear(ss, True{}, ns, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, q: K.P2({Ne.Both.link(~A, ~B, y) == La.ends(Ne.Both.link(~A, ~B, z)) : L.Link}, {Ne.Both.choices(~A, ~B, y) == Ne.Both.choices(~A, ~B, z) : List<&2, Ne.Choice>}), en: St.Ended(Pp.Env{r, True{}, ns, dd}, u, L.Link.clean(Ne.Both.link(~A, ~B, z)), Ne.Both.heap(~A, ~B, z), True{}, v), s: Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a1 => b1 => Pl.Begin(w, a1, b1), m, m, tq, r, True{}, dd, ns, y, v), le: Ps.Le(Phi(k, Nil{}, j, Oh.waits(t), l), 1n+m)) -> Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, r, dd, ns, y, v):
  match mc q:
    case Tuple{+m1, +m2} Tuple{+q1, +q2}:
      last.act(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, L.Link.act(p, L.Who.one{}), tq, m, k, ek, r, dd, ns, t, u, l, h, y, v, j, p, hp, Ne.Both.link(~A, ~B, z), Ne.Both.heap(~A, ~B, z), ss, cl, {==}, g, eu, e1, er, hj, st, m1, he, Equal.trans(List<&2, Ne.Choice>, Ne.Both.choices(~A, ~B, y), Ne.Both.choices(~A, ~B, z), Nil{}, q2, m2), q1, en, s, le)

# the row has the word of the user, so nobody is taken, and main starts
def user.runs(+r: Ro.Run, +dd: Ps.Dues, +ns: Bo.Names, +t: Ro.Talk, +u: Ro.Talk, +l: L.Link, h: Pp.Heap(), +p: L.Link, hp: Pp.Heap(), +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>, st: Opens(r, ns, t, l, h), mm: St.Memo(Pp.Env{r, True{}, ns, dd}, u, p, hp), hr: {I.s.runs(l, L.Who.one{}) == False{} : Bool},
  he: {Ro.Says.hear(ss, True{}, ns, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, eu: {Ne.Says.has_user(T.Bytes(), ss) == True{} : Bool}, +e1: {Sl.said(La.named(ss, h), L.Link.next(l, Nil{})) == p : L.Link}) -> {I.s.runs(La.ends(p), L.Who.one{}) == True{} : Bool}:
  match h hp st mm:
    case Ne.Heap{+nm, +hb} Ne.Heap{+nm1, +hb1} Tuple{+d, Tuple{+g, Tuple{+z, Tuple{+o, Tuple{+a, Tuple{+b, s}}}}}} Tuple{Tuple{+d1, Tuple{+g1, Tuple{+z1, Tuple{+o1, Tuple{+a1, Tuple{+b1, s1}}}}}}, _}:
      Us.proven(Unit{})(R.Fix{r, True{}, t, l, L.Who.out{}, d, g, z, o, ns, nm, hb})(R.Fix{r, True{}, u, p, L.Who.out{}, d1, g1, z1, o1, ns, nm1, hb1})(a)(b)(a1)(b1)(ss)(cl)({==})(s)(hr)(he)(eu)(e1)({==})(s1)

def or.left(a: Bool, -b: Bool, h: {a == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff({b == True{} : Bool}, h)

def last.user(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +tq: Maybe<&2, Nat>, +m: Nat, +k: Nat, +ek: {Bd.most(Hl.top()) == k : Nat}, +r: Ro.Run, +dd: Ps.Dues, +ns: Bo.Names, +t: Ro.Talk, +u: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +y: Ne.Both<A, B>, +v: Ro.Talk, +j: Nat, +p: L.Link, +hp: Pp.Heap(), +z: Ne.Both<A, B>, +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>, g: St.Went(Nil{}, p, Some{j}, tq, Ne.Both.link(~A, ~B, z)), +eu: {Ne.Says.has_user(T.Bytes(), ss) == True{} : Bool}, +e1: {Sl.said(La.named(ss, h), L.Link.next(l, Nil{})) == p : L.Link},
  +st: Opens(r, ns, t, l, h), mc: K.P2(St.Memo(Pp.Env{r, True{}, ns, dd}, u, p, hp), {Ne.Both.choices(~A, ~B, z) == Nil{} : List<&2, Ne.Choice>}), +he: {Ro.Says.hear(ss, True{}, ns, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, q: K.P2({Ne.Both.link(~A, ~B, y) == La.ends(Ne.Both.link(~A, ~B, z)) : L.Link}, {Ne.Both.choices(~A, ~B, y) == Ne.Both.choices(~A, ~B, z) : List<&2, Ne.Choice>}), s: Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a1 => b1 => Pl.Begin(w, a1, b1), m, m, tq, r, True{}, dd, ns, y, v), le: Ps.Le(Phi(k, Nil{}, j, Oh.waits(t), l), 1n+m)) -> Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, r, dd, ns, y, v):
  match g mc q:
    case Tuple{+et, +ed} Tuple{+m1, +m2} Tuple{+q1, +q2}:
      +hr = {runs.no(ss, ns, r, t, l, h, Ro.Heard{u, cl}, st, he, eu) : {I.s.runs(l, L.Who.one{}) == False{} : Bool}}
      +n = {La.ends(Ne.Both.link(~A, ~B, z)) : L.Link}
      inv.link(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, ek, r, dd, ns, t, u, l, h, y, v, j, p, hp, Ne.Both.link(~A, ~B, z), Ne.Both.heap(~A, ~B, z), ss, cl, Equal.trans(List<&2, Ne.Choice>, Ne.Both.choices(~A, ~B, y), Ne.Both.choices(~A, ~B, z), Nil{}, q2, m2), q1, hr, or.left(I.s.runs(n, L.Who.one{}), Nat.is_lt(Pf.rank(Oh.waits(v), n), Pf.rank(Oh.waits(t), l)), (%ed : {I.s.runs(La.ends(_), L.Who.one{}) == True{} : Bool}; user.runs(r, dd, ns, t, u, l, h, p, hp, ss, cl, st, m1, hr, he, eu, e1))), to.top(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, Some{j}, tq, r, dd, ns, y, v, et, s), le)

def rest.more(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +hu: Bool, +ts: List<&2, Ne.Take>, +ps0: List<&2, L.Who>, +es: List<&2, Ne.Evict>, +rest: List<&2, Ne.Choice>, +h1: Ne.Heap<T.Bytes()>, +s1: List<&2, Ro.Say<L.Body>>, +m: Nat, +k: Nat, +ek: {Bd.most(Hl.top()) == k : Nat}, +r: Ro.Run, +dd: Ps.Dues, +ns: Bo.Names, +t: Ro.Talk, +u: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +xa: Ne.Held, +xb: Ne.Held, +c0: List<&2, Ne.Choice>, +j: Nat, +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>,
  +eu: {Ne.Says.has_user(T.Bytes(), ss) == hu : Bool}, +ew: {La.named(ss, h) == Ne.Says{h1, s1} : Ne.Says<T.Bytes()>}, +hj: Ps.Le(1n, j), +st: Opens(r, ns, t, l, h), +he: {Ro.Says.hear(ss, True{}, ns, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, +le: Ps.Le(Phi(k, Con{Ne.Choice{ts, ps0, es}, rest}, j, Oh.waits(t), l), 1n+m)) ->
  St.Rest(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, Ne.Next.of(Con{Ne.Choice{ts, ps0, es}, rest}, hu), m, Some{j}, y => v => Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, r, dd, ns, y, v), Pp.Env{r, True{}, ns, dd}, u, Ne.Says{h1, s1}, Ne.Both{a, b, l, h, xa, xb, c0}):
  +tq => +z => +g => s => En.split(St.Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+m, m, tq, rest, St.Memo(Pp.Env{r, True{}, ns, dd}, u, L.Link.says(s1, L.Link.next(l, ps0)), h1), Pp.Env{r, True{}, ns, dd}, u, z), K.P2(W.Unless(St.full(Ne.Both.link(~A, ~B, z), Ne.Both.heap(~A, ~B, z)), St.Memo(Pp.Env{r, True{}, ns, dd}, u, L.Link.says(s1, L.Link.next(l, ps0)), h1)), {Ne.Both.choices(~A, ~B, z) == rest : List<&2, Ne.Choice>}), St.Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+m, m, tq, rest, St.Memo(Pp.Env{r, True{}, ns, dd}, u, L.Link.says(s1, L.Link.next(l, ps0)), h1), Pp.Env{r, True{}, ns, dd}, u, z) & ({St.full(L.Link.clean(Ne.Evicts.give_up(es, Ne.Both.link(~A, ~B, z))), Ne.Both.heap(~A, ~B, z)) == False{} : Bool} -> St.Fin(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, tq, y => v => Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, r, dd, ns, y, v), Pp.Env{r, True{}, ns, dd}, La.closing(L.Link.clean(Ne.Evicts.give_up(es, Ne.Both.link(~A, ~B, z))), False{}), Ne.Both.choices(~A, ~B, z), v => St.Ended(Pp.Env{r, True{}, ns, dd}, u, L.Link.clean(Ne.Evicts.give_up(es, Ne.Both.link(~A, ~B, z))), Ne.Both.heap(~A, ~B, z), False{}, v))), known.of(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+m, m, tq, rest, St.Memo(Pp.Env{r, True{}, ns, dd}, u, L.Link.says(s1, L.Link.next(l, ps0)), h1), Pp.Env{r, True{}, ns, dd}, u, z, s), s1a => +mc => Tuple{s1a, _ => +y => +v => +q => +en => s2 =>
    more.at(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, tq, rest, m, k, ek, r, dd, ns, y, v, j, En.mark(I.s.runs(l, L.Who.one{}), Pf.rank(Oh.waits(t), l)), St.went.fewer(ts, L.Link.says(s1, L.Link.next(l, ps0)), Some{j}, tq, Ne.Both.link(~A, ~B, z), g),
    Equal.trans(List<&2, Ne.Choice>, Ne.Both.choices(~A, ~B, y), Ne.Both.choices(~A, ~B, z), rest, K.p2.snd({Ne.Both.link(~A, ~B, y) == La.closing(L.Link.clean(Ne.Evicts.give_up(es, Ne.Both.link(~A, ~B, z))), False{}) : L.Link}, {Ne.Both.choices(~A, ~B, y) == Ne.Both.choices(~A, ~B, z) : List<&2, Ne.Choice>}, q), K.p2.snd(W.Unless(St.full(Ne.Both.link(~A, ~B, z), Ne.Both.heap(~A, ~B, z)), St.Memo(Pp.Env{r, True{}, ns, dd}, u, L.Link.says(s1, L.Link.next(l, ps0)), h1)), {Ne.Both.choices(~A, ~B, z) == rest : List<&2, Ne.Choice>}, mc)), s2, le)})

def rest.user(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +h1: Ne.Heap<T.Bytes()>, +s1: List<&2, Ro.Say<L.Body>>, +m: Nat, +k: Nat, +ek: {Bd.most(Hl.top()) == k : Nat}, +r: Ro.Run, +dd: Ps.Dues, +ns: Bo.Names, +t: Ro.Talk, +u: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +xa: Ne.Held, +xb: Ne.Held, +c0: List<&2, Ne.Choice>, +j: Nat, +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>,
  +eu: {Ne.Says.has_user(T.Bytes(), ss) == True{} : Bool}, +ew: {La.named(ss, h) == Ne.Says{h1, s1} : Ne.Says<T.Bytes()>}, +hj: Ps.Le(1n, j), +st: Opens(r, ns, t, l, h), +he: {Ro.Says.hear(ss, True{}, ns, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, +le: Ps.Le(Phi(k, Nil{}, j, Oh.waits(t), l), 1n+m)) ->
  St.Rest(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, Ne.Next.of(Nil{}, True{}), m, Some{j}, y => v => Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, r, dd, ns, y, v), Pp.Env{r, True{}, ns, dd}, u, Ne.Says{h1, s1}, Ne.Both{a, b, l, h, xa, xb, c0}):
  +tq => +z => +g => s => En.split(St.Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+m, m, tq, Nil{}, St.Memo(Pp.Env{r, True{}, ns, dd}, u, L.Link.says(s1, L.Link.next(l, Nil{})), h1), Pp.Env{r, True{}, ns, dd}, u, z), K.P2(W.Unless(St.full(Ne.Both.link(~A, ~B, z), Ne.Both.heap(~A, ~B, z)), St.Memo(Pp.Env{r, True{}, ns, dd}, u, L.Link.says(s1, L.Link.next(l, Nil{})), h1)), {Ne.Both.choices(~A, ~B, z) == Nil{} : List<&2, Ne.Choice>}), St.Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+m, m, tq, Nil{}, St.Memo(Pp.Env{r, True{}, ns, dd}, u, L.Link.says(s1, L.Link.next(l, Nil{})), h1), Pp.Env{r, True{}, ns, dd}, u, z) & ({St.full(L.Link.clean(Ne.Evicts.give_up(Nil{}, Ne.Both.link(~A, ~B, z))), Ne.Both.heap(~A, ~B, z)) == False{} : Bool} -> St.Fin(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, tq, y => v => Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, r, dd, ns, y, v), Pp.Env{r, True{}, ns, dd}, La.closing(L.Link.clean(Ne.Evicts.give_up(Nil{}, Ne.Both.link(~A, ~B, z))), True{}), Ne.Both.choices(~A, ~B, z), v => St.Ended(Pp.Env{r, True{}, ns, dd}, u, L.Link.clean(Ne.Evicts.give_up(Nil{}, Ne.Both.link(~A, ~B, z))), Ne.Both.heap(~A, ~B, z), True{}, v))), known.of(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+m, m, tq, Nil{}, St.Memo(Pp.Env{r, True{}, ns, dd}, u, L.Link.says(s1, L.Link.next(l, Nil{})), h1), Pp.Env{r, True{}, ns, dd}, u, z, s), s1a => +mc => Tuple{s1a, ef => +y => +v => +q => +en => s2 =>
    last.user(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, tq, m, k, ek, r, dd, ns, t, u, l, h, y, v, j, L.Link.says(s1, L.Link.next(l, Nil{})), h1, z, ss, cl, g, eu, (%Equal.sym(Ne.Says<T.Bytes()>, La.named(ss, h), Ne.Says{h1, s1}, ew) : {Sl.said(_, L.Link.next(l, Nil{})) == L.Link.says(s1, L.Link.next(l, Nil{})) : L.Link}; {==}), st, mid.open(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, St.Memo(Pp.Env{r, True{}, ns, dd}, u, L.Link.says(s1, L.Link.next(l, Nil{})), h1), Ne.Both.link(~A, ~B, z), Ne.Both.heap(~A, ~B, z), {Ne.Both.choices(~A, ~B, z) == Nil{} : List<&2, Ne.Choice>}, mc, ef), he, q, s2, le)})

def rest.last(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +h1: Ne.Heap<T.Bytes()>, +s1: List<&2, Ro.Say<L.Body>>, +m: Nat, +k: Nat, +ek: {Bd.most(Hl.top()) == k : Nat}, +r: Ro.Run, +dd: Ps.Dues, +ns: Bo.Names, +t: Ro.Talk, +u: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +xa: Ne.Held, +xb: Ne.Held, +c0: List<&2, Ne.Choice>, +j: Nat, +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>,
  +eu: {Ne.Says.has_user(T.Bytes(), ss) == False{} : Bool}, +ew: {La.named(ss, h) == Ne.Says{h1, s1} : Ne.Says<T.Bytes()>}, +hj: Ps.Le(1n, j), +st: Opens(r, ns, t, l, h), +he: {Ro.Says.hear(ss, True{}, ns, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, +le: Ps.Le(Phi(k, Nil{}, j, Oh.waits(t), l), 1n+m)) ->
  St.Rest(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, Ne.Next.of(Nil{}, False{}), m, Some{j}, y => v => Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, r, dd, ns, y, v), Pp.Env{r, True{}, ns, dd}, u, Ne.Says{h1, s1}, Ne.Both{a, b, l, h, xa, xb, c0}):
  +tq => +z => +g => s => En.split(St.Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+m, m, tq, Nil{}, St.Memo(Pp.Env{r, True{}, ns, dd}, u, L.Link.says(s1, L.Link.next(l, Nil{})), h1), Pp.Env{r, True{}, ns, dd}, u, z), K.P2(W.Unless(St.full(Ne.Both.link(~A, ~B, z), Ne.Both.heap(~A, ~B, z)), St.Memo(Pp.Env{r, True{}, ns, dd}, u, L.Link.says(s1, L.Link.next(l, Nil{})), h1)), {Ne.Both.choices(~A, ~B, z) == Nil{} : List<&2, Ne.Choice>}), St.Known(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+m, m, tq, Nil{}, St.Memo(Pp.Env{r, True{}, ns, dd}, u, L.Link.says(s1, L.Link.next(l, Nil{})), h1), Pp.Env{r, True{}, ns, dd}, u, z) & ({St.full(L.Link.clean(Ne.Evicts.give_up(Nil{}, Ne.Both.link(~A, ~B, z))), Ne.Both.heap(~A, ~B, z)) == False{} : Bool} -> St.Fin(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, tq, y => v => Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, r, dd, ns, y, v), Pp.Env{r, True{}, ns, dd}, La.closing(L.Link.clean(Ne.Evicts.give_up(Nil{}, Ne.Both.link(~A, ~B, z))), True{}), Ne.Both.choices(~A, ~B, z), v => St.Ended(Pp.Env{r, True{}, ns, dd}, u, L.Link.clean(Ne.Evicts.give_up(Nil{}, Ne.Both.link(~A, ~B, z))), Ne.Both.heap(~A, ~B, z), True{}, v))), known.of(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+m, m, tq, Nil{}, St.Memo(Pp.Env{r, True{}, ns, dd}, u, L.Link.says(s1, L.Link.next(l, Nil{})), h1), Pp.Env{r, True{}, ns, dd}, u, z, s), s1a => +mc => Tuple{s1a, ef => +y => +v => +q => +en => s2 =>
    last.at(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, tq, m, k, ek, r, dd, ns, t, u, l, h, y, v, j, L.Link.says(s1, L.Link.next(l, Nil{})), h1, z, ss, cl, g, (%Equal.sym(Ne.Says<T.Bytes()>, La.named(ss, h), Ne.Says{h1, s1}, ew) : {Sl.said(_, L.Link.next(l, Nil{})) == L.Link.says(s1, L.Link.next(l, Nil{})) : L.Link}; {==}), eu,
      St.flags.runs(l, L.Link.says(s1, L.Link.next(l, Nil{})), L.Who.one{}, St.calm.one(l, L.Link.says(s1, L.Link.next(l, Nil{})), St.p.hear.calm(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b)(l)(s1)(Nil{}))), hj, st, mid.open(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, St.Memo(Pp.Env{r, True{}, ns, dd}, u, L.Link.says(s1, L.Link.next(l, Nil{})), h1), Ne.Both.link(~A, ~B, z), Ne.Both.heap(~A, ~B, z), {Ne.Both.choices(~A, ~B, z) == Nil{} : List<&2, Ne.Choice>}, mc, ef), he, q, en, s2, le)})

# LAW: what the pair does after its takes, for a main pair with a due
def rest.at(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, cs: List<&2, Ne.Choice>, hu: Bool, w: Ne.Says<T.Bytes()>, +m: Nat, +k: Nat, +ek: {Bd.most(Hl.top()) == k : Nat}, +r: Ro.Run, +dd: Ps.Dues, +ns: Bo.Names, +t: Ro.Talk, +u: Ro.Talk, +a: A, +b: B, +l: L.Link, +h: Pp.Heap(), +xa: Ne.Held, +xb: Ne.Held, +c0: List<&2, Ne.Choice>, +j: Nat, +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>,
  +eu: {Ne.Says.has_user(T.Bytes(), ss) == hu : Bool}, +ew: {La.named(ss, h) == w : Ne.Says<T.Bytes()>}, +hj: Ps.Le(1n, j), +st: Opens(r, ns, t, l, h), +he: {Ro.Says.hear(ss, True{}, ns, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, +le: Ps.Le(Phi(k, cs, j, Oh.waits(t), l), 1n+m)) ->
  St.Rest(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, Ne.Next.of(cs, hu), m, Some{j}, y => v => Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, r, dd, ns, y, v), Pp.Env{r, True{}, ns, dd}, u, w, Ne.Both{a, b, l, h, xa, xb, c0}):
  match cs hu w:
    case Con{Ne.Choice{+ts, +ps0, +es}, +rest} True{} Ne.Says{+h1, +s1}:
      rest.more(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, True{}, ts, ps0, es, rest, h1, s1, m, k, ek, r, dd, ns, t, u, a, b, l, h, xa, xb, c0, j, ss, cl, eu, ew, hj, st, he, le)
    case Con{Ne.Choice{+ts, +ps0, +es}, +rest} False{} Ne.Says{+h1, +s1}:
      rest.more(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, False{}, ts, ps0, es, rest, h1, s1, m, k, ek, r, dd, ns, t, u, a, b, l, h, xa, xb, c0, j, ss, cl, eu, ew, hj, st, he, le)
    case Nil{} True{} Ne.Says{+h1, +s1}:
      rest.user(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, h1, s1, m, k, ek, r, dd, ns, t, u, a, b, l, h, xa, xb, c0, j, ss, cl, eu, ew, hj, st, he, le)
    case Nil{} False{} Ne.Says{+h1, +s1}:
      rest.last(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, h1, s1, m, k, ek, r, dd, ns, t, u, a, b, l, h, xa, xb, c0, j, ss, cl, eu, ew, hj, st, he, le)

# For each number of steps
# ------------------------

# le, where the choices and the link of the pair are the ones that it is made of. A name is changed for its value here, where both are variables:
# else the kernel computes Phi to compare them, which counts the 2^32 numbers of a dictionary
def le.open(+k: Nat, +cs2: List<&2, Ne.Choice>, +cs: List<&2, Ne.Choice>, +j: Nat, +w: Bool, +l2: L.Link, +l: L.Link, +m: Nat, e1: {cs2 == cs : List<&2, Ne.Choice>}, e2: {l2 == l : L.Link}, le: Ps.Le(Phi(k, cs2, j, w, l2), 1n+m)) -> Ps.Le(Phi(k, cs, j, w, l), 1n+m):
  %e2 : Ps.Le(Phi(k, cs, j, w, _), 1n+m)
  %e1 : Ps.Le(Phi(k, _, j, w, l2), 1n+m)
  le

def rest.main(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, x: Ne.Both<A, B>, +m: Nat, +k: Nat, +ek: {Bd.most(Hl.top()) == k : Nat}, +r: Ro.Run, +dd: Ps.Dues, +ns: Bo.Names, +t: Ro.Talk, +u: Ro.Talk, +j: Nat, +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>, q: K.P2(Opens(r, ns, t, Ne.Both.link(~A, ~B, x), Ne.Both.heap(~A, ~B, x)), Ps.Le(1n, j)),
  +he: {Ro.Says.hear(ss, True{}, ns, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, +le: Ps.Le(Phi(k, Ne.Both.choices(~A, ~B, x), j, Oh.waits(t), Ne.Both.link(~A, ~B, x)), 1n+m)) ->
  St.Rest(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, Ne.Next.of(Ne.Both.choices(~A, ~B, x), Ne.Says.has_user(T.Bytes(), ss)), m, Some{j}, y => v => Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, r, dd, ns, y, v), Pp.Env{r, True{}, ns, dd}, u, La.named(ss, Ne.Both.heap(~A, ~B, x)), x):
  match x q:
    case Ne.Both{+a, +b, +l, +h, +xa, +xb, +cs} Tuple{+st, +hj}:
      rest.at(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, cs, Ne.Says.has_user(T.Bytes(), ss), La.named(ss, h), m, k, ek, r, dd, ns, t, u, a, b, l, h, xa, xb, cs, j, ss, cl, {==}, {==}, hj, st, he, le.open(k, Ne.Both.choices(~A, ~B, Ne.Both{a, b, l, h, xa, xb, cs}), cs, j, Oh.waits(t), Ne.Both.link(~A, ~B, Ne.Both{a, b, l, h, xa, xb, cs}), l, m, {==}, {==}, le))

# LAW: a main pair with enough steps comes to its end
def goes.main(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, n: Nat, +k: Nat, +ek: {Bd.most(Hl.top()) == k : Nat}, +r: Ro.Run, +dd: Ps.Dues, +cv: Ps.Covers(dd), +hd: {Ro.Due.is_due(Ps.Dues.one(dd)) == True{} : Bool}, +ns: Bo.Names, +x: Ne.Both<A, B>, +t: Ro.Talk, s: Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, k, r, dd, ns, x, t)) ->
  Ro.Role.goes(~Ne.Both<A, B>, ~Ne.Both.read(~A, ~B), ~Ne.Both.drive(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b), ~Rc.Reach.never{}, ~Rc.Reach.always{}, n, r, True{}, Ps.Dues.all(dd), ns, x, t):
  match n s:
    case 0n Tuple{+j, Tuple{_, +le}}:
      +a = {En.times(Nat.add(List.length(&2, Ne.Choice, Ne.Both.choices(~A, ~B, x)), j), 3n+k) : Nat}
      +l = {Ne.Both.link(~A, ~B, x) : L.Link}
      K.ff({Bool.not(True{}) || Bool.not(Ro.Due.is_due(Ps.Dues.all(dd))) || Ro.Talk.is_over(t) == True{} : Bool}, K.le.trans(1n, Nat.add(En.mark(I.s.runs(l, L.Who.one{}), Pf.rank(Oh.waits(t), l)), a), 0n, En.mark.pos(I.s.runs(l, L.Who.one{}), Pf.rank(Oh.waits(t), l), a), le))
    case 1n+(+m) Tuple{+j, Tuple{s0, +le}}:
      +f => +live => +mapped => +ss => +u => +cs => +he => hc => hf => _ => _ =>
        En.split(Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a => b => Pl.Begin(w, a, b), 1n+m, 1n+m, Some{j}, r, True{}, dd, ns, x, t), K.P2(Opens(r, ns, t, Ne.Both.link(~A, ~B, x), Ne.Both.heap(~A, ~B, x)), Ps.Le(1n, j)),
          Ro.Pulse.is_right(~Ne.Both<A, B>, ~Ne.Both.read(~A, ~B), Ne.Both.drive(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, live, mapped, f, x, Ro.Says.bytes(ss)), r, True{}, Ps.Dues.all(dd), ns, u, y => v => Ro.Role.goes(~Ne.Both<A, B>, ~Ne.Both.read(~A, ~B), ~Ne.Both.drive(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b), ~Rc.Reach.never{}, ~Rc.Reach.always{}, m, r, True{}, Ps.Dues.all(dd), ns, y, v)),
          start.of(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, 1n+m, j, r, dd, ns, x, t, ss, Ro.Heard{u, cs}, he, hd, s0),
          s1 => +q => Pt.pulse.map(~Ne.Both<A, B>, ~Ne.Both.read(~A, ~B), Ne.Both.drive(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, live, mapped, f, x, Ro.Says.bytes(ss)), r, True{}, Ps.Dues.all(dd), ns, u, y => v => Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, r, dd, ns, y, v),
            y => v => Ro.Role.goes(~Ne.Both<A, B>, ~Ne.Both.read(~A, ~B), ~Ne.Both.drive(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b), ~Rc.Reach.never{}, ~Rc.Reach.always{}, m, r, True{}, Ps.Dues.all(dd), ns, y, v),
            +y => +v => i => goes.main(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, ek, r, dd, cv, hd, ns, y, v, i),
            St.whole(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, Some{j}, y => v => Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, m, k, r, dd, ns, y, v), r, True{}, dd, ns, x, t, f, live, mapped, ss, u, cs, cv, rest.main(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, x, m, k, ek, r, dd, ns, t, u, j, ss, cs, q, he, le), s1, he, hc, hf)))

# The end
# -------

# the steps of a main pair. mk: its choices, sa: the steps of main
def Steps(+k: Nat, mk: Nat, sa: Nat) -> Nat:
  En.left(k, Nat.add(mk, sa), 2n+k)

def many.of(-S: Data, -Z: Data, z: Ne.Size<S, Z>) -> Nat:
  match z:
    case Ne.Size{_, _, k, _}:
      k

def size.many(-S: Data, -Z: Data, -a: S, -b: Z, -k: Nat, -c: Nat, -a2: S, -b2: Z, -k2: Nat, -c2: Nat, e: {Ne.Size{a, b, k, c} == Ne.Size{a2, b2, k2, c2} : Ne.Size<S, Z>}) -> {k == k2 : Nat}:
  Equal.cong(Ne.Size<S, Z>, Nat, z => many.of(S, Z, z), Ne.Size{a, b, k, c}, Ne.Size{a2, b2, k2, c2}, e)

def begun.many(~Da: Data, ~Db: Data, ~Sa: Data, ~Sb: Data, ~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~size_a: Da -> Sa, ~size_b: Db -> Sb, ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B, ~names: Fs.Prog -> Bo.Names, d: Ne.Driver<Da, Db>, -main: Bool, -wa: T.Bytes(), -wb: T.Bytes(), -ma: Sa, -mb: Sb, -mk: Nat, -cap: Nat, e: {Ne.Driver.size(~Da, ~Db, ~Sa, ~Sb, ~size_a, ~size_b, d) == Ne.Size{ma, mb, mk, cap} : Ne.Size<Sa, Sb>}) -> {List.length(&2, Ne.Choice, Ne.Both.choices(~A, ~B, Pr.Begun(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~Da, ~Db, ~start_a, ~start_b, d, main, wa, wb))) == mk : Nat}:
  match d:
    case Ne.Driver{+a, +b, +cs, +c, _}:
      size.many(Sa, Sb, size_a(a), size_b(b), List.length(&2, Ne.Choice, cs), c, ma, mb, mk, cap, e)

def inv.start(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, +n: Nat, +k: Nat, +ek: {Bd.most(Hl.top()) == k : Nat}, +r: Ro.Run, +dd: Ps.Dues, +ns: Bo.Names, +x: Ne.Both<A, B>, +t: Ro.Talk, +mk: Nat, +sa: Nat, em: {List.length(&2, Ne.Choice, Ne.Both.choices(~A, ~B, x)) == mk : Nat}, hn: Ps.Le(Steps(k, mk, sa), n),
  s: Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a => b => Pl.Begin(w, a, b), n, n, Some{sa}, r, True{}, dd, ns, x, t)) -> Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, k, r, dd, ns, x, t):
  +l = {Ne.Both.link(~A, ~B, x) : L.Link}
  En.split(Pl.Stands(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, w => a => b => Pl.Begin(w, a, b), n, n, Some{sa}, r, True{}, dd, ns, x, t), Opens(r, ns, t, l, Ne.Both.heap(~A, ~B, x)), Inv(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, k, r, dd, ns, x, t), stands.of(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, Some{sa}, r, dd, ns, x, t, s),
    s1 => +o => Tuple{sa, Tuple{s1, (%Equal.sym(Nat, List.length(&2, Ne.Choice, Ne.Both.choices(~A, ~B, x)), mk, em) : Ps.Le(En.left(k, Nat.add(_, sa), En.mark(I.s.runs(l, L.Who.one{}), Pf.rank(Oh.waits(t), l))), n);
      K.le.trans(En.left(k, Nat.add(mk, sa), En.mark(I.s.runs(l, L.Who.one{}), Pf.rank(Oh.waits(t), l))), Steps(k, mk, sa), n, En.add.left(En.mark(I.s.runs(l, L.Who.one{}), Pf.rank(Oh.waits(t), l)), 2n+k, En.times(Nat.add(mk, sa), 3n+k), En.mark.most(I.s.runs(l, L.Who.one{}), Pf.rank(Oh.waits(t), l), k, rank.most(k, ek, r, ns, t, l, Ne.Both.heap(~A, ~B, x), o, Oh.waits(t)))), hn))}})

def main.runs(~Da: Data, ~Db: Data, ~Sa: Data, ~Sb: Data, ~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~size_a: Da -> Sa, ~size_b: Db -> Sb, ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B, ~names: Fs.Prog -> Bo.Names, +k: Nat, +ek: {Bd.most(Hl.top()) == k : Nat}, +q: Fs.Prog, +p: T.Bytes(), +wa: T.Bytes(), +wb: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ma: Sa, +mb: Sb, +mk: Nat, +cap: Nat, +long: Nat, +sa: Nat, +sb: Nat, +la: Nat, +lb: Nat,
  ga: Sigma<Nat, fa => Pr.Runs_a(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~size_a, ~size_b, ~start_a, ~start_b, ~names, True{}, wa, q, p, i, rs, ma, sa, la, Du.Long(cap, long), fa)>, gb: Sigma<Nat, fb => Pr.Runs_b(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~size_a, ~size_b, ~start_a, ~start_b, ~names, wb, q, p, i, rs, mb, sb, lb, Du.Long(cap, long), fb)>) ->
  Sigma<Nat, fuel => Pr.Pair_runs(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~size_a, ~size_b, ~start_a, ~start_b, ~names, True{}, q, p, wa, wb, i, rs, Ne.Size{ma, mb, mk, cap}, Steps(k, mk, sa), Du.Said(cap, la), long, fuel)>:
  match ga gb:
    case Tuple{+fa, ga1} Tuple{+fb, gb1}:
      Tuple{Nat.max(fa, fb), +n => +d => hn => +e =>
        (%Equal.sym(Ne.Both<A, B>, Ne.Both.start(~Da, ~Db, ~A, ~B, ~start_a, ~start_b, Ne.Both.program(True{}, wa, wb), d), Pr.Begun(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~Da, ~Db, ~start_a, ~start_b, d, True{}, wa, wb), Pr.start.is(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~Da, ~Db, ~start_a, ~start_b, d, True{}, wa, wb)) :
            Ro.Role.goes(~Ne.Both<A, B>, ~Ne.Both.read(~A, ~B), ~Ne.Both.drive(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b), ~Rc.Reach.never{}, ~Rc.Reach.always{}, n, Ro.Run{q, p, i, rs}, True{}, Ro.Due{True{}, Nat.max(fa, fb), long, Du.Said(cap, la)}, names(q), _, Ro.Talk.new(True{}, rs));
          goes.main(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, k, ek, Ro.Run{q, p, i, rs}, Pr.dues(cap, long, fa, fb, la, lb), Pr.dues.cover(cap, long, fa, fb, la, lb), {==}, names(q), Pr.Begun(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~Da, ~Db, ~start_a, ~start_b, d, True{}, wa, wb), Ro.Talk.new(True{}, rs),
            inv.start(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, n, k, ek, Ro.Run{q, p, i, rs}, Pr.dues(cap, long, fa, fb, la, lb), names(q), Pr.Begun(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~Da, ~Db, ~start_a, ~start_b, d, True{}, wa, wb), Ro.Talk.new(True{}, rs), mk, sa, begun.many(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~size_a, ~size_b, ~start_a, ~start_b, ~names, d, True{}, wa, wb, ma, mb, mk, cap, e), hn,
              Pr.begins(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~size_a, ~size_b, ~start_a, ~start_b, ~names, d, True{}, q, p, wa, wb, i, rs, ma, mb, mk, cap, long, sa, sb, la, lb, fa, fb, n, Some{sa}, sa, Tuple{K.le.of_zero(sa), K.le.refl(sa)}, K.le.refl(sa), e, ga1, gb1))))}

def main.size(~Da: Data, ~Db: Data, ~Sa: Data, ~Sb: Data, ~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~size_a: Da -> Sa, ~size_b: Db -> Sb, ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B, ~names: Fs.Prog -> Bo.Names, +k: Nat, +ek: {Bd.most(Hl.top()) == k : Nat}, +q: Fs.Prog, +p: T.Bytes(), +wa: T.Bytes(), +wb: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ma: Sa, +mb: Sb, +mk: Nat, +cap: Nat,
  ga: Sigma<Nat, sa => Sigma<Nat, la => @+long: Nat -> Sigma<Nat, fa => Pr.Runs_a(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~size_a, ~size_b, ~start_a, ~start_b, ~names, True{}, wa, q, p, i, rs, ma, sa, la, long, fa)>>>, gb: Sigma<Nat, sb => Sigma<Nat, lb => @+long: Nat -> Sigma<Nat, fb => Pr.Runs_b(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~size_a, ~size_b, ~start_a, ~start_b, ~names, wb, q, p, i, rs, mb, sb, lb, long, fb)>>>) ->
  Sigma<Nat, steps => Sigma<Nat, longest => @+long: Nat -> Sigma<Nat, fuel => Pr.Pair_runs(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~size_a, ~size_b, ~start_a, ~start_b, ~names, True{}, q, p, wa, wb, i, rs, Ne.Size{ma, mb, mk, cap}, steps, longest, long, fuel)>>>:
  match ga gb:
    case Tuple{+sa, Tuple{+la, ga1}} Tuple{+sb, Tuple{+lb, gb1}}:
      Tuple{Steps(k, mk, sa), Tuple{Du.Said(cap, la), +long => main.runs(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~size_a, ~size_b, ~start_a, ~start_b, ~names, k, ek, q, p, wa, wb, i, rs, ma, mb, mk, cap, long, sa, sb, la, lb, ga1(Du.Long(cap, long)), gb1(Du.Long(cap, long)))}}

def main.sized(~Da: Data, ~Db: Data, ~Sa: Data, ~Sb: Data, ~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~size_a: Da -> Sa, ~size_b: Db -> Sb, ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B, ~names: Fs.Prog -> Bo.Names, +k: Nat, +ek: {Bd.most(Hl.top()) == k : Nat}, +q: Fs.Prog, +p: T.Bytes(), +wa: T.Bytes(), +wb: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, ca: Pr.Comes(~Da, ~Sa, ~A, ~size_a, ~start_a, ~read_a, ~drive_a, ~gives_a, ~takes_a, ~names, True{}, wa, q, p, i, rs), cb: Pr.Comes(~Db, ~Sb, ~B, ~size_b, ~start_b, ~read_b, ~drive_b, ~gives_b, ~takes_b, ~names, False{}, wb, q, p, i, rs),
  +nr: List<&2, Nat>, +tr: Sn.Session.Trace, m: Ne.Size<Sa, Sb>, +e: {Sn.Session.gives(p, i, rs, nr) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Sigma<Nat, steps => Sigma<Nat, longest => @+long: Nat -> Sigma<Nat, fuel => Pr.Pair_runs(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~size_a, ~size_b, ~start_a, ~start_b, ~names, True{}, q, p, wa, wb, i, rs, m, steps, longest, long, fuel)>>>:
  match m:
    case Ne.Size{+ma, +mb, +mk, +cap}:
      main.size(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~size_a, ~size_b, ~start_a, ~start_b, ~names, k, ek, q, p, wa, wb, i, rs, ma, mb, mk, cap, ca(nr)(tr)(ma)(e), cb(nr)(tr)(mb)(e))

def main.for(~Da: Data, ~Db: Data, ~Sa: Data, ~Sb: Data, ~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~size_a: Da -> Sa, ~size_b: Db -> Sb, ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B, ~names: Fs.Prog -> Bo.Names, +k: Nat, +ek: {Bd.most(Hl.top()) == k : Nat}) -> Pr.Ends(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~size_a, ~size_b, ~start_a, ~start_b, ~names):
  +q => +p => +wa => +wb => +i => +rs => ca => cb => +nr => +tr => +m => +e => main.sized(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~size_a, ~size_b, ~start_a, ~start_b, ~names, k, ek, q, p, wa, wb, i, rs, ca, cb, nr, tr, m, e)

# LAW: P5 for a pair that is main
def ends(~Da: Data, ~Db: Data, ~Sa: Data, ~Sb: Data, ~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~size_a: Da -> Sa, ~size_b: Db -> Sb, ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B, ~names: Fs.Prog -> Bo.Names) -> Pr.Ends(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~size_a, ~size_b, ~start_a, ~start_b, ~names):
  main.for(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~size_a, ~size_b, ~start_a, ~start_b, ~names, Bd.most(Hl.top()), {==})

def ends.both(~Da: Data, ~Db: Data, ~Sa: Data, ~Sb: Data, ~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~size_a: Da -> Sa, ~size_b: Db -> Sb, ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B, ~names: Fs.Prog -> Bo.Names, main: Bool, +q: Fs.Prog, +p: T.Bytes(), +wa: T.Bytes(), +wb: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, ca: Pr.Comes(~Da, ~Sa, ~A, ~size_a, ~start_a, ~read_a, ~drive_a, ~gives_a, ~takes_a, ~names, main, wa, q, p, i, rs), cb: Pr.Comes(~Db, ~Sb, ~B, ~size_b, ~start_b, ~read_b, ~drive_b, ~gives_b, ~takes_b, ~names, False{}, wb, q, p, i, rs)) ->
  Pr.Comes(~Ne.Driver<Da, Db>, ~Ne.Size<Sa, Sb>, ~Ne.Both<A, B>, ~Ne.Driver.size(~Da, ~Db, ~Sa, ~Sb, ~size_a, ~size_b), ~Ne.Both.start(~Da, ~Db, ~A, ~B, ~start_a, ~start_b), ~Ne.Both.read(~A, ~B), ~Ne.Both.drive(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b), ~Rc.Reach.never{}, ~Rc.Reach.always{}, ~names,
      main, Ne.Both.program(main, wa, wb), q, p, i, rs):
  match main:
    case True{}:
      ends(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~size_a, ~size_b, ~start_a, ~start_b, ~names)(q)(p)(wa)(wb)(i)(rs)(ca)(cb)
    case False{}:
      Pr.helper(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~size_a, ~size_b, ~start_a, ~start_b, ~names, q, p, wa, wb, i, rs, ca, cb)

def halves(~Da: Data, ~Db: Data, ~Sa: Data, ~Sb: Data, ~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~size_a: Da -> Sa, ~size_b: Db -> Sb, ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B, ~names: Fs.Prog -> Bo.Names, +main: Bool, +q: Fs.Prog, +p: T.Bytes(), +wa: T.Bytes(), +wb: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>,
  ha: Pr.Safe(~Da, ~A, ~start_a, ~read_a, ~drive_a, ~gives_a, ~takes_a, ~names, main, wa, q, p, i, rs) & Pr.Comes(~Da, ~Sa, ~A, ~size_a, ~start_a, ~read_a, ~drive_a, ~gives_a, ~takes_a, ~names, main, wa, q, p, i, rs),
  hb: Pr.Safe(~Db, ~B, ~start_b, ~read_b, ~drive_b, ~gives_b, ~takes_b, ~names, False{}, wb, q, p, i, rs) & Pr.Comes(~Db, ~Sb, ~B, ~size_b, ~start_b, ~read_b, ~drive_b, ~gives_b, ~takes_b, ~names, False{}, wb, q, p, i, rs)) ->
  Pr.Safe(~Ne.Driver<Da, Db>, ~Ne.Both<A, B>, ~Ne.Both.start(~Da, ~Db, ~A, ~B, ~start_a, ~start_b), ~Ne.Both.read(~A, ~B), ~Ne.Both.drive(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b), ~Rc.Reach.never{}, ~Rc.Reach.always{}, ~names, main, Ne.Both.program(main, wa, wb), q, p, i, rs) &
    Pr.Comes(~Ne.Driver<Da, Db>, ~Ne.Size<Sa, Sb>, ~Ne.Both<A, B>, ~Ne.Driver.size(~Da, ~Db, ~Sa, ~Sb, ~size_a, ~size_b), ~Ne.Both.start(~Da, ~Db, ~A, ~B, ~start_a, ~start_b), ~Ne.Both.read(~A, ~B), ~Ne.Both.drive(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b), ~Rc.Reach.never{}, ~Rc.Reach.always{}, ~names,
      main, Ne.Both.program(main, wa, wb), q, p, i, rs):
  match ha hb:
    case Tuple{sa, ca} Tuple{sb, cb}:
      Tuple{Pr.safe.all(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~Da, ~Db, ~start_a, ~start_b, ~names, main, q, p, wa, wb, i, rs, sa, sb),
        ends.both(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~size_a, ~size_b, ~start_a, ~start_b, ~names, main, q, p, wa, wb, i, rs, ca, cb)}

# LAW: Pair.is_role of nest.bend, from the parts of a step, the first state, and the number of the link
def role(~Da: Data, ~Db: Data, ~Sa: Data, ~Sb: Data, ~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>, ~gives_a: Rc.Reach, ~gives_b: Rc.Reach, ~takes_a: Rc.Reach, ~takes_b: Rc.Reach, ~size_a: Da -> Sa, ~size_b: Db -> Sb, ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B, ~names: Fs.Prog -> Bo.Names) ->
  Ne.Pair.is_role(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~size_a, ~size_b, ~start_a, ~start_b, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~names):
  +main => +q => +p => +wa => +wb => ha => hb => +i => +rs => halves(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ~size_a, ~size_b, ~start_a, ~start_b, ~names, main, q, p, wa, wb, i, rs, ha(i)(rs), hb(i)(rs))
