# The calls that nobody needs are stopped, and all that they offered
# ===================================================================
#
# Written by mkstops.py. Link.stops keeps the invariant, and stops all of its list. The number of the calls that are still to be stopped, and of the parts of all calls that somebody runs, gets
# less with each step. So the fuel is enough.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ../../../../Shared/proofs/tree.bend as Tp
import ./keys.bend as Ks
import ./atoms.bend as At
import ./totals.bend as To
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./traces.bend as Tc
import ./answer.bend as An
import ./stop_new.bend as Sn
import ./stop_at.bend as Sa
import ./stop_no.bend as So

# What stays in a loop
# --------------------

type Mid is Data:
  Mid{d: I.Items(), g: I.Ranks(), h: Re.Held, zs: L.Us(), rs: L.Us(), os: L.Us(), ps: L.Us(), bs: L.Us(), ov: Maybe<&2, L.Who>, di: Maybe<&2, L.Who>}

def Mid.d(q: Mid) -> I.Items():
  match q:
    case Mid{d, _, _, _, _, _, _, _, _, _}:
      d

def Mid.g(q: Mid) -> I.Ranks():
  match q:
    case Mid{_, g, _, _, _, _, _, _, _, _}:
      g

def Mid.h(q: Mid) -> Re.Held:
  match q:
    case Mid{_, _, h, _, _, _, _, _, _, _}:
      h

def Mid.zs(q: Mid) -> L.Us():
  match q:
    case Mid{_, _, _, zs, _, _, _, _, _, _}:
      zs

def Mid.rs(q: Mid) -> L.Us():
  match q:
    case Mid{_, _, _, _, rs, _, _, _, _, _}:
      rs

def Mid.os(q: Mid) -> L.Us():
  match q:
    case Mid{_, _, _, _, _, os, _, _, _, _}:
      os

def Mid.ps(q: Mid) -> L.Us():
  match q:
    case Mid{_, _, _, _, _, _, ps, _, _, _}:
      ps

def Mid.bs(q: Mid) -> L.Us():
  match q:
    case Mid{_, _, _, _, _, _, _, bs, _, _}:
      bs

def Mid.ov(q: Mid) -> Maybe<&2, L.Who>:
  match q:
    case Mid{_, _, _, _, _, _, _, _, ov, _}:
      ov

def Mid.di(q: Mid) -> Maybe<&2, L.Who>:
  match q:
    case Mid{_, _, _, _, _, _, _, _, _, di}:
      di

def Mid.x(+q: Mid, cs: L.Us()) -> I.X:
  I.X{cs, Mid.zs(q), Mid.rs(q), Mid.os(q), Mid.ps(q), Mid.bs(q), Mid.ov(q), Mid.di(q)}

def Spots(-l: L.Link, +q: Mid, +cs: L.Us()) -> Data:
  W.Spots(y => I.Local(l, Mid.d(q), Mid.g(q), I.X{cs, Mid.zs(q), Mid.rs(q), Mid.os(q), Mid.ps(q), Mid.bs(q), Mid.ov(q), Mid.di(q)}, y))

# the link in the middle of a step. cs: the calls that are still to be stopped
def Fine(+l: L.Link, +q: Mid, +cs: L.Us(), -p: Nat, -o: Nat) -> Data:
  K.P2(Spots(l, q, cs), Rs.Rest(l, Mid.h(q), p, o))

# How much is left to do
# ----------------------

def Runs.is_at(r: L.Runs) -> Bool:
  match r:
    case L.Runs.at{_}:
      True{}
    case L.Runs.new{_}:
      False{}
    case L.Runs.stop{_}:
      False{}
    case L.Runs.none{}:
      False{}

def due(u: U32, +x: L.Call) -> Nat:
  Bool.pick(Nat, Runs.is_at(L.Call.runs(x)), W.call.parts(0, x), 0n)

def left(t: L.Dict(L.Call)) -> Nat:
  I.sum(~L.Call, ~due, t, 0)

def length(cs: L.Us()) -> Nat:
  List.length(&2, U32, cs)

def length.two(+s: Nat, +lo: Nat, +hi: Nat, +acc: Nat, +a: Nat, +b: Nat, e: {a == Nat.add(hi, acc) : Nat}, f: {b == Nat.add(lo, a) : Nat}) -> {Nat.add(s, b) == Nat.add(Nat.add(s, Nat.add(lo, hi)), acc) : Nat}:
  Li.eq([s, lo, hi, acc, a, b], [Li.Two{Li.E.v{4n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, Li.Two{Li.E.v{5n}, Li.E.a{Li.E.v{1n}, Li.E.v{4n}}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{5n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.v{3n}}, Tuple{e, Tuple{f, Unit{}}}, {==}, {==})

def length.go(t: L.Marks(), +at: U32, +by: U32, +acc: L.Us()) -> {length(Tr.Tree.keys.go(~Unit, t, at, by, acc)) == Nat.add(W.count(~Unit, t), length(acc)) : Nat}:
  match t:
    case Tr.Tree.none{}:
      {==}
    case Tr.Tree.node{None{}, +lo, +hi}:
      +b2 = U32.add(by, by)
      length.two(0n, W.count(~Unit, lo), W.count(~Unit, hi), length(acc), length(Tr.Tree.keys.go(~Unit, hi, U32.add(at, b2), b2, acc)),
        length(Tr.Tree.keys.go(~Unit, lo, U32.add(at, by), b2, Tr.Tree.keys.go(~Unit, hi, U32.add(at, b2), b2, acc))),
        length.go(hi, U32.add(at, b2), b2, acc), length.go(lo, U32.add(at, by), b2, Tr.Tree.keys.go(~Unit, hi, U32.add(at, b2), b2, acc)))
    case Tr.Tree.node{Some{_}, +lo, +hi}:
      +b2 = U32.add(by, by)
      length.two(1n, W.count(~Unit, lo), W.count(~Unit, hi), length(acc), length(Tr.Tree.keys.go(~Unit, hi, U32.add(at, b2), b2, acc)),
        length(Tr.Tree.keys.go(~Unit, lo, U32.add(at, by), b2, Tr.Tree.keys.go(~Unit, hi, U32.add(at, b2), b2, acc))),
        length.go(hi, U32.add(at, b2), b2, acc), length.go(lo, U32.add(at, by), b2, Tr.Tree.keys.go(~Unit, hi, U32.add(at, b2), b2, acc)))

# a list has as many entries as its tree
def length.keys(+t: L.Marks()) -> {length(Tr.Tree.keys(~Unit, t)) == W.count(~Unit, t) : Nat}:
  Equal.trans(Nat, length(Tr.Tree.keys(~Unit, t)), Nat.add(W.count(~Unit, t), 0n), W.count(~Unit, t), length.go(t, 0, 1, Nil{}), K.add.zero(W.count(~Unit, t)))

def length.append(xs: L.Us(), +ys: L.Us()) -> {length(List.append(&2, U32, xs, ys)) == Nat.add(length(xs), length(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, length(List.append(&2, U32, rest, ys)), Nat.add(length(rest), length(ys)), length.append(rest, ys))

def length.more(+t: L.Marks(), +ys: L.Us()) -> {length(List.append(&2, U32, Tr.Tree.keys(~Unit, t), ys)) == Nat.add(W.count(~Unit, t), length(ys)) : Nat}:
  %length.keys(t) : {length(List.append(&2, U32, Tr.Tree.keys(~Unit, t), ys)) == Nat.add(_, length(ys)) : Nat}
  length.append(Tr.Tree.keys(~Unit, t), ys)

# One call is stopped
# -------------------

def Stop.link(s: L.Stop) -> L.Link:
  match s:
    case L.Stop{l, _}:
      l

def Stop.more(s: L.Stop) -> L.Us():
  match s:
    case L.Stop{_, more}:
      more

def then.is(s: L.Stop, -rest: L.Us(), -next: L.Us() -> L.Link -> L.Link) -> {L.Stop.then(s, rest, next) == next(List.append(&2, U32, Stop.more(s), rest))(Stop.link(s)) : L.Link}:
  match s:
    case L.Stop{_, _}:
      {==}

# l: the link before. m: the one after, where cs are to be stopped
def Went(+l: L.Link, +m: L.Link, +q: Mid, +cs: L.Us(), -p: Nat, -o: Nat, -n: Nat) -> Data:
  K.P2(Fine(m, q, cs, p, o), K.P2(Tc.Turn(l, m, Nil{}, Nil{}), Li.Le(Nat.add(length(cs), left(L.Link.calls(m))), n)))

def Stopped(+l: L.Link, +s: L.Stop, +q: Mid, +cs: L.Us(), -p: Nat, -o: Nat, -n: Nat) -> Data:
  Went(l, Stop.link(s), q, List.append(&2, U32, Stop.more(s), cs), p, o, n)

def step.same(+a: Nat, +b: Nat, +p: Nat, +o: Nat) -> Li.Le(Nat.add(Nat.add(a, b), Nat.add(p, o)), Nat.add(Nat.add(a, b), Nat.add(p, o))):
  K.le.refl(Nat.add(Nat.add(a, b), Nat.add(p, o)))

# the work gets less by one, and by the parts that are listed now
def less.at(+n: Nat, +a: Nat, +b: Nat, +z: Nat, +w: Nat, +w2: Nat, e: {Nat.add(0n, w) == Nat.add(a, w2) : Nat}, f: {z == Nat.add(a, b) : Nat}, h: Li.Le(Nat.add(1n+b, w), 1n+n)) -> Li.Le(Nat.add(z, w2), n):
  Li.le([n, a, b, z, w, w2], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{5n}}, Li.E.v{4n}}, Li.Two{Li.E.v{3n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.Two{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{4n}}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}],
    Li.E.a{Li.E.v{3n}, Li.E.v{5n}}, Li.E.v{0n}, Tuple{Re.le.eq(Nat.add(a, w2), w, Equal.sym(Nat, w, Nat.add(a, w2), e)), Tuple{Re.le.eq(z, Nat.add(a, b), f), Tuple{h, Unit{}}}}, {==})

def less.one(+n: Nat, +b: Nat, +w: Nat, +w2: Nat, e: {w2 == w : Nat}, h: Li.Le(Nat.add(1n+b, w), 1n+n)) -> Li.Le(Nat.add(b, w2), n):
  Li.le([n, b, w, w2], [Li.Two{Li.E.v{3n}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}], Li.E.a{Li.E.v{1n}, Li.E.v{3n}}, Li.E.v{0n},
    Tuple{Re.le.eq(w2, w, e), Tuple{h, Unit{}}}, {==})

def left.put(+l: L.Link, +c: U32, +x: L.Call, +y: L.Call, hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}) -> {Nat.add(due(0, y), left(L.Link.calls(l))) == Nat.add(due(0, x), left(L.Link.calls(L.Link.put(l, c, y)))) : Nat}:
  %Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.put(l, c, y)), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), At.put.calls(l, c, y)) : {Nat.add(due(0, y), left(L.Link.calls(l))) == Nat.add(due(0, x), left(_)) : Nat}
  Re.sum.put(~due, L.Link.calls(l), c, x, y, 0, hx)

def left.as(-l: L.Link, -m: L.Link, e: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}) -> {left(L.Link.calls(m)) == left(L.Link.calls(l)) : Nat}:
  %e : {left(L.Link.calls(m)) == left(_) : Nat}
  {==}

# the offer of a call is not seen to change, when only who runs it does, or its answer
def turn.opn(b: Bool, -node: U32, -w1: L.Who, -t0: U32, -under: Maybe<&2, U32>, -root: Maybe<&2, U32>, -r: L.Runs, -r2: L.Runs, -a: L.Answer, -a2: L.Answer, -parts: L.Marks(), -away: L.Marks()) ->
  {Tc.Call.opn(L.Call{node, w1, t0, under, root, b, r2, a2, parts, away}) == Tc.Call.opn(L.Call{node, w1, t0, under, root, b, r, a, parts, away}) : Maybe<&2, Tc.Opn>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def one.new(+l: L.Link, +q: Mid, +c: U32, +cs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +w0: L.Who, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +o: Nat, +n: Nat,
  +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}} : Maybe<&2, L.Call>}, +ha: {Bool.not(is_open && L.Answer.is_none(ans)) == True{} : Bool}, +hf: K.P2(Ks.Fit(Unit, parts), Ks.Fit(Unit, away)),
  +old: Spots(l, q, Con{c, cs}), +r: Rs.Rest(l, Mid.h(q), p, o), hn: Li.Le(Nat.add(1n+length(cs), left(L.Link.calls(l))), 1n+n)) ->
  Stopped(l, L.Runs.stop_by(L.Runs.new{w0}, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}), q, cs, p, o, n):
  +m = {L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}) : L.Link}
  Tuple{Tuple{Sn.stop_new(l, Mid.d(q), Mid.g(q), c, node, w1, t0, under, root, is_open, w0, ans, parts, away, cs, Mid.zs(q), Mid.rs(q), Mid.os(q), Mid.ps(q), Mid.bs(q), Mid.ov(q), Mid.di(q), hx, old, ha),
      Rs.rest.work(m, w0, c, Mid.h(q), p, o, Rs.rest.put(l, Mid.h(q), c, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, p, o, p, o, hx, {==}, hf, step.same(W.count(~Unit, parts), I.one_if(is_open && Maybe.is_some(&2, U32, under)), p, o), r))},
    Tuple{Tc.turn.then(l, m, L.Link.del_work(m, w0, c), Nil{}, Nil{}, Nil{}, Nil{}, Tc.turn.put(False{}, False{}, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, hx, turn.opn(is_open, node, w1, t0, under, root, L.Runs.new{w0}, L.Runs.none{}, ans, ans, parts, away), {==}, Unit{}, Tc.val.runs(is_open, node, w1, t0, under, root, L.Runs.new{w0}, L.Runs.none{}, ans, parts, away)), Tc.turn.work(m, w0, c)),
      less.one(n, length(cs), left(L.Link.calls(l)), left(L.Link.calls(L.Link.del_work(m, w0, c))),
        Equal.trans(Nat, left(L.Link.calls(L.Link.del_work(m, w0, c))), left(L.Link.calls(m)), left(L.Link.calls(l)), left.as(m, L.Link.del_work(m, w0, c), At.set.calls(m, w0, L.Side.del_work(L.Link.side(m, w0), c))),
          Equal.sym(Nat, left(L.Link.calls(l)), left(L.Link.calls(m)), left.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, hx))), hn)}}

def one.at(+l: L.Link, +q: Mid, +c: U32, +cs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +w0: L.Who, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +o: Nat, +n: Nat,
  +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}} : Maybe<&2, L.Call>}, +ha: {Bool.not(is_open && L.Answer.is_none(ans)) == True{} : Bool}, +hf: K.P2(Ks.Fit(Unit, parts), Ks.Fit(Unit, away)),
  +old: Spots(l, q, Con{c, cs}), +r: Rs.Rest(l, Mid.h(q), p, o), hn: Li.Le(Nat.add(1n+length(cs), left(L.Link.calls(l))), 1n+n)) ->
  Stopped(l, L.Runs.stop_by(L.Runs.at{w0}, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}), q, cs, p, o, n):
  match hf:
    case Tuple{+hp, +hq}:
      +m = {L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}) : L.Link}
      Tuple{Tuple{Sa.stop_at(l, Mid.d(q), Mid.g(q), c, node, w1, t0, under, root, is_open, w0, ans, parts, away, cs, Mid.zs(q), Mid.rs(q), Mid.os(q), Mid.ps(q), Mid.bs(q), Mid.ov(q), Mid.di(q), hx, old, ha, hp),
          Rs.rest.push(m, w0, False{}, L.What.cancel{}, c, Mid.h(q), p, o, Rs.rest.put(l, Mid.h(q), c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}, p, o, p, o, hx, {==}, Tuple{hp, hq}, step.same(W.count(~Unit, parts), I.one_if(is_open && Maybe.is_some(&2, U32, under)), p, o), r))},
        Tuple{Tc.turn.then(l, m, L.Link.push(m, w0, False{}, L.What.cancel{}, c), Nil{}, Nil{}, Nil{}, Nil{}, Tc.turn.put(False{}, False{}, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}, hx, turn.opn(is_open, node, w1, t0, under, root, L.Runs.at{w0}, L.Runs.stop{w0}, ans, ans, parts, away), {==}, Unit{}, Tc.val.runs(is_open, node, w1, t0, under, root, L.Runs.at{w0}, L.Runs.stop{w0}, ans, parts, away)), Tc.turn.push(m, w0, False{}, L.What.cancel{}, c)),
          less.at(n, W.count(~Unit, parts), length(cs), length(List.append(&2, U32, Tr.Tree.keys(~Unit, parts), cs)), left(L.Link.calls(l)), left(L.Link.calls(L.Link.push(m, w0, False{}, L.What.cancel{}, c))),
            (%Equal.sym(Nat, left(L.Link.calls(L.Link.push(m, w0, False{}, L.What.cancel{}, c))), left(L.Link.calls(m)), left.as(m, L.Link.push(m, w0, False{}, L.What.cancel{}, c), At.push.calls(m, w0, False{}, L.What.cancel{}, c))) : {Nat.add(0n, left(L.Link.calls(l))) == Nat.add(W.count(~Unit, parts), _) : Nat}; left.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}, hx)),
            length.more(parts, cs), hn)}}

def none.goes(-l: L.Link, -c: U32, -x: L.Call, b: {I.Runs.goes(L.Call.runs(x)) == False{} : Bool}, h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}) -> {Bool.not(I.c.goes(l, c)) == True{} : Bool}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{x}, h) : {Bool.not(I.there(L.Call, _, y => I.Runs.goes(L.Call.runs(y)))) == True{} : Bool}
  %Equal.sym(Bool, I.Runs.goes(L.Call.runs(x)), False{}, b) : {Bool.not(_) == True{} : Bool}
  {==}

def none.due(-l: L.Link, -c: U32, -x: L.Call, b: {Bool.not(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x))) == True{} : Bool}, h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}) -> {Bool.not(I.c.open(l, c) && I.c.silent(l, c)) == True{} : Bool}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{x}, h) : {Bool.not(I.there(L.Call, _, y => L.Call.is_open(y)) && I.there(L.Call, _, y => L.Answer.is_none(L.Call.answer(y)))) == True{} : Bool}
  b

def one.no(+l: L.Link, +q: Mid, +c: U32, +cs: L.Us(), +p: Nat, +o: Nat, +n: Nat, +hg: {Bool.not(I.c.goes(l, c)) == True{} : Bool}, +ha: {Bool.not(I.c.open(l, c) && I.c.silent(l, c)) == True{} : Bool},
  +old: Spots(l, q, Con{c, cs}), +r: Rs.Rest(l, Mid.h(q), p, o), hn: Li.Le(Nat.add(1n+length(cs), left(L.Link.calls(l))), 1n+n)) -> Went(l, l, q, cs, p, o, n):
  Tuple{Tuple{So.stop_no(l, Mid.d(q), Mid.g(q), c, cs, Mid.zs(q), Mid.rs(q), Mid.os(q), Mid.ps(q), Mid.bs(q), Mid.ov(q), Mid.di(q), old, hg, ha), r}, Tuple{Tc.turn.same(l), less.one(n, length(cs), left(L.Link.calls(l)), left(L.Link.calls(l)), {==}, hn)}}

def one.stop(runs: L.Runs, +l: L.Link, +q: Mid, +c: U32, +cs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +o: Nat, +n: Nat,
  +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +ha: {Bool.not(is_open && L.Answer.is_none(ans)) == True{} : Bool},
  +old: Spots(l, q, Con{c, cs}), +r: Rs.Rest(l, Mid.h(q), p, o), hn: Li.Le(Nat.add(1n+length(cs), left(L.Link.calls(l))), 1n+n)) ->
  Stopped(l, L.Runs.stop_by(runs, l, c, L.Call{node, w1, t0, under, root, is_open, runs, ans, parts, away}), q, cs, p, o, n):
  match runs:
    case L.Runs.new{+w0}:
      one.new(l, q, c, cs, node, w1, t0, under, root, is_open, w0, ans, parts, away, p, o, n, hx, ha, Rs.fits.of(l, Mid.h(q), p, o, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}, hx, r), old, r, hn)
    case L.Runs.at{+w0}:
      one.at(l, q, c, cs, node, w1, t0, under, root, is_open, w0, ans, parts, away, p, o, n, hx, ha, Rs.fits.of(l, Mid.h(q), p, o, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}, hx, r), old, r, hn)
    case L.Runs.stop{+w0}:
      one.no(l, q, c, cs, p, o, n, none.goes(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}, {==}, hx), none.due(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}, ha, hx), old, r, hn)
    case L.Runs.none{}:
      one.no(l, q, c, cs, p, o, n, none.goes(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, {==}, hx), none.due(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, ha, hx), old, r, hn)

def went.then(+l: L.Link, +a: L.Link, +m: L.Link, +q: Mid, +cs: L.Us(), -p: Nat, -o: Nat, -n: Nat, t: Tc.Turn(l, a, Nil{}, Nil{}), g: Went(a, m, q, cs, p, o, n)) -> Went(l, m, q, cs, p, o, n):
  match g:
    case Tuple{f, Tuple{u, h}}:
      Tuple{f, Tuple{Tc.turn.then(l, a, m, Nil{}, Nil{}, Nil{}, Nil{}, t, u), h}}

def went.fine(+l: L.Link, +m: L.Link, +q: Mid, +cs: L.Us(), -p: Nat, -o: Nat, -n: Nat, g: Went(l, m, q, cs, p, o, n)) -> Fine(m, q, cs, p, o):
  match g:
    case Tuple{f, _}:
      f

def went.turn(+l: L.Link, +m: L.Link, +q: Mid, +cs: L.Us(), -p: Nat, -o: Nat, -n: Nat, g: Went(l, m, q, cs, p, o, n)) -> Tc.Turn(l, m, Nil{}, Nil{}):
  match g:
    case Tuple{_, Tuple{u, _}}:
      u

def went.less(+l: L.Link, +m: L.Link, +q: Mid, +cs: L.Us(), -p: Nat, -o: Nat, -n: Nat, g: Went(l, m, q, cs, p, o, n)) -> Li.Le(Nat.add(length(cs), left(L.Link.calls(m))), n):
  match g:
    case Tuple{_, Tuple{_, h}}:
      h

# The call that is read
# ---------------------

def read(m: Maybe<&2, L.Call>) -> L.Call:
  Maybe.default(&2, L.Call, m, L.Call.none())

def answered.of(+x: L.Call, l: L.Link, +c: U32) -> L.Link:
  L.Link.answer.if(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)), l, c, x, L.Answer.local{})

def stop.of(+x: L.Call, l: L.Link, +c: U32) -> L.Stop:
  L.Runs.stop_by(L.Call.runs(x), l, c, x)

# what one round of the loop does
def round(+l: L.Link, +c: U32) -> L.Stop:
  L.Link.stop(L.Link.answer(l, c, L.Answer.local{}), c)

# the call was answered now
def call.put(+l: L.Link, +c: U32, +y: L.Call) -> {I.call(L.Link.put(l, c, y), c) == Some{y} : Maybe<&2, L.Call>}:
  %Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.put(l, c, y)), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), At.put.calls(l, c, y)) : {Tr.Tree.get(~L.Call, _, c) == Some{y} : Maybe<&2, L.Call>}
  Tp.get.same(~L.Call, L.Link.calls(l), c, y)

def call.to(-l: L.Link, -m: L.Link, -c: U32, -u: Maybe<&2, L.Call>, e: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, h: {I.call(l, c) == u : Maybe<&2, L.Call>}) -> {I.call(m, c) == u : Maybe<&2, L.Call>}:
  %Equal.sym(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(l), e) : {Tr.Tree.get(~L.Call, _, c) == u : Maybe<&2, L.Call>}
  h

def now.no(x: L.Call, a: L.Answer, h: {L.Answer.is_none(a) == False{} : Bool}) -> {Bool.not(L.Call.is_open(x) && L.Answer.is_none(a)) == True{} : Bool}:
  match x:
    case L.Call{_, _, _, _, _, True{}, _, _, _, _}:
      %Equal.sym(Bool, L.Answer.is_none(a), False{}, h) : {Bool.not(_) == True{} : Bool}
      {==}
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      {==}

def has.ans(r: L.Runs, -node: U32, -w1: L.Who, -t0: U32, -under: Maybe<&2, U32>, -root: Maybe<&2, U32>, -b: Bool, -a: L.Answer, -a2: L.Answer, -parts: L.Marks(), -away: L.Marks()) ->
  {Tc.Call.has(L.Call{node, w1, t0, under, root, b, r, a2, parts, away}) == Tc.Call.has(L.Call{node, w1, t0, under, root, b, r, a, parts, away}) : Maybe<&2, Tc.Has>}:
  match r:
    case L.Runs.at{_}:
      {==}
    case L.Runs.stop{_}:
      {==}
    case L.Runs.new{_}:
      {==}
    case L.Runs.none{}:
      {==}

def add.back(+d: Nat, +a: Nat, +b: Nat, e: {Nat.add(d, a) == Nat.add(d, b) : Nat}) -> {b == a : Nat}:
  Li.eq([d, a, b], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}], Li.E.v{2n}, Li.E.v{1n}, Tuple{Equal.sym(Nat, Nat.add(d, a), Nat.add(d, b), e), Unit{}}, {==}, {==})

def same.left(+runs: L.Runs, +l: L.Link, +c: U32, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.none{}, parts, away}} : Maybe<&2, L.Call>}) -> {left(L.Link.calls(L.Link.put(l, c, L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.local{}, parts, away}))) == left(L.Link.calls(l)) : Nat}:
  add.back(due(0, L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.none{}, parts, away}), left(L.Link.calls(l)), left(L.Link.calls(L.Link.put(l, c, L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.local{}, parts, away}))), left.put(l, c, L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.none{}, parts, away}, L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.local{}, parts, away}, hx))

# an answer comes first, when there is none
def one.answer(+l: L.Link, +q: Mid, +c: U32, +cs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +o: Nat, +n: Nat,
  +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.none{}, parts, away}} : Maybe<&2, L.Call>}, +old: Spots(l, q, Con{c, cs}), +r: Rs.Rest(l, Mid.h(q), p, o), +hn: Li.Le(Nat.add(1n+length(cs), left(L.Link.calls(l))), 1n+n), +hr: {L.Runs.is_none(runs) || (I.has(Con{c, cs}, c) || I.Runs.stops(runs)) == True{} : Bool}) ->
  Stopped(l, L.Link.stop(answered.of(L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.none{}, parts, away}, l, c), c), q, cs, p, o, n):
  +m = {L.Link.put(l, c, L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.local{}, parts, away}) : L.Link}
  +k = {L.Link.far(m, w1, c) : L.Link}
  +j = {L.Link.push(k, w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(k, w1)), c), L.What.answer{}, c) : L.Link}
  +ek = {At.set.calls(m, w1, L.Side.with_near(L.Link.side(m, w1), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(m, w1)), c))) : {L.Link.calls(k) == L.Link.calls(m) : L.Dict(L.Call)}}
  +ej = {Equal.trans(L.Dict(L.Call), L.Link.calls(j), L.Link.calls(k), L.Link.calls(m), At.push.calls(k, w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(k, w1)), c), L.What.answer{}, c), ek) : {L.Link.calls(j) == L.Link.calls(m) : L.Dict(L.Call)}}
  +hy = {call.to(m, j, c, Some{L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.local{}, parts, away}}, ej, call.put(l, c, L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.local{}, parts, away})) : {I.call(j, c) == Some{L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.local{}, parts, away}} : Maybe<&2, L.Call>}}
  +t = {Tc.turn.then(l, k, j, Nil{}, Nil{}, Nil{}, Nil{}, Tc.turn.then(l, m, k, Nil{}, Nil{}, Nil{}, Nil{}, Tc.turn.put(False{}, False{}, l, c, L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.none{}, parts, away}, L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.local{}, parts, away}, hx, {==}, has.ans(runs, node, w1, t0, under, root, True{}, L.Answer.none{}, L.Answer.local{}, parts, away), Tc.new.ans(runs, node, w1, t0, under, root, True{}, True{}, L.Answer.none{}, L.Answer.local{}, parts, away, away), Unit{}), Tc.turn.far(m, w1, c)), Tc.turn.push(k, w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(k, w1)), c), L.What.answer{}, c)) : Tc.Turn(l, j, Nil{}, Nil{})}
  +rj = {Rs.rest.push(k, w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(k, w1)), c), L.What.answer{}, c, Mid.h(q), p, o, Rs.rest.far(m, w1, c, Mid.h(q), p, o, Rs.rest.put(l, Mid.h(q), c, L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.none{}, parts, away}, L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.local{}, parts, away}, p, o, p, o, hx, {==}, Rs.fits.of(l, Mid.h(q), p, o, c, L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.none{}, parts, away}, hx, r), step.same(W.count(~Unit, parts), I.one_if(Maybe.is_some(&2, U32, under)), p, o), r))) : Rs.Rest(j, Mid.h(q), p, o)}
  +el = {Equal.trans(Nat, left(L.Link.calls(j)), left(L.Link.calls(m)), left(L.Link.calls(l)), left.as(m, j, ej), same.left(runs, l, c, node, w1, t0, under, root, parts, away, hx)) : {left(L.Link.calls(j)) == left(L.Link.calls(l)) : Nat}}
  %Equal.sym(Maybe<&2, L.Call>, I.call(j, c), Some{L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.local{}, parts, away}}, hy) : Stopped(l, stop.of(read(_), j, c), q, cs, p, o, n)
  went.then(l, j, Stop.link(stop.of(L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.local{}, parts, away}, j, c)), q, List.append(&2, U32, Stop.more(stop.of(L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.local{}, parts, away}, j, c)), cs), p, o, n, t,
    one.stop(runs, j, q, c, cs, node, w1, t0, under, root, True{}, L.Answer.local{}, parts, away, p, o, n, hy, {==},
      An.answer(l, Mid.d(q), Mid.g(q), c, node, w1, t0, under, root, runs, parts, away, Con{c, cs}, Mid.zs(q), Mid.rs(q), Mid.os(q), Mid.ps(q), Mid.bs(q), Mid.ov(q), Mid.di(q), hx, old, hr), rj,
      (%Equal.sym(Nat, left(L.Link.calls(j)), left(L.Link.calls(l)), el) : Li.Le(Nat.add(1n+length(cs), _), 1n+n); hn)))

# it needs no answer
def one.settled(+l: L.Link, +q: Mid, +c: U32, +cs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +o: Nat, +n: Nat,
  +hx: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +ha: {Bool.not(is_open && L.Answer.is_none(ans)) == True{} : Bool}, +old: Spots(l, q, Con{c, cs}), +r: Rs.Rest(l, Mid.h(q), p, o), +hn: Li.Le(Nat.add(1n+length(cs), left(L.Link.calls(l))), 1n+n)) ->
  Stopped(l, L.Link.stop(l, c), q, cs, p, o, n):
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, t0, under, root, is_open, runs, ans, parts, away}}, hx) : Stopped(l, stop.of(read(_), l, c), q, cs, p, o, n)
  one.stop(runs, l, q, c, cs, node, w1, t0, under, root, is_open, ans, parts, away, p, o, n, hx, ha, old, r, hn)

def there.no(+l: L.Link, +c: U32, h: {I.call(l, c) == None{} : Maybe<&2, L.Call>}, -p: L.Call -> Bool, -b: Bool) -> {Bool.not(I.of(l, c, p) && b) == True{} : Bool}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, h) : {Bool.not(I.there(L.Call, _, p) && b) == True{} : Bool}
  {==}

def there.goes(+l: L.Link, +c: U32, h: {I.call(l, c) == None{} : Maybe<&2, L.Call>}) -> {Bool.not(I.c.goes(l, c)) == True{} : Bool}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, h) : {Bool.not(I.there(L.Call, _, y => I.Runs.goes(L.Call.runs(y)))) == True{} : Bool}
  {==}

def asked.for(b: Bool, +cs: L.Us(), +c: U32, -z: Bool) -> {b || (I.has(Con{c, cs}, c) || z) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(c, c), True{}, At.eq.refl(c)) : {(_ || I.has(cs, c)) || z == True{} : Bool}
      {==}

def one.round(m: Maybe<&2, L.Call>, +l: L.Link, +q: Mid, +c: U32, +cs: L.Us(), +p: Nat, +o: Nat, +n: Nat, +hx: {I.call(l, c) == m : Maybe<&2, L.Call>},
  +old: Spots(l, q, Con{c, cs}), +r: Rs.Rest(l, Mid.h(q), p, o), +hn: Li.Le(Nat.add(1n+length(cs), left(L.Link.calls(l))), 1n+n)) -> Stopped(l, L.Link.stop(answered.of(read(m), l, c), c), q, cs, p, o, n):
  match m:
    case None{}:
      %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, hx) : Stopped(l, stop.of(read(_), l, c), q, cs, p, o, n)
      one.no(l, q, c, cs, p, o, n, there.goes(l, c, hx), there.no(l, c, hx, x => L.Call.is_open(x), I.c.silent(l, c)), old, r, hn)
    case Some{L.Call{+node, +w1, +t0, +under, +root, True{}, +runs, L.Answer.none{}, +parts, +away}}:
      one.answer(l, q, c, cs, node, w1, t0, under, root, runs, parts, away, p, o, n, hx, old, r, hn, asked.for(L.Runs.is_none(runs), cs, c, I.Runs.stops(runs)))
    case Some{L.Call{+node, +w1, +t0, +under, +root, True{}, +runs, L.Answer.value{+v}, +parts, +away}}:
      one.settled(l, q, c, cs, node, w1, t0, under, root, True{}, runs, L.Answer.value{v}, parts, away, p, o, n, hx, {==}, old, r, hn)
    case Some{L.Call{+node, +w1, +t0, +under, +root, True{}, +runs, L.Answer.local{}, +parts, +away}}:
      one.settled(l, q, c, cs, node, w1, t0, under, root, True{}, runs, L.Answer.local{}, parts, away, p, o, n, hx, {==}, old, r, hn)
    case Some{L.Call{+node, +w1, +t0, +under, +root, False{}, +runs, +ans, +parts, +away}}:
      one.settled(l, q, c, cs, node, w1, t0, under, root, False{}, runs, ans, parts, away, p, o, n, hx, {==}, old, r, hn)

# All of them
# -----------

def Done(+l: L.Link, +m: L.Link, +q: Mid, -p: Nat, -o: Nat) -> Data:
  K.P2(Fine(m, q, Nil{}, p, o), Tc.Turn(l, m, Nil{}, Nil{}))

def done.then(+l: L.Link, +a: L.Link, +m: L.Link, +q: Mid, -p: Nat, -o: Nat, t: Tc.Turn(l, a, Nil{}, Nil{}), g: Done(a, m, q, p, o)) -> Done(l, m, q, p, o):
  match g:
    case Tuple{f, u}:
      Tuple{f, Tc.turn.then(l, a, m, Nil{}, Nil{}, Nil{}, Nil{}, t, u)}

def stops(n: Nat, cs: L.Us(), +l: L.Link, +q: Mid, +p: Nat, +o: Nat, f: Fine(l, q, cs, p, o), +hn: Li.Le(Nat.add(length(cs), left(L.Link.calls(l))), n)) -> Done(l, L.Link.stops(n, cs, l), q, p, o):
  match n cs f:
    case 0n Nil{} f:
      Tuple{f, Tc.turn.same(l)}
    case 0n Con{+c, +rest} _:
      K.ff(Done(l, L.Link.stops(0n, Con{c, rest}, l), q, p, o), hn)
    case 1n+_ Nil{} f:
      Tuple{f, Tc.turn.same(l)}
    case 1n++m Con{+c, +rest} Tuple{+old, +r}:
      +g = {one.round(I.call(l, c), l, q, c, rest, p, o, m, {==}, old, r, hn) : Stopped(l, round(l, c), q, rest, p, o, m)}
      %Equal.sym(L.Link, L.Stop.then(round(l, c), rest, more => k => L.Link.stops(m, more, k)), L.Link.stops(m, List.append(&2, U32, Stop.more(round(l, c)), rest), Stop.link(round(l, c))), then.is(round(l, c), rest, more => k => L.Link.stops(m, more, k))) : Done(l, _, q, p, o)
      done.then(l, Stop.link(round(l, c)), L.Link.stops(m, List.append(&2, U32, Stop.more(round(l, c)), rest), Stop.link(round(l, c))), q, p, o, went.turn(l, Stop.link(round(l, c)), q, List.append(&2, U32, Stop.more(round(l, c)), rest), p, o, m, g),
        stops(m, List.append(&2, U32, Stop.more(round(l, c)), rest), Stop.link(round(l, c)), q, p, o, went.fine(l, Stop.link(round(l, c)), q, List.append(&2, U32, Stop.more(round(l, c)), rest), p, o, m, g), went.less(l, Stop.link(round(l, c)), q, List.append(&2, U32, Stop.more(round(l, c)), rest), p, o, m, g)))
