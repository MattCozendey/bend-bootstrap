# A call that nobody runs any longer
# ==================================
#
# Written by mkfree.py. Link.tidy takes a call out when it is over, and Link.free_all ends all calls that the outside has of a root. Both keep the invariant.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./keys.bend as Ks
import ./atoms.bend as At
import ./tables.bend as Tb
import ./edits.bend as Ed
import ./rest.bend as Re
import ./rest_out.bend as Ro
import ./rest_steps.bend as Rs
import ./traces.bend as Tc
import ./stops.bend as St
import ./tidy.bend as Ti
import ./tidy_no.bend as Tn
import ./to_tidy.bend as Tt2
import ./out_no.bend as On
import ./free_new.bend as Fn
import ./free_at.bend as Fa
import ./free_stop.bend as Fs

# the same with other lists
def with(+q: St.Mid, +zs: L.Us(), +rs: L.Us(), +os: L.Us(), +ps: L.Us()) -> St.Mid:
  St.Mid{St.Mid.d(q), St.Mid.g(q), St.Mid.h(q), zs, rs, os, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}

# after a step: the link is fine, and so much changed for the talks
# b: a call that is done can have a new value
def Thens(+b: Bool, +l: L.Link, +m: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, -cut: L.Us(), -done: L.Us()) -> Data:
  K.P2(St.Fine(m, q, cs, p, o), Tc.Turns(b, l, m, cut, done))

def Then(+l: L.Link, +m: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, -cut: L.Us(), -done: L.Us()) -> Data:
  Thens(False{}, l, m, q, cs, p, o, cut, done)

def thens.fine(-b: Bool, +l: L.Link, +m: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, -cut: L.Us(), -done: L.Us(), h: Thens(b, l, m, q, cs, p, o, cut, done)) -> St.Fine(m, q, cs, p, o):
  match h:
    case Tuple{f, _}:
      f

def thens.turn(+b: Bool, +l: L.Link, +m: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, -cut: L.Us(), -done: L.Us(), h: Thens(b, l, m, q, cs, p, o, cut, done)) -> Tc.Turns(b, l, m, cut, done):
  match h:
    case Tuple{_, t}:
      t

def then.fine(+l: L.Link, +m: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, -cut: L.Us(), -done: L.Us(), h: Then(l, m, q, cs, p, o, cut, done)) -> St.Fine(m, q, cs, p, o):
  match h:
    case Tuple{f, _}:
      f

def then.turn(+l: L.Link, +m: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, -cut: L.Us(), -done: L.Us(), h: Then(l, m, q, cs, p, o, cut, done)) -> Tc.Turn(l, m, cut, done):
  match h:
    case Tuple{_, t}:
      t

def fine.spots(+l: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, h: St.Fine(l, q, cs, p, o)) -> St.Spots(l, q, cs):
  match h:
    case Tuple{a, _}:
      a

def fine.rest(+l: L.Link, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, h: St.Fine(l, q, cs, p, o)) -> Rs.Rest(l, St.Mid.h(q), p, o):
  match h:
    case Tuple{_, r}:
      r

# What is known of a call that is there
# -------------------------------------

def at.is(-l: L.Link, -c: U32, -x: L.Call, -p: L.Call -> Bool, -b: Bool, h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, e: {p(x) == b : Bool}) -> {I.of(l, c, p) == b : Bool}:
  Equal.trans(Bool, I.of(l, c, p), p(x), b, At.of.at(l, c, x, p, h), e)

def at.has(-l: L.Link, -c: U32, -m: Maybe<&2, L.Call>, h: {I.call(l, c) == m : Maybe<&2, L.Call>}) -> {I.c.has(l, c) == Maybe.is_some(&2, L.Call, m) : Bool}:
  Equal.cong(Maybe<&2, L.Call>, Bool, z => Maybe.is_some(&2, L.Call, z), I.call(l, c), m, h)

def no.of(-l: L.Link, -c: U32, h: {I.call(l, c) == None{} : Maybe<&2, L.Call>}, -b: Bool) -> {Bool.not(I.c.has(l, c)) || b == True{} : Bool}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, h) : {Bool.not(Maybe.is_some(&2, L.Call, _)) || b == True{} : Bool}
  {==}

def or.true(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {a || b == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or.left(-a: Bool, -b: Bool, h: {a == True{} : Bool}) -> {a || b == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {_ || b == True{} : Bool}
  {==}

# Link.tidy
# ---------

def fitted.out(+l: L.Link, +c: U32, +x: L.Call, g: Rs.Fitted(l)) -> Rs.Fitted(L.Link.tidy.if(True{}, l, c, x)):
  Rs.fitted.same(l, L.Link.tidy.if(True{}, l, c, x), L.Link.side(l, L.Who.one{}), Ed.out.side(l, c, x, L.Who.one{}), Ed.out.side(l, c, x, L.Who.two{}), Ed.out.side(l, c, x, L.Who.out{}), g)

def rest.out(+l: L.Link, +h: Re.Held, +c: U32, +x: L.Call, +p: Nat, +o: Nat, +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, no: {L.Call.is_open(x) == False{} : Bool}, r: Rs.Rest(l, h, p, o)) -> Rs.Rest(L.Link.tidy.if(True{}, l, c, x), h, p, o):
  match r:
    case Tuple{t, g}:
      Tuple{Ro.out.rest(l, h, c, x, p, o, hx, no, t), fitted.out(l, c, x, g)}

def tidied.of(b: Bool, +x: L.Call, l: L.Link, +c: U32) -> L.Link:
  L.Link.tidy.if(b && Bool.not(L.Call.is_open(x)) && L.Runs.is_none(L.Call.runs(x)), l, c, x)

def tidied(+m: Maybe<&2, L.Call>, l: L.Link, +c: U32) -> L.Link:
  tidied.of(Maybe.is_some(&2, L.Call, m), St.read(m), l, c)

def tidy.no(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +rs: L.Us(), +os: L.Us(), +ps: L.Us(), +p: Nat, +o: Nat, f: St.Fine(l, with(q, Con{c, zs}, rs, os, ps), Nil{}, p, o), hp: {Bool.not(I.c.has(l, c)) || (I.c.open(l, c) || Bool.not(I.c.idle(l, c))) == True{} : Bool}, hr: {Bool.not(I.c.open(l, c) && (I.c.silent(l, c) && Bool.not(I.c.goes(l, c)))) || I.x.freed(l, I.X{Nil{}, Con{c, zs}, rs, os, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c) == True{} : Bool}) ->
  Then(l, l, with(q, zs, rs, os, ps), Nil{}, p, o, Nil{}, Nil{}):
  match f:
    case Tuple{old, r}:
      Tuple{Tuple{Tn.tidy_no(l, St.Mid.d(q), St.Mid.g(q), c, Nil{}, zs, rs, os, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old, hp, hr), r}, Tc.turn.same(l)}

def tidy.busy(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +rs: L.Us(), +os: L.Us(), +ps: L.Us(), +p: Nat, +o: Nat, +x: L.Call, +h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, f: St.Fine(l, with(q, Con{c, zs}, rs, os, ps), Nil{}, p, o), hx: {L.Call.is_open(x) || Bool.not(L.Runs.is_none(L.Call.runs(x))) == True{} : Bool}, hr: {Bool.not(I.c.open(l, c) && (I.c.silent(l, c) && Bool.not(I.c.goes(l, c)))) || I.x.freed(l, I.X{Nil{}, Con{c, zs}, rs, os, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c) == True{} : Bool}) ->
  Then(l, l, with(q, zs, rs, os, ps), Nil{}, p, o, Nil{}, Nil{}):
  tidy.no(l, q, c, zs, rs, os, ps, p, o, f, or.true(Bool.not(I.c.has(l, c)), I.c.open(l, c) || Bool.not(I.c.idle(l, c)),
    (%Equal.sym(Bool, I.c.open(l, c), L.Call.is_open(x), At.of.at(l, c, x, y => L.Call.is_open(y), h)) : {_ || Bool.not(I.c.idle(l, c)) == True{} : Bool};
      %Equal.sym(Bool, I.c.idle(l, c), L.Runs.is_none(L.Call.runs(x)), At.of.at(l, c, x, y => L.Runs.is_none(L.Call.runs(y)), h)) : {L.Call.is_open(x) || Bool.not(_) == True{} : Bool}; hx)), hr)

def tidy.one(m: Maybe<&2, L.Call>, +l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +rs: L.Us(), +os: L.Us(), +ps: L.Us(), +p: Nat, +o: Nat, +h: {I.call(l, c) == m : Maybe<&2, L.Call>}, +f: St.Fine(l, with(q, Con{c, zs}, rs, os, ps), Nil{}, p, o), +hr: {Bool.not(I.c.open(l, c) && (I.c.silent(l, c) && Bool.not(I.c.goes(l, c)))) || I.x.freed(l, I.X{Nil{}, Con{c, zs}, rs, os, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c) == True{} : Bool}) ->
  Then(l, tidied(m, l, c), with(q, zs, rs, os, ps), Nil{}, p, o, Nil{}, Nil{}):
  match m:
    case None{}:
      tidy.no(l, q, c, zs, rs, os, ps, p, o, f, no.of(l, c, h, I.c.open(l, c) || Bool.not(I.c.idle(l, c))), hr)
    case Some{L.Call{+node, +w1, +t0, +under, +root, True{}, +runs, +ans, +parts, +away}}:
      tidy.busy(l, q, c, zs, rs, os, ps, p, o, L.Call{node, w1, t0, under, root, True{}, runs, ans, parts, away}, h, f, {==}, hr)
    case Some{L.Call{+node, +w1, +t0, +under, +root, False{}, L.Runs.at{+w}, +ans, +parts, +away}}:
      tidy.busy(l, q, c, zs, rs, os, ps, p, o, L.Call{node, w1, t0, under, root, False{}, L.Runs.at{w}, ans, parts, away}, h, f, {==}, hr)
    case Some{L.Call{+node, +w1, +t0, +under, +root, False{}, L.Runs.new{+w}, +ans, +parts, +away}}:
      tidy.busy(l, q, c, zs, rs, os, ps, p, o, L.Call{node, w1, t0, under, root, False{}, L.Runs.new{w}, ans, parts, away}, h, f, {==}, hr)
    case Some{L.Call{+node, +w1, +t0, +under, +root, False{}, L.Runs.stop{+w}, +ans, +parts, +away}}:
      tidy.busy(l, q, c, zs, rs, os, ps, p, o, L.Call{node, w1, t0, under, root, False{}, L.Runs.stop{w}, ans, parts, away}, h, f, {==}, hr)
    case Some{L.Call{+node, +w1, +t0, +under, +root, False{}, L.Runs.none{}, +ans, +parts, +away}}:
      Tuple{Tuple{Ti.tidy(l, St.Mid.d(q), St.Mid.g(q), c, node, w1, t0, under, root, ans, parts, away, Nil{}, zs, rs, os, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), h, fine.spots(l, with(q, Con{c, zs}, rs, os, ps), Nil{}, p, o, f)),
          rest.out(l, St.Mid.h(q), c, L.Call{node, w1, t0, under, root, False{}, L.Runs.none{}, ans, parts, away}, p, o, h, {==}, fine.rest(l, with(q, Con{c, zs}, rs, os, ps), Nil{}, p, o, f))}, Tc.turn.out(l, c, L.Call{node, w1, t0, under, root, False{}, L.Runs.none{}, ans, parts, away}, h, {==}, {==})}

# One call that the outside has
# -----------------------------

# what is left of a call that is asked for: all but the calls outside
def bare(x: L.Call) -> Maybe<&2, L.Call>:
  Some{L.Call.with_away(x, Tr.Tree.none{})}

def Same(-l: L.Link, -m: L.Link, -e: U32) -> Data:
  {Tc.ask(L.Call, m, e, bare) == Tc.ask(L.Call, l, e, bare) : Maybe<&2, L.Call>}

def bare.back(+c: U32, x: L.Call) -> {bare(Ed.back.f(c, x)) == bare(x) : Maybe<&2, L.Call>}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def same.back(+l: L.Link, w: L.Who, m: Maybe<&2, U32>, +c: U32, +e: U32) -> Same(l, L.Link.back(l, w, m, c), e):
  match w m:
    case L.Who.out{} Some{+k}:
      Tc.ask.edit.at(L.Call, I.call(l, k), l, k, Ed.back.f(c), e, bare, {==}, +x => bare.back(c, x))
    case L.Who.out{} None{}:
      {==}
    case L.Who.one{} _:
      {==}
    case L.Who.two{} _:
      {==}

def pick.no(-B: Data, -b: Bool, -u: Maybe<&2, B>, -a: Maybe<&2, B>, h: {b == False{} : Bool}) -> {Tb.pick(B, b, u, a) == a : Maybe<&2, B>}:
  %Equal.sym(Bool, b, False{}, h) : {Tb.pick(B, _, u, a) == a : Maybe<&2, B>}
  {==}

def same.put(+l: L.Link, +c: U32, +y: L.Call, +e: U32, ne: {U32.is_eq(c, e) == False{} : Bool}) -> Same(l, L.Link.put(l, c, y), e):
  Equal.trans(Maybe<&2, L.Call>, Tc.ask(L.Call, L.Link.put(l, c, y), e, bare), Tb.pick(L.Call, U32.is_eq(c, e), bare(y), Tc.ask(L.Call, l, e, bare)), Tc.ask(L.Call, l, e, bare),
    Tc.ask.put(L.Call, l, c, y, e, bare), pick.no(L.Call, U32.is_eq(c, e), bare(y), Tc.ask(L.Call, l, e, bare), ne))

def same.out(+l: L.Link, +c: U32, +x: L.Call, +e: U32, ne: {U32.is_eq(c, e) == False{} : Bool}) -> Same(l, L.Link.tidy.if(True{}, l, c, x), e):
  %Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.tidy.if(True{}, l, c, x)), Tr.Tree.del(~L.Call, L.Link.calls(l), c), Ed.out.calls(l, c, x)) :
    {I.by(L.Call, L.Call, Tr.Tree.get(~L.Call, _, e), bare) == Tc.ask(L.Call, l, e, bare) : Maybe<&2, L.Call>}
  %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.del(~L.Call, L.Link.calls(l), c), e), Tb.pick(L.Call, U32.is_eq(c, e), None{}, I.call(l, e)), Tb.dict.del(~L.Call, L.Link.calls(l), c, e)) :
    {I.by(L.Call, L.Call, _, bare) == Tc.ask(L.Call, l, e, bare) : Maybe<&2, L.Call>}
  Equal.cong(Maybe<&2, L.Call>, Maybe<&2, L.Call>, z => I.by(L.Call, L.Call, z, bare), Tb.pick(L.Call, U32.is_eq(c, e), None{}, I.call(l, e)), I.call(l, e), pick.no(L.Call, U32.is_eq(c, e), None{}, I.call(l, e), ne))

def same.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call, +e: U32, ne: {U32.is_eq(c, e) == False{} : Bool}) -> Same(l, L.Link.tidy.if(b, l, c, x), e):
  match b:
    case True{}:
      same.out(l, c, x, e, ne)
    case False{}:
      {==}

def same.then(-l: L.Link, -m: L.Link, -n: L.Link, -e: U32, a: Same(l, m, e), b: Same(m, n, e)) -> Same(l, n, e):
  Equal.trans(Maybe<&2, L.Call>, Tc.ask(L.Call, n, e, bare), Tc.ask(L.Call, m, e, bare), Tc.ask(L.Call, l, e, bare), b, a)

def freed(+m: Maybe<&2, L.Call>, l: L.Link, +c: U32) -> L.Link:
  L.Runs.free(L.Call.runs(St.read(m)), l, c, St.read(m))

def unrun(+l: L.Link, +c: U32, +y: L.Call, +w: L.Who, +root: Maybe<&2, U32>) -> L.Link:
  L.Link.back(L.Link.del_work(L.Link.put(l, c, y), w, c), w, root, c)

def same.unrun(+l: L.Link, +c: U32, +y: L.Call, +w: L.Who, +root: Maybe<&2, U32>, +e: U32, ne: {U32.is_eq(c, e) == False{} : Bool}) -> Same(l, unrun(l, c, y, w, root), e):
  +m = {L.Link.put(l, c, y) : L.Link}
  +k = {L.Link.del_work(m, w, c) : L.Link}
  same.then(l, k, L.Link.back(k, w, root, c), e, same.then(l, m, k, e, same.put(l, c, y, e, ne), Tc.ask.to(L.Call, m, k, e, bare, At.set.calls(m, w, L.Side.del_work(L.Link.side(m, w), c)))), same.back(k, w, root, c, e))

def same.free(m: Maybe<&2, L.Call>, +l: L.Link, +c: U32, +e: U32, ne: {U32.is_eq(c, e) == False{} : Bool}) -> Same(l, freed(m, l, c), e):
  match m:
    case None{}:
      {==}
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.none{}, +ans, +parts, +away}}:
      {==}
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.new{+w0}, +ans, +parts, +away}}:
      same.unrun(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, w0, root, e, ne)
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.at{+w0}, +ans, +parts, +away}}:
      same.unrun(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, w0, root, e, ne)
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.stop{+w0}, +ans, +parts, +away}}:
      same.unrun(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, w0, root, e, ne)

def none.know(q: Tc.Four) -> Data:
  match q:
    case Tc.Four{l, _, cs, _}:
      K.P2(Ev.Every(k => {Tb.pick(Tc.Has, I.has(cs, k), None{}, Tc.has(l, k)) == Tc.has(l, k) : Maybe<&2, Tc.Has>}), Ev.Every(k => Tc.Gone(Tc.Has, I.has(cs, k), Tc.new(l, k), Tc.new(l, k))))

def none.goal(q: Tc.Four, +k: U32) -> Data:
  match q:
    case Tc.Four{l, _, cs, _}:
      Tc.Turn.at(l, l, Nil{}, cs, k)

def none.each(+q: Tc.Four, +hs: none.know(q), +k: U32) -> none.goal(q, k):
  match q hs:
    case Tc.Four{+l, _, +cs, _} Tuple{+hs, +hn}:
      Tuple{{==}, Tuple{Equal.sym(Maybe<&2, Tc.Has>, Tb.pick(Tc.Has, I.has(cs, k), None{}, Tc.has(l, k)), Tc.has(l, k), Ev.out(j => {Tb.pick(Tc.Has, I.has(cs, j), None{}, Tc.has(l, j)) == Tc.has(l, j) : Maybe<&2, Tc.Has>}, hs, k)), Tuple{Ev.out(j => Tc.Gone(Tc.Has, I.has(cs, j), Tc.new(l, j), Tc.new(l, j)), hn, k), Tc.few.same(Tc.Val, Tc.val(l, k))}}}

type First is Data:
  First{l: L.Link, c: U32}

def first.know(q: First) -> Data:
  match q:
    case First{l, c}:
      {Tc.has(l, c) == None{} : Maybe<&2, Tc.Has>}

def first.goal(q: First, +k: U32) -> Data:
  match q:
    case First{l, c}:
      {Tb.pick(Tc.Has, I.has([c], k), None{}, Tc.has(l, k)) == Tc.has(l, k) : Maybe<&2, Tc.Has>}

def first.each(+q: First, +h: first.know(q), +k: U32) -> first.goal(q, k):
  match q:
    case First{+l, +c}:
      %At.or.false(U32.is_eq(c, k)) : {Tb.pick(Tc.Has, _, None{}, Tc.has(l, k)) == Tc.has(l, k) : Maybe<&2, Tc.Has>}
      Tc.same.if(Tc.Has, U32.is_eq(c, k), l, c, k, None{}, Tc.Call.has, {==}, h)

def none.first(+l: L.Link, +c: U32, +h: {Tc.has(l, c) == None{} : Maybe<&2, Tc.Has>}) -> Ev.Every(k => {Tb.pick(Tc.Has, I.has([c], k), None{}, Tc.has(l, k)) == Tc.has(l, k) : Maybe<&2, Tc.Has>}):
  Ev.in(~First, ~first.know, ~first.goal, ~first.each, First{l, c}, h)

def new.know(q: First) -> Data:
  match q:
    case First{l, c}:
      {Tc.new(l, c) == None{} : Maybe<&2, Tc.Has>}

def new.goal(q: First, +k: U32) -> Data:
  match q:
    case First{l, c}:
      Tc.Gone(Tc.Has, I.has([c], k), Tc.new(l, k), Tc.new(l, k))

def new.if(b: Bool, l: L.Link, +c: U32, +k: U32, e: {U32.is_eq(c, k) == b : Bool}, h: {Tc.new(l, c) == None{} : Maybe<&2, Tc.Has>}) -> Tc.Gone(Tc.Has, b, Tc.new(l, k), Tc.new(l, k)):
  match b:
    case True{}:
      %Q.eq.of(c, k, e) : {Tc.new(l, _) == None{} : Maybe<&2, Tc.Has>}
      h
    case False{}:
      Tc.few.same(Tc.Has, Tc.new(l, k))

def new.each(+q: First, +h: new.know(q), +k: U32) -> new.goal(q, k):
  match q:
    case First{+l, +c}:
      %At.or.false(U32.is_eq(c, k)) : Tc.Gone(Tc.Has, _, Tc.new(l, k), Tc.new(l, k))
      new.if(U32.is_eq(c, k), l, c, k, {==}, h)

def new.first(+l: L.Link, +c: U32, +h: {Tc.new(l, c) == None{} : Maybe<&2, Tc.Has>}) -> Ev.Every(k => Tc.Gone(Tc.Has, I.has([c], k), Tc.new(l, k), Tc.new(l, k))):
  Ev.in(~First, ~new.know, ~new.goal, ~new.each, First{l, c}, h)

# nobody had it
def turn.none(+l: L.Link, +c: U32, +h: K.P2({Tc.has(l, c) == None{} : Maybe<&2, Tc.Has>}, {Tc.new(l, c) == None{} : Maybe<&2, Tc.Has>})) -> Tc.Turn(l, l, Nil{}, [c]):
  Tuple{{==}, Ev.in(~Tc.Four, ~none.know, ~none.goal, ~none.each, Tc.Four{l, l, [c], Nil{}}, Tuple{none.first(l, c, K.p2.fst({Tc.has(l, c) == None{} : Maybe<&2, Tc.Has>}, {Tc.new(l, c) == None{} : Maybe<&2, Tc.Has>}, h)), new.first(l, c, K.p2.snd({Tc.has(l, c) == None{} : Maybe<&2, Tc.Has>}, {Tc.new(l, c) == None{} : Maybe<&2, Tc.Has>}, h))})}

# the root of a call stays
def root.free(+l: L.Link, +c: U32, +x: L.Call, +y: L.Call, +w: L.Who, +root: Maybe<&2, U32>, +rs: L.Us(), +h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>},
  e: {I.there(U32, L.Call.root(x), (+r) => I.has(rs, r)) == I.there(U32, L.Call.root(y), (+r) => I.has(rs, r)) : Bool}) ->
  {I.of(unrun(l, c, y, w, root), c, y => I.there(U32, L.Call.root(y), (+r) => I.has(rs, r))) == I.of(l, c, y => I.there(U32, L.Call.root(y), (+r) => I.has(rs, r))) : Bool}:
  +m = {L.Link.put(l, c, y) : L.Link}
  +k = {L.Link.del_work(m, w, c) : L.Link}
  Equal.trans(Bool, I.of(L.Link.back(k, w, root, c), c, y => I.there(U32, L.Call.root(y), (+r) => I.has(rs, r))), I.of(k, c, y => I.there(U32, L.Call.root(y), (+r) => I.has(rs, r))), I.of(l, c, y => I.there(U32, L.Call.root(y), (+r) => I.has(rs, r))),
    Ed.back.keep(k, w, root, c, c, y => I.there(U32, L.Call.root(y), (+r) => I.has(rs, r)), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}),
    Equal.trans(Bool, I.of(k, c, y => I.there(U32, L.Call.root(y), (+r) => I.has(rs, r))), I.of(m, c, y => I.there(U32, L.Call.root(y), (+r) => I.has(rs, r))), I.of(l, c, y => I.there(U32, L.Call.root(y), (+r) => I.has(rs, r))), At.of.to(m, k, c, y => I.there(U32, L.Call.root(y), (+r) => I.has(rs, r)), At.set.calls(m, w, L.Side.del_work(L.Link.side(m, w), c))),
      At.of.keep(l, c, x, y, c, y => I.there(U32, L.Call.root(y), (+r) => I.has(rs, r)), h, e)))

# from the clause of the calls that are to be freed
def outed.root(b: Bool, z: Bool, -u: Bool, h: {Tt.so(b && True{}, z && u) == True{} : Bool}, hb: {b == True{} : Bool}) -> {z == True{} : Bool}:
  match b z:
    case True{} True{}:
      {==}
    case True{} False{}:
      h
    case False{} _:
      K.ff({z == True{} : Bool}, hb)

def has.first(+c: U32, -b: Bool) -> {U32.is_eq(c, c) || b == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(c, c), True{}, At.eq.refl(c)) : {_ || b == True{} : Bool}
  {==}

def rooted(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +rs: L.Us(), +os: L.Us(), +ps: L.Us(), +x: L.Call, +h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, +old: St.Spots(l, with(q, zs, rs, Con{c, os}, ps), Nil{})) -> {I.of(l, c, y => I.there(U32, L.Call.root(y), (+r) => I.has(rs, r))) == True{} : Bool}:
  outed.root(I.has(Con{c, os}, c), I.of(l, c, y => I.there(U32, L.Call.root(y), (+r) => I.has(rs, r))), I.c.idle(l, c) || (I.c.new(l, c, L.Who.out{}) || (I.c.at(l, c, L.Who.out{}) || I.c.stop(l, c, L.Who.out{}))),
    (%at.has(l, c, Some{x}, h) : {Tt.so(I.has(Con{c, os}, c) && _, I.of(l, c, y => I.there(U32, L.Call.root(y), (+r) => I.has(rs, r))) && (I.c.idle(l, c) || (I.c.new(l, c, L.Who.out{}) || (I.c.at(l, c, L.Who.out{}) || I.c.stop(l, c, L.Who.out{}))))) == True{} : Bool};
      Ge.outed(l, St.Mid.d(q), St.Mid.g(q), I.X{Nil{}, zs, rs, Con{c, os}, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, old, L.Who.one{}, c, 0, 0)), has.first(c, I.has(os, c)))

def none.free(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +rs: L.Us(), +os: L.Us(), +ps: L.Us(), +p: Nat, +o: Nat, f: St.Fine(l, with(q, zs, rs, Con{c, os}, ps), Nil{}, p, o), hz: {Bool.not(I.c.has(l, c)) || I.c.idle(l, c) == True{} : Bool}) -> St.Fine(l, with(q, Con{c, zs}, rs, os, ps), Nil{}, p, o):
  match f:
    case Tuple{+old, r}:
      Tuple{Tt2.to_tidy(l, St.Mid.d(q), St.Mid.g(q), c, Nil{}, zs, rs, os, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), On.out_no(l, St.Mid.d(q), St.Mid.g(q), c, Nil{}, zs, rs, os, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old, hz)), r}

# Link.free and Link.tidy
def freed.tidied(m: Maybe<&2, L.Call>, l: L.Link, +c: U32) -> L.Link:
  L.Link.tidy(freed(m, l, c), c)

def thens.more(+b0: Bool, +l: L.Link, +a: L.Link, +m: L.Link, +q: St.Mid, -p: Nat, -o: Nat, +cut: L.Us(), +done: L.Us(), t: Tc.Turns(b0, l, a, cut, done), g: Then(a, m, q, Nil{}, p, o, Nil{}, Nil{})) -> Thens(b0, l, m, q, Nil{}, p, o, cut, done):
  match g:
    case Tuple{f, u}:
      Tuple{f, Tc.turns.then(b0, l, a, m, cut, done, Nil{}, Nil{}, t, Tc.turn.weak(b0, a, m, Nil{}, Nil{}, u))}

def then.more(+l: L.Link, +a: L.Link, +m: L.Link, +q: St.Mid, -p: Nat, -o: Nat, +cut: L.Us(), +done: L.Us(), t: Tc.Turn(l, a, cut, done), g: Then(a, m, q, Nil{}, p, o, Nil{}, Nil{})) -> Then(l, m, q, Nil{}, p, o, cut, done):
  match g:
    case Tuple{f, u}:
      Tuple{f, Tc.turn.then(l, a, m, cut, done, Nil{}, Nil{}, t, u)}

def free.new(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +rs: L.Us(), +os: L.Us(), +ps: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +w0: L.Who, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +o: Nat, +h: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}} : Maybe<&2, L.Call>}, +f: St.Fine(l, with(q, zs, rs, Con{c, os}, ps), Nil{}, p, o)) ->
  Then(l, L.Link.tidy(unrun(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, w0, root), c), with(q, zs, rs, os, ps), Nil{}, p, o, Nil{}, [c]):
  +old = {fine.spots(l, with(q, zs, rs, Con{c, os}, ps), Nil{}, p, o, f) : St.Spots(l, with(q, zs, rs, Con{c, os}, ps), Nil{})}
  +r = {fine.rest(l, with(q, zs, rs, Con{c, os}, ps), Nil{}, p, o, f) : Rs.Rest(l, St.Mid.h(q), p, o)}
  +m = {L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}) : L.Link}
  +j = {L.Link.del_work(m, w0, c) : L.Link}
  +b = {L.Link.back(j, w0, root, c) : L.Link}
  +g = {Tuple{Fn.free_new(l, St.Mid.d(q), St.Mid.g(q), c, node, w1, t0, under, root, is_open, w0, ans, parts, away, Nil{}, zs, rs, os, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), h, old),
    Rs.rest.back(j, w0, root, c, St.Mid.h(q), p, o, Rs.rest.work(m, w0, c, St.Mid.h(q), p, o, Rs.rest.put(l, St.Mid.h(q), c, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, p, o, p, o, h, {==}, Rs.fits.of(l, St.Mid.h(q), p, o, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}, h, r),
      Rs.step.same(W.count(~Unit, parts), I.one_if(is_open && Maybe.is_some(&2, U32, under)), p, o), r)))} : St.Fine(b, with(q, Con{c, zs}, rs, os, ps), Nil{}, p, o)}
  +t = {Tc.turn.then(l, j, b, Nil{}, [c], Nil{}, Nil{}, Tc.turn.then(l, m, j, Nil{}, [c], Nil{}, Nil{}, Tc.turn.put(False{}, True{}, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, h, St.turn.opn(is_open, node, w1, t0, under, root, L.Runs.new{w0}, L.Runs.none{}, ans, ans, parts, away), {==}, {==}, Tc.val.runs(is_open, node, w1, t0, under, root, L.Runs.new{w0}, L.Runs.none{}, ans, parts, away)), Tc.turn.work(m, w0, c)), Tc.turn.back(j, w0, root, c)) : Tc.Turn(l, b, Nil{}, [c])}
  +hr = {or.true(Bool.not(I.c.open(b, c) && (I.c.silent(b, c) && Bool.not(I.c.goes(b, c)))), I.x.freed(b, I.X{Nil{}, Con{c, zs}, rs, os, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c), Equal.trans(Bool, I.of(b, c, y => I.there(U32, L.Call.root(y), (+r) => I.has(rs, r))), I.of(l, c, y => I.there(U32, L.Call.root(y), (+r) => I.has(rs, r))), True{}, root.free(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, w0, root, rs, h, {==}), rooted(l, q, c, zs, rs, os, ps, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away}, h, old))) : {Bool.not(I.c.open(b, c) && (I.c.silent(b, c) && Bool.not(I.c.goes(b, c)))) || I.x.freed(b, I.X{Nil{}, Con{c, zs}, rs, os, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c) == True{} : Bool}}
  then.more(l, b, L.Link.tidy(b, c), with(q, zs, rs, os, ps), p, o, Nil{}, [c], t, tidy.one(I.call(b, c), b, q, c, zs, rs, os, ps, p, o, {==}, g, hr))

def free.at(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +rs: L.Us(), +os: L.Us(), +ps: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +w0: L.Who, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +o: Nat, +h: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}} : Maybe<&2, L.Call>}, +f: St.Fine(l, with(q, zs, rs, Con{c, os}, ps), Nil{}, p, o)) ->
  Then(l, L.Link.tidy(unrun(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, w0, root), c), with(q, zs, rs, os, ps), Nil{}, p, o, Nil{}, [c]):
  +old = {fine.spots(l, with(q, zs, rs, Con{c, os}, ps), Nil{}, p, o, f) : St.Spots(l, with(q, zs, rs, Con{c, os}, ps), Nil{})}
  +r = {fine.rest(l, with(q, zs, rs, Con{c, os}, ps), Nil{}, p, o, f) : Rs.Rest(l, St.Mid.h(q), p, o)}
  +m = {L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}) : L.Link}
  +j = {L.Link.del_work(m, w0, c) : L.Link}
  +b = {L.Link.back(j, w0, root, c) : L.Link}
  +g = {Tuple{Fa.free_at(l, St.Mid.d(q), St.Mid.g(q), c, node, w1, t0, under, root, is_open, w0, ans, parts, away, Nil{}, zs, rs, os, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), h, old),
    Rs.rest.back(j, w0, root, c, St.Mid.h(q), p, o, Rs.rest.work(m, w0, c, St.Mid.h(q), p, o, Rs.rest.put(l, St.Mid.h(q), c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, p, o, p, o, h, {==}, Rs.fits.of(l, St.Mid.h(q), p, o, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}, h, r),
      Rs.step.same(W.count(~Unit, parts), I.one_if(is_open && Maybe.is_some(&2, U32, under)), p, o), r)))} : St.Fine(b, with(q, Con{c, zs}, rs, os, ps), Nil{}, p, o)}
  +t = {Tc.turn.then(l, j, b, Nil{}, [c], Nil{}, Nil{}, Tc.turn.then(l, m, j, Nil{}, [c], Nil{}, Nil{}, Tc.turn.put(False{}, True{}, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, h, St.turn.opn(is_open, node, w1, t0, under, root, L.Runs.at{w0}, L.Runs.none{}, ans, ans, parts, away), {==}, {==}, Tc.val.runs(is_open, node, w1, t0, under, root, L.Runs.at{w0}, L.Runs.none{}, ans, parts, away)), Tc.turn.work(m, w0, c)), Tc.turn.back(j, w0, root, c)) : Tc.Turn(l, b, Nil{}, [c])}
  +hr = {or.true(Bool.not(I.c.open(b, c) && (I.c.silent(b, c) && Bool.not(I.c.goes(b, c)))), I.x.freed(b, I.X{Nil{}, Con{c, zs}, rs, os, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c), Equal.trans(Bool, I.of(b, c, y => I.there(U32, L.Call.root(y), (+r) => I.has(rs, r))), I.of(l, c, y => I.there(U32, L.Call.root(y), (+r) => I.has(rs, r))), True{}, root.free(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, w0, root, rs, h, {==}), rooted(l, q, c, zs, rs, os, ps, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away}, h, old))) : {Bool.not(I.c.open(b, c) && (I.c.silent(b, c) && Bool.not(I.c.goes(b, c)))) || I.x.freed(b, I.X{Nil{}, Con{c, zs}, rs, os, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c) == True{} : Bool}}
  then.more(l, b, L.Link.tidy(b, c), with(q, zs, rs, os, ps), p, o, Nil{}, [c], t, tidy.one(I.call(b, c), b, q, c, zs, rs, os, ps, p, o, {==}, g, hr))

def free.stop(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +rs: L.Us(), +os: L.Us(), +ps: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +w0: L.Who, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +o: Nat, +h: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}} : Maybe<&2, L.Call>}, +f: St.Fine(l, with(q, zs, rs, Con{c, os}, ps), Nil{}, p, o)) ->
  Then(l, L.Link.tidy(unrun(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, w0, root), c), with(q, zs, rs, os, ps), Nil{}, p, o, Nil{}, [c]):
  +old = {fine.spots(l, with(q, zs, rs, Con{c, os}, ps), Nil{}, p, o, f) : St.Spots(l, with(q, zs, rs, Con{c, os}, ps), Nil{})}
  +r = {fine.rest(l, with(q, zs, rs, Con{c, os}, ps), Nil{}, p, o, f) : Rs.Rest(l, St.Mid.h(q), p, o)}
  +m = {L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}) : L.Link}
  +j = {L.Link.del_work(m, w0, c) : L.Link}
  +b = {L.Link.back(j, w0, root, c) : L.Link}
  +g = {Tuple{Fs.free_stop(l, St.Mid.d(q), St.Mid.g(q), c, node, w1, t0, under, root, is_open, w0, ans, parts, away, Nil{}, zs, rs, os, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), h, old),
    Rs.rest.back(j, w0, root, c, St.Mid.h(q), p, o, Rs.rest.work(m, w0, c, St.Mid.h(q), p, o, Rs.rest.put(l, St.Mid.h(q), c, L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, p, o, p, o, h, {==}, Rs.fits.of(l, St.Mid.h(q), p, o, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}, h, r),
      Rs.step.same(W.count(~Unit, parts), I.one_if(is_open && Maybe.is_some(&2, U32, under)), p, o), r)))} : St.Fine(b, with(q, Con{c, zs}, rs, os, ps), Nil{}, p, o)}
  +t = {Tc.turn.then(l, j, b, Nil{}, [c], Nil{}, Nil{}, Tc.turn.then(l, m, j, Nil{}, [c], Nil{}, Nil{}, Tc.turn.put(False{}, True{}, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, h, St.turn.opn(is_open, node, w1, t0, under, root, L.Runs.stop{w0}, L.Runs.none{}, ans, ans, parts, away), {==}, {==}, Tc.val.runs(is_open, node, w1, t0, under, root, L.Runs.stop{w0}, L.Runs.none{}, ans, parts, away)), Tc.turn.work(m, w0, c)), Tc.turn.back(j, w0, root, c)) : Tc.Turn(l, b, Nil{}, [c])}
  +hr = {or.true(Bool.not(I.c.open(b, c) && (I.c.silent(b, c) && Bool.not(I.c.goes(b, c)))), I.x.freed(b, I.X{Nil{}, Con{c, zs}, rs, os, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c), Equal.trans(Bool, I.of(b, c, y => I.there(U32, L.Call.root(y), (+r) => I.has(rs, r))), I.of(l, c, y => I.there(U32, L.Call.root(y), (+r) => I.has(rs, r))), True{}, root.free(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, w0, root, rs, h, {==}), rooted(l, q, c, zs, rs, os, ps, L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away}, h, old))) : {Bool.not(I.c.open(b, c) && (I.c.silent(b, c) && Bool.not(I.c.goes(b, c)))) || I.x.freed(b, I.X{Nil{}, Con{c, zs}, rs, os, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c) == True{} : Bool}}
  then.more(l, b, L.Link.tidy(b, c), with(q, zs, rs, os, ps), p, o, Nil{}, [c], t, tidy.one(I.call(b, c), b, q, c, zs, rs, os, ps, p, o, {==}, g, hr))

def free.tidy(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +rs: L.Us(), +os: L.Us(), +ps: L.Us(), +p: Nat, +o: Nat, +x: Maybe<&2, L.Call>, +h: {I.call(l, c) == x : Maybe<&2, L.Call>}, u: K.P2({Tc.has(l, c) == None{} : Maybe<&2, Tc.Has>}, {Tc.new(l, c) == None{} : Maybe<&2, Tc.Has>}), +g: St.Fine(l, with(q, Con{c, zs}, rs, os, ps), Nil{}, p, o), +hr: {Bool.not(I.c.open(l, c) && (I.c.silent(l, c) && Bool.not(I.c.goes(l, c)))) || I.x.freed(l, I.X{Nil{}, Con{c, zs}, rs, os, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c) == True{} : Bool}) ->
  Then(l, L.Link.tidy(l, c), with(q, zs, rs, os, ps), Nil{}, p, o, Nil{}, [c]):
  then.more(l, l, L.Link.tidy(l, c), with(q, zs, rs, os, ps), p, o, Nil{}, [c], turn.none(l, c, u), tidy.one(I.call(l, c), l, q, c, zs, rs, os, ps, p, o, {==}, g, hr))

def free.one(m: Maybe<&2, L.Call>, +l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +rs: L.Us(), +os: L.Us(), +ps: L.Us(), +p: Nat, +o: Nat, +h: {I.call(l, c) == m : Maybe<&2, L.Call>}, +f: St.Fine(l, with(q, zs, rs, Con{c, os}, ps), Nil{}, p, o)) -> Then(l, freed.tidied(m, l, c), with(q, zs, rs, os, ps), Nil{}, p, o, Nil{}, [c]):
  match m:
    case None{}:
      free.tidy(l, q, c, zs, rs, os, ps, p, o, None{}, h, Tuple{(%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, h) : {I.by(L.Call, Tc.Has, _, Tc.Call.has) == None{} : Maybe<&2, Tc.Has>}; {==}), (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, h) : {I.by(L.Call, Tc.Has, _, Tc.Call.new) == None{} : Maybe<&2, Tc.Has>}; {==})},
        none.free(l, q, c, zs, rs, os, ps, p, o, f, no.of(l, c, h, I.c.idle(l, c))), or.left(Bool.not(I.c.open(l, c) && (I.c.silent(l, c) && Bool.not(I.c.goes(l, c)))), I.x.freed(l, I.X{Nil{}, Con{c, zs}, rs, os, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c), St.there.no(l, c, h, y => L.Call.is_open(y), I.c.silent(l, c) && Bool.not(I.c.goes(l, c)))))
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.none{}, +ans, +parts, +away}}:
      free.tidy(l, q, c, zs, rs, os, ps, p, o, Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}}, h, Tuple{Tc.ask.at(Tc.Has, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, Tc.Call.has, h), Tc.ask.at(Tc.Has, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, Tc.Call.new, h)},
        none.free(l, q, c, zs, rs, os, ps, p, o, f, or.true(Bool.not(I.c.has(l, c)), I.c.idle(l, c), At.of.at(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, y => L.Runs.is_none(L.Call.runs(y)), h))),
        or.true(Bool.not(I.c.open(l, c) && (I.c.silent(l, c) && Bool.not(I.c.goes(l, c)))), I.x.freed(l, I.X{Nil{}, Con{c, zs}, rs, os, ps, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c), rooted(l, q, c, zs, rs, os, ps, L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away}, h, fine.spots(l, with(q, zs, rs, Con{c, os}, ps), Nil{}, p, o, f))))
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.new{+w0}, +ans, +parts, +away}}:
      free.new(l, q, c, zs, rs, os, ps, node, w1, t0, under, root, is_open, w0, ans, parts, away, p, o, h, f)
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.at{+w0}, +ans, +parts, +away}}:
      free.at(l, q, c, zs, rs, os, ps, node, w1, t0, under, root, is_open, w0, ans, parts, away, p, o, h, f)
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.stop{+w0}, +ans, +parts, +away}}:
      free.stop(l, q, c, zs, rs, os, ps, node, w1, t0, under, root, is_open, w0, ans, parts, away, p, o, h, f)

# All of them
# -----------

def or.turn(a: Bool, b: Bool) -> {a || (b || False{}) == b || a : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# e stays, but when it is one of those that go
def Apart(b: Bool, -l: L.Link, -m: L.Link, -e: U32) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      Same(l, m, e)

def apart.then(b: Bool, d: Bool, -l: L.Link, -a: L.Link, -m: L.Link, -e: U32, s: Apart(b, l, a, e), t: Apart(d, a, m, e)) -> Apart(b || d, l, m, e):
  match b d s t:
    case True{} _ _ _:
      Unit{}
    case False{} True{} _ _:
      Unit{}
    case False{} False{} s t:
      same.then(l, a, m, e, s, t)

def undone(cs: L.Us()) -> L.Us():
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      List.append(&2, U32, undone(rest), [c])

def undone.has(cs: L.Us(), +k: U32) -> {I.has(undone(cs), k) == I.has(cs, k) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      Equal.trans(Bool, I.has(List.append(&2, U32, undone(rest), [c]), k), I.has(undone(rest), k) || (U32.is_eq(c, k) || False{}), U32.is_eq(c, k) || I.has(rest, k), At.in.append(undone(rest), [c], k),
        (%Equal.sym(Bool, I.has(undone(rest), k), I.has(rest, k), undone.has(rest, k)) : {_ || (U32.is_eq(c, k) || False{}) == U32.is_eq(c, k) || I.has(rest, k) : Bool}; or.turn(I.has(rest, k), U32.is_eq(c, k))))

def Freed(+l: L.Link, +m: L.Link, +q: St.Mid, -p: Nat, -o: Nat, -done: L.Us(), +cs: L.Us(), +e: U32) -> Data:
  K.P2(Then(l, m, q, Nil{}, p, o, Nil{}, done), Apart(I.has(cs, e), l, m, e))

def free.then(+l: L.Link, +a: L.Link, +m: L.Link, +q: St.Mid, -p: Nat, -o: Nat, +cs: L.Us(), +c: U32, +e: U32, t: Tc.Turn(l, a, Nil{}, [c]), s: Apart(U32.is_eq(c, e), l, a, e), g: Freed(a, m, q, p, o, undone(cs), cs, e)) ->
  Freed(l, m, q, p, o, undone(Con{c, cs}), Con{c, cs}, e):
  match g:
    case Tuple{Tuple{f, u}, v}:
      Tuple{Tuple{f, Tc.turn.then(l, a, m, Nil{}, [c], Nil{}, undone(cs), t, u)}, apart.then(U32.is_eq(c, e), I.has(cs, e), l, a, m, e, s, v)}

def same.one(b: Bool, +l: L.Link, +c: U32, +e: U32, +h: {U32.is_eq(c, e) == b : Bool}) -> Apart(b, l, L.Link.tidy(L.Link.free(l, c), c), e):
  match b:
    case True{}:
      Unit{}
    case False{}:
      +a = {L.Link.free(l, c) : L.Link}
      same.then(l, a, L.Link.tidy(a, c), e, same.free(I.call(l, c), l, c, e, h), same.if(L.Dict.has(~L.Call, L.Link.calls(a), c) && Bool.not(L.Call.is_open(L.Link.call(a, c))) && L.Runs.is_none(L.Call.runs(L.Link.call(a, c))), a, c, L.Link.call(a, c), e, h))

# e: a call that is none of them stays, but for the calls outside
def free.all(cs: L.Us(), +l: L.Link, +q: St.Mid, +zs: L.Us(), +rs: L.Us(), +ps: L.Us(), +p: Nat, +o: Nat, +e: U32, +f: St.Fine(l, with(q, zs, rs, cs, ps), Nil{}, p, o)) -> Freed(l, L.Link.free_all(cs, l), with(q, zs, rs, Nil{}, ps), p, o, undone(cs), cs, e):
  match cs:
    case Nil{}:
      Tuple{Tuple{f, Tc.turn.same(l)}, {==}}
    case Con{+c, +rest}:
      +a = {L.Link.tidy(L.Link.free(l, c), c) : L.Link}
      +g = {free.one(I.call(l, c), l, q, c, zs, rs, rest, ps, p, o, {==}, f) : Then(l, a, with(q, zs, rs, rest, ps), Nil{}, p, o, Nil{}, [c])}
      free.then(l, a, L.Link.free_all(rest, a), with(q, zs, rs, Nil{}, ps), p, o, rest, c, e, then.turn(l, a, with(q, zs, rs, rest, ps), Nil{}, p, o, Nil{}, [c], g), same.one(U32.is_eq(c, e), l, c, e, {==}),
        free.all(rest, a, q, zs, rs, ps, p, o, e, then.fine(l, a, with(q, zs, rs, rest, ps), Nil{}, p, o, Nil{}, [c], g)))
