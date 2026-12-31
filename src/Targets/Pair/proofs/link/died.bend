# A role ended
# ============
#
# Link.died keeps the invariant. w ends with all that it runs, all that it offered, and all that it holds.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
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
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./traces.bend as Tc
import ./stops.bend as St
import ./free.bend as Fr
import ./close.bend as Cs
import ./over.bend as Ov
import ./ends.bend as En
import ./sees.bend as Se
import ./empty.bend as Em
import ./dies.bend as Dy
import ./gone.bend as Gn
import ./rest_end.bend as Rd
import ./release_run.bend as Rn
import ./lose.bend as Lo

# What a side runs
# ----------------

def who(m: Maybe<&2, Tc.Has>, w: L.Who) -> Bool:
  match m:
    case Some{Tc.Has{_, v, _}}:
      L.Who.is_same(v, w)
    case None{}:
      False{}

def runs(+l: L.Link, +w: L.Who, +k: U32) -> Bool:
  who(Tc.new(l, k), w) || who(Tc.has(l, k), w)

def or.one(a: Bool) -> {(a || (False{} || False{})) == (a || False{}) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def or.mid(a: Bool) -> {(False{} || (a || False{})) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def runs.at(m: Maybe<&2, L.Call>, w: L.Who) ->
  {(I.there(L.Call, m, x => L.Runs.is_new(L.Call.runs(x), w)) || (I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), w)) || I.there(L.Call, m, x => L.Runs.is_stop(L.Call.runs(x), w)))) == (who(I.by(L.Call, Tc.Has, m, Tc.Call.new), w) || who(I.by(L.Call, Tc.Has, m, Tc.Call.has), w)) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{v}, _, _, _}}:
      or.one(L.Who.is_same(v, w))
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{v}, _, _, _}}:
      or.mid(L.Who.is_same(v, w))
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{v}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      {==}

def same.eq(a: Bool, b: Bool, h: Cs.So(Tt.same(a, b))) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, h)

# the work of a side
def work.is(+l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: Se.Fine(l, d, g, x), +w: L.Who, +k: U32) -> {I.s.work(l, w, k) == runs(l, w, k) : Bool}:
  Equal.trans(Bool, I.s.work(l, w, k), I.c.new(l, k, w) || (I.c.at(l, k, w) || I.c.stop(l, k, w)), runs(l, w, k),
    same.eq(I.s.work(l, w, k), I.c.new(l, k, w) || (I.c.at(l, k, w) || I.c.stop(l, k, w)), Ge.work(l, d, g, x, h, w, k, 0, 0)), runs.at(I.call(l, k), w))

# a call that w runs is with nobody else
def runs.of(m: Maybe<&2, L.Call>, w: L.Who, h: Cs.So(who(I.by(L.Call, Tc.Has, m, Tc.Call.new), w) || who(I.by(L.Call, Tc.Has, m, Tc.Call.has), w))) -> Cs.So(En.is_of(I.by(L.Call, Tc.Has, m, Tc.Call.has), w)):
  match m:
    case None{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{v}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{v}, _, _, _}}:
      h
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{v}, _, _, _}}:
      h
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      {==}

type One is Data:
  One{l: L.Link, d: I.Items(), g: I.Ranks(), x: I.X, w: L.Who}

def one.know(q: One) -> Data:
  match q:
    case One{+l, d, g, x, +w}:
      K.P2(Se.Fine(l, d, g, x), Ks.Fit(Unit, L.Side.work(L.Link.side(l, w))))

def works(l: L.Link, w: L.Who) -> L.Us():
  Tr.Tree.keys(~Unit, L.Side.work(L.Link.side(l, w)))

def one.goal(q: One, +k: U32) -> Data:
  match q:
    case One{+l, _, _, _, +w}:
      Cs.So(Tt.so(I.has(works(l, w), k), En.is_of(Tc.has(l, k), w)))

def works.has(+l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: Se.Fine(l, d, g, x), +w: L.Who, +k: U32, f: Ks.Fit(Unit, L.Side.work(L.Link.side(l, w)))) -> {I.has(works(l, w), k) == runs(l, w, k) : Bool}:
  Equal.trans(Bool, I.has(works(l, w), k), I.s.work(l, w, k), runs(l, w, k), Ks.keys(~Unit, L.Side.work(L.Link.side(l, w)), k, f), work.is(l, d, g, x, h, w, k))

def one.each(+q: One, +hs: one.know(q), +k: U32) -> one.goal(q, k):
  match q hs:
    case One{+l, +d, +g, +x, +w} Tuple{+h, +f}:
      Ov.so.when(I.has(works(l, w), k), En.is_of(Tc.has(l, k), w), e => runs.of(I.call(l, k), w, Equal.trans(Bool, runs(l, w, k), I.has(works(l, w), k), True{}, Equal.sym(Bool, I.has(works(l, w), k), runs(l, w, k), works.has(l, d, g, x, h, w, k, f)), e)))

def all.of(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +w: L.Who, +h: Se.Fine(l, d, g, x), +f: Ks.Fit(Unit, L.Side.work(L.Link.side(l, w)))) -> En.Of(l, works(l, w), w):
  Ev.in(~One, ~one.know, ~one.goal, ~one.each, One{l, d, g, x, w}, Tuple{h, f})

# Nothing is left to run
# ----------------------

def none.has(-b: Bool, a: Bool, h: {(a || b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

def none.few(n: Maybe<&2, Tc.Has>, m: Maybe<&2, Tc.Has>, +w: L.Who, b: Bool, f: Tc.Few(Tc.Has, n, m), h: {(who(m, w) || b) == False{} : Bool}) -> {(who(n, w) || b) == False{} : Bool}:
  match n:
    case Some{x}:
      %f : {(who(_, w) || b) == False{} : Bool}
      h
    case None{}:
      none.has(b, who(m, w), h)

# b: the end of the call is due
def quiet.if(b: Bool, n: Maybe<&2, Tc.Has>, m: Maybe<&2, Tc.Has>, -u: Maybe<&2, Tc.Has>, v: Maybe<&2, Tc.Has>, +w: L.Who, eu: {u == Tb.pick(Tc.Has, b, None{}, v) : Maybe<&2, Tc.Has>}, f: Tc.Gone(Tc.Has, b, n, m), h: {b == False{} : Bool} -> {(who(m, w) || who(v, w)) == False{} : Bool}) ->
  {(who(n, w) || who(u, w)) == False{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Tc.Has>, u, None{}, eu) : {(who(n, w) || who(_, w)) == False{} : Bool}
      %Equal.sym(Maybe<&2, Tc.Has>, n, None{}, f) : {(who(_, w) || False{}) == False{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Tc.Has>, u, v, eu) : {(who(n, w) || who(_, w)) == False{} : Bool}
      none.few(n, m, w, who(v, w), f, h({==}))

def gone.of(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), -k: U32, h: Tc.Turn.at(l, m, cut, done, k)) -> Tc.Gone(Tc.Has, I.has(done, k), Tc.new(m, k), Tc.new(l, k)):
  match h:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

def quiet(+l: L.Link, +m: L.Link, +cut: L.Us(), +done: L.Us(), +w: L.Who, +k: U32, +t: Tc.Turn.at(l, m, cut, done, k), h: {I.has(done, k) == False{} : Bool} -> {runs(l, w, k) == False{} : Bool}) -> {runs(m, w, k) == False{} : Bool}:
  quiet.if(I.has(done, k), Tc.new(m, k), Tc.new(l, k), Tc.has(m, k), Tc.has(l, k), w, Ov.turn.has(l, m, cut, done, k, t), gone.of(l, m, cut, done, k, t), h)

# What w offered
# --------------

def owns(o: Maybe<&2, Tc.Opn>, w: L.Who) -> Bool:
  match o:
    case Some{Tc.Opn{_, v, _, _, _}}:
      L.Who.is_same(v, w)
    case None{}:
      False{}

def owns.at(m: Maybe<&2, L.Call>, -w: L.Who) -> {(I.there(L.Call, m, x => L.Call.is_open(x)) && I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), w))) == owns(I.by(L.Call, Tc.Opn, m, Tc.Call.opn), w) : Bool}:
  match m:
    case Some{L.Call{_, _, _, _, _, True{}, _, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, False{}, _, _, _, _}}:
      {==}
    case None{}:
      {==}

def opens(l: L.Link, w: L.Who) -> L.Dict(U32):
  L.Side.open(L.Link.side(l, w))

def is.some(m: Maybe<&2, U32>, -c: U32, h: {m == Some{c} : Maybe<&2, U32>}) -> Cs.So(Maybe.is_some(&2, U32, m)):
  %Equal.sym(Maybe<&2, U32>, m, Some{c}, h) : Cs.So(Maybe.is_some(&2, U32, _))
  {==}

def map.if(b: Bool, +k: U32, +r: L.Us(), +o: L.Dict(U32), +t: U32, +c: U32, eb: {U32.is_eq(k, t) == b : Bool}, e: {Tr.Tree.get(~U32, o, t) == Some{c} : Maybe<&2, U32>}, h: Cs.So(b || I.has(r, t)), ih: Cs.So(I.has(r, t)) -> Cs.So(I.has(L.Us.map(r, o), c))) ->
  Cs.So(U32.is_eq(Maybe.default(&2, U32, Tr.Tree.get(~U32, o, k), 0), c) || I.has(L.Us.map(r, o), c)):
  match b:
    case True{}:
      %Equal.sym(U32, k, t, Q.eq.of(k, t, eb)) : Cs.So(U32.is_eq(Maybe.default(&2, U32, Tr.Tree.get(~U32, o, _), 0), c) || I.has(L.Us.map(r, o), c))
      %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, o, t), Some{c}, e) : Cs.So(U32.is_eq(Maybe.default(&2, U32, _, 0), c) || I.has(L.Us.map(r, o), c))
      Fr.or.left(U32.is_eq(c, c), I.has(L.Us.map(r, o), c), At.eq.refl(c))
    case False{}:
      Fr.or.true(U32.is_eq(Maybe.default(&2, U32, Tr.Tree.get(~U32, o, k), 0), c), I.has(L.Us.map(r, o), c), ih(h))

# the ticket t of c is in the list, so c is
def map.in(ks: L.Us(), +o: L.Dict(U32), +t: U32, +c: U32, +e: {Tr.Tree.get(~U32, o, t) == Some{c} : Maybe<&2, U32>}, h: Cs.So(I.has(ks, t))) -> Cs.So(I.has(L.Us.map(ks, o), c)):
  match ks:
    case Nil{}:
      K.ff(Cs.So(I.has(L.Us.map(Nil{}, o), c)), h)
    case Con{+k, +r}:
      map.if(U32.is_eq(k, t), k, r, o, t, c, {==}, e, h, g => map.in(r, o, t, c, e, g))

def offered(+l: L.Link, +w: L.Who) -> L.Us():
  L.Tickets.calls(Tr.Tree.keys(~U32, opens(l, w)), opens(l, w))

def opn.same(v: L.Who, -w: L.Who, +t: U32, h: Cs.So(L.Who.is_same(v, w))) -> Cs.So(L.Who.is_same(v, w) && U32.is_eq(t, t)):
  %Equal.sym(Bool, L.Who.is_same(v, w), True{}, h) : Cs.So(_ && U32.is_eq(t, t))
  At.eq.refl(t)

# each open call of w is one of these
def cover.at(o: Maybe<&2, Tc.Opn>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +h: Se.Fine(l, d, g, x), +w: L.Who, +c: U32, eo: {Tc.opn(l, c) == o : Maybe<&2, Tc.Opn>}, f: Ks.Fit(U32, opens(l, w)), ho: Cs.So(owns(o, w))) -> Cs.So(I.has(offered(l, w), c)):
  match o:
    case None{}:
      K.ff(Cs.So(I.has(offered(l, w), c)), ho)
    case Some{Tc.Opn{+n, +v, +t, +u, +r}}:
      +e = {Se.ticket(l, d, g, x, h, w, t, c, (%Equal.sym(Maybe<&2, Tc.Opn>, Tc.opn(l, c), Some{Tc.Opn{n, v, t, u, r}}, eo) : Cs.So(Se.is_of(_, w, t)); opn.same(v, w, t, ho))) : {Se.tick(l, w, t) == Some{c} : Maybe<&2, U32>}}
      map.in(Tr.Tree.keys(~U32, opens(l, w)), opens(l, w), t, c, e,
        Equal.trans(Bool, I.has(Tr.Tree.keys(~U32, opens(l, w)), t), L.Dict.has(~U32, opens(l, w), t), True{}, Ks.keys(~U32, opens(l, w), t, f), is.some(Se.tick(l, w, t), c, e)))

# and these are calls of w
type Tail is Data:
  Tail{k: U32, r: L.Us(), o: L.Dict(U32)}

def tail.know(q: Tail) -> Data:
  match q:
    case Tail{k, r, o}:
      Ev.Every(j => Cs.So(Tt.so(I.has(Con{k, r}, j), L.Dict.has(~U32, o, j))))

def tail.goal(q: Tail, +j: U32) -> Data:
  match q:
    case Tail{_, r, o}:
      Cs.So(Tt.so(I.has(r, j), L.Dict.has(~U32, o, j)))

def tail.pick(a: Bool, b: Bool, -c: Bool, h: Cs.So(Tt.so(a || b, c))) -> Cs.So(Tt.so(b, c)):
  match a b:
    case _ False{}:
      {==}
    case True{} True{}:
      h
    case False{} True{}:
      h

def tail.each(+q: Tail, +h: tail.know(q), +j: U32) -> tail.goal(q, j):
  match q:
    case Tail{+k, +r, +o}:
      tail.pick(U32.is_eq(k, j), I.has(r, j), L.Dict.has(~U32, o, j), Ev.out(i => Cs.So(Tt.so(I.has(Con{k, r}, i), L.Dict.has(~U32, o, i))), h, j))

def and.left(a: Bool, -b: Bool, h: Cs.So(a && b)) -> Cs.So(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def self(a: Bool) -> Cs.So(Tt.so(a, a)):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def of.from(o: Maybe<&2, Tc.Opn>, w: L.Who, k: U32, h: Cs.So(Se.is_of(o, w, k))) -> Cs.So(En.is_from(o, w)):
  match o:
    case Some{Tc.Opn{_, v, t, _, _}}:
      and.left(L.Who.is_same(v, w), U32.is_eq(t, k), h)
    case None{}:
      {==}

def named.at(m: Maybe<&2, U32>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +h: Se.Fine(l, d, g, x), +w: L.Who, +k: U32, +c: U32, +e: {Se.tick(l, w, k) == m : Maybe<&2, U32>}, hs: Cs.So(Maybe.is_some(&2, U32, m)), hc: Cs.So(U32.is_eq(Maybe.default(&2, U32, m, 0), c))) -> Cs.So(En.is_from(Tc.opn(l, c), w)):
  match m:
    case Some{+u}:
      %Q.eq.of(u, c, hc) : Cs.So(En.is_from(Tc.opn(l, _), w))
      of.from(Tc.opn(l, u), w, k, Se.names(l, d, g, x, h, w, k, u, e))
    case None{}:
      K.ff(Cs.So(En.is_from(Tc.opn(l, c), w)), hs)

def so.or(a: Bool, b: Bool, -c: Bool, f: Cs.So(a) -> Cs.So(c), g: Cs.So(Tt.so(b, c))) -> Cs.So(Tt.so(a || b, c)):
  match a b:
    case True{} True{}:
      f({==})
    case True{} False{}:
      f({==})
    case False{} _:
      g

def from.at(ks: L.Us(), +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +h: Se.Fine(l, d, g, x), +w: L.Who, +c: U32, +hs: Ev.Every(j => Cs.So(Tt.so(I.has(ks, j), L.Dict.has(~U32, opens(l, w), j))))) -> Cs.So(Tt.so(I.has(L.Us.map(ks, opens(l, w)), c), En.is_from(Tc.opn(l, c), w))):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      so.or(U32.is_eq(Maybe.default(&2, U32, Se.tick(l, w, k), 0), c), I.has(L.Us.map(r, opens(l, w)), c), En.is_from(Tc.opn(l, c), w),
        e => named.at(Se.tick(l, w, k), l, d, g, x, h, w, k, c, {==}, Tt.so.get(I.has(Con{k, r}, k), L.Dict.has(~U32, opens(l, w), k), Fr.has.first(k, I.has(r, k)), Ev.out(j => Cs.So(Tt.so(I.has(Con{k, r}, j), L.Dict.has(~U32, opens(l, w), j))), hs, k)), e),
        from.at(r, l, d, g, x, h, w, c, Ev.in(~Tail, ~tail.know, ~tail.goal, ~tail.each, Tail{k, r, opens(l, w)}, hs)))

type Two is Data:
  Two{o: L.Dict(U32)}

def two.know(q: Two) -> Data:
  match q:
    case Two{o}:
      Ks.Fit(U32, o)

def two.goal(q: Two, +j: U32) -> Data:
  match q:
    case Two{+o}:
      Cs.So(Tt.so(I.has(Tr.Tree.keys(~U32, o), j), L.Dict.has(~U32, o, j)))

def so.self(a: Bool, -b: Bool, h: {a == b : Bool}) -> Cs.So(Tt.so(a, b)):
  %h : Cs.So(Tt.so(a, _))
  self(a)

def two.each(+q: Two, +h: two.know(q), +j: U32) -> two.goal(q, j):
  match q:
    case Two{+o}:
      so.self(I.has(Tr.Tree.keys(~U32, o), j), L.Dict.has(~U32, o, j), Ks.keys(~U32, o, j, h))

def own.know(q: One) -> Data:
  match q:
    case One{+l, d, g, x, +w}:
      K.P2(Se.Fine(l, d, g, x), Ks.Fit(U32, opens(l, w)))

def own.goal(q: One, +c: U32) -> Data:
  match q:
    case One{+l, _, _, _, +w}:
      Cs.So(Tt.so(I.has(offered(l, w), c), En.is_from(Tc.opn(l, c), w)))

def own.each(+q: One, +hs: own.know(q), +c: U32) -> own.goal(q, c):
  match q hs:
    case One{+l, +d, +g, +x, +w} Tuple{+h, +f}:
      from.at(Tr.Tree.keys(~U32, opens(l, w)), l, d, g, x, h, w, c, Ev.in(~Two, ~two.know, ~two.goal, ~two.each, Two{opens(l, w)}, f))

def all.from(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +w: L.Who, +h: Se.Fine(l, d, g, x), +f: Ks.Fit(U32, opens(l, w))) -> En.From(l, offered(l, w), w):
  Ev.in(~One, ~own.know, ~own.goal, ~own.each, One{l, d, g, x, w}, Tuple{h, f})

# Nothing is left
# ---------------

# l: the link when w ended, m: after its calls ended, n: after its offers were closed
type Left is Data:
  Left{l: L.Link, m: L.Link, n: L.Link, w: L.Who, d: I.Items(), g: I.Ranks(), x: I.X, cut: L.Us()}

def left.know(q: Left) -> Data:
  match q:
    case Left{+l, +m, +n, +w, d, g, x, cut}:
      K.P2(K.P2(Se.Fine(l, d, g, x), K.P2(Se.Fine(m, d, g, x), Se.Fine(n, d, g, x))), K.P2(K.P2(Ks.Fit(Unit, L.Side.work(L.Link.side(l, w))), Ks.Fit(U32, opens(m, w))),
        K.P2(K.P2(Ev.Every(k => Tc.Turn.at(l, m, cut, Fr.undone(works(l, w)), k)), Ev.Every(k => Tc.Turn.at(m, n, Fr.undone(offered(m, w)), Nil{}, k))), {Tc.calm.side(L.Link.side(n, w)) == Tc.calm.side(L.Side.end(L.Link.side(l, w))) : Tc.CalmSide})))

def left.goal(q: Left, y: I.Spots) -> Data:
  match q:
    case Left{_, _, n, w, _, _, _, _}:
      Em.Bare.at(n, w, y)

def no.pick(-A: Data, b: Bool, -u: Maybe<&2, A>, v: Maybe<&2, A>, q: Maybe<&2, A> -> Bool, z: {q(None{}) == False{} : Bool}, e: {u == Tb.pick(A, b, None{}, v) : Maybe<&2, A>}, h: {b == False{} : Bool} -> {q(v) == False{} : Bool}) -> {q(u) == False{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, A>, u, None{}, e) : {q(_) == False{} : Bool}
      z
    case False{}:
      %Equal.sym(Maybe<&2, A>, u, v, e) : {q(_) == False{} : Bool}
      h({==})

def no.when(b: Bool, -c: Bool, h: {c == True{} : Bool} -> {b == True{} : Bool}, e: {b == False{} : Bool}, dc: Bool, ec: {c == dc : Bool}) -> {c == False{} : Bool}:
  match dc:
    case True{}:
      K.ft({c == False{} : Bool}, Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, h(ec)), e))
    case False{}:
      ec

def quiet.first(+l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: Se.Fine(l, d, g, x), +w: L.Who, +k: U32, f: Ks.Fit(Unit, L.Side.work(L.Link.side(l, w))), e: {I.has(Fr.undone(works(l, w)), k) == False{} : Bool}) -> {runs(l, w, k) == False{} : Bool}:
  Equal.trans(Bool, runs(l, w, k), I.has(works(l, w), k), False{}, Equal.sym(Bool, I.has(works(l, w), k), runs(l, w, k), works.has(l, d, g, x, h, w, k, f)),
    Equal.trans(Bool, I.has(works(l, w), k), I.has(Fr.undone(works(l, w)), k), False{}, Equal.sym(Bool, I.has(Fr.undone(works(l, w)), k), I.has(works(l, w), k), Fr.undone.has(works(l, w), k)), e))

def Calm.view(s: Tc.CalmSide) -> L.View:
  match s:
    case Tc.CalmSide{x, _, _, _, _, _, _, _}:
      x

def Calm.keys(s: Tc.CalmSide) -> L.Dict(U32):
  match s:
    case Tc.CalmSide{_, x, _, _, _, _, _, _}:
      x

def Calm.runs(s: Tc.CalmSide) -> Bool:
  match s:
    case Tc.CalmSide{_, _, _, _, _, _, x, _}:
      x

def calm.cell(s: L.Side, -c: U32, -k: U32) -> {I.is_at(Tr.Tree.get(~U32, L.View.cells(L.Side.view(s)), c), k) == I.is_at(Tr.Tree.get(~U32, L.View.cells(Calm.view(Tc.calm.side(s))), c), k) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def calm.key(s: L.Side, -c: U32, -k: U32) -> {I.is_at(Tr.Tree.get(~U32, L.Side.keys(s), c), k) == I.is_at(Tr.Tree.get(~U32, Calm.keys(Tc.calm.side(s)), c), k) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def calm.runs(s: L.Side) -> {L.Side.runs(s) == Calm.runs(Tc.calm.side(s)) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def end.view(s: L.Side) -> {Calm.view(Tc.calm.side(L.Side.end(s))) == L.View{Tr.Tree.none{}, Tr.Tree.none{}, L.Supply.new()} : L.View}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def end.keys(s: L.Side) -> {Calm.keys(Tc.calm.side(L.Side.end(s))) == Tr.Tree.none{} : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def end.runs(s: L.Side) -> {Calm.runs(Tc.calm.side(L.Side.end(s))) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def left.of(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, ha: {a == False{} : Bool}, hb: {b == False{} : Bool}, hc: {c == False{} : Bool}, hd: {d == False{} : Bool}, he: {e == False{} : Bool}) -> Cs.So(Bool.not(a) && (Bool.not(b) && (Bool.not(c) && (Bool.not(d) && Bool.not(e))))):
  %Equal.sym(Bool, a, False{}, ha) : Cs.So(Bool.not(_) && (Bool.not(b) && (Bool.not(c) && (Bool.not(d) && Bool.not(e)))))
  %Equal.sym(Bool, b, False{}, hb) : Cs.So(Bool.not(_) && (Bool.not(c) && (Bool.not(d) && Bool.not(e))))
  %Equal.sym(Bool, c, False{}, hc) : Cs.So(Bool.not(_) && (Bool.not(d) && Bool.not(e)))
  %Equal.sym(Bool, d, False{}, hd) : Cs.So(Bool.not(_) && Bool.not(e))
  %Equal.sym(Bool, e, False{}, he) : Cs.So(Bool.not(_))
  {==}

def left.cell(-s: L.Side, -z: L.Side, -c: U32, -k: U32, e: {Tc.calm.side(s) == Tc.calm.side(L.Side.end(z)) : Tc.CalmSide}, a: {I.is_at(Tr.Tree.get(~U32, L.View.cells(L.Side.view(s)), c), k) == I.is_at(Tr.Tree.get(~U32, L.View.cells(Calm.view(Tc.calm.side(s))), c), k) : Bool},
  b: {Calm.view(Tc.calm.side(L.Side.end(z))) == L.View{Tr.Tree.none{}, Tr.Tree.none{}, L.Supply.new()} : L.View}) -> {I.is_at(Tr.Tree.get(~U32, L.View.cells(L.Side.view(s)), c), k) == False{} : Bool}:
  %Equal.sym(Bool, I.is_at(Tr.Tree.get(~U32, L.View.cells(L.Side.view(s)), c), k), I.is_at(Tr.Tree.get(~U32, L.View.cells(Calm.view(Tc.calm.side(s))), c), k), a) : {_ == False{} : Bool}
  %Equal.sym(Tc.CalmSide, Tc.calm.side(s), Tc.calm.side(L.Side.end(z)), e) : {I.is_at(Tr.Tree.get(~U32, L.View.cells(Calm.view(_)), c), k) == False{} : Bool}
  %Equal.sym(L.View, Calm.view(Tc.calm.side(L.Side.end(z))), L.View{Tr.Tree.none{}, Tr.Tree.none{}, L.Supply.new()}, b) : {I.is_at(Tr.Tree.get(~U32, L.View.cells(_), c), k) == False{} : Bool}
  {==}

def left.key(-s: L.Side, -z: L.Side, -c: U32, -k: U32, e: {Tc.calm.side(s) == Tc.calm.side(L.Side.end(z)) : Tc.CalmSide}, a: {I.is_at(Tr.Tree.get(~U32, L.Side.keys(s), c), k) == I.is_at(Tr.Tree.get(~U32, Calm.keys(Tc.calm.side(s)), c), k) : Bool},
  b: {Calm.keys(Tc.calm.side(L.Side.end(z))) == Tr.Tree.none{} : L.Dict(U32)}) -> {I.is_at(Tr.Tree.get(~U32, L.Side.keys(s), c), k) == False{} : Bool}:
  %Equal.sym(Bool, I.is_at(Tr.Tree.get(~U32, L.Side.keys(s), c), k), I.is_at(Tr.Tree.get(~U32, Calm.keys(Tc.calm.side(s)), c), k), a) : {_ == False{} : Bool}
  %Equal.sym(Tc.CalmSide, Tc.calm.side(s), Tc.calm.side(L.Side.end(z)), e) : {I.is_at(Tr.Tree.get(~U32, Calm.keys(_), c), k) == False{} : Bool}
  %Equal.sym(L.Dict(U32), Calm.keys(Tc.calm.side(L.Side.end(z))), Tr.Tree.none{}, b) : {I.is_at(Tr.Tree.get(~U32, _, c), k) == False{} : Bool}
  {==}

def left.runs(-s: L.Side, -z: L.Side, e: {Tc.calm.side(s) == Tc.calm.side(L.Side.end(z)) : Tc.CalmSide}, a: {L.Side.runs(s) == Calm.runs(Tc.calm.side(s)) : Bool}, b: {Calm.runs(Tc.calm.side(L.Side.end(z))) == False{} : Bool}) -> {L.Side.runs(s) == False{} : Bool}:
  %Equal.sym(Bool, L.Side.runs(s), Calm.runs(Tc.calm.side(s)), a) : {_ == False{} : Bool}
  %Equal.sym(Tc.CalmSide, Tc.calm.side(s), Tc.calm.side(L.Side.end(z)), e) : {Calm.runs(_) == False{} : Bool}
  b

# w has no open call
def left.open(+m: L.Link, +n: L.Link, +w: L.Who, +d: I.Items(), +g: I.Ranks(), +x: I.X, +c: U32, +h: Se.Fine(m, d, g, x), +f: Ks.Fit(U32, opens(m, w)), t: Tc.Turn.at(m, n, Fr.undone(offered(m, w)), Nil{}, c)) -> {(I.c.open(n, c) && I.c.from(n, c, w)) == False{} : Bool}:
  Equal.trans(Bool, I.c.open(n, c) && I.c.from(n, c, w), owns(Tc.opn(n, c), w), False{}, owns.at(I.call(n, c), w),
    no.pick(Tc.Opn, I.has(Fr.undone(offered(m, w)), c), Tc.opn(n, c), Tc.opn(m, c), o => owns(o, w), {==}, Ov.turn.opn(m, n, Fr.undone(offered(m, w)), Nil{}, c, t),
      e => no.when(I.has(offered(m, w), c), owns(Tc.opn(m, c), w), i => cover.at(Tc.opn(m, c), m, d, g, x, h, w, c, {==}, f, i),
        Equal.trans(Bool, I.has(offered(m, w), c), I.has(Fr.undone(offered(m, w)), c), False{}, Equal.sym(Bool, I.has(Fr.undone(offered(m, w)), c), I.has(offered(m, w), c), Fr.undone.has(offered(m, w), c)), e), owns(Tc.opn(m, c), w), {==})))

def left.each(+q: Left, +hs: left.know(q), +y: I.Spots) -> left.goal(q, y):
  match q hs y:
    case Left{+l, +m, +n, +w, +d, +g, +x, +cut} Tuple{Tuple{+hl, Tuple{+hm, +hn}}, Tuple{Tuple{+fw, +fo}, Tuple{Tuple{+t, +u}, +e}}} I.Spots{_, +c, +k, _}:
      left.of(I.s.cell(n, w, c, k), I.s.key(n, w, c, k), I.c.open(n, c) && I.c.from(n, c, w), I.s.work(n, w, c), I.s.runs(n, w),
        left.cell(L.Link.side(n, w), L.Link.side(l, w), c, k, e, calm.cell(L.Link.side(n, w), c, k), end.view(L.Link.side(l, w))),
        left.key(L.Link.side(n, w), L.Link.side(l, w), c, k, e, calm.key(L.Link.side(n, w), c, k), end.keys(L.Link.side(l, w))),
        left.open(m, n, w, d, g, x, c, hm, fo, Ev.out(j => Tc.Turn.at(m, n, Fr.undone(offered(m, w)), Nil{}, j), u, c)),
        Equal.trans(Bool, I.s.work(n, w, c), runs(n, w, c), False{}, work.is(n, d, g, x, hn, w, c),
          quiet(m, n, Fr.undone(offered(m, w)), Nil{}, w, c, Ev.out(j => Tc.Turn.at(m, n, Fr.undone(offered(m, w)), Nil{}, j), u, c),
            z => quiet(l, m, cut, Fr.undone(works(l, w)), w, c, Ev.out(j => Tc.Turn.at(l, m, cut, Fr.undone(works(l, w)), j), t, c), i => quiet.first(l, d, g, x, hl, w, c, fw, i)))),
        left.runs(L.Link.side(n, w), L.Link.side(l, w), e, calm.runs(L.Link.side(n, w)), end.runs(L.Link.side(l, w))))

def all.left(+l: L.Link, +m: L.Link, +n: L.Link, +w: L.Who, +d: I.Items(), +g: I.Ranks(), +x: I.X, +cut: L.Us(), +h: left.know(Left{l, m, n, w, d, g, x, cut})) -> Em.Bare(n, w):
  Ge.in(~Left, ~left.know, ~left.goal, ~left.each, Left{l, m, n, w, d, g, x, cut}, h)

# The steps
# ---------

def mid(d: I.Items(), g: I.Ranks(), h: Re.Held, di: I.Due) -> St.Mid:
  St.Mid{d, g, h, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, di}

# nothing is under way
def whole(d: I.Items(), g: I.Ranks(), h: I.Ranks()) -> St.Mid:
  mid(d, g, Re.Held{h, Nil{}}, I.Due{None{}, None{}})

def ended(+l: L.Link, +w: L.Who) -> L.Link:
  L.Link.set(l, w, L.Side.end(L.Link.side(l, w)))

def undone(+l: L.Link, +w: L.Who) -> L.Link:
  L.Link.end_all(works(l, w), ended(l, w))

def closed(+l: L.Link, +w: L.Who) -> L.Link:
  L.Link.close_all(offered(undone(l, w), w), undone(l, w))

def end.side(l: L.Link, w: L.Who, -s: L.Side) -> {L.Link.side(L.Link.set(l, w, s), w) == s : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def end.work(s: L.Side) -> {L.Side.work(L.Side.end(s)) == L.Side.work(s) : L.Marks()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def end.mute(s: L.Side) -> Cs.So(En.mute(Tc.calm.side(L.Side.end(s)))):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def end.twice(s: L.Side) -> {Tc.calm.side(L.Side.end(s)) == Tc.calm.side(L.Side.end(L.Side.end(s))) : Tc.CalmSide}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def fit.work(-s: L.Side, h: W.Fits.side(s)) -> Ks.Fit(Unit, L.Side.work(s)):
  match h:
    case Tuple{a, _}:
      a

def fit.open(-s: L.Side, h: W.Fits.side(s)) -> Ks.Fit(U32, L.Side.open(s)):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def fits(-l: L.Link, -q: St.Mid, -cs: L.Us(), -p: Nat, -o: Nat, h: St.Fine(l, q, cs, p, o)) -> Rs.Fitted(l):
  match h:
    case Tuple{_, Tuple{_, f}}:
      f

def spots(-l: L.Link, -q: St.Mid, -cs: L.Us(), -p: Nat, -o: Nat, h: St.Fine(l, q, cs, p, o)) -> St.Spots(l, q, cs):
  match h:
    case Tuple{a, _}:
      a

def rests(-l: L.Link, -q: St.Mid, -cs: L.Us(), -p: Nat, -o: Nat, h: St.Fine(l, q, cs, p, o)) -> Rs.Rest(l, St.Mid.h(q), p, o):
  match h:
    case Tuple{_, a}:
      a

# after w ended: how the calls changed, and that the rest changes nothing that is seen
def Died(+l: L.Link, +w: L.Who, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks()) -> Data:
  K.P2(St.Fine(m, whole(d, g, h), Nil{}, 0n, 0n), K.P2(K.P2(Tc.Turn(ended(l, w), undone(l, w), En.cuts(works(l, w), ended(l, w)), Fr.undone(works(l, w))), Tc.Turn(undone(l, w), closed(l, w), Fr.undone(offered(undone(l, w), w)), Nil{})), K.P2({Rn.hush(m) == Rn.hush(closed(l, w)) : Rn.Hush}, Rn.Fewer(closed(l, w), m))))

def last(+l: L.Link, +w: L.Who, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +a: L.Link, +ns: L.Us(), t: Tc.Turn(ended(l, w), undone(l, w), En.cuts(works(l, w), ended(l, w)), Fr.undone(works(l, w))),
  u: Tc.Turn(undone(l, w), closed(l, w), Fr.undone(offered(undone(l, w), w)), Nil{}), g1: Lo.Lost(closed(l, w), a, whole(d, g, h), h, Nil{}, 0n, 0n)) -> Died(l, w, L.Link.unheld_all(ns, a), d, g, h):
  match g1:
    case Tuple{+f, Tuple{e, +s}}:
      +k = {Rn.unheld.all(ns, a, whole(d, g, h), Nil{}, 0n, 0n, f) : Rn.Kept(a, L.Link.unheld_all(ns, a), whole(d, g, h), Nil{}, 0n, 0n)}
      Tuple{Rn.kept.fine(a, L.Link.unheld_all(ns, a), whole(d, g, h), Nil{}, 0n, 0n, k), Tuple{Tuple{t, u},
        Tuple{Equal.trans(Rn.Hush, Rn.hush(L.Link.unheld_all(ns, a)), Rn.hush(a), Rn.hush(closed(l, w)), Rn.kept.hush(a, L.Link.unheld_all(ns, a), whole(d, g, h), Nil{}, 0n, 0n, k), e),
          Rn.fewer.then(closed(l, w), a, L.Link.unheld_all(ns, a), s, Rn.kept.few(a, L.Link.unheld_all(ns, a), whole(d, g, h), Nil{}, 0n, 0n, k))}}}

# hu: w has no word of the user. Only main hears the user, and there is nothing to keep when main ends
def died(+l: L.Link, +w: L.Who, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +hw: Cs.So(Bool.not(L.Who.is_same(w, L.Who.out{}))), hu: {Rd.user(Re.seen(l), w) == Nil{} : L.Us()}, +f: St.Fine(l, whole(d, g, h), Nil{}, 0n, 0n)) -> Died(l, w, L.Link.died(l, w), d, g, h):
  +s = {L.Link.side(l, w) : L.Side}
  +v = {Rd.nodes(s) : L.Us()}
  +a = {ended(l, w) : L.Link}
  +b = {undone(l, w) : L.Link}
  +c = {closed(l, w) : L.Link}
  +q = {mid(d, g, Re.Held{h, v}, I.Due{Some{w}, None{}}) : St.Mid}
  +x = {I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{Some{w}, None{}}} : I.X}
  +es = {end.side(l, w, L.Side.end(s)) : {L.Link.side(a, w) == L.Side.end(s) : L.Side}}
  +ew = {Equal.trans(L.Marks(), L.Side.work(L.Link.side(a, w)), L.Side.work(L.Side.end(s)), L.Side.work(s), Equal.cong(L.Side, L.Marks(), z => L.Side.work(z), L.Link.side(a, w), L.Side.end(s), es), end.work(s)) : {L.Side.work(L.Link.side(a, w)) == L.Side.work(s) : L.Marks()}}
  +ec = {Equal.cong(L.Marks(), L.Us(), z => Tr.Tree.keys(~Unit, z), L.Side.work(L.Link.side(a, w)), L.Side.work(s), ew) : {works(a, w) == works(l, w) : L.Us()}}
  +fa = {Tuple{Dy.dies(l, d, g, w, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, spots(l, whole(d, g, h), Nil{}, 0n, 0n, f), hw), Rd.end.rest(l, w, h, 0n, 0n, hu, rests(l, whole(d, g, h), Nil{}, 0n, 0n, f))} : St.Fine(a, q, Nil{}, 0n, 0n)}
  +fw = {fit.work(L.Link.side(a, w), Rs.fitted.at(a, w, fits(a, q, Nil{}, 0n, 0n, fa))) : Ks.Fit(Unit, L.Side.work(L.Link.side(a, w)))}
  +mu = {(%Equal.sym(L.Side, L.Link.side(a, w), L.Side.end(s), es) : Cs.So(En.mute(Tc.calm.side(_))); end.mute(s)) : Cs.So(En.mute(Tc.calm.side(L.Link.side(a, w))))}
  +t1 = {En.end.all(works(l, w), a, q, Nil{}, w, 0n, (%ec : En.Of(a, _, w); all.of(a, d, g, x, w, spots(a, q, Nil{}, 0n, 0n, fa), fw)), mu, fa) : Fr.Then(a, b, q, Nil{}, 0n, 0n, En.cuts(works(l, w), a), Fr.undone(works(l, w)))}
  +tb = {Fr.then.turn(a, b, q, Nil{}, 0n, 0n, En.cuts(works(l, w), a), Fr.undone(works(l, w)), t1) : Tc.Turn(a, b, En.cuts(works(l, w), a), Fr.undone(works(l, w)))}
  +fb = {Fr.then.fine(a, b, q, Nil{}, 0n, 0n, En.cuts(works(l, w), a), Fr.undone(works(l, w)), t1) : St.Fine(b, q, Nil{}, 0n, 0n)}
  +fo = {fit.open(L.Link.side(b, w), Rs.fitted.at(b, w, fits(b, q, Nil{}, 0n, 0n, fb))) : Ks.Fit(U32, opens(b, w))}
  +t2 = {En.close.all(offered(b, w), b, q, Nil{}, w, 0n, all.from(b, d, g, x, w, spots(b, q, Nil{}, 0n, 0n, fb), fo), hw, En.mute.turn(a, b, En.cuts(works(l, w), a), Fr.undone(works(l, w)), w, tb, mu), fb) : Fr.Then(b, c, q, Nil{}, 0n, 0n, Fr.undone(offered(b, w)), Nil{})}
  +tc = {Fr.then.turn(b, c, q, Nil{}, 0n, 0n, Fr.undone(offered(b, w)), Nil{}, t2) : Tc.Turn(b, c, Fr.undone(offered(b, w)), Nil{})}
  +fc = {Fr.then.fine(b, c, q, Nil{}, 0n, 0n, Fr.undone(offered(b, w)), Nil{}, t2) : St.Fine(c, q, Nil{}, 0n, 0n)}
  +ed = {Equal.trans(Tc.CalmSide, Tc.calm.side(L.Link.side(c, w)), Tc.calm.side(L.Link.side(a, w)), Tc.calm.side(L.Side.end(L.Link.side(a, w))), Equal.trans(Tc.CalmSide, Tc.calm.side(L.Link.side(c, w)), Tc.calm.side(L.Link.side(b, w)), Tc.calm.side(L.Link.side(a, w)), En.side.turn(b, c, Fr.undone(offered(b, w)), Nil{}, w, tc), En.side.turn(a, b, En.cuts(works(l, w), a), Fr.undone(works(l, w)), w, tb)),
    (%Equal.sym(L.Side, L.Link.side(a, w), L.Side.end(s), es) : {Tc.calm.side(_) == Tc.calm.side(L.Side.end(_)) : Tc.CalmSide}; end.twice(s))) : {Tc.calm.side(L.Link.side(c, w)) == Tc.calm.side(L.Side.end(L.Link.side(a, w))) : Tc.CalmSide}}
  +ba = {all.left(a, b, c, w, d, g, x, En.cuts(works(l, w), a), Tuple{Tuple{spots(a, q, Nil{}, 0n, 0n, fa), Tuple{spots(b, q, Nil{}, 0n, 0n, fb), spots(c, q, Nil{}, 0n, 0n, fc)}}, Tuple{Tuple{fw, fo},
    Tuple{Tuple{(%Equal.sym(L.Us(), works(a, w), works(l, w), ec) : Ev.Every(k => Tc.Turn.at(a, b, En.cuts(works(l, w), a), Fr.undone(_), k)); Ov.turn.every(a, b, En.cuts(works(l, w), a), Fr.undone(works(l, w)), tb)), Ov.turn.every(b, c, Fr.undone(offered(b, w)), Nil{}, tc)}, ed}}}) : Em.Bare(c, w)}
  last(l, w, d, g, h, L.Link.lose_all(v, c), Tr.Tree.keys(~U32, L.View.has(L.Side.view(s))), tb, tc,
    Lo.lose.all(v, c, whole(d, g, h), h, Nil{}, 0n, 0n, Tuple{Gn.gone(c, d, g, w, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, spots(c, q, Nil{}, 0n, 0n, fc), ba), rests(c, q, Nil{}, 0n, 0n, fc)}))
