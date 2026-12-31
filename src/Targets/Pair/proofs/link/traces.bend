# What a talk sees of the calls
# =============================
#
# Of an open call: its offer (opn). Of a call that somebody has: who, and what (has). A step takes some of the first away (cut) and some of the
# second (done), and changes nothing else that a talk sees. calm: all fields of the link that the end of a call leaves alone.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/path.bend as Pt
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/tree.bend as Tp
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./tables.bend as Tb
import ./atoms.bend as At
import ./edits.bend as Ed
import ./opens.bend as Op

# One question of a call, that has an answer or none
# --------------------------------------------------

def ask(-B: Data, l: L.Link, k: U32, q: L.Call -> Maybe<&2, B>) -> Maybe<&2, B>:
  I.by(L.Call, B, I.call(l, k), q)

def by.pick(-B: Data, b: Bool, -m: Maybe<&2, L.Call>, -u: Maybe<&2, L.Call>, -q: L.Call -> Maybe<&2, B>) ->
  {I.by(L.Call, B, Tb.pick(L.Call, b, m, u), q) == Tb.pick(B, b, I.by(L.Call, B, m, q), I.by(L.Call, B, u, q)) : Maybe<&2, B>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ask.put(-B: Data, +l: L.Link, +c: U32, +y: L.Call, +k: U32, -q: L.Call -> Maybe<&2, B>) -> {ask(B, L.Link.put(l, c, y), k, q) == Tb.pick(B, U32.is_eq(c, k), q(y), ask(B, l, k, q)) : Maybe<&2, B>}:
  %Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.put(l, c, y)), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), At.put.calls(l, c, y)) :
    {I.by(L.Call, B, Tr.Tree.get(~L.Call, _, k), q) == Tb.pick(B, U32.is_eq(c, k), q(y), ask(B, l, k, q)) : Maybe<&2, B>}
  %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), k), Tb.pick(L.Call, U32.is_eq(c, k), Some{y}, I.call(l, k)), Tb.dict.add(~L.Call, L.Link.calls(l), c, y, k)) :
    {I.by(L.Call, B, _, q) == Tb.pick(B, U32.is_eq(c, k), q(y), ask(B, l, k, q)) : Maybe<&2, B>}
  by.pick(B, U32.is_eq(c, k), Some{y}, I.call(l, k), q)

def ask.at(-B: Data, -l: L.Link, -c: U32, -x: L.Call, -q: L.Call -> Maybe<&2, B>, h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}) -> {ask(B, l, c, q) == q(x) : Maybe<&2, B>}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{x}, h) : {I.by(L.Call, B, _, q) == q(x) : Maybe<&2, B>}
  {==}

def same.if(-B: Data, b: Bool, -l: L.Link, +c: U32, +k: U32, -u: Maybe<&2, B>, -q: L.Call -> Maybe<&2, B>, e: {U32.is_eq(c, k) == b : Bool}, h: {ask(B, l, c, q) == u : Maybe<&2, B>}) ->
  {Tb.pick(B, b, u, ask(B, l, k, q)) == ask(B, l, k, q) : Maybe<&2, B>}:
  match b:
    case True{}:
      %Q.eq.of(c, k, e) : {u == ask(B, l, _, q) : Maybe<&2, B>}
      Equal.sym(Maybe<&2, B>, ask(B, l, c, q), u, h)
    case False{}:
      {==}

# the question does not see the change
def ask.keep(-B: Data, +l: L.Link, +c: U32, +x: L.Call, +y: L.Call, +k: U32, -q: L.Call -> Maybe<&2, B>, h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, e: {q(y) == q(x) : Maybe<&2, B>}) ->
  {ask(B, L.Link.put(l, c, y), k, q) == ask(B, l, k, q) : Maybe<&2, B>}:
  Equal.trans(Maybe<&2, B>, ask(B, L.Link.put(l, c, y), k, q), Tb.pick(B, U32.is_eq(c, k), q(y), ask(B, l, k, q)), ask(B, l, k, q), ask.put(B, l, c, y, k, q),
    same.if(B, U32.is_eq(c, k), l, c, k, q(y), q, {==}, Equal.trans(Maybe<&2, B>, ask(B, l, c, q), q(x), q(y), ask.at(B, l, c, x, q, h), Equal.sym(Maybe<&2, B>, q(y), q(x), e))))

# the call has no answer to it any longer
def ask.cut(-B: Data, +l: L.Link, +c: U32, +y: L.Call, +k: U32, -q: L.Call -> Maybe<&2, B>, e: {q(y) == None{} : Maybe<&2, B>}) ->
  {ask(B, L.Link.put(l, c, y), k, q) == Tb.pick(B, U32.is_eq(c, k), None{}, ask(B, l, k, q)) : Maybe<&2, B>}:
  %e : {ask(B, L.Link.put(l, c, y), k, q) == Tb.pick(B, U32.is_eq(c, k), _, ask(B, l, k, q)) : Maybe<&2, B>}
  ask.put(B, l, c, y, k, q)

def ask.to(-B: Data, -l: L.Link, -m: L.Link, -k: U32, -q: L.Call -> Maybe<&2, B>, e: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}) -> {ask(B, m, k, q) == ask(B, l, k, q) : Maybe<&2, B>}:
  %e : {ask(B, m, k, q) == I.by(L.Call, B, Tr.Tree.get(~L.Call, _, k), q) : Maybe<&2, B>}
  {==}

def ask.edit.at(-B: Data, m: Maybe<&2, L.Call>, +l: L.Link, +c: U32, f: L.Call -> L.Call, +k: U32, -q: L.Call -> Maybe<&2, B>, h: {I.call(l, c) == m : Maybe<&2, L.Call>},
  e: @+x: L.Call -> {q(f(x)) == q(x) : Maybe<&2, B>}) ->
  {ask(B, L.Link.edit.if(Maybe.is_some(&2, L.Call, m), l, c, f(Maybe.default(&2, L.Call, m, L.Call.none()))), k, q) == ask(B, l, k, q) : Maybe<&2, B>}:
  match m:
    case Some{+x}:
      ask.keep(B, l, c, x, f(x), k, q, h, e(x))
    case None{}:
      {==}

# a call that had no answer is taken out
def ask.out(-B: Data, +l: L.Link, +c: U32, +x: L.Call, +k: U32, -q: L.Call -> Maybe<&2, B>, h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, e: {q(x) == None{} : Maybe<&2, B>}) ->
  {ask(B, L.Link.tidy.if(True{}, l, c, x), k, q) == ask(B, l, k, q) : Maybe<&2, B>}:
  %Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.tidy.if(True{}, l, c, x)), Tr.Tree.del(~L.Call, L.Link.calls(l), c), Ed.out.calls(l, c, x)) :
    {I.by(L.Call, B, Tr.Tree.get(~L.Call, _, k), q) == ask(B, l, k, q) : Maybe<&2, B>}
  %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.del(~L.Call, L.Link.calls(l), c), k), Tb.pick(L.Call, U32.is_eq(c, k), None{}, I.call(l, k)), Tb.dict.del(~L.Call, L.Link.calls(l), c, k)) :
    {I.by(L.Call, B, _, q) == ask(B, l, k, q) : Maybe<&2, B>}
  Equal.trans(Maybe<&2, B>, I.by(L.Call, B, Tb.pick(L.Call, U32.is_eq(c, k), None{}, I.call(l, k)), q), Tb.pick(B, U32.is_eq(c, k), None{}, ask(B, l, k, q)), ask(B, l, k, q),
    by.pick(B, U32.is_eq(c, k), None{}, I.call(l, k), q),
    same.if(B, U32.is_eq(c, k), l, c, k, None{}, q, {==}, Equal.trans(Maybe<&2, B>, ask(B, l, c, q), q(x), None{}, ask.at(B, l, c, x, q, h), e)))

# The two questions
# -----------------

type Opn is Data:
  Opn{node: U32, from: L.Who, t: U32, under: Maybe<&2, U32>, root: Maybe<&2, U32>}

def Call.opn(x: L.Call) -> Maybe<&2, Opn>:
  match x:
    case L.Call{node, from, t, under, root, True{}, _, _, _, _}:
      Some{Opn{node, from, t, under, root}}
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      None{}

type Has is Data:
  Has{node: U32, w: L.Who, root: Maybe<&2, U32>}

def Call.has(x: L.Call) -> Maybe<&2, Has>:
  match x:
    case L.Call{node, _, _, _, root, _, L.Runs.at{w}, _, _, _}:
      Some{Has{node, w, root}}
    case L.Call{node, _, _, _, root, _, L.Runs.stop{w}, _, _, _}:
      Some{Has{node, w, root}}
    case L.Call{_, _, _, _, _, _, L.Runs.new{_}, _, _, _}:
      None{}
    case L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}:
      None{}

# who will hear of a call that is new
def Call.new(x: L.Call) -> Maybe<&2, Has>:
  match x:
    case L.Call{node, _, _, _, root, _, L.Runs.new{w}, _, _, _}:
      Some{Has{node, w, root}}
    case L.Call{_, _, _, _, _, _, L.Runs.at{_}, _, _, _}:
      None{}
    case L.Call{_, _, _, _, _, _, L.Runs.stop{_}, _, _, _}:
      None{}
    case L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}:
      None{}

type Val is Data:
  Val{node: U32, v: U32}

# the value of an open call
def Call.val(x: L.Call) -> Maybe<&2, Val>:
  match x:
    case L.Call{node, _, _, _, _, True{}, _, L.Answer.value{v}, _, _}:
      Some{Val{node, v}}
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.none{}, _, _}:
      None{}
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.local{}, _, _}:
      None{}
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      None{}

def opn(l: L.Link, k: U32) -> Maybe<&2, Opn>:
  ask(Opn, l, k, Call.opn)

def has(l: L.Link, k: U32) -> Maybe<&2, Has>:
  ask(Has, l, k, Call.has)

def new(l: L.Link, k: U32) -> Maybe<&2, Has>:
  ask(Has, l, k, Call.new)

def val(l: L.Link, k: U32) -> Maybe<&2, Val>:
  ask(Val, l, k, Call.val)

# Nothing is new
# --------------

# m: after. a: before. What is there was there
def Few(-A: Data, m: Maybe<&2, A>, -a: Maybe<&2, A>) -> Data:
  match m:
    case Some{x}:
      {a == Some{x} : Maybe<&2, A>}
    case None{}:
      Unit

# b: it may be new
def Less(-A: Data, b: Bool, m: Maybe<&2, A>, -a: Maybe<&2, A>) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      Few(A, m, a)

# b: it is gone
def Gone(-A: Data, b: Bool, m: Maybe<&2, A>, -a: Maybe<&2, A>) -> Data:
  match b:
    case True{}:
      {m == None{} : Maybe<&2, A>}
    case False{}:
      Few(A, m, a)

def few.same(-A: Data, m: Maybe<&2, A>) -> Few(A, m, m):
  match m:
    case Some{_}:
      {==}
    case None{}:
      Unit{}

def few.eq(-A: Data, m: Maybe<&2, A>, -a: Maybe<&2, A>, e: {m == a : Maybe<&2, A>}) -> Few(A, m, a):
  %e : Few(A, m, _)
  few.same(A, m)

def few.then(-A: Data, n: Maybe<&2, A>, -m: Maybe<&2, A>, -a: Maybe<&2, A>, f: Few(A, n, m), g: Few(A, m, a)) -> Few(A, n, a):
  match n:
    case Some{x}:
      %f : Few(A, _, a)
      g
    case None{}:
      Unit{}

def less.of(-A: Data, b: Bool, -m: Maybe<&2, A>, -a: Maybe<&2, A>, f: Few(A, m, a)) -> Less(A, b, m, a):
  match b:
    case True{}:
      Unit{}
    case False{}:
      f

def less.then(-A: Data, b: Bool, c: Bool, n: Maybe<&2, A>, -m: Maybe<&2, A>, -a: Maybe<&2, A>, f: Less(A, b, n, m), g: Less(A, c, m, a)) -> Less(A, b || c, n, a):
  match b c:
    case True{} _:
      Unit{}
    case False{} True{}:
      Unit{}
    case False{} False{}:
      few.then(A, n, m, a, f, g)

def few.none(-A: Data, n: Maybe<&2, A>, f: Few(A, n, None{})) -> {n == None{} : Maybe<&2, A>}:
  match n:
    case Some{x}:
      Equal.sym(Maybe<&2, A>, None{}, Some{x}, f)
    case None{}:
      {==}

def gone.of(-A: Data, b: Bool, m: Maybe<&2, A>, -a: Maybe<&2, A>, e: {b == True{} : Bool} -> {m == None{} : Maybe<&2, A>}, f: Few(A, m, a)) -> Gone(A, b, m, a):
  match b:
    case True{}:
      e({==})
    case False{}:
      f

def gone.then(-A: Data, b: Bool, c: Bool, n: Maybe<&2, A>, -m: Maybe<&2, A>, -a: Maybe<&2, A>, f: Gone(A, b, n, m), g: Gone(A, c, m, a)) -> Gone(A, b || c, n, a):
  match b c:
    case True{} _:
      f
    case False{} True{}:
      few.none(A, n, (%g : Few(A, n, _); f))
    case False{} False{}:
      few.then(A, n, m, a, f, g)

def few.pick(-B: Data, b: Bool, -l: L.Link, +c: U32, +k: U32, -x: L.Call, -u: Maybe<&2, B>, v: Maybe<&2, B>, -q: L.Call -> Maybe<&2, B>, e: {U32.is_eq(c, k) == b : Bool}, h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, hv: {v == ask(B, l, k, q) : Maybe<&2, B>}, f: Few(B, u, q(x))) ->
  Few(B, Tb.pick(B, b, u, v), ask(B, l, k, q)):
  match b:
    case True{}:
      %Q.eq.of(c, k, e) : Few(B, u, ask(B, l, _, q))
      %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{x}, h) : Few(B, u, I.by(L.Call, B, _, q))
      f
    case False{}:
      few.eq(B, v, ask(B, l, k, q), hv)

# What stays
# ----------

type CalmSide is Data:
  CalmSide{view: L.View, keys: L.Dict(U32), wait: L.Wait, awaits: L.Marks(), drops: L.Us(), user: Maybe<&2, Ro.Say<L.Body>>, runs: Bool, is_dead: Bool}

def calm.side(s: L.Side) -> CalmSide:
  match s:
    case L.Side{view, keys, _, _, _, wait, awaits, _, drops, user, _, _, runs, is_dead}:
      CalmSide{view, keys, wait, awaits, drops, user, runs, is_dead}

type Calm is Data:
  Calm{main: Bool, cap: Nat, slots: U32, shapes: L.Dict(L.Shape), one: CalmSide, two: CalmSide, out: CalmSide, places: List<&2, L.Who>, ask: Maybe<&2, L.Body>, asked: L.Us(), gone: L.Us()}

# the blocks without their counts
def bone(u: Unit, m: Maybe<&2, L.Shape>) -> Maybe<&2, L.Shape>:
  match m:
    case Some{L.Shape{kids, size, _}}:
      Some{L.Shape{kids, size, 0n}}
    case None{}:
      None{}

def bones(t: L.Dict(L.Shape)) -> L.Dict(L.Shape):
  Tr.Tree.map(~Maybe<&2, L.Shape>, ~Maybe<&2, L.Shape>, ~Unit, ~bone, Unit{}, t)

def calm(l: L.Link) -> Calm:
  match l:
    case L.Link{main, cap, slots, _, shapes, _, one, two, out, places, ask, asked, _, gone}:
      Calm{main, cap, slots, bones(shapes), calm.side(one), calm.side(two), calm.side(out), places, ask, asked, gone}

# from l to m: cut are the calls that are not open any longer, done those that nobody has any longer. No call is new, and one that is done is not.
# b: a call that is done can have a new value
def Turn.on(+b: Bool, -l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), +k: U32) -> Data:
  K.P2({opn(m, k) == Tb.pick(Opn, I.has(cut, k), None{}, opn(l, k)) : Maybe<&2, Opn>}, K.P2({has(m, k) == Tb.pick(Has, I.has(done, k), None{}, has(l, k)) : Maybe<&2, Has>},
    K.P2(Gone(Has, I.has(done, k), new(m, k), new(l, k)), Less(Val, b && I.has(done, k), val(m, k), val(l, k)))))

def Turn.at(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), +k: U32) -> Data:
  Turn.on(False{}, l, m, cut, done, k)

def Turns(+b: Bool, -l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us()) -> Data:
  K.P2({calm(m) == calm(l) : Calm}, Ev.Every(k => Turn.on(b, l, m, cut, done, k)))

def Turn(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us()) -> Data:
  Turns(False{}, l, m, cut, done)

type Four is Data:
  Four{l: L.Link, m: L.Link, cut: L.Us(), done: L.Us()}

# One after the other
# -------------------

type Then is Data:
  Then{b: Bool, l: L.Link, m: L.Link, n: L.Link, c1: L.Us(), d1: L.Us(), c2: L.Us(), d2: L.Us()}

def then.know(q: Then) -> Data:
  match q:
    case Then{+b, l, m, n, c1, d1, c2, d2}:
      K.P2(Ev.Every(k => Turn.on(b, l, m, c1, d1, k)), Ev.Every(k => Turn.on(b, m, n, c2, d2, k)))

def then.goal(q: Then, +k: U32) -> Data:
  match q:
    case Then{+b, l, m, n, c1, d1, c2, d2}:
      Turn.on(b, l, n, List.append(&2, U32, c2, c1), List.append(&2, U32, d2, d1), k)

def then.one(-B: Data, -a: Maybe<&2, B>, -b: Maybe<&2, B>, -c: Maybe<&2, B>, +xs: L.Us(), +ys: L.Us(), +k: U32, e: {b == Tb.pick(B, I.has(xs, k), None{}, a) : Maybe<&2, B>}, f: {c == Tb.pick(B, I.has(ys, k), None{}, b) : Maybe<&2, B>}) ->
  {c == Tb.pick(B, I.has(List.append(&2, U32, ys, xs), k), None{}, a) : Maybe<&2, B>}:
  %Equal.sym(Bool, I.has(List.append(&2, U32, ys, xs), k), I.has(ys, k) || I.has(xs, k), At.in.append(ys, xs, k)) : {c == Tb.pick(B, _, None{}, a) : Maybe<&2, B>}
  %Op.pick.or(B, I.has(ys, k), I.has(xs, k), a) : {c == _ : Maybe<&2, B>}
  %e : {c == Tb.pick(B, I.has(ys, k), None{}, _) : Maybe<&2, B>}
  f

def then.if(-B: Data, b: Bool, -x: Bool, -y: Bool, -c: Maybe<&2, B>, -a: Maybe<&2, B>, h: Less(B, (b && x) || (b && y), c, a)) -> Less(B, b && (x || y), c, a):
  match b:
    case True{}:
      h
    case False{}:
      h

def then.less(-B: Data, +b0: Bool, -a: Maybe<&2, B>, -b: Maybe<&2, B>, +c: Maybe<&2, B>, +xs: L.Us(), +ys: L.Us(), +k: U32, f: Less(B, b0 && I.has(ys, k), c, b), g: Less(B, b0 && I.has(xs, k), b, a)) -> Less(B, b0 && I.has(List.append(&2, U32, ys, xs), k), c, a):
  %Equal.sym(Bool, I.has(List.append(&2, U32, ys, xs), k), I.has(ys, k) || I.has(xs, k), At.in.append(ys, xs, k)) : Less(B, b0 && _, c, a)
  then.if(B, b0, I.has(ys, k), I.has(xs, k), c, a, less.then(B, b0 && I.has(ys, k), b0 && I.has(xs, k), c, b, a, f, g))

def then.gone(-B: Data, -a: Maybe<&2, B>, -b: Maybe<&2, B>, c: Maybe<&2, B>, +xs: L.Us(), +ys: L.Us(), +k: U32, f: Gone(B, I.has(ys, k), c, b), g: Gone(B, I.has(xs, k), b, a)) -> Gone(B, I.has(List.append(&2, U32, ys, xs), k), c, a):
  %Equal.sym(Bool, I.has(List.append(&2, U32, ys, xs), k), I.has(ys, k) || I.has(xs, k), At.in.append(ys, xs, k)) : Gone(B, _, c, a)
  gone.then(B, I.has(ys, k), I.has(xs, k), c, b, a, f, g)

def then.two(+b0: Bool, -l: L.Link, -m: L.Link, +n: L.Link, +c1: L.Us(), +d1: L.Us(), +c2: L.Us(), +d2: L.Us(), +k: U32, a: Turn.on(b0, l, m, c1, d1, k), b: Turn.on(b0, m, n, c2, d2, k)) ->
  Turn.on(b0, l, n, List.append(&2, U32, c2, c1), List.append(&2, U32, d2, d1), k):
  match a b:
    case Tuple{a1, Tuple{a2, Tuple{a3, a4}}} Tuple{b1, Tuple{b2, Tuple{b3, b4}}}:
      Tuple{then.one(Opn, opn(l, k), opn(m, k), opn(n, k), c1, c2, k, a1, b1), Tuple{then.one(Has, has(l, k), has(m, k), has(n, k), d1, d2, k, a2, b2),
        Tuple{then.gone(Has, new(l, k), new(m, k), new(n, k), d1, d2, k, b3, a3), then.less(Val, b0, val(l, k), val(m, k), val(n, k), d1, d2, k, b4, a4)}}}

def then.each(+q: Then, +hs: then.know(q), +k: U32) -> then.goal(q, k):
  match q hs:
    case Then{+b0, +l, +m, +n, +c1, +d1, +c2, +d2} Tuple{+a, +b}:
      then.two(b0, l, m, n, c1, d1, c2, d2, k, Ev.out(j => Turn.on(b0, l, m, c1, d1, j), a, k), Ev.out(j => Turn.on(b0, m, n, c2, d2, j), b, k))

def turns.then(+b0: Bool, +l: L.Link, +m: L.Link, +n: L.Link, +c1: L.Us(), +d1: L.Us(), +c2: L.Us(), +d2: L.Us(), a: Turns(b0, l, m, c1, d1), b: Turns(b0, m, n, c2, d2)) ->
  Turns(b0, l, n, List.append(&2, U32, c2, c1), List.append(&2, U32, d2, d1)):
  match a b:
    case Tuple{e, +a} Tuple{f, +b}:
      Tuple{Equal.trans(Calm, calm(n), calm(m), calm(l), f, e), Ev.in(~Then, ~then.know, ~then.goal, ~then.each, Then{b0, l, m, n, c1, d1, c2, d2}, Tuple{a, b})}

def turn.then(+l: L.Link, +m: L.Link, +n: L.Link, +c1: L.Us(), +d1: L.Us(), +c2: L.Us(), +d2: L.Us(), a: Turn(l, m, c1, d1), b: Turn(m, n, c2, d2)) ->
  Turn(l, n, List.append(&2, U32, c2, c1), List.append(&2, U32, d2, d1)):
  turns.then(False{}, l, m, n, c1, d1, c2, d2, a, b)

# no new value at all
type Weak is Data:
  Weak{b: Bool, l: L.Link, m: L.Link, cut: L.Us(), done: L.Us()}

def weak.know(q: Weak) -> Data:
  match q:
    case Weak{_, l, m, cut, done}:
      Ev.Every(k => Turn.at(l, m, cut, done, k))

def weak.goal(q: Weak, +k: U32) -> Data:
  match q:
    case Weak{+b, l, m, cut, done}:
      Turn.on(b, l, m, cut, done, k)

def weak.at(+b: Bool, -l: L.Link, -m: L.Link, -cut: L.Us(), done: L.Us(), +k: U32, h: Turn.at(l, m, cut, done, k)) -> Turn.on(b, l, m, cut, done, k):
  match h:
    case Tuple{x, Tuple{y, Tuple{z, u}}}:
      Tuple{x, Tuple{y, Tuple{z, less.of(Val, b && I.has(done, k), val(m, k), val(l, k), u)}}}

def weak.each(+q: Weak, +h: weak.know(q), +k: U32) -> weak.goal(q, k):
  match q:
    case Weak{+b, +l, +m, +cut, +done}:
      weak.at(b, l, m, cut, done, k, Ev.out(j => Turn.at(l, m, cut, done, j), h, k))

def turn.weak(+b: Bool, +l: L.Link, +m: L.Link, +cut: L.Us(), +done: L.Us(), t: Turn(l, m, cut, done)) -> Turns(b, l, m, cut, done):
  match t:
    case Tuple{e, +h}:
      Tuple{e, Ev.in(~Weak, ~weak.know, ~weak.goal, ~weak.each, Weak{b, l, m, cut, done}, h)}

# The same calls
# --------------

def stay.know(q: Four) -> Data:
  match q:
    case Four{l, m, _, _}:
      {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}

def stay.goal(q: Four, +k: U32) -> Data:
  match q:
    case Four{l, m, _, _}:
      Turn.at(l, m, Nil{}, Nil{}, k)

def stay.each(+q: Four, +e: stay.know(q), +k: U32) -> stay.goal(q, k):
  match q:
    case Four{+l, +m, _, _}:
      Tuple{ask.to(Opn, l, m, k, Call.opn, e), Tuple{ask.to(Has, l, m, k, Call.has, e),
        Tuple{few.eq(Has, new(m, k), new(l, k), ask.to(Has, l, m, k, Call.new, e)), few.eq(Val, val(m, k), val(l, k), ask.to(Val, l, m, k, Call.val, e))}}}

def turn.stay(+l: L.Link, +m: L.Link, c: {calm(m) == calm(l) : Calm}, +e: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}) -> Turn(l, m, Nil{}, Nil{}):
  Tuple{c, Ev.in(~Four, ~stay.know, ~stay.goal, ~stay.each, Four{l, m, Nil{}, Nil{}}, e)}

# One call changes
# ----------------

def one(b: Bool, c: U32) -> L.Us():
  match b:
    case True{}:
      [c]
    case False{}:
      Nil{}

type Put is Data:
  Put{b1: Bool, b2: Bool, l: L.Link, c: U32, x: L.Call, y: L.Call}

def put.know(q: Put) -> Data:
  match q:
    case Put{b1, b2, l, c, x, y}:
      K.P2({I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, K.P2({Call.opn(y) == Tb.pick(Opn, b1, None{}, Call.opn(x)) : Maybe<&2, Opn>}, K.P2({Call.has(y) == Tb.pick(Has, b2, None{}, Call.has(x)) : Maybe<&2, Has>}, K.P2(Gone(Has, b2, Call.new(y), Call.new(x)), Few(Val, Call.val(y), Call.val(x))))))

def put.goal(q: Put, +k: U32) -> Data:
  match q:
    case Put{b1, b2, +l, +c, _, +y}:
      Turn.at(l, L.Link.put(l, c, y), one(b1, c), one(b2, c), k)

def put.one(-B: Data, b: Bool, +l: L.Link, +c: U32, +x: L.Call, +y: L.Call, -q: L.Call -> Maybe<&2, B>, +k: U32, h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, e: {q(y) == Tb.pick(B, b, None{}, q(x)) : Maybe<&2, B>}) ->
  {ask(B, L.Link.put(l, c, y), k, q) == Tb.pick(B, I.has(one(b, c), k), None{}, ask(B, l, k, q)) : Maybe<&2, B>}:
  match b:
    case True{}:
      %At.or.false(U32.is_eq(c, k)) : {ask(B, L.Link.put(l, c, y), k, q) == Tb.pick(B, _, None{}, ask(B, l, k, q)) : Maybe<&2, B>}
      ask.cut(B, l, c, y, k, q, e)
    case False{}:
      ask.keep(B, l, c, x, y, k, q, h, e)

def put.few(-B: Data, +l: L.Link, +c: U32, -x: L.Call, +y: L.Call, +k: U32, q: L.Call -> Maybe<&2, B>, h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, f: Few(B, q(y), q(x))) -> Few(B, ask(B, L.Link.put(l, c, y), k, q), ask(B, l, k, q)):
  %Equal.sym(Maybe<&2, B>, ask(B, L.Link.put(l, c, y), k, q), Tb.pick(B, U32.is_eq(c, k), q(y), ask(B, l, k, q)), ask.put(B, l, c, y, k, q)) : Few(B, _, ask(B, l, k, q))
  few.pick(B, U32.is_eq(c, k), l, c, k, x, q(y), ask(B, l, k, q), q, {==}, h, {==}, f)

def put.new(-B: Data, d: Bool, l: L.Link, +c: U32, +k: U32, -u: Maybe<&2, B>, q: L.Call -> Maybe<&2, B>) -> Less(B, d, Tb.pick(B, d, u, ask(B, l, k, q)), ask(B, l, k, q)):
  match d:
    case True{}:
      Unit{}
    case False{}:
      few.same(B, ask(B, l, k, q))

def put.not(-B: Data, d: Bool, l: L.Link, +c: U32, +k: U32, -u: Maybe<&2, B>, q: L.Call -> Maybe<&2, B>, e: {u == None{} : Maybe<&2, B>}) -> Gone(B, d, Tb.pick(B, d, u, ask(B, l, k, q)), ask(B, l, k, q)):
  match d:
    case True{}:
      e
    case False{}:
      few.same(B, ask(B, l, k, q))

def put.gone(-B: Data, b: Bool, +l: L.Link, +c: U32, -x: L.Call, +y: L.Call, +k: U32, q: L.Call -> Maybe<&2, B>, h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, f: Gone(B, b, q(y), q(x))) -> Gone(B, I.has(one(b, c), k), ask(B, L.Link.put(l, c, y), k, q), ask(B, l, k, q)):
  match b:
    case True{}:
      %At.or.false(U32.is_eq(c, k)) : Gone(B, _, ask(B, L.Link.put(l, c, y), k, q), ask(B, l, k, q))
      %Equal.sym(Maybe<&2, B>, ask(B, L.Link.put(l, c, y), k, q), Tb.pick(B, U32.is_eq(c, k), q(y), ask(B, l, k, q)), ask.put(B, l, c, y, k, q)) : Gone(B, U32.is_eq(c, k), _, ask(B, l, k, q))
      put.not(B, U32.is_eq(c, k), l, c, k, q(y), q, f)
    case False{}:
      put.few(B, l, c, x, y, k, q, h, f)

def put.less(-B: Data, b: Bool, +l: L.Link, +c: U32, -x: L.Call, +y: L.Call, +k: U32, q: L.Call -> Maybe<&2, B>, h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, f: Less(B, b, q(y), q(x))) -> Less(B, I.has(one(b, c), k), ask(B, L.Link.put(l, c, y), k, q), ask(B, l, k, q)):
  match b:
    case True{}:
      %At.or.false(U32.is_eq(c, k)) : Less(B, _, ask(B, L.Link.put(l, c, y), k, q), ask(B, l, k, q))
      %Equal.sym(Maybe<&2, B>, ask(B, L.Link.put(l, c, y), k, q), Tb.pick(B, U32.is_eq(c, k), q(y), ask(B, l, k, q)), ask.put(B, l, c, y, k, q)) : Less(B, U32.is_eq(c, k), _, ask(B, l, k, q))
      put.new(B, U32.is_eq(c, k), l, c, k, q(y), q)
    case False{}:
      put.few(B, l, c, x, y, k, q, h, f)

def put.each(+q: Put, +hs: put.know(q), +k: U32) -> put.goal(q, k):
  match q hs:
    case Put{+b1, +b2, +l, +c, +x, +y} Tuple{+h, Tuple{+e, Tuple{+f, Tuple{+fn, +fv}}}}:
      Tuple{put.one(Opn, b1, l, c, x, y, Call.opn, k, h, e), Tuple{put.one(Has, b2, l, c, x, y, Call.has, k, h, f), Tuple{put.gone(Has, b2, l, c, x, y, k, Call.new, h, fn), put.few(Val, l, c, x, y, k, Call.val, h, fv)}}}

def put.calm(l: L.Link, -c: U32, -y: L.Call) -> {calm(L.Link.put(l, c, y)) == calm(l) : Calm}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def turn.put(+b1: Bool, +b2: Bool, +l: L.Link, +c: U32, +x: L.Call, +y: L.Call, +h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, +e: {Call.opn(y) == Tb.pick(Opn, b1, None{}, Call.opn(x)) : Maybe<&2, Opn>},
  +f: {Call.has(y) == Tb.pick(Has, b2, None{}, Call.has(x)) : Maybe<&2, Has>}, +fn: Gone(Has, b2, Call.new(y), Call.new(x)), +fv: Few(Val, Call.val(y), Call.val(x))) -> Turn(l, L.Link.put(l, c, y), one(b1, c), one(b2, c)):
  Tuple{put.calm(l, c, y), Ev.in(~Put, ~put.know, ~put.goal, ~put.each, Put{b1, b2, l, c, x, y}, Tuple{h, Tuple{e, Tuple{f, Tuple{fn, fv}}}})}

# The call c gets a value, and nobody runs it any longer
def value.know(q: Put) -> Data:
  match q:
    case Put{_, _, l, c, x, y}:
      K.P2({I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, K.P2({Call.opn(y) == Call.opn(x) : Maybe<&2, Opn>}, K.P2({Call.has(y) == None{} : Maybe<&2, Has>}, {Call.new(y) == None{} : Maybe<&2, Has>})))

def value.goal(q: Put, +k: U32) -> Data:
  match q:
    case Put{_, _, +l, +c, _, +y}:
      Turn.on(True{}, l, L.Link.put(l, c, y), Nil{}, [c], k)

def value.each(+q: Put, +hs: value.know(q), +k: U32) -> value.goal(q, k):
  match q hs:
    case Put{_, _, +l, +c, +x, +y} Tuple{+h, Tuple{+e, Tuple{+f, +n}}}:
      Tuple{put.one(Opn, False{}, l, c, x, y, Call.opn, k, h, e), Tuple{put.one(Has, True{}, l, c, x, y, Call.has, k, h, f), Tuple{put.gone(Has, True{}, l, c, x, y, k, Call.new, h, n), put.less(Val, True{}, l, c, x, y, k, Call.val, h, Unit{})}}}

def turn.value(+l: L.Link, +c: U32, +x: L.Call, +y: L.Call, +h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, +e: {Call.opn(y) == Call.opn(x) : Maybe<&2, Opn>}, +f: {Call.has(y) == None{} : Maybe<&2, Has>}, +n: {Call.new(y) == None{} : Maybe<&2, Has>}) -> Turns(True{}, l, L.Link.put(l, c, y), Nil{}, [c]):
  Tuple{put.calm(l, c, y), Ev.in(~Put, ~value.know, ~value.goal, ~value.each, Put{False{}, True{}, l, c, x, y}, Tuple{h, Tuple{e, Tuple{f, n}}})}

# A call is taken out
# -------------------

def out.goal(q: Put, +k: U32) -> Data:
  match q:
    case Put{_, _, +l, +c, +x, _}:
      Turn.at(l, L.Link.tidy.if(True{}, l, c, x), Nil{}, Nil{}, k)

def out.know(q: Put) -> Data:
  match q:
    case Put{_, _, l, c, x, _}:
      K.P2({I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, K.P2({Call.opn(x) == None{} : Maybe<&2, Opn>}, {Call.has(x) == None{} : Maybe<&2, Has>}))

def out.pick(-B: Data, b: Bool, -a: Maybe<&2, B>, v: Maybe<&2, B>, e: {v == a : Maybe<&2, B>}) -> Few(B, Tb.pick(B, b, None{}, v), a):
  match b:
    case True{}:
      Unit{}
    case False{}:
      few.eq(B, v, a, e)

def out.few(-B: Data, +l: L.Link, +c: U32, +x: L.Call, +k: U32, q: L.Call -> Maybe<&2, B>) -> Few(B, ask(B, L.Link.tidy.if(True{}, l, c, x), k, q), ask(B, l, k, q)):
  %Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.tidy.if(True{}, l, c, x)), Tr.Tree.del(~L.Call, L.Link.calls(l), c), Ed.out.calls(l, c, x)) :
    Few(B, I.by(L.Call, B, Tr.Tree.get(~L.Call, _, k), q), ask(B, l, k, q))
  %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.del(~L.Call, L.Link.calls(l), c), k), Tb.pick(L.Call, U32.is_eq(c, k), None{}, I.call(l, k)), Tb.dict.del(~L.Call, L.Link.calls(l), c, k)) :
    Few(B, I.by(L.Call, B, _, q), ask(B, l, k, q))
  %Equal.sym(Maybe<&2, B>, I.by(L.Call, B, Tb.pick(L.Call, U32.is_eq(c, k), None{}, I.call(l, k)), q), Tb.pick(B, U32.is_eq(c, k), None{}, ask(B, l, k, q)), by.pick(B, U32.is_eq(c, k), None{}, I.call(l, k), q)) :
    Few(B, _, ask(B, l, k, q))
  out.pick(B, U32.is_eq(c, k), ask(B, l, k, q), ask(B, l, k, q), {==})

def out.each(+q: Put, +hs: out.know(q), +k: U32) -> out.goal(q, k):
  match q hs:
    case Put{_, _, +l, +c, +x, _} Tuple{+h, Tuple{+e, +f}}:
      Tuple{ask.out(Opn, l, c, x, k, Call.opn, h, e), Tuple{ask.out(Has, l, c, x, k, Call.has, h, f), Tuple{out.few(Has, l, c, x, k, Call.new), out.few(Val, l, c, x, k, Call.val)}}}

def out.calm(l: L.Link, -c: U32, x: L.Call) -> {calm(L.Link.tidy.if(True{}, l, c, x)) == calm(l) : Calm}:
  match l x:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Call{_, _, _, _, _, _, _, L.Answer.value{_}, _, _}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Call{_, _, _, _, _, _, _, L.Answer.none{}, _, _}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Call{_, _, _, _, _, _, _, L.Answer.local{}, _, _}:
      {==}

def turn.out(+l: L.Link, +c: U32, +x: L.Call, +h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, +e: {Call.opn(x) == None{} : Maybe<&2, Opn>}, +f: {Call.has(x) == None{} : Maybe<&2, Has>}) -> Turn(l, L.Link.tidy.if(True{}, l, c, x), Nil{}, Nil{}):
  Tuple{out.calm(l, c, x), Ev.in(~Put, ~out.know, ~out.goal, ~out.each, Put{False{}, False{}, l, c, x, x}, Tuple{h, Tuple{e, f}})}

# The sides
# ---------

def calm.set(l: L.Link, w: L.Who, -s: L.Side, e: {calm.side(s) == calm.side(L.Link.side(l, w)) : CalmSide}) -> {calm(L.Link.set(l, w, s)) == calm(l) : Calm}:
  match l w:
    case L.Link{main, cap, slots, _, shapes, _, one, two, out, places, ask, asked, _, gone} L.Who.one{}:
      Equal.cong(CalmSide, Calm, z => Calm{main, cap, slots, bones(shapes), z, calm.side(two), calm.side(out), places, ask, asked, gone}, calm.side(s), calm.side(one), e)
    case L.Link{main, cap, slots, _, shapes, _, one, two, out, places, ask, asked, _, gone} L.Who.two{}:
      Equal.cong(CalmSide, Calm, z => Calm{main, cap, slots, bones(shapes), calm.side(one), z, calm.side(out), places, ask, asked, gone}, calm.side(s), calm.side(two), e)
    case L.Link{main, cap, slots, _, shapes, _, one, two, out, places, ask, asked, _, gone} L.Who.out{}:
      Equal.cong(CalmSide, Calm, z => Calm{main, cap, slots, bones(shapes), calm.side(one), calm.side(two), z, places, ask, asked, gone}, calm.side(s), calm.side(out), e)

def calm.push(s: L.Side, -f: Bool, -x: L.What, -c: U32) -> {calm.side(L.Side.push(s, f, x, c)) == calm.side(s) : CalmSide}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def push.calm.if(b: Bool, +l: L.Link, +w: L.Who, -s: L.Side, e: {calm.side(s) == calm.side(L.Link.side(l, w)) : CalmSide}) -> {calm(L.Link.push.if(b, l, w, s)) == calm(l) : Calm}:
  match b:
    case True{}:
      {==}
    case False{}:
      calm.set(l, w, s, e)

def turn.push(+l: L.Link, +w: L.Who, +f: Bool, +x: L.What, +c: U32) -> Turn(l, L.Link.push(l, w, f, x, c), Nil{}, Nil{}):
  turn.stay(l, L.Link.push(l, w, f, x, c), push.calm.if(L.Side.is_dead(L.Link.side(l, w)), l, w, L.Side.push(L.Link.side(l, w), f, x, c), calm.push(L.Link.side(l, w), f, x, c)), At.push.calls(l, w, f, x, c))

def calm.near(s: L.Side, -t: L.Marks()) -> {calm.side(L.Side.with_near(s, t)) == calm.side(s) : CalmSide}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def turn.far(+l: L.Link, +w: L.Who, +c: U32) -> Turn(l, L.Link.far(l, w, c), Nil{}, Nil{}):
  +s = {L.Side.with_near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c)) : L.Side}
  turn.stay(l, L.Link.set(l, w, s), calm.set(l, w, s, calm.near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c))), At.set.calls(l, w, s))

def calm.open(s: L.Side, -t: L.Dict(U32)) -> {calm.side(L.Side.with_open(s, t)) == calm.side(s) : CalmSide}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def turn.unopen(+l: L.Link, +w: L.Who, +t: U32) -> Turn(l, L.Link.unopen(l, w, t), Nil{}, Nil{}):
  +s = {L.Side.with_open(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.open(L.Link.side(l, w)), t)) : L.Side}
  turn.stay(l, L.Link.set(l, w, s), calm.set(l, w, s, calm.open(L.Link.side(l, w), Tr.Tree.del(~U32, L.Side.open(L.Link.side(l, w)), t))), At.set.calls(l, w, s))

def calm.work(b: Bool, s: L.Side, -c: U32) -> {calm.side(L.Side.del_work.if(b, s, c)) == calm.side(s) : CalmSide}:
  match b s:
    case True{} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case False{} _:
      {==}

def turn.work(+l: L.Link, +w: L.Who, +c: U32) -> Turn(l, L.Link.del_work(l, w, c), Nil{}, Nil{}):
  +s = {L.Side.del_work(L.Link.side(l, w), c) : L.Side}
  turn.stay(l, L.Link.set(l, w, s), calm.set(l, w, s, calm.work(L.Dict.has(~Unit, L.Side.work(L.Link.side(l, w)), c), L.Link.side(l, w), c)), At.set.calls(l, w, s))

# The lists of a call are not seen
# --------------------------------

def back.opn(+c: U32, x: L.Call) -> {Call.opn(Ed.back.f(c, x)) == Call.opn(x) : Maybe<&2, Opn>}:
  match x:
    case L.Call{_, _, _, _, _, True{}, _, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      {==}

def back.has(+c: U32, x: L.Call) -> {Call.has(Ed.back.f(c, x)) == Call.has(x) : Maybe<&2, Has>}:
  match x:
    case L.Call{_, _, _, _, _, _, L.Runs.at{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.stop{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.new{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}:
      {==}

def unpart.opn(+c: U32, x: L.Call) -> {Call.opn(Ed.unpart.f(c, x)) == Call.opn(x) : Maybe<&2, Opn>}:
  match x:
    case L.Call{_, _, _, _, _, True{}, _, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      {==}

def unpart.has(+c: U32, x: L.Call) -> {Call.has(Ed.unpart.f(c, x)) == Call.has(x) : Maybe<&2, Has>}:
  match x:
    case L.Call{_, _, _, _, _, _, L.Runs.at{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.stop{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.new{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}:
      {==}

def bare.opn(x: L.Call) -> {Call.opn(Ed.bare.f(x)) == Call.opn(x) : Maybe<&2, Opn>}:
  match x:
    case L.Call{_, _, _, _, _, True{}, _, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      {==}

def bare.has(x: L.Call) -> {Call.has(Ed.bare.f(x)) == Call.has(x) : Maybe<&2, Has>}:
  match x:
    case L.Call{_, _, _, _, _, _, L.Runs.at{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.stop{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.new{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}:
      {==}

def back.new(+c: U32, x: L.Call) -> Few(Has, Call.new(Ed.back.f(c, x)), Call.new(x)):
  match x:
    case L.Call{_, _, _, _, _, _, L.Runs.at{_}, _, _, _}:
      Unit{}
    case L.Call{_, _, _, _, _, _, L.Runs.stop{_}, _, _, _}:
      Unit{}
    case L.Call{_, _, _, _, _, _, L.Runs.new{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}:
      Unit{}

def back.val(+c: U32, x: L.Call) -> Few(Val, Call.val(Ed.back.f(c, x)), Call.val(x)):
  match x:
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.value{_}, _, _}:
      {==}
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.none{}, _, _}:
      Unit{}
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.local{}, _, _}:
      Unit{}
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      Unit{}

def unpart.new(+c: U32, x: L.Call) -> Few(Has, Call.new(Ed.unpart.f(c, x)), Call.new(x)):
  match x:
    case L.Call{_, _, _, _, _, _, L.Runs.at{_}, _, _, _}:
      Unit{}
    case L.Call{_, _, _, _, _, _, L.Runs.stop{_}, _, _, _}:
      Unit{}
    case L.Call{_, _, _, _, _, _, L.Runs.new{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}:
      Unit{}

def unpart.val(+c: U32, x: L.Call) -> Few(Val, Call.val(Ed.unpart.f(c, x)), Call.val(x)):
  match x:
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.value{_}, _, _}:
      {==}
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.none{}, _, _}:
      Unit{}
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.local{}, _, _}:
      Unit{}
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      Unit{}

def bare.new(x: L.Call) -> Few(Has, Call.new(Ed.bare.f(x)), Call.new(x)):
  match x:
    case L.Call{_, _, _, _, _, _, L.Runs.at{_}, _, _, _}:
      Unit{}
    case L.Call{_, _, _, _, _, _, L.Runs.stop{_}, _, _, _}:
      Unit{}
    case L.Call{_, _, _, _, _, _, L.Runs.new{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}:
      Unit{}

def bare.val(x: L.Call) -> Few(Val, Call.val(Ed.bare.f(x)), Call.val(x)):
  match x:
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.value{_}, _, _}:
      {==}
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.none{}, _, _}:
      Unit{}
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.local{}, _, _}:
      Unit{}
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      Unit{}

# Another one runs the call, or it has another answer
# ----------------------------------------------------

def val.runs(o: Bool, node: U32, -w1: L.Who, -t0: U32, -under: Maybe<&2, U32>, -root: Maybe<&2, U32>, -r: L.Runs, -s: L.Runs, ans: L.Answer, -parts: L.Marks(), -away: L.Marks()) ->
  Few(Val, Call.val(L.Call{node, w1, t0, under, root, o, s, ans, parts, away}), Call.val(L.Call{node, w1, t0, under, root, o, r, ans, parts, away})):
  match o ans:
    case True{} L.Answer.value{_}:
      {==}
    case True{} L.Answer.none{}:
      Unit{}
    case True{} L.Answer.local{}:
      Unit{}
    case False{} _:
      Unit{}

def new.ans(r: L.Runs, node: U32, -w1: L.Who, -t0: U32, -under: Maybe<&2, U32>, root: Maybe<&2, U32>, -o: Bool, -v: Bool, -ans: L.Answer, -bns: L.Answer, -parts: L.Marks(), -away: L.Marks(), -ay: L.Marks()) ->
  Few(Has, Call.new(L.Call{node, w1, t0, under, root, v, r, bns, parts, ay}), Call.new(L.Call{node, w1, t0, under, root, o, r, ans, parts, away})):
  match r:
    case L.Runs.new{_}:
      {==}
    case L.Runs.at{_}:
      Unit{}
    case L.Runs.stop{_}:
      Unit{}
    case L.Runs.none{}:
      Unit{}

# A call that is there, or is not
# -------------------------------

def turn.same(+l: L.Link) -> Turn(l, l, Nil{}, Nil{}):
  turn.stay(l, l, {==}, {==})

def turn.back.at(m: Maybe<&2, L.Call>, +l: L.Link, +k: U32, +c: U32, +h: {I.call(l, k) == m : Maybe<&2, L.Call>}) ->
  Turn(l, L.Link.edit.if(Maybe.is_some(&2, L.Call, m), l, k, Ed.back.f(c, Maybe.default(&2, L.Call, m, L.Call.none()))), Nil{}, Nil{}):
  match m:
    case Some{+x}:
      turn.put(False{}, False{}, l, k, x, Ed.back.f(c, x), h, back.opn(c, x), back.has(c, x), back.new(c, x), back.val(c, x))
    case None{}:
      turn.same(l)

def turn.back(+l: L.Link, w: L.Who, root: Maybe<&2, U32>, +c: U32) -> Turn(l, L.Link.back(l, w, root, c), Nil{}, Nil{}):
  match w root:
    case L.Who.out{} Some{+k}:
      turn.back.at(I.call(l, k), l, k, c, {==})
    case L.Who.out{} None{}:
      turn.same(l)
    case L.Who.one{} _:
      turn.same(l)
    case L.Who.two{} _:
      turn.same(l)

def turn.unpart.at(m: Maybe<&2, L.Call>, +l: L.Link, +k: U32, +c: U32, +h: {I.call(l, k) == m : Maybe<&2, L.Call>}) ->
  Turn(l, L.Link.edit.if(Maybe.is_some(&2, L.Call, m), l, k, Ed.unpart.f(c, Maybe.default(&2, L.Call, m, L.Call.none()))), Nil{}, Nil{}):
  match m:
    case Some{+x}:
      turn.put(False{}, False{}, l, k, x, Ed.unpart.f(c, x), h, unpart.opn(c, x), unpart.has(c, x), unpart.new(c, x), unpart.val(c, x))
    case None{}:
      turn.same(l)

def turn.unpart(+l: L.Link, m: Maybe<&2, U32>, +c: U32) -> Turn(l, L.Link.unpart(l, m, c), Nil{}, Nil{}):
  match m:
    case Some{+k}:
      turn.unpart.at(I.call(l, k), l, k, c, {==})
    case None{}:
      turn.same(l)

def turn.bare.at(m: Maybe<&2, L.Call>, +l: L.Link, +c: U32, +h: {I.call(l, c) == m : Maybe<&2, L.Call>}) ->
  Turn(l, L.Link.edit.if(Maybe.is_some(&2, L.Call, m), l, c, Ed.bare.f(Maybe.default(&2, L.Call, m, L.Call.none()))), Nil{}, Nil{}):
  match m:
    case Some{+x}:
      turn.put(False{}, False{}, l, c, x, Ed.bare.f(x), h, bare.opn(x), bare.has(x), bare.new(x), bare.val(x))
    case None{}:
      turn.same(l)

def turn.bare(+l: L.Link, +c: U32) -> Turn(l, L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})), Nil{}, Nil{}):
  turn.bare.at(I.call(l, c), l, c, {==})

# The blocks after one user more
# ------------------------------

def bones.set(w: Pt.Path, t: L.Dict(L.Shape), -y: L.Shape, -z: L.Shape, h: {Tp.at(Maybe<&2, L.Shape>, w, t, None{}) == Some{y} : Maybe<&2, L.Shape>}, +e: {bone(Unit{}, Some{z}) == bone(Unit{}, Some{y}) : Maybe<&2, L.Shape>}) ->
  {bones(Tp.set(Maybe<&2, L.Shape>, w, t, Some{z}, None{})) == bones(t) : L.Dict(L.Shape)}:
  match w t:
    case Pt.Path.here{} Tr.Tree.none{}:
      K.none.some(L.Shape, {bones(Tr.Tree.node{Some{z}, Tr.Tree.none{}, Tr.Tree.none{}}) == Tr.Tree.none{} : L.Dict(L.Shape)}, y, h)
    case Pt.Path.lo{+r} Tr.Tree.none{}:
      K.none.some(L.Shape, {bones(Tp.set(Maybe<&2, L.Shape>, Pt.Path.lo{r}, Tr.Tree.none{}, Some{z}, None{})) == Tr.Tree.none{} : L.Dict(L.Shape)}, y, h)
    case Pt.Path.hi{+r} Tr.Tree.none{}:
      K.none.some(L.Shape, {bones(Tp.set(Maybe<&2, L.Shape>, Pt.Path.hi{r}, Tr.Tree.none{}, Some{z}, None{})) == Tr.Tree.none{} : L.Dict(L.Shape)}, y, h)
    case Pt.Path.here{} Tr.Tree.node{x, lo, hi}:
      Equal.cong(Maybe<&2, L.Shape>, L.Dict(L.Shape), u => Tr.Tree.node{u, bones(lo), bones(hi)}, bone(Unit{}, Some{z}), bone(Unit{}, x),
        (%Equal.sym(Maybe<&2, L.Shape>, x, Some{y}, h) : {bone(Unit{}, Some{z}) == bone(Unit{}, _) : Maybe<&2, L.Shape>}; e))
    case Pt.Path.lo{+r} Tr.Tree.node{x, +lo, hi}:
      Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), u => Tr.Tree.node{bone(Unit{}, x), u, bones(hi)}, bones(Tp.set(Maybe<&2, L.Shape>, r, lo, Some{z}, None{})), bones(lo), bones.set(r, lo, y, z, h, e))
    case Pt.Path.hi{+r} Tr.Tree.node{x, lo, +hi}:
      Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), u => Tr.Tree.node{bone(Unit{}, x), bones(lo), u}, bones(Tp.set(Maybe<&2, L.Shape>, r, hi, Some{z}, None{})), bones(hi), bones.set(r, hi, y, z, h, e))

def bones.add(+t: L.Dict(L.Shape), +n: U32, +y: L.Shape, +z: L.Shape, h: {Tr.Tree.get(~L.Shape, t, n) == Some{y} : Maybe<&2, L.Shape>}, +e: {bone(Unit{}, Some{z}) == bone(Unit{}, Some{y}) : Maybe<&2, L.Shape>}) ->
  {bones(Tr.Tree.add(~L.Shape, t, n, z)) == bones(t) : L.Dict(L.Shape)}:
  +w = Tp.way(Nu.n33(), n)
  %Equal.sym(L.Dict(L.Shape), Tr.Tree.set(~Maybe<&2, L.Shape>, ~None{}, t, n, Some{z}), Tp.set(Maybe<&2, L.Shape>, w, t, Some{z}, None{}), Tp.set.of(~Maybe<&2, L.Shape>, ~None{}, t, n, Some{z})) : {bones(_) == bones(t) : L.Dict(L.Shape)}
  bones.set(w, t, y, z, (%Tp.at.of(~Maybe<&2, L.Shape>, ~None{}, t, n) : {_ == Some{y} : Maybe<&2, L.Shape>}; h), e)

# whether a block is there
def bones.at(w: Pt.Path, t: L.Dict(L.Shape)) -> {Maybe.is_some(&2, L.Shape, Tp.at(Maybe<&2, L.Shape>, w, bones(t), None{})) == Maybe.is_some(&2, L.Shape, Tp.at(Maybe<&2, L.Shape>, w, t, None{})) : Bool}:
  match w t:
    case Pt.Path.here{} Tr.Tree.none{}:
      {==}
    case Pt.Path.lo{_} Tr.Tree.none{}:
      {==}
    case Pt.Path.hi{_} Tr.Tree.none{}:
      {==}
    case Pt.Path.here{} Tr.Tree.node{Some{L.Shape{_, _, _}}, _, _}:
      {==}
    case Pt.Path.here{} Tr.Tree.node{None{}, _, _}:
      {==}
    case Pt.Path.lo{r} Tr.Tree.node{_, lo, _}:
      bones.at(r, lo)
    case Pt.Path.hi{r} Tr.Tree.node{_, _, hi}:
      bones.at(r, hi)

def bones.has(+t: L.Dict(L.Shape), +k: U32) -> {L.Dict.has(~L.Shape, bones(t), k) == L.Dict.has(~L.Shape, t, k) : Bool}:
  +w = Tp.way(Nu.n33(), k)
  %Equal.sym(Maybe<&2, L.Shape>, Tr.Tree.at(~Maybe<&2, L.Shape>, ~None{}, bones(t), k), Tp.at(Maybe<&2, L.Shape>, w, bones(t), None{}), Tp.at.of(~Maybe<&2, L.Shape>, ~None{}, bones(t), k)) :
    {Maybe.is_some(&2, L.Shape, _) == L.Dict.has(~L.Shape, t, k) : Bool}
  %Equal.sym(Maybe<&2, L.Shape>, Tr.Tree.at(~Maybe<&2, L.Shape>, ~None{}, t, k), Tp.at(Maybe<&2, L.Shape>, w, t, None{}), Tp.at.of(~Maybe<&2, L.Shape>, ~None{}, t, k)) :
    {Maybe.is_some(&2, L.Shape, Tp.at(Maybe<&2, L.Shape>, w, bones(t), None{})) == Maybe.is_some(&2, L.Shape, _) : Bool}
  bones.at(w, t)

def Calm.shapes(c: Calm) -> L.Dict(L.Shape):
  match c:
    case Calm{_, _, _, shapes, _, _, _, _, _, _, _}:
      shapes

def calm.shapes(l: L.Link) -> {Calm.shapes(calm(l)) == bones(L.Link.shapes(l)) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# a node that is there stays
def turn.node(+l: L.Link, +m: L.Link, -cut: L.Us(), -done: L.Us(), +k: U32, t: Turn(l, m, cut, done)) -> {I.l.node(m, k) == I.l.node(l, k) : Bool}:
  match t:
    case Tuple{e, _}:
      %bones.has(L.Link.shapes(m), k) : {_ == I.l.node(l, k) : Bool}
      %bones.has(L.Link.shapes(l), k) : {L.Dict.has(~L.Shape, bones(L.Link.shapes(m)), k) == _ : Bool}
      %calm.shapes(m) : {L.Dict.has(~L.Shape, _, k) == L.Dict.has(~L.Shape, bones(L.Link.shapes(l)), k) : Bool}
      %calm.shapes(l) : {L.Dict.has(~L.Shape, Calm.shapes(calm(m)), k) == L.Dict.has(~L.Shape, _, k) : Bool}
      Equal.cong(Calm, Bool, z => L.Dict.has(~L.Shape, Calm.shapes(z), k), calm(m), calm(l), e)
