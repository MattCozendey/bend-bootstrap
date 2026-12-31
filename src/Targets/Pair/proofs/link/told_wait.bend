# What a role says does not read what it waited for
# =================================================
#
# hide takes the wait of the role w away. Each step of the blocks and the notes does the same after it, and the last word writes the wait again. So a message leaves the same link, whatever w waited for before.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./told_calm.bend as Ca

def bare(s: L.Side) -> L.Side:
  L.Side.with_wait(s, L.Wait.none{})

# the side v of the link, without its wait when it is w
def side.hide(v: L.Who, w: L.Who, s: L.Side) -> L.Side:
  match v w:
    case L.Who.one{} L.Who.one{}:
      bare(s)
    case L.Who.two{} L.Who.two{}:
      bare(s)
    case L.Who.out{} L.Who.out{}:
      bare(s)
    case _ _:
      s

def hide(l: L.Link, +w: L.Who) -> L.Link:
  match l:
    case L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, gone}:
      L.Link{main, cap, slots, names, shapes, calls, side.hide(L.Who.one{}, w, one), side.hide(L.Who.two{}, w, two), side.hide(L.Who.out{}, w, out), places, ask, asked, loose, gone}

# f gives the same without the wait
def C(-l: L.Link, +w: L.Who, -f: L.Link -> L.Link) -> Data:
  {f(hide(l, w)) == hide(f(l), w) : L.Link}

def then(-l: L.Link, +w: L.Who, -f: L.Link -> L.Link, -g: L.Link -> L.Link, a: C(l, w, f), b: C(f(l), w, g)) -> C(l, w, z => g(f(z))):
  Equal.trans(L.Link, g(f(hide(l, w))), g(hide(f(l), w)), hide(g(f(l)), w), Equal.cong(L.Link, L.Link, z => g(z), f(hide(l, w)), hide(f(l), w), a), b)

# A side
# ------

def hide.of(v: L.Who, w: L.Who, +s: L.Side, -p: L.Side -> L.Side, e: @+s: L.Side -> {p(bare(s)) == bare(p(s)) : L.Side}) -> {p(side.hide(v, w, s)) == side.hide(v, w, p(s)) : L.Side}:
  match v w:
    case L.Who.one{} L.Who.one{}:
      e(s)
    case L.Who.one{} L.Who.two{}:
      {==}
    case L.Who.one{} L.Who.out{}:
      {==}
    case L.Who.two{} L.Who.one{}:
      {==}
    case L.Who.two{} L.Who.two{}:
      e(s)
    case L.Who.two{} L.Who.out{}:
      {==}
    case L.Who.out{} L.Who.one{}:
      {==}
    case L.Who.out{} L.Who.two{}:
      {==}
    case L.Who.out{} L.Who.out{}:
      e(s)

def hide.read(v: L.Who, w: L.Who, +s: L.Side, -A: Data, -q: L.Side -> A, e: @+s: L.Side -> {q(bare(s)) == q(s) : A}) -> {q(side.hide(v, w, s)) == q(s) : A}:
  match v w:
    case L.Who.one{} L.Who.one{}:
      e(s)
    case L.Who.one{} L.Who.two{}:
      {==}
    case L.Who.one{} L.Who.out{}:
      {==}
    case L.Who.two{} L.Who.one{}:
      {==}
    case L.Who.two{} L.Who.two{}:
      e(s)
    case L.Who.two{} L.Who.out{}:
      {==}
    case L.Who.out{} L.Who.one{}:
      {==}
    case L.Who.out{} L.Who.two{}:
      {==}
    case L.Who.out{} L.Who.out{}:
      e(s)

# what one reads of the side v
def read(l: L.Link, +w: L.Who, v: L.Who, -A: Data, -q: L.Side -> A, e: @+s: L.Side -> {q(bare(s)) == q(s) : A}) -> {q(L.Link.side(hide(l, w), v)) == q(L.Link.side(l, v)) : A}:
  match l v:
    case L.Link{_, _, _, _, _, _, +one, _, _, _, _, _, _, _} L.Who.one{}:
      hide.read(L.Who.one{}, w, one, A, q, e)
    case L.Link{_, _, _, _, _, _, _, +two, _, _, _, _, _, _} L.Who.two{}:
      hide.read(L.Who.two{}, w, two, A, q, e)
    case L.Link{_, _, _, _, _, _, _, _, +out, _, _, _, _, _} L.Who.out{}:
      hide.read(L.Who.out{}, w, out, A, q, e)

# a change of the side v
def turn(l: L.Link, +w: L.Who, v: L.Who, -p: L.Side -> L.Side, e: @+s: L.Side -> {p(bare(s)) == bare(p(s)) : L.Side}) -> C(l, w, z => L.Link.set(z, v, p(L.Link.side(z, v)))):
  match l v:
    case L.Link{main, cap, slots, names, shapes, calls, +one, two, out, places, ask, asked, loose, gone} L.Who.one{}:
      Equal.cong(L.Side, L.Link, z => L.Link{main, cap, slots, names, shapes, calls, z, side.hide(L.Who.two{}, w, two), side.hide(L.Who.out{}, w, out), places, ask, asked, loose, gone}, p(side.hide(L.Who.one{}, w, one)), side.hide(L.Who.one{}, w, p(one)), hide.of(L.Who.one{}, w, one, p, e))
    case L.Link{main, cap, slots, names, shapes, calls, one, +two, out, places, ask, asked, loose, gone} L.Who.two{}:
      Equal.cong(L.Side, L.Link, z => L.Link{main, cap, slots, names, shapes, calls, side.hide(L.Who.one{}, w, one), z, side.hide(L.Who.out{}, w, out), places, ask, asked, loose, gone}, p(side.hide(L.Who.two{}, w, two)), side.hide(L.Who.two{}, w, p(two)), hide.of(L.Who.two{}, w, two, p, e))
    case L.Link{main, cap, slots, names, shapes, calls, one, two, +out, places, ask, asked, loose, gone} L.Who.out{}:
      Equal.cong(L.Side, L.Link, z => L.Link{main, cap, slots, names, shapes, calls, side.hide(L.Who.one{}, w, one), side.hide(L.Who.two{}, w, two), z, places, ask, asked, loose, gone}, p(side.hide(L.Who.out{}, w, out)), side.hide(L.Who.out{}, w, p(out)), hide.of(L.Who.out{}, w, out, p, e))

def b.near(s: L.Side, -c: U32) -> {L.Side.with_near(bare(s), Tr.Tree.del(~Unit, L.Side.near(bare(s)), c)) == bare(L.Side.with_near(s, Tr.Tree.del(~Unit, L.Side.near(s), c))) : L.Side}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def b.nears(s: L.Side, -c: U32) -> {L.Side.with_near(bare(s), L.Marks.add(L.Side.near(bare(s)), c)) == bare(L.Side.with_near(s, L.Marks.add(L.Side.near(s), c))) : L.Side}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def b.unopen(s: L.Side, -t: U32) -> {L.Side.with_open(bare(s), Tr.Tree.del(~U32, L.Side.open(bare(s)), t)) == bare(L.Side.with_open(s, Tr.Tree.del(~U32, L.Side.open(s), t))) : L.Side}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def b.open(s: L.Side, -t: U32, -c: U32) -> {L.Side.with_open(bare(s), Tr.Tree.add(~U32, L.Side.open(bare(s)), t, c)) == bare(L.Side.with_open(s, Tr.Tree.add(~U32, L.Side.open(s), t, c))) : L.Side}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def b.work(s: L.Side, -c: U32) -> {L.Side.add_work(bare(s), c) == bare(L.Side.add_work(s, c)) : L.Side}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def b.unwork.if(b: Bool, s: L.Side, -c: U32) -> {L.Side.del_work.if(b, bare(s), c) == bare(L.Side.del_work.if(b, s, c)) : L.Side}:
  match b s:
    case True{} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case False{} _:
      {==}

def b.unwork(s: L.Side, +c: U32) -> {L.Side.del_work(bare(s), c) == bare(L.Side.del_work(s, c)) : L.Side}:
  match s:
    case L.Side{+a, +b, +c1, +d, +e, +f, +g, +h, +i, +j, +k, +m, +n, +o}:
      b.unwork.if(L.Dict.has(~Unit, d, c), L.Side{a, b, c1, d, e, f, g, h, i, j, k, m, n, o}, c)

def b.key(s: L.Side, -k: U32, -n: U32) -> {L.Side.key(bare(s), k, n) == bare(L.Side.key(s, k, n)) : L.Side}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def b.unkey(s: L.Side, -k: U32) -> {L.Side.unkey(bare(s), k) == bare(L.Side.unkey(s, k)) : L.Side}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def b.push(s: L.Side, -b: Bool, -x: L.What, -c: U32) -> {L.Side.push(bare(s), b, x, c) == bare(L.Side.push(s, b, x, c)) : L.Side}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def b.dead(s: L.Side) -> {L.Side.is_dead(bare(s)) == L.Side.is_dead(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def b.awaits(s: L.Side) -> {L.Side.awaits(bare(s)) == L.Side.awaits(s) : L.Marks()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def b.keys(s: L.Side) -> {L.Side.keys(bare(s)) == L.Side.keys(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def b.opens(s: L.Side) -> {L.Side.open(bare(s)) == L.Side.open(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# What one reads of the link
# --------------------------

def call.is(l: L.Link, -w: L.Who, -c: U32) -> {L.Link.call(hide(l, w), c) == L.Link.call(l, c) : L.Call}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def calls.is(l: L.Link, -w: L.Who) -> {L.Link.calls(hide(l, w)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def shapes.is(l: L.Link, -w: L.Who) -> {L.Link.shapes(hide(l, w)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def names.is(l: L.Link, -w: L.Who) -> {L.Link.names(hide(l, w)) == L.Link.names(l) : L.Supply}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def dead.is(+l: L.Link, +w: L.Who, +v: L.Who) -> {L.Side.is_dead(L.Link.side(hide(l, w), v)) == L.Side.is_dead(L.Link.side(l, v)) : Bool}:
  read(l, w, v, Bool, s => L.Side.is_dead(s), +s => b.dead(s))

def keys.is(+l: L.Link, +w: L.Who, +v: L.Who) -> {L.Side.keys(L.Link.side(hide(l, w), v)) == L.Side.keys(L.Link.side(l, v)) : L.Dict(U32)}:
  read(l, w, v, L.Dict(U32), s => L.Side.keys(s), +s => b.keys(s))

def open.is(+l: L.Link, +w: L.Who, +v: L.Who) -> {L.Side.open(L.Link.side(hide(l, w), v)) == L.Side.open(L.Link.side(l, v)) : L.Dict(U32)}:
  read(l, w, v, L.Dict(U32), s => L.Side.open(s), +s => b.opens(s))

def awaits.is(+l: L.Link, +w: L.Who, +v: L.Who) -> {L.Side.awaits(L.Link.side(hide(l, w), v)) == L.Side.awaits(L.Link.side(l, v)) : L.Marks()}:
  read(l, w, v, L.Marks(), s => L.Side.awaits(s), +s => b.awaits(s))

def node.is(+l: L.Link, +w: L.Who, +v: L.Who, +at: U32) -> {L.Link.node(hide(l, w), v, at) == L.Link.node(l, v, at) : U32}:
  Equal.cong(L.Dict(U32), U32, z => Maybe.default(&2, U32, Tr.Tree.get(~U32, z, at), 0), L.Side.keys(L.Link.side(hide(l, w), v)), L.Side.keys(L.Link.side(l, v)), keys.is(l, w, v))

def ticket.is(+l: L.Link, +w: L.Who, +v: L.Who, +t: U32) -> {L.Link.by_ticket(hide(l, w), v, t) == L.Link.by_ticket(l, v, t) : Maybe<&2, U32>}:
  Equal.cong(L.Dict(U32), Maybe<&2, U32>, z => Tr.Tree.get(~U32, z, t), L.Side.open(L.Link.side(hide(l, w), v)), L.Side.open(L.Link.side(l, v)), open.is(l, w, v))

def can.is(l: L.Link, +w: L.Who, v: L.Who, +c: U32) -> {L.Link.can(hide(l, w), v, c) == L.Link.can(l, v, c) : Bool}:
  match l v:
    case L.Link{+main, _, +slots, _, _, _, +one, _, _, _, _, _, _, _} L.Who.one{}:
      Equal.cong(Bool, Bool, z => (Bool.not(main) && Bool.not(z)) && U32.is_lt(c, slots), L.Side.is_dead(side.hide(L.Who.one{}, w, one)), L.Side.is_dead(one), hide.read(L.Who.one{}, w, one, Bool, s => L.Side.is_dead(s), +s => b.dead(s)))
    case L.Link{_, _, +slots, _, _, _, _, +two, _, _, _, _, _, _} L.Who.two{}:
      Equal.cong(Bool, Bool, z => Bool.not(z) && U32.is_lt(c, slots), L.Side.is_dead(side.hide(L.Who.two{}, w, two)), L.Side.is_dead(two), hide.read(L.Who.two{}, w, two, Bool, s => L.Side.is_dead(s), +s => b.dead(s)))
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

# The end of calls
# ----------------

def put(l: L.Link, -w: L.Who, -c: U32, -y: L.Call) -> C(l, w, z => L.Link.put(z, c, y)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def edit.if(b: Bool, +l: L.Link, +w: L.Who, -c: U32, -y: L.Call) -> C(l, w, z => L.Link.edit.if(b, z, c, y)):
  match b:
    case True{}:
      put(l, w, c, y)
    case False{}:
      {==}

def edit(+l: L.Link, +w: L.Who, +c: U32, -f: L.Call -> L.Call) -> C(l, w, z => L.Link.edit(z, c, f)):
  %Equal.sym(L.Dict(L.Call), L.Link.calls(hide(l, w)), L.Link.calls(l), calls.is(l, w)) : {L.Link.edit.if(L.Dict.has(~L.Call, _, c), hide(l, w), c, f(Maybe.default(&2, L.Call, Tr.Tree.get(~L.Call, _, c), L.Call.none()))) == hide(L.Link.edit(l, c, f), w) : L.Link}
  edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, w, c, f(L.Link.call(l, c)))

def push.if(b: Bool, +l: L.Link, +w: L.Who, +v: L.Who, +fs: Bool, +x: L.What, +c: U32) -> C(l, w, z => L.Link.push.if(b, z, v, L.Side.push(L.Link.side(z, v), fs, x, c))):
  match b:
    case True{}:
      {==}
    case False{}:
      turn(l, w, v, s => L.Side.push(s, fs, x, c), +s => b.push(s, fs, x, c))

def push(+l: L.Link, +w: L.Who, +v: L.Who, +fs: Bool, +x: L.What, +c: U32) -> C(l, w, z => L.Link.push(z, v, fs, x, c)):
  %Equal.sym(Bool, L.Side.is_dead(L.Link.side(hide(l, w), v)), L.Side.is_dead(L.Link.side(l, v)), dead.is(l, w, v)) : {L.Link.push.if(_, hide(l, w), v, L.Side.push(L.Link.side(hide(l, w), v), fs, x, c)) == hide(L.Link.push(l, v, fs, x, c), w) : L.Link}
  push.if(L.Side.is_dead(L.Link.side(l, v)), l, w, v, fs, x, c)

# an answer comes first when v waits for it
def answered(+l: L.Link, +w: L.Who, +v: L.Who, +c: U32) -> C(l, w, z => L.Link.push(z, v, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(z, v)), c), L.What.answer{}, c)):
  %Equal.sym(L.Marks(), L.Side.awaits(L.Link.side(hide(l, w), v)), L.Side.awaits(L.Link.side(l, v)), awaits.is(l, w, v)) : {L.Link.push(hide(l, w), v, L.Dict.has(~Unit, _, c), L.What.answer{}, c) == hide(L.Link.push(l, v, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(l, v)), c), L.What.answer{}, c), w) : L.Link}
  push(l, w, v, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(l, v)), c), L.What.answer{}, c)

def far(+l: L.Link, +w: L.Who, +v: L.Who, +c: U32) -> C(l, w, z => L.Link.far(z, v, c)):
  turn(l, w, v, s => L.Side.with_near(s, Tr.Tree.del(~Unit, L.Side.near(s), c)), +s => b.near(s, c))

def use.of(m: Maybe<&2, L.Shape>, l: L.Link, -w: L.Who, -n: U32) -> C(l, w, z => L.Link.use.of(m, z, n)):
  match m l:
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _:
      {==}

def use(+l: L.Link, +w: L.Who, +n: U32) -> C(l, w, z => L.Link.use(z, n)):
  %Equal.sym(L.Dict(L.Shape), L.Link.shapes(hide(l, w)), L.Link.shapes(l), shapes.is(l, w)) : {L.Link.use.of(Tr.Tree.get(~L.Shape, _, n), hide(l, w), n) == hide(L.Link.use(l, n), w) : L.Link}
  use.of(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, w, n)

def use_all(ns: L.Us(), +l: L.Link, +w: L.Who) -> C(l, w, z => L.Link.use_all(ns, z)):
  match ns:
    case Nil{}:
      {==}
    case Con{+n, +rest}:
      then(l, w, z => L.Link.use(z, n), z => L.Link.use_all(rest, z), use(l, w, n), use_all(rest, L.Link.use(l, n), w))

def answer.use(a: L.Answer, +l: L.Link, +w: L.Who) -> C(l, w, z => L.Answer.use(a, z)):
  match a:
    case L.Answer.value{+n}:
      use(l, w, n)
    case L.Answer.none{}:
      {==}
    case L.Answer.local{}:
      {==}

def answer.if(b: Bool, +l: L.Link, +w: L.Who, +c: U32, +x: L.Call, +a: L.Answer) -> C(l, w, z => L.Link.answer.if(b, z, c, x, a)):
  match b:
    case False{}:
      {==}
    case True{}:
      +y = {L.Call.with_answer(x, a) : L.Call}
      +v = {L.Call.from(x) : L.Who}
      +p = {L.Link.put(l, c, y) : L.Link}
      +q = {L.Answer.use(a, p) : L.Link}
      then(l, w, z => L.Link.far(L.Answer.use(a, L.Link.put(z, c, y)), v, c), z => L.Link.push(z, v, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(z, v)), c), L.What.answer{}, c),
        then(l, w, z => L.Answer.use(a, L.Link.put(z, c, y)), z => L.Link.far(z, v, c), then(l, w, z => L.Link.put(z, c, y), z => L.Answer.use(a, z), put(l, w, c, y), answer.use(a, p, w)), far(q, w, v, c)),
        answered(L.Link.far(q, v, c), w, v, c))

def answer(+l: L.Link, +w: L.Who, +c: U32, +a: L.Answer) -> C(l, w, z => L.Link.answer(z, c, a)):
  %Equal.sym(L.Call, L.Link.call(hide(l, w), c), L.Link.call(l, c), call.is(l, w, c)) : {L.Link.answer.if(L.Call.is_open(_) && L.Answer.is_none(L.Call.answer(_)), hide(l, w), c, _, a) == hide(L.Link.answer(l, c, a), w) : L.Link}
  answer.if(L.Call.is_open(L.Link.call(l, c)) && L.Answer.is_none(L.Call.answer(L.Link.call(l, c))), l, w, c, L.Link.call(l, c), a)

def del_work(+l: L.Link, +w: L.Who, +v: L.Who, +c: U32) -> C(l, w, z => L.Link.del_work(z, v, c)):
  turn(l, w, v, s => L.Side.del_work(s, c), +s => b.unwork(s, c))

def Stop.hide(s: L.Stop, +w: L.Who) -> L.Stop:
  match s:
    case L.Stop{l, more}:
      L.Stop{hide(l, w), more}

def stop.of(-m: L.Link, -n: L.Link, -more: L.Us(), e: {m == n : L.Link}) -> {L.Stop{m, more} == L.Stop{n, more} : L.Stop}:
  Equal.cong(L.Link, L.Stop, z => L.Stop{z, more}, m, n, e)

def stop.by(r: L.Runs, +l: L.Link, +w: L.Who, +c: U32, +x: L.Call) -> {L.Runs.stop_by(r, hide(l, w), c, x) == Stop.hide(L.Runs.stop_by(r, l, c, x), w) : L.Stop}:
  match r:
    case L.Runs.new{+v}:
      +y = {L.Call.with_runs(x, L.Runs.none{}) : L.Call}
      stop.of(L.Link.del_work(L.Link.put(hide(l, w), c, y), v, c), hide(L.Link.del_work(L.Link.put(l, c, y), v, c), w), Nil{}, then(l, w, z => L.Link.put(z, c, y), z => L.Link.del_work(z, v, c), put(l, w, c, y), del_work(L.Link.put(l, c, y), w, v, c)))
    case L.Runs.at{+v}:
      +y = {L.Call.with_runs(x, L.Runs.stop{v}) : L.Call}
      stop.of(L.Link.push(L.Link.put(hide(l, w), c, y), v, False{}, L.What.cancel{}, c), hide(L.Link.push(L.Link.put(l, c, y), v, False{}, L.What.cancel{}, c), w), Tr.Tree.keys(~Unit, L.Call.parts(x)),
        then(l, w, z => L.Link.put(z, c, y), z => L.Link.push(z, v, False{}, L.What.cancel{}, c), put(l, w, c, y), push(L.Link.put(l, c, y), w, v, False{}, L.What.cancel{}, c)))
    case L.Runs.none{}:
      {==}
    case L.Runs.stop{_}:
      {==}

def stop(+l: L.Link, +w: L.Who, +c: U32) -> {L.Link.stop(hide(l, w), c) == Stop.hide(L.Link.stop(l, c), w) : L.Stop}:
  %Equal.sym(L.Call, L.Link.call(hide(l, w), c), L.Link.call(l, c), call.is(l, w, c)) : {L.Runs.stop_by(L.Call.runs(_), hide(l, w), c, _) == Stop.hide(L.Link.stop(l, c), w) : L.Stop}
  stop.by(L.Call.runs(L.Link.call(l, c)), l, w, c, L.Link.call(l, c))

def stops.then(s: L.Stop, +w: L.Who, +rest: L.Us(), -next: L.Us() -> L.Link -> L.Link, ih: @more: L.Us() -> @+k: L.Link -> C(k, w, z => next(more)(z))) -> {L.Stop.then(Stop.hide(s, w), rest, next) == hide(L.Stop.then(s, rest, next), w) : L.Link}:
  match s:
    case L.Stop{+m, +more}:
      ih(List.append(&2, U32, more, rest))(m)

def stops(n: Nat, cs: L.Us(), +l: L.Link, +w: L.Who) -> C(l, w, z => L.Link.stops(n, cs, z)):
  match n cs:
    case 0n _:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+(+m) Con{+c, +rest}:
      +a = {L.Link.answer(l, c, L.Answer.local{}) : L.Link}
      Equal.trans(L.Link, L.Stop.then(L.Link.stop(L.Link.answer(hide(l, w), c, L.Answer.local{}), c), rest, more => k => L.Link.stops(m, more, k)), L.Stop.then(Stop.hide(L.Link.stop(a, c), w), rest, more => k => L.Link.stops(m, more, k)), hide(L.Stop.then(L.Link.stop(a, c), rest, more => k => L.Link.stops(m, more, k)), w),
        Equal.cong(L.Stop, L.Link, z => L.Stop.then(z, rest, more => k => L.Link.stops(m, more, k)), L.Link.stop(L.Link.answer(hide(l, w), c, L.Answer.local{}), c), Stop.hide(L.Link.stop(a, c), w),
          Equal.trans(L.Stop, L.Link.stop(L.Link.answer(hide(l, w), c, L.Answer.local{}), c), L.Link.stop(hide(a, w), c), Stop.hide(L.Link.stop(a, c), w), Equal.cong(L.Link, L.Stop, z => L.Link.stop(z, c), L.Link.answer(hide(l, w), c, L.Answer.local{}), hide(a, w), answer(l, w, c, L.Answer.local{})), stop(a, w, c))),
        stops.then(L.Link.stop(a, c), w, rest, more => k => L.Link.stops(m, more, k), more => +k => stops(m, more, k, w)))

def stop_all(+l: L.Link, +w: L.Who, +cs: L.Us()) -> C(l, w, z => L.Link.stop_all(z, cs)):
  %Equal.sym(L.Supply, L.Link.names(hide(l, w)), L.Link.names(l), names.is(l, w)) : {L.Link.stops(1n+U32.to_nat(L.Supply.top(_)), cs, hide(l, w)) == hide(L.Link.stop_all(l, cs), w) : L.Link}
  stops(1n+U32.to_nat(L.Supply.top(L.Link.names(l))), cs, l, w)

def lose(l: L.Link, -w: L.Who, -n: U32) -> C(l, w, z => L.Link.lose(z, n)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def answer.lose(a: L.Answer, +l: L.Link, +w: L.Who) -> C(l, w, z => L.Answer.lose(a, z)):
  match a:
    case L.Answer.value{+n}:
      lose(l, w, n)
    case L.Answer.none{}:
      {==}
    case L.Answer.local{}:
      {==}

def lose_maybe(m: Maybe<&2, U32>, +l: L.Link, +w: L.Who) -> C(l, w, z => L.Link.lose_maybe(z, m)):
  match m:
    case Some{+n}:
      lose(l, w, n)
    case None{}:
      {==}

def tidied(l: L.Link, -w: L.Who, -c: U32) -> C(l, w, z => Ca.tidied(z, c)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def tidy.if(b: Bool, +l: L.Link, +w: L.Who, +c: U32, +x: L.Call) -> C(l, w, z => L.Link.tidy.if(b, z, c, x)):
  match b:
    case False{}:
      {==}
    case True{}:
      %Ca.tidied.is(hide(l, w), c, x) : {_ == hide(L.Link.tidy.if(True{}, l, c, x), w) : L.Link}
      %Ca.tidied.is(l, c, x) : {L.Answer.lose(L.Call.answer(x), L.Link.lose(Ca.tidied(hide(l, w), c), L.Call.node(x))) == hide(_, w) : L.Link}
      then(l, w, z => L.Link.lose(Ca.tidied(z, c), L.Call.node(x)), z => L.Answer.lose(L.Call.answer(x), z), then(l, w, z => Ca.tidied(z, c), z => L.Link.lose(z, L.Call.node(x)), tidied(l, w, c), lose(Ca.tidied(l, c), w, L.Call.node(x))),
        answer.lose(L.Call.answer(x), L.Link.lose(Ca.tidied(l, c), L.Call.node(x)), w))

def tidy(+l: L.Link, +w: L.Who, +c: U32) -> C(l, w, z => L.Link.tidy(z, c)):
  %Equal.sym(L.Dict(L.Call), L.Link.calls(hide(l, w)), L.Link.calls(l), calls.is(l, w)) :
    {L.Link.tidy.if(L.Dict.has(~L.Call, _, c) && Bool.not(L.Call.is_open(Maybe.default(&2, L.Call, Tr.Tree.get(~L.Call, _, c), L.Call.none()))) && L.Runs.is_none(L.Call.runs(Maybe.default(&2, L.Call, Tr.Tree.get(~L.Call, _, c), L.Call.none()))), hide(l, w), c, Maybe.default(&2, L.Call, Tr.Tree.get(~L.Call, _, c), L.Call.none())) == hide(L.Link.tidy(l, c), w) : L.Link}
  tidy.if(L.Dict.has(~L.Call, L.Link.calls(l), c) && Bool.not(L.Call.is_open(L.Link.call(l, c))) && L.Runs.is_none(L.Call.runs(L.Link.call(l, c))), l, w, c, L.Link.call(l, c))

def back(+l: L.Link, +w: L.Who, v: L.Who, root: Maybe<&2, U32>, +c: U32) -> C(l, w, z => L.Link.back(z, v, root, c)):
  match v root:
    case L.Who.out{} Some{+r}:
      edit(l, w, r, (+x) => L.Call.with_away(x, Tr.Tree.del(~Unit, L.Call.away(x), c)))
    case L.Who.out{} None{}:
      {==}
    case L.Who.one{} _:
      {==}
    case L.Who.two{} _:
      {==}

def unrun(+l: L.Link, +w: L.Who, +c: U32, +y: L.Call, +v: L.Who, +root: Maybe<&2, U32>) -> C(l, w, z => L.Link.back(L.Link.del_work(L.Link.put(z, c, y), v, c), v, root, c)):
  then(l, w, z => L.Link.del_work(L.Link.put(z, c, y), v, c), z => L.Link.back(z, v, root, c), then(l, w, z => L.Link.put(z, c, y), z => L.Link.del_work(z, v, c), put(l, w, c, y), del_work(L.Link.put(l, c, y), w, v, c)), back(L.Link.del_work(L.Link.put(l, c, y), v, c), w, v, root, c))

def free.by(r: L.Runs, +l: L.Link, +w: L.Who, +c: U32, +x: L.Call) -> C(l, w, z => L.Runs.free(r, z, c, x)):
  match r:
    case L.Runs.none{}:
      {==}
    case L.Runs.new{+v}:
      unrun(l, w, c, L.Call.with_runs(x, L.Runs.none{}), v, L.Call.root(x))
    case L.Runs.at{+v}:
      unrun(l, w, c, L.Call.with_runs(x, L.Runs.none{}), v, L.Call.root(x))
    case L.Runs.stop{+v}:
      unrun(l, w, c, L.Call.with_runs(x, L.Runs.none{}), v, L.Call.root(x))

def free(+l: L.Link, +w: L.Who, +c: U32) -> C(l, w, z => L.Link.free(z, c)):
  %Equal.sym(L.Call, L.Link.call(hide(l, w), c), L.Link.call(l, c), call.is(l, w, c)) : {L.Runs.free(L.Call.runs(_), hide(l, w), c, _) == hide(L.Link.free(l, c), w) : L.Link}
  free.by(L.Call.runs(L.Link.call(l, c)), l, w, c, L.Link.call(l, c))

def free_all(cs: L.Us(), +l: L.Link, +w: L.Who) -> C(l, w, z => L.Link.free_all(cs, z)):
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      then(l, w, z => L.Link.tidy(L.Link.free(z, c), c), z => L.Link.free_all(rest, z), then(l, w, z => L.Link.free(z, c), z => L.Link.tidy(z, c), free(l, w, c), tidy(L.Link.free(l, c), w, c)), free_all(rest, L.Link.tidy(L.Link.free(l, c), c), w))

def unopen(+l: L.Link, +w: L.Who, +v: L.Who, +t: U32) -> C(l, w, z => L.Link.unopen(z, v, t)):
  turn(l, w, v, s => L.Side.with_open(s, Tr.Tree.del(~U32, L.Side.open(s), t)), +s => b.unopen(s, t))

def unpart(m: Maybe<&2, U32>, +l: L.Link, +w: L.Who, +c: U32) -> C(l, w, z => L.Link.unpart(z, m, c)):
  match m:
    case Some{+k}:
      edit(l, w, k, (+x) => L.Call.with_parts(x, Tr.Tree.del(~Unit, L.Call.parts(x), c)))
    case None{}:
      {==}

def close.if(b: Bool, +l: L.Link, +w: L.Who, +c: U32, +x: L.Call) -> C(l, w, z => L.Link.close.if(b, z, c, x)):
  match b:
    case False{}:
      {==}
    case True{}:
      +ks = {Tr.Tree.keys(~Unit, L.Call.away(x)) : L.Us()}
      +y = {L.Call.closed(x) : L.Call}
      +v = {L.Call.from(x) : L.Who}
      +t = {L.Call.t(x) : U32}
      +u = {L.Call.under(x) : Maybe<&2, U32>}
      +m1 = {L.Link.free_all(ks, l) : L.Link}
      +m2 = {L.Link.put(m1, c, y) : L.Link}
      +m3 = {L.Link.far(m2, v, c) : L.Link}
      +m4 = {L.Link.unopen(m3, v, t) : L.Link}
      +m5 = {L.Link.unpart(m4, u, c) : L.Link}
      then(l, w, z => L.Link.stop_all(L.Link.unpart(L.Link.unopen(L.Link.far(L.Link.put(L.Link.free_all(ks, z), c, y), v, c), v, t), u, c), [c]), z => L.Link.tidy(z, c),
        then(l, w, z => L.Link.unpart(L.Link.unopen(L.Link.far(L.Link.put(L.Link.free_all(ks, z), c, y), v, c), v, t), u, c), z => L.Link.stop_all(z, [c]),
          then(l, w, z => L.Link.unopen(L.Link.far(L.Link.put(L.Link.free_all(ks, z), c, y), v, c), v, t), z => L.Link.unpart(z, u, c),
            then(l, w, z => L.Link.far(L.Link.put(L.Link.free_all(ks, z), c, y), v, c), z => L.Link.unopen(z, v, t),
              then(l, w, z => L.Link.put(L.Link.free_all(ks, z), c, y), z => L.Link.far(z, v, c),
                then(l, w, z => L.Link.free_all(ks, z), z => L.Link.put(z, c, y), free_all(ks, l, w), put(m1, w, c, y)),
                far(m2, w, v, c)),
              unopen(m3, w, v, t)),
            unpart(u, m4, w, c)),
          stop_all(m5, w, [c])),
        tidy(L.Link.stop_all(m5, [c]), w, c))

def close(+l: L.Link, +w: L.Who, +c: U32) -> C(l, w, z => L.Link.close(z, c)):
  %Equal.sym(L.Call, L.Link.call(hide(l, w), c), L.Link.call(l, c), call.is(l, w, c)) : {L.Link.close.if(L.Call.is_open(_), hide(l, w), c, _) == hide(L.Link.close(l, c), w) : L.Link}
  close.if(L.Call.is_open(L.Link.call(l, c)), l, w, c, L.Link.call(l, c))

def close_all(cs: L.Us(), +l: L.Link, +w: L.Who) -> C(l, w, z => L.Link.close_all(cs, z)):
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      then(l, w, z => L.Link.close(z, c), z => L.Link.close_all(rest, z), close(l, w, c), close_all(rest, L.Link.close(l, c), w))

def over(+l: L.Link, +w: L.Who, +c: U32) -> C(l, w, z => L.Link.over(z, c)):
  +ks = {Tr.Tree.keys(~Unit, L.Call.parts(L.Link.call(l, c))) : L.Us()}
  +m = {L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})) : L.Link}
  %Equal.sym(L.Call, L.Link.call(hide(l, w), c), L.Link.call(l, c), call.is(l, w, c)) : {L.Link.free(L.Link.close_all(Tr.Tree.keys(~Unit, L.Call.parts(_)), L.Link.edit(hide(l, w), c, y => L.Call.with_parts(y, Tr.Tree.none{}))), c) == hide(L.Link.over(l, c), w) : L.Link}
  then(l, w, z => L.Link.close_all(ks, L.Link.edit(z, c, y => L.Call.with_parts(y, Tr.Tree.none{}))), z => L.Link.free(z, c),
    then(l, w, z => L.Link.edit(z, c, y => L.Call.with_parts(y, Tr.Tree.none{})), z => L.Link.close_all(ks, z), edit(l, w, c, y => L.Call.with_parts(y, Tr.Tree.none{})), close_all(ks, m, w)), free(L.Link.close_all(ks, m), w, c))

def ended(+l: L.Link, +w: L.Who, +c: U32, +a: L.Answer) -> C(l, w, z => L.Link.ended(z, c, a)):
  then(l, w, z => L.Link.answer(L.Link.over(z, c), c, a), z => L.Link.tidy(z, c), then(l, w, z => L.Link.over(z, c), z => L.Link.answer(z, c, a), over(l, w, c), answer(L.Link.over(l, c), w, c, a)), tidy(L.Link.answer(L.Link.over(l, c), c, a), w, c))

def drop(m: Maybe<&2, U32>, +l: L.Link, +w: L.Who) -> C(l, w, z => L.Link.drop(z, m)):
  match m:
    case Some{+c}:
      close(l, w, c)
    case None{}:
      {==}

# A new call
# ----------

def nears(b: Bool, +l: L.Link, +w: L.Who, +v: L.Who, +c: U32) -> C(l, w, z => L.Link.nears(b, z, v, c)):
  match b:
    case True{}:
      turn(l, w, v, s => L.Side.with_near(s, L.Marks.add(L.Side.near(s), c)), +s => b.nears(s, c))
    case False{}:
      {==}

def send(b: Bool, +l: L.Link, +w: L.Who, +c: U32, +v: L.Who, -other: L.Link -> L.Link, h: C(l, w, other)) -> C(l, w, z => L.Link.send(b, z, c, v, other)):
  match b:
    case False{}:
      h
    case True{}:
      +m = {L.Link.edit(l, c, x => L.Call.with_runs(x, L.Runs.new{v})) : L.Link}
      then(l, w, z => (k => L.Link.set(k, v, L.Side.add_work(L.Link.side(k, v), c)))(L.Link.edit(z, c, x => L.Call.with_runs(x, L.Runs.new{v}))), z => L.Link.push(z, v, False{}, L.What.submit{}, c),
        then(l, w, z => L.Link.edit(z, c, x => L.Call.with_runs(x, L.Runs.new{v})), z => L.Link.set(z, v, L.Side.add_work(L.Link.side(z, v), c)), edit(l, w, c, x => L.Call.with_runs(x, L.Runs.new{v})), turn(m, w, v, s => L.Side.add_work(s, c), +s => b.work(s, c))),
        push(L.Link.set(m, v, L.Side.add_work(L.Link.side(m, v), c)), w, v, False{}, L.What.submit{}, c))

def no(+l: L.Link, +w: L.Who, +c: U32) -> C(l, w, z => L.Link.no(z, c)):
  answer(l, w, c, L.Answer.local{})

def offered(+m: L.Link, +w: L.Who, +c: U32, +v: L.Who, +u: L.Who) -> C(m, w, z => L.Link.send(Bool.not(L.Who.is_same(v, u)) && (L.Who.is_same(u, L.Who.out{}) || L.Link.can(z, u, c)), L.Link.nears(L.Link.can(z, u, c), z, v, c), c, u, k => L.Link.no(k, c))):
  +b = {L.Link.can(m, u, c) : Bool}
  +a = {Bool.not(L.Who.is_same(v, u)) && (L.Who.is_same(u, L.Who.out{}) || b) : Bool}
  %Equal.sym(Bool, L.Link.can(hide(m, w), u, c), b, can.is(m, w, u, c)) :
    {L.Link.send(Bool.not(L.Who.is_same(v, u)) && (L.Who.is_same(u, L.Who.out{}) || _), L.Link.nears(_, hide(m, w), v, c), c, u, k => L.Link.no(k, c)) == hide(L.Link.send(a, L.Link.nears(b, m, v, c), c, u, k => L.Link.no(k, c)), w) : L.Link}
  then(m, w, z => L.Link.nears(b, z, v, c), z => L.Link.send(a, z, c, u, k => L.Link.no(k, c)), nears(b, m, w, v, c), send(a, L.Link.nears(b, m, v, c), w, c, u, k => L.Link.no(k, c), no(L.Link.nears(b, m, v, c), w, c)))

def offer.at(l: L.Link, +w: L.Who, +c: U32, +v: L.Who) -> C(l, w, z => L.Link.offer(True{}, z, c, v)):
  match l:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, Con{+u, +places}, +ask, +asked, +loose, +gone}:
      offered(L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, gone}, w, c, v, u)
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, Nil{}, +ask, +asked, +loose, +gone}:
      no(L.Link{main, cap, slots, names, shapes, calls, one, two, out, Nil{}, ask, asked, loose, gone}, w, c)

def offer(b: Bool, +l: L.Link, +w: L.Who, +c: U32, +v: L.Who) -> C(l, w, z => L.Link.offer(b, z, c, v)):
  match b:
    case False{}:
      no(l, w, c)
    case True{}:
      offer.at(l, w, c, v)

def part(m: Maybe<&2, U32>, +l: L.Link, +w: L.Who, +c: U32) -> C(l, w, z => L.Link.part(z, m, c)):
  match m:
    case Some{+k}:
      edit(l, w, k, (+x) => L.Call.with_parts(x, L.Marks.add(L.Call.parts(x), c)))
    case None{}:
      {==}

def open(+l: L.Link, +w: L.Who, +v: L.Who, +t: U32, +c: U32) -> C(l, w, z => L.Link.open(z, v, t, c)):
  turn(l, w, v, s => L.Side.with_open(s, Tr.Tree.add(~U32, L.Side.open(s), t, c)), +s => b.open(s, t, c))

def Named.hide(n: L.Named, +w: L.Who) -> L.Named:
  match n:
    case L.Named{l, c}:
      L.Named{hide(l, w), c}

def add(l: L.Link, -w: L.Who, -y: L.Call) -> {L.Link.add(hide(l, w), y) == Named.hide(L.Link.add(l, y), w) : L.Named}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def named.fork(n: L.Named, +w: L.Who, +v: L.Who, +t: U32, +p: Maybe<&2, U32>, +b: Bool) -> {L.Named.fork(Named.hide(n, w), v, t, p, b) == hide(L.Named.fork(n, v, t, p, b), w) : L.Link}:
  match n:
    case L.Named{+l, +c}:
      then(l, w, z => L.Link.part(L.Link.open(z, v, t, c), p, c), z => L.Link.offer(b, z, c, v), then(l, w, z => L.Link.open(z, v, t, c), z => L.Link.part(z, p, c), open(l, w, v, t, c), part(p, L.Link.open(l, v, t, c), w, c)), offer(b, L.Link.part(L.Link.open(l, v, t, c), p, c), w, c, v))

def fork.at(+l: L.Link, +w: L.Who, +n: U32, +y: L.Call, +v: L.Who, +t: U32, +p: Maybe<&2, U32>, +b: Bool) -> C(l, w, z => L.Named.fork(L.Link.add(L.Link.use(z, n), y), v, t, p, b)):
  +a = {L.Link.use(l, n) : L.Link}
  Equal.trans(L.Link, L.Named.fork(L.Link.add(L.Link.use(hide(l, w), n), y), v, t, p, b), L.Named.fork(Named.hide(L.Link.add(a, y), w), v, t, p, b), hide(L.Named.fork(L.Link.add(a, y), v, t, p, b), w),
    Equal.cong(L.Named, L.Link, z => L.Named.fork(z, v, t, p, b), L.Link.add(L.Link.use(hide(l, w), n), y), Named.hide(L.Link.add(a, y), w),
      Equal.trans(L.Named, L.Link.add(L.Link.use(hide(l, w), n), y), L.Link.add(hide(a, w), y), Named.hide(L.Link.add(a, y), w), Equal.cong(L.Link, L.Named, z => L.Link.add(z, y), L.Link.use(hide(l, w), n), hide(a, w), use(l, w, n)), add(a, w, y))),
    named.fork(L.Link.add(a, y), w, v, t, p, b))

def under.root(p: Maybe<&2, U32>, l: L.Link, -w: L.Who) -> {L.Under.root(p, hide(l, w)) == L.Under.root(p, l) : Maybe<&2, U32>}:
  match p l:
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _:
      {==}

def under.ok(p: Maybe<&2, U32>, l: L.Link, -w: L.Who, -v: L.Who) -> {L.Under.is_ok(p, hide(l, w), v) == L.Under.is_ok(p, l, v) : Bool}:
  match p l:
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _:
      {==}

def fork(+l: L.Link, +w: L.Who, +v: L.Who, +p: Maybe<&2, U32>, +t: U32, +at: U32) -> C(l, w, z => L.Link.fork(z, v, p, t, at)):
  +n = {L.Link.node(l, v, at) : U32}
  +r = {L.Under.root(p, l) : Maybe<&2, U32>}
  +b = {L.Under.is_ok(p, l, v) : Bool}
  +h = {hide(l, w) : L.Link}
  %Equal.sym(U32, L.Link.node(h, v, at), n, node.is(l, w, v, at)) : {L.Named.fork(L.Link.add(L.Link.use(h, _), L.Call{_, v, t, p, L.Under.root(p, h), True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), v, t, p, L.Under.is_ok(p, h, v)) == hide(L.Link.fork(l, v, p, t, at), w) : L.Link}
  %Equal.sym(Maybe<&2, U32>, L.Under.root(p, h), r, under.root(p, l, w)) : {L.Named.fork(L.Link.add(L.Link.use(h, n), L.Call{n, v, t, p, _, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), v, t, p, L.Under.is_ok(p, h, v)) == hide(L.Link.fork(l, v, p, t, at), w) : L.Link}
  %Equal.sym(Bool, L.Under.is_ok(p, h, v), b, under.ok(p, l, w, v)) : {L.Named.fork(L.Link.add(L.Link.use(h, n), L.Call{n, v, t, p, r, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), v, t, p, _) == hide(L.Link.fork(l, v, p, t, at), w) : L.Link}
  fork.at(l, w, n, L.Call{n, v, t, p, r, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}, v, t, p, b)

# The words
# ---------

def note(n: Ro.Note, +l: L.Link, +w: L.Who, +v: L.Who) -> C(l, w, z => L.Link.note(n, v, z)):
  match n:
    case Ro.Note.fork{+p, +t, +at}:
      fork(l, w, v, p, t, at)
    case Ro.Note.ready{+c, +at}:
      %Equal.sym(U32, L.Link.node(hide(l, w), v, at), L.Link.node(l, v, at), node.is(l, w, v, at)) : {L.Link.ended(hide(l, w), c, L.Answer.value{_}) == hide(L.Link.ended(l, c, L.Answer.value{L.Link.node(l, v, at)}), w) : L.Link}
      ended(l, w, c, L.Answer.value{L.Link.node(l, v, at)})
    case Ro.Note.none{+c}:
      ended(l, w, c, L.Answer.local{})
    case Ro.Note.drop{+t}:
      %Equal.sym(Maybe<&2, U32>, L.Link.by_ticket(hide(l, w), v, t), L.Link.by_ticket(l, v, t), ticket.is(l, w, v, t)) : {L.Link.drop(hide(l, w), _) == hide(L.Link.drop(l, L.Link.by_ticket(l, v, t)), w) : L.Link}
      drop(L.Link.by_ticket(l, v, t), l, w)

def notes(ns: List<&2, Ro.Note>, +l: L.Link, +w: L.Who, +v: L.Who) -> C(l, w, z => L.Link.notes(ns, v, z)):
  match ns:
    case Nil{}:
      {==}
    case Con{+n, +rest}:
      then(l, w, z => L.Link.note(n, v, z), z => L.Link.notes(rest, v, z), note(n, l, w, v), notes(rest, L.Link.note(n, v, l), w, v))

# the new node, and the key of v for it
def keyed(l: L.Link, +w: L.Who, v: L.Who, +n: U32, +y: L.Shape, +k: U32) -> C(l, w, z => L.Link.set(L.Link.with_shapes(z, Tr.Tree.add(~L.Shape, L.Link.shapes(z), n, y)), v, L.Side.key(L.Link.side(z, v), k, n))):
  match l v:
    case L.Link{main, cap, slots, names, shapes, calls, +one, two, out, places, ask, asked, loose, gone} L.Who.one{}:
      Equal.cong(L.Side, L.Link, z => L.Link{main, cap, slots, names, Tr.Tree.add(~L.Shape, shapes, n, y), calls, z, side.hide(L.Who.two{}, w, two), side.hide(L.Who.out{}, w, out), places, ask, asked, loose, gone}, L.Side.key(side.hide(L.Who.one{}, w, one), k, n), side.hide(L.Who.one{}, w, L.Side.key(one, k, n)), hide.of(L.Who.one{}, w, one, s => L.Side.key(s, k, n), +s => b.key(s, k, n)))
    case L.Link{main, cap, slots, names, shapes, calls, one, +two, out, places, ask, asked, loose, gone} L.Who.two{}:
      Equal.cong(L.Side, L.Link, z => L.Link{main, cap, slots, names, Tr.Tree.add(~L.Shape, shapes, n, y), calls, side.hide(L.Who.one{}, w, one), z, side.hide(L.Who.out{}, w, out), places, ask, asked, loose, gone}, L.Side.key(side.hide(L.Who.two{}, w, two), k, n), side.hide(L.Who.two{}, w, L.Side.key(two, k, n)), hide.of(L.Who.two{}, w, two, s => L.Side.key(s, k, n), +s => b.key(s, k, n)))
    case L.Link{main, cap, slots, names, shapes, calls, one, two, +out, places, ask, asked, loose, gone} L.Who.out{}:
      Equal.cong(L.Side, L.Link, z => L.Link{main, cap, slots, names, Tr.Tree.add(~L.Shape, shapes, n, y), calls, side.hide(L.Who.one{}, w, one), side.hide(L.Who.two{}, w, two), z, places, ask, asked, loose, gone}, L.Side.key(side.hide(L.Who.out{}, w, out), k, n), side.hide(L.Who.out{}, w, L.Side.key(out, k, n)), hide.of(L.Who.out{}, w, out, s => L.Side.key(s, k, n), +s => b.key(s, k, n)))

def block(s: Ro.Slice<L.Body>, +l: L.Link, +w: L.Who, +v: L.Who) -> C(l, w, z => L.Link.block(z, v, s)):
  match s:
    case Ro.Slice{+k, +kids, L.Body{+n, +size}}:
      +h = {hide(l, w) : L.Link}
      +ks = {L.Side.keys(L.Link.side(l, v)) : L.Dict(U32)}
      +ns = {L.Us.map(kids, ks) : L.Us()}
      +y = {L.Shape{ns, size, 0n} : L.Shape}
      +a = {L.Link.set(L.Link.with_shapes(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, y)), v, L.Side.key(L.Link.side(l, v), k, n)) : L.Link}
      +b = {L.Link.use_all(ns, a) : L.Link}
      %Equal.sym(L.Dict(U32), L.Side.keys(L.Link.side(h, v)), ks, keys.is(l, w, v)) :
        {L.Link.lose_maybe(L.Link.use(L.Link.use_all(L.Us.map(kids, _), L.Link.set(L.Link.with_shapes(h, Tr.Tree.add(~L.Shape, L.Link.shapes(h), n, L.Shape{L.Us.map(kids, _), size, 0n})), v, L.Side.key(L.Link.side(h, v), k, n))), n), Tr.Tree.get(~U32, _, k)) == hide(L.Link.block(l, v, Ro.Slice{k, kids, L.Body{n, size}}), w) : L.Link}
      then(l, w, z => L.Link.use(L.Link.use_all(ns, (q => L.Link.set(L.Link.with_shapes(q, Tr.Tree.add(~L.Shape, L.Link.shapes(q), n, y)), v, L.Side.key(L.Link.side(q, v), k, n)))(z)), n), z => L.Link.lose_maybe(z, Tr.Tree.get(~U32, ks, k)),
        then(l, w, z => L.Link.use_all(ns, (q => L.Link.set(L.Link.with_shapes(q, Tr.Tree.add(~L.Shape, L.Link.shapes(q), n, y)), v, L.Side.key(L.Link.side(q, v), k, n)))(z)), z => L.Link.use(z, n),
          then(l, w, q => L.Link.set(L.Link.with_shapes(q, Tr.Tree.add(~L.Shape, L.Link.shapes(q), n, y)), v, L.Side.key(L.Link.side(q, v), k, n)), z => L.Link.use_all(ns, z), keyed(l, w, v, n, y, k), use_all(ns, a, w)), use(b, w, n)),
        lose_maybe(Tr.Tree.get(~U32, ks, k), L.Link.use(b, n), w))

def unkey(+l: L.Link, +w: L.Who, +v: L.Who, +k: U32) -> C(l, w, z => L.Link.unkeys([k], v, z)):
  +h = {hide(l, w) : L.Link}
  +ks = {L.Side.keys(L.Link.side(l, v)) : L.Dict(U32)}
  %Equal.sym(L.Dict(U32), L.Side.keys(L.Link.side(h, v)), ks, keys.is(l, w, v)) : {L.Link.lose_maybe(L.Link.set(h, v, L.Side.unkey(L.Link.side(h, v), k)), Tr.Tree.get(~U32, _, k)) == hide(L.Link.unkeys([k], v, l), w) : L.Link}
  then(l, w, z => L.Link.set(z, v, L.Side.unkey(L.Link.side(z, v), k)), z => L.Link.lose_maybe(z, Tr.Tree.get(~U32, ks, k)), turn(l, w, v, s => L.Side.unkey(s, k), +s => b.unkey(s, k)), lose_maybe(Tr.Tree.get(~U32, ks, k), L.Link.set(l, v, L.Side.unkey(L.Link.side(l, v), k)), w))

def parts(ps: List<&2, L.Part>, +l: L.Link, +w: L.Who, +v: L.Who) -> C(l, w, z => L.Link.parts(ps, v, z)):
  match ps:
    case Nil{}:
      {==}
    case Con{L.Part.block{+s}, +rest}:
      then(l, w, z => L.Link.block(z, v, s), z => L.Link.parts(rest, v, z), block(s, l, w, v), parts(rest, L.Link.block(l, v, s), w, v))
    case Con{L.Part.retire{+k}, +rest}:
      then(l, w, z => L.Link.unkeys([k], v, z), z => L.Link.parts(rest, v, z), unkey(l, w, v, k), parts(rest, L.Link.unkeys([k], v, l), w, v))

# The last word writes the wait
# -----------------------------

def b.rests(s: L.Side, -x: L.Wait, -m: L.Marks(), -f: L.Us()) -> {L.Side.rests(bare(s), x, m, f) == L.Side.rests(s, x, m, f) : L.Side}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rests(l: L.Link, w: L.Who, -x: L.Wait, -m: L.Marks(), -f: L.Us()) -> {L.Link.set(hide(l, w), w, L.Side.rests(L.Link.side(hide(l, w), w), x, m, f)) == L.Link.set(l, w, L.Side.rests(L.Link.side(l, w), x, m, f)) : L.Link}:
  match l w:
    case L.Link{main, cap, slots, names, shapes, calls, +one, two, out, places, ask, asked, loose, gone} L.Who.one{}:
      Equal.cong(L.Side, L.Link, z => L.Link{main, cap, slots, names, shapes, calls, z, two, out, places, ask, asked, loose, gone}, L.Side.rests(bare(one), x, m, f), L.Side.rests(one, x, m, f), b.rests(one, x, m, f))
    case L.Link{main, cap, slots, names, shapes, calls, one, +two, out, places, ask, asked, loose, gone} L.Who.two{}:
      Equal.cong(L.Side, L.Link, z => L.Link{main, cap, slots, names, shapes, calls, one, z, out, places, ask, asked, loose, gone}, L.Side.rests(bare(two), x, m, f), L.Side.rests(two, x, m, f), b.rests(two, x, m, f))
    case L.Link{main, cap, slots, names, shapes, calls, one, two, +out, places, ask, asked, loose, gone} L.Who.out{}:
      Equal.cong(L.Side, L.Link, z => L.Link{main, cap, slots, names, shapes, calls, one, two, z, places, ask, asked, loose, gone}, L.Side.rests(bare(out), x, m, f), L.Side.rests(out, x, m, f), b.rests(out, x, m, f))

def waits.of(ts: L.Us(), +l: L.Link, +w: L.Who, +x: L.Waits) -> {L.Waits.of(ts, hide(l, w), w, x) == L.Waits.of(ts, l, w, x) : L.Waits}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      +h = {hide(l, w) : L.Link}
      +c = {Maybe.default(&2, U32, L.Link.by_ticket(l, w, t), 0) : U32}
      %Equal.sym(Maybe<&2, U32>, L.Link.by_ticket(h, w, t), L.Link.by_ticket(l, w, t), ticket.is(l, w, w, t)) :
        {L.Waits.of(rest, h, w, L.Waits.add(x, Maybe.default(&2, U32, _, 0), Bool.not(L.Answer.is_none(L.Call.answer(L.Link.call(h, Maybe.default(&2, U32, _, 0))))))) == L.Waits.of(Con{t, rest}, l, w, x) : L.Waits}
      %Equal.sym(L.Call, L.Link.call(h, c), L.Link.call(l, c), call.is(l, w, c)) : {L.Waits.of(rest, h, w, L.Waits.add(x, c, Bool.not(L.Answer.is_none(L.Call.answer(_))))) == L.Waits.of(Con{t, rest}, l, w, x) : L.Waits}
      waits.of(rest, l, w, L.Waits.add(x, c, Bool.not(L.Answer.is_none(L.Call.answer(L.Link.call(l, c))))))

def waits(x: L.Waits, +l: L.Link, +w: L.Who) -> {L.Link.set(hide(l, w), w, L.Side.waits(L.Link.side(hide(l, w), w), x)) == L.Link.set(l, w, L.Side.waits(L.Link.side(l, w), x)) : L.Link}:
  match x:
    case L.Waits{+cs, +aw, +fi}:
      rests(l, w, L.Wait.named{cs, cs}, aw, fi)

def last(x: Ro.Last, +l: L.Link, +w: L.Who, +q: Maybe<&2, L.Body>) -> {L.Link.last(x, w, hide(l, w), q) == L.Link.last(x, w, l, q) : L.Link}:
  match x:
    case Ro.Last.go{}:
      rests(l, w, L.Wait.none{}, Tr.Tree.none{}, Nil{})
    case Ro.Last.ask{_}:
      Equal.cong(L.Link, L.Link, z => L.Link.with_ask(z, q), L.Link.set(hide(l, w), w, L.Side.rests(L.Link.side(hide(l, w), w), L.Wait.user{}, Tr.Tree.none{}, Nil{})), L.Link.set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{})), rests(l, w, L.Wait.user{}, Tr.Tree.none{}, Nil{}))
    case Ro.Last.wait{Nil{}}:
      rests(l, w, L.Wait.any{}, Tr.Tree.none{}, Nil{})
    case Ro.Last.wait{Con{+t, +ts}}:
      +x0 = {L.Waits{Nil{}, Tr.Tree.none{}, Nil{}} : L.Waits}
      %Equal.sym(L.Waits, L.Waits.of(Con{t, ts}, hide(l, w), w, x0), L.Waits.of(Con{t, ts}, l, w, x0), waits.of(Con{t, ts}, l, w, x0)) : {L.Link.set(hide(l, w), w, L.Side.waits(L.Link.side(hide(l, w), w), _)) == L.Link.set(l, w, L.Side.waits(L.Link.side(l, w), L.Waits.of(Con{t, ts}, l, w, x0))) : L.Link}
      waits(L.Waits.of(Con{t, ts}, l, w, x0), l, w)

# LAW: the message of w leaves the same link, whatever w waited for before
def told(+l: L.Link, +w: L.Who, +ps: List<&2, L.Part>, +ns: List<&2, Ro.Note>, +x: Ro.Last, +q: Maybe<&2, L.Body>) -> {L.Link.told(hide(l, w), w, ps, ns, x, q) == L.Link.told(l, w, ps, ns, x, q) : L.Link}:
  +m = {L.Link.parts(ps, w, l) : L.Link}
  +n = {L.Link.notes(ns, w, m) : L.Link}
  Equal.trans(L.Link, L.Link.told(hide(l, w), w, ps, ns, x, q), L.Link.last(x, w, hide(n, w), q), L.Link.last(x, w, n, q),
    Equal.cong(L.Link, L.Link, z => L.Link.last(x, w, z, q), L.Link.notes(ns, w, L.Link.parts(ps, w, hide(l, w))), hide(n, w), then(l, w, z => L.Link.parts(ps, w, z), z => L.Link.notes(ns, w, z), parts(ps, l, w, w), notes(ns, m, w, w))), last(x, n, w, q))
