# What the commands of a row cost
# ===============================
#
# Tally: the blocks of a row and the room that is left are not more than the room at the start, and its commands and what can still be said of the calls
# are not more than what could be said at the start. It holds for a row of any side, so sizes_row.bend and sizes_out.bend both use it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./sizes.bend as Sz
import ./turns.bend as Tu
import ./lessens.bend as Le0

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Slice() -> Data:
  Ro.Slice<L.Body>

def Slices() -> Data:
  List<&2, Slice()>

def Puts() -> Data:
  List<&2, L.Put>

# Blocks
# ------

def Slice.weight(s: Slice()) -> Nat:
  match s:
    case Ro.Slice{_, kids, L.Body{_, size}}:
      Nat.add(size, Nat.add(32n, Nat.mul(5n, List.length(&2, U32, kids))))

def weight(ss: Slices()) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{s, rest}:
      Nat.add(Slice.weight(s), weight(rest))

def Slice.fits(-h: Sz.Heap(), s: Slice()) -> Data:
  match s:
    case Ro.Slice{_, _, b}:
      Sz.Body.fits(h, b)

def Fits(-h: Sz.Heap(), ss: Slices()) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{s, rest}:
      K.P2(Slice.fits(h, s), Fits(h, rest))

def Job.weight(j: L.Job) -> Nat:
  match j:
    case L.Job.visit{_}:
      0n
    case L.Job.emit{_, x}:
      L.Shape.weight(x)

def jobs.weight(js: List<&2, L.Job>) -> Nat:
  match js:
    case Nil{}:
      0n
    case Con{j, rest}:
      Nat.add(Job.weight(j), jobs.weight(rest))

def Job.fits(-h: Sz.Heap(), j: L.Job) -> Data:
  match j:
    case L.Job.visit{_}:
      Unit
    case L.Job.emit{+n, x}:
      Sz.Shape.fits(h, n, Some{x})

def Jobs.fit(-h: Sz.Heap(), js: List<&2, L.Job>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{j, rest}:
      K.P2(Job.fits(h, j), Jobs.fit(h, rest))

def visits.weight(ns: L.Us(), -js: List<&2, L.Job>) -> {jobs.weight(L.Jobs.visit(ns, js)) == jobs.weight(js) : Nat}:
  match ns:
    case Nil{}:
      {==}
    case Con{_, rest}:
      visits.weight(rest, js)

def visits.fit(ns: L.Us(), -js: List<&2, L.Job>, -h: Sz.Heap(), g: Jobs.fit(h, js)) -> Jobs.fit(h, L.Jobs.visit(ns, js)):
  match ns:
    case Nil{}:
      g
    case Con{_, rest}:
      Tuple{Unit{}, visits.fit(rest, js, h, g)}

# most: the room at the start
def Cut.ok(-h: Sz.Heap(), -most: Nat, js: List<&2, L.Job>, c: L.Cut) -> Data:
  match c:
    case L.Cut{_, +rev, room}:
      K.P2(Le(Nat.add(weight(rev), Nat.add(jobs.weight(js), room)), most), Fits(h, rev))

def Cutting.ok(-h: Sz.Heap(), -most: Nat, x: Maybe<&2, L.Cutting>) -> Data:
  match x:
    case Some{L.Cutting{+js, c}}:
      K.P2(Cut.ok(h, most, js, c), Jobs.fit(h, js))
    case None{}:
      Unit

def Cuts.ok(-h: Sz.Heap(), -most: Nat, x: Maybe<&2, L.Cut>) -> Data:
  match x:
    case Some{c}:
      Cut.ok(h, most, Nil{}, c)
    case None{}:
      Unit

def weigh.le(+a: Nat, +j: Nat, +w: Nat, +room: Nat, -most: Nat, h: Le(w, room), g: Le(Nat.add(a, Nat.add(j, room)), most)) -> Le(Nat.add(a, Nat.add(Nat.add(w, j), Nat.sub(room, w))), most):
  +r = Nat.sub(room, w)
  %Li.lineq([a, j, w, r], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}}, {==}) : Le(_, most)
  %Equal.sym(Nat, Nat.add(w, r), room, K.le.sub(w, room, h)) : Le(Nat.add(a, Nat.add(j, _)), most)
  g

def weigh(b: Bool, +n: U32, +x: L.Shape, +js: List<&2, L.Job>, c: L.Cut, -h: Sz.Heap(), -most: Nat, a: Cut.ok(h, most, js, c), f: Jobs.fit(h, js), s: Sz.Shape.fits(h, n, Some{x}), e: {Nat.is_le(L.Shape.weight(x), L.Cut.room(c)) == b : Bool}) ->
  Cutting.ok(h, most, L.Cut.weigh(b, L.Shape.weight(x), n, x, js, c)):
  match b c a:
    case True{} L.Cut{_, +rev, +room} Tuple{a1, a2}:
      Tuple{Tuple{(%Equal.sym(Nat, jobs.weight(L.Jobs.visit(L.Shape.kids(x), Con{L.Job.emit{n, x}, js})), jobs.weight(Con{L.Job.emit{n, x}, js}), visits.weight(L.Shape.kids(x), Con{L.Job.emit{n, x}, js})) : Le(Nat.add(weight(rev), Nat.add(_, Nat.sub(room, L.Shape.weight(x)))), most);
          weigh.le(weight(rev), jobs.weight(js), L.Shape.weight(x), room, most, e, a1)), a2}, visits.fit(L.Shape.kids(x), Con{L.Job.emit{n, x}, js}, h, Tuple{s, f})}
    case False{} L.Cut{_, _, _} _:
      Unit{}

def visit(b: Bool, m: Maybe<&2, L.Shape>, +n: U32, +js: List<&2, L.Job>, +c: L.Cut, -h: Sz.Heap(), -most: Nat, a: Cut.ok(h, most, js, c), f: Jobs.fit(h, js), s: Sz.Shape.fits(h, n, m)) -> Cutting.ok(h, most, L.Cut.visit(b, m, n, js, c)):
  match b m:
    case False{} Some{+x}:
      weigh(Nat.is_le(L.Shape.weight(x), L.Cut.room(c)), n, x, js, c, h, most, a, f, s, {==})
    case False{} None{}:
      Tuple{a, f}
    case True{} None{}:
      Tuple{a, f}
    case True{} Some{_}:
      Tuple{a, f}

def map.length(ks: L.Us(), -t: L.Dict(U32)) -> {List.length(&2, U32, ks) == List.length(&2, U32, L.Us.map(ks, t)) : Nat}:
  match ks:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, U32, rest), List.length(&2, U32, L.Us.map(rest, t)), map.length(rest, t))

def emit(+c: L.Cut, +o: Bool, +n: U32, x: L.Shape, +js: List<&2, L.Job>, -h: Sz.Heap(), -most: Nat, a: Cut.ok(h, most, Con{L.Job.emit{n, x}, js}, c), s: Sz.Shape.fits(h, n, Some{x})) -> Cut.ok(h, most, js, L.Cut.emit(c, o, n, x)):
  match c x a:
    case L.Cut{+v, +rev, +room} L.Shape{+kids, +size, _} Tuple{a1, a2}:
      +t = {L.View.has(L.View.take(v, o, n)) : L.Dict(U32)}
      +w = {Nat.add(size, Nat.add(32n, Nat.mul(5n, List.length(&2, U32, kids)))) : Nat}
      Tuple{(%map.length(kids, t) : Le(Nat.add(Nat.add(Nat.add(size, Nat.add(32n, Nat.mul(5n, _))), weight(rev)), Nat.add(jobs.weight(js), room)), most);
          %Li.lineq([w, weight(rev), jobs.weight(js), room], Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}) : Le(_, most); a1), Tuple{s, a2}}

def slot(b: Bool, x: L.Cutting, -h: Sz.Heap(), -most: Nat, a: Cutting.ok(h, most, Some{x})) -> Cutting.ok(h, most, L.Cutting.if(b, x)):
  match b:
    case True{}:
      a
    case False{}:
      Unit{}

def seen(+c: L.Cut, -n: U32, -js: List<&2, L.Job>, -h: Sz.Heap(), -most: Nat, a: Cut.ok(h, most, Con{L.Job.visit{n}, js}, c)) -> Cut.ok(h, most, js, c):
  match c:
    case L.Cut{_, _, _}:
      a

def step(j: L.Job, +js: List<&2, L.Job>, +shapes: L.Dict(L.Shape), +o: Bool, +slots: U32, +c: L.Cut, -h: Sz.Heap(), -most: Nat, +a: Cut.ok(h, most, Con{j, js}, c), g: Jobs.fit(h, Con{j, js}), hs: Ev.Every(n => Sz.Shape.fits(h, n, Tr.Tree.get(~L.Shape, shapes, n)))) ->
  Cutting.ok(h, most, L.Cut.step(j, js, shapes, o, slots, c)):
  match j g:
    case L.Job.visit{+n} Tuple{_, f}:
      visit(L.Dict.has(~U32, L.View.has(L.Cut.view(c)), n), Tr.Tree.get(~L.Shape, shapes, n), n, js, c, h, most, seen(c, n, js, h, most, a), f, Ev.out(k => Sz.Shape.fits(h, k, Tr.Tree.get(~L.Shape, shapes, k)), hs, n))
    case L.Job.emit{+n, +x} Tuple{+s, f}:
      slot(o || U32.is_lt(L.View.next(L.Cut.view(c), o, n), slots), L.Cutting{js, L.Cut.emit(c, o, n, x)}, h, most, Tuple{emit(c, o, n, x, js, h, most, a, s), f})

def go.then(m: Maybe<&2, L.Cutting>, -next: List<&2, L.Job> -> L.Cut -> Maybe<&2, L.Cut>, -h: Sz.Heap(), -most: Nat, a: Cutting.ok(h, most, m),
  ih: @+js: List<&2, L.Job> -> @+c: L.Cut -> @+a: Cut.ok(h, most, js, c) -> @+g: Jobs.fit(h, js) -> Cuts.ok(h, most, next(js)(c))) -> Cuts.ok(h, most, L.Cutting.then(m, next)):
  match m a:
    case Some{L.Cutting{+js, +c}} Tuple{+a1, +a2}:
      ih(js)(c)(a1)(a2)
    case None{} _:
      Unit{}

def go(n: Nat, js: List<&2, L.Job>, +shapes: L.Dict(L.Shape), +o: Bool, +slots: U32, +c: L.Cut, -h: Sz.Heap(), -most: Nat, +a: Cut.ok(h, most, js, c), +g: Jobs.fit(h, js), +hs: Ev.Every(k => Sz.Shape.fits(h, k, Tr.Tree.get(~L.Shape, shapes, k)))) ->
  Cuts.ok(h, most, L.Cut.go(n, js, shapes, o, slots, c)):
  match n js:
    case 0n Nil{}:
      a
    case 1n+_ Nil{}:
      a
    case 0n Con{_, _}:
      Unit{}
    case 1n+(+m) Con{+j, +rest}:
      go.then(L.Cut.step(j, rest, shapes, o, slots, c), more => d => L.Cut.go(m, more, shapes, o, slots, d), h, most, step(j, rest, shapes, o, slots, c, h, most, a, g, hs),
        +more => +d => +b => +f => go(m, more, shapes, o, slots, d, h, most, b, f, hs))

# LAW: the blocks of a cut and the room that it leaves are not more than its room
def cut(+l: L.Link, +w: L.Who, +n: U32, +room: Nat, -h: Sz.Heap(), +hs: Sz.Shapes.fit(h, l)) -> Cuts.ok(h, room, L.Link.cut(l, w, n, room)):
  go(2n+room, [L.Job.visit{n}], L.Link.shapes(l), L.Who.is_same(w, L.Who.out{}), L.Link.slots(l), L.Cut{L.Side.view(L.Link.side(l, w)), Nil{}, room}, h, room, Tuple{K.le.refl(room), Unit{}}, Tuple{Unit{}, Unit{}}, hs)

# The commands of a row
# ---------------------

def Put.count(p: L.Put) -> Nat:
  match p:
    case L.Put.say{_}:
      0n
    case L.Put.evict{_}:
      0n
    case L.Put.call{_, _, _, _}:
      1n
    case L.Put.stop{_}:
      1n
    case L.Put.value{_, _, _}:
      1n
    case L.Put.local{_}:
      1n

def Put.slices(p: L.Put) -> Slices():
  match p:
    case L.Put.call{_, _, _, ss}:
      ss
    case L.Put.value{_, _, ss}:
      ss
    case _:
      Nil{}

def count(ps: Puts()) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{p, rest}:
      Nat.add(Put.count(p), count(rest))

def load(ps: Puts()) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{p, rest}:
      Nat.add(weight(Put.slices(p)), load(rest))

def Loads.fit(-h: Sz.Heap(), ps: Puts()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{p, rest}:
      K.P2(Fits(h, Put.slices(p)), Loads.fit(h, rest))

# the word of the user, and the cells that a side gives up: no command that says something of a call
def other(p: L.Put, rest: Puts()) -> Puts():
  match p:
    case L.Put.say{s}:
      Con{L.Put.say{s}, rest}
    case L.Put.evict{ks}:
      Con{L.Put.evict{ks}, rest}
    case L.Put.call{_, _, _, _}:
      rest
    case L.Put.stop{_}:
      rest
    case L.Put.value{_, _, _}:
      rest
    case L.Put.local{_}:
      rest

def others(ps: Puts()) -> Puts():
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      other(p, others(rest))

# s: what does not change. most: the room at the start. more: what could be said at the start. os: the other commands
type Start is Data:
  Start{s: Le0.Still, most: Nat, more: Nat, os: Puts()}

def Tally(-h: Sz.Heap(), b: Start, x: L.Line) -> Data:
  match b x:
    case Start{s, +most, +more, +os} L.Line{+l, +rev, room, _}:
      K.P2({Le0.still(l) == s : Le0.Still}, K.P2(Le(Nat.add(load(rev), room), most), K.P2(Le(Nat.add(count(rev), Sz.turns(l)), more), K.P2({others(rev) == os : Puts()}, Loads.fit(h, rev)))))

def Tallies(-h: Sz.Heap(), +b: Start, x: Maybe<&2, L.Line>) -> Data:
  match x:
    case Some{y}:
      Tally(h, b, y)
    case None{}:
      Unit

def down.le(+a: Nat, +n: Nat, +m: Nat, +t: Nat, h: Le(m, n), g: Le(Nat.add(a, n), t)) -> Le(Nat.add(a, m), t):
  K.le.trans(Nat.add(a, m), Nat.add(a, n), t, K.le.mono(a, m, n, h), g)

def spent.le(+a: Nat, +n: Nat, +m: Nat, +t: Nat, h: Le(1n+m, n), g: Le(Nat.add(a, n), t)) -> Le(1n+Nat.add(a, m), t):
  %K.add.succ(a, m) : Le(_, t)
  down.le(a, n, 1n+m, t, h, g)

def sub.le(+n: Nat, k: Nat) -> Le(Nat.sub(n, k), n):
  match n k:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+(+m) 0n:
      K.le.refl(1n+m)
    case 1n+(+m) 1n+(+j):
      K.le.succ(Nat.sub(m, j), m, sub.le(m, j))

# another link in the same row
def link(+b: Start, x: L.Line, +m: L.Link, -h: Sz.Heap(), a: Tally(h, b, x), d: Le0.Down(L.Line.link(x), m)) -> Tally(h, b, L.Line.with_link(x, m)):
  match b x a d:
    case Start{+s, +most, +more, +os} L.Line{+l, +rev, +room, _} Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, a5}}}} Tuple{e, u}:
      Tuple{Equal.trans(Le0.Still, Le0.still(m), Le0.still(l), s, e, a1), Tuple{a2, Tuple{down.le(count(rev), Sz.turns(l), Sz.turns(m), more, Tu.total.le(L.Link.calls(m), L.Link.calls(l), u), a3), Tuple{a4, a5}}}}

# A short command
# ---------------

type Short is Data:
  Short.stop{c: U32}
  Short.local{t: U32}

def Short.put(p: Short) -> L.Put:
  match p:
    case Short.stop{c}:
      L.Put.stop{c}
    case Short.local{t}:
      L.Put.local{t}

def short.on(+s: Start, p: Short, +l: L.Link, +m: L.Link, +rev: Puts(), +room: Nat, -o: Bool, -q: Bool, -h: Sz.Heap(), a: Tally(h, s, L.Line{l, rev, room, o}), g: Le0.Spent(l, m)) -> Tally(h, s, L.Line{m, Con{Short.put(p), rev}, Nat.sub(room, 16n), q}):
  match s p a g:
    case Start{+s0, +most, +more, +os} Short.stop{_} Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, a5}}}} Tuple{e, u}:
      Tuple{Equal.trans(Le0.Still, Le0.still(m), Le0.still(l), s0, e, a1), Tuple{down.le(load(rev), room, Nat.sub(room, 16n), most, sub.le(room, 16n), a2), Tuple{spent.le(count(rev), Sz.turns(l), Sz.turns(m), more, u, a3), Tuple{a4, Tuple{Unit{}, a5}}}}}
    case Start{+s0, +most, +more, +os} Short.local{_} Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, a5}}}} Tuple{e, u}:
      Tuple{Equal.trans(Le0.Still, Le0.still(m), Le0.still(l), s0, e, a1), Tuple{down.le(load(rev), room, Nat.sub(room, 16n), most, sub.le(room, 16n), a2), Tuple{spent.le(count(rev), Sz.turns(l), Sz.turns(m), more, u, a3), Tuple{a4, Tuple{Unit{}, a5}}}}}

def short.if(+s: Start, b: Bool, x: L.Line, -ends: Bool, f: L.Link -> L.Link, +p: Short, -h: Sz.Heap(), a: Tally(h, s, x), g: Le0.Spent(L.Line.link(x), f(L.Line.link(x)))) -> Tallies(h, s, L.Line.short.if(b, x, ends, f, Short.put(p))):
  match b x:
    case True{} L.Line{+l, +rev, +room, +o}:
      +m = {f(l) : L.Link}
      short.on(s, p, l, m, rev, room, o, o || ends, h, a, g)
    case False{} L.Line{_, _, _, _}:
      Unit{}

def short(+s: Start, +x: L.Line, -ends: Bool, f: L.Link -> L.Link, +p: Short, -h: Sz.Heap(), a: Tally(h, s, x), g: Le0.Spent(L.Line.link(x), f(L.Line.link(x)))) -> Tallies(h, s, L.Line.short(x, ends, f, Short.put(p))):
  short.if(s, L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, f, p, h, a, g)

# A command with blocks
# ---------------------

type Long is Data:
  Long.call{parent: Maybe<&2, U32>, c: U32}
  Long.value{t: U32}

def Long.put(p: Long, cell: U32, ss: Slices()) -> L.Put:
  match p:
    case Long.call{parent, c}:
      L.Put.call{parent, c, cell, ss}
    case Long.value{t}:
      L.Put.value{t, cell, ss}

def back.weight(ss: Slices(), +rev: Slices()) -> {weight(List.reverse.go(&2, Slice(), ss, rev)) == Nat.add(weight(ss), weight(rev)) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      Equal.trans(Nat, weight(List.reverse.go(&2, Slice(), rest, Con{s, rev})), Nat.add(weight(rest), Nat.add(Slice.weight(s), weight(rev))), Nat.add(Nat.add(Slice.weight(s), weight(rest)), weight(rev)), back.weight(rest, Con{s, rev}),
        Li.lineq([Slice.weight(s), weight(rest), weight(rev)], Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}))

def back.fits(ss: Slices(), +rev: Slices(), -h: Sz.Heap(), a: Fits(h, ss), b: Fits(h, rev)) -> Fits(h, List.reverse.go(&2, Slice(), ss, rev)):
  match ss a:
    case Nil{} _:
      b
    case Con{+s, +rest} Tuple{a1, a2}:
      back.fits(rest, Con{s, rev}, h, a2, Tuple{a1, b})

def long.load(+ss: Slices(), +rest: Nat, +room: Nat, +room2: Nat, +most: Nat, a: Le(Nat.add(rest, room), most), c: Le(Nat.add(weight(ss), room2), room)) -> Le(Nat.add(Nat.add(weight(List.reverse(&2, Slice(), ss)), rest), Nat.sub(room2, 16n)), most):
  %Equal.sym(Nat, weight(List.reverse(&2, Slice(), ss)), Nat.add(weight(ss), 0n), back.weight(ss, Nil{})) : Le(Nat.add(Nat.add(_, rest), Nat.sub(room2, 16n)), most)
  Li.lin([weight(ss), rest, room, room2, Nat.sub(room2, 16n), most], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{3n}}],
    Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}, Li.Ex.v{4n}}, Li.Ex.v{5n}, {==}, Tuple{a, Tuple{c, Tuple{sub.le(room2, 16n), {==}}}})

def long.on(+s: Start, p: Long, +cell: U32, +ss: Slices(), +room2: Nat, +l: L.Link, +m: L.Link, +rev: Puts(), +room: Nat, -o: Bool, -q: Bool, -v: L.View, -h: Sz.Heap(), a: Tally(h, s, L.Line{l, rev, room, o}), c: Cuts.ok(h, room, Some{L.Cut{v, ss, room2}}), g: Le0.Spent(l, m)) ->
  Tally(h, s, L.Line{m, Con{Long.put(p, cell, List.reverse(&2, Slice(), ss)), rev}, Nat.sub(room2, 16n), q}):
  match s p a c g:
    case Start{+s0, +most, +more, +os} Long.call{_, _} Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, a5}}}} Tuple{c1, c2} Tuple{e, u}:
      Tuple{Equal.trans(Le0.Still, Le0.still(m), Le0.still(l), s0, e, a1), Tuple{long.load(ss, load(rev), room, room2, most, a2, c1), Tuple{spent.le(count(rev), Sz.turns(l), Sz.turns(m), more, u, a3), Tuple{a4, Tuple{back.fits(ss, Nil{}, h, c2, Unit{}), a5}}}}}
    case Start{+s0, +most, +more, +os} Long.value{_} Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, a5}}}} Tuple{c1, c2} Tuple{e, u}:
      Tuple{Equal.trans(Le0.Still, Le0.still(m), Le0.still(l), s0, e, a1), Tuple{long.load(ss, load(rev), room, room2, most, a2, c1), Tuple{spent.le(count(rev), Sz.turns(l), Sz.turns(m), more, u, a3), Tuple{a4, Tuple{back.fits(ss, Nil{}, h, c2, Unit{}), a5}}}}}

# the link with the new blocks of w
def viewed(+l: L.Link, +w: L.Who, v: L.View) -> L.Link:
  L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), v))

def down.spent(+l: L.Link, +k: L.Link, +m: L.Link, a: Le0.Down(l, k), b: Le0.Spent(k, m)) -> Le0.Spent(l, m):
  match a b:
    case Tuple{e, u} Tuple{f, g}:
      Tuple{Equal.trans(Le0.Still, Le0.still(m), Le0.still(k), Le0.still(l), f, e), K.le.trans(1n+Sz.turns(m), Sz.turns(k), Sz.turns(l), g, Tu.total.le(L.Link.calls(k), L.Link.calls(l), u))}

# LAW: a command with blocks. none: what comes when there is no room for them
def long(+s: Start, c: Maybe<&2, L.Cut>, b: Bool, x: L.Line, -ends: Bool, +w: L.Who, +n: U32, f: L.Link -> L.Link, +p: Long, none: L.Line -> Maybe<&2, L.Line>, -h: Sz.Heap(), a: Tally(h, s, x), hc: Cuts.ok(h, L.Line.room(x), c),
  g: @+v: L.View -> Le0.Spent(viewed(L.Line.link(x), w, v), f(viewed(L.Line.link(x), w, v))), i: Tallies(h, s, none(x))) ->
  Tallies(h, s, L.Line.long(c, b, x, ends, w, n, f, cell => ss => Long.put(p, cell, ss), none)):
  match c b x:
    case Some{L.Cut{+v, +ss, +room2}} _ L.Line{+l, +rev, +room, +o}:
      +k = {viewed(l, w, v) : L.Link}
      +m = {f(k) : L.Link}
      long.on(s, p, L.View.cell(v, n), ss, room2, l, m, rev, room, o, o || ends, v, h, a, hc, down.spent(l, k, m, Le0.set(l, w, L.Side.with_view(L.Link.side(l, w), v), Le0.view(L.Link.side(l, w), v)), g(v)))
    case None{} True{} L.Line{_, _, _, _}:
      i
    case None{} False{} L.Line{_, _, _, _}:
      Unit{}
