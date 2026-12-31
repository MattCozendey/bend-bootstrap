# The row that a role hears
# =========================
#
# The coordinator says each body as a range. The host puts the bytes there, and the row is the one that nest.bend writes.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/reach.bend as R
import ../Model/host.bend as H
import ../Model/impl.bend as Fi
import ../Model/bind.bend as Bi
import ../control.bend as C
import ../storage.bend as S
import ../instances.bend as I
import ../link.bend as L
import ../nest.bend as N
import ../role.bend as Ro
import ../top.bend as To
import ./drops.bend as D
import ./top_mem.bend as M
import ./top_heap.bend as He
import ./top_facts.bend as Fa

def Env() -> Data:
  Bi.E(~I.X)

def Actors() -> Data:
  Tr.Tree<Maybe<&2, H.Actor<I.X>>>

def image(e: Env(), xs: Actors(), i: H.Input, k: Nat, ps: H.Ports(), t: H.Regions()) -> Maybe<&2, H.InputImage>:
  H.InputImage.of(~Env(), ~I.X, ~S.route(~I.X, ~T.Bytes()), ~I.read, ~(s => x => size => Bi.local(~I.X, s, x, size)), e, xs, i, k, ps, t)

# the host whose table is t, and whose memory is m
def env(p: S.Plan<I.X, T.Bytes()>, net: C.Net, t: C.Table, m: M.Mem(), rs: List<&2, T.Bytes()>, seen: List<&2, T.Bytes()>) -> Env():
  S.Env{p, net, S.Mail{t, m}, rs, seen}

type World is Data:
  World{p: S.Plan<I.X, T.Bytes()>, net: C.Net, t: C.Table, m: M.Mem(), rs: List<&2, T.Bytes()>, seen: List<&2, T.Bytes()>, xs: Actors(), k: Nat, ps: H.Ports()}

def seen(w: World, i: H.Input) -> Maybe<&2, H.InputImage>:
  match w:
    case World{p, net, +t, m, rs, qs, xs, k, ps}: image(env(p, net, t, m, rs, qs), xs, i, k, ps, C.Table.live(t))

def ports(w: World) -> H.Ports():
  match w:
    case World{_, _, _, _, _, _, _, _, ps}: ps

# the input i is the bytes bs
def Gives(+w: World, +i: H.Input, +bs: T.Bytes()) -> Data:
  {seen(w, i) == Some{H.InputImage{False{}, bs, ports(w), Nil{}}} : Maybe<&2, H.InputImage>}

def MI() -> Data:
  Maybe<&2, H.InputImage>

def end(+w: World) -> Gives(w, H.Input.end{}, Nil{}):
  match w:
    case World{_, _, _, _, _, _, _, _, _}: {==}

def byte(+w: World, +b: Word(8n), +i: H.Input, +bs: T.Bytes(), h: Gives(w, i, bs)) -> Gives(w, H.Input.byte{b, i}, Con{b, bs}):
  match w:
    case World{+p, +net, +t, +m, +rs, +qs, +xs, +k, +ps}:
      Equal.cong(MI(), MI(), z => H.InputImage.add([b], z), image(env(p, net, t, m, rs, qs), xs, i, k, ps, C.Table.live(t)), Some{H.InputImage{False{}, bs, ps, Nil{}}}, h)

def take.all(xs: T.Bytes()) -> {List.take(&2, Word(8n), xs, Ro.size(xs)) == xs : T.Bytes()}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}: Equal.cong(T.Bytes(), T.Bytes(), z => Con{x, z}, List.take(&2, Word(8n), rest, Ro.size(rest)), rest, take.all(rest))

# a range of the table gives its bytes
def lookup(+live: H.Regions(), +i: Nat, +g: Nat, +a: Nat, +n: Nat, at: {D.Live(live, i) == Some{H.Backing{None{}, g, a, n}} : Maybe<&2, H.Backing>}) -> {H.Range.lookup(H.Range{i, g, 0n, n}, live) == Some{H.Backing{None{}, g, a, n}} : Maybe<&2, H.Backing>}:
  %Equal.sym(Maybe<&2, H.Backing>, D.Live(live, i), Some{H.Backing{None{}, g, a, n}}, at) : {H.Range.cut(H.Range{i, g, 0n, n}, _) == Some{H.Backing{None{}, g, a, n}} : Maybe<&2, H.Backing>}
  %Equal.sym(Bool, Nat.is_eq(g, g), True{}, K.eq.refl(g)) : {Bool.pick(Maybe<&2, H.Backing>, _ && Nat.is_le(n, n), Some{H.Backing{None{}, g, Nat.add(a, 0n), n}}, None{}) == Some{H.Backing{None{}, g, a, n}} : Maybe<&2, H.Backing>}
  %Equal.sym(Bool, Nat.is_le(n, n), True{}, K.le.refl(n)) : {Bool.pick(Maybe<&2, H.Backing>, True{} && _, Some{H.Backing{None{}, g, Nat.add(a, 0n), n}}, None{}) == Some{H.Backing{None{}, g, a, n}} : Maybe<&2, H.Backing>}
  %Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : {Some{H.Backing{None{}, g, _, n}} == Some{H.Backing{None{}, g, a, n}} : Maybe<&2, H.Backing>}
  {==}

def local(+p: S.Plan<I.X, T.Bytes()>, +net: C.Net, +t: C.Table, +m: M.Mem(), +rs: List<&2, T.Bytes()>, +qs: List<&2, T.Bytes()>, +a: Nat, +bs: T.Bytes(), by: {D.Bytes(m, a) == Some{bs} : Maybe<&2, T.Bytes()>}) ->
  {Bi.local(~I.X, env(p, net, t, m, rs, qs), a, Ro.size(bs)) == Some{bs} : Maybe<&2, T.Bytes()>}:
  %Equal.sym(Maybe<&2, T.Bytes()>, D.Bytes(m, a), Some{bs}, by) :
    {Maybe.bind(&2, T.Bytes(), T.Bytes(), _, +xs => Bool.pick(Maybe<&2, T.Bytes()>, Nat.is_le(Ro.size(bs), List.length(&2, Word(8n), xs)), Some{List.take(&2, Word(8n), xs, Ro.size(bs))}, None{})) == Some{bs} : Maybe<&2, T.Bytes()>}
  %Equal.sym(Bool, Nat.is_le(Ro.size(bs), Ro.size(bs)), True{}, K.le.refl(Ro.size(bs))) : {Bool.pick(Maybe<&2, T.Bytes()>, _, Some{List.take(&2, Word(8n), bs, Ro.size(bs))}, None{}) == Some{bs} : Maybe<&2, T.Bytes()>}
  %Equal.sym(T.Bytes(), List.take(&2, Word(8n), bs, Ro.size(bs)), bs, take.all(bs)) : {Some{_} == Some{bs} : Maybe<&2, T.Bytes()>}
  {==}

def World.has(w: World, r: H.Range, bs: T.Bytes()) -> Data:
  match w:
    case World{_, _, +t, +m, _, _, _, _, _}:
      +cs = bs
      M.Has(C.Table.live(t), m, r, cs)

def copy(+w: World, r: H.Range, +cs: T.Bytes(), +i: H.Input, +bs: T.Bytes(), at: World.has(w, r, cs), h: Gives(w, i, bs)) -> Gives(w, H.Input.copy{r, i}, List.append(&2, Word(8n), cs, bs)):
  match w r at:
    case World{+p, +net, +t, +m, +rs, +qs, +xs, +k, +ps} H.Range{+j, +g, +o, +n} Tuple{+a, M.P4{eo, live, by, size}}:
      +e: Env() = env(p, net, t, m, rs, qs)
      %Equal.sym(Nat, o, 0n, eo) : {H.InputImage.part(k, H.Range.lookup(H.Range{j, g, _, n}, C.Table.live(t)), False{}, image(e, xs, i, k, ps, C.Table.live(t)), owner => a => n => H.Host.read(~I.X, xs, I.read, x => size => Bi.local(~I.X, e, x, size), owner, a, n), b => c => S.route(~I.X, ~T.Bytes(), e, b, c)) == Some{H.InputImage{False{}, List.append(&2, Word(8n), cs, bs), ps, Nil{}}} : MI()}
      %Equal.sym(Maybe<&2, H.Backing>, H.Range.lookup(H.Range{j, g, 0n, n}, C.Table.live(t)), Some{H.Backing{None{}, g, a, n}}, lookup(C.Table.live(t), j, g, a, n, live)) :
        {H.InputImage.part(k, _, False{}, image(e, xs, i, k, ps, C.Table.live(t)), owner => a => n => H.Host.read(~I.X, xs, I.read, x => size => Bi.local(~I.X, e, x, size), owner, a, n), b => c => S.route(~I.X, ~T.Bytes(), e, b, c)) == Some{H.InputImage{False{}, List.append(&2, Word(8n), cs, bs), ps, Nil{}}} : MI()}
      %size : {Maybe.bind(&2, T.Bytes(), H.InputImage, Bi.local(~I.X, e, a, _), z => H.InputImage.add(z, image(e, xs, i, k, ps, C.Table.live(t)))) == Some{H.InputImage{False{}, List.append(&2, Word(8n), cs, bs), ps, Nil{}}} : MI()}
      %Equal.sym(Maybe<&2, T.Bytes()>, Bi.local(~I.X, e, a, Ro.size(cs)), Some{cs}, local(p, net, t, m, rs, qs, a, cs, by)) : {Maybe.bind(&2, T.Bytes(), H.InputImage, _, z => H.InputImage.add(z, image(e, xs, i, k, ps, C.Table.live(t)))) == Some{H.InputImage{False{}, List.append(&2, Word(8n), cs, bs), ps, Nil{}}} : MI()}
      Equal.cong(MI(), MI(), z => H.InputImage.add(cs, z), image(e, xs, i, k, ps, C.Table.live(t)), Some{H.InputImage{False{}, bs, ps, Nil{}}}, h)

# The writers
# -----------

def B8() -> Data:
  Word(8n)

def field.if(b: Bool, +j: Nat, +n: Nat, +tail: T.Bytes(), ih: {Fi.Field.go(j, Nat.div(n, 128n), tail) == List.append(&2, B8(), Fi.Field.go(j, Nat.div(n, 128n), Nil{}), tail) : T.Bytes()}) ->
  {Fi.Field.write(b, n, tail, m => bs => Fi.Field.go(j, m, bs)) == List.append(&2, B8(), Fi.Field.write(b, n, Nil{}, m => bs => Fi.Field.go(j, m, bs)), tail) : T.Bytes()}:
  match b:
    case True{}: {==}
    case False{}: Equal.cong(T.Bytes(), T.Bytes(), z => Con{Sd.Word.from_nat(8n, Nat.add(128n, Nat.mod(n, 128n))), z}, Fi.Field.go(j, Nat.div(n, 128n), tail), List.append(&2, B8(), Fi.Field.go(j, Nat.div(n, 128n), Nil{}), tail), ih)

def field.go(k: Nat, +n: Nat, +tail: T.Bytes()) -> {Fi.Field.go(k, n, tail) == List.append(&2, B8(), Fi.Field.go(k, n, Nil{}), tail) : T.Bytes()}:
  match k:
    case 0n: {==}
    case 1n+(+j): field.if(Nat.is_lt(n, 128n), j, n, tail, field.go(j, Nat.div(n, 128n), tail))

def bytes(ds: T.Bytes(), +w: World, +i: H.Input, +bs: T.Bytes(), +h: Gives(w, i, bs)) -> Gives(w, To.Put.bytes(ds, i), List.append(&2, B8(), ds, bs)):
  match ds:
    case Nil{}: h
    case Con{+b, +rest}: byte(w, b, To.Put.bytes(rest, i), List.append(&2, B8(), rest, bs), bytes(rest, w, i, bs, h))

def num(+n: Nat, +w: World, +i: H.Input, +bs: T.Bytes(), +h: Gives(w, i, bs)) -> Gives(w, To.Put.num(n, i), Fi.Field.put(n, bs)):
  %Equal.sym(T.Bytes(), Fi.Field.put(n, bs), List.append(&2, B8(), Fi.Field.put(n, Nil{}), bs), field.go(n, n, bs)) : Gives(w, To.Put.num(n, i), _)
  bytes(Fi.Field.put(n, Nil{}), w, i, bs, h)

def names(ns: L.Us(), +w: World, +i: H.Input, +bs: T.Bytes(), +h: Gives(w, i, bs)) -> Gives(w, To.Put.names(ns, i), Ro.Names.put(ns, bs)):
  match ns:
    case Nil{}: h
    case Con{+n, +rest}: num(U32.to_nat(n), w, To.Put.names(rest, i), Ro.Names.put(rest, bs), names(rest, w, i, bs, h))

def list(+ns: L.Us(), +w: World, +i: H.Input, +bs: T.Bytes(), +h: Gives(w, i, bs)) -> Gives(w, To.Put.list(ns, i), Ro.Names.list(ns, bs)):
  num(List.length(&2, U32, ns), w, To.Put.names(ns, i), Ro.Names.put(ns, bs), names(ns, w, i, bs, h))

# x: the bodies as ranges, y: as bytes
def Cells(w: World, x: He.Rs(), y: He.Bs()) -> Data:
  match w x y:
    case World{_, _, +t, +m, _, _, _, _, _} +rs +cs: He.Cells(C.Table.live(t), m, rs, cs)

def Cellw(w: World, a: Maybe<&2, H.Range>, bs: T.Bytes()) -> Data:
  match w a bs:
    case World{_, _, +t, +m, _, _, _, _, _} +b +cs: He.Cell(C.Table.live(t), m, b, Some{cs})

def Holds(+w: World, a: Maybe<&2, H.Range>, +bs: T.Bytes()) -> Data:
  match a:
    case Some{r}: World.has(w, r, bs)
    case None{}: Empty

def holds(w: World, a: Maybe<&2, H.Range>, +bs: T.Bytes(), h: Cellw(w, a, bs)) -> Holds(w, a, bs):
  match w a:
    case World{_, _, _, _, _, _, _, _, _} Some{_}: h
    case World{_, _, _, _, _, _, _, _, _} None{}: h

def cell.of(+w: World, a: Maybe<&2, H.Range>, +bs: T.Bytes(), h: Holds(w, a, bs)) -> M.Ex(H.Range, r => K.P2({a == Some{r} : Maybe<&2, H.Range>}, World.has(w, r, bs))):
  match a:
    case Some{+r}: Tuple{r, Tuple{{==}, h}}
    case None{}: Empty.absurd(M.Ex(H.Range, r => K.P2({None{} == Some{r} : Maybe<&2, H.Range>}, World.has(w, r, bs))), h)

def cell(w: World, +x: He.Rs(), +y: He.Bs(), h: Cells(w, x, y), +n: U32, +bs: T.Bytes(), e: {He.bat(y, n) == Some{bs} : Maybe<&2, T.Bytes()>}) -> M.Ex(H.Range, r => K.P2({He.rat(x, n) == Some{r} : Maybe<&2, H.Range>}, World.has(w, r, bs))):
  match w:
    case World{+p, +net, +t, +m, +rs, +qs, +xs, +k, +ps}:
      cell.of(World{p, net, t, m, rs, qs, xs, k, ps}, He.rat(x, n), bs, holds(World{p, net, t, m, rs, qs, xs, k, ps}, He.rat(x, n), bs, (%e : He.Cell(C.Table.live(t), m, He.rat(x, n), _); He.cell.at(C.Table.live(t), m, x, y, h, n))))

def body.of(+w: World, +n: U32, +size: Nat, +a: L.Supply, +x: He.Rs(), +c: L.Supply, +y: He.Bs(), +i: H.Input, +bs: T.Bytes(), +cs: T.Bytes(), at: {He.bat(y, n) == Some{cs} : Maybe<&2, T.Bytes()>}, len: {Ro.size(cs) == size : Nat},
  e: M.Ex(H.Range, r => K.P2({He.rat(x, n) == Some{r} : Maybe<&2, H.Range>}, World.has(w, r, cs))), +h: Gives(w, i, bs)) -> Gives(w, To.Put.body(L.Body{n, size}, N.Heap{a, x}, i), Ro.Bytes.put(N.Body.of(~T.Bytes(), ~Nil{}, N.Heap{c, y}, L.Body{n, size}), bs)):
  match e:
    case Tuple{+r, Tuple{rat, has}}:
      %Equal.sym(Maybe<&2, T.Bytes()>, He.bat(y, n), Some{cs}, at) : Gives(w, To.Put.body(L.Body{n, size}, N.Heap{a, x}, i), Ro.Bytes.put(Maybe.default(&2, T.Bytes(), _, Nil{}), bs))
      %Equal.sym(Maybe<&2, H.Range>, He.rat(x, n), Some{r}, rat) : Gives(w, To.Put.num(size, H.Input.copy{Maybe.default(&2, H.Range, _, H.Range{0n, 0n, 0n, 0n}), i}), Ro.Bytes.put(cs, bs))
      %len : Gives(w, To.Put.num(_, H.Input.copy{r, i}), Ro.Bytes.put(cs, bs))
      num(Ro.size(cs), w, H.Input.copy{r, i}, List.append(&2, B8(), cs, bs), copy(w, r, cs, i, bs, has, h))

def bodied(+w: World, b: L.Body, +a: L.Supply, +x: He.Rs(), +c: L.Supply, +y: He.Bs(), +i: H.Input, +bs: T.Bytes(), cells: Cells(w, x, y), there: Fa.Body.is_there(b, N.Heap{c, y}), +h: Gives(w, i, bs)) ->
  Gives(w, To.Put.body(b, N.Heap{a, x}, i), Ro.Bytes.put(N.Body.of(~T.Bytes(), ~Nil{}, N.Heap{c, y}, b), bs)):
  match b there:
    case L.Body{+n, +size} Tuple{+cs, Tuple{+at, len}}:
      body.of(w, n, size, a, x, c, y, i, bs, cs, at, len, cell(w, x, y, cells, n, cs, at), h)

def Sl() -> Data:
  Ro.Slice<L.Body>

def slices.len(ss: List<&2, Sl()>, +h: N.Heap<T.Bytes()>) -> {List.length(&2, Ro.Slice<T.Bytes()>, N.Slices.of(~T.Bytes(), ~Nil{}, ss, h)) == List.length(&2, Sl(), ss) : Nat}:
  match ss:
    case Nil{}: {==}
    case Con{Ro.Slice{_, _, _}, +rest}: Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Ro.Slice<T.Bytes()>, N.Slices.of(~T.Bytes(), ~Nil{}, rest, h)), List.length(&2, Sl(), rest), slices.len(rest, h))

def slices(ss: List<&2, Sl()>, +w: World, +a: L.Supply, +x: He.Rs(), +c: L.Supply, +y: He.Bs(), +i: H.Input, +bs: T.Bytes(), +cells: Cells(w, x, y), there: Fa.Slices.are_there(ss, N.Heap{c, y}), +h: Gives(w, i, bs)) ->
  Gives(w, To.Put.slices(ss, N.Heap{a, x}, i), Ro.Slices.put(N.Slices.of(~T.Bytes(), ~Nil{}, ss, N.Heap{c, y}), bs)):
  match ss there:
    case Nil{} _: h
    case Con{Ro.Slice{+k, +kids, +b}, +rest} Tuple{one, more}:
      +j: H.Input = To.Put.slices(rest, N.Heap{a, x}, i)
      +ds: T.Bytes() = Ro.Slices.put(N.Slices.of(~T.Bytes(), ~Nil{}, rest, N.Heap{c, y}), bs)
      +j2: H.Input = To.Put.body(b, N.Heap{a, x}, j)
      +ds2: T.Bytes() = Ro.Bytes.put(N.Body.of(~T.Bytes(), ~Nil{}, N.Heap{c, y}, b), ds)
      num(U32.to_nat(k), w, To.Put.list(kids, j2), Ro.Names.list(kids, ds2), list(kids, w, j2, ds2, bodied(w, b, a, x, c, y, j, ds, cells, one, slices(rest, w, a, x, c, y, i, bs, cells, more, h))))

def handle(+root: U32, +ss: List<&2, Sl()>, +w: World, +a: L.Supply, +x: He.Rs(), +c: L.Supply, +y: He.Bs(), +i: H.Input, +bs: T.Bytes(), +cells: Cells(w, x, y), there: Fa.Slices.are_there(ss, N.Heap{c, y}), +h: Gives(w, i, bs)) ->
  Gives(w, To.Put.handle(Ro.Handle{root, ss}, N.Heap{a, x}, i), Ro.Handle.put(Ro.Handle{root, N.Slices.of(~T.Bytes(), ~Nil{}, ss, N.Heap{c, y})}, bs)):
  +j: H.Input = To.Put.slices(ss, N.Heap{a, x}, i)
  +ds: T.Bytes() = Ro.Slices.put(N.Slices.of(~T.Bytes(), ~Nil{}, ss, N.Heap{c, y}), bs)
  %Equal.sym(Nat, List.length(&2, Ro.Slice<T.Bytes()>, N.Slices.of(~T.Bytes(), ~Nil{}, ss, N.Heap{c, y})), List.length(&2, Sl(), ss), slices.len(ss, N.Heap{c, y})) : Gives(w, To.Put.handle(Ro.Handle{root, ss}, N.Heap{a, x}, i), Ro.Name.put(root, Fi.Field.put(_, ds)))
  num(U32.to_nat(root), w, To.Put.num(List.length(&2, Sl(), ss), j), Fi.Field.put(List.length(&2, Sl(), ss), ds), num(List.length(&2, Sl(), ss), w, j, ds, slices(ss, w, a, x, c, y, i, bs, cells, there, h)))

def ticket(+k: Nat, +t: U32, +w: World, +i: H.Input, +bs: T.Bytes(), +h: Gives(w, i, bs)) -> Gives(w, To.Put.num(k, To.Put.name(t, i)), Fi.Field.put(k, Ro.Name.put(t, bs))):
  num(k, w, To.Put.name(t, i), Ro.Name.put(t, bs), num(U32.to_nat(t), w, i, bs, h))

def say(s: Ro.Say<L.Body>, +w: World, +a: L.Supply, +x: He.Rs(), +c: L.Supply, +y: He.Bs(), +i: H.Input, +bs: T.Bytes(), +cells: Cells(w, x, y), there: Fa.Say.is_there(s, N.Heap{c, y}), +h: Gives(w, i, bs)) ->
  Gives(w, To.Put.say(s, N.Heap{a, x}, i), Ro.Say.put(N.Say.of(~T.Bytes(), ~Nil{}, s, N.Heap{c, y}), bs)):
  match s there:
    case Ro.Say.begin{+b} at: num(1n, w, To.Put.body(b, N.Heap{a, x}, i), Ro.Bytes.put(N.Body.of(~T.Bytes(), ~Nil{}, N.Heap{c, y}, b), bs), bodied(w, b, a, x, c, y, i, bs, cells, at, h))
    case Ro.Say.response{+b} at: num(2n, w, To.Put.body(b, N.Heap{a, x}, i), Ro.Bytes.put(N.Body.of(~T.Bytes(), ~Nil{}, N.Heap{c, y}, b), bs), bodied(w, b, a, x, c, y, i, bs, cells, at, h))
    case Ro.Say.submit{+t, Ro.Handle{+root, +ss}} at:
      +j: H.Input = To.Put.handle(Ro.Handle{root, ss}, N.Heap{a, x}, i)
      +ds: T.Bytes() = Ro.Handle.put(Ro.Handle{root, N.Slices.of(~T.Bytes(), ~Nil{}, ss, N.Heap{c, y})}, bs)
      ticket(3n, t, w, j, ds, handle(root, ss, w, a, x, c, y, i, bs, cells, at, h))
    case Ro.Say.value{+t, Ro.Handle{+root, +ss}} at:
      +j: H.Input = To.Put.handle(Ro.Handle{root, ss}, N.Heap{a, x}, i)
      +ds: T.Bytes() = Ro.Handle.put(Ro.Handle{root, N.Slices.of(~T.Bytes(), ~Nil{}, ss, N.Heap{c, y})}, bs)
      ticket(7n, t, w, j, ds, handle(root, ss, w, a, x, c, y, i, bs, cells, at, h))
    case Ro.Say.cancel{+t} _: ticket(4n, t, w, i, bs, h)
    case Ro.Say.local{+t} _: ticket(6n, t, w, i, bs, h)
    case Ro.Say.evict{+cs} _: num(9n, w, To.Put.list(cs, i), Ro.Names.list(cs, bs), list(cs, w, i, bs, h))
    case Ro.Say.welcome{+yes} _: num(Bool.pick(Nat, yes, 11n, 12n), w, i, bs, h)

# LEMMA
def row(ss: List<&2, Ro.Say<L.Body>>, +w: World, +a: L.Supply, +x: He.Rs(), +c: L.Supply, +y: He.Bs(), +cells: Cells(w, x, y), there: Fa.Says.are_there(ss, N.Heap{c, y})) ->
  Gives(w, To.Put.row(ss, N.Heap{a, x}), Ro.Says.bytes(N.Says.of(~T.Bytes(), ~Nil{}, ss, N.Heap{c, y}))):
  match ss there:
    case Nil{} _: num(0n, w, H.Input.end{}, Nil{}, end(w))
    case Con{+s, +rest} Tuple{one, more}: say(s, w, a, x, c, y, To.Put.row(rest, N.Heap{a, x}), Ro.Says.bytes(N.Says.of(~T.Bytes(), ~Nil{}, rest, N.Heap{c, y})), cells, one, row(rest, w, a, x, c, y, cells, more))
