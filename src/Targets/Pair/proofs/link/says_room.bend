# There was room
# ==============
#
# The law of says.bend asks for a free number at each point of the row. The step only looks at its end: a supply that is not full there was not full before.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./supply.bend as Su
import ./grows.bend as Gr
import ./grows_bodies.bend as Gb
import ./says_law.bend as Sl
import ./says_one.bend as On
import ./says_row.bend as Sw
import ./says_two.bend as Tw

# the numbers of the bodies after some commands, and after some blocks
def left(x: On.Said()) -> L.Supply:
  Gb.names(T.Bytes(), Gb.Says.heap(T.Bytes(), x))

def left.blocks(x: Ne.Slices<T.Bytes()>) -> L.Supply:
  Gb.names(T.Bytes(), Gb.Slices.heap(T.Bytes(), x))

def rows(ss: Sl.Row(), x: On.Said()) -> On.Said():
  Ne.Says.name(~T.Bytes(), ~Ro.size, ss, x)

# One command
# -----------

def bodies(ss: Tw.Row(), +names: L.Supply, +b: L.Dict(T.Bytes()), +rev: List<&2, Ro.Slice<L.Body>>, +no: Su.Fa(L.Supply.is_full(left.blocks(Ne.Slices.name(~T.Bytes(), ~Ro.size, ss, Ne.Slices{Ne.Heap{names, b}, rev}))))) -> Sl.Bodies(ss, names):
  match ss:
    case Nil{}:
      Unit{}
    case Con{Ro.Slice{+k, +kids, +bs}, +rest}:
      +n = {L.Supply.next(names) : U32}
      Tuple{Su.since.not(names, left.blocks(Ne.Slices.name(~T.Bytes(), ~Ro.size, Con{Ro.Slice{k, kids, bs}, rest}, Ne.Slices{Ne.Heap{names, b}, rev})), Gb.slices(~T.Bytes(), ~Ro.size, Con{Ro.Slice{k, kids, bs}, rest}, Ne.Slices{Ne.Heap{names, b}, rev}), no),
        bodies(rest, L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, n, bs), Con{Ro.Slice{k, kids, L.Body{n, Ro.size(bs)}}, rev}, no)}

def by.left(x: Ne.Slices<T.Bytes()>, -f: List<&2, Ro.Slice<L.Body>> -> Ro.Say<L.Body>) -> {left(Ne.Says.by(T.Bytes(), x, Nil{}, f)) == left.blocks(x) : L.Supply}:
  match x:
    case Ne.Slices{_, _}:
      {==}

def at(s: Ro.Say<T.Bytes()>, +names: L.Supply, +b: L.Dict(T.Bytes()), +l: L.Link, no: Su.Fa(L.Supply.is_full(left(On.named(s, names, b)))), nl: Su.Fa(L.Link.is_full(l))) -> Sl.Room.at(s, names, l):
  match s:
    case Ro.Say.begin{_}:
      Su.since.not(names, L.Supply.take(names), Su.since.take(names), no)
    case Ro.Say.response{_}:
      Su.since.not(names, L.Supply.take(names), Su.since.take(names), no)
    case Ro.Say.submit{+c, Ro.Handle{+root, +ss}}:
      Tuple{bodies(ss, names, b, Nil{}, (%by.left(Tw.named(ss, names, b), xs => Ro.Say.submit{c, Ro.Handle{root, xs}}) : Su.Fa(L.Supply.is_full(_)); no)), nl}
    case Ro.Say.value{+c, Ro.Handle{+root, +ss}}:
      bodies(ss, names, b, Nil{}, (%by.left(Tw.named(ss, names, b), xs => Ro.Say.value{c, Ro.Handle{root, xs}}) : Su.Fa(L.Supply.is_full(_)); no))
    case Ro.Say.cancel{_}:
      Unit{}
    case Ro.Say.local{_}:
      Unit{}
    case Ro.Say.evict{_}:
      Unit{}
    case Ro.Say.welcome{_}:
      Unit{}

# a command has one name
def Single(x: On.Said()) -> Data:
  match x:
    case Ne.Says{Ne.Heap{_, _}, Con{_, Nil{}}}:
      Unit
    case Ne.Says{Ne.Heap{_, _}, Nil{}}:
      Empty
    case Ne.Says{Ne.Heap{_, _}, Con{_, Con{_, _}}}:
      Empty

def single.by(x: Ne.Slices<T.Bytes()>, -f: List<&2, Ro.Slice<L.Body>> -> Ro.Say<L.Body>) -> Single(Ne.Says.by(T.Bytes(), x, Nil{}, f)):
  match x:
    case Ne.Slices{Ne.Heap{_, _}, _}:
      Unit{}

def single(s: Ro.Say<T.Bytes()>, +names: L.Supply, +b: L.Dict(T.Bytes())) -> Single(On.named(s, names, b)):
  match s:
    case Ro.Say.begin{_}:
      Unit{}
    case Ro.Say.response{_}:
      Unit{}
    case Ro.Say.submit{+c, Ro.Handle{+root, +ss}}:
      single.by(Tw.named(ss, names, b), xs => Ro.Say.submit{c, Ro.Handle{root, xs}})
    case Ro.Say.value{+c, Ro.Handle{+root, +ss}}:
      single.by(Tw.named(ss, names, b), xs => Ro.Say.value{c, Ro.Handle{root, xs}})
    case Ro.Say.cancel{_}:
      Unit{}
    case Ro.Say.local{_}:
      Unit{}
    case Ro.Say.evict{_}:
      Unit{}
    case Ro.Say.welcome{_}:
      Unit{}

def left.tail(x: On.Said(), -rev: Sw.Puts()) -> {left(Sw.tail(x, rev)) == left(x) : L.Supply}:
  match x:
    case Ne.Says{_, _}:
      {==}

# A row
# -----

# x: the row with its names, l0: the link before it
def Ends(x: On.Said(), +l0: L.Link) -> Data:
  K.P2(Su.Fa(L.Supply.is_full(left(x))), Su.Fa(L.Link.is_full(Sl.said(x, l0))))

def Roomy(+ss: Sl.Row(), +names: L.Supply, +b: L.Dict(T.Bytes()), +l: L.Link, x: On.Said(), +l0: L.Link) -> Data:
  K.P2(Sl.Room(ss, Ne.Heap{names, b}, l), Gr.On(l, Sl.said(x, l0)))

def after(+l: L.Link, +l1: L.Link, +m: L.Link, -Q: Data, h: Gr.On(l, l1), p: K.P2(Q, Gr.On(l1, m))) -> K.P2(Q, Gr.On(l, m)):
  match p:
    case Tuple{q, g}:
      Tuple{q, Gr.then(l, l1, m, h, g)}

def next(x: On.Said(), +rest: Sl.Row(), +rev: Sw.Puts(), +l0: L.Link, +l: L.Link, +el: Sw.So.far(rev, l0, l), hx: Single(x), +e: Ends(rows(rest, Sw.tail(x, rev)), l0),
  ih: @+rev: Sw.Puts() -> @+names: L.Supply -> @+b: L.Dict(T.Bytes()) -> @+l: L.Link -> Sw.So.far(rev, l0, l) -> Ends(rows(rest, Ne.Says{Ne.Heap{names, b}, rev}), l0) -> Roomy(rest, names, b, l, rows(rest, Ne.Says{Ne.Heap{names, b}, rev}), l0)) ->
  K.P2(Sl.Room(rest, Sl.heap.of(x), Sl.said(x, l)), Gr.On(l, Sl.said(rows(rest, Sw.tail(x, rev)), l0))):
  match x:
    case Ne.Says{Ne.Heap{+n1, +b1}, Con{+s1, Nil{}}}:
      +l1 = {L.Link.say(s1, l) : L.Link}
      +z = {rows(rest, Ne.Says{Ne.Heap{n1, b1}, Con{s1, rev}}) : On.Said()}
      after(l, l1, Sl.said(z, l0), Sl.Room(rest, Ne.Heap{n1, b1}, l1), Gr.say(s1, l), ih(Con{s1, rev})(n1)(b1)(l1)(Sw.far.next(rev, s1, l0, l, el))(e))
    case Ne.Says{Ne.Heap{+n1, +b1}, Nil{}}:
      Empty.absurd(K.P2(Sl.Room(rest, Ne.Heap{n1, b1}, l), Gr.On(l, Sl.said(rows(rest, Sw.tail(Ne.Says{Ne.Heap{n1, b1}, Nil{}}, rev)), l0))), hx)
    case Ne.Says{Ne.Heap{+n1, +b1}, Con{+s1, Con{+s2, +ss}}}:
      Empty.absurd(K.P2(Sl.Room(rest, Ne.Heap{n1, b1}, Sl.said(Ne.Says{Ne.Heap{n1, b1}, Con{s1, Con{s2, ss}}}, l)), Gr.On(l, Sl.said(rows(rest, Sw.tail(Ne.Says{Ne.Heap{n1, b1}, Con{s1, Con{s2, ss}}}, rev)), l0))), hx)

def join(+s: Ro.Say<T.Bytes()>, +names: L.Supply, +b: L.Dict(T.Bytes()), +l: L.Link, -Q: Data, +rest: Sl.Row(), +rev: Sw.Puts(), +l0: L.Link, +e: Ends(rows(rest, Sw.tail(On.named(s, names, b), rev)), l0), p: K.P2(Q, Gr.On(l, Sl.said(rows(rest, Sw.tail(On.named(s, names, b), rev)), l0)))) ->
  K.P2(K.P2(Sl.Room.at(s, names, l), Q), Gr.On(l, Sl.said(rows(rest, Sw.tail(On.named(s, names, b), rev)), l0))):
  match e p:
    case Tuple{+nb, +nl} Tuple{q, +g}:
      +x = {On.named(s, names, b) : On.Said()}
      +y = {Sw.tail(x, rev) : On.Said()}
      Tuple{Tuple{at(s, names, b, l, (%left.tail(x, rev) : Su.Fa(L.Supply.is_full(_)); Su.since.not(left(y), left(rows(rest, y)), Gb.says(~T.Bytes(), ~Ro.size, rest, y), nb)), Gr.not_full(l, Sl.said(rows(rest, y), l0), g, nl)), q}, g}

def all(ss: Sl.Row(), +l0: L.Link, +rev: Sw.Puts(), +names: L.Supply, +b: L.Dict(T.Bytes()), +l: L.Link, +el: Sw.So.far(rev, l0, l), +e: Ends(rows(ss, Ne.Says{Ne.Heap{names, b}, rev}), l0)) -> Roomy(ss, names, b, l, rows(ss, Ne.Says{Ne.Heap{names, b}, rev}), l0):
  match ss:
    case Nil{}:
      %Equal.sym(L.Link, L.Link.says(List.reverse(&2, Ro.Say<L.Body>, rev), l0), l, el) : K.P2(Unit, Gr.On(l, _))
      Tuple{Unit{}, Gr.self(l)}
    case Con{+s, +rest}:
      +x = {On.named(s, names, b) : On.Said()}
      +nt = {Sw.name.tail(s, names, b, rev) : {Ne.Say.name(~T.Bytes(), ~Ro.size, s, Ne.Says{Ne.Heap{names, b}, rev}) == Sw.tail(x, rev) : On.Said()}}
      +e1 = {(%nt : Ends(rows(rest, _), l0); e) : Ends(rows(rest, Sw.tail(x, rev)), l0)}
      %Equal.sym(On.Said(), Ne.Say.name(~T.Bytes(), ~Ro.size, s, Ne.Says{Ne.Heap{names, b}, rev}), Sw.tail(x, rev), nt) : K.P2(K.P2(Sl.Room.at(s, names, l), Sl.Room(rest, Sl.heap.of(x), Sl.said(x, l))), Gr.On(l, Sl.said(rows(rest, _), l0)))
      join(s, names, b, l, Sl.Room(rest, Sl.heap.of(x), Sl.said(x, l)), rest, rev, l0, e1, next(x, rest, rev, l0, l, el, single(s, names, b), e1, +rev1 => +n1 => +b1 => +l1 => h1 => h2 => all(rest, l0, rev1, n1, b1, l1, h1, h2)))

# LAW: when neither the heap nor the link is full after the row, there was room at each point of it
def room(+ss: Sl.Row(), +names: L.Supply, +b: L.Dict(T.Bytes()), +l: L.Link, +e: Ends(rows(ss, Ne.Says{Ne.Heap{names, b}, Nil{}}), l)) -> Sl.Room(ss, Ne.Heap{names, b}, l):
  K.p2.fst(Sl.Room(ss, Ne.Heap{names, b}, l), Gr.On(l, Sl.said(rows(ss, Ne.Says{Ne.Heap{names, b}, Nil{}}), l)), all(ss, l, Nil{}, names, b, l, {==}, e))
