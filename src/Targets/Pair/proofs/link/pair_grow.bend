# The heap grows with the message of a role
# =========================================
#
# Each body that was there is there still, with the same bytes.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./every.bend as Ev
import ./notes.bend as Nn
import ./supply.bend as Su9
import ./told_state.bend as S9
import ./told_law.bend as Tl9
import ./told_heap.bend as Th9
def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Bs() -> Data:
  L.Dict(T.Bytes())

def Rev() -> Data:
  List<&2, L.Part>

def P.names(x: Ne.Parts<T.Bytes()>) -> L.Supply:
  match x:
    case Ne.Parts{Ne.Heap{names, _}, _}:
      names

def InHeap(-b: Bs(), h: Ne.Heap<T.Bytes()>) -> Data:
  match h:
    case Ne.Heap{_, c}:
      S9.Fewer(b, c)

def InParts(-b: Bs(), x: Ne.Parts<T.Bytes()>) -> Data:
  match x:
    case Ne.Parts{h, _}:
      InHeap(b, h)

# LAW: the heap after the message
def InNow(-b: Bs(), x: Tl9.Now) -> Data:
  match x:
    case Tl9.Now{_, h}:
      InHeap(b, h)

def since(ps: List<&2, Tl9.Piece>, +names: L.Supply, +b: Bs(), +rev: Rev()) -> Su9.Since(names, P.names(Tl9.parts(ps, Ne.Parts{Ne.Heap{names, b}, rev}))):
  match ps:
    case Nil{}:
      Su9.since.self(names)
    case Con{Tl9.Piece{Ro.Entry.retire{+k}, _}, +rest}:
      since(rest, names, b, Con{L.Part.retire{k}, rev})
    case Con{Tl9.Piece{Ro.Entry.block{Ro.Spot{_, +n}, +k, +kids}, +bs}, +rest}:
      +at = {L.Supply.next(names) : U32}
      +c = {Tr.Tree.add(~T.Bytes(), b, at, Tl9.bytes(bs)) : Bs()}
      +r2 = {Con{L.Part.block{Ro.Slice{k, kids, L.Body{at, n}}}, rev} : Rev()}
      Su9.since.then(names, L.Supply.take(names), P.names(Tl9.parts(rest, Ne.Parts{Ne.Heap{L.Supply.take(names), c}, r2})), Su9.since.take(names), since(rest, L.Supply.take(names), c, r2))

def gone(-A: Data, m: Maybe<&2, A>, h: Su9.Fa(Maybe.is_some(&2, A, m))) -> {m == None{} : Maybe<&2, A>}:
  match m h:
    case None{} _:
      {==}
    case Some{_} e:
      K.ft({m == None{} : Maybe<&2, A>}, e)

# one body more
def add(+b0: Bs(), +names: L.Supply, +b: Bs(), +x: T.Bytes(), +f: Su9.Free(~T.Bytes(), names, b), no: Su9.Fa(L.Supply.is_full(names)), g: S9.Fewer(b0, b)) ->
  K.P2(Su9.Free(~T.Bytes(), L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, L.Supply.next(names), x)), S9.Fewer(b0, Tr.Tree.add(~T.Bytes(), b, L.Supply.next(names), x))):
  +n = {L.Supply.next(names) : U32}
  Tuple{Su9.take(~T.Bytes(), names, b, x, f, Su9.not_full(~T.Bytes(), names, b, f, no)), Ev.in(~S9.Heaps, ~S9.bytes.know, ~S9.bytes.goal, ~S9.bytes.each, S9.Heaps{b0, b, Tr.Tree.add(~T.Bytes(), b, n, x)}, Tuple{g, Th9.more(b, n, x, gone(T.Bytes(), Tr.Tree.get(~T.Bytes(), b, n), Su9.next(~T.Bytes(), names, b, f)))})}

def parts(ps: List<&2, Tl9.Piece>, +b0: Bs(), +names: L.Supply, +b: Bs(), +rev: Rev(), +no: Su9.Fa(L.Supply.is_full(P.names(Tl9.parts(ps, Ne.Parts{Ne.Heap{names, b}, rev})))), h: K.P2(Su9.Free(~T.Bytes(), names, b), S9.Fewer(b0, b))) -> InParts(b0, Tl9.parts(ps, Ne.Parts{Ne.Heap{names, b}, rev})):
  match ps h:
    case Nil{} Tuple{_, g}:
      g
    case Con{Tl9.Piece{Ro.Entry.retire{+k}, _}, +rest} h:
      parts(rest, b0, names, b, Con{L.Part.retire{k}, rev}, no, h)
    case Con{Tl9.Piece{Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids}, +bs}, +rest} Tuple{+f, g}:
      +at = {L.Supply.next(names) : U32}
      +c = {Tr.Tree.add(~T.Bytes(), b, at, Tl9.bytes(bs)) : Bs()}
      +r2 = {Con{L.Part.block{Ro.Slice{k, kids, L.Body{at, n}}}, rev} : Rev()}
      parts(rest, b0, L.Supply.take(names), c, r2, no, add(b0, names, b, Tl9.bytes(bs), f, Su9.since.not(names, P.names(Tl9.parts(rest, Ne.Parts{Ne.Heap{L.Supply.take(names), c}, r2})), since(Con{Tl9.Piece{Ro.Entry.block{Ro.Spot{a, n}, k, kids}, bs}, rest}, names, b, rev), no), g))

def of.parts(x: Ne.Parts<T.Bytes()>, -b: Bs(), +l: L.Link, +w: L.Who, -ns: Nn.Notes(), -last: Ro.Last, -q: Maybe<&2, L.Body>, h: InParts(b, x)) -> InNow(b, Tl9.now.parts(x, l, w, ns, last, q)):
  match x h:
    case Ne.Parts{_, _} h:
      h

def room.parts(x: Ne.Parts<T.Bytes()>, +l: L.Link, +w: L.Who, -ns: Nn.Notes(), -last: Ro.Last, -q: Maybe<&2, L.Body>, h: Tl9.Room(Tl9.now.parts(x, l, w, ns, last, q))) -> Su9.Fa(L.Supply.is_full(P.names(x))):
  match x h:
    case Ne.Parts{Ne.Heap{_, _}, _} Tuple{_, n}:
      n

def all(+ps: List<&2, Tl9.Piece>, +b0: Bs(), +names: L.Supply, +b: Bs(), +l: L.Link, +w: L.Who, +ns: Nn.Notes(), +last: Ro.Last, +q: Maybe<&2, L.Body>, room: Tl9.Room(Tl9.now.parts(Tl9.parts(ps, Ne.Parts{Ne.Heap{names, b}, Nil{}}), l, w, ns, last, q)), h: K.P2(Su9.Free(~T.Bytes(), names, b), S9.Fewer(b0, b))) ->
  InNow(b0, Tl9.now.parts(Tl9.parts(ps, Ne.Parts{Ne.Heap{names, b}, Nil{}}), l, w, ns, last, q)):
  +x = {Tl9.parts(ps, Ne.Parts{Ne.Heap{names, b}, Nil{}}) : Ne.Parts<T.Bytes()>}
  of.parts(x, b0, l, w, ns, last, q, parts(ps, b0, names, b, Nil{}, room.parts(x, l, w, ns, last, q, room), h))

# LAW: a role says a message, and no body gets lost
def now(m: Tl9.Message, +l: L.Link, +w: L.Who, +names: L.Supply, +b: Bs(), +f: Su9.Free(~T.Bytes(), names, b), +room: Tl9.Room(Tl9.now(m, l, w, Ne.Heap{names, b}))) -> InNow(b, Tl9.now(m, l, w, Ne.Heap{names, b})):
  match m room:
    case Tl9.Message{+ps, +ns, Ro.Last.go{}, +q} +room:
      all(ps, b, names, b, l, w, ns, Ro.Last.go{}, None{}, room, Tuple{f, S9.fewer.self(b)})
    case Tl9.Message{+ps, +ns, Ro.Last.wait{+ts}, +q} +room:
      all(ps, b, names, b, l, w, ns, Ro.Last.wait{ts}, None{}, room, Tuple{f, S9.fewer.self(b)})
    case Tl9.Message{+ps, +ns, Ro.Last.ask{Ro.Spot{+a, +n}}, +q} +room:
      +at = {L.Supply.next(names) : U32}
      +c = {Tr.Tree.add(~T.Bytes(), b, at, Tl9.bytes(q)) : Bs()}
      +x = {Tl9.parts(ps, Ne.Parts{Ne.Heap{L.Supply.take(names), c}, Nil{}}) : Ne.Parts<T.Bytes()>}
      +last = {Ro.Last.ask{Ro.Spot{a, n}} : Ro.Last}
      +r = {Some{L.Body{at, n}} : Maybe<&2, L.Body>}
      all(ps, b, L.Supply.take(names), c, l, w, ns, last, r, room, add(b, names, b, Tl9.bytes(q), f, Su9.since.not(names, P.names(x), Su9.since.then(names, L.Supply.take(names), P.names(x), Su9.since.take(names), since(ps, L.Supply.take(names), c, Nil{})), room.parts(x, l, w, ns, last, r, room)), S9.fewer.self(b)))
