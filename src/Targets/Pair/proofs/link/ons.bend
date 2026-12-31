# A full supply stays full, as a property that each step keeps
# ===========================================================
#
# On of grows.bend, from a link v at the start of the step. Written by ons.py out of the files falls_*.bend, with this in the place of falls.bend.

import Base
import ../../role.bend as Ro
import ../../link.bend as L
import ./supply.bend as Su
import ./grows.bend as Gr

def right(-v: L.Link, -l: L.Link, -m: L.Link, a: Gr.On(v, m)) -> Gr.On(v, m):
  a

def down(+v: L.Link, +l: L.Link, +m: L.Link, h: Gr.On(v, l), d: Gr.On(l, m)) -> Gr.On(v, m):
  Gr.then(v, l, m, h, d)

def set(+v: L.Link, +l: L.Link, +w: L.Who, +s: L.Side, h: Gr.On(v, l)) -> Gr.On(v, L.Link.set(l, w, s)):
  Gr.then(v, l, L.Link.set(l, w, s), h, Gr.set(l, w, s))

def answer(+v: L.Link, +l: L.Link, +c: U32, +a: L.Answer, h: Gr.On(v, l)) -> Gr.On(v, L.Link.answer(l, c, a)):
  Gr.then(v, l, L.Link.answer(l, c, a), h, Gr.answer(l, c, a))

def tidy(+v: L.Link, +l: L.Link, +c: U32, h: Gr.On(v, l)) -> Gr.On(v, L.Link.tidy(l, c)):
  Gr.then(v, l, L.Link.tidy(l, c), h, Gr.tidy(l, c))

def free(+v: L.Link, +l: L.Link, +c: U32, h: Gr.On(v, l)) -> Gr.On(v, L.Link.free(l, c)):
  Gr.then(v, l, L.Link.free(l, c), h, Gr.free(l, c))

def close(+v: L.Link, +l: L.Link, +c: U32, h: Gr.On(v, l)) -> Gr.On(v, L.Link.close(l, c)):
  Gr.then(v, l, L.Link.close(l, c), h, Gr.close(l, c))

def over(+v: L.Link, +l: L.Link, +c: U32, h: Gr.On(v, l)) -> Gr.On(v, L.Link.over(l, c)):
  Gr.then(v, l, L.Link.over(l, c), h, Gr.over(l, c))

def ended(+v: L.Link, +l: L.Link, +c: U32, +a: L.Answer, h: Gr.On(v, l)) -> Gr.On(v, L.Link.ended(l, c, a)):
  Gr.then(v, l, L.Link.ended(l, c, a), h, Gr.ended(l, c, a))

def stop_all(+v: L.Link, +l: L.Link, +cs: L.Us(), h: Gr.On(v, l)) -> Gr.On(v, L.Link.stop_all(l, cs)):
  Gr.then(v, l, L.Link.stop_all(l, cs), h, Gr.stop_all(l, cs))

def close_all(+cs: L.Us(), +v: L.Link, +l: L.Link, h: Gr.On(v, l)) -> Gr.On(v, L.Link.close_all(cs, l)):
  Gr.then(v, l, L.Link.close_all(cs, l), h, Gr.close_all(cs, l))

def lose_all(+cs: L.Us(), +v: L.Link, +l: L.Link, h: Gr.On(v, l)) -> Gr.On(v, L.Link.lose_all(cs, l)):
  Gr.then(v, l, L.Link.lose_all(cs, l), h, Gr.lose_all(cs, l))

def away(w: L.Who, root: Maybe<&2, U32>, +l: L.Link, +c: U32) -> Gr.On(l, L.Link.away(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      Gr.edit(l, r, (+x) => L.Call.with_away(x, L.Marks.add(L.Call.away(x), c)))
    case L.Who.out{} None{}:
      Gr.self(l)
    case L.Who.one{} _:
      Gr.self(l)
    case L.Who.two{} _:
      Gr.self(l)

def bury(x: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> Gr.On(l, L.Link.bury(x, l, n)):
  match x l:
    case Some{L.Shape{_, _, _}} L.Link{_, _, _, +names, _, _, _, _, _, _, _, _, _, _}:
      Su.since.self(names)
    case None{} L.Link{_, _, _, +names, _, _, _, _, _, _, _, _, _, _}:
      Su.since.self(names)

def gone_too(l: L.Link, -ns: L.Us()) -> Gr.On(l, L.Link.gone_too(l, ns)):
  match l:
    case L.Link{_, _, _, +names, _, _, _, _, _, _, _, _, _, _}:
      Su.since.self(names)

def ask_said(l: L.Link) -> Gr.On(l, L.Link.ask_said(l)):
  match l:
    case L.Link{_, _, _, +names, _, _, _, _, _, _, _, _, _, _}:
      Su.since.self(names)

def Loose.link(x: L.Loose) -> L.Link:
  match x:
    case L.Loose{l, _}:
      l

def next_loose(l: L.Link) -> Gr.On(l, Loose.link(L.Link.next_loose(l))):
  match l:
    case L.Link{_, _, _, +names, _, _, _, _, _, _, _, _, Nil{}, _}:
      Su.since.self(names)
    case L.Link{_, _, _, +names, _, _, _, _, _, _, _, _, Con{_, _}, _}:
      Su.since.self(names)
