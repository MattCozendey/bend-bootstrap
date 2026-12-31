# All that a side hears, with the bodies in the heap
# ==================================================
#
# Written from sizes_row.bend, for Th.Body.there.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./sizes.bend as Sz
import ./there.bend as Th
import ./turns.bend as Tu
import ./lessens.bend as Le0
import ./there_tally.bend as Ta
import ./there_row.bend as Tw

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Heard() -> Data:
  Maybe<&2, Ro.Say<L.Body>>

def words(u: Heard()) -> Ta.Puts():
  match u:
    case Some{s}:
      [L.Put.say{s}]
    case None{}:
      Nil{}

def said(l: L.Link, -ns: L.Us()) -> {Le0.still(L.Link.gone_too(l, ns)) == Le0.still(l) : Le0.Still}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def said.calls(l: L.Link, -ns: L.Us()) -> {L.Link.calls(l) == L.Link.calls(L.Link.gone_too(l, ns)) : Tu.Calls()}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def Begin(+l: L.Link, +cap: Nat, u: Heard()) -> Ta.Start:
  Ta.Start{Le0.still(l), cap, Sz.turns(l), words(u)}

def user(u: Heard(), +l: L.Link, +m: L.Link, +cap: Nat, -o: Bool, -h: Sz.Heap(), d: Le0.Down(l, m)) -> Ta.Tally(h, Begin(l, cap, u), L.Line.user(L.Line{m, Nil{}, cap, o}, u)):
  match u d:
    case Some{+s} Tuple{e, g}:
      +ns = {L.Say.body(s) : L.Us()}
      Tuple{Equal.trans(Le0.Still, Le0.still(L.Link.gone_too(m, ns)), Le0.still(m), Le0.still(l), said(m, ns), e), Tuple{K.le.refl(cap), Tuple{(%said.calls(m, ns) : Le(I.sum(~L.Call, ~Sz.Call.turns, _, 0), Sz.turns(l)); Tu.total.le(L.Link.calls(m), L.Link.calls(l), g)), Tuple{{==}, Tuple{Unit{}, Unit{}}}}}}
    case None{} Tuple{e, g}:
      Tuple{e, Tuple{K.le.refl(cap), Tuple{Tu.total.le(L.Link.calls(m), L.Link.calls(l), g), Tuple{{==}, Unit{}}}}}

def line(+l: L.Link, +w: L.Who, +cap: Nat, +o: Bool, -h: Sz.Heap(), f: Th.Shapes.there(h, l)) -> Ta.Tally(h, Begin(l, cap, L.Side.user(L.Link.side(l, w))), L.Link.line(w, L.Line{l, Nil{}, cap, o})):
  +s = {L.Link.side(l, w) : L.Side}
  +m = {L.Link.set(l, w, L.Side.unheard(s)) : L.Link}
  Tw.line(Begin(l, cap, L.Side.user(s)), w, L.Line{l, Nil{}, cap, o}, h, f, user(L.Side.user(s), l, m, cap, o, h, Le0.set(l, w, L.Side.unheard(s), Le0.unheard(s))))
