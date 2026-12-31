# The queues of a side that gets a row
# ====================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./atoms.bend as At
import ../../../../Shared/proofs/taut.bend as Tt

def none.Qa(s: L.Side, -k: U32) -> {I.in_queue(I.answers(L.Side.news(L.Side.unheard(s))), k) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def none.Qs(s: L.Side, -k: U32) -> {I.in_queue(I.submits(L.Side.news(L.Side.unheard(s))), k) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def none.Qc(s: L.Side, -k: U32) -> {I.in_queue(I.cancels(L.Side.news(L.Side.unheard(s))), k) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def none.Fs(s: L.Side, -k: U32) -> {I.has(L.Side.first(L.Side.unheard(s)), k) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def none.Wd(s: L.Side) -> {Maybe.is_some(&2, Ro.Say<L.Body>, L.Side.user(L.Side.unheard(s))) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def news.Qa(s: L.Side, -n: L.News, -k: U32) -> {I.in_queue(I.answers(L.Side.news(L.Side.with_news(s, n))), k) == I.in_queue(I.answers(n), k) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def news.Qs(s: L.Side, -n: L.News, -k: U32) -> {I.in_queue(I.submits(L.Side.news(L.Side.with_news(s, n))), k) == I.in_queue(I.submits(n), k) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def news.Qc(s: L.Side, -n: L.News, -k: U32) -> {I.in_queue(I.cancels(L.Side.news(L.Side.with_news(s, n))), k) == I.in_queue(I.cancels(n), k) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def runs(s: L.Side) -> {L.Side.runs(L.Side.with_runs(s, True{})) == True{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def near.new(w: L.Who, h: {Bool.not(L.Who.is_same(w, L.Who.out{})) == True{} : Bool}) -> {L.Runs.is_near(L.Runs.new{w}) == True{} : Bool}:
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      h

def near.is(w: L.Who) -> {Tt.same(L.Runs.is_near(L.Runs.new{w}), Bool.not(L.Who.is_same(w, L.Who.out{}))) == True{} : Bool}:
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      {==}

def near.at(w: L.Who, h: {Bool.not(L.Who.is_same(w, L.Who.out{})) == True{} : Bool}) -> {L.Runs.is_near(L.Runs.at{w}) == True{} : Bool}:
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      h

# with other calls to look at
def look.names(s: L.Side, -cs: L.Us(), -more: L.Us(), -j: U32) -> {I.has(I.Wait.names(L.Side.wait(L.Side.with_wait(s, L.Wait.named{cs, more}))), j) == I.has(cs, j) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def look.wakes(s: L.Side, -cs: L.Us(), -more: L.Us(), -j: U32) -> {I.has(I.Wait.wakes(L.Side.wait(L.Side.with_wait(s, L.Wait.named{cs, more}))), j) == I.has(more, j) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def look.user(s: L.Side, -cs: L.Us(), -more: L.Us()) -> {I.is_user(L.Side.wait(L.Side.with_wait(s, L.Wait.named{cs, more}))) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def look.same(+l: L.Link, +w: L.Who, +cs: L.Us(), +wake: L.Us(), +j: U32, h: {L.Side.wait(L.Link.side(l, w)) == L.Wait.named{cs, wake} : L.Wait}) -> {Tt.same(I.s.named(l, w, j), I.has(cs, j)) == True{} : Bool}:
  %Equal.sym(L.Wait, L.Side.wait(L.Link.side(l, w)), L.Wait.named{cs, wake}, h) : {Tt.same(I.has(I.Wait.names(_), j), I.has(cs, j)) == True{} : Bool}
  At.same.refl(I.has(cs, j))

def look.none(+l: L.Link, +w: L.Who, -cs: L.Us(), -wake: L.Us(), h: {L.Side.wait(L.Link.side(l, w)) == L.Wait.named{cs, wake} : L.Wait}) -> {Bool.not(I.s.waits_user(l, w)) == True{} : Bool}:
  %Equal.sym(L.Wait, L.Side.wait(L.Link.side(l, w)), L.Wait.named{cs, wake}, h) : {Bool.not(I.is_user(_)) == True{} : Bool}
  {==}
