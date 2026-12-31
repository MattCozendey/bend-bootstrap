# Two links that the clauses can not tell apart
# =============================================
#
# No clause asks how many calls a side runs, which nodes it may give up, how many users a node has, or anything else of the link but its calls, sides, nodes and main.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge

# what the clauses see of a side
def bare(s: L.Side) -> L.Side:
  match s:
    case L.Side{view, keys, open, work, _, wait, awaits, near, _, user, first, news, runs, is_dead}:
      L.Side{view, keys, open, work, 0n, wait, awaits, near, Nil{}, user, first, news, runs, is_dead}

def Same.sides(-l: L.Link, -m: L.Link) -> Data:
  W.Sides(v => {bare(L.Link.side(m, v)) == bare(L.Link.side(l, v)) : L.Side})

def Same.nodes(-l: L.Link, -m: L.Link) -> Data:
  Ev.Every(j => {I.l.node(m, j) == I.l.node(l, j) : Bool})

def Same.kids(-l: L.Link, -m: L.Link) -> Data:
  Ev.Every(j => Ev.Every(k => {I.l.kid(m, j, k) == I.l.kid(l, j, k) : Bool}))

# m looks as l
def Alike(-l: L.Link, -m: L.Link) -> Data:
  K.P2({L.Link.main(m) == L.Link.main(l) : Bool}, K.P2({L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, K.P2(Same.sides(l, m), K.P2(Same.nodes(l, m), Same.kids(l, m)))))

def main.of(-l: L.Link, -m: L.Link, h: Alike(l, m)) -> {L.Link.main(m) == L.Link.main(l) : Bool}:
  match h:
    case Tuple{a, _}:
      a

def calls.of(-l: L.Link, -m: L.Link, h: Alike(l, m)) -> {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}:
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def sides.of(-l: L.Link, -m: L.Link, h: Alike(l, m)) -> Same.sides(l, m):
  match h:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

def node.of(-l: L.Link, -m: L.Link, h: Alike(l, m), j: U32) -> {I.l.node(m, j) == I.l.node(l, j) : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}:
      Ev.out(i => {I.l.node(m, i) == I.l.node(l, i) : Bool}, a, j)

def kid.of(-l: L.Link, -m: L.Link, h: Alike(l, m), +j: U32, k: U32) -> {I.l.kid(m, j, k) == I.l.kid(l, j, k) : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, a}}}}:
      Ev.out(i => {I.l.kid(m, j, i) == I.l.kid(l, j, i) : Bool}, Ev.out(e => Ev.Every(i => {I.l.kid(m, e, i) == I.l.kid(l, e, i) : Bool}), a, j), k)

# a question that does not see the rest of the side
def side.of(-l: L.Link, -m: L.Link, h: Alike(l, m), v: L.Who, -q: L.Side -> Bool, e: {q(L.Link.side(m, v)) == q(bare(L.Link.side(m, v))) : Bool}, f: {q(L.Link.side(l, v)) == q(bare(L.Link.side(l, v))) : Bool}) ->
  {q(L.Link.side(m, v)) == q(L.Link.side(l, v)) : Bool}:
  Equal.trans(Bool, q(L.Link.side(m, v)), q(bare(L.Link.side(m, v))), q(L.Link.side(l, v)), e,
    Equal.trans(Bool, q(bare(L.Link.side(m, v))), q(bare(L.Link.side(l, v))), q(L.Link.side(l, v)),
      Equal.cong(L.Side, Bool, z => q(z), bare(L.Link.side(m, v)), bare(L.Link.side(l, v)), Ge.side(w => {bare(L.Link.side(m, w)) == bare(L.Link.side(l, w)) : L.Side}, sides.of(l, m, h), v)),
      Equal.sym(Bool, q(L.Link.side(l, v)), q(bare(L.Link.side(l, v))), f)))

# Each question
# -------------

def see.Tk(s: L.Side, -k: U32, -j: U32) -> {I.is_at(Tr.Tree.get(~U32, L.Side.open(s), k), j) == I.is_at(Tr.Tree.get(~U32, L.Side.open(bare(s)), k), j) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.Wk(s: L.Side, -k: U32) -> {L.Dict.has(~Unit, L.Side.work(s), k) == L.Dict.has(~Unit, L.Side.work(bare(s)), k) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.Nr(s: L.Side, -k: U32) -> {L.Dict.has(~Unit, L.Side.near(s), k) == L.Dict.has(~Unit, L.Side.near(bare(s)), k) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.Aws(s: L.Side, -k: U32) -> {L.Dict.has(~Unit, L.Side.awaits(s), k) == L.Dict.has(~Unit, L.Side.awaits(bare(s)), k) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.Fs(s: L.Side, -k: U32) -> {I.has(L.Side.first(s), k) == I.has(L.Side.first(bare(s)), k) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.Qa(s: L.Side, -k: U32) -> {I.in_queue(I.answers(L.Side.news(s)), k) == I.in_queue(I.answers(L.Side.news(bare(s))), k) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.Qs(s: L.Side, -k: U32) -> {I.in_queue(I.submits(L.Side.news(s)), k) == I.in_queue(I.submits(L.Side.news(bare(s))), k) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.Qc(s: L.Side, -k: U32) -> {I.in_queue(I.cancels(L.Side.news(s)), k) == I.in_queue(I.cancels(L.Side.news(bare(s))), k) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.D(s: L.Side) -> {L.Side.is_dead(s) == L.Side.is_dead(bare(s)) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.Rn(s: L.Side) -> {L.Side.runs(s) == L.Side.runs(bare(s)) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.Nm(s: L.Side, -k: U32) -> {I.has(I.Wait.names(L.Side.wait(s)), k) == I.has(I.Wait.names(L.Side.wait(bare(s))), k) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.Wak(s: L.Side, -k: U32) -> {I.has(I.Wait.wakes(L.Side.wait(s)), k) == I.has(I.Wait.wakes(L.Side.wait(bare(s))), k) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.Wu(s: L.Side) -> {I.is_user(L.Side.wait(s)) == I.is_user(L.Side.wait(bare(s))) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.Wd(s: L.Side) -> {Maybe.is_some(&2, Ro.Say<L.Body>, L.Side.user(s)) == Maybe.is_some(&2, Ro.Say<L.Body>, L.Side.user(bare(s))) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.Ce(s: L.Side, -k: U32, -j: U32) -> {I.is_at(Tr.Tree.get(~U32, L.View.cells(L.Side.view(s)), k), j) == I.is_at(Tr.Tree.get(~U32, L.View.cells(L.Side.view(bare(s))), k), j) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.Ha(s: L.Side, -k: U32, -j: U32) -> {I.is_at(Tr.Tree.get(~U32, L.View.has(L.Side.view(s)), k), j) == I.is_at(Tr.Tree.get(~U32, L.View.has(L.Side.view(bare(s))), k), j) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.Ky(s: L.Side, -k: U32, -j: U32) -> {I.is_at(Tr.Tree.get(~U32, L.Side.keys(s), k), j) == I.is_at(Tr.Tree.get(~U32, L.Side.keys(bare(s)), k), j) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
