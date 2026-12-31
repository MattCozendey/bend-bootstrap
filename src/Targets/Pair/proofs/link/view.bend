# The cells of a side, after one is given up or taken
# ===================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At

def cell(s: L.Side, -v: L.View, -c: U32, -k: U32) -> {I.is_at(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Side.with_view(s, v))), c), k) == I.is_at(Tr.Tree.get(~U32, L.View.cells(v), c), k) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def has(s: L.Side, -v: L.View, -n: U32, -k: U32) -> {I.is_at(Tr.Tree.get(~U32, L.View.has(L.Side.view(L.Side.with_view(s, v))), n), k) == I.is_at(Tr.Tree.get(~U32, L.View.has(v), n), k) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# v: the view without the cell k of the node n
def Cells(-l: L.Link, -w: L.Who, -v: L.View, -n: U32, -k: U32) -> Data:
  Ev.Every(c => Ev.Every(j => {I.is_at(Tr.Tree.get(~U32, L.View.cells(v), c), j) == Tt.pick(U32.is_eq(k, c), False{}, I.s.cell(l, w, c, j)) : Bool}))

def Haves(-l: L.Link, -w: L.Who, -v: L.View, -n: U32, -k: U32) -> Data:
  Ev.Every(c => Ev.Every(j => {I.is_at(Tr.Tree.get(~U32, L.View.has(v), c), j) == Tt.pick(U32.is_eq(n, c), False{}, I.s.has(l, w, c, j)) : Bool}))

def cells.at(+l: L.Link, +w: L.Who, +v: L.View, -n: U32, -k: U32, h: Cells(l, w, v, n, k), +c: U32, +j: U32) -> {I.is_at(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Side.with_view(L.Link.side(l, w), v))), c), j) == Tt.pick(U32.is_eq(k, c), False{}, I.s.cell(l, w, c, j)) : Bool}:
  Equal.trans(Bool, I.is_at(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Side.with_view(L.Link.side(l, w), v))), c), j), I.is_at(Tr.Tree.get(~U32, L.View.cells(v), c), j), Tt.pick(U32.is_eq(k, c), False{}, I.s.cell(l, w, c, j)), cell(L.Link.side(l, w), v, c, j),
    Ev.out(i => {I.is_at(Tr.Tree.get(~U32, L.View.cells(v), c), i) == Tt.pick(U32.is_eq(k, c), False{}, I.s.cell(l, w, c, i)) : Bool}, Ev.out(e => Ev.Every(i => {I.is_at(Tr.Tree.get(~U32, L.View.cells(v), e), i) == Tt.pick(U32.is_eq(k, e), False{}, I.s.cell(l, w, e, i)) : Bool}), h, c), j))

def haves.at(+l: L.Link, +w: L.Who, +v: L.View, -n: U32, -k: U32, h: Haves(l, w, v, n, k), +c: U32, +j: U32) -> {I.is_at(Tr.Tree.get(~U32, L.View.has(L.Side.view(L.Side.with_view(L.Link.side(l, w), v))), c), j) == Tt.pick(U32.is_eq(n, c), False{}, I.s.has(l, w, c, j)) : Bool}:
  Equal.trans(Bool, I.is_at(Tr.Tree.get(~U32, L.View.has(L.Side.view(L.Side.with_view(L.Link.side(l, w), v))), c), j), I.is_at(Tr.Tree.get(~U32, L.View.has(v), c), j), Tt.pick(U32.is_eq(n, c), False{}, I.s.has(l, w, c, j)), has(L.Link.side(l, w), v, c, j),
    Ev.out(i => {I.is_at(Tr.Tree.get(~U32, L.View.has(v), c), i) == Tt.pick(U32.is_eq(n, c), False{}, I.s.has(l, w, c, i)) : Bool}, Ev.out(e => Ev.Every(i => {I.is_at(Tr.Tree.get(~U32, L.View.has(v), e), i) == Tt.pick(U32.is_eq(n, e), False{}, I.s.has(l, w, e, i)) : Bool}), h, c), j))

def self(a: Bool) -> {Tt.so(a, a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# a cell has one node
def one.at(m: Maybe<&2, U32>, +a: U32, +j: U32, h: {I.is_at(m, a) == True{} : Bool}) -> {Tt.so(I.is_at(m, j), U32.is_eq(a, j)) == True{} : Bool}:
  match m:
    case Some{+u}:
      %Q.eq.of(u, a, h) : {Tt.so(U32.is_eq(u, j), U32.is_eq(_, j)) == True{} : Bool}
      self(U32.is_eq(u, j))
    case None{}:
      {==}

# v: the view with the cell k of the node n
# -----------------------------------------

def Celled(-l: L.Link, -w: L.Who, -v: L.View, -n: U32, -k: U32) -> Data:
  Ev.Every(c => Ev.Every(j => {I.is_at(Tr.Tree.get(~U32, L.View.cells(v), c), j) == Tt.pick(U32.is_eq(k, c), U32.is_eq(n, j), I.s.cell(l, w, c, j)) : Bool}))

def cells.in(+l: L.Link, +w: L.Who, +v: L.View, -n: U32, -k: U32, h: Celled(l, w, v, n, k), +c: U32, +j: U32) -> {I.is_at(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Side.with_view(L.Link.side(l, w), v))), c), j) == Tt.pick(U32.is_eq(k, c), U32.is_eq(n, j), I.s.cell(l, w, c, j)) : Bool}:
  Equal.trans(Bool, I.is_at(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Side.with_view(L.Link.side(l, w), v))), c), j), I.is_at(Tr.Tree.get(~U32, L.View.cells(v), c), j), Tt.pick(U32.is_eq(k, c), U32.is_eq(n, j), I.s.cell(l, w, c, j)), cell(L.Link.side(l, w), v, c, j),
    Ev.out(i => {I.is_at(Tr.Tree.get(~U32, L.View.cells(v), c), i) == Tt.pick(U32.is_eq(k, c), U32.is_eq(n, i), I.s.cell(l, w, c, i)) : Bool}, Ev.out(e => Ev.Every(i => {I.is_at(Tr.Tree.get(~U32, L.View.cells(v), e), i) == Tt.pick(U32.is_eq(k, e), U32.is_eq(n, i), I.s.cell(l, w, e, i)) : Bool}), h, c), j))

def Haved(-l: L.Link, -w: L.Who, -v: L.View, -n: U32, -k: U32) -> Data:
  Ev.Every(c => Ev.Every(j => {I.is_at(Tr.Tree.get(~U32, L.View.has(v), c), j) == Tt.pick(U32.is_eq(n, c), U32.is_eq(k, j), I.s.has(l, w, c, j)) : Bool}))

def haves.in(+l: L.Link, +w: L.Who, +v: L.View, -n: U32, -k: U32, h: Haved(l, w, v, n, k), +c: U32, +j: U32) -> {I.is_at(Tr.Tree.get(~U32, L.View.has(L.Side.view(L.Side.with_view(L.Link.side(l, w), v))), c), j) == Tt.pick(U32.is_eq(n, c), U32.is_eq(k, j), I.s.has(l, w, c, j)) : Bool}:
  Equal.trans(Bool, I.is_at(Tr.Tree.get(~U32, L.View.has(L.Side.view(L.Side.with_view(L.Link.side(l, w), v))), c), j), I.is_at(Tr.Tree.get(~U32, L.View.has(v), c), j), Tt.pick(U32.is_eq(n, c), U32.is_eq(k, j), I.s.has(l, w, c, j)), has(L.Link.side(l, w), v, c, j),
    Ev.out(i => {I.is_at(Tr.Tree.get(~U32, L.View.has(v), c), i) == Tt.pick(U32.is_eq(n, c), U32.is_eq(k, i), I.s.has(l, w, c, i)) : Bool}, Ev.out(e => Ev.Every(i => {I.is_at(Tr.Tree.get(~U32, L.View.has(v), e), i) == Tt.pick(U32.is_eq(n, e), U32.is_eq(k, i), I.s.has(l, w, e, i)) : Bool}), h, c), j))

def None.at(-l: L.Link, -w: L.Who, -n: U32, -k: U32, j: U32) -> Data:
  {Bool.not(I.s.has(l, w, n, j)) && Bool.not(I.s.cell(l, w, k, j)) == True{} : Bool}
