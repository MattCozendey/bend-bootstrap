# A row of cells
# ==============
#
# The linker keeps each function in a cell: the index of its first piece, its words, its pieces.
# The cells of a program follow one another from the index 0 on. This file says which pieces a row
# of cells stands for, and that a new function at the end makes the row longer by its cell.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./pieces.bend as P
import ./pieces_tree.bend as T

def Cells() -> Data:
  List<&2, Rl.Cell>

def Names() -> Data:
  Nm.Trie<Nat>

def Len(xs: P.Fs()) -> Nat:
  List.length(&2, Rl.Fragment, xs)

# the pieces of a cell
def Frags.cell(c: Rl.Cell) -> P.Fs():
  match c:
    case Rl.Cell{+j, +w, p, Some{Cd.Body{_, k, n, +ws}}}:
      P.Split(ws, Nil{}, j, w, k, Nat.sub(w, U32.to_nat(n)), Nat.sub(p, Rl.Pieces.count(ws, 1n)))
    case Rl.Cell{+j, +w, p, None{}}:
      Con{Rl.Fragment{j, w, 0n, Rl.Changes.pad(w)}, P.Empties(Nat.sub(p, 1n), 1n+j)}

def Frags(cs: Cells()) -> P.Fs():
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      K.app(Rl.Fragment, Frags.cell(c), Frags(rest))

# the fewest pieces that a cell needs
def Least(c: Rl.Cell) -> Nat:
  match c:
    case Rl.Cell{_, _, _, Some{b}}:
      Rl.Body.pieces(b)
    case Rl.Cell{_, _, _, None{}}:
      1n

def Pieces(c: Rl.Cell) -> Nat:
  match c:
    case Rl.Cell{_, _, p, _}:
      p

def Index(c: Rl.Cell) -> Nat:
  match c:
    case Rl.Cell{j, _, _, _}:
      j

# the cells cs have the pieces from i up to n
def Row(cs: Cells(), +i: Nat, +n: Nat) -> Data:
  match cs:
    case Nil{}:
      {i == n : Nat}
    case Con{+c, rest}:
      K.P2({Index(c) == i : Nat}, K.P2({Nat.is_le(Least(c), Pieces(c)) == True{} : Bool}, Row(rest, Nat.add(Pieces(c), i), n)))

def row.index(-c: Rl.Cell, -rest: Cells(), -i: Nat, -n: Nat, r: Row(Con{c, rest}, i, n)) -> {Index(c) == i : Nat}:
  K.p2.fst({Index(c) == i : Nat}, K.P2({Nat.is_le(Least(c), Pieces(c)) == True{} : Bool}, Row(rest, Nat.add(Pieces(c), i), n)), r)

def row.least(-c: Rl.Cell, -rest: Cells(), -i: Nat, -n: Nat, r: Row(Con{c, rest}, i, n)) -> {Nat.is_le(Least(c), Pieces(c)) == True{} : Bool}:
  K.p2.fst({Nat.is_le(Least(c), Pieces(c)) == True{} : Bool}, Row(rest, Nat.add(Pieces(c), i), n),
    K.p2.snd({Index(c) == i : Nat}, K.P2({Nat.is_le(Least(c), Pieces(c)) == True{} : Bool}, Row(rest, Nat.add(Pieces(c), i), n)), r))

def row.rest(-c: Rl.Cell, -rest: Cells(), -i: Nat, -n: Nat, r: Row(Con{c, rest}, i, n)) -> Row(rest, Nat.add(Pieces(c), i), n):
  K.p2.snd({Nat.is_le(Least(c), Pieces(c)) == True{} : Bool}, Row(rest, Nat.add(Pieces(c), i), n),
    K.p2.snd({Index(c) == i : Nat}, K.P2({Nat.is_le(Least(c), Pieces(c)) == True{} : Bool}, Row(rest, Nat.add(Pieces(c), i), n)), r))

def row.app(cs: Cells(), +i: Nat, +m: Nat, +n: Nat, +ds: Cells(), +r: Row(cs, i, m), +s: Row(ds, m, n)) -> Row(K.app(Rl.Cell, cs, ds), i, n):
  match cs:
    case Nil{}:
      %Equal.sym(Nat, i, m, r) : Row(ds, _, n)
      s
    case Con{+c, +rest}:
      (row.index(c, rest, i, m, r), (row.least(c, rest, i, m, r), row.app(rest, Nat.add(Pieces(c), i), m, n, ds, row.rest(c, rest, i, m, r), s)))

# How many pieces
# ---------------

def count.add(u: Nat, +ws: P.Ws()) -> {Rl.Pieces.count(ws, 1n+u) == Nat.add(u, Rl.Pieces.count(ws, 1n)) : Nat}:
  match u:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Rl.Pieces.count(ws, 1n+1n+p), 1n+Rl.Pieces.count(ws, 1n+p), P.count.more(ws, 1n+p)) : {_ == 1n+Nat.add(p, Rl.Pieces.count(ws, 1n)) : Nat}
      Equal.cong(Nat, Nat, x => 1n+x, Rl.Pieces.count(ws, 1n+p), Nat.add(p, Rl.Pieces.count(ws, 1n)), count.add(p, ws))

def sub.add(+a: Nat, +b: Nat, +le: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.add(Nat.sub(b, a), a) == b : Nat}:
  Equal.trans(Nat, Nat.add(Nat.sub(b, a), a), Nat.add(a, Nat.sub(b, a)), b, K.add.comm(Nat.sub(b, a), a), K.le.sub(a, b, le))

def cell.len(c: Rl.Cell, +le: {Nat.is_le(Least(c), Pieces(c)) == True{} : Bool}) -> {Len(Frags.cell(c)) == Pieces(c) : Nat}:
  match c:
    case Rl.Cell{+j, +w, +p, Some{Cd.Body{+f, +k, +n, +ws}}}:
      +least = Rl.Pieces.count(ws, 1n)
      +u = Nat.sub(p, least)
      Equal.trans(Nat, Len(P.Split(ws, Nil{}, j, w, k, Nat.sub(w, U32.to_nat(n)), u)), Rl.Pieces.count(ws, 1n+u), p,
        P.split.count(ws, Nil{}, j, w, k, Nat.sub(w, U32.to_nat(n)), u),
        Equal.trans(Nat, Rl.Pieces.count(ws, 1n+u), Nat.add(u, least), p, count.add(u, ws), sub.add(least, p, le)))
    case Rl.Cell{+j, +w, +p, None{}}:
      +u = Nat.sub(p, 1n)
      %Equal.sym(Nat, Len(P.Empties(u, 1n+j)), u, P.empties.count(u, 1n+j)) : {1n+_ == p : Nat}
      K.le.sub(1n, p, le)

def cell.numbered(c: Rl.Cell) -> P.Numbered(Frags.cell(c), Index(c)):
  match c:
    case Rl.Cell{+j, +w, +p, Some{Cd.Body{_, +k, +n, +ws}}}:
      P.split.numbered(ws, Nil{}, j, w, k, Nat.sub(w, U32.to_nat(n)), Nat.sub(p, Rl.Pieces.count(ws, 1n)))
    case Rl.Cell{+j, +w, +p, None{}}:
      ({==}, P.empties.numbered(Nat.sub(p, 1n), 1n+j))

def numbered.app(xs: P.Fs(), +i: Nat, +ys: P.Fs(), a: P.Numbered(xs, i), +b: P.Numbered(ys, Nat.add(Len(xs), i))) -> P.Numbered(K.app(Rl.Fragment, xs, ys), i):
  match xs a:
    case Nil{} _:
      b
    case Con{Rl.Fragment{_, _, _, _}, +rest} Tuple{+q, +more}:
      (q, numbered.app(rest, 1n+i, ys, more,
        (%Equal.sym(Nat, Nat.add(Len(rest), 1n+i), 1n+Nat.add(Len(rest), i), K.add.succ(Len(rest), i)) : P.Numbered(ys, _); b)))

# the pieces of a row have the indexes of the row
def row.numbered(cs: Cells(), +i: Nat, +n: Nat, +r: Row(cs, i, n)) -> P.Numbered(Frags(cs), i):
  match cs:
    case Nil{}:
      Unit{}
    case Con{+c, +rest}:
      +xs = Frags.cell(c)
      numbered.app(xs, i, Frags(rest), (%row.index(c, rest, i, n, r) : P.Numbered(xs, _); cell.numbered(c)),
        (%Equal.sym(Nat, Len(xs), Pieces(c), cell.len(c, row.least(c, rest, i, n, r))) : P.Numbered(Frags(rest), Nat.add(_, i));
          row.numbered(rest, Nat.add(Pieces(c), i), n, row.rest(c, rest, i, n, r))))

def row.len(cs: Cells(), +i: Nat, +n: Nat, +r: Row(cs, i, n)) -> {Nat.add(Len(Frags(cs)), i) == n : Nat}:
  match cs:
    case Nil{}:
      r
    case Con{+c, +rest}:
      +xs = Frags.cell(c)
      +p = Pieces(c)
      +m = Len(Frags(rest))
      %Equal.sym(Nat, Len(K.app(Rl.Fragment, xs, Frags(rest))), Nat.add(Len(xs), m), K.len.app(Rl.Fragment, xs, Frags(rest))) : {Nat.add(_, i) == n : Nat}
      %Equal.sym(Nat, Len(xs), p, cell.len(c, row.least(c, rest, i, n, r))) : {Nat.add(Nat.add(_, m), i) == n : Nat}
      %Equal.sym(Nat, Nat.add(p, m), Nat.add(m, p), K.add.comm(p, m)) : {Nat.add(_, i) == n : Nat}
      %Equal.sym(Nat, Nat.add(Nat.add(m, p), i), Nat.add(m, Nat.add(p, i)), K.add.assoc(m, p, i)) : {_ == n : Nat}
      row.len(rest, Nat.add(p, i), n, row.rest(c, rest, i, n, r))

def frags.app(cs: Cells(), +ds: Cells()) -> {Frags(K.app(Rl.Cell, cs, ds)) == K.app(Rl.Fragment, Frags(cs), Frags(ds)) : P.Fs()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      %Equal.sym(P.Fs(), Frags(K.app(Rl.Cell, rest, ds)), K.app(Rl.Fragment, Frags(rest), Frags(ds)), frags.app(rest, ds)) :
        {K.app(Rl.Fragment, Frags.cell(c), _) == K.app(Rl.Fragment, K.app(Rl.Fragment, Frags.cell(c), Frags(rest)), Frags(ds)) : P.Fs()}
      Equal.sym(P.Fs(), K.app(Rl.Fragment, K.app(Rl.Fragment, Frags.cell(c), Frags(rest)), Frags(ds)), K.app(Rl.Fragment, Frags.cell(c), K.app(Rl.Fragment, Frags(rest), Frags(ds))),
        K.app.assoc(Rl.Fragment, Frags.cell(c), Frags(rest), Frags(ds)))

# The names
# ---------

def Named.cell(c: Rl.Cell, t: Names()) -> Names():
  match c:
    case Rl.Cell{j, _, _, Some{b}}:
      Nm.Trie.set(Nat, Lk.Body.key(b), Some{j}, t)
    case Rl.Cell{_, _, _, None{}}:
      t

# the first piece of each function of the cells
def Named(cs: Cells(), t: Names()) -> Names():
  match cs:
    case Nil{}:
      t
    case Con{c, rest}:
      Named(rest, Named.cell(c, t))

def named.app(cs: Cells(), +ds: Cells(), +t: Names()) -> {Named(K.app(Rl.Cell, cs, ds), t) == Named(ds, Named(cs, t)) : Names()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      named.app(rest, ds, Named.cell(c, t))

# A function at the end
# ---------------------

def Size(b: Cd.Body) -> Nat:
  U32.to_nat(Lk.Body.size(b))

def New(+b: Cd.Body, j: Nat) -> Rl.Cell:
  Rl.Cell{j, Size(b), Rl.Body.pieces(b), Some{b}}

# without a hole and with a new name, the function goes to the end
def new.last(+b: Cd.Body, +p: Nat, +names: Names(), +cs: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Rl.Changes(), +g: T.NoGap(t),
  +e: {Nm.Trie.get(Nat, Lk.Body.key(b), names) == None{} : Maybe<&2, Nat>}) ->
  {Rl.Relocation.new(b, p, Rl.Relocation{Rl.Store{names, cs, t, count}, js}) ==
    Rl.Relocation.write(count, Size(b), p, b, p, names, cs, t, Nat.add(count, p), T.Merge(js, Rl.Callers.get(cs, Lk.Body.key(b)))) : Rl.Relocation}:
  +k = Lk.Body.key(b)
  +n = Size(b)
  +js1 = T.Merge(js, Rl.Callers.get(cs, k))
  +end = Rl.Relocation.write(count, n, p, b, p, names, cs, t, Nat.add(count, p), js1)
  %Equal.sym(Bool, Rl.Size.room(Rl.Table.size(t), n), False{}, T.no_gap.room(t, n, g)) :
    {Ct.If(~Rl.Relocation, Maybe.is_none(&2, Nat, Nm.Trie.get(Nat, k, names)),
      u => Rl.Relocation.place(Ct.If(~Maybe<&2, Rl.Cell>, _, u => Rl.Table.find(t, n, p), u => None{}), b, n, p, Rl.Store{names, cs, t, count}, js1),
      u => Rl.Relocation.duplicate{}) == end : Rl.Relocation}
  %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, k, names), None{}, e) :
    {Ct.If(~Rl.Relocation, Maybe.is_none(&2, Nat, _),
      u => Rl.Relocation.place(None{}, b, n, p, Rl.Store{names, cs, t, count}, js1), u => Rl.Relocation.duplicate{}) == end : Rl.Relocation}
  {==}

# a name that is there already
def new.twice(+b: Cd.Body, +p: Nat, +names: Names(), +cs: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Rl.Changes(), +i: Nat,
  +e: {Nm.Trie.get(Nat, Lk.Body.key(b), names) == Some{i} : Maybe<&2, Nat>}) ->
  {Rl.Relocation.new(b, p, Rl.Relocation{Rl.Store{names, cs, t, count}, js}) == Rl.Relocation.duplicate{} : Rl.Relocation}:
  +k = Lk.Body.key(b)
  +n = Size(b)
  +hole = Ct.If(~Maybe<&2, Rl.Cell>, Rl.Size.room(Rl.Table.size(t), n), u => Rl.Table.find(t, n, p), u => None{})
  %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, k, names), Some{i}, e) :
    {Ct.If(~Rl.Relocation, Maybe.is_none(&2, Nat, _),
      u => Rl.Relocation.place(hole, b, n, p, Rl.Store{names, cs, t, count}, T.Merge(js, Rl.Callers.get(cs, k))), u => Rl.Relocation.duplicate{}) == Rl.Relocation.duplicate{} : Rl.Relocation}
  {==}

# a write, with its two trees apart
def written.is(+names: Names(), +t: Rl.Table(), +count: Nat, o: Rl.Writes) ->
  {Rl.Relocation.written(names, t, count, o) == Rl.Relocation{Rl.Store{names, T.Writes.callers(o), t, count}, P.Writes.changes(o)} : Rl.Relocation}:
  match o:
    case Rl.Writes{+cs, +js}:
      {==}

def write.is(+j: Nat, +w: Nat, +p: Nat, +f: Nt.Fn, +k: Nat, +n: U32, +ws: P.Ws(), +used: Nat, +names: Names(), +cs: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Rl.Changes()) ->
  {Rl.Relocation.write(j, w, p, Cd.Body{f, k, n, ws}, used, names, cs, t, count, js) ==
    Rl.Relocation{Rl.Store{Nm.Trie.set(Nat, Lk.Fn.key(f), Some{j}, names),
      T.Writes.callers(Rl.Writes.words(ws, Nil{}, j, w, k, Nat.sub(w, U32.to_nat(n)), Nat.sub(p, used), Rl.Writes{cs, js})),
      Rl.Table.set.u32(t, U32.from_nat(j), Rl.Cell{j, w, p, Some{Cd.Body{f, k, n, ws}}}), count},
      P.Writes.changes(Rl.Writes.words(ws, Nil{}, j, w, k, Nat.sub(w, U32.to_nat(n)), Nat.sub(p, used), Rl.Writes{cs, js}))} : Rl.Relocation}:
  written.is(Nm.Trie.set(Nat, Lk.Fn.key(f), Some{j}, names), Rl.Table.set.u32(t, U32.from_nat(j), Rl.Cell{j, w, p, Some{Cd.Body{f, k, n, ws}}}), count,
    Rl.Writes.words(ws, Nil{}, j, w, k, Nat.sub(w, U32.to_nat(n)), Nat.sub(p, used), Rl.Writes{cs, js}))
