# The pieces of a function
# ========================
#
# Rl.Writes.words cuts a function into pieces: a call is a piece of its own, and the words between
# two calls are one. Split gives these pieces as a list. The words of all of them, one after the
# other, are those of the function and its padding.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/bittree.bend as Btp
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./edit.bend as J
import ../../../../Shared/proofs/nums.bend as Nu

def Ws() -> Data:
  List<&2, Cd.Word32>

def Fs() -> Data:
  List<&2, Rl.Fragment>

# n empty pieces from the index i on
def Empties(n: Nat, +i: Nat) -> Fs():
  match n:
    case 0n:
      Nil{}
    case 1n+m:
      Con{Rl.Fragment{i, 0n, 0n, Nil{}}, Empties(m, 1n+i)}

# the pieces of the words ws from the index j on, when rev has the run before them, its last word first
def Split(ws: Ws(), rev: Ws(), +j: Nat, width: Nat, top: Nat, +padding: Nat, +unused: Nat) -> Fs():
  match ws:
    case Nil{}:
      Con{Rl.Fragment{j, width, top, List.reverse.go(&2, Cd.Word32, rev, Rl.Changes.pad(padding))}, Empties(unused, 1n+j)}
    case Con{Cd.Word32.fn{f}, rest}:
      Con{Rl.Fragment{j, width, top, List.reverse(&2, Cd.Word32, rev)}, Con{Rl.Fragment{1n+j, 0n, 0n, [Cd.Word32.fn{f}]},
        Split(rest, Nil{}, 1n+1n+j, 0n, 0n, padding, unused)}}
    case Con{w, rest}:
      Split(rest, Con{w, rev}, j, width, top, padding, unused)

def Put(x: Rl.Fragment, t: Rl.Changes()) -> Rl.Changes():
  match x:
    case Rl.Fragment{+i, n, top, ws}:
      Rl.Changes.set(t, i, n, top, ws)

def Puts(xs: Fs(), t: Rl.Changes()) -> Rl.Changes():
  match xs:
    case Nil{}:
      t
    case Con{x, rest}:
      Puts(rest, Put(x, t))

def Writes.changes(w: Rl.Writes) -> Rl.Changes():
  match w:
    case Rl.Writes{_, js}:
      js

# The writes are these pieces
# ---------------------------

def clear.puts(n: Nat, +i: Nat, +t: Rl.Changes()) -> {Rl.Changes.clear(n, i, t) == Puts(Empties(n, i), t) : Rl.Changes()}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      clear.puts(p, 1n+i, Rl.Changes.set(t, i, 0n, 0n, Nil{}))

def words.puts(ws: Ws(), +rev: Ws(), +j: Nat, +width: Nat, +top: Nat, +padding: Nat, +unused: Nat, +cs: Rl.Callers(), +t: Rl.Changes()) ->
  {Writes.changes(Rl.Writes.words(ws, rev, j, width, top, padding, unused, Rl.Writes{cs, t})) == Puts(Split(ws, rev, j, width, top, padding, unused), t) : Rl.Changes()}:
  match ws:
    case Nil{}:
      clear.puts(unused, 1n+j, Rl.Changes.set(t, j, width, top, List.reverse.go(&2, Cd.Word32, rev, Rl.Changes.pad(padding))))
    case Con{Cd.Word32.fn{+f}, +rest}:
      +k = Lk.Fn.key(f)
      +site : Rl.Fragment = Rl.Fragment{1n+j, 0n, 0n, [Cd.Word32.fn{f}]}
      +run = Rl.Changes.set(t, j, width, top, List.reverse(&2, Cd.Word32, rev))
      +i = U32.from_nat(1n+j)
      +callers = Nm.Trie.set(Rl.Changes(), k, Some{Bt.BitTree.set32(Rl.Fragment, Rl.Callers.get(cs, k), i, site)}, cs)
      words.puts(rest, Nil{}, 1n+1n+j, 0n, 0n, padding, unused, callers, Bt.BitTree.set32(Rl.Fragment, run, i, site))
    case Con{Cd.Word32.k{+x}, +rest}:
      words.puts(rest, Con{Cd.Word32.k{x}, rev}, j, width, top, padding, unused, cs, t)
    case Con{Cd.Word32.label{+x}, +rest}:
      words.puts(rest, Con{Cd.Word32.label{x}, rev}, j, width, top, padding, unused, cs, t)
    case Con{Cd.Word32.high{+x, +a}, +rest}:
      words.puts(rest, Con{Cd.Word32.high{x, a}, rev}, j, width, top, padding, unused, cs, t)

# Their words
# -----------

def Words(xs: Fs()) -> Ws():
  match xs:
    case Nil{}:
      Nil{}
    case Con{Rl.Fragment{_, _, _, ws}, rest}:
      K.app(Cd.Word32, ws, Words(rest))

def empties.words(n: Nat, +i: Nat) -> {Words(Empties(n, i)) == Nil{} : Ws()}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      empties.words(p, 1n+i)

def split.words(ws: Ws(), +rev: Ws(), +j: Nat, +width: Nat, +top: Nat, +padding: Nat, +unused: Nat) ->
  {Words(Split(ws, rev, j, width, top, padding, unused)) == K.rev(Cd.Word32, rev, K.app(Cd.Word32, ws, Rl.Changes.pad(padding))) : Ws()}:
  match ws:
    case Nil{}:
      +last = K.rev(Cd.Word32, rev, Rl.Changes.pad(padding))
      %Equal.sym(Ws(), Words(Empties(unused, 1n+j)), Nil{}, empties.words(unused, 1n+j)) : {K.app(Cd.Word32, last, _) == last : Ws()}
      K.app.nil(Cd.Word32, last)
    case Con{Cd.Word32.fn{+f}, +rest}:
      +more = K.app(Cd.Word32, rest, Rl.Changes.pad(padding))
      %Equal.sym(Ws(), Words(Split(rest, Nil{}, 1n+1n+j, 0n, 0n, padding, unused)), more, split.words(rest, Nil{}, 1n+1n+j, 0n, 0n, padding, unused)) :
        {K.app(Cd.Word32, K.rev(Cd.Word32, rev, Nil{}), Con{Cd.Word32.fn{f}, _}) == K.rev(Cd.Word32, rev, Con{Cd.Word32.fn{f}, more}) : Ws()}
      K.rev.app(Cd.Word32, rev, Nil{}, Con{Cd.Word32.fn{f}, more})
    case Con{Cd.Word32.k{+x}, +rest}:
      split.words(rest, Con{Cd.Word32.k{x}, rev}, j, width, top, padding, unused)
    case Con{Cd.Word32.label{+x}, +rest}:
      split.words(rest, Con{Cd.Word32.label{x}, rev}, j, width, top, padding, unused)
    case Con{Cd.Word32.high{+x, +a}, +rest}:
      split.words(rest, Con{Cd.Word32.high{x, a}, rev}, j, width, top, padding, unused)

# How many there are
# ------------------

def empties.count(n: Nat, +i: Nat) -> {List.length(&2, Rl.Fragment, Empties(n, i)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Rl.Fragment, Empties(p, 1n+i)), p, empties.count(p, 1n+i))

def count.more(ws: Ws(), +n: Nat) -> {Rl.Pieces.count(ws, 1n+n) == 1n+Rl.Pieces.count(ws, n) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{_}, +rest}:
      count.more(rest, 1n+1n+n)
    case Con{Cd.Word32.k{_}, +rest}:
      count.more(rest, n)
    case Con{Cd.Word32.label{_}, +rest}:
      count.more(rest, n)
    case Con{Cd.Word32.high{_, _}, +rest}:
      count.more(rest, n)

def split.count(ws: Ws(), +rev: Ws(), +j: Nat, +width: Nat, +top: Nat, +padding: Nat, +unused: Nat) ->
  {List.length(&2, Rl.Fragment, Split(ws, rev, j, width, top, padding, unused)) == Rl.Pieces.count(ws, 1n+unused) : Nat}:
  match ws:
    case Nil{}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Rl.Fragment, Empties(unused, 1n+j)), unused, empties.count(unused, 1n+j))
    case Con{Cd.Word32.fn{_}, +rest}:
      %Equal.sym(Nat, Rl.Pieces.count(rest, 1n+1n+1n+unused), 1n+Rl.Pieces.count(rest, 1n+1n+unused), count.more(rest, 1n+1n+unused)) :
        {1n+1n+List.length(&2, Rl.Fragment, Split(rest, Nil{}, 1n+1n+j, 0n, 0n, padding, unused)) == _ : Nat}
      %Equal.sym(Nat, Rl.Pieces.count(rest, 1n+1n+unused), 1n+Rl.Pieces.count(rest, 1n+unused), count.more(rest, 1n+unused)) :
        {1n+1n+List.length(&2, Rl.Fragment, Split(rest, Nil{}, 1n+1n+j, 0n, 0n, padding, unused)) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, x => 1n+1n+x, List.length(&2, Rl.Fragment, Split(rest, Nil{}, 1n+1n+j, 0n, 0n, padding, unused)), Rl.Pieces.count(rest, 1n+unused),
        split.count(rest, Nil{}, 1n+1n+j, 0n, 0n, padding, unused))
    case Con{Cd.Word32.k{+x}, +rest}:
      split.count(rest, Con{Cd.Word32.k{x}, rev}, j, width, top, padding, unused)
    case Con{Cd.Word32.label{+x}, +rest}:
      split.count(rest, Con{Cd.Word32.label{x}, rev}, j, width, top, padding, unused)
    case Con{Cd.Word32.high{+x, +a}, +rest}:
      split.count(rest, Con{Cd.Word32.high{x, a}, rev}, j, width, top, padding, unused)

# Each one is at its index
# ------------------------

def Numbered(xs: Fs(), +i: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Rl.Fragment{j, _, _, _}, rest}:
      K.P2({j == i : Nat}, Numbered(rest, 1n+i))

def empties.numbered(n: Nat, +i: Nat) -> Numbered(Empties(n, i), i):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      ({==}, empties.numbered(p, 1n+i))

def split.numbered(ws: Ws(), +rev: Ws(), +j: Nat, +width: Nat, +top: Nat, +padding: Nat, +unused: Nat) -> Numbered(Split(ws, rev, j, width, top, padding, unused), j):
  match ws:
    case Nil{}:
      ({==}, empties.numbered(unused, 1n+j))
    case Con{Cd.Word32.fn{_}, +rest}:
      ({==}, ({==}, split.numbered(rest, Nil{}, 1n+1n+j, 0n, 0n, padding, unused)))
    case Con{Cd.Word32.k{+x}, +rest}:
      split.numbered(rest, Con{Cd.Word32.k{x}, rev}, j, width, top, padding, unused)
    case Con{Cd.Word32.label{+x}, +rest}:
      split.numbered(rest, Con{Cd.Word32.label{x}, rev}, j, width, top, padding, unused)
    case Con{Cd.Word32.high{+x, +a}, +rest}:
      split.numbered(rest, Con{Cd.Word32.high{x, a}, rev}, j, width, top, padding, unused)

# A tree that holds pieces
# ------------------------

def At(+t: Rl.Changes(), i: Nat) -> Maybe<&2, Rl.Fragment>:
  Bt.BitTree.get32(Rl.Fragment, t, U32.from_nat(i))

# the tree has the pieces xs from the index i on
def Holds(+t: Rl.Changes(), +i: Nat, xs: Fs()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      K.P2({At(t, i) == Some{x} : Maybe<&2, Rl.Fragment>}, Holds(t, 1n+i, rest))

# the indices up to n are numbers of 32 bits
def Small(+n: Nat) -> Data:
  {N.fits(Nu.n32(), n) == True{} : Bool}

def put.other(x: Rl.Fragment, +t: Rl.Changes(), +i: Nat, +k: Nat, +n: Nat, +small: Small(n), e: Numbered([x], i),
  +lt: {Nat.is_lt(k, i) == True{} : Bool}, +le: {Nat.is_lt(i, n) == True{} : Bool}) -> {At(Put(x, t), k) == At(t, k) : Maybe<&2, Rl.Fragment>}:
  match x e:
    case Rl.Fragment{+j, +w, +top, +ws} Tuple{+q, _}:
      %Equal.sym(Nat, j, i, q) : {At(Rl.Changes.set(t, _, w, top, ws), k) == At(t, k) : Maybe<&2, Rl.Fragment>}
      Btp.get32.other(Rl.Fragment, U32.from_nat(k), U32.from_nat(i), Rl.Fragment{i, w, top, ws}, t,
        J.nat.ne.u32(k, i, N.fits.le(Nu.n32(), k, n, K.lt.weak(k, n, K.lt.le.lt(k, i, n, lt, K.lt.weak(i, n, le))), small),
          N.fits.le(Nu.n32(), i, n, K.lt.weak(i, n, le), small), K.lt.ne(k, i, lt)))

def put.here(x: Rl.Fragment, +t: Rl.Changes(), +i: Nat, e: Numbered([x], i)) -> {At(Put(x, t), i) == Some{x} : Maybe<&2, Rl.Fragment>}:
  match x e:
    case Rl.Fragment{+j, +w, +top, +ws} Tuple{+q, _}:
      %q : {At(Rl.Changes.set(t, j, w, top, ws), _) == Some{Rl.Fragment{j, w, top, ws}} : Maybe<&2, Rl.Fragment>}
      Btp.get32.set(Rl.Fragment, U32.from_nat(j), Rl.Fragment{j, w, top, ws}, t)
