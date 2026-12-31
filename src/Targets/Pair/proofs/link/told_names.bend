# The message as the pair reads it
# ================================
#
# told_law.bend has the bytes in the message. Here is that the rules of role.bend, and the names of nest.bend, say the same of the memory of any role.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./notes.bend as Nn
import ./rows.bend as R
import ./told_law.bend as Tl

def Bytes() -> Data:
  T.Bytes()

# The message with its bytes
# --------------------------

def pieces(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, es: List<&2, Ro.Entry>, +x: X) -> List<&2, Tl.Piece>:
  match es:
    case Nil{}:
      Nil{}
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, k, kids}, rest}:
      Con{Tl.Piece{Ro.Entry.block{Ro.Spot{a, n}, k, kids}, read(x)(a)(n)}, pieces(~X, ~read, rest, x)}
    case Con{Ro.Entry.retire{k}, rest}:
      Con{Tl.Piece{Ro.Entry.retire{k}, None{}}, pieces(~X, ~read, rest, x)}

def asked(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, last: Ro.Last, x: X) -> Maybe<&2, T.Bytes()>:
  match last:
    case Ro.Last.ask{Ro.Spot{a, n}}:
      read(x)(a)(n)
    case Ro.Last.go{}:
      None{}
    case Ro.Last.wait{_}:
      None{}

def message(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, w: Ro.Tell, +x: X) -> Tl.Message:
  match w:
    case Ro.Tell{es, ns, +last}:
      Tl.Message{pieces(~X, ~read, es, x), ns, last, asked(~X, ~read, last, x)}

# The rules
# ---------

def reads.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, es: List<&2, Ro.Entry>, +ns: Bo.Names, +x: X, s: Maybe<&2, Ro.Sent>) -> {Ro.Entries.read(~X, ~read, es, ns, x, s) == Tl.reads(pieces(~X, ~read, es, x), ns, s) : Maybe<&2, Ro.Sent>}:
  match es s:
    case Nil{} Some{_}:
      {==}
    case Nil{} None{}:
      {==}
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids}, +rest} Some{Ro.Sent{+sent, +lent}}:
      reads.is(~X, ~read, rest, ns, x, Ro.Sent.with(Con{Ro.Spot{a, n}, lent}, Ro.Blocks.add(ns, sent, k, kids, Ro.Bytes.exact(read(x)(a)(n), n))))
    case Con{Ro.Entry.retire{+k}, +rest} Some{Ro.Sent{+sent, +lent}}:
      reads.is(~X, ~read, rest, ns, x, Some{Ro.Sent{Ro.Table.del(~Bo.Item, sent, k), lent}})
    case Con{Ro.Entry.block{Ro.Spot{_, _}, _, _}, _} None{}:
      {==}
    case Con{Ro.Entry.retire{_}, _} None{}:
      {==}

def note.map(ns: Nn.Notes(), +r: Ro.Run, +main: Bool, +t: Ro.Talk, -A: Nn.Talks(), -B: Nn.Talks(), g: @+u: Ro.Talk -> A(u) -> B(u), h: Ro.Notes.are_right(ns, r, main, t, A)) -> Ro.Notes.are_right(ns, r, main, t, B):
  match ns:
    case Nil{}:
      g(t)(h)
    case Con{+n, +rest}:
      Nn.note.map(n, r, main, t, u => Ro.Notes.are_right(rest, r, main, u, A), u => Ro.Notes.are_right(rest, r, main, u, B), (+u) => a => note.map(rest, r, main, u, A, B, g, a), h)

def ends.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, last: Ro.Last, +r: Ro.Run, +main: Bool, +x: X, +v: Ro.Talk, -next: Nn.Talks(), h: Ro.Last.is_right(~X, ~read, last, r, main, x, v, next)) -> Tl.Ends(last, r, main, asked(~X, ~read, last, x), v, next):
  match last:
    case Ro.Last.go{}:
      h
    case Ro.Last.ask{Ro.Spot{_, _}}:
      h
    case Ro.Last.wait{_}:
      h

def sent.map(t: Ro.Talk, s: Ro.Sent, -A: Nn.Talks(), -B: Nn.Talks(), g: @+u: Ro.Talk -> A(u) -> B(u), h: Ro.Sent.next(t, s, A)) -> Ro.Sent.next(t, s, B):
  match t s:
    case Ro.Talk{+got, _, _, +wait, +open, +work, +rest, +asks} Ro.Sent{+sent, +lent}:
      g(Ro.Talk{got, sent, lent, wait, open, work, rest, asks})(h)

# LAW: a message that is right by role.bend is right here
def right(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, w: Ro.Tell, +r: Ro.Run, +main: Bool, +ns: Bo.Names, +x: X, +t: Ro.Talk, -next: Nn.Talks(), h: Ro.Tell.is_right(~X, ~read, w, r, main, ns, x, t, next)) -> Tl.Right(message(~X, ~read, w, x), r, main, ns, t, next):
  match w h:
    case Ro.Tell{+es, +notes, +last} Tuple{+s, Tuple{+e, a}}:
      Tuple{s, Tuple{(%reads.is(~X, ~read, es, ns, x, Some{Ro.Talk.sent(t)}) : {_ == Some{s} : Maybe<&2, Ro.Sent>}; e),
        sent.map(t, s, u => Ro.Notes.are_right(notes, r, main, u, v => Ro.Last.is_right(~X, ~read, last, r, main, x, v, next)), u => Ro.Notes.are_right(notes, r, main, u, v => Tl.Ends(last, r, main, asked(~X, ~read, last, x), v, next)),
          (+u) => b => note.map(notes, r, main, u, v => Ro.Last.is_right(~X, ~read, last, r, main, x, v, next), v => Tl.Ends(last, r, main, asked(~X, ~read, last, x), v, next), (+v) => c => ends.is(~X, ~read, last, r, main, x, v, next, c), b), a)}}

# LAW: the pair holds the blocks that it lent
def lends(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, es: List<&2, Ro.Entry>, +x: X, +xs: List<&2, Ro.Spot>) -> {Ne.Entries.lend(es, xs) == Tl.lends(pieces(~X, ~read, es, x), xs) : List<&2, Ro.Spot>}:
  match es:
    case Nil{}:
      {==}
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, _, _}, +rest}:
      lends(~X, ~read, rest, x, Con{Ro.Spot{a, n}, xs})
    case Con{Ro.Entry.retire{_}, +rest}:
      lends(~X, ~read, rest, x, xs)

# The names
# ---------

# LAW: the pair names its blocks so
def parts(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, es: List<&2, Ro.Entry>, +x: X, p: Ne.Parts<T.Bytes()>) -> {Ne.Parts.name(~T.Bytes(), ~X, ~read, ~Nil{}, es, x, p) == Tl.parts(pieces(~X, ~read, es, x), p) : Ne.Parts<T.Bytes()>}:
  match es p:
    case Nil{} Ne.Parts{_, _}:
      {==}
    case Con{Ro.Entry.retire{+k}, +rest} Ne.Parts{+h, +rev}:
      parts(~X, ~read, rest, x, Ne.Parts{h, Con{L.Part.retire{k}, rev}})
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids}, +rest} Ne.Parts{+h, +rev}:
      parts(~X, ~read, rest, x, Ne.Parts.block(T.Bytes(), Ne.Heap.add(~T.Bytes(), h, Tl.bytes(read(x)(a)(n))), k, kids, n, rev))

# LAW: and its request
def request(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, last: Ro.Last, +x: X, -h: Tl.Heap()) -> {Ne.Last.name(~T.Bytes(), ~X, ~read, ~Nil{}, last, x, h) == Tl.request(last, asked(~X, ~read, last, x), h) : Ne.Asked<T.Bytes()>}:
  match last:
    case Ro.Last.ask{Ro.Spot{_, _}}:
      {==}
    case Ro.Last.go{}:
      {==}
    case Ro.Last.wait{_}:
      {==}

# Uses with real types, so that our solver checks the templates above
def nothing(+x: Unit, +a: Nat, +n: Nat) -> Maybe<&2, T.Bytes()>:
  None{}

def real.right(+w: Ro.Tell, +r: Ro.Run, +main: Bool, +ns: Bo.Names, +t: Ro.Talk, -next: Nn.Talks(), h: Ro.Tell.is_right(~Unit, ~nothing, w, r, main, ns, Unit{}, t, next)) -> Tl.Right(message(~Unit, ~nothing, w, Unit{}), r, main, ns, t, next):
  right(~Unit, ~nothing, w, r, main, ns, Unit{}, t, next, h)

def real.parts(+es: List<&2, Ro.Entry>, +p: Ne.Parts<T.Bytes()>) -> {Ne.Parts.name(~T.Bytes(), ~Unit, ~nothing, ~Nil{}, es, Unit{}, p) == Tl.parts(pieces(~Unit, ~nothing, es, Unit{}), p) : Ne.Parts<T.Bytes()>}:
  parts(~Unit, ~nothing, es, Unit{}, p)

def real.request(+last: Ro.Last, +h: Tl.Heap()) -> {Ne.Last.name(~T.Bytes(), ~Unit, ~nothing, ~Nil{}, last, Unit{}, h) == Tl.request(last, asked(~Unit, ~nothing, last, Unit{}), h) : Ne.Asked<T.Bytes()>}:
  request(~Unit, ~nothing, last, Unit{}, h)

def real.lends(+es: List<&2, Ro.Entry>, +xs: List<&2, Ro.Spot>) -> {Ne.Entries.lend(es, xs) == Tl.lends(pieces(~Unit, ~nothing, es, Unit{}), xs) : List<&2, Ro.Spot>}:
  lends(~Unit, ~nothing, es, Unit{}, xs)
