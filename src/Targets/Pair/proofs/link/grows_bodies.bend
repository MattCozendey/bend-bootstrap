# A full supply of bodies is seen at the end of the step
# ======================================================
#
# The same as grows.bend, for the numbers of the bodies: a row or a message that is named takes one for each body, and at the end of the step some are free again.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./supply.bend as Su

def names(-A: Data, h: Ne.Heap<A>) -> L.Supply:
  match h:
    case Ne.Heap{x, _}:
      x

# h is full only when k is
def On(-A: Data, -h: Ne.Heap<A>, -k: Ne.Heap<A>) -> Data:
  Su.Since(names(A, h), names(A, k))

def self(-A: Data, +h: Ne.Heap<A>) -> On(A, h, h):
  Su.since.self(names(A, h))

def then(-A: Data, +h: Ne.Heap<A>, +k: Ne.Heap<A>, -m: Ne.Heap<A>, a: On(A, h, k), b: On(A, k, m)) -> On(A, h, m):
  Su.since.then(names(A, h), names(A, k), names(A, m), a, b)

def full.is(-A: Data, h: Ne.Heap<A>) -> {L.Supply.is_full(names(A, h)) == Ne.Heap.is_full(A, h) : Bool}:
  match h:
    case Ne.Heap{_, _}:
      {==}

# LAW: not full at the end is not full before
def not_full(-A: Data, +h: Ne.Heap<A>, +k: Ne.Heap<A>, a: On(A, h, k), no: Su.Fa(Ne.Heap.is_full(A, k))) -> Su.Fa(Ne.Heap.is_full(A, h)):
  %full.is(A, h) : Su.Fa(_)
  Su.since.not(names(A, h), names(A, k), a, (%Equal.sym(Bool, L.Supply.is_full(names(A, k)), Ne.Heap.is_full(A, k), full.is(A, k)) : Su.Fa(_); no))

# One body
# --------

def Kept.heap(-A: Data, k: Ne.Kept<A>) -> Ne.Heap<A>:
  match k:
    case Ne.Kept{h, _}:
      h

def add(~A: Data, h: Ne.Heap<A>, -x: A) -> On(A, h, Kept.heap(A, Ne.Heap.add(~A, h, x))):
  match h:
    case Ne.Heap{+s, _}:
      Su.since.take(s)

# LAW: bodies are given back
def free(~A: Data, ns: L.Us(), +h: Ne.Heap<A>) -> On(A, h, Ne.Heap.free(~A, ns, h)):
  match ns h:
    case Nil{} +k:
      self(A, k)
    case Con{+n, +rest} Ne.Heap{+s, +bs}:
      +k = {Ne.Heap{L.Supply.give(s, n), Tr.Tree.del(~A, bs, n)} : Ne.Heap<A>}
      then(A, Ne.Heap{s, bs}, k, Ne.Heap.free(~A, rest, k), Su.since.give(s, n), free(~A, rest, k))

# A row
# -----

def Slices.heap(-A: Data, x: Ne.Slices<A>) -> Ne.Heap<A>:
  match x:
    case Ne.Slices{h, _}:
      h

def slices.add(-A: Data, k: Ne.Kept<A>, -cell: U32, -kids: L.Us(), -n: Nat, -rev: List<&2, Ro.Slice<L.Body>>) -> {Slices.heap(A, Ne.Slices.add(A, k, cell, kids, n, rev)) == Kept.heap(A, k) : Ne.Heap<A>}:
  match k:
    case Ne.Kept{_, _}:
      {==}

def slices(~A: Data, ~size: A -> Nat, ss: List<&2, Ro.Slice<A>>, +x: Ne.Slices<A>) -> On(A, Slices.heap(A, x), Slices.heap(A, Ne.Slices.name(~A, ~size, ss, x))):
  match ss x:
    case Nil{} Ne.Slices{+h, _}:
      self(A, h)
    case Con{Ro.Slice{+cell, +kids, +body}, +rest} Ne.Slices{+h, +rev}:
      +y = {Ne.Slices.add(A, Ne.Heap.add(~A, h, body), cell, kids, size(body), rev) : Ne.Slices<A>}
      then(A, h, Slices.heap(A, y), Slices.heap(A, Ne.Slices.name(~A, ~size, rest, y)),
        (%Equal.sym(Ne.Heap<A>, Slices.heap(A, y), Kept.heap(A, Ne.Heap.add(~A, h, body)), slices.add(A, Ne.Heap.add(~A, h, body), cell, kids, size(body), rev)) : On(A, h, _); add(~A, h, body)),
        slices(~A, ~size, rest, y))

def Says.heap(-A: Data, x: Ne.Says<A>) -> Ne.Heap<A>:
  match x:
    case Ne.Says{h, _}:
      h

def says.by(-A: Data, x: Ne.Slices<A>, -rev: List<&2, Ro.Say<L.Body>>, -f: List<&2, Ro.Slice<L.Body>> -> Ro.Say<L.Body>) -> {Says.heap(A, Ne.Says.by(A, x, rev, f)) == Slices.heap(A, x) : Ne.Heap<A>}:
  match x:
    case Ne.Slices{_, _}:
      {==}

def says.body(-A: Data, k: Ne.Kept<A>, -n: Nat, -rev: List<&2, Ro.Say<L.Body>>, -f: L.Body -> Ro.Say<L.Body>) -> {Says.heap(A, Ne.Says.body(A, k, n, rev, f)) == Kept.heap(A, k) : Ne.Heap<A>}:
  match k:
    case Ne.Kept{_, _}:
      {==}

def say(~A: Data, ~size: A -> Nat, s: Ro.Say<A>, x: Ne.Says<A>) -> On(A, Says.heap(A, x), Says.heap(A, Ne.Say.name(~A, ~size, s, x))):
  match s x:
    case Ro.Say.begin{+i} Ne.Says{+h, +rev}:
      %Equal.sym(Ne.Heap<A>, Says.heap(A, Ne.Says.body(A, Ne.Heap.add(~A, h, i), size(i), rev, b => Ro.Say.begin{b})), Kept.heap(A, Ne.Heap.add(~A, h, i)), says.body(A, Ne.Heap.add(~A, h, i), size(i), rev, b => Ro.Say.begin{b})) : On(A, h, _)
      add(~A, h, i)
    case Ro.Say.response{+i} Ne.Says{+h, +rev}:
      %Equal.sym(Ne.Heap<A>, Says.heap(A, Ne.Says.body(A, Ne.Heap.add(~A, h, i), size(i), rev, b => Ro.Say.response{b})), Kept.heap(A, Ne.Heap.add(~A, h, i)), says.body(A, Ne.Heap.add(~A, h, i), size(i), rev, b => Ro.Say.response{b})) : On(A, h, _)
      add(~A, h, i)
    case Ro.Say.submit{+t, Ro.Handle{+root, +ss}} Ne.Says{+h, +rev}:
      %Equal.sym(Ne.Heap<A>, Says.heap(A, Ne.Says.by(A, Ne.Slices.name(~A, ~size, ss, Ne.Slices{h, Nil{}}), rev, xs => Ro.Say.submit{t, Ro.Handle{root, xs}})), Slices.heap(A, Ne.Slices.name(~A, ~size, ss, Ne.Slices{h, Nil{}})), says.by(A, Ne.Slices.name(~A, ~size, ss, Ne.Slices{h, Nil{}}), rev, xs => Ro.Say.submit{t, Ro.Handle{root, xs}})) : On(A, h, _)
      slices(~A, ~size, ss, Ne.Slices{h, Nil{}})
    case Ro.Say.value{+t, Ro.Handle{+root, +ss}} Ne.Says{+h, +rev}:
      %Equal.sym(Ne.Heap<A>, Says.heap(A, Ne.Says.by(A, Ne.Slices.name(~A, ~size, ss, Ne.Slices{h, Nil{}}), rev, xs => Ro.Say.value{t, Ro.Handle{root, xs}})), Slices.heap(A, Ne.Slices.name(~A, ~size, ss, Ne.Slices{h, Nil{}})), says.by(A, Ne.Slices.name(~A, ~size, ss, Ne.Slices{h, Nil{}}), rev, xs => Ro.Say.value{t, Ro.Handle{root, xs}})) : On(A, h, _)
      slices(~A, ~size, ss, Ne.Slices{h, Nil{}})
    case Ro.Say.cancel{_} Ne.Says{+h, _}:
      self(A, h)
    case Ro.Say.local{_} Ne.Says{+h, _}:
      self(A, h)
    case Ro.Say.evict{_} Ne.Says{+h, _}:
      self(A, h)
    case Ro.Say.welcome{_} Ne.Says{+h, _}:
      self(A, h)

# LAW: the bodies of a row
def says(~A: Data, ~size: A -> Nat, ss: List<&2, Ro.Say<A>>, +x: Ne.Says<A>) -> On(A, Says.heap(A, x), Says.heap(A, Ne.Says.name(~A, ~size, ss, x))):
  match ss x:
    case Nil{} Ne.Says{+h, _}:
      self(A, h)
    case Con{+s, +rest} Ne.Says{+h, +rev}:
      +y = {Ne.Say.name(~A, ~size, s, Ne.Says{h, rev}) : Ne.Says<A>}
      then(A, h, Says.heap(A, y), Says.heap(A, Ne.Says.name(~A, ~size, rest, y)), say(~A, ~size, s, Ne.Says{h, rev}), says(~A, ~size, rest, y))

# A message
# ---------

def Parts.heap(-A: Data, x: Ne.Parts<A>) -> Ne.Heap<A>:
  match x:
    case Ne.Parts{h, _}:
      h

def parts.block(-A: Data, k: Ne.Kept<A>, -key: U32, -kids: L.Us(), -n: Nat, -rev: List<&2, L.Part>) -> {Parts.heap(A, Ne.Parts.block(A, k, key, kids, n, rev)) == Kept.heap(A, k) : Ne.Heap<A>}:
  match k:
    case Ne.Kept{_, _}:
      {==}

# LAW: the bodies of a message
def parts(~A: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, A>, ~none: A, es: List<&2, Ro.Entry>, +y: X, +x: Ne.Parts<A>) -> On(A, Parts.heap(A, x), Parts.heap(A, Ne.Parts.name(~A, ~X, ~read, ~none, es, y, x))):
  match es x:
    case Nil{} Ne.Parts{+h, _}:
      self(A, h)
    case Con{Ro.Entry.retire{+k}, +rest} Ne.Parts{+h, +rev}:
      parts(~A, ~X, ~read, ~none, rest, y, Ne.Parts{h, Con{L.Part.retire{k}, rev}})
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids}, +rest} Ne.Parts{+h, +rev}:
      +b = {Maybe.default(&2, A, read(y)(a)(n), none) : A}
      +z = {Ne.Parts.block(A, Ne.Heap.add(~A, h, b), k, kids, n, rev) : Ne.Parts<A>}
      then(A, h, Parts.heap(A, z), Parts.heap(A, Ne.Parts.name(~A, ~X, ~read, ~none, rest, y, z)),
        (%Equal.sym(Ne.Heap<A>, Parts.heap(A, z), Kept.heap(A, Ne.Heap.add(~A, h, b)), parts.block(A, Ne.Heap.add(~A, h, b), k, kids, n, rev)) : On(A, h, _); add(~A, h, b)),
        parts(~A, ~X, ~read, ~none, rest, y, z))

def Asked.heap(-A: Data, x: Ne.Asked<A>) -> Ne.Heap<A>:
  match x:
    case Ne.Asked{h, _}:
      h

def asked.of(-A: Data, k: Ne.Kept<A>, -n: Nat) -> {Asked.heap(A, Ne.Asked.of(A, k, n)) == Kept.heap(A, k) : Ne.Heap<A>}:
  match k:
    case Ne.Kept{_, _}:
      {==}

# LAW: the body of a request
def last(~A: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, A>, ~none: A, x: Ro.Last, +y: X, +h: Ne.Heap<A>) -> On(A, h, Asked.heap(A, Ne.Last.name(~A, ~X, ~read, ~none, x, y, h))):
  match x:
    case Ro.Last.ask{Ro.Spot{+a, +n}}:
      +b = {Maybe.default(&2, A, read(y)(a)(n), none) : A}
      %Equal.sym(Ne.Heap<A>, Asked.heap(A, Ne.Asked.of(A, Ne.Heap.add(~A, h, b), n)), Kept.heap(A, Ne.Heap.add(~A, h, b)), asked.of(A, Ne.Heap.add(~A, h, b), n)) : On(A, h, _)
      add(~A, h, b)
    case Ro.Last.go{}:
      self(A, h)
    case Ro.Last.wait{_}:
      self(A, h)

# Uses with real types, so that our solver checks the templates above
# -------------------------------------------------------------------

def nothing(+x: Unit, +a: Nat, +n: Nat) -> Maybe<&2, T.Bytes()>:
  None{}

def real.free(+ns: L.Us(), +h: Ne.Heap<T.Bytes()>) -> On(T.Bytes(), h, Ne.Heap.free(~T.Bytes(), ns, h)):
  free(~T.Bytes(), ns, h)

def real.says(+ss: List<&2, Ro.Say<T.Bytes()>>, +x: Ne.Says<T.Bytes()>) -> On(T.Bytes(), Says.heap(T.Bytes(), x), Says.heap(T.Bytes(), Ne.Says.name(~T.Bytes(), ~Ro.size, ss, x))):
  says(~T.Bytes(), ~Ro.size, ss, x)

def real.parts(+es: List<&2, Ro.Entry>, +x: Ne.Parts<T.Bytes()>) -> On(T.Bytes(), Parts.heap(T.Bytes(), x), Parts.heap(T.Bytes(), Ne.Parts.name(~T.Bytes(), ~Unit, ~nothing, ~Nil{}, es, Unit{}, x))):
  parts(~T.Bytes(), ~Unit, ~nothing, ~Nil{}, es, Unit{}, x)

def real.last(+x: Ro.Last, +h: Ne.Heap<T.Bytes()>) -> On(T.Bytes(), h, Asked.heap(T.Bytes(), Ne.Last.name(~T.Bytes(), ~Unit, ~nothing, ~Nil{}, x, Unit{}, h))):
  last(~T.Bytes(), ~Unit, ~nothing, ~Nil{}, x, Unit{}, h)
