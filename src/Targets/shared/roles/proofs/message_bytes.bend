# roles: what a role tells is what the pair reads
# ===============================================
#
# The numbers of a message (../message.bend), and the bytes that Tell.bytes of Pair/role.bend has for it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Ub
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/Model/impl.bend as F
import ../../../Pair/role.bend as Ro
import ../../../Pair/read.bend as Rd
import ../../../Pair/proofs/link/message.bend as Lm
import ./field_spec.bend as S
import ./row_bytes.bend as Rb

# The numbers
# -----------

def Note.nums(n: Ro.Note) -> Rb.Us():
  match n:
    case Ro.Note.fork{None{}, t, at}:
      [2, t, at]
    case Ro.Note.fork{Some{p}, t, at}:
      [9, t, at, p]
    case Ro.Note.ready{t, at}:
      [4, t, at]
    case Ro.Note.none{t}:
      [5, t]
    case Ro.Note.drop{t}:
      [6, t]

def Notes.nums(ns: List<&2, Ro.Note>) -> Rb.Us():
  match ns:
    case Nil{}:
      Nil{}
    case Con{n, rest}:
      List.append(&2, U32, Note.nums(n), Notes.nums(rest))

def Last.nums(l: Ro.Last) -> Rb.Us():
  match l:
    case Ro.Last.go{}:
      [7]
    case Ro.Last.ask{_}:
      [0]
    case Ro.Last.wait{+ts}:
      Con{3, Con{U32.from_nat(List.length(&2, U32, ts)), ts}}

# the names of an entry
def Key.nums(k: U32, +kids: Rb.Us()) -> Rb.Us():
  Con{k, Con{U32.from_nat(List.length(&2, U32, kids)), kids}}

def Key.bytes(+k: U32, +kids: Rb.Us()) -> S.Bytes():
  Rb.Names(Key.nums(k, kids), Nil{})

def Block.nums(a: Nat, n: Nat, +hs: Rb.Us()) -> Rb.Us():
  Con{U32.from_nat(a), Con{U32.from_nat(n), Con{U32.from_nat(By.len(Rb.Names(hs, Nil{}))), hs}}}

def Entry.nums(e: Ro.Entry) -> Rb.Us():
  match e:
    case Ro.Entry.block{Ro.Spot{a, n}, k, kids}:
      Block.nums(a, n, Key.nums(k, kids))
    case Ro.Entry.retire{k}:
      Block.nums(0n, 0n, [k])

def Entries.nums(es: List<&2, Ro.Entry>) -> Rb.Us():
  match es:
    case Nil{}:
      Nil{}
    case Con{e, rest}:
      List.append(&2, U32, Entry.nums(e), Entries.nums(rest))

def First.nums(l: Ro.Last) -> Rb.Us():
  match l:
    case Ro.Last.go{}:
      Nil{}
    case Ro.Last.ask{Ro.Spot{a, n}}:
      Block.nums(a, n, Nil{})
    case Ro.Last.wait{_}:
      Nil{}

def Tell.head(w: Ro.Tell) -> Rb.Us():
  match w:
    case Ro.Tell{_, ns, l}:
      List.append(&2, U32, Last.nums(l), Notes.nums(ns))

def Tell.rest(w: Ro.Tell) -> Rb.Us():
  match w:
    case Ro.Tell{es, _, l}:
      List.append(&2, U32, First.nums(l), Entries.nums(es))

# each number fits in a U32
# -------------------------

def Fits(+n: Nat) -> Data:
  {U32.to_nat(U32.from_nat(n)) == n : Nat}

def Block.fits(+a: Nat, +n: Nat, +hs: Rb.Us()) -> Data:
  Gc.And(Fits(a), Gc.And(Fits(n), Fits(By.len(Rb.Names(hs, Nil{})))))

def Entry.fits(e: Ro.Entry) -> Data:
  match e:
    case Ro.Entry.block{Ro.Spot{a, n}, k, +kids}:
      Gc.And(Block.fits(a, n, Key.nums(k, kids)), Fits(List.length(&2, U32, kids)))
    case Ro.Entry.retire{k}:
      Block.fits(0n, 0n, [k])

def Entries.fits(es: List<&2, Ro.Entry>) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{e, rest}:
      Gc.And(Entry.fits(e), Entries.fits(rest))

def Last.fits(l: Ro.Last) -> Data:
  match l:
    case Ro.Last.go{}:
      Unit
    case Ro.Last.ask{Ro.Spot{a, n}}:
      Block.fits(a, n, Nil{})
    case Ro.Last.wait{ts}:
      Fits(List.length(&2, U32, ts))

def Tell.fits(+w: Ro.Tell) -> Data:
  match w:
    case Ro.Tell{+es, +ns, +l}:
      Gc.And(Fits(By.len(Rb.Names(Tell.head(Ro.Tell{es, ns, l}), Nil{}))), Gc.And(Last.fits(l), Entries.fits(es)))

# Rows
# ----

def names.is(ns: Rb.Us(), +cs: S.Bytes()) -> {Rb.Names(ns, cs) == Ro.Names.put(ns, cs) : S.Bytes()}:
  match ns:
    case Nil{}:
      {==}
    case Con{+v, +rest}:
      Equal.cong(S.Bytes(), S.Bytes(), xs => Ro.Name.put(v, xs), Rb.Names(rest, cs), Ro.Names.put(rest, cs), names.is(rest, cs))

def names.two(ns: Rb.Us(), +ms: Rb.Us(), +cs: S.Bytes()) -> {Rb.Names(List.append(&2, U32, ns, ms), cs) == Rb.Names(ns, Rb.Names(ms, cs)) : S.Bytes()}:
  match ns:
    case Nil{}:
      {==}
    case Con{+v, +rest}:
      Equal.cong(S.Bytes(), S.Bytes(), xs => Rb.Name(v, xs), Rb.Names(List.append(&2, U32, rest, ms), cs), Rb.Names(rest, Rb.Names(ms, cs)), names.two(rest, ms, cs))

def names.app(ns: Rb.Us(), +cs: S.Bytes()) -> {Rb.Names(ns, cs) == S.Plus(Rb.Names(ns, Nil{}), cs) : S.Bytes()}:
  match ns:
    case Nil{}:
      {==}
    case Con{+v, +rest}:
      +xs = Rb.Names(rest, Nil{})
      %Equal.sym(S.Bytes(), Rb.Names(rest, cs), S.Plus(xs, cs), names.app(rest, cs)) : {Rb.Name(v, _) == S.Plus(Rb.Name(v, xs), cs) : S.Bytes()}
      %Equal.sym(S.Bytes(), Rb.Name(v, xs), S.Plus(S.Field(v), xs), Rb.name.app(v, xs)) : {Rb.Name(v, S.Plus(xs, cs)) == S.Plus(_, cs) : S.Bytes()}
      %Equal.sym(S.Bytes(), S.Plus(S.Plus(S.Field(v), xs), cs), S.Plus(S.Field(v), S.Plus(xs, cs)), Rb.plus.plus(S.Field(v), xs, cs)) : {Rb.Name(v, S.Plus(xs, cs)) == _ : S.Bytes()}
      Rb.name.app(v, S.Plus(xs, cs))

# a number that fits is the field that the law puts
def num.is(+n: Nat, +tail: S.Bytes(), h: Fits(n)) -> {Rb.Name(U32.from_nat(n), tail) == F.Field.put(n, tail) : S.Bytes()}:
  Equal.cong(Nat, S.Bytes(), k => F.Field.put(k, tail), U32.to_nat(U32.from_nat(n)), n, h)

# the length of hs, and then hs
def bytes.is(+hs: Rb.Us(), +cs: S.Bytes(), +h: Fits(By.len(Rb.Names(hs, Nil{})))) -> {Rb.Name(U32.from_nat(By.len(Rb.Names(hs, Nil{}))), Rb.Names(hs, cs)) == Ro.Bytes.put(Rb.Names(hs, Nil{}), cs) : S.Bytes()}:
  +xs = Rb.Names(hs, Nil{})
  %Equal.sym(S.Bytes(), Rb.Names(hs, cs), S.Plus(xs, cs), names.app(hs, cs)) : {Rb.Name(U32.from_nat(By.len(xs)), _) == Ro.Bytes.put(xs, cs) : S.Bytes()}
  num.is(By.len(xs), S.Plus(xs, cs), h)

def key.is(+k: U32, +kids: Rb.Us(), +cs: S.Bytes(), +h: Fits(List.length(&2, U32, kids))) -> {Rb.Names(Key.nums(k, kids), cs) == Ro.Name.put(k, Ro.Names.list(kids, cs)) : S.Bytes()}:
  +n = List.length(&2, U32, kids)
  %names.is(kids, cs) : {Rb.Names(Key.nums(k, kids), cs) == Ro.Name.put(k, F.Field.put(n, _)) : S.Bytes()}
  Equal.cong(S.Bytes(), S.Bytes(), xs => Ro.Name.put(k, xs), Rb.Name(U32.from_nat(n), Rb.Names(kids, cs)), F.Field.put(n, Rb.Names(kids, cs)), num.is(n, Rb.Names(kids, cs), h))

def block.is(+a: Nat, +n: Nat, +hs: Rb.Us(), +cs: S.Bytes(), h: Block.fits(a, n, hs)) -> {Rb.Names(Block.nums(a, n, hs), cs) == Ro.Entry.put(a, n, Rb.Names(hs, Nil{}), cs) : S.Bytes()}:
  match h:
    case Tuple{+ha, Tuple{+hn, +hl}}:
      +xs = Rb.Names(hs, Nil{})
      +ys = Rb.Name(U32.from_nat(By.len(xs)), Rb.Names(hs, cs))
      %bytes.is(hs, cs, hl) : {Rb.Name(U32.from_nat(a), Rb.Name(U32.from_nat(n), ys)) == F.Field.put(a, F.Field.put(n, _)) : S.Bytes()}
      %num.is(n, ys, hn) : {Rb.Name(U32.from_nat(a), Rb.Name(U32.from_nat(n), ys)) == F.Field.put(a, _) : S.Bytes()}
      num.is(a, Rb.Name(U32.from_nat(n), ys), ha)

def entry.is(e: Ro.Entry, +rest: List<&2, Ro.Entry>, h: Entry.fits(e), next: {Rb.Names(Entries.nums(rest), Nil{}) == Ro.Entries.put(rest) : S.Bytes()}) -> {Rb.Names(Entries.nums(Con{e, rest}), Nil{}) == Ro.Entries.put(Con{e, rest}) : S.Bytes()}:
  match e h:
    case Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids} Tuple{+h, +hk}:
      +hs = {Key.nums(k, kids) : Rb.Us()}
      +zs = {Entries.nums(rest) : Rb.Us()}
      %next : {Rb.Names(List.append(&2, U32, Block.nums(a, n, hs), zs), Nil{}) == Ro.Entry.put(a, n, Ro.Name.put(k, Ro.Names.list(kids, Nil{})), _) : S.Bytes()}
      %key.is(k, kids, Nil{}, hk) : {Rb.Names(List.append(&2, U32, Block.nums(a, n, hs), zs), Nil{}) == Ro.Entry.put(a, n, _, Rb.Names(zs, Nil{})) : S.Bytes()}
      Equal.trans(S.Bytes(), Rb.Names(List.append(&2, U32, Block.nums(a, n, hs), zs), Nil{}), Rb.Names(Block.nums(a, n, hs), Rb.Names(zs, Nil{})), Ro.Entry.put(a, n, Rb.Names(hs, Nil{}), Rb.Names(zs, Nil{})),
        names.two(Block.nums(a, n, hs), zs, Nil{}), block.is(a, n, hs, Rb.Names(zs, Nil{}), h))
    case Ro.Entry.retire{+k} +h:
      +hs = {[k] : Rb.Us()}
      +zs = {Entries.nums(rest) : Rb.Us()}
      %next : {Rb.Names(List.append(&2, U32, Block.nums(0n, 0n, hs), zs), Nil{}) == Ro.Entry.put(0n, 0n, Ro.Name.put(k, Nil{}), _) : S.Bytes()}
      Equal.trans(S.Bytes(), Rb.Names(List.append(&2, U32, Block.nums(0n, 0n, hs), zs), Nil{}), Rb.Names(Block.nums(0n, 0n, hs), Rb.Names(zs, Nil{})), Ro.Entry.put(0n, 0n, Rb.Names(hs, Nil{}), Rb.Names(zs, Nil{})),
        names.two(Block.nums(0n, 0n, hs), zs, Nil{}), block.is(0n, 0n, hs, Rb.Names(zs, Nil{}), h))

def entries.is(es: List<&2, Ro.Entry>, h: Entries.fits(es)) -> {Rb.Names(Entries.nums(es), Nil{}) == Ro.Entries.put(es) : S.Bytes()}:
  match es h:
    case Nil{} _:
      {==}
    case Con{+e, +rest} Tuple{h, g}:
      entry.is(e, rest, h, entries.is(rest, g))

def note.is(n: Ro.Note, +cs: S.Bytes()) -> {Rb.Names(Note.nums(n), cs) == Ro.Note.put(n, cs) : S.Bytes()}:
  match n:
    case Ro.Note.fork{None{}, +t, +at}:
      names.is([2, t, at], cs)
    case Ro.Note.fork{Some{+p}, +t, +at}:
      names.is([9, t, at, p], cs)
    case Ro.Note.ready{+t, +at}:
      names.is([4, t, at], cs)
    case Ro.Note.none{+t}:
      names.is([5, t], cs)
    case Ro.Note.drop{+t}:
      names.is([6, t], cs)

def notes.is(ns: List<&2, Ro.Note>) -> {Rb.Names(Notes.nums(ns), Nil{}) == Ro.Notes.put(ns) : S.Bytes()}:
  match ns:
    case Nil{}:
      {==}
    case Con{+n, +rest}:
      +xs = {Notes.nums(rest) : Rb.Us()}
      %notes.is(rest) : {Rb.Names(List.append(&2, U32, Note.nums(n), xs), Nil{}) == Ro.Note.put(n, _) : S.Bytes()}
      Equal.trans(S.Bytes(), Rb.Names(List.append(&2, U32, Note.nums(n), xs), Nil{}), Rb.Names(Note.nums(n), Rb.Names(xs, Nil{})), Ro.Note.put(n, Rb.Names(xs, Nil{})), names.two(Note.nums(n), xs, Nil{}), note.is(n, Rb.Names(xs, Nil{})))

# The message
# -----------

def total.is(+hs: Rb.Us()) -> {Rb.Total(hs, 0n) == By.len(Rb.Names(hs, Nil{})) : Nat}:
  %Rb.end.is(hs, Nil{}, Nil{}) : {Rb.Total(hs, 0n) == By.len(_) : Nat}
  %Equal.sym(S.Bytes(), S.Plus(Rb.End(hs, Nil{}), Nil{}), Rb.End(hs, Nil{}), K.app.nil(Word(8n), Rb.End(hs, Nil{}))) : {Rb.Total(hs, 0n) == By.len(_) : Nat}
  Rb.total.len(hs, Nil{})

# the bytes that tell leaves are a head and what is after it
def told.is(+hs: Rb.Us(), +es: Rb.Us(), +h: Fits(By.len(Rb.Names(hs, Nil{})))) -> {Rb.Told(hs, es) == Ro.Head.put(Rb.Names(hs, Nil{}), Rb.Names(es, Nil{})) : S.Bytes()}:
  +ns = {List.append(&2, U32, hs, es) : Rb.Us()}
  +xs = Rb.Names(hs, Nil{})
  +ys = Rb.Names(es, Nil{})
  +t = {U32.from_nat(By.len(xs)) : U32}
  %Equal.sym(Nat, Rb.Total(hs, 0n), By.len(xs), total.is(hs)) : {Rb.End(ns, S.Field(U32.from_nat(_))) == Ro.Head.put(xs, ys) : S.Bytes()}
  %K.app.nil(Word(8n), Rb.End(ns, S.Field(t))) : {_ == Ro.Head.put(xs, ys) : S.Bytes()}
  %Equal.sym(S.Bytes(), S.Plus(Rb.End(ns, S.Field(t)), Nil{}), S.Plus(S.Field(t), Rb.Names(ns, Nil{})), Rb.end.is(ns, S.Field(t), Nil{})) : {_ == Ro.Head.put(xs, ys) : S.Bytes()}
  %Rb.name.app(t, Rb.Names(ns, Nil{})) : {_ == Ro.Head.put(xs, ys) : S.Bytes()}
  %Equal.sym(S.Bytes(), Rb.Names(ns, Nil{}), Rb.Names(hs, ys), names.two(hs, es, Nil{})) : {Rb.Name(t, _) == Ro.Head.put(xs, ys) : S.Bytes()}
  bytes.is(hs, ys, h)

def head.is(l: Ro.Last, +ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, h: Last.fits(l), g: Entries.fits(es)) ->
  {Ro.Head.put(Rb.Names(Tell.head(Ro.Tell{es, ns, l}), Nil{}), Rb.Names(Tell.rest(Ro.Tell{es, ns, l}), Nil{})) == Ro.Tell.bytes(Ro.Tell{es, ns, l}) : S.Bytes()}:
  match l h:
    case Ro.Last.go{} _:
      %entries.is(es, g) : {Ro.Head.put(Rb.Names(Con{7, Notes.nums(ns)}, Nil{}), Rb.Names(Entries.nums(es), Nil{})) == Ro.Head.put(Ro.Names.put([7], Ro.Notes.put(ns)), _) : S.Bytes()}
      %notes.is(ns) : {Ro.Head.put(Rb.Names(Con{7, Notes.nums(ns)}, Nil{}), Rb.Names(Entries.nums(es), Nil{})) == Ro.Head.put(Ro.Names.put([7], _), Rb.Names(Entries.nums(es), Nil{})) : S.Bytes()}
      {==}
    case Ro.Last.ask{Ro.Spot{+a, +n}} +h:
      +xs = Rb.Names(Con{0, Notes.nums(ns)}, Nil{})
      +zs = {Entries.nums(es) : Rb.Us()}
      +ys = Rb.Names(List.append(&2, U32, Block.nums(a, n, Nil{}), zs), Nil{})
      %entries.is(es, g) : {Ro.Head.put(xs, ys) == Ro.Head.put(Ro.Names.put([0], Ro.Notes.put(ns)), Ro.Entry.put(a, n, Nil{}, _)) : S.Bytes()}
      %notes.is(ns) : {Ro.Head.put(xs, ys) == Ro.Head.put(Ro.Names.put([0], _), Ro.Entry.put(a, n, Nil{}, Rb.Names(zs, Nil{}))) : S.Bytes()}
      %block.is(a, n, Nil{}, Rb.Names(zs, Nil{}), h) : {Ro.Head.put(xs, ys) == Ro.Head.put(xs, _) : S.Bytes()}
      {==}
    case Ro.Last.wait{+ts} +h:
      +ms = {Notes.nums(ns) : Rb.Us()}
      +ks = {Last.nums(Ro.Last.wait{ts}) : Rb.Us()}
      +ys = Rb.Names(Entries.nums(es), Nil{})
      +xs = Rb.Names(List.append(&2, U32, ks, ms), Nil{})
      %entries.is(es, g) : {Ro.Head.put(xs, ys) == Ro.Head.put(Ro.Names.put([3], Ro.Names.list(ts, Ro.Notes.put(ns))), _) : S.Bytes()}
      %notes.is(ns) : {Ro.Head.put(xs, ys) == Ro.Head.put(Ro.Names.put([3], Ro.Names.list(ts, _)), ys) : S.Bytes()}
      %key.is(3, ts, Rb.Names(ms, Nil{}), h) : {Ro.Head.put(xs, ys) == Ro.Head.put(_, ys) : S.Bytes()}
      %names.two(ks, ms, Nil{}) : {Ro.Head.put(xs, ys) == Ro.Head.put(_, ys) : S.Bytes()}
      {==}

# FACT: the bytes for the numbers of the message w are the bytes of w
def tell.is(w: Ro.Tell, h: Tell.fits(w)) -> {Rb.Told(Tell.head(w), Tell.rest(w)) == Ro.Tell.bytes(w) : S.Bytes()}:
  match w h:
    case Ro.Tell{+es, +ns, +l} Tuple{+h, Tuple{hl, he}}:
      +t = {Ro.Tell{es, ns, l} : Ro.Tell}
      Equal.trans(S.Bytes(), Rb.Told(Tell.head(t), Tell.rest(t)), Ro.Head.put(Rb.Names(Tell.head(t), Nil{}), Rb.Names(Tell.rest(t), Nil{})), Ro.Tell.bytes(t), told.is(Tell.head(t), Tell.rest(t), h), head.is(l, ns, es, hl, he))

# FACT: the pair reads them as w
def tell.read(+w: Ro.Tell, +h: Tell.fits(w)) -> {Rd.Tell.read(Rb.Told(Tell.head(w), Tell.rest(w))) == Some{w} : Maybe<&2, Ro.Tell>}:
  %Equal.sym(S.Bytes(), Rb.Told(Tell.head(w), Tell.rest(w)), Ro.Tell.bytes(w), tell.is(w, h)) : {Rd.Tell.read(_) == Some{w} : Maybe<&2, Ro.Tell>}
  Lm.tell.back(w)
