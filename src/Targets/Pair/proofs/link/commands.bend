# The commands for a role read back
# =================================

import Base
import ../../../shared/target.bend as T
import ../../Model/impl.bend as F
import ../../role.bend as Ro
import ../../read.bend as Rd
import ../../../../Shared/proofs/kit.bend as K
import ./fields.bend as Fi

def Slice() -> Data:
  Ro.Slice<T.Bytes()>

def Say() -> Data:
  Ro.Say<T.Bytes()>

def Row() -> Data:
  Maybe<&2, Rd.Says()>

# How many bytes
# --------------

def slices.size(ss: List<&2, Slice()>, +tail: T.Bytes()) -> Fi.Le(Ro.size(tail), Ro.size(Ro.Slices.put(ss, tail))):
  match ss:
    case Nil{}:
      K.le.refl(Ro.size(tail))
    case Con{Ro.Slice{+cell, +kids, +body}, +rest}:
      +r3 = Ro.Slices.put(rest, tail)
      +r2 = Ro.Bytes.put(body, r3)
      Fi.field.size(U32.to_nat(cell), Ro.Names.list(kids, r2), tail, Fi.list.size(kids, r2, tail, Fi.bytes.size(body, r3, tail, slices.size(rest, tail))))

def handle.size(h: Ro.Handle<T.Bytes()>, +tail: T.Bytes()) -> Fi.Le(Ro.size(tail), Ro.size(Ro.Handle.put(h, tail))):
  match h:
    case Ro.Handle{+root, +ss}:
      +n = List.length(&2, Slice(), ss)
      Fi.field.size(U32.to_nat(root), F.Field.put(n, Ro.Slices.put(ss, tail)), tail, Fi.field.size(n, Ro.Slices.put(ss, tail), tail, slices.size(ss, tail)))

def name.size(+t: U32, +xs: T.Bytes(), +tail: T.Bytes(), +h: Fi.Le(Ro.size(tail), Ro.size(xs))) -> Fi.Le(Ro.size(tail), Ro.size(Ro.Name.put(t, xs))):
  Fi.field.size(U32.to_nat(t), xs, tail, h)

# a command has one byte or more
def say.size(s: Say(), +tail: T.Bytes()) -> Fi.Le(1n+Ro.size(tail), Ro.size(Ro.Say.put(s, tail))):
  match s:
    case Ro.Say.begin{+i}:
      Fi.field.more(1n, Ro.Bytes.put(i, tail), tail, Fi.bytes.size(i, tail, tail, K.le.refl(Ro.size(tail))))
    case Ro.Say.response{+r}:
      Fi.field.more(2n, Ro.Bytes.put(r, tail), tail, Fi.bytes.size(r, tail, tail, K.le.refl(Ro.size(tail))))
    case Ro.Say.submit{+t, +h}:
      Fi.field.more(3n, Ro.Name.put(t, Ro.Handle.put(h, tail)), tail, name.size(t, Ro.Handle.put(h, tail), tail, handle.size(h, tail)))
    case Ro.Say.cancel{+t}:
      Fi.field.more(4n, Ro.Name.put(t, tail), tail, name.size(t, tail, tail, K.le.refl(Ro.size(tail))))
    case Ro.Say.local{+t}:
      Fi.field.more(6n, Ro.Name.put(t, tail), tail, name.size(t, tail, tail, K.le.refl(Ro.size(tail))))
    case Ro.Say.value{+t, +h}:
      Fi.field.more(7n, Ro.Name.put(t, Ro.Handle.put(h, tail)), tail, name.size(t, Ro.Handle.put(h, tail), tail, handle.size(h, tail)))
    case Ro.Say.evict{+cells}:
      Fi.field.more(9n, Ro.Names.list(cells, tail), tail, Fi.list.size(cells, tail, tail, K.le.refl(Ro.size(tail))))
    case Ro.Say.welcome{True{}}:
      Fi.field.more(11n, tail, tail, K.le.refl(Ro.size(tail)))
    case Ro.Say.welcome{False{}}:
      Fi.field.more(12n, tail, tail, K.le.refl(Ro.size(tail)))

def says.size(ss: Rd.Says()) -> Fi.Le(1n+List.length(&2, Say(), ss), Ro.size(Ro.Says.bytes(ss))):
  match ss:
    case Nil{}:
      Fi.field.more(0n, Nil{}, Nil{}, {==})
    case Con{+s, +rest}:
      +n = {1n+List.length(&2, Say(), rest) : Nat}
      +xs = Ro.Says.bytes(rest)
      K.le.trans(1n+n, 1n+Ro.size(xs), Ro.size(Ro.Say.put(s, xs)), K.le.both(n, Ro.size(xs), says.size(rest)), say.size(s, xs))

# Readers
# -------

def slices(ss: List<&2, Slice()>, -A: Data, +tail: T.Bytes(), -next: List<&2, Slice()> -> T.Bytes() -> Maybe<&2, A>, -out: Maybe<&2, A>, h: {next(ss)(tail) == out : Maybe<&2, A>}) ->
  {Rd.Slices.read(List.length(&2, Slice(), ss), A, Ro.Slices.put(ss, tail), next) == out : Maybe<&2, A>}:
  match ss:
    case Nil{}:
      h
    case Con{Ro.Slice{+cell, +kids, +body}, +rest}:
      +r3 = Ro.Slices.put(rest, tail)
      +r2 = Ro.Bytes.put(body, r3)
      Fi.name(A, cell, Ro.Names.list(kids, r2),
        c => q1 => Rd.Names.list(A, q1, k => q2 => Rd.Bytes.read(A, q2, b => q3 => Rd.Slices.read(List.length(&2, Slice(), rest), A, q3, xs => next(Con{Ro.Slice{c, k, b}, xs})))), out,
        Fi.list(A, kids, r2, k => q2 => Rd.Bytes.read(A, q2, b => q3 => Rd.Slices.read(List.length(&2, Slice(), rest), A, q3, xs => next(Con{Ro.Slice{cell, k, b}, xs}))), out,
          Fi.bytes(A, body, r3, b => q3 => Rd.Slices.read(List.length(&2, Slice(), rest), A, q3, xs => next(Con{Ro.Slice{cell, kids, b}, xs})), out,
            slices(rest, A, tail, xs => next(Con{Ro.Slice{cell, kids, body}, xs}), out, h))))

def handle(x: Ro.Handle<T.Bytes()>, -A: Data, +tail: T.Bytes(), -next: Ro.Handle<T.Bytes()> -> T.Bytes() -> Maybe<&2, A>, -out: Maybe<&2, A>, h: {next(x)(tail) == out : Maybe<&2, A>}) ->
  {Rd.Handle.read(A, Ro.Handle.put(x, tail), next) == out : Maybe<&2, A>}:
  match x:
    case Ro.Handle{+root, +ss}:
      +n = List.length(&2, Slice(), ss)
      Fi.name(A, root, F.Field.put(n, Ro.Slices.put(ss, tail)), r => q1 => Rd.Num.read(A, q1, k => q2 => Rd.Slices.read(k, A, q2, xs => next(Ro.Handle{r, xs}))), out,
        Fi.num(A, n, Ro.Slices.put(ss, tail), k => q2 => Rd.Slices.read(k, A, q2, xs => next(Ro.Handle{root, xs})), out,
          slices(ss, A, tail, xs => next(Ro.Handle{root, xs}), out, h)))

def More() -> Type:
  T.Bytes() -> Rd.Says() -> Row()

# the reader of one command goes on with the bytes after it
def say(s: Say(), +tail: T.Bytes(), +rev: Rd.Says(), -more: More(), -out: Row(), h: {more(tail)(Con{s, rev}) == out : Row()}) ->
  {Rd.Num.read(Rd.Says(), Ro.Say.put(s, tail), head => rest => Rd.Says.next(head, rest, rev, more)) == out : Row()}:
  match s:
    case Ro.Say.begin{+i}:
      Fi.num(Rd.Says(), 1n, Ro.Bytes.put(i, tail), head => rest => Rd.Says.next(head, rest, rev, more), out,
        Fi.bytes(Rd.Says(), i, tail, x => rest => more(rest)(Con{Ro.Say.begin{x}, rev}), out, h))
    case Ro.Say.response{+r}:
      Fi.num(Rd.Says(), 2n, Ro.Bytes.put(r, tail), head => rest => Rd.Says.next(head, rest, rev, more), out,
        Fi.bytes(Rd.Says(), r, tail, x => rest => more(rest)(Con{Ro.Say.response{x}, rev}), out, h))
    case Ro.Say.submit{+t, +x}:
      Fi.num(Rd.Says(), 3n, Ro.Name.put(t, Ro.Handle.put(x, tail)), head => rest => Rd.Says.next(head, rest, rev, more), out,
        Fi.name(Rd.Says(), t, Ro.Handle.put(x, tail), k => r1 => Rd.Handle.read(Rd.Says(), r1, y => rest => more(rest)(Con{Ro.Say.submit{k, y}, rev})), out,
          handle(x, Rd.Says(), tail, y => rest => more(rest)(Con{Ro.Say.submit{t, y}, rev}), out, h)))
    case Ro.Say.cancel{+t}:
      Fi.num(Rd.Says(), 4n, Ro.Name.put(t, tail), head => rest => Rd.Says.next(head, rest, rev, more), out,
        Fi.name(Rd.Says(), t, tail, k => rest => more(rest)(Con{Ro.Say.cancel{k}, rev}), out, h))
    case Ro.Say.local{+t}:
      Fi.num(Rd.Says(), 6n, Ro.Name.put(t, tail), head => rest => Rd.Says.next(head, rest, rev, more), out,
        Fi.name(Rd.Says(), t, tail, k => rest => more(rest)(Con{Ro.Say.local{k}, rev}), out, h))
    case Ro.Say.value{+t, +x}:
      Fi.num(Rd.Says(), 7n, Ro.Name.put(t, Ro.Handle.put(x, tail)), head => rest => Rd.Says.next(head, rest, rev, more), out,
        Fi.name(Rd.Says(), t, Ro.Handle.put(x, tail), k => r1 => Rd.Handle.read(Rd.Says(), r1, y => rest => more(rest)(Con{Ro.Say.value{k, y}, rev})), out,
          handle(x, Rd.Says(), tail, y => rest => more(rest)(Con{Ro.Say.value{t, y}, rev}), out, h)))
    case Ro.Say.evict{+cells}:
      Fi.num(Rd.Says(), 9n, Ro.Names.list(cells, tail), head => rest => Rd.Says.next(head, rest, rev, more), out,
        Fi.list(Rd.Says(), cells, tail, ks => rest => more(rest)(Con{Ro.Say.evict{ks}, rev}), out, h))
    case Ro.Say.welcome{True{}}:
      Fi.num(Rd.Says(), 11n, tail, head => rest => Rd.Says.next(head, rest, rev, more), out, h)
    case Ro.Say.welcome{False{}}:
      Fi.num(Rd.Says(), 12n, tail, head => rest => Rd.Says.next(head, rest, rev, more), out, h)

def says(ss: Rd.Says(), steps: Nat, +rev: Rd.Says(), few: Fi.Le(1n+List.length(&2, Say(), ss), steps)) ->
  {Rd.Says.read(steps, Ro.Says.bytes(ss), rev) == Some{K.rev(Say(), rev, ss)} : Row()}:
  match ss steps:
    case Nil{} 0n:
      K.ff({Rd.Says.read(0n, Ro.Says.bytes(Nil{}), rev) == Some{K.rev(Say(), rev, Nil{})} : Row()}, few)
    case Con{+s, +rest} 0n:
      K.ff({Rd.Says.read(0n, Ro.Says.bytes(Con{s, rest}), rev) == Some{K.rev(Say(), rev, Con{s, rest})} : Row()}, few)
    case Nil{} 1n++m:
      Fi.num(Rd.Says(), 0n, Nil{}, head => r => Rd.Says.next(head, r, rev, q => xs => Rd.Says.read(m, q, xs)), Some{K.rev(Say(), rev, Nil{})}, {==})
    case Con{+s, +rest} 1n++m:
      say(s, Ro.Says.bytes(rest), rev, q => xs => Rd.Says.read(m, q, xs), Some{K.rev(Say(), rev, Con{s, rest})}, says(rest, m, Con{s, rev}, few))

# a role reads the row that was written
def says.back(+ss: Rd.Says()) -> {Rd.Says.all(Ro.Says.bytes(ss)) == Some{ss} : Row()}:
  says(ss, Ro.size(Ro.Says.bytes(ss)), Nil{}, says.size(ss))
