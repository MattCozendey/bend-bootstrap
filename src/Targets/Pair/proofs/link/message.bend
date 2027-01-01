# The message of a role reads back
# ================================

import Base
import ../../../shared/target.bend as T
import ../../Model/impl.bend as F
import ../../role.bend as Ro
import ../../read.bend as Rd
import ../../../../Shared/proofs/kit.bend as K
import ./fields.bend as Fi

def Es() -> Data:
  List<&2, Ro.Entry>

def Ns() -> Data:
  List<&2, Ro.Note>

# Entries
# -------

def entry.size(+a: Nat, +n: Nat, +h: T.Bytes(), +tail: T.Bytes()) -> Fi.Le(1n+Ro.size(tail), Ro.size(Ro.Entry.put(a, n, h, tail))):
  +xs = Ro.Bytes.put(h, tail)
  Fi.field.more(a, F.Field.put(n, xs), tail, Fi.field.size(n, xs, tail, Fi.bytes.size(h, tail, tail, K.le.refl(Ro.size(tail)))))

def entries.more(+n: Nat, +a: Nat, +m: Nat, +h: T.Bytes(), +tail: T.Bytes(), +few: Fi.Le(n, Ro.size(tail))) -> Fi.Le(1n+n, Ro.size(Ro.Entry.put(a, m, h, tail))):
  K.le.trans(1n+n, 1n+Ro.size(tail), Ro.size(Ro.Entry.put(a, m, h, tail)), K.le.both(n, Ro.size(tail), few), entry.size(a, m, h, tail))

def entries.size(es: Es()) -> Fi.Le(List.length(&2, Ro.Entry, es), Ro.size(Ro.Entries.put(es))):
  match es:
    case Nil{}:
      {==}
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids}, +rest}:
      entries.more(List.length(&2, Ro.Entry, rest), a, n, Ro.Name.put(k, Ro.Names.list(kids, Nil{})), Ro.Entries.put(rest), entries.size(rest))
    case Con{Ro.Entry.retire{+k}, +rest}:
      entries.more(List.length(&2, Ro.Entry, rest), 0n, 0n, Ro.Name.put(k, Nil{}), Ro.Entries.put(rest), entries.size(rest))

# the names of a block: its key, how many children, and their keys
def block.names(steps: Nat, -A: Data, +k: U32, +kids: Fi.Us(), -next: Fi.Us() -> Maybe<&2, A>, -out: Maybe<&2, A>, few: Fi.Le(2n+List.length(&2, U32, kids), steps),
  h: {next(Con{k, Con{U32.from_nat(List.length(&2, U32, kids)), kids}}) == out : Maybe<&2, A>}) ->
  {Rd.Names.all(steps, A, Ro.Name.put(k, Ro.Names.list(kids, Nil{})), next) == out : Maybe<&2, A>}:
  match steps:
    case 0n:
      K.ff({Rd.Names.all(0n, A, Ro.Name.put(k, Ro.Names.list(kids, Nil{})), next) == out : Maybe<&2, A>}, few)
    case 1n+0n:
      K.ff({Rd.Names.all(1n, A, Ro.Name.put(k, Ro.Names.list(kids, Nil{})), next) == out : Maybe<&2, A>}, few)
    case 2n++m:
      +n = List.length(&2, U32, kids)
      Fi.all.name(1n+m, A, k, Ro.Names.list(kids, Nil{}), next, out,
        Fi.all.count(m, A, n, Ro.Names.put(kids, Nil{}), xs => next(Con{k, xs}), out,
          Fi.all(kids, m, A, xs => next(Con{k, Con{U32.from_nat(n), xs}}), out, few, h)))

def block.size(+k: U32, +kids: Fi.Us()) -> Fi.Le(2n+List.length(&2, U32, kids), Ro.size(Ro.Name.put(k, Ro.Names.list(kids, Nil{})))):
  +n = List.length(&2, U32, kids)
  +xs = Ro.Names.put(kids, Nil{})
  +ys = F.Field.put(n, xs)
  K.le.trans(2n+n, 1n+Ro.size(ys), Ro.size(F.Field.put(U32.to_nat(k), ys)),
    K.le.trans(1n+n, 1n+Ro.size(xs), Ro.size(ys), Fi.names.count(kids, Nil{}), Fi.field.more(n, xs, xs, K.le.refl(Ro.size(xs)))),
    Fi.field.more(U32.to_nat(k), ys, ys, K.le.refl(Ro.size(ys))))

def entries.open(bs: T.Bytes(), -m: Nat, -rev: Es(), -out: Maybe<&2, Es()>, some: Fi.Le(1n, Ro.size(bs)),
  h: {Rd.Num.read(Es(), bs, a => r1 => Rd.Num.read(Es(), r1, n => r2 => Rd.Bytes.read(Es(), r2, +h => r3 =>
        Rd.Names.all(Ro.size(h), Es(), h, xs => Rd.Entry.of(Es(), a, n, xs, e => Rd.Entries.read(m, r3, Con{e, rev})))))) == out : Maybe<&2, Es()>}) ->
  {Rd.Entries.read(1n+m, bs, rev) == out : Maybe<&2, Es()>}:
  match bs:
    case Nil{}:
      K.ff({Rd.Entries.read(1n+m, Nil{}, rev) == out : Maybe<&2, Es()>}, some)
    case Con{_, _}:
      h

def entry(+a: Nat, +n: Nat, +h: T.Bytes(), +tail: T.Bytes(), +m: Nat, -rev: Es(), -out: Maybe<&2, Es()>,
  e: {Rd.Names.all(Ro.size(h), Es(), h, xs => Rd.Entry.of(Es(), a, n, xs, y => Rd.Entries.read(m, tail, Con{y, rev}))) == out : Maybe<&2, Es()>}) ->
  {Rd.Entries.read(1n+m, Ro.Entry.put(a, n, h, tail), rev) == out : Maybe<&2, Es()>}:
  entries.open(Ro.Entry.put(a, n, h, tail), m, rev, out, K.le.trans(1n, 1n+Ro.size(tail), Ro.size(Ro.Entry.put(a, n, h, tail)), K.le.of_zero(Ro.size(tail)), entry.size(a, n, h, tail)),
    Fi.num(Es(), a, F.Field.put(n, Ro.Bytes.put(h, tail)), x => r1 => Rd.Num.read(Es(), r1, z => r2 => Rd.Bytes.read(Es(), r2, +q => r3 =>
        Rd.Names.all(Ro.size(q), Es(), q, xs => Rd.Entry.of(Es(), x, z, xs, y => Rd.Entries.read(m, r3, Con{y, rev}))))), out,
      Fi.num(Es(), n, Ro.Bytes.put(h, tail), z => r2 => Rd.Bytes.read(Es(), r2, +q => r3 =>
          Rd.Names.all(Ro.size(q), Es(), q, xs => Rd.Entry.of(Es(), a, z, xs, y => Rd.Entries.read(m, r3, Con{y, rev})))), out,
        Fi.bytes(Es(), h, tail, +q => r3 => Rd.Names.all(Ro.size(q), Es(), q, xs => Rd.Entry.of(Es(), a, n, xs, y => Rd.Entries.read(m, r3, Con{y, rev}))), out, e))))

def entries(es: Es(), steps: Nat, +rev: Es(), few: Fi.Le(List.length(&2, Ro.Entry, es), steps)) ->
  {Rd.Entries.read(steps, Ro.Entries.put(es), rev) == Some{K.rev(Ro.Entry, rev, es)} : Maybe<&2, Es()>}:
  match es steps:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+_:
      {==}
    case Con{+x, +rest} 0n:
      K.ff({Rd.Entries.read(0n, Ro.Entries.put(Con{x, rest}), rev) == Some{K.rev(Ro.Entry, rev, Con{x, rest})} : Maybe<&2, Es()>}, few)
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids}, +rest} 1n++m:
      +h = Ro.Name.put(k, Ro.Names.list(kids, Nil{}))
      +x = {Ro.Entry.block{Ro.Spot{a, n}, k, kids} : Ro.Entry}
      entry(a, n, h, Ro.Entries.put(rest), m, rev, Some{K.rev(Ro.Entry, rev, Con{x, rest})},
        block.names(Ro.size(h), Es(), k, kids, xs => Rd.Entry.of(Es(), a, n, xs, y => Rd.Entries.read(m, Ro.Entries.put(rest), Con{y, rev})), Some{K.rev(Ro.Entry, rev, Con{x, rest})},
          block.size(k, kids), entries(rest, m, Con{x, rev}, few)))
    case Con{Ro.Entry.retire{+k}, +rest} 1n++m:
      +h = Ro.Name.put(k, Nil{})
      +x = {Ro.Entry.retire{k} : Ro.Entry}
      entry(0n, 0n, h, Ro.Entries.put(rest), m, rev, Some{K.rev(Ro.Entry, rev, Con{x, rest})},
        Fi.all(Con{k, Nil{}}, Ro.size(h), Es(), xs => Rd.Entry.of(Es(), 0n, 0n, xs, y => Rd.Entries.read(m, Ro.Entries.put(rest), Con{y, rev})), Some{K.rev(Ro.Entry, rev, Con{x, rest})},
          Fi.names.count(Con{k, Nil{}}, Nil{}), entries(rest, m, Con{x, rev}, few)))

def entries.back(+es: Es()) -> {Rd.Entries.all(Ro.Entries.put(es)) == Some{es} : Maybe<&2, Es()>}:
  entries(es, Ro.size(Ro.Entries.put(es)), Nil{}, entries.size(es))

# Notes
# -----

def note.more(+k: U32, +ks: Fi.Us(), +tail: T.Bytes()) -> Fi.Le(1n+Ro.size(tail), Ro.size(Ro.Names.put(Con{k, ks}, tail))):
  Fi.field.more(U32.to_nat(k), Ro.Names.put(ks, tail), tail, Fi.names.size(ks, tail, tail, K.le.refl(Ro.size(tail))))

def note.size(x: Ro.Note, +tail: T.Bytes()) -> Fi.Le(1n+Ro.size(tail), Ro.size(Ro.Note.put(x, tail))):
  match x:
    case Ro.Note.fork{None{}, +t, +at}:
      note.more(2, [t, at], tail)
    case Ro.Note.fork{Some{+p}, +t, +at}:
      note.more(9, [t, at, p], tail)
    case Ro.Note.ready{+t, +at}:
      note.more(4, [t, at], tail)
    case Ro.Note.none{+t}:
      note.more(5, [t], tail)
    case Ro.Note.drop{+t}:
      note.more(6, [t], tail)

def notes.size(ns: Ns()) -> Fi.Le(List.length(&2, Ro.Note, ns), Ro.size(Ro.Notes.put(ns))):
  match ns:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +n = List.length(&2, Ro.Note, rest)
      +xs = Ro.Notes.put(rest)
      K.le.trans(1n+n, 1n+Ro.size(xs), Ro.size(Ro.Note.put(x, xs)), K.le.both(n, Ro.size(xs), notes.size(rest)), note.size(x, xs))

def notes.open(bs: T.Bytes(), -m: Nat, -rev: Ns(), -out: Maybe<&2, Ns()>, some: Fi.Le(1n, Ro.size(bs)),
  h: {Rd.Num.read(Ns(), bs, k => rest => Rd.Notes.next(k, rest, rev, r => xs => Rd.Notes.read(m, r, xs))) == out : Maybe<&2, Ns()>}) ->
  {Rd.Notes.read(1n+m, bs, rev) == out : Maybe<&2, Ns()>}:
  match bs:
    case Nil{}:
      K.ff({Rd.Notes.read(1n+m, Nil{}, rev) == out : Maybe<&2, Ns()>}, some)
    case Con{_, _}:
      h

def More() -> Type:
  T.Bytes() -> Ns() -> Maybe<&2, Ns()>

def two(+t: U32, +at: U32, +tail: T.Bytes(), +rev: Ns(), -more: More(), -note: U32 -> U32 -> Ro.Note, -out: Maybe<&2, Ns()>, h: {more(tail)(Con{note(t)(at), rev}) == out : Maybe<&2, Ns()>}) ->
  {Rd.Name.read(Ns(), Ro.Names.put([t, at], tail), i => r => Rd.Name.read(Ns(), r, j => rest => more(rest)(Con{note(i)(j), rev}))) == out : Maybe<&2, Ns()>}:
  Fi.name(Ns(), t, Ro.Name.put(at, tail), i => r => Rd.Name.read(Ns(), r, j => rest => more(rest)(Con{note(i)(j), rev})), out,
    Fi.name(Ns(), at, tail, j => rest => more(rest)(Con{note(t)(j), rev}), out, h))

def note(x: Ro.Note, +tail: T.Bytes(), +rev: Ns(), -more: More(), -out: Maybe<&2, Ns()>, h: {more(tail)(Con{x, rev}) == out : Maybe<&2, Ns()>}) ->
  {Rd.Num.read(Ns(), Ro.Note.put(x, tail), k => rest => Rd.Notes.next(k, rest, rev, more)) == out : Maybe<&2, Ns()>}:
  match x:
    case Ro.Note.fork{None{}, +t, +at}:
      Fi.num(Ns(), 2n, Ro.Names.put([t, at], tail), k => rest => Rd.Notes.next(k, rest, rev, more), out,
        two(t, at, tail, rev, more, i => j => Ro.Note.fork{None{}, i, j}, out, h))
    case Ro.Note.fork{Some{+p}, +t, +at}:
      Fi.num(Ns(), 9n, Ro.Names.put([t, at, p], tail), k => rest => Rd.Notes.next(k, rest, rev, more), out,
        Fi.name(Ns(), t, Ro.Names.put([at, p], tail), i => r => Rd.Name.read(Ns(), r, j => r2 => Rd.Name.read(Ns(), r2, l => rest => more(rest)(Con{Ro.Note.fork{Some{l}, i, j}, rev}))), out,
          two(at, p, tail, rev, more, j => l => Ro.Note.fork{Some{l}, t, j}, out, h)))
    case Ro.Note.ready{+t, +at}:
      Fi.num(Ns(), 4n, Ro.Names.put([t, at], tail), k => rest => Rd.Notes.next(k, rest, rev, more), out,
        two(t, at, tail, rev, more, i => j => Ro.Note.ready{i, j}, out, h))
    case Ro.Note.none{+t}:
      Fi.num(Ns(), 5n, Ro.Names.put([t], tail), k => rest => Rd.Notes.next(k, rest, rev, more), out,
        Fi.name(Ns(), t, tail, i => rest => more(rest)(Con{Ro.Note.none{i}, rev}), out, h))
    case Ro.Note.drop{+t}:
      Fi.num(Ns(), 6n, Ro.Names.put([t], tail), k => rest => Rd.Notes.next(k, rest, rev, more), out,
        Fi.name(Ns(), t, tail, i => rest => more(rest)(Con{Ro.Note.drop{i}, rev}), out, h))

def notes(ns: Ns(), steps: Nat, +rev: Ns(), few: Fi.Le(List.length(&2, Ro.Note, ns), steps)) ->
  {Rd.Notes.read(steps, Ro.Notes.put(ns), rev) == Some{K.rev(Ro.Note, rev, ns)} : Maybe<&2, Ns()>}:
  match ns steps:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+_:
      {==}
    case Con{+x, +rest} 0n:
      K.ff({Rd.Notes.read(0n, Ro.Notes.put(Con{x, rest}), rev) == Some{K.rev(Ro.Note, rev, Con{x, rest})} : Maybe<&2, Ns()>}, few)
    case Con{+x, +rest} 1n++m:
      +xs = Ro.Notes.put(rest)
      notes.open(Ro.Note.put(x, xs), m, rev, Some{K.rev(Ro.Note, rev, Con{x, rest})},
        K.le.trans(1n, 1n+Ro.size(xs), Ro.size(Ro.Note.put(x, xs)), K.le.of_zero(Ro.size(xs)), note.size(x, xs)),
        note(x, xs, rev, r => ys => Rd.Notes.read(m, r, ys), Some{K.rev(Ro.Note, rev, Con{x, rest})}, notes(rest, m, Con{x, rev}, few)))

def notes.back(+ns: Ns()) -> {Rd.Notes.read(Ro.size(Ro.Notes.put(ns)), Ro.Notes.put(ns), Nil{}) == Some{ns} : Maybe<&2, Ns()>}:
  notes(ns, Ro.size(Ro.Notes.put(ns)), Nil{}, notes.size(ns))

# The message
# -----------

def both(+last: Ro.Last, +ns: Ns(), +es: Es()) ->
  {Rd.Tell.of(last, Rd.Notes.read(Ro.size(Ro.Notes.put(ns)), Ro.Notes.put(ns), Nil{}), Rd.Entries.all(Ro.Entries.put(es))) == Some{Ro.Tell{es, ns, last}} : Maybe<&2, Ro.Tell>}:
  %Equal.sym(Maybe<&2, Ns()>, Rd.Notes.read(Ro.size(Ro.Notes.put(ns)), Ro.Notes.put(ns), Nil{}), Some{ns}, notes.back(ns)) :
    {Rd.Tell.of(last, _, Rd.Entries.all(Ro.Entries.put(es))) == Some{Ro.Tell{es, ns, last}} : Maybe<&2, Ro.Tell>}
  %Equal.sym(Maybe<&2, Es()>, Rd.Entries.all(Ro.Entries.put(es)), Some{es}, entries.back(es)) : {Rd.Tell.of(last, Some{ns}, _) == Some{Ro.Tell{es, ns, last}} : Maybe<&2, Ro.Tell>}
  {==}

def head(+k: Nat, +ns: T.Bytes(), +es: T.Bytes(), -out: Maybe<&2, Ro.Tell>, h: {Rd.Tell.next(k, ns, es) == out : Maybe<&2, Ro.Tell>}) ->
  {Rd.Tell.read(Ro.Head.put(F.Field.put(k, ns), es)) == out : Maybe<&2, Ro.Tell>}:
  Fi.bytes(Ro.Tell, F.Field.put(k, ns), es, xs => ys => Rd.Num.read(Ro.Tell, xs, i => r => Rd.Tell.next(i, r, ys)), out,
    Fi.num(Ro.Tell, k, ns, i => r => Rd.Tell.next(i, r, es), out, h))

# the pair reads the message that a role wrote
def tell.back(w: Ro.Tell) -> {Rd.Tell.read(Ro.Tell.bytes(w)) == Some{w} : Maybe<&2, Ro.Tell>}:
  match w:
    case Ro.Tell{+es, +ns, Ro.Last.go{}}:
      head(7n, Ro.Notes.put(ns), Ro.Entries.put(es), Some{Ro.Tell{es, ns, Ro.Last.go{}}}, both(Ro.Last.go{}, ns, es))
    case Ro.Tell{+es, +ns, Ro.Last.wait{+ts}}:
      +xs = Ro.Notes.put(ns)
      +ys = Ro.Entries.put(es)
      +w1 = {Ro.Tell{es, ns, Ro.Last.wait{ts}} : Ro.Tell}
      head(3n, Ro.Names.list(ts, xs), ys, Some{w1},
        Fi.list(Ro.Tell, ts, xs, us => +rest => Rd.Tell.of(Ro.Last.wait{us}, Rd.Notes.read(Ro.size(rest), rest, Nil{}), Rd.Entries.all(ys)), Some{w1}, both(Ro.Last.wait{ts}, ns, es)))
    case Ro.Tell{+es, +ns, Ro.Last.ask{Ro.Spot{+a, +n}}}:
      +xs = Ro.Notes.put(ns)
      +ys = Ro.Entries.put(es)
      +w1 = {Ro.Tell{es, ns, Ro.Last.ask{Ro.Spot{a, n}}} : Ro.Tell}
      head(0n, xs, Ro.Entry.put(a, n, Nil{}, ys), Some{w1},
        Fi.num(Ro.Tell, a, F.Field.put(n, Ro.Bytes.put(Nil{}, ys)), i => r1 => Rd.Num.read(Ro.Tell, r1, j => r2 => Rd.Bytes.read(Ro.Tell, r2, _ => +rest =>
            Rd.Tell.of(Ro.Last.ask{Ro.Spot{i, j}}, Rd.Notes.read(Ro.size(xs), xs, Nil{}), Rd.Entries.all(rest)))), Some{w1},
          Fi.num(Ro.Tell, n, Ro.Bytes.put(Nil{}, ys), j => r2 => Rd.Bytes.read(Ro.Tell, r2, _ => +rest =>
              Rd.Tell.of(Ro.Last.ask{Ro.Spot{a, j}}, Rd.Notes.read(Ro.size(xs), xs, Nil{}), Rd.Entries.all(rest))), Some{w1},
            Fi.bytes(Ro.Tell, Nil{}, ys, _ => +rest => Rd.Tell.of(Ro.Last.ask{Ro.Spot{a, n}}, Rd.Notes.read(Ro.size(xs), xs, Nil{}), Rd.Entries.all(rest)), Some{w1},
              both(Ro.Last.ask{Ro.Spot{a, n}}, ns, es)))))
