# Reading what a role gets and says
# =================================
#
# next gets what was read and the bytes after it. Each reader is linear in the bytes.

import Base
import ../shared/target.bend as T
import ./Model/impl.bend as F
import ./role.bend as Ro

def Us() -> Data:
  List<&2, U32>

def Us.if(is_in: Bool, x: U32, rest: Us()) -> Us():
  match is_in:
    case True{}: Con{x, rest}
    case False{}: rest

def Num.of(-A: Data, f: Maybe<&2, F.Field>, next: Nat -> T.Bytes() -> Maybe<&2, A>) -> Maybe<&2, A>:
  match f:
    case Some{F.Field{n, rest}}: next(n)(rest)
    case None{}: None{}

def Num.read(-A: Data, bs: T.Bytes(), next: Nat -> T.Bytes() -> Maybe<&2, A>) -> Maybe<&2, A>:
  Num.of(A, F.Field.read(bs), next)

def Name.read(-A: Data, bs: T.Bytes(), next: U32 -> T.Bytes() -> Maybe<&2, A>) -> Maybe<&2, A>:
  Num.read(A, bs, n => next(U32.from_nat(n)))

def Names.read(n: Nat, -A: Data, bs: T.Bytes(), next: Us() -> T.Bytes() -> Maybe<&2, A>) -> Maybe<&2, A>:
  match n:
    case 0n: next(Nil{})(bs)
    case 1n+m: Name.read(A, bs, x => rest => Names.read(m, A, rest, xs => next(Con{x, xs})))

def Names.list(-A: Data, bs: T.Bytes(), next: Us() -> T.Bytes() -> Maybe<&2, A>) -> Maybe<&2, A>:
  Num.read(A, bs, n => rest => Names.read(n, A, rest, next))

def Bytes.take(n: Nat, -A: Data, bs: T.Bytes(), next: T.Bytes() -> T.Bytes() -> Maybe<&2, A>) -> Maybe<&2, A>:
  match n bs:
    case 0n rest: next(Nil{})(rest)
    case 1n+m Con{b, rest}: Bytes.take(m, A, rest, xs => next(Con{b, xs}))
    case 1n+_ Nil{}: None{}

def Bytes.read(-A: Data, bs: T.Bytes(), next: T.Bytes() -> T.Bytes() -> Maybe<&2, A>) -> Maybe<&2, A>:
  Num.read(A, bs, n => rest => Bytes.take(n, A, rest, next))

def Slices.read(n: Nat, -A: Data, bs: T.Bytes(), next: List<&2, Ro.Slice<T.Bytes()>> -> T.Bytes() -> Maybe<&2, A>) -> Maybe<&2, A>:
  match n:
    case 0n: next(Nil{})(bs)
    case 1n+m:
      Name.read(A, bs, cell => r1 => Names.list(A, r1, kids => r2 => Bytes.read(A, r2, body => r3 =>
        Slices.read(m, A, r3, ss => next(Con{Ro.Slice{cell, kids, body}, ss})))))

def Handle.read(-A: Data, bs: T.Bytes(), next: Ro.Handle<T.Bytes()> -> T.Bytes() -> Maybe<&2, A>) -> Maybe<&2, A>:
  Name.read(A, bs, root => r1 => Num.read(A, r1, n => r2 => Slices.read(n, A, r2, ss => next(Ro.Handle{root, ss}))))

def Says() -> Data:
  List<&2, Ro.Say<T.Bytes()>>

# more gets the rest of the row and the commands so far, the last one first
def Says.next(head: Nat, bs: T.Bytes(), +rev: Says(), more: T.Bytes() -> Says() -> Maybe<&2, Says()>) -> Maybe<&2, Says()>:
  match head:
    case 0n: Some{List.reverse(&2, Ro.Say<T.Bytes()>, rev)}
    case 1n: Bytes.read(Says(), bs, i => rest => more(rest)(Con{Ro.Say.begin{i}, rev}))
    case 2n: Bytes.read(Says(), bs, r => rest => more(rest)(Con{Ro.Say.response{r}, rev}))
    case 3n: Name.read(Says(), bs, t => r1 => Handle.read(Says(), r1, h => rest => more(rest)(Con{Ro.Say.submit{t, h}, rev})))
    case 4n: Name.read(Says(), bs, t => rest => more(rest)(Con{Ro.Say.cancel{t}, rev}))
    case 6n: Name.read(Says(), bs, t => rest => more(rest)(Con{Ro.Say.local{t}, rev}))
    case 7n: Name.read(Says(), bs, t => r1 => Handle.read(Says(), r1, h => rest => more(rest)(Con{Ro.Say.value{t, h}, rev})))
    case 9n: Names.list(Says(), bs, cells => rest => more(rest)(Con{Ro.Say.evict{cells}, rev}))
    case 11n: more(bs)(Con{Ro.Say.welcome{True{}}, rev})
    case 12n: more(bs)(Con{Ro.Say.welcome{False{}}, rev})
    case _: None{}

# a row ends with 0. steps: at least the number of its commands
def Says.read(steps: Nat, bs: T.Bytes(), rev: Says()) -> Maybe<&2, Says()>:
  match steps:
    case 0n: None{}
    case 1n+m: Num.read(Says(), bs, head => rest => Says.next(head, rest, rev, r => ss => Says.read(m, r, ss)))

def Says.all(+bs: T.Bytes()) -> Maybe<&2, Says()>:
  Says.read(Ro.size(bs), bs, Nil{})

# all names to the end. steps: at least their number
def Names.all(steps: Nat, -A: Data, bs: T.Bytes(), next: Us() -> Maybe<&2, A>) -> Maybe<&2, A>:
  match steps bs:
    case _ Nil{}: next(Nil{})
    case 0n Con{_, _}: None{}
    case 1n+m Con{b, more}: Name.read(A, Con{b, more}, x => rest => Names.all(m, A, rest, xs => next(Con{x, xs})))

def Entry.of(-A: Data, a: Nat, n: Nat, names: Us(), next: Ro.Entry -> Maybe<&2, A>) -> Maybe<&2, A>:
  match names:
    case Con{k, Nil{}}: next(Ro.Entry.retire{k})
    case Con{k, Con{_, kids}}: next(Ro.Entry.block{Ro.Spot{a, n}, k, kids})
    case Nil{}: None{}

# steps: at least the number of the entries
def Entries.read(steps: Nat, bs: T.Bytes(), rev: List<&2, Ro.Entry>) -> Maybe<&2, List<&2, Ro.Entry>>:
  match steps bs:
    case _ Nil{}: Some{List.reverse(&2, Ro.Entry, rev)}
    case 0n Con{_, _}: None{}
    case 1n+m Con{b, more}:
      Num.read(List<&2, Ro.Entry>, Con{b, more}, a => r1 => Num.read(List<&2, Ro.Entry>, r1, n => r2 => Bytes.read(List<&2, Ro.Entry>, r2, +h => r3 =>
        Names.all(Ro.size(h), List<&2, Ro.Entry>, h, xs => Entry.of(List<&2, Ro.Entry>, a, n, xs, e => Entries.read(m, r3, Con{e, rev}))))))

def Entries.all(+bs: T.Bytes()) -> Maybe<&2, List<&2, Ro.Entry>>:
  Entries.read(Ro.size(bs), bs, Nil{})

def Notes.next(k: Nat, bs: T.Bytes(), +rev: List<&2, Ro.Note>, more: T.Bytes() -> List<&2, Ro.Note> -> Maybe<&2, List<&2, Ro.Note>>) -> Maybe<&2, List<&2, Ro.Note>>:
  match k:
    case 2n: Name.read(List<&2, Ro.Note>, bs, t => r => Name.read(List<&2, Ro.Note>, r, at => rest => more(rest)(Con{Ro.Note.fork{None{}, t, at}, rev})))
    case 9n: Name.read(List<&2, Ro.Note>, bs, t => r => Name.read(List<&2, Ro.Note>, r, at => r2 => Name.read(List<&2, Ro.Note>, r2, p => rest => more(rest)(Con{Ro.Note.fork{Some{p}, t, at}, rev}))))
    case 4n: Name.read(List<&2, Ro.Note>, bs, t => r => Name.read(List<&2, Ro.Note>, r, at => rest => more(rest)(Con{Ro.Note.ready{t, at}, rev})))
    case 5n: Name.read(List<&2, Ro.Note>, bs, t => rest => more(rest)(Con{Ro.Note.none{t}, rev}))
    case 6n: Name.read(List<&2, Ro.Note>, bs, t => rest => more(rest)(Con{Ro.Note.drop{t}, rev}))
    case _: None{}

# steps: at least the number of the notes
def Notes.read(steps: Nat, bs: T.Bytes(), rev: List<&2, Ro.Note>) -> Maybe<&2, List<&2, Ro.Note>>:
  match steps bs:
    case _ Nil{}: Some{List.reverse(&2, Ro.Note, rev)}
    case 0n Con{_, _}: None{}
    case 1n+m Con{b, more}: Num.read(List<&2, Ro.Note>, Con{b, more}, k => rest => Notes.next(k, rest, rev, r => ns => Notes.read(m, r, ns)))

def Tell.of(last: Ro.Last, ns: Maybe<&2, List<&2, Ro.Note>>, es: Maybe<&2, List<&2, Ro.Entry>>) -> Maybe<&2, Ro.Tell>:
  match ns es:
    case Some{ns} Some{es}: Some{Ro.Tell{es, ns, last}}
    case _ _: None{}

def Tell.next(k: Nat, +ns: T.Bytes(), +es: T.Bytes()) -> Maybe<&2, Ro.Tell>:
  match k:
    case 0n: Num.read(Ro.Tell, es, a => r1 => Num.read(Ro.Tell, r1, n => r2 => Bytes.read(Ro.Tell, r2, _ => +rest =>
      Tell.of(Ro.Last.ask{Ro.Spot{a, n}}, Notes.read(Ro.size(ns), ns, Nil{}), Entries.all(rest)))))
    case 7n: Tell.of(Ro.Last.go{}, Notes.read(Ro.size(ns), ns, Nil{}), Entries.all(es))
    case 3n: Names.list(Ro.Tell, ns, ts => +rest => Tell.of(Ro.Last.wait{ts}, Notes.read(Ro.size(rest), rest, Nil{}), Entries.all(es)))
    case _: None{}

def Tell.read(bs: T.Bytes()) -> Maybe<&2, Ro.Tell>:
  Bytes.read(Ro.Tell, bs, head => es => Num.read(Ro.Tell, head, k => ns => Tell.next(k, ns, es)))
