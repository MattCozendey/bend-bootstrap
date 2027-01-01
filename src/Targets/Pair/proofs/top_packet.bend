# A message of a role as the host reads it
# ========================================

import Base
import ../../shared/target.bend as T
import ../../../Shared/proofs/kit.bend as K
import ../Model/impl.bend as F
import ../Model/proofs/pack.bend as Pk
import ../packet.bend as Q
import ../role.bend as Ro
import ./link/fields.bend as Fi
import ./link/message.bend as Me

def B8() -> Data:
  Word(8n)

def rev.back(-A: Data, +xs: List<&2, A>) -> {List.reverse(&2, A, K.rev(A, xs, Nil{})) == xs : List<&2, A>}:
  Equal.trans(List<&2, A>, K.rev(A, K.rev(A, xs, Nil{}), Nil{}), K.app(A, xs, Nil{}), xs, K.rev.rev(A, xs, Nil{}, Nil{}), K.app.nil(A, xs))

def entry(e: Ro.Entry) -> Q.Entry:
  match e:
    case Ro.Entry.block{Ro.Spot{a, n}, k, kids}: Q.Entry{a, n, Ro.Name.put(k, Ro.Names.list(kids, Nil{}))}
    case Ro.Entry.retire{k}: Q.Entry{0n, 0n, Ro.Name.put(k, Nil{})}

def entries(es: List<&2, Ro.Entry>) -> List<&2, Q.Entry>:
  match es:
    case Nil{}: Nil{}
    case Con{e, rest}: Con{entry(e), entries(rest)}

def MC() -> Data:
  Maybe<&2, Q.Cut>

def cut.take(bs: T.Bytes(), +tail: T.Bytes(), +rev: T.Bytes()) -> {Q.Cut.take(Ro.size(bs), List.append(&2, B8(), bs, tail), rev) == Some{Q.Cut{List.reverse(&2, B8(), K.rev(B8(), bs, rev)), tail}} : MC()}:
  match bs:
    case Nil{}: {==}
    case Con{+b, +rest}: cut.take(rest, tail, Con{b, rev})

def cut.read(+bs: T.Bytes(), +tail: T.Bytes()) -> {Q.Cut.read(F.Field.read(Ro.Bytes.put(bs, tail))) == Some{Q.Cut{bs, tail}} : MC()}:
  %Equal.sym(Maybe<&2, F.Field>, F.Field.read(Ro.Bytes.put(bs, tail)), Some{F.Field{Ro.size(bs), List.append(&2, B8(), bs, tail)}}, Pk.read_after_put(Ro.size(bs), List.append(&2, B8(), bs, tail))) : {Q.Cut.read(_) == Some{Q.Cut{bs, tail}} : MC()}
  %rev.back(B8(), bs) : {Q.Cut.take(Ro.size(bs), List.append(&2, B8(), bs, tail), Nil{}) == Some{Q.Cut{_, tail}} : MC()}
  cut.take(bs, tail, Nil{})

def MR() -> Data:
  Maybe<&2, Q.Read>

def one.read(+rev: List<&2, Q.Entry>, +a: Nat, +n: Nat, +h: T.Bytes(), +tail: T.Bytes()) -> {Q.Read.address(rev, F.Field.read(Ro.Entry.put(a, n, h, tail))) == Some{Q.Read{Con{Q.Entry{a, n, h}, rev}, tail}} : MR()}:
  %Equal.sym(Maybe<&2, F.Field>, F.Field.read(Ro.Entry.put(a, n, h, tail)), Some{F.Field{a, F.Field.put(n, Ro.Bytes.put(h, tail))}}, Pk.read_after_put(a, F.Field.put(n, Ro.Bytes.put(h, tail)))) : {Q.Read.address(rev, _) == Some{Q.Read{Con{Q.Entry{a, n, h}, rev}, tail}} : MR()}
  %Equal.sym(Maybe<&2, F.Field>, F.Field.read(F.Field.put(n, Ro.Bytes.put(h, tail))), Some{F.Field{n, Ro.Bytes.put(h, tail)}}, Pk.read_after_put(n, Ro.Bytes.put(h, tail))) : {Q.Read.size(rev, a, _) == Some{Q.Read{Con{Q.Entry{a, n, h}, rev}, tail}} : MR()}
  %Equal.sym(MC(), Q.Cut.read(F.Field.read(Ro.Bytes.put(h, tail))), Some{Q.Cut{h, tail}}, cut.read(h, tail)) : {Q.Read.add(rev, a, n, _) == Some{Q.Read{Con{Q.Entry{a, n, h}, rev}, tail}} : MR()}
  {==}

def MP() -> Data:
  Maybe<&2, Q.Packet>

def no.le(-G: Type, h: Fi.Le(1n, 0n)) -> G:
  K.ff(G, h)

def no.le.succ(-G: Type, -m: Nat, h: Fi.Le(1n+m, 0n)) -> G:
  K.ff(G, h)

def le.pred(-a: Nat, -b: Nat, h: Fi.Le(1n+a, 1n+b)) -> Fi.Le(a, b):
  h

def some.entry(+a: Nat, +n: Nat, +h: T.Bytes(), +tail: T.Bytes()) -> Fi.Le(1n, Ro.size(Ro.Entry.put(a, n, h, tail))):
  Me.entries.more(0n, a, n, h, tail, K.le.of_zero(Ro.size(tail)))

def open(bs: T.Bytes(), -b: Word(8n), -left: T.Bytes(), -h: T.Bytes(), -rev: List<&2, Q.Entry>, some: Fi.Le(1n, Ro.size(bs))) ->
  {Q.Packet.entries(Con{b, left}, h, Some{Q.Read{rev, bs}}) == Q.Packet.entries(left, h, Q.Read.address(rev, F.Field.read(bs))) : MP()}:
  match bs:
    case Con{_, _}: {==}
    case Nil{}: no.le({Q.Packet.entries(Con{b, left}, h, Some{Q.Read{rev, Nil{}}}) == Q.Packet.entries(left, h, Q.Read.address(rev, F.Field.read(Nil{}))) : MP()}, some)

def last(left: T.Bytes(), -h: T.Bytes(), -rev: List<&2, Q.Entry>) -> {Q.Packet.entries(left, h, Some{Q.Read{rev, Nil{}}}) == Some{Q.Packet{h, List.reverse(&2, Q.Entry, rev)}} : MP()}:
  match left:
    case Nil{}: {==}
    case Con{_, _}: {==}

# one entry more, with a byte to spend for it
def step(left: T.Bytes(), +h: T.Bytes(), +rev: List<&2, Q.Entry>, +a: Nat, +n: Nat, +hd: T.Bytes(), +tail: T.Bytes(), -m: Nat, -out: MP(), few: Fi.Le(1n+m, Ro.size(left)),
  go: @+more: T.Bytes() -> Fi.Le(m, Ro.size(more)) -> {Q.Packet.entries(more, h, Some{Q.Read{Con{Q.Entry{a, n, hd}, rev}, tail}}) == out : MP()}) -> {Q.Packet.entries(left, h, Some{Q.Read{rev, Ro.Entry.put(a, n, hd, tail)}}) == out : MP()}:
  match left:
    case Nil{}: no.le.succ({Q.Packet.entries(Nil{}, h, Some{Q.Read{rev, Ro.Entry.put(a, n, hd, tail)}}) == out : MP()}, m, few)
    case Con{+b, +more}:
      %Equal.sym(MP(), Q.Packet.entries(Con{b, more}, h, Some{Q.Read{rev, Ro.Entry.put(a, n, hd, tail)}}), Q.Packet.entries(more, h, Q.Read.address(rev, F.Field.read(Ro.Entry.put(a, n, hd, tail)))), open(Ro.Entry.put(a, n, hd, tail), b, more, h, rev, some.entry(a, n, hd, tail))) : {_ == out : MP()}
      %Equal.sym(MR(), Q.Read.address(rev, F.Field.read(Ro.Entry.put(a, n, hd, tail))), Some{Q.Read{Con{Q.Entry{a, n, hd}, rev}, tail}}, one.read(rev, a, n, hd, tail)) : {Q.Packet.entries(more, h, _) == out : MP()}
      go(more)(le.pred(m, Ro.size(more), few))

def items(es: List<&2, Ro.Entry>, +left: T.Bytes(), +h: T.Bytes(), +rev: List<&2, Q.Entry>, few: Fi.Le(List.length(&2, Ro.Entry, es), Ro.size(left))) ->
  {Q.Packet.entries(left, h, Some{Q.Read{rev, Ro.Entries.put(es)}}) == Some{Q.Packet{h, List.reverse(&2, Q.Entry, K.rev(Q.Entry, entries(es), rev))}} : MP()}:
  match es:
    case Nil{}: last(left, h, rev)
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids}, +rest}:
      +hd: T.Bytes() = Ro.Name.put(k, Ro.Names.list(kids, Nil{}))
      step(left, h, rev, a, n, hd, Ro.Entries.put(rest), List.length(&2, Ro.Entry, rest), Some{Q.Packet{h, List.reverse(&2, Q.Entry, K.rev(Q.Entry, entries(rest), Con{Q.Entry{a, n, hd}, rev}))}}, few,
        +more => le => items(rest, more, h, Con{Q.Entry{a, n, hd}, rev}, le))
    case Con{Ro.Entry.retire{+k}, +rest}:
      +hd: T.Bytes() = Ro.Name.put(k, Nil{})
      step(left, h, rev, 0n, 0n, hd, Ro.Entries.put(rest), List.length(&2, Ro.Entry, rest), Some{Q.Packet{h, List.reverse(&2, Q.Entry, K.rev(Q.Entry, entries(rest), Con{Q.Entry{0n, 0n, hd}, rev}))}}, few,
        +more => le => items(rest, more, h, Con{Q.Entry{0n, 0n, hd}, rev}, le))

# The whole message
# -----------------

# the head: the last word and the notes
def head(t: Ro.Tell) -> T.Bytes():
  match t:
    case Ro.Tell{_, ns, Ro.Last.ask{_}}: Ro.Names.put([0], Ro.Notes.put(ns))
    case Ro.Tell{_, ns, Ro.Last.go{}}: Ro.Names.put([7], Ro.Notes.put(ns))
    case Ro.Tell{_, ns, Ro.Last.wait{ts}}: Ro.Names.put([3], Ro.Names.list(ts, Ro.Notes.put(ns)))

# the entries, a request first
def body(t: Ro.Tell) -> List<&2, Q.Entry>:
  match t:
    case Ro.Tell{es, _, Ro.Last.ask{Ro.Spot{a, n}}}: Con{Q.Entry{a, n, Nil{}}, entries(es)}
    case Ro.Tell{es, _, Ro.Last.go{}}: entries(es)
    case Ro.Tell{es, _, Ro.Last.wait{_}}: entries(es)

def plain(+h: T.Bytes(), +es: List<&2, Ro.Entry>) -> {Q.Packet.read(Ro.Head.put(h, Ro.Entries.put(es))) == Some{Q.Packet{h, entries(es)}} : MP()}:
  %Equal.sym(MC(), Q.Cut.read(F.Field.read(Ro.Bytes.put(h, Ro.Entries.put(es)))), Some{Q.Cut{h, Ro.Entries.put(es)}}, cut.read(h, Ro.Entries.put(es))) : {Q.Packet.of(_) == Some{Q.Packet{h, entries(es)}} : MP()}
  Equal.trans(MP(), Q.Packet.entries(Ro.Entries.put(es), h, Some{Q.Read{Nil{}, Ro.Entries.put(es)}}), Some{Q.Packet{h, List.reverse(&2, Q.Entry, K.rev(Q.Entry, entries(es), Nil{}))}}, Some{Q.Packet{h, entries(es)}},
    items(es, Ro.Entries.put(es), h, Nil{}, Me.entries.size(es)), Equal.cong(List<&2, Q.Entry>, MP(), z => Some{Q.Packet{h, z}}, List.reverse(&2, Q.Entry, K.rev(Q.Entry, entries(es), Nil{})), entries(es), rev.back(Q.Entry, entries(es))))

def asked(+h: T.Bytes(), +a: Nat, +n: Nat, +es: List<&2, Ro.Entry>) -> {Q.Packet.read(Ro.Head.put(h, Ro.Entry.put(a, n, Nil{}, Ro.Entries.put(es)))) == Some{Q.Packet{h, Con{Q.Entry{a, n, Nil{}}, entries(es)}}} : MP()}:
  +bs: T.Bytes() = Ro.Entry.put(a, n, Nil{}, Ro.Entries.put(es))
  +qs: List<&2, Q.Entry> = Con{Q.Entry{a, n, Nil{}}, entries(es)}
  %Equal.sym(MC(), Q.Cut.read(F.Field.read(Ro.Bytes.put(h, bs))), Some{Q.Cut{h, bs}}, cut.read(h, bs)) : {Q.Packet.of(_) == Some{Q.Packet{h, qs}} : MP()}
  Equal.trans(MP(), Q.Packet.entries(bs, h, Some{Q.Read{Nil{}, bs}}), Some{Q.Packet{h, List.reverse(&2, Q.Entry, K.rev(Q.Entry, qs, Nil{}))}}, Some{Q.Packet{h, qs}},
    step(bs, h, Nil{}, a, n, Nil{}, Ro.Entries.put(es), List.length(&2, Ro.Entry, es), Some{Q.Packet{h, List.reverse(&2, Q.Entry, K.rev(Q.Entry, qs, Nil{}))}}, Me.entries.more(List.length(&2, Ro.Entry, es), a, n, Nil{}, Ro.Entries.put(es), Me.entries.size(es)),
      +more => le => items(es, more, h, [Q.Entry{a, n, Nil{}}], le)),
    Equal.cong(List<&2, Q.Entry>, MP(), z => Some{Q.Packet{h, z}}, List.reverse(&2, Q.Entry, K.rev(Q.Entry, qs, Nil{})), qs, rev.back(Q.Entry, qs)))

# LEMMA
def read(t: Ro.Tell) -> {Q.Packet.read(Ro.Tell.bytes(t)) == Some{Q.Packet{head(t), body(t)}} : MP()}:
  match t:
    case Ro.Tell{+es, +ns, Ro.Last.ask{Ro.Spot{+a, +n}}}: asked(Ro.Names.put([0], Ro.Notes.put(ns)), a, n, es)
    case Ro.Tell{+es, +ns, Ro.Last.go{}}: plain(Ro.Names.put([7], Ro.Notes.put(ns)), es)
    case Ro.Tell{+es, +ns, Ro.Last.wait{+ts}}: plain(Ro.Names.put([3], Ro.Names.list(ts, Ro.Notes.put(ns))), es)
