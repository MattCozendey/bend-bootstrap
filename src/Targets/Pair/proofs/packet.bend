# No packet can hide a truncated header or extra bytes.
# ===================================================

import Base
import ../packet.bend as Q
import ../Model/bind.bend as B
import ../../../Shared/tree_nat.bend as Tn
import ../Model/impl.bend as F
import ../Model/host.bend as H
import ../../shared/target.bend as T
import ../../../Shared/proofs/kit.bend as K

# A header consumes its length field and exactly that many bytes.
def Field(bs: T.Bytes(), n: Nat, tail: T.Bytes()) -> Type:
  {F.Field.read(bs) == Some{F.Field{n, tail}} : Maybe<&2, F.Field>}

def Header(bs: T.Bytes(), +head: T.Bytes(), tail: T.Bytes()) -> Type:
  {H.Part.short(head) == True{} : Bool} & Field(bs, K.len(Word(8n), head), K.app(Word(8n), head, tail))

def Suffix(n: Nat, bs: T.Bytes(), cut: Maybe<&2, Q.Cut>) -> Type:
  match cut:
    case None{}:
      Unit
    case Some{Q.Cut{+head, tail}}:
      {H.Part.short(head) == True{} : Bool} & {K.len(Word(8n), head) == n : Nat} & {K.app(Word(8n), head, tail) == bs : T.Bytes()}

def Got(bs: T.Bytes(), cut: Maybe<&2, Q.Cut>) -> Type:
  match cut:
    case None{}:
      Unit
    case Some{Q.Cut{head, tail}}:
      Header(bs, head, tail)

def checked(b: Bool, +head: T.Bytes(), +tail: T.Bytes(), ok: {H.Part.short(head) == b : Bool}) ->
  Suffix(K.len(Word(8n), head), K.app(Word(8n), head, tail),
    Bool.pick(Maybe<&2, Q.Cut>, b, Some{Q.Cut{head, tail}}, None{})):
  match b:
    case True{}:
      (ok, ({==}, {==}))
    case False{}:
      Unit{}

def take(n: Nat, bs: T.Bytes(), +rev: T.Bytes()) ->
  Suffix(Nat.add(K.len(Word(8n), rev), n), K.rev(Word(8n), rev, bs), Q.Cut.take(n, bs, rev)):
  match n bs:
    case 0n +rest:
      +head = List.reverse(&2, Word(8n), rev)
      %K.rev.len(Word(8n), rev, Nil{}) :
        Suffix(_, K.rev(Word(8n), rev, rest), Q.Cut.checked(head, rest))
      %K.rev.app(Word(8n), rev, Nil{}, rest) :
        Suffix(K.len(Word(8n), head), _, Q.Cut.checked(head, rest))
      checked(H.Part.short(head), head, rest, {==})
    case 1n++k Con{+b, +rest}:
      +m = K.len(Word(8n), rev)
      %Equal.sym(Nat, Nat.add(m, 1n+k), 1n+Nat.add(m, k), K.add.succ(m, k)) :
        Suffix(_, K.rev(Word(8n), rev, Con{b, rest}), Q.Cut.take(k, rest, Con{b, rev}))
      take(k, rest, Con{b, rev})
    case 1n+_ Nil{}:
      Unit{}

def taken(+bs: T.Bytes(), +n: Nat, +xs: T.Bytes(), cut: Maybe<&2, Q.Cut>, e: Field(bs, n, xs), h: Suffix(n, xs, cut)) ->
  Got(bs, cut):
  match cut:
    case None{}:
      Unit{}
    case Some{Q.Cut{+head, +tail}}:
      (short, rest) = h
      (len, app) = rest
      (short, Equal.trans(Maybe<&2, F.Field>, F.Field.read(bs), Some{F.Field{n, xs}},
        Some{F.Field{K.len(Word(8n), head), K.app(Word(8n), head, tail)}}, e,
        Equal.sym(Maybe<&2, F.Field>, Some{F.Field{K.len(Word(8n), head), K.app(Word(8n), head, tail)}},
          Some{F.Field{n, xs}}, K.cong2(Nat, T.Bytes(), Maybe<&2, F.Field>, i => ys => Some{F.Field{i, ys}},
            K.len(Word(8n), head), n, K.app(Word(8n), head, tail), xs, len, app))))

def header(+bs: T.Bytes(), field: Maybe<&2, F.Field>, e: {F.Field.read(bs) == field : Maybe<&2, F.Field>}) ->
  Got(bs, Q.Cut.read(field)):
  match field:
    case None{}:
      Unit{}
    case Some{F.Field{+n, +xs}}:
      taken(bs, n, xs, Q.Cut.take(n, xs, Nil{}), e, take(n, xs, Nil{}))

# Each record consumes three fields and one header. Prefix relates the
# bytes before a run of records to the bytes still to be read.
def Item(bs: T.Bytes(), r: Nat, a: Nat, n: Nat, head: T.Bytes(), tail: T.Bytes()) -> Type:
  Sigma<T.Bytes(), +x => Field(bs, r, x) &
    Sigma<T.Bytes(), +y => Field(x, a, y) &
      Sigma<T.Bytes(), +z => Field(y, n, z) & Header(z, head, tail)>>>

def Prefix(first: T.Bytes(), rev: List<&2, Q.Entry>, tail: T.Bytes()) -> Type:
  match rev:
    case Nil{}:
      {first == tail : T.Bytes()}
    case Con{Q.Entry{r, a, n, head}, rest}:
      Sigma<T.Bytes(), +before => Prefix(first, rest, before) & Item(before, r, a, n, head, tail)>

def Seen(first: T.Bytes(), next: Maybe<&2, Q.Read>) -> Type:
  match next:
    case None{}:
      Unit
    case Some{Q.Read{rev, tail}}:
      Prefix(first, rev, tail)

def add(+first: T.Bytes(), rev: List<&2, Q.Entry>, before: T.Bytes(), h: Prefix(first, rev, before),
  r: Nat, x: T.Bytes(), er: Field(before, r, x), a: Nat, y: T.Bytes(), ea: Field(x, a, y),
  n: Nat, z: T.Bytes(), en: Field(y, n, z), cut: Maybe<&2, Q.Cut>, ok: Got(z, cut)) ->
  Seen(first, Q.Read.add(rev, r, a, n, cut)):
  match cut:
    case None{}:
      Unit{}
    case Some{Q.Cut{_, _}}:
      (before, (h, (x, (er, (y, (ea, (z, (en, ok))))))))

def size(+first: T.Bytes(), rev: List<&2, Q.Entry>, before: T.Bytes(), h: Prefix(first, rev, before),
  r: Nat, x: T.Bytes(), er: Field(before, r, x), a: Nat, +y: T.Bytes(), ea: Field(x, a, y),
  f: Maybe<&2, F.Field>, e: {F.Field.read(y) == f : Maybe<&2, F.Field>}) ->
  Seen(first, Q.Read.size(rev, r, a, f)):
  match f:
    case None{}:
      Unit{}
    case Some{F.Field{n, +z}}:
      add(first, rev, before, h, r, x, er, a, y, ea, n, z, e, Q.Cut.read(F.Field.read(z)),
        header(z, F.Field.read(z), {==}))

def address(+first: T.Bytes(), rev: List<&2, Q.Entry>, before: T.Bytes(), h: Prefix(first, rev, before),
  r: Nat, +x: T.Bytes(), er: Field(before, r, x),
  f: Maybe<&2, F.Field>, e: {F.Field.read(x) == f : Maybe<&2, F.Field>}) ->
  Seen(first, Q.Read.address(rev, r, f)):
  match f:
    case None{}:
      Unit{}
    case Some{F.Field{a, +y}}:
      size(first, rev, before, h, r, x, er, a, y, e, F.Field.read(y), {==})

def receiver(+first: T.Bytes(), rev: List<&2, Q.Entry>, +before: T.Bytes(), h: Prefix(first, rev, before),
  f: Maybe<&2, F.Field>, e: {F.Field.read(before) == f : Maybe<&2, F.Field>}) ->
  Seen(first, Q.Read.receiver(rev, f)):
  match f:
    case None{}:
      Unit{}
    case Some{F.Field{r, +x}}:
      address(first, rev, before, h, r, x, e, F.Field.read(x), {==})

# A complete packet starts with a header. Its entries cover all the rest.
def Well(bs: T.Bytes(), p: Q.Packet) -> Type:
  match p:
    case Q.Packet{head, entries}:
      Sigma<T.Bytes(), +first => Header(bs, head, first) & Prefix(first, List.reverse(&2, Q.Entry, entries), Nil{})>

def Accept(bs: T.Bytes(), m: Maybe<&2, Q.Packet>) -> Type:
  match m:
    case Some{p}:
      Well(bs, p)
    case None{}:
      Unit

def complete(+first: T.Bytes(), +rev: List<&2, Q.Entry>, seen: Prefix(first, rev, Nil{})) ->
  Prefix(first, List.reverse(&2, Q.Entry, List.reverse(&2, Q.Entry, rev)), Nil{}):
  %Equal.sym(List<&2, Q.Entry>, K.rev(Q.Entry, K.rev(Q.Entry, rev, []), []),
    K.rev(Q.Entry, [], K.app(Q.Entry, rev, [])), K.rev.rev(Q.Entry, rev, [], [])) :
    Prefix(first, _, [])
  %Equal.sym(List<&2, Q.Entry>, K.app(Q.Entry, rev, []), rev, K.app.nil(Q.Entry, rev)) :
    Prefix(first, _, [])
  seen

def entries(left: T.Bytes(), +bs: T.Bytes(), +head: T.Bytes(), +first: T.Bytes(),
  next: Maybe<&2, Q.Read>, hd: Header(bs, head, first), seen: Seen(first, next)) ->
  Accept(bs, Q.Packet.entries(left, head, next)):
  match left next:
    case _ Some{Q.Read{+rev, Nil{}}}:
      (first, (hd, complete(first, rev, seen)))
    case Con{_, rest} Some{Q.Read{+rev, Con{+b, +xs}}}:
      +tail = {Con{b, xs} : T.Bytes()}
      entries(rest, bs, head, first, Q.Read.receiver(rev, F.Field.read(tail)), hd,
        receiver(first, rev, tail, seen, F.Field.read(tail), {==}))
    case Nil{} Some{Q.Read{_, Con{_, _}}}:
      Unit{}
    case _ None{}:
      Unit{}

def packet(+bs: T.Bytes(), cut: Maybe<&2, Q.Cut>, h: Got(bs, cut)) ->
  Accept(bs, Q.Packet.of(cut)):
  match cut:
    case Some{Q.Cut{head, +tail}}:
      entries(tail, bs, head, tail, Some{Q.Read{Nil{}, tail}}, h, {==})
    case None{}:
      Unit{}

def reject(+bs: T.Bytes(), m: Maybe<&2, Q.Packet>, bad: @p: Q.Packet -> Well(bs, p) -> Empty, ok: Accept(bs, m)) ->
  {m == None{} : Maybe<&2, Q.Packet>}:
  match m:
    case None{}:
      {==}
    case Some{+p}:
      Empty.absurd({Some{p} == None{} : Maybe<&2, Q.Packet>}, bad(p)(ok))

def malformed(+bs: T.Bytes(), bad: @p: Q.Packet -> Well(bs, p) -> Empty) ->
  {Q.Packet.read(bs) == None{} : Maybe<&2, Q.Packet>}:
  reject(bs, Q.Packet.read(bs), bad, packet(bs, Q.Cut.read(F.Field.read(bs)), header(bs, F.Field.read(bs), {==})))

def unsupported(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +e: B.E(~X), +k: Nat,
  ports: H.Ports(), x: X, +bs: T.Bytes(), bad: @p: Q.Packet -> Well(bs, p) -> Empty) ->
  {B.publish(~X, ~read, e, k, ports, H.Pulse.reply{x, bs}) == H.Response{e, H.Answer.unsupported{}} : H.Response<B.E(~X)>}:
  %Equal.sym(Maybe<&2, Q.Packet>, Q.Packet.read(bs), None{}, malformed(bs, bad)) :
    {Maybe.default(&2, H.Response<B.E(~X)>, Maybe.map(&2, Q.Packet, H.Response<B.E(~X)>,
      q => B.publish.packet(~X, ~read, x, e, k, q, Tn.Tree.nat.get(~H.Port, ports, k)), _), H.Response{e, H.Answer.unsupported{}})
      == H.Response{e, H.Answer.unsupported{}} : H.Response<B.E(~X)>}
  {==}
