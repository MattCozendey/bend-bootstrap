# No packet can hide a truncated header or extra bytes.
# ===================================================

import Base
import ../packet.bend as Q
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
