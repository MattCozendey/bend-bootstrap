import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/split.bend as By

# Tokens and the stack
# ====================
#
# What any reader needs that keeps the stack of Bk.Book.read in its own form.

def Items() -> Data:
  List<&2, Bk.Item>

# A token looks only at the top
# -----------------------------

# P holds of the stack st when it holds of the empty one, and of each kind of item on top
def top(-P: List<&2, Bk.Item> -> Type, st: List<&2, Bk.Item>, nil: P(Nil{}),
  on.quan: @+q: Bk.Quan -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.quan{q}, rest}),
  on.nat: @+n: Nat -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.nat{n}, rest}),
  on.name: @+k: List<&2, Word(8n)> -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.name{k}, rest}),
  on.names: @+ks: List<&2, List<&2, Word(8n)>> -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.names{ks}, rest}),
  on.bool: @+b: Bool -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.bool{b}, rest}),
  on.term: @+t: Bk.Term -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.term{t}, rest}),
  on.def: @+d: Bk.Def -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.def{d}, rest}),
  on.defs: @+ds: List<&2, Bk.Def> -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.defs{ds}, rest})) -> P(st):
  match st:
    case Nil{}:
      nil
    case Con{Bk.Item.quan{+x}, +rest}:
      on.quan(x)(rest)
    case Con{Bk.Item.nat{+x}, +rest}:
      on.nat(x)(rest)
    case Con{Bk.Item.name{+x}, +rest}:
      on.name(x)(rest)
    case Con{Bk.Item.names{+x}, +rest}:
      on.names(x)(rest)
    case Con{Bk.Item.bool{+x}, +rest}:
      on.bool(x)(rest)
    case Con{Bk.Item.term{+x}, +rest}:
      on.term(x)(rest)
    case Con{Bk.Item.def{+x}, +rest}:
      on.def(x)(rest)
    case Con{Bk.Item.defs{+x}, +rest}:
      on.defs(x)(rest)

# r2 is r with the items more below
def Below(r: Maybe<List<&2, Bk.Item>>, -r2: Maybe<List<&2, Bk.Item>>, -more: Items()) -> Data:
  match r:
    case Some{st}:
      {r2 == Some{K.app(Bk.Item, st, more)} : Maybe<List<&2, Bk.Item>>}
    case None{}:
      Unit

def token16_below(n: Nat, +st: Items(), -more: Items()) -> Below(Bk.Book.read.token16(n, st), Bk.Book.read.token16(n, K.app(Bk.Item, st, more)), more):
  match n:
    case 0n:
      top(s => Below(Bk.Book.read.ann(s), Bk.Book.read.ann(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => top(s => Below(Bk.Book.read.ann(Con{Bk.Item.term{x1}, s}), Bk.Book.read.ann(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => {==}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})
    case 1n:
      top(s => Below(Bk.Book.read.let(s), Bk.Book.read.let(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => top(s => Below(Bk.Book.read.let(Con{Bk.Item.term{x1}, s}), Bk.Book.read.let(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => top(s => Below(Bk.Book.read.let(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Bk.Book.read.let(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, K.app(Bk.Item, s, more)}}), more), s2, Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})
    case 2n:
      top(s => Below(Bk.Book.read.typ(s), Bk.Book.read.typ(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{})
    case 3n:
      top(s => Below(Bk.Book.read.min(s), Bk.Book.read.min(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => top(s => Below(Bk.Book.read.min(Con{Bk.Item.term{x1}, s}), Bk.Book.read.min(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => {==}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})
    case 4n:
      top(s => Below(Bk.Book.read.all(s), Bk.Book.read.all(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => top(s => Below(Bk.Book.read.all(Con{Bk.Item.term{x1}, s}), Bk.Book.read.all(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => top(s => Below(Bk.Book.read.all(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Bk.Book.read.all(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, K.app(Bk.Item, s, more)}}), more), s2, Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})
    case 5n:
      top(s => Below(Bk.Book.read.lam(s), Bk.Book.read.lam(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => top(s => Below(Bk.Book.read.lam(Con{Bk.Item.term{x1}, s}), Bk.Book.read.lam(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, x2 => s2 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})
    case 6n:
      top(s => Below(Bk.Book.read.app(s), Bk.Book.read.app(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => top(s => Below(Bk.Book.read.app(Con{Bk.Item.term{x1}, s}), Bk.Book.read.app(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => top(s => Below(Bk.Book.read.app(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Bk.Book.read.app(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, K.app(Bk.Item, s, more)}}), more), s2, Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})
    case 7n:
      top(s => Below(Bk.Book.read.sig(s), Bk.Book.read.sig(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => top(s => Below(Bk.Book.read.sig(Con{Bk.Item.term{x1}, s}), Bk.Book.read.sig(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => top(s => Below(Bk.Book.read.sig(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Bk.Book.read.sig(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, K.app(Bk.Item, s, more)}}), more), s2, Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})
    case 8n+p:
      match p:
        case 0n:
          top(s => Below(Bk.Book.read.tup(s), Bk.Book.read.tup(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => top(s => Below(Bk.Book.read.tup(Con{Bk.Item.term{x1}, s}), Bk.Book.read.tup(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => top(s => Below(Bk.Book.read.tup(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Bk.Book.read.tup(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, K.app(Bk.Item, s, more)}}), more), s2, Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})
        case 1n:
          top(s => Below(Bk.Book.read.prj(s), Bk.Book.read.prj(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{})
        case 2n:
          top(s => Below(Bk.Book.read.enu(s), Bk.Book.read.enu(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})
        case 3n:
          top(s => Below(Bk.Book.read.lab(s), Bk.Book.read.lab(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})
        case 4n:
          top(s => Below(Bk.Book.read.mat(s), Bk.Book.read.mat(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => top(s => Below(Bk.Book.read.mat(Con{Bk.Item.term{x1}, s}), Bk.Book.read.mat(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => top(s => Below(Bk.Book.read.mat(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Bk.Book.read.mat(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, K.app(Bk.Item, s, more)}}), more), s2, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})
        case 5n:
          {==}
        case 6n:
          top(s => Below(Bk.Book.read.eql(s), Bk.Book.read.eql(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => top(s => Below(Bk.Book.read.eql(Con{Bk.Item.term{x1}, s}), Bk.Book.read.eql(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => top(s => Below(Bk.Book.read.eql(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Bk.Book.read.eql(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, K.app(Bk.Item, s, more)}}), more), s2, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})
        case 7n:
          {==}
        case 8n+p2:
          By.nat(p2, n2 => Below(Bk.Book.read.token32(n2, st), Bk.Book.read.token32(n2, K.app(Bk.Item, st, more)), more), top(s => Below(Bk.Book.read.rwt(s), Bk.Book.read.rwt(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => top(s => Below(Bk.Book.read.rwt(Con{Bk.Item.term{x1}, s}), Bk.Book.read.rwt(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => top(s => Below(Bk.Book.read.rwt(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Bk.Book.read.rwt(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, K.app(Bk.Item, s, more)}}), more), s2, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => Unit{})

def token8_below(n: Nat, st: Items(), -more: Items()) -> Below(Bk.Book.read.token8(n, st), Bk.Book.read.token8(n, K.app(Bk.Item, st, more)), more):
  match n:
    case 0n:
      top(s => Below(Bk.Book.read.names(s), Bk.Book.read.names(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => top(s => Below(Bk.Book.read.names(Con{Bk.Item.name{x1}, s}), Bk.Book.read.names(Con{Bk.Item.name{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      top(s => Below(Bk.Book.read.defs(s), Bk.Book.read.defs(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => top(s => Below(Bk.Book.read.defs(Con{Bk.Item.def{x1}, s}), Bk.Book.read.defs(Con{Bk.Item.def{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => {==}), _ => _ => Unit{})
    case 5n:
      top(s => Below(Bk.Book.read.def(s), Bk.Book.read.def(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => (-t1: Bk.Item = Bk.Item.bool{x1}; top(s => Below(Bk.Book.read.def(Con{t1, s}), Bk.Book.read.def(Con{t1, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => top(s => Below(Bk.Book.read.def(Con{t1, Con{Bk.Item.term{x2}, s}}), Bk.Book.read.def(Con{t1, Con{Bk.Item.term{x2}, K.app(Bk.Item, s, more)}}), more), s2, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x3 => s3 => top(s => Below(Bk.Book.read.def(Con{t1, Con{Bk.Item.term{x2}, Con{Bk.Item.term{x3}, s}}}), Bk.Book.read.def(Con{t1, Con{Bk.Item.term{x2}, Con{Bk.Item.term{x3}, K.app(Bk.Item, s, more)}}}), more), s3, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x4 => s4 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})), _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})
    case 6n:
      top(s => Below(Bk.Book.read.var(s), Bk.Book.read.var(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})
    case 7n:
      top(s => Below(Bk.Book.read.ref(s), Bk.Book.read.ref(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})
    case 8n+p:
      token16_below(p, st, more)

def token_below(n: Nat, st: Items(), -b: Word(8n), -more: Items()) -> Below(Bk.Book.read.token(n, st, b), Bk.Book.read.token(n, K.app(Bk.Item, st, more), b), more):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      top(s => Below(Bk.Book.read.succ(s), Bk.Book.read.succ(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})
    case 5n:
      {==}
    case 6n:
      top(s => Below(Bk.Book.read.byte(s, b), Bk.Book.read.byte(K.app(Bk.Item, s, more), b), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})
    case 7n:
      {==}
    case 8n+p:
      token8_below(p, st, more)

# what a token makes of its parts, it makes of them on top of any stack
def token_on(+n: Nat, +us: Items(), -b: Word(8n), -vs: Items(), -more: Items(), e: {Bk.Book.read.token(n, us, b) == Some{vs} : Maybe<List<&2, Bk.Item>>}) ->
  {Bk.Book.read.token(n, K.app(Bk.Item, us, more), b) == Some{K.app(Bk.Item, vs, more)} : Maybe<List<&2, Bk.Item>>}:
  (%e : Below(_, Bk.Book.read.token(n, K.app(Bk.Item, us, more), b), more); token_below(n, us, b, more))
