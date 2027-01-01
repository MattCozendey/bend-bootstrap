# A message of low is the list of its operations
# ==============================================

import Base
import ../low.bend as Lo
import ../Model/raw.bend as Raw
import ../Model/host.bend as H
import ../Model/impl.bend as Fi
import ../Model/proofs/pack.bend as Pk
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as Num
import ../../../Shared/shared.bend as Sd

# the numbers of an operation, and of a list of them
def code(o: Raw.Raw) -> List<&2, Nat>:
  match o:
    case Raw.Raw.open{k}: [0n, k]
    case Raw.Raw.byte{b}: [1n, b]
    case Raw.Raw.part{h, a, n}: [2n, h, a, n]
    case Raw.Raw.run{k}: [3n, k]
    case Raw.Raw.wait{k}: [4n, k]
    case Raw.Raw.copy{k, a, n}: [5n, k, a, n]
    case Raw.Raw.free{h}: [6n, h]
    case Raw.Raw.close{k}: [7n, k]
    case Raw.Raw.ask{h, a, n}: [8n, h, a, n]
    case Raw.Raw.replay{}: [9n]
    case Raw.Raw.offer{k}: [10n, k]
    case Raw.Raw.ended{k}: [11n, k]
    case Raw.Raw.until{k, m, t}: [12n, k, m, t]

def codes(os: List<&2, Raw.Raw>) -> List<&2, Nat>:
  match os:
    case Nil{}: Nil{}
    case Con{o, rest}: K.app(Nat, code(o), codes(rest))

def then.is(+o: Raw.Raw, +rest: List<&2, Raw.Raw>, +ns: List<&2, Nat>, e: {Raw.Raw.ops(ns) == Some{rest} : Maybe<&2, List<&2, Raw.Raw>>}) -> {Raw.Raw.then(o, Raw.Raw.ops(ns)) == Some{Con{o, rest}} : Maybe<&2, List<&2, Raw.Raw>>}:
  %Equal.sym(Maybe<&2, List<&2, Raw.Raw>>, Raw.Raw.ops(ns), Some{rest}, e) : {Raw.Raw.then(o, _) == Some{Con{o, rest}} : Maybe<&2, List<&2, Raw.Raw>>}
  {==}

# LAW: the host reads the operations back
def codes.read(os: List<&2, Raw.Raw>) -> {Raw.Raw.ops(codes(os)) == Some{os} : Maybe<&2, List<&2, Raw.Raw>>}:
  match os:
    case Nil{}: {==}
    case Con{Raw.Raw.open{+k}, +rest}: then.is(Raw.Raw.open{k}, rest, codes(rest), codes.read(rest))
    case Con{Raw.Raw.byte{+b}, +rest}: then.is(Raw.Raw.byte{b}, rest, codes(rest), codes.read(rest))
    case Con{Raw.Raw.part{+h, +a, +n}, +rest}: then.is(Raw.Raw.part{h, a, n}, rest, codes(rest), codes.read(rest))
    case Con{Raw.Raw.run{+k}, +rest}: then.is(Raw.Raw.run{k}, rest, codes(rest), codes.read(rest))
    case Con{Raw.Raw.wait{+k}, +rest}: then.is(Raw.Raw.wait{k}, rest, codes(rest), codes.read(rest))
    case Con{Raw.Raw.copy{+k, +a, +n}, +rest}: then.is(Raw.Raw.copy{k, a, n}, rest, codes(rest), codes.read(rest))
    case Con{Raw.Raw.free{+h}, +rest}: then.is(Raw.Raw.free{h}, rest, codes(rest), codes.read(rest))
    case Con{Raw.Raw.close{+k}, +rest}: then.is(Raw.Raw.close{k}, rest, codes(rest), codes.read(rest))
    case Con{Raw.Raw.ask{+h, +a, +n}, +rest}: then.is(Raw.Raw.ask{h, a, n}, rest, codes(rest), codes.read(rest))
    case Con{Raw.Raw.replay{}, +rest}: then.is(Raw.Raw.replay{}, rest, codes(rest), codes.read(rest))
    case Con{Raw.Raw.offer{+k}, +rest}: then.is(Raw.Raw.offer{k}, rest, codes(rest), codes.read(rest))
    case Con{Raw.Raw.ended{+k}, +rest}: then.is(Raw.Raw.ended{k}, rest, codes(rest), codes.read(rest))
    case Con{Raw.Raw.until{+k, +m, +t}, +rest}: then.is(Raw.Raw.until{k, m, t}, rest, codes(rest), codes.read(rest))

def codes.app(os: List<&2, Raw.Raw>, +ps: List<&2, Raw.Raw>) -> {codes(K.app(Raw.Raw, os, ps)) == K.app(Nat, codes(os), codes(ps)) : List<&2, Nat>}:
  match os:
    case Nil{}: {==}
    case Con{+o, +rest}:
      Equal.trans(List<&2, Nat>, K.app(Nat, code(o), codes(K.app(Raw.Raw, rest, ps))), K.app(Nat, code(o), K.app(Nat, codes(rest), codes(ps))), K.app(Nat, K.app(Nat, code(o), codes(rest)), codes(ps)),
        Equal.cong(List<&2, Nat>, List<&2, Nat>, z => K.app(Nat, code(o), z), codes(K.app(Raw.Raw, rest, ps)), K.app(Nat, codes(rest), codes(ps)), codes.app(rest, ps)),
        Equal.sym(List<&2, Nat>, K.app(Nat, K.app(Nat, code(o), codes(rest)), codes(ps)), K.app(Nat, code(o), K.app(Nat, codes(rest), codes(ps))), K.app.assoc(Nat, code(o), codes(rest), codes(ps))))

# The bytes of a message
# ----------------------

def byte.is(+n: Nat) -> {Lo.Number.byte(n) == Sd.Word.from_nat(8n, n) : Word(8n)}:
  %Equal.sym(U32, U32.from_nat(n), U32{Num.from(32n, n)}, Num.u32.from(n)) : {Sd.Byte.from_u32(_) == Sd.Word.from_nat(8n, n) : Word(8n)}
  Num.low(n, 8n, 24n)

# a number has the bytes that Field.put gives it
def put.if(b: Bool, +j: Nat, +n: Nat, +tail: T.Bytes(), +h: {Lo.Number.go(j, Nat.is_lt(Nat.div(n, 128n), 128n), Nat.div(n, 128n), tail) == Fi.Field.go(j, Nat.div(n, 128n), tail) : T.Bytes()}) ->
  {Lo.Number.go(1n+j, b, n, tail) == Fi.Field.write(b, n, tail, m => bs => Fi.Field.go(j, m, bs)) : T.Bytes()}:
  match b:
    case True{}: Equal.cong(Word(8n), T.Bytes(), x => Con{x, tail}, Lo.Number.byte(n), Sd.Word.from_nat(8n, n), byte.is(n))
    case False{}:
      %h : {Con{Lo.Number.byte(Nat.add(128n, Nat.mod(n, 128n))), Lo.Number.go(j, Nat.is_lt(Nat.div(n, 128n), 128n), Nat.div(n, 128n), tail)} == Con{Sd.Word.from_nat(8n, Nat.add(128n, Nat.mod(n, 128n))), _} : T.Bytes()}
      Equal.cong(Word(8n), T.Bytes(), x => Con{x, Lo.Number.go(j, Nat.is_lt(Nat.div(n, 128n), 128n), Nat.div(n, 128n), tail)}, Lo.Number.byte(Nat.add(128n, Nat.mod(n, 128n))),
        Sd.Word.from_nat(8n, Nat.add(128n, Nat.mod(n, 128n))), byte.is(Nat.add(128n, Nat.mod(n, 128n))))

def put.go(k: Nat, +n: Nat, +tail: T.Bytes()) -> {Lo.Number.go(k, Nat.is_lt(n, 128n), n, tail) == Fi.Field.go(k, n, tail) : T.Bytes()}:
  match k:
    case 0n: Equal.cong(Word(8n), T.Bytes(), x => Con{x, tail}, Lo.Number.byte(n), Sd.Word.from_nat(8n, n), byte.is(n))
    case 1n+(+j): put.if(Nat.is_lt(n, 128n), j, n, tail, put.go(j, Nat.div(n, 128n), tail))

def put.is(+n: Nat, +tail: T.Bytes()) -> {Lo.Number.put(n, tail) == Fi.Field.put(n, tail) : T.Bytes()}:
  put.go(n, n, tail)

def write.is(rs: List<&2, Nat>, +ns: List<&2, Nat>) -> {Lo.Numbers.write(rs, Raw.Raw.write(ns)) == Raw.Raw.write(K.rev(Nat, rs, ns)) : T.Bytes()}:
  match rs:
    case Nil{}: {==}
    case Con{+n, +before}:
      %Equal.sym(T.Bytes(), Lo.Number.put(n, Raw.Raw.write(ns)), Fi.Field.put(n, Raw.Raw.write(ns)), put.is(n, Raw.Raw.write(ns))) : {Lo.Numbers.write(before, _) == Raw.Raw.write(K.rev(Nat, before, Con{n, ns})) : T.Bytes()}
      write.is(before, Con{n, ns})

# a field has at least one byte
def Longer(bs: T.Bytes(), +tail: T.Bytes()) -> Data:
  match bs:
    case Nil{}: Empty
    case Con{_, xs}: {Nat.is_le(K.len(Word(8n), tail), K.len(Word(8n), xs)) == True{} : Bool}

def longer.le(bs: T.Bytes(), +tail: T.Bytes(), h: Longer(bs, tail)) -> {Nat.is_le(K.len(Word(8n), tail), K.len(Word(8n), bs)) == True{} : Bool}:
  match bs:
    case Nil{}: Empty.absurd({Nat.is_le(K.len(Word(8n), tail), 0n) == True{} : Bool}, h)
    case Con{_, +xs}: K.le.succ(K.len(Word(8n), tail), K.len(Word(8n), xs), h)

def longer.if(b: Bool, +j: Nat, +n: Nat, +tail: T.Bytes(), h: Longer(Fi.Field.go(j, Nat.div(n, 128n), tail), tail)) -> Longer(Fi.Field.write(b, n, tail, m => bs => Fi.Field.go(j, m, bs)), tail):
  match b:
    case True{}: K.le.refl(K.len(Word(8n), tail))
    case False{}: longer.le(Fi.Field.go(j, Nat.div(n, 128n), tail), tail, h)

def longer.go(k: Nat, +n: Nat, +tail: T.Bytes()) -> Longer(Fi.Field.go(k, n, tail), tail):
  match k:
    case 0n: K.le.refl(K.len(Word(8n), tail))
    case 1n+(+j): longer.if(Nat.is_lt(n, 128n), j, n, tail, longer.go(j, Nat.div(n, 128n), tail))

def put.longer(+n: Nat, +tail: T.Bytes()) -> Longer(Fi.Field.put(n, tail), tail):
  longer.go(n, n, tail)

def long.step(bs: T.Bytes(), +tail: T.Bytes(), +n: Nat, l: Longer(bs, tail), h: {Nat.is_le(n, K.len(Word(8n), tail)) == True{} : Bool}) -> {Nat.is_le(1n+n, K.len(Word(8n), bs)) == True{} : Bool}:
  match bs:
    case Nil{}: Empty.absurd({Nat.is_le(1n+n, 0n) == True{} : Bool}, l)
    case Con{_, +xs}: K.le.both(n, K.len(Word(8n), xs), K.le.trans(n, K.len(Word(8n), tail), K.len(Word(8n), xs), h, l))

def long(ns: List<&2, Nat>) -> {Nat.is_le(K.len(Nat, ns), K.len(Word(8n), Raw.Raw.write(ns))) == True{} : Bool}:
  match ns:
    case Nil{}: {==}
    case Con{+n, +rest}: long.step(Fi.Field.put(n, Raw.Raw.write(rest)), Raw.Raw.write(rest), K.len(Nat, rest), put.longer(n, Raw.Raw.write(rest)), long(rest))

def field.is(bs: T.Bytes(), +rest: T.Bytes(), +n: Nat, +tail: T.Bytes(), +ns: List<&2, Nat>, e: {Fi.Field.read(bs) == Some{Fi.Field{n, tail}} : Maybe<&2, Fi.Field>}, l: Longer(bs, tail), +w: Word(8n),
  ih: {Raw.Raw.fields(rest, tail) == Some{ns} : Maybe<&2, List<&2, Nat>>}) -> {Raw.Raw.fields(Con{w, rest}, bs) == Some{Con{n, ns}} : Maybe<&2, List<&2, Nat>>}:
  match bs:
    case Nil{}: Empty.absurd({Raw.Raw.fields(Con{w, rest}, Nil{}) == Some{Con{n, ns}} : Maybe<&2, List<&2, Nat>>}, l)
    case Con{+x, +xs}:
      %Equal.sym(Maybe<&2, Fi.Field>, Fi.Field.read(Con{x, xs}), Some{Fi.Field{n, tail}}, e) :
        {Maybe.bind(&2, Fi.Field, List<&2, Nat>, _, f => Raw.Raw.field(f, more => Raw.Raw.fields(rest, more))) == Some{Con{n, ns}} : Maybe<&2, List<&2, Nat>>}
      %Equal.sym(Maybe<&2, List<&2, Nat>>, Raw.Raw.fields(rest, tail), Some{ns}, ih) : {Maybe.map(&2, List<&2, Nat>, List<&2, Nat>, ms => Con{n, ms}, _) == Some{Con{n, ns}} : Maybe<&2, List<&2, Nat>>}
      {==}

def fields.none(left: T.Bytes()) -> {Raw.Raw.fields(left, Nil{}) == Some{Nil{}} : Maybe<&2, List<&2, Nat>>}:
  match left:
    case Nil{}: {==}
    case Con{_, _}: {==}

def fields.is(ns: List<&2, Nat>, left: T.Bytes(), h: {Nat.is_le(K.len(Nat, ns), K.len(Word(8n), left)) == True{} : Bool}) -> {Raw.Raw.fields(left, Raw.Raw.write(ns)) == Some{ns} : Maybe<&2, List<&2, Nat>>}:
  match ns left:
    case Nil{} +l: fields.none(l)
    case Con{+n, +rest} Nil{}: K.ff({Raw.Raw.fields(Nil{}, Raw.Raw.write(Con{n, rest})) == Some{Con{n, rest}} : Maybe<&2, List<&2, Nat>>}, h)
    case Con{+n, +rest} Con{+w, +more}:
      field.is(Fi.Field.put(n, Raw.Raw.write(rest)), more, n, Raw.Raw.write(rest), rest, Pk.read_after_put(n, Raw.Raw.write(rest)), put.longer(n, Raw.Raw.write(rest)), w, fields.is(rest, more, h))

# LAW: the numbers of a message read back, on both sides
def numbers.read(+ns: List<&2, Nat>) -> {Raw.Raw.read(Raw.Raw.write(ns)) == Some{ns} : Maybe<&2, List<&2, Nat>>}:
  fields.is(ns, Raw.Raw.write(ns), long(ns))

# What the host does with a message
# ---------------------------------

def all.none(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +p: Raw.Raw.Plan<X>, os: List<&2, Raw.Raw>) -> {Raw.Raw.all(~X, ~drive, ~read, ~replay, p, os, None{}) == None{} : Maybe<&2, Raw.Raw.Host<X>>}:
  match os:
    case Nil{}: {==}
    case Con{_, _}: {==}

# LAW: the host does one list after the other
def all.app(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +p: Raw.Raw.Plan<X>, os: List<&2, Raw.Raw>, +ps: List<&2, Raw.Raw>, h: Maybe<&2, Raw.Raw.Host<X>>) -> {Raw.Raw.all(~X, ~drive, ~read, ~replay, p, K.app(Raw.Raw, os, ps), h) == Raw.Raw.all(~X, ~drive, ~read, ~replay, p, ps, Raw.Raw.all(~X, ~drive, ~read, ~replay, p, os, h)) : Maybe<&2, Raw.Raw.Host<X>>}:
  match os h:
    case Nil{} _: {==}
    case Con{_, _} None{}: Equal.sym(Maybe<&2, Raw.Raw.Host<X>>, Raw.Raw.all(~X, ~drive, ~read, ~replay, p, ps, None{}), None{}, all.none(~X, ~drive, ~read, ~replay, p, ps))
    case Con{o, +rest} Some{g}: all.app(~X, ~drive, ~read, ~replay, p, rest, ps, Raw.Raw.one(~X, ~drive, ~read, ~replay, p, g, o))

def all.one(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +p: Raw.Raw.Plan<X>, +o: Raw.Raw, h: Maybe<&2, Raw.Raw.Host<X>>) -> {Raw.Raw.all(~X, ~drive, ~read, ~replay, p, [o], h) == Maybe.bind(&2, Raw.Raw.Host<X>, Raw.Raw.Host<X>, h, g => Raw.Raw.one(~X, ~drive, ~read, ~replay, p, g, o)) : Maybe<&2, Raw.Raw.Host<X>>}:
  match h:
    case None{}: {==}
    case Some{_}: {==}

# the operations of the bytes that low writes for the numbers ops, the last one first
def message.ops(+ops: List<&2, Nat>, +os: List<&2, Raw.Raw>, +e: {K.rev(Nat, ops, Nil{}) == codes(os) : List<&2, Nat>}) ->
  {Maybe.bind(&2, List<&2, Nat>, List<&2, Raw.Raw>, Raw.Raw.read(Lo.Numbers.write(ops, Nil{})), ns => Raw.Raw.ops(ns)) == Some{os} : Maybe<&2, List<&2, Raw.Raw>>}:
  %Equal.sym(T.Bytes(), Lo.Numbers.write(ops, Nil{}), Raw.Raw.write(codes(os)), Equal.trans(T.Bytes(), Lo.Numbers.write(ops, Nil{}), Raw.Raw.write(K.rev(Nat, ops, Nil{})), Raw.Raw.write(codes(os)),
      write.is(ops, Nil{}), Equal.cong(List<&2, Nat>, T.Bytes(), z => Raw.Raw.write(z), K.rev(Nat, ops, Nil{}), codes(os), e))) :
    {Maybe.bind(&2, List<&2, Nat>, List<&2, Raw.Raw>, Raw.Raw.read(_), ns => Raw.Raw.ops(ns)) == Some{os} : Maybe<&2, List<&2, Raw.Raw>>}
  %Equal.sym(Maybe<&2, List<&2, Nat>>, Raw.Raw.read(Raw.Raw.write(codes(os))), Some{codes(os)}, numbers.read(codes(os))) : {Maybe.bind(&2, List<&2, Nat>, List<&2, Raw.Raw>, _, ns => Raw.Raw.ops(ns)) == Some{os} : Maybe<&2, List<&2, Raw.Raw>>}
  codes.read(os)

# LAW: one round of the host with a message of low
def round(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~S: Data, ~next: S -> T.Bytes() -> H.Pulse<S>, +g: Nat, +p: Raw.Raw.Plan<X>, +h: Raw.Raw.Host<X>, +s: S, +ops: List<&2, Nat>, +os: List<&2, Raw.Raw>, e: {K.rev(Nat, ops, Nil{}) == codes(os) : List<&2, Nat>}) ->
  {Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~S, ~next, 1n+g, p, h, H.Pulse.reply{s, Lo.Numbers.write(ops, Nil{})})
    == Raw.Raw.turn(~X, Raw.Raw.all(~X, ~drive, ~read, ~replay, p, os, Some{h}), v => answers => Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~S, ~next, g, p, v, next(s)(answers))) : Oc.Outcome}:
  Equal.cong(Maybe<&2, List<&2, Raw.Raw>>, Oc.Outcome, z => Raw.Raw.turn(~X, Maybe.bind(&2, List<&2, Raw.Raw>, Raw.Raw.Host<X>, z, os => Raw.Raw.all(~X, ~drive, ~read, ~replay, p, os, Some{h})), v => answers => Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~S, ~next, g, p, v, next(s)(answers))),
    Maybe.bind(&2, List<&2, Nat>, List<&2, Raw.Raw>, Raw.Raw.read(Lo.Numbers.write(ops, Nil{})), ns => Raw.Raw.ops(ns)), Some{os}, message.ops(ops, os, e))
