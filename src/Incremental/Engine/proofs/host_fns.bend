# The host: the functions that a step sends
# =========================================
#
# A step sends the functions of some homes, but for those that were at the same number with
# the same bytes. So each function of such a home is among the patches, or it was there
# (homes.sent), and the patches say nothing but the bytes of these functions (homes.gives).

import Base
import ../../../Compiler/Wasm/shared/bytes.bend as By
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Emit/impl.bend as Em
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Shared/proofs/kit.bend as K
import ./host_at.bend as A
import ../../../Shared/proofs/split.bend as Sz
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/lin.bend as L

def Bodies() -> Data:
  List<&2, Ob.Body>

# The same bytes
# --------------

# A part is a kind and its words, in a tree: the test compares both, and the bytes come from both (row, part.bytes).
# The test has a case for two parts of one kind. So that the other pairs need no case here, row is a table: what it says
# of each pair of kinds, for any fields.
type Words is Data:
  One{w: U32}
  Two{x: Words, y: Words}

def Words.is(x: Words, y: Words) -> Bool:
  match x y:
    case One{a} One{b}:
      U32.is_eq(a, b)
    case Two{a, b} Two{c, d}:
      Bool.and(Words.is(a, c), Words.is(b, d))
    case _ _:
      False{}

def words.eq(x: Words, y: Words, +h: K.Yes(Words.is(x, y))) -> {x == y : Words}:
  match x y:
    case One{+a} One{+b}:
      %Q.eq.of(a, b, h) : {One{a} == One{_} : Words}
      {==}
    case Two{+a, +b} Two{+c, +d}:
      %words.eq(a, c, K.and.l(Words.is(a, c), Words.is(b, d), h)) : {x == Two{_, d} : Words}
      %words.eq(b, d, K.and.r(Words.is(a, c), Words.is(b, d), h)) : {x == Two{a, _} : Words}
      {==}
    case One{_} Two{_, _}:
      K.ff({x == y : Words}, h)
    case Two{_, _} One{_}:
      K.ff({x == y : Words}, h)

type Said is Data:
  Said{k: Nat, w: Words}

def Said.is(x: Said, y: Said) -> Bool:
  match x y:
    case Said{j, v} Said{k, w}:
      Bool.and(Nat.is_eq(j, k), Words.is(v, w))

def said.eq(x: Said, y: Said, +h: K.Yes(Said.is(x, y))) -> {x == y : Said}:
  match x y:
    case Said{+j, +v} Said{+k, +w}:
      %K.eq.nat(j, k, K.and.l(Nat.is_eq(j, k), Words.is(v, w), h)) : {x == Said{_, w} : Said}
      %words.eq(v, w, K.and.r(Nat.is_eq(j, k), Words.is(v, w), h)) : {x == Said{j, _} : Said}
      {==}

def Say(p: Ob.Part, t: Ob.Rows) -> Said:
  match p:
    case Ob.Part.byte{a}:
      Said{0n, One{a}}
    case Ob.Part.two{a}:
      Said{1n, One{a}}
    case Ob.Part.three{a}:
      Said{2n, One{a}}
    case Ob.Part.four{a}:
      Said{3n, One{a}}
    case Ob.Part.eight{a, b, c, d, e, f, g, h}:
      Said{3n, Two{Two{Two{One{a}, One{b}}, Two{One{c}, One{d}}}, Two{Two{One{e}, One{f}}, Two{One{g}, One{h}}}}}
    case Ob.Part.half{a, b, c, d}:
      Said{3n, Two{Two{One{a}, One{b}}, Two{One{c}, One{d}}}}
    case Ob.Part.pair{a, b}:
      Said{3n, Two{One{a}, One{b}}}
    case Ob.Part.fn{s, p, u}:
      Said{4n, One{Ob.Rows.fn(s, p, u, t)}}
    case Ob.Part.kind{p}:
      Said{5n, One{Ob.Rows.kind(p, t)}}
    case Ob.Part.fn_low{s, p, u}:
      Said{6n, One{Ob.Rows.fn(s, p, u, t)}}
    case Ob.Part.kind_low{p}:
      Said{7n, One{Ob.Rows.kind(p, t)}}
    case Ob.Part.ctor{p, a, b}:
      Said{8n, Two{One{Ob.Rows.kind(p, t)}, Two{One{a}, One{b}}}}

def Fours(w: Words, r: A.Bs()) -> A.Bs():
  match w:
    case One{a}:
      Ob.Four(a, r)
    case Two{x, y}:
      Fours(y, Fours(x, r))

def Said.bytes(s: Said, r: A.Bs()) -> A.Bs():
  match s:
    case Said{0n, One{a}}:
      By.Put(a, r)
    case Said{1n, One{+a}}:
      By.Put(a, By.Put(U32.shrn(a, 8n), r))
    case Said{2n, One{+a}}:
      By.Put(a, By.Put(U32.shrn(a, 8n), By.Put(U32.shrn(a, 16n), r)))
    case Said{3n, w}:
      Fours(w, r)
    case Said{4n, One{a}}:
      Ob.Leb4(a, r)
    case Said{5n, One{a}}:
      Ob.Leb4(a, r)
    case Said{6n, One{a}}:
      Ob.Low4(a, r)
    case Said{7n, One{a}}:
      Ob.Low4(a, r)
    case Said{_, Two{One{k}, Two{One{a}, One{b}}}}:
      Ob.Ctor.bytes(Em.Hi(k, a), b, r)
    case _:
      r

def part.bytes(p: Ob.Part, -ps: List<&2, Ob.Part>, -t: Ob.Rows, -r: A.Bs()) -> {Ob.Parts.bytes(Con{p, ps}, t, r) == Ob.Parts.bytes(ps, t, Said.bytes(Say(p, t), r)) : A.Bs()}:
  match p:
    case Ob.Part.byte{_}:
      {==}
    case Ob.Part.two{_}:
      {==}
    case Ob.Part.three{_}:
      {==}
    case Ob.Part.four{_}:
      {==}
    case Ob.Part.eight{_, _, _, _, _, _, _, _}:
      {==}
    case Ob.Part.half{_, _, _, _}:
      {==}
    case Ob.Part.pair{_, _}:
      {==}
    case Ob.Part.fn{_, _, _}:
      {==}
    case Ob.Part.kind{_}:
      {==}
    case Ob.Part.fn_low{_, _, _}:
      {==}
    case Ob.Part.kind_low{_}:
      {==}
    case Ob.Part.ctor{_, _, _}:
      {==}

# the fields of any part, and the part of the kind k with them
type Fields is Data:
  Fields{s: Nt.Side, p: Ob.Place, u: Nat, a: U32, b: U32, c: U32, d: U32, e: U32, f: U32, g: U32, h: U32}

def Fields.call(a: U32) -> Fields:
  Fields{Nt.Side.call{}, Ob.Place.here{}, 0n, a, 0, 0, 0, 0, 0, 0, 0}


def Make(k: Nat, x: Fields) -> Ob.Part:
  match k x:
    case 0n Fields{_, _, _, a, _, _, _, _, _, _, _}:
      Ob.Part.byte{a}
    case 1n Fields{_, _, _, a, _, _, _, _, _, _, _}:
      Ob.Part.two{a}
    case 2n Fields{_, _, _, a, _, _, _, _, _, _, _}:
      Ob.Part.three{a}
    case 3n Fields{_, _, _, a, _, _, _, _, _, _, _}:
      Ob.Part.four{a}
    case 4n Fields{_, _, _, a, b, c, d, e, f, g, h}:
      Ob.Part.eight{a, b, c, d, e, f, g, h}
    case 5n Fields{_, _, _, a, b, c, d, _, _, _, _}:
      Ob.Part.half{a, b, c, d}
    case 6n Fields{_, _, _, a, b, _, _, _, _, _, _}:
      Ob.Part.pair{a, b}
    case 7n Fields{s, p, u, _, _, _, _, _, _, _, _}:
      Ob.Part.fn{s, p, u}
    case 8n Fields{_, p, _, _, _, _, _, _, _, _, _}:
      Ob.Part.kind{p}
    case 9n Fields{s, p, u, _, _, _, _, _, _, _, _}:
      Ob.Part.fn_low{s, p, u}
    case 10n Fields{_, p, _, _, _, _, _, _, _, _, _}:
      Ob.Part.kind_low{p}
    case _ Fields{_, p, _, a, b, _, _, _, _, _, _}:
      Ob.Part.ctor{p, a, b}

def Each(n: Nat, -P: Nat -> Type) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+m:
      P(0n) & Each(m, k => P(1n+k))

def each.at(n: Nat, k: Nat, -P: Nat -> Type, h: K.Yes(Nat.is_lt(k, n)), c: Each(n, P)) -> P(k):
  match n k:
    case 0n +k:
      K.lt.zero(P(k), k, h)
    case 1n+_ 0n:
      (a, _) = c
      a
    case 1n+m 1n+j:
      (_, b) = c
      each.at(m, j, i => P(1n+i), h, b)

def part.of(p: Ob.Part, -P: Ob.Part -> Type, all: @+x: Fields -> Each(12n, k => P(Make(k, x)))) -> P(p):
  match p:
    case Ob.Part.byte{+a}:
      each.at(12n, 0n, k => P(Make(k, Fields.call(a))), {==}, all(Fields.call(a)))
    case Ob.Part.two{+a}:
      each.at(12n, 1n, k => P(Make(k, Fields.call(a))), {==}, all(Fields.call(a)))
    case Ob.Part.three{+a}:
      each.at(12n, 2n, k => P(Make(k, Fields.call(a))), {==}, all(Fields.call(a)))
    case Ob.Part.four{+a}:
      each.at(12n, 3n, k => P(Make(k, Fields.call(a))), {==}, all(Fields.call(a)))
    case Ob.Part.eight{+a, +b, +c, +d, +e, +f, +g, +h}:
      +t1: Fields = Fields{Nt.Side.call{}, Ob.Place.here{}, 0n, a, b, c, d, e, f, g, h}
      each.at(12n, 4n, k => P(Make(k, t1)), {==}, all(t1))
    case Ob.Part.half{+a, +b, +c, +d}:
      +t2: Fields = Fields{Nt.Side.call{}, Ob.Place.here{}, 0n, a, b, c, d, 0, 0, 0, 0}
      each.at(12n, 5n, k => P(Make(k, t2)), {==}, all(t2))
    case Ob.Part.pair{+a, +b}:
      +t3: Fields = Fields{Nt.Side.call{}, Ob.Place.here{}, 0n, a, b, 0, 0, 0, 0, 0, 0}
      each.at(12n, 6n, k => P(Make(k, t3)), {==}, all(t3))
    case Ob.Part.fn{+s, +p, +u}:
      each.at(12n, 7n, k => P(Make(k, Fields{s, p, u, 0, 0, 0, 0, 0, 0, 0, 0})), {==}, all(Fields{s, p, u, 0, 0, 0, 0, 0, 0, 0, 0}))
    case Ob.Part.kind{+p}:
      each.at(12n, 8n, k => P(Make(k, Fields{Nt.Side.call{}, p, 0n, 0, 0, 0, 0, 0, 0, 0, 0})), {==}, all(Fields{Nt.Side.call{}, p, 0n, 0, 0, 0, 0, 0, 0, 0, 0}))
    case Ob.Part.fn_low{+s, +p, +u}:
      each.at(12n, 9n, k => P(Make(k, Fields{s, p, u, 0, 0, 0, 0, 0, 0, 0, 0})), {==}, all(Fields{s, p, u, 0, 0, 0, 0, 0, 0, 0, 0}))
    case Ob.Part.kind_low{+p}:
      each.at(12n, 10n, k => P(Make(k, Fields{Nt.Side.call{}, p, 0n, 0, 0, 0, 0, 0, 0, 0, 0})), {==}, all(Fields{Nt.Side.call{}, p, 0n, 0, 0, 0, 0, 0, 0, 0, 0}))
    case Ob.Part.ctor{+p, +a, +b}:
      each.at(12n, 11n, k => P(Make(k, Fields{Nt.Side.call{}, p, 0n, a, b, 0, 0, 0, 0, 0, 0})), {==}, all(Fields{Nt.Side.call{}, p, 0n, a, b, 0, 0, 0, 0, 0, 0}))

def Row(p: Ob.Part, q: Ob.Part, ps: List<&2, Ob.Part>, qs: List<&2, Ob.Part>, t: Ob.Rows, u: Ob.Rows) -> Data:
  {Lk.Parts.same(Con{p, ps}, Con{q, qs}, t, u) == Sd.Bool.then(Said.is(Say(p, t), Say(q, u)), _ => Lk.Parts.same(ps, qs, t, u)) : Bool}

def rows(x: Fields, y: Fields, -ps: List<&2, Ob.Part>, -qs: List<&2, Ob.Part>, -t: Ob.Rows, -u: Ob.Rows) -> Each(12n, i => Each(12n, j => Row(Make(i, x), Make(j, y), ps, qs, t, u))):
  match x y:
    case Fields{_, _, _, _, _, _, _, _, _, _, _} Fields{_, _, _, _, _, _, _, _, _, _, _}:
      (({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}), ({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}), ({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}), ({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}), ({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}), ({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}), ({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}), ({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}), ({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}), ({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}), ({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}), ({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}), Unit{})

def nil.row(x: Fields, -ps: List<&2, Ob.Part>, -t: Ob.Rows, -u: Ob.Rows) -> Each(12n, i => {False{} == Lk.Parts.same(Con{Make(i, x), ps}, Nil{}, t, u) : Bool}):
  match x:
    case Fields{_, _, _, _, _, _, _, _, _, _, _}:
      ({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{})

def parts.same(ps: List<&2, Ob.Part>, qs: List<&2, Ob.Part>, +t: Ob.Rows, +u: Ob.Rows, +r: A.Bs(), h: K.Yes(Lk.Parts.same(ps, qs, t, u))) -> {Ob.Parts.bytes(ps, t, r) == Ob.Parts.bytes(qs, u, r) : A.Bs()}:
  match ps qs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.ff({Ob.Parts.bytes(ps, t, r) == Ob.Parts.bytes(qs, u, r) : A.Bs()}, h)
    case Con{+p, +ps2} Nil{}:
      K.ff({Ob.Parts.bytes(ps, t, r) == r : A.Bs()}, (%h : {False{} == _ : Bool}; part.of(p, w => {False{} == Lk.Parts.same(Con{w, ps2}, Nil{}, t, u) : Bool}, x => nil.row(x, ps2, t, u))))
    case Con{+p, +ps2} Con{+q, +qs2}:
      -t4 = Ob.Parts.bytes(ps2, t, Said.bytes(Say(p, t), r))
      -t3 = Ob.Parts.bytes(qs2, u, Said.bytes(Say(q, u), r))
      -t2 = Lk.Parts.same(ps2, qs2, t, u)
      +t1 = Said.is(Say(p, t), Say(q, u))
      +g = {(%part.of(q, z => Row(p, z, ps2, qs2, t, u), +y => part.of(p, w => Each(12n, j => Row(w, Make(j, y), ps2, qs2, t, u)), x => rows(x, y, ps2, qs2, t, u))) : K.Yes(_); h) : {Sd.Bool.then(t1, _ => t2) == True{} : Bool}}
      %Equal.sym(A.Bs(), Ob.Parts.bytes(Con{q, qs2}, u, r), t3, part.bytes(q, qs2, u, r)) : {Ob.Parts.bytes(Con{p, ps2}, t, r) == _ : A.Bs()}
      %Equal.sym(A.Bs(), Ob.Parts.bytes(Con{p, ps2}, t, r), t4, part.bytes(p, ps2, t, r)) : {_ == t3 : A.Bs()}
      %said.eq(Say(p, t), Say(q, u), Bo.then.l(t1, _ => t2, g)) : {t4 == Ob.Parts.bytes(qs2, u, Said.bytes(_, r)) : A.Bs()}
      parts.same(ps2, qs2, t, u, Said.bytes(Say(p, t), r), Bo.then.r(t1, _ => t2, g))

# What a home has
# ---------------

def Code.bodies(c: Lk.Code) -> Bodies():
  match c:
    case Lk.Code{bs, _, _}:
      bs

def Code.numbers(c: Lk.Code) -> Lk.Numbers:
  match c:
    case Lk.Code{_, ns, _}:
      ns

def Code.rows(c: Lk.Code) -> Ob.Rows:
  match c:
    case Lk.Code{_, _, t}:
      t

def At(bs: Bodies(), k: Nat) -> Maybe<&2, Ob.Body>:
  List.get(&2, Ob.Body, bs, k)

# the function b with the number x and the rows t was o among cs, with the number y and the
# rows s, and the same bytes
def Same(+cs: Bodies(), +k: Nat, +x: U32, +y: U32, +b: Ob.Body, +t: Ob.Rows, +s: Ob.Rows) -> Data:
  Sigma<&2, &2, Ob.Body, o => K.P2({At(cs, k) == Some{o} : Maybe<&2, Ob.Body>}, K.P2({x == y : U32}, {Ob.Body.bytes(b, t, Nil{}) == Ob.Body.bytes(o, s, Nil{}) : A.Bs()}))>

def Sent(+qs: A.Patches(), +cs: Bodies(), +k: Nat, +x: U32, +y: U32, +b: Ob.Body, +t: Ob.Rows, +s: Ob.Rows) -> Data:
  Either<&2, &2, K.Yes(A.Makes(qs, x)), Same(cs, k, x, y, b, t, s)>

# Functions of a home
# -------------------

def patch.makes(b: Bool, +i: U32, -c: Ob.Body, -t: Ob.Rows, +r: A.Patches(), +x: U32, h: K.Yes(A.Makes(r, x))) -> K.Yes(A.Makes(Lk.Body.patch(b, i, c, t, r), x)):
  match b:
    case True{}:
      h
    case False{}:
      Bo.or.r(U32.is_eq(x, i), A.Makes(r, x), h)

def bodies.makes(bs: Bodies(), cs: Bodies(), +u: Nat, +ns: Lk.Numbers, +ms: Lk.Numbers, +t: Ob.Rows, +s: Ob.Rows, +r: A.Patches(), +x: U32, h: K.Yes(A.Makes(r, x))) -> K.Yes(A.Makes(Lk.Bodies.patches(bs, cs, u, ns, ms, t, s, r), x)):
  match bs cs:
    case Nil{} _:
      h
    case Con{_, +rest} Nil{}:
      Bo.or.r(U32.is_eq(x, Lk.Numbers.at(ns, u)), A.Makes(Lk.Bodies.patches(rest, cs, 1n+u, ns, ms, t, s, r), x), bodies.makes(rest, cs, 1n+u, ns, ms, t, s, r, x, h))
    case Con{+b, +rest} Con{+c, +more}:
      +i = Lk.Numbers.at(ns, u)
      patch.makes(Sd.Bool.then(U32.is_eq(i, Lk.Numbers.at(ms, u)), y => Lk.Body.same(b, c, t, s)), i, b, t, Lk.Bodies.patches(rest, more, 1n+u, ns, ms, t, s, r), x, bodies.makes(rest, more, 1n+u, ns, ms, t, s, r, x, h))

def sent.up(+same: Bool, +i: U32, +c: Ob.Body, +t0: Ob.Rows, +r: A.Patches(), +o0: Ob.Body, -cs: Bodies(), -k: Nat, +x: U32, -y: U32, -b: Ob.Body, -t: Ob.Rows, -s: Ob.Rows, h: Sent(r, cs, k, x, y, b, t, s)) -> Sent(Lk.Body.patch(same, i, c, t0, r), Con{o0, cs}, 1n+k, x, y, b, t, s):
  match h:
    case Inl{e}:
      Inl{patch.makes(same, i, c, t0, r, x, e)}
    case Inr{_}:
      h

def at.nil(k: Nat) -> {At(Nil{}, k) == None{} : Maybe<&2, Ob.Body>}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def sent.new(+i: U32, +c: Ob.Body, +t0: Ob.Rows, +r: A.Patches(), +k: Nat, +x: U32, -y: U32, -b: Ob.Body, -t: Ob.Rows, -s: Ob.Rows, h: Sent(r, Nil{}, k, x, y, b, t, s)) -> Sent(Con{Lk.Patch.fn{i, c, t0}, r}, Nil{}, 1n+k, x, y, b, t, s):
  match h:
    case Inl{e}:
      Inl{Bo.or.r(U32.is_eq(x, i), A.Makes(r, x), e)}
    case Inr{w}:
      match w:
        case Tuple{+o, Tuple{e2, _}}:
          K.none.some(Ob.Body, Sent(Con{Lk.Patch.fn{i, c, t0}, r}, Nil{}, 1n+k, x, y, b, t, s), o, (%at.nil(k) : {_ == Some{o} : Maybe<&2, Ob.Body>}; e2))

# the function k of bs, which has the number k more than u
def bodies.sent(bs: Bodies(), cs: Bodies(), k: Nat, +u: Nat, +ns: Lk.Numbers, +ms: Lk.Numbers, +t: Ob.Rows, +s: Ob.Rows, +r: A.Patches(), +b: Ob.Body, e: {At(bs, k) == Some{b} : Maybe<&2, Ob.Body>}) ->
  Sent(Lk.Bodies.patches(bs, cs, u, ns, ms, t, s, r), cs, k, Lk.Numbers.at(ns, Nat.add(k, u)), Lk.Numbers.at(ms, Nat.add(k, u)), b, t, s):
  match bs cs k:
    case Nil{} +ds +j:
      K.none.some(Ob.Body, Sent(r, ds, j, Lk.Numbers.at(ns, Nat.add(j, u)), Lk.Numbers.at(ms, Nat.add(j, u)), b, t, s), b, e)
    case Con{+c, +rest} Nil{} 0n:
      -t1 = Lk.Bodies.patches(rest, cs, 1n+u, ns, ms, t, s, r)
      +i = Lk.Numbers.at(ns, u)
      %K.some.inj(Ob.Body, c, b, e) : Sent(Con{Lk.Patch.fn{i, c, t}, t1}, cs, 0n, i, Lk.Numbers.at(ms, u), _, t, s)
      Inl{(%Equal.sym(Bool, U32.is_eq(i, i), True{}, Q.eq.same(i)) : K.Yes(Bool.or(_, A.Makes(t1, i))); {==})}
    case Con{+c, +rest} Nil{} 1n++j:
      %K.add.succ(j, u) : Sent(Con{Lk.Patch.fn{Lk.Numbers.at(ns, u), c, t}, Lk.Bodies.patches(rest, cs, 1n+u, ns, ms, t, s, r)}, cs, 1n+j, Lk.Numbers.at(ns, _), Lk.Numbers.at(ms, _), b, t, s)
      sent.new(Lk.Numbers.at(ns, u), c, t, Lk.Bodies.patches(rest, cs, 1n+u, ns, ms, t, s, r), j, Lk.Numbers.at(ns, Nat.add(j, 1n+u)), Lk.Numbers.at(ms, Nat.add(j, 1n+u)), b, t, s, bodies.sent(rest, cs, j, 1n+u, ns, ms, t, s, r, b, e))
    case Con{+c, +rest} Con{+d, +more} 0n:
      +t3 = Lk.Body.same(c, d, t, s)
      -t2 = Lk.Bodies.patches(rest, more, 1n+u, ns, ms, t, s, r)
      +i = Lk.Numbers.at(ns, u)
      +j = Lk.Numbers.at(ms, u)
      %K.some.inj(Ob.Body, c, b, e) : Sent(Lk.Body.patch(Sd.Bool.then(U32.is_eq(i, j), y => t3), i, c, t, t2), cs, 0n, i, j, _, t, s)
      Sz.bool.of(Sd.Bool.then(U32.is_eq(i, j), y => t3), same => Sent(Lk.Body.patch(same, i, c, t, t2), Con{d, more}, 0n, i, j, c, t, s), es => (+h0 = es; Inr{(d, ({==}, (Q.eq.of(i, j, Bo.then.l(U32.is_eq(i, j), y2 => t3, h0)), {\{Ob.Body: _ => +m => +ps => (-t4 = By.Uleb.nat(m, Ob.Parts.bytes(ps, t, Nil{})); \{Ob.Body: _ => +n => +qs => h2 => (+h02 = h2; %K.eq.nat(m, n, Bo.then.l(Nat.is_eq(m, n), x => Lk.Parts.same(ps, qs, t, s), h02)) : {t4 == By.Uleb.nat(_, Ob.Parts.bytes(qs, s, Nil{})) : A.Bs()}; %parts.same(ps, qs, t, s, Nil{}, Bo.then.r(Nat.is_eq(m, n), x => Lk.Parts.same(ps, qs, t, s), h02)) : {t4 == By.Uleb.nat(m, _) : A.Bs()}; {==}); \{}}); \{}} : @b2: Ob.Body -> @c2: Ob.Body -> @h2: K.Yes(Lk.Body.same(b2, c2, t, s)) -> {Ob.Body.bytes(b2, t, Nil{}) == Ob.Body.bytes(c2, s, Nil{}) : A.Bs()}}(c, d, Bo.then.r(U32.is_eq(i, j), y2 => t3, h0)))))}), es => Inl{(%Equal.sym(Bool, U32.is_eq(i, i), True{}, Q.eq.same(i)) : K.Yes(Bool.or(_, A.Makes(t2, i))); {==})})
    case Con{+c, +rest} Con{+d, +more} 1n++j:
      +t5 = Lk.Bodies.patches(rest, more, 1n+u, ns, ms, t, s, r)
      +i = Lk.Numbers.at(ns, u)
      %K.add.succ(j, u) : Sent(Lk.Body.patch(Sd.Bool.then(U32.is_eq(i, Lk.Numbers.at(ms, u)), y => Lk.Body.same(c, d, t, s)), i, c, t, t5), cs, 1n+j, Lk.Numbers.at(ns, _), Lk.Numbers.at(ms, _), b, t, s)
      sent.up(Sd.Bool.then(U32.is_eq(i, Lk.Numbers.at(ms, u)), y => Lk.Body.same(c, d, t, s)), i, c, t, t5, d, more, j, Lk.Numbers.at(ns, Nat.add(j, 1n+u)), Lk.Numbers.at(ms, Nat.add(j, 1n+u)), b, t, s, bodies.sent(rest, more, j, 1n+u, ns, ms, t, s, r, b, e))

def code.sent(c: Lk.Code, d: Lk.Code, +k: Nat, +r: A.Patches(), +b: Ob.Body, e: {At(Code.bodies(c), k) == Some{b} : Maybe<&2, Ob.Body>}) ->
  Sent(Lk.Code.patches(c, d, r), Code.bodies(d), k, Lk.Numbers.at(Code.numbers(c), k), Lk.Numbers.at(Code.numbers(d), k), b, Code.rows(c), Code.rows(d)):
  match c d:
    case Lk.Code{+bs, +ns, +t} Lk.Code{+cs, +ms, +s}:
      %K.add.zero(k) : Sent(Lk.Bodies.patches(bs, cs, 0n, ns, ms, t, s, r), cs, k, Lk.Numbers.at(ns, _), Lk.Numbers.at(ms, _), b, t, s)
      bodies.sent(bs, cs, k, 0n, ns, ms, t, s, r, b, e)

# Homes
# -----

def Homes() -> Data:
  List<&2, Nt.Home>

def Mem(hs: Homes(), +h: Nt.Home) -> Data:
  match hs:
    case Nil{}:
      K.Yes(False{})
    case Con{i, rest}:
      Either<&2, &2, {i == h : Nt.Home}, Mem(rest, h)>

# the number of the function u of h in the program l
def Num(l: Lk.Linked, +h: Nt.Home, u: Nat) -> U32:
  Lk.Numbers.at(Code.numbers(Lk.Home.code(h, l)), u)

# the bytes of the function b of h in l
def Bytes(l: Lk.Linked, +h: Nt.Home, b: Ob.Body) -> A.Bs():
  Ob.Body.bytes(b, Code.rows(Lk.Home.code(h, l)), Nil{})

# the function u of h is b in the program l
def Is(l: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  {At(Code.bodies(Lk.Home.code(h, l)), u) == Some{b} : Maybe<&2, Ob.Body>}

# the function u of h, which is b in l, is among the patches, or it was in the program o
def Goes(+qs: A.Patches(), +o: Lk.Linked, +l: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  Sent(qs, Code.bodies(Lk.Home.code(h, o)), u, Num(l, h, u), Num(o, h, u), b, Code.rows(Lk.Home.code(h, l)), Code.rows(Lk.Home.code(h, o)))

def goes.up(+c: Lk.Code, +d: Lk.Code, +r: A.Patches(), -cs: Bodies(), -k: Nat, +x: U32, -y: U32, -b: Ob.Body, -t: Ob.Rows, -s: Ob.Rows, h: Sent(r, cs, k, x, y, b, t, s)) -> Sent(Lk.Code.patches(c, d, r), cs, k, x, y, b, t, s):
  match h:
    case Inl{e}:
      Inl{{\{Lk.Code: bs => ns => t2 => \{Lk.Code: cs2 => ms => s2 => bodies.makes(bs, cs2, 0n, ns, ms, t2, s2, r, x, e); \{}}; \{}} : @c2: Lk.Code -> @d2: Lk.Code -> K.Yes(A.Makes(Lk.Code.patches(c2, d2, r), x))}(c, d)}
    case Inr{_}:
      h

# FACT: each function of the homes that go out is among the patches, or it was there
def homes.sent(hs: Homes(), +o: Lk.Linked, +l: Lk.Linked, +r: A.Patches(), +h: Nt.Home, +u: Nat, +b: Ob.Body, +e: Is(l, h, u, b), m: Mem(hs, h)) -> Goes(Lk.Homes.patches(hs, o, l, r), o, l, h, u, b):
  match hs m:
    case Nil{} +z:
      K.ff(Goes(r, o, l, h, u, b), z)
    case Con{+i, +rest} Inl{q}:
      %Equal.sym(Nt.Home, i, h, q) : Goes(Lk.Code.patches(Lk.Home.code(_, l), Lk.Home.code(_, o), Lk.Homes.patches(rest, o, l, r)), o, l, h, u, b)
      code.sent(Lk.Home.code(h, l), Lk.Home.code(h, o), u, Lk.Homes.patches(rest, o, l, r), b, e)
    case Con{+i, +rest} Inr{n}:
      goes.up(Lk.Home.code(i, l), Lk.Home.code(i, o), Lk.Homes.patches(rest, o, l, r), Code.bodies(Lk.Home.code(h, o)), u, Num(l, h, u), Num(o, h, u), b, Code.rows(Lk.Home.code(h, l)), Code.rows(Lk.Home.code(h, o)),
        homes.sent(rest, o, l, r, h, u, b, e, n))

# What they say
# -------------

# each function of bs with the number x has the bytes w. u: the first one
def Bodies.give(bs: Bodies(), +u: Nat, +ns: Lk.Numbers, +t: Ob.Rows, +x: U32, +w: A.Bs()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2(L.When(U32.is_eq(x, Lk.Numbers.at(ns, u)), {Ob.Body.bytes(b, t, Nil{}) == w : A.Bs()}), Bodies.give(rest, 1n+u, ns, t, x, w))

def Code.give(c: Lk.Code, +x: U32, +w: A.Bs()) -> Data:
  match c:
    case Lk.Code{bs, ns, t}:
      Bodies.give(bs, 0n, ns, t, x, w)

def Homes.give(hs: Homes(), +l: Lk.Linked, +x: U32, +w: A.Bs()) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{h, rest}:
      K.P2(Code.give(Lk.Home.code(h, l), x, w), Homes.give(rest, l, x, w))

def patch.gives(b: Bool, -i: U32, -c: Ob.Body, -t: Ob.Rows, -r: A.Patches(), -x: U32, -w: A.Bs(), g: L.When(U32.is_eq(x, i), {Ob.Body.bytes(c, t, Nil{}) == w : A.Bs()}), o: A.Gives(r, x, w)) -> A.Gives(Lk.Body.patch(b, i, c, t, r), x, w):
  match b:
    case True{}:
      o
    case False{}:
      (g, o)

def bodies.gives(bs: Bodies(), cs: Bodies(), +u: Nat, +ns: Lk.Numbers, +ms: Lk.Numbers, +t: Ob.Rows, +s: Ob.Rows, +r: A.Patches(), +x: U32, +w: A.Bs(), g: Bodies.give(bs, u, ns, t, x, w), o: A.Gives(r, x, w)) -> A.Gives(Lk.Bodies.patches(bs, cs, u, ns, ms, t, s, r), x, w):
  match bs cs:
    case Nil{} _:
      o
    case Con{_, +rest} Nil{}:
      (g1, g2) = g
      (g1, bodies.gives(rest, cs, 1n+u, ns, ms, t, s, r, x, w, g2, o))
    case Con{+b, +rest} Con{+c, +more}:
      (g1, g2) = g
      +i = Lk.Numbers.at(ns, u)
      patch.gives(Sd.Bool.then(U32.is_eq(i, Lk.Numbers.at(ms, u)), y => Lk.Body.same(b, c, t, s)), i, b, t, Lk.Bodies.patches(rest, more, 1n+u, ns, ms, t, s, r), x, w, g1, bodies.gives(rest, more, 1n+u, ns, ms, t, s, r, x, w, g2, o))

# FACT: the patches give the bytes of these functions
def homes.gives(hs: Homes(), +o: Lk.Linked, +l: Lk.Linked, +r: A.Patches(), +x: U32, +w: A.Bs(), g: Homes.give(hs, l, x, w), z: A.Gives(r, x, w)) -> A.Gives(Lk.Homes.patches(hs, o, l, r), x, w):
  match hs:
    case Nil{}:
      z
    case Con{+h, +rest}:
      (g1, g2) = g
      {\{Lk.Code: bs => ns => t => \{Lk.Code: cs => ms => s => g3 => bodies.gives(bs, cs, 0n, ns, ms, t, s, Lk.Homes.patches(rest, o, l, r), x, w, g3, homes.gives(rest, o, l, r, x, w, g2, z)); \{}}; \{}} : @c2: Lk.Code -> @d2: Lk.Code -> @g3: Code.give(c2, x, w) -> A.Gives(Lk.Code.patches(c2, d2, Lk.Homes.patches(rest, o, l, r)), x, w)}(Lk.Home.code(h, l), Lk.Home.code(h, o), g1)

# Functions only
# --------------

def Patch.is_fn(p: Lk.Patch) -> Bool:
  match p:
    case Lk.Patch.fn{_, _, _}:
      True{}
    case _:
      False{}

def Fns(qs: A.Patches()) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{p, rest}:
      K.P2(K.Yes(Patch.is_fn(p)), Fns(rest))

def bodies.fns(bs: Bodies(), cs: Bodies(), +u: Nat, +ns: Lk.Numbers, +ms: Lk.Numbers, +t: Ob.Rows, +s: Ob.Rows, +r: A.Patches(), +f: Fns(r)) -> Fns(Lk.Bodies.patches(bs, cs, u, ns, ms, t, s, r)):
  match bs cs:
    case Nil{} _:
      f
    case Con{_, +rest} Nil{}:
      ({==}, bodies.fns(rest, cs, 1n+u, ns, ms, t, s, r, f))
    case Con{+b, +rest} Con{+c, +more}:
      +t1 = bodies.fns(rest, more, 1n+u, ns, ms, t, s, r, f)
      +i = Lk.Numbers.at(ns, u)
      Sz.bool(Sd.Bool.then(U32.is_eq(i, Lk.Numbers.at(ms, u)), y => Lk.Body.same(b, c, t, s)), b2 => Fns(Lk.Body.patch(b2, i, b, t, Lk.Bodies.patches(rest, more, 1n+u, ns, ms, t, s, r))), t1, ({==}, t1))

# FACT: the homes send functions only
def homes.fns(hs: Homes(), +o: Lk.Linked, +l: Lk.Linked, +r: A.Patches(), f: Fns(r)) -> Fns(Lk.Homes.patches(hs, o, l, r)):
  match hs:
    case Nil{}:
      f
    case Con{+h, +rest}:
      {\{Lk.Code: bs => ns => t => \{Lk.Code: cs => ms => s => bodies.fns(bs, cs, 0n, ns, ms, t, s, Lk.Homes.patches(rest, o, l, r), homes.fns(rest, o, l, r, f)); \{}}; \{}} : @c2: Lk.Code -> @d2: Lk.Code -> Fns(Lk.Code.patches(c2, d2, Lk.Homes.patches(rest, o, l, r)))}(Lk.Home.code(h, l), Lk.Home.code(h, o))

# FACT: a function is no part, and no head
def fns.only(qs: A.Patches(), +q: Lk.Part, +n: Lk.Naming, f: Fns(qs)) -> A.Only(qs, q, n):
  match qs:
    case Nil{}:
      Unit{}
    case Con{+p, +rest}:
      (a, b) = f
      ({\{Lk.Patch.count: _ => _ => f2 => Unit{}; \{Lk.Patch.start: _ => _ => _ => f2 => Unit{}; \{Lk.Patch.table: _ => _ => _ => f2 => Unit{}; \{Lk.Patch.code: _ => _ => f2 => Unit{}; \{Lk.Patch.names: _ => _ => f2 => Unit{}; \{Lk.Patch.part: w2855 => w2856 => f2 => K.ff(A.Patch.only(Lk.Patch.part{w2855, w2856}, q, n), f2); \{Lk.Patch.fn: _ => _ => _ => f2 => Unit{}; \{}}}}}}}} : @p2: Lk.Patch -> @f2: K.Yes(Patch.is_fn(p2)) -> A.Patch.only(p2, q, n)}(p, a), fns.only(rest, q, n, b))

def fns.low(qs: A.Patches(), f: Fns(qs)) -> A.Low(qs):
  match qs:
    case Nil{}:
      Unit{}
    case Con{+p, +rest}:
      (a, b) = f
      ({\{Lk.Patch.count: _ => _ => f2 => f2; \{Lk.Patch.start: _ => _ => _ => f2 => f2; \{Lk.Patch.table: _ => _ => _ => f2 => f2; \{Lk.Patch.code: _ => _ => f2 => f2; \{Lk.Patch.names: _ => _ => f2 => f2; \{Lk.Patch.part: _ => _ => f2 => {==}; \{Lk.Patch.fn: _ => _ => _ => f2 => {==}; \{}}}}}}}} : @p2: Lk.Patch -> @f2: K.Yes(Patch.is_fn(p2)) -> K.Yes(A.Patch.is_low(p2))}(p, a), fns.low(rest, b))
