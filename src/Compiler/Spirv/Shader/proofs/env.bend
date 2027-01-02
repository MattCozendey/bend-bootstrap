import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/shared/proofs/tree.bend as T
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/lane.bend as Ln
import ../../../../Spirv/shared/proofs/alone.bend as Al
import ../impl.bend as Sh
import ./tree.bend as Tt
import ./meaning.bend as Me
import ./steps.bend as Sp
import ./facts.bend as F
import ../../../../Shared/proofs/split.bend as By

# What a lane finds in its ids, its variables and the buffers
# ===========================================================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Constants
# ---------

def Ks.has(ks: List<&2, U32>, +x: U32) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{k, rest}:
      Bool.pick(Bool, U32.is_eq(k, x), True{}, Ks.has(rest, x))

def const.ks(ks: List<&2, U32>, +id: U32, +x: U32, +f: F.Fix, +vals: F.Vals(), h: F.Consts(ks, id, f, vals), g: Yes(Ks.has(ks, x))) -> F.Has(f, vals, Sh.Ks.id(ks, x, id), Sp.Lit(x)):
  match ks h:
    case Nil{} _:
      T.clash(F.Has(f, vals, id, Sp.Lit(x)), Equal.sym(Bool, False{}, True{}, g))
    case Con{+k, +rest} Tuple{(a, _), b}:
      By.bool.of(U32.is_eq(k, x), b2 => @g2: Yes(Bool.pick(Bool, b2, True{}, Ks.has(rest, x))) -> F.Has(f, vals, Bool.pick(U32, b2, id, Sh.Ks.id(rest, x, U32.inc(id))), Sp.Lit(x)), e => g2 => (%U.u32.eq(k, x, e) : F.Has(f, vals, id, Sp.Lit(_)); a), e => g2 => const.ks(rest, U32.inc(id), x, f, vals, b, g2))(g)

def Const.ok(+f: F.Fix, x: U32) -> Bool:
  Ks.has(F.Ids.ks(F.Fix.ids(f)), x)

def const(+f: F.Fix, +vals: F.Vals(), +x: U32, h: F.Globals(f, vals), g: Yes(Const.ok(f, x))) -> F.Has(f, vals, Sh.Ids.const(F.Fix.ids(f), x), Sp.Lit(x)):
  match h:
    case ((a, _), _):
      %{\{Sh.Ids: _ => _ => {==}; \{}} : @ids2: Sh.Ids -> {Sh.Ks.id(F.Ids.ks(ids2), x, 18) == Sh.Ids.const(ids2, x) : U32}}(F.Fix.ids(f)) : F.Has(f, vals, _, Sp.Lit(x))
      const.ks(F.Ids.ks(F.Fix.ids(f)), 18, x, f, vals, a, g)

# Pointers to buffers
# -------------------

def Buf.ok(n: Nat, +j: U32, +b: U32) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+p:
      Bool.pick(Bool, U32.is_eq(j, b), True{}, Buf.ok(p, U32.inc(j), b))

def buf.go(n: Nat, +j: U32, +b: U32, +f: F.Fix, +vals: F.Vals(), h: F.Bufs(n, j, f, vals), g: Yes(Buf.ok(n, j, b))) -> F.Has(f, vals, U32.add(14, b), Sp.Buf(b)):
  match n h:
    case 0n _:
      T.clash(F.Has(f, vals, U32.add(14, b), Sp.Buf(b)), Equal.sym(Bool, False{}, True{}, g))
    case 1n++p Tuple{(a, _), r}:
      By.bool.of(U32.is_eq(j, b), c => @g2: Yes(Bool.pick(Bool, c, True{}, Buf.ok(p, U32.inc(j), b))) -> F.Has(f, vals, U32.add(14, b), Sp.Buf(b)), e => g2 => (%U.u32.eq(j, b, e) : F.Has(f, vals, U32.add(14, _), Sp.Buf(_)); a), e => g2 => buf.go(p, U32.inc(j), b, f, vals, r, g2))(g)

def buf(+f: F.Fix, +vals: F.Vals(), +b: U32, h: F.Globals(f, vals), g: Yes(Buf.ok(4n, 0, b))) -> F.Has(f, vals, U32.add(14, b), Sp.Buf(b)):
  match h:
    case (_, (a, _)):
      buf.go(4n, 0, b, f, vals, a, g)

# Variables
# ---------

def Slot(vt: F.Vals(), s: U32, v: U32) -> Data:
  {Tr.Tree.get(Sx.Val, vt, s) == Some{Sp.Lit(v)} : Maybe<&2, Sx.Val>}

# the variables with the numbers ss have the values vs
def Slots(ss: List<&2, U32>, vs: List<&2, U32>, +vt: F.Vals()) -> Data:
  match ss vs:
    case Nil{} Nil{}:
      Unit
    case Con{s, rest} Con{v, more}:
      K.P2(Slot(vt, s, v), Slots(rest, more, vt))
    case _ _:
      Empty

# the variable that the id of i points to has the value x
def Home(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +i: U32, +x: U32) -> Data:
  Sigma<&2, &2, U32, +s => K.P2(F.Has(f, vals, Sh.Ids.var(F.Fix.ids(f), i), Sp.Var(s, Tt.Ty.word())), Slot(vt, s, x))>

def var.go(ss: List<&2, U32>, vs: List<&2, U32>, +j: U32, +f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +i: U32, +x: U32, h: F.Vars(ss, j, f, vals), g: Slots(ss, vs, vt),
  e: {Me.At(U32, vs, i, j) == Some{x} : Maybe<&2, U32>}) -> Home(f, vals, vt, i, x):
  match ss vs h g:
    case Nil{} Nil{} _ _:
      T.none.some(Home(f, vals, vt, i, x), U32, x, e)
    case Con{+s, rest} Con{+v, +more} Tuple{(a, _), b} Tuple{c, d}:
      By.bool.of(U32.is_eq(j, i), b2 => @g2: {Bool.pick(Maybe<&2, U32>, b2, Some{v}, Me.At(U32, more, i, U32.inc(j))) == Some{x} : Maybe<&2, U32>} -> Home(f, vals, vt, i, x), e2 => g2 => (s, ((%U.u32.eq(j, i, e2) : F.Has(f, vals, Sh.Ids.var(F.Fix.ids(f), _), Sp.Var(s, Tt.Ty.word())); a), (%T.some.inj(U32, v, x, g2) : Slot(vt, s, _); c))), e2 => g2 => var.go(rest, more, U32.inc(j), f, vals, vt, i, x, b, d, g2))(e)
    case Nil{} Con{_, _} _ z:
      Empty.absurd(Home(f, vals, vt, i, x), z)
    case Con{_, _} Nil{} _ z:
      Empty.absurd(Home(f, vals, vt, i, x), z)

def var(+f: F.Fix, +vals: F.Vals(), +vs: List<&2, U32>, +vt: F.Vals(), +i: U32, +x: U32, h: F.Globals(f, vals), g: Slots(F.Fix.ss(f), vs, vt),
  e: {Me.At(U32, vs, i, 0) == Some{x} : Maybe<&2, U32>}) -> Home(f, vals, vt, i, x):
  match h:
    case ((_, a), _):
      var.go(F.Fix.ss(f), vs, 0, f, vals, vt, i, x, a, g, e)

# Buffers
# -------

# the buffers bs, that only the lane a has used, are m but for the marks
def Mem(a: U32, +bs: Mm.Buffers, m: Mm.Buffers) -> Data:
  K.P2(Yes(Al.Buffers.own(a, bs)), {Mm.Buffers.settle(bs) == m : Mm.Buffers})

# the buffer d of bs has the word i
def There(+a: U32, +bs: Mm.Buffers, +b: U32, +i: U32, +d: Mm.Buffer) -> Data:
  K.P2(K.P2({Mm.Buffers.at(bs, b) == Some{d} : Maybe<&2, Mm.Buffer>}, Yes(Al.Buffer.own(a, d))), K.P2(Yes(U32.is_lt(i, Mm.Buffer.size(d))), Yes(U32.is_lt(i, 1073741824))))

def Reads(+a: U32, +bs: Mm.Buffers, +b: U32, +i: U32, +x: U32) -> Data:
  Sigma<&2, &2, Mm.Buffer, +d => K.P2(There(a, bs, b, i, d), {U32{Mm.Buffer.word(d, i)} == x : U32})>

def Writes(+a: U32, +bs: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffer, +d => K.P2(There(a, bs, b, i, d), {Mm.Buffers.with(Mm.Buffers.settle(bs), b, Mm.Buffer.with_word(Mm.Buffer.settle(d), i, Me.Word.of(x))) == m : Mm.Buffers})>

# a pick with no other way
def pick.is(-A: Data, +b: Bool, +x: A, +y: A, h: {Bool.pick(Maybe<&2, A>, b, Some{x}, None{}) == Some{y} : Maybe<&2, A>}) -> K.P2(Yes(b), {x == y : A}):
  match b:
    case True{}:
      ({==}, T.some.inj(A, x, y, h))
    case False{}:
      T.none.some(K.P2(Yes(b), {x == y : A}), A, y, h)

def there(+a: U32, +bs: Mm.Buffers, +b: U32, +i: U32, +d: Mm.Buffer, e: {Mm.Buffers.at(bs, b) == Some{d} : Maybe<&2, Mm.Buffer>}, o: Yes(Al.Buffer.own(a, d)),
  +h: Yes(Me.Has(Mm.Buffer.settle(d), i))) -> There(a, bs, b, i, d):
  ((e, o), ((%Al.size.settle(d) : Yes(U32.is_lt(i, _)); Al.and.r(U32.is_lt(i, 1073741824), U32.is_lt(i, Mm.Buffer.size(Mm.Buffer.settle(d))), h)),
    Al.and.l(U32.is_lt(i, 1073741824), U32.is_lt(i, Mm.Buffer.size(Mm.Buffer.settle(d))), h)))

def reads(+a: U32, +bs: Mm.Buffers, +m: Mm.Buffers, +b: U32, +i: U32, +x: U32, h: Mem(a, bs, m), e: {Me.Read(m, b, i) == Some{x} : Maybe<&2, U32>}) -> Reads(a, bs, b, i, x):
  match h:
    case (o, s):
      By.maybe.of(Mm.Buffer, Mm.Buffers.at(bs, b), q => @o2: Al.Own.at(a, q) -> @h2: {Maybe.bind(&2, Mm.Buffer, U32, Al.Settled(q), c => Me.Read.of(c, i)) == Some{x} : Maybe<&2, U32>} -> Reads(a, bs, b, i, x), e2 => o2 => h2 => T.none.some(Reads(a, bs, b, i, x), U32, x, h2), +d => e2 => o2 => h2 => (+p = pick.is(U32, Me.Has(Mm.Buffer.settle(d), i), U32{Mm.Buffer.word(Mm.Buffer.settle(d), i)}, x, h2); (d, (there(a, bs, b, i, d, e2, o2, K.p2.fst(Yes(Me.Has(Mm.Buffer.settle(d), i)), {U32{Mm.Buffer.word(Mm.Buffer.settle(d), i)} == x : U32}, p)), (%Al.word.settle(d, i) : {U32{_} == x : U32}; K.p2.snd(Yes(Me.Has(Mm.Buffer.settle(d), i)), {U32{Mm.Buffer.word(Mm.Buffer.settle(d), i)} == x : U32}, p))))))(Al.own.at(bs, b, a, o))((%Al.settle.at(bs, b) : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, i)) == Some{x} : Maybe<&2, U32>}; (%Equal.sym(Mm.Buffers, Mm.Buffers.settle(bs), m, s) : {Me.Read(_, b, i) == Some{x} : Maybe<&2, U32>}; e)))

def writes(+a: U32, +bs: Mm.Buffers, +m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, h: Mem(a, bs, m), e: {Me.Write(m, b, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}) ->
  Writes(a, bs, b, i, x, m2):
  match h:
    case (o, s):
      By.maybe.of(Mm.Buffer, Mm.Buffers.at(bs, b), q => @o2: Al.Own.at(a, q) -> @h2: {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, Al.Settled(q), c => Me.Write.of(Mm.Buffers.settle(bs), b, i, x, c)) == Some{m2} : Maybe<&2, Mm.Buffers>} -> Writes(a, bs, b, i, x, m2), e2 => o2 => h2 => T.none.some(Writes(a, bs, b, i, x, m2), Mm.Buffers, m2, h2), +d => e2 => o2 => h2 => (+p = pick.is(Mm.Buffers, Me.Has(Mm.Buffer.settle(d), i), Mm.Buffers.with(Mm.Buffers.settle(bs), b, Mm.Buffer.with_word(Mm.Buffer.settle(d), i, Me.Word.of(x))), m2, h2); (d, (there(a, bs, b, i, d, e2, o2, K.p2.fst(Yes(Me.Has(Mm.Buffer.settle(d), i)), {Mm.Buffers.with(Mm.Buffers.settle(bs), b, Mm.Buffer.with_word(Mm.Buffer.settle(d), i, Me.Word.of(x))) == m2 : Mm.Buffers}, p)), K.p2.snd(Yes(Me.Has(Mm.Buffer.settle(d), i)), {Mm.Buffers.with(Mm.Buffers.settle(bs), b, Mm.Buffer.with_word(Mm.Buffer.settle(d), i, Me.Word.of(x))) == m2 : Mm.Buffers}, p)))))(Al.own.at(bs, b, a, o))((%Al.settle.at(bs, b) : {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, _, c => Me.Write.of(Mm.Buffers.settle(bs), b, i, x, c)) == Some{m2} : Maybe<&2, Mm.Buffers>}; (%Equal.sym(Mm.Buffers, Mm.Buffers.settle(bs), m, s) : {Me.Write(_, b, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}; e)))

# the marks of a read, and of a write
def mem.read(+a: U32, +n: Nat, +k: Mm.Clock, +bs: Mm.Buffers, +m: Mm.Buffers, +b: U32, +i: U32, +d: Mm.Buffer, h: Mem(a, bs, m), t: There(a, bs, b, i, d)) ->
  Mem(a, Mm.Buffers.with(bs, b, Al.Buffer.read_by(d, i, Mm.Self{a, n, k})), m):
  match h t:
    case Tuple{o, s} Tuple{(e, g), _}:
      (Al.own.with(bs, b, Al.Buffer.read_by(d, i, Mm.Self{a, n, k}), a, o, Al.load.own(d, i, a, n, k, g)),
        Equal.trans(Mm.Buffers, Mm.Buffers.settle(Mm.Buffers.with(bs, b, Al.Buffer.read_by(d, i, Mm.Self{a, n, k}))),
          Mm.Buffers.with(Mm.Buffers.settle(bs), b, Mm.Buffer.settle(Al.Buffer.read_by(d, i, Mm.Self{a, n, k}))), m,
          Al.settle.with(bs, b, Al.Buffer.read_by(d, i, Mm.Self{a, n, k})),
          (%Equal.sym(Mm.Buffer, Mm.Buffer.settle(Al.Buffer.read_by(d, i, Mm.Self{a, n, k})), Mm.Buffer.settle(d), Al.settle.load(d, i, Mm.Self{a, n, k})) :
            {Mm.Buffers.with(Mm.Buffers.settle(bs), b, _) == m : Mm.Buffers};
            Equal.trans(Mm.Buffers, Mm.Buffers.with(Mm.Buffers.settle(bs), b, Mm.Buffer.settle(d)), Mm.Buffers.settle(bs), m,
              Al.with.same(Mm.Buffers.settle(bs), b, Mm.Buffer.settle(d), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.settle(bs), b), Al.Settled(Mm.Buffers.at(bs, b)),
                Some{Mm.Buffer.settle(d)}, Al.settle.at(bs, b), Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, Mm.Buffer>, z => Al.Settled(z), Mm.Buffers.at(bs, b), Some{d}, e))), s))))

def mem.write(+a: U32, +n: Nat, +k: Mm.Clock, +bs: Mm.Buffers, -m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +d: Mm.Buffer, +m2: Mm.Buffers, h: Mem(a, bs, m), t: There(a, bs, b, i, d),
  g: {Mm.Buffers.with(Mm.Buffers.settle(bs), b, Mm.Buffer.with_word(Mm.Buffer.settle(d), i, Me.Word.of(x))) == m2 : Mm.Buffers}) ->
  Mem(a, Mm.Buffers.with(bs, b, Al.Buffer.written_by(d, i, Me.Word.of(x), Mm.Self{a, n, k})), m2):
  match h t:
    case Tuple{o, _} Tuple{(_, u), _}:
      (Al.own.with(bs, b, Al.Buffer.written_by(d, i, Me.Word.of(x), Mm.Self{a, n, k}), a, o, Al.store.own(d, i, Me.Word.of(x), a, n, k, u)),
        Equal.trans(Mm.Buffers, Mm.Buffers.settle(Mm.Buffers.with(bs, b, Al.Buffer.written_by(d, i, Me.Word.of(x), Mm.Self{a, n, k}))),
          Mm.Buffers.with(Mm.Buffers.settle(bs), b, Mm.Buffer.settle(Al.Buffer.written_by(d, i, Me.Word.of(x), Mm.Self{a, n, k}))), m2,
          Al.settle.with(bs, b, Al.Buffer.written_by(d, i, Me.Word.of(x), Mm.Self{a, n, k})),
          (%Equal.sym(Mm.Buffer, Mm.Buffer.settle(Al.Buffer.written_by(d, i, Me.Word.of(x), Mm.Self{a, n, k})), Mm.Buffer.with_word(Mm.Buffer.settle(d), i, Me.Word.of(x)),
            Al.settle.store(d, i, Me.Word.of(x), Mm.Self{a, n, k})) : {Mm.Buffers.with(Mm.Buffers.settle(bs), b, _) == m2 : Mm.Buffers}; g)))

def there.at(-a: U32, -bs: Mm.Buffers, -b: U32, -i: U32, -d: Mm.Buffer, t: There(a, bs, b, i, d)) -> {Mm.Buffers.at(bs, b) == Some{d} : Maybe<&2, Mm.Buffer>}:
  match t:
    case ((e, _), _):
      e

def there.own(-a: U32, -bs: Mm.Buffers, -b: U32, -i: U32, -d: Mm.Buffer, t: There(a, bs, b, i, d)) -> Yes(Al.Buffer.own(a, d)):
  match t:
    case ((_, o), _):
      o

def there.size(-a: U32, -bs: Mm.Buffers, -b: U32, -i: U32, -d: Mm.Buffer, t: There(a, bs, b, i, d)) -> Yes(U32.is_lt(i, Mm.Buffer.size(d))):
  match t:
    case (_, (s, _)):
      s

def there.low(-a: U32, -bs: Mm.Buffers, -b: U32, -i: U32, -d: Mm.Buffer, t: There(a, bs, b, i, d)) -> Yes(U32.is_lt(i, 1073741824)):
  match t:
    case (_, (_, l)):
      l
