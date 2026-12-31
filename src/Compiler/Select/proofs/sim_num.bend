# selection: numbers
# ==================
#
# A relation or an operation on numbers gives in the low language what it gives in Flow,
# as long as a word holds the result.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/view.bend as Vf
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_num.bend as M
import ../../Runtime/proofs/gc_fits.bend as Fit
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_val.bend as Sv
import ../../../Shared/f32.bend as F32
import ../../../Shared/proofs/nums.bend as Nu

# The second operand
# ------------------

# the second operand y is there when the relation or the operation looks at two numbers
def Second(two: Bool, +y: Nt.Number, +z: Maybe<&2, Nt.Number>) -> Data:
  match two:
    case True{}: {z == Some{y} : Maybe<&2, Nt.Number>}
    case False{}: Unit

# Relations
# ---------

def word.bit(same: Bool, -a: Nat, -b: Nat) -> {Nt.Rel.word(same, Nt.Rel.bit{}, a, b) == None{} : Maybe<&2, Bool>}:
  match same:
    case True{}: {==}
    case False{}: {==}

def rel.bit.hit(+i: Nat, +c: Bool, +q: Word(i), y: Nt.Number) -> {Nt.Rel.run(Nt.Rel.bit{}, Nt.Number.word{1n+i, WCon{c, q}}, y) == Some{c} : Maybe<&2, Bool>}:
  match y:
    case Nt.Number.nat{_}: {==}
    case Nt.Number.u32{_}: {==}
    case Nt.Number.word{_, _}: {==}

def rel.bit.none(+x: Nt.Number, y: Nt.Number, +z: Nt.Number, +b: Bool,
  hn: @+n: Nat -> {Nt.Rel.run(Nt.Rel.bit{}, x, Nt.Number.nat{n}) == None{} : Maybe<&2, Bool>},
  hu: @+q: Word(Nu.n32()) -> {Nt.Rel.run(Nt.Rel.bit{}, x, Nt.Number.u32{U32{q}}) == None{} : Maybe<&2, Bool>},
  hw: @+j: Nat -> @+w: Word(j) -> {Nt.Rel.run(Nt.Rel.bit{}, x, Nt.Number.word{j, w}) == None{} : Maybe<&2, Bool>},
  e: {Nt.Rel.run(Nt.Rel.bit{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Nt.Rel.run(Nt.Rel.bit{}, x, z) == Some{b} : Maybe<&2, Bool>}:
  match y:
    case Nt.Number.nat{+n}: K.none.some(Bool, {Nt.Rel.run(Nt.Rel.bit{}, x, z) == Some{b} : Maybe<&2, Bool>}, b, (%hn(n) : {_ == Some{b} : Maybe<&2, Bool>}; e))
    case Nt.Number.u32{U32{+q}}: K.none.some(Bool, {Nt.Rel.run(Nt.Rel.bit{}, x, z) == Some{b} : Maybe<&2, Bool>}, b, (%hu(q) : {_ == Some{b} : Maybe<&2, Bool>}; e))
    case Nt.Number.word{+j, +w}: K.none.some(Bool, {Nt.Rel.run(Nt.Rel.bit{}, x, z) == Some{b} : Maybe<&2, Bool>}, b, (%hw(j, w) : {_ == Some{b} : Maybe<&2, Bool>}; e))

# a relation that looks at one number gives the same for any second one
def rel.bit(x: Nt.Number, y: Nt.Number, z: Nt.Number, +b: Bool, e: {Nt.Rel.run(Nt.Rel.bit{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Nt.Rel.run(Nt.Rel.bit{}, x, z) == Some{b} : Maybe<&2, Bool>}:
  match x:
    case Nt.Number.nat{0n}: rel.bit.none(Nt.Number.nat{0n}, y, z, b, +_ => {==}, +_ => {==}, +_ => +_ => {==}, e)
    case Nt.Number.nat{1n+(+i)}: rel.bit.none(Nt.Number.nat{1n+i}, y, z, b, +_ => {==}, +_ => {==}, +_ => +_ => {==}, e)
    case Nt.Number.u32{U32{+q}}: rel.bit.none(Nt.Number.u32{U32{q}}, y, z, b, +_ => {==}, +_ => {==}, +_ => +_ => {==}, e)
    case Nt.Number.word{0n, +q}: rel.bit.none(Nt.Number.word{0n, q}, y, z, b, +_ => {==}, +_ => {==}, +j => +w => word.bit(Nat.is_eq(0n, j), Word.to_nat(0n, q), Word.to_nat(j, w)), e)
    case Nt.Number.word{1n+(+i), WCon{+c, +q}}:
      Equal.trans(Maybe<&2, Bool>, Nt.Rel.run(Nt.Rel.bit{}, Nt.Number.word{1n+i, WCon{c, q}}, z), Some{c}, Some{b},
        rel.bit.hit(i, c, q, z),
        Equal.trans(Maybe<&2, Bool>, Some{c}, Nt.Rel.run(Nt.Rel.bit{}, Nt.Number.word{1n+i, WCon{c, q}}, y), Some{b},
          Equal.sym(Maybe<&2, Bool>, Nt.Rel.run(Nt.Rel.bit{}, Nt.Number.word{1n+i, WCon{c, q}}, y), Some{c}, rel.bit.hit(i, c, q, y)), e))

def rel.maybe(r: Nt.Rel, +x: Nt.Number, +y: Nt.Number, +z: Maybe<&2, Nt.Number>, +b: Bool, second: Second(Nt.Rel.is_two(r), y, z), e: {Nt.Rel.run(r, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.Rel.maybe(r, Some{x}, z) == Some{b} : Maybe<&2, Bool>}:
  match r:
    case Nt.Rel.eq{}:
      %Equal.sym(Maybe<&2, Nt.Number>, z, Some{y}, second) : {Nt.Rel.maybe(Nt.Rel.eq{}, Some{x}, _) == Some{b} : Maybe<&2, Bool>}
      e
    case Nt.Rel.lt{}:
      %Equal.sym(Maybe<&2, Nt.Number>, z, Some{y}, second) : {Nt.Rel.maybe(Nt.Rel.lt{}, Some{x}, _) == Some{b} : Maybe<&2, Bool>}
      e
    case Nt.Rel.bit{}:
      rel.bit(x, y, x, b, e)

# whether the value v can be the second operand
def Second.ok(two: Bool, v: Fl.Val) -> Bool:
  match two:
    case True{}: Maybe.is_some(&2, Nt.Number, Fl.Val.number(v))
    case False{}: True{}

def second.some(m: Maybe<&2, Nt.Number>, -z: Maybe<&2, Nt.Number>, h: Ss.T(Maybe.is_some(&2, Nt.Number, m)), e: {z == m : Maybe<&2, Nt.Number>}) -> {z == Some{Fl.Number.or(m)} : Maybe<&2, Nt.Number>}:
  match m:
    case Some{+x}: e
    case None{}: K.ff({z == Some{Fl.Number.or(None{})} : Maybe<&2, Nt.Number>}, h)

def number.word.u32(x: U32, +a: Sv.Ad) -> {Nt.Wd.number(Sv.Val.word(Fl.Val.u32{x}, a)) == Fl.Val.number(Fl.Val.u32{x}) : Maybe<&2, Nt.Number>}:
  match x:
    case U32{_}: {==}

# the word of a number has this number
def number.word(v: Fl.Val, +a: Sv.Ad, h: Ss.T(Maybe.is_some(&2, Nt.Number, Fl.Val.number(v)))) -> {Nt.Wd.number(Sv.Val.word(v, a)) == Fl.Val.number(v) : Maybe<&2, Nt.Number>}:
  Vf.val.at.f(6n, Bool, v,
    u => Maybe.is_some(&2, Nt.Number, Fl.Val.number(u)),
    Vf.val.mask_f(6n, Bool, u => Maybe.is_some(&2, Nt.Number, Fl.Val.number(u)), _ => False{}),
    u => b => @+hb: {b == True{} : Bool} -> {Nt.Wd.number(Sv.Val.word(u, a)) == Fl.Val.number(u) : Maybe<&2, Nt.Number>},
    +u => +hb => Vf.val.at2(5n, 7n, u, Vf.val.mask_f(6n, Bool, x => Maybe.is_some(&2, Nt.Number, Fl.Val.number(x)), _ => False{}),
      x => {Nt.Wd.number(Sv.Val.word(x, a)) == Fl.Val.number(x) : Maybe<&2, Nt.Number>}, hb, {==},
      +_ => +_ => {==},
      +_ => +_ => +_ => {==}),
    {==}, +x0 => +_ => number.word.u32(x0, a))(h)

def second.word(two: Bool, +v: Fl.Val, +a: Sv.Ad, h: Ss.T(Second.ok(two, v))) -> Second(two, Fl.Number.or(Fl.Val.number(v)), Nt.Wd.number(Sv.Val.word(v, a))):
  match two:
    case True{}:
      +g = h
      second.some(Fl.Val.number(v), Nt.Wd.number(Sv.Val.word(v, a)), g, number.word(v, a, g))
    case False{}: Unit{}

def test.rel.u32(+r: Nt.Rel, +w: Fl.Val, +a: Sv.Ad, +c: Sv.Ad, +b: Bool, second: Ss.T(Second.ok(Nt.Rel.is_two(r), w)), x: U32,
  e: {Fl.Rel.run(r, Fl.Val.u32{x}, w) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.Test.run(Nt.Test.rel{r}, Sv.Val.word(Fl.Val.u32{x}, a), Sv.Val.word(w, c)) == Some{b} : Maybe<&2, Bool>}:
  match x e:
    case U32{+q} e0:
      rel.maybe(r, Nt.Number.u32{U32{q}}, Fl.Number.or(Fl.Val.number(w)), Nt.Wd.number(Sv.Val.word(w, c)), b, second.word(Nt.Rel.is_two(r), w, c, second), e0)

# the test of the words of two values says what the relation says of the values
def test.rel(v: Fl.Val, +r: Nt.Rel, +w: Fl.Val, +a: Sv.Ad, +c: Sv.Ad, +b: Bool, second: Ss.T(Second.ok(Nt.Rel.is_two(r), w)), e: {Fl.Rel.run(r, v, w) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.Test.run(Nt.Test.rel{r}, Sv.Val.word(v, a), Sv.Val.word(w, c)) == Some{b} : Maybe<&2, Bool>}:
  Vf.val.at.f(6n, Maybe<&2, Bool>, v,
    u => Fl.Rel.run(r, u, w),
    Vf.val.mask_f(6n, Maybe<&2, Bool>, u => Fl.Rel.run(r, u, w), _ => None{}),
    u => m => Ss.T(Second.ok(Nt.Rel.is_two(r), w)) -> {m == Some{b} : Maybe<&2, Bool>} -> {Nt.Test.run(Nt.Test.rel{r}, Sv.Val.word(u, a), Sv.Val.word(w, c)) == Some{b} : Maybe<&2, Bool>},
    +u => s1 => e1 => Vf.val.at.f2(5n, 7n, Maybe<&2, Bool>, u,
      Vf.val.mask_f(6n, Maybe<&2, Bool>, x => Fl.Rel.run(r, x, w), _ => None{}), _ => None{},
      x => m => Ss.T(Second.ok(Nt.Rel.is_two(r), w)) -> {m == Some{b} : Maybe<&2, Bool>} -> {Nt.Test.run(Nt.Test.rel{r}, Sv.Val.word(x, a), Sv.Val.word(w, c)) == Some{b} : Maybe<&2, Bool>},
      +x => _ => en => K.none.some(Bool, {Nt.Test.run(Nt.Test.rel{r}, Sv.Val.word(x, a), Sv.Val.word(w, c)) == Some{b} : Maybe<&2, Bool>}, b, en),
      {==},
      +n1 => s0 => e0 => rel.maybe(r, Nt.Number.nat{n1}, Fl.Number.or(Fl.Val.number(w)), Nt.Wd.number(Sv.Val.word(w, c)), b, second.word(Nt.Rel.is_two(r), w, c, s0), e0),
      +n1 => +w1 => s0 => e0 => rel.maybe(r, Nt.Number.word{n1, w1}, Fl.Number.or(Fl.Val.number(w)), Nt.Wd.number(Sv.Val.word(w, c)), b, second.word(Nt.Rel.is_two(r), w, c, s0), e0))(s1, e1),
    {==},
    +x0 => s0 => e0 => test.rel.u32(r, w, a, c, b, s0, x0, e0))(second, e)

# Operations
# ----------

# the same for an operation on one number

def one.flo(two: Bool, -o: F32.Flo, x: Maybe<&2, Word(Nu.n32())>, -y: Maybe<&2, Word(Nu.n32())>, -z: Maybe<&2, Word(Nu.n32())>, +u: Nt.Number, h: {two == False{} : Bool}, e: {Nt.Flo.number(two, o, x, y) == Some{u} : Maybe<&2, Nt.Number>}) -> {Nt.Flo.number(two, o, x, z) == Some{u} : Maybe<&2, Nt.Number>}:
  match two x:
    case True{} +x0: K.ft({Nt.Flo.number(True{}, o, x0, z) == Some{u} : Maybe<&2, Nt.Number>}, h)
    case False{} Some{_}: e
    case False{} None{}: K.none.some(Nt.Number, {None{} == Some{u} : Maybe<&2, Nt.Number>}, u, e)

def one.prim.at(p: Nt.Prim, +x: Nt.Number, -y: Nt.Number, -z: Nt.Number, +u: Nt.Number,
  one: {Nt.Prim.is_two(p) == False{} : Bool},
  e: {Nt.Prim.run(p, x, y) == Some{u} : Maybe<&2, Nt.Number>},
  eq: {Nv.prim.sees(Maybe<&2, Nt.Number>, Nv.prim.mask_f(Nu.n29(), Maybe<&2, Nt.Number>, q => Bool.pick(Maybe<&2, Nt.Number>, Nt.Prim.is_two(q), None{}, Nt.Prim.run(q, x, y)), q => Bool.pick(Maybe<&2, Nt.Number>, Nt.Prim.is_two(q), None{}, Nt.Prim.run(q, x, z)))) == Nv.prim.sees(Maybe<&2, Nt.Number>, Nv.prim.def_f(Maybe<&2, Nt.Number>, q => Bool.pick(Maybe<&2, Nt.Number>, Nt.Prim.is_two(q), None{}, Nt.Prim.run(q, x, z)))) : Nt.Prim -> Maybe<&2, Nt.Number> -> Type}) ->
  {Nt.Prim.run(p, x, z) == Some{u} : Maybe<&2, Nt.Number>}:
  Nv.prim.at.f(Nu.n29(), Maybe<&2, Nt.Number>, p,
    q => Bool.pick(Maybe<&2, Nt.Number>, Nt.Prim.is_two(q), None{}, Nt.Prim.run(q, x, y)),
    q => Bool.pick(Maybe<&2, Nt.Number>, Nt.Prim.is_two(q), None{}, Nt.Prim.run(q, x, z)),
    q => r => {Nt.Prim.is_two(q) == False{} : Bool} -> {r == Bool.pick(Maybe<&2, Nt.Number>, Nt.Prim.is_two(q), None{}, Nt.Prim.run(q, x, y)) : Maybe<&2, Nt.Number>} -> {Nt.Prim.run(q, x, y) == Some{u} : Maybe<&2, Nt.Number>} -> {Nt.Prim.run(q, x, z) == Some{u} : Maybe<&2, Nt.Number>},
    +q => h1 => er => e0 =>
      Equal.trans(Maybe<&2, Nt.Number>, Nt.Prim.run(q, x, z), Nt.Prim.run(q, x, y), Some{u},
        (%h1 : {Bool.pick(Maybe<&2, Nt.Number>, _, None{}, Nt.Prim.run(q, x, z)) == Bool.pick(Maybe<&2, Nt.Number>, _, None{}, Nt.Prim.run(q, x, y)) : Maybe<&2, Nt.Number>}; er), e0),
    eq,
    +o => h1 => _ => e0 => one.flo(F32.Flo.is_two(o), o, Nt.Number.float(x), Nt.Number.float(y), Nt.Number.float(z), u, h1, e0))(one, {==}, e)

def one.prim(p: Nt.Prim, x: Nt.Number, -y: Nt.Number, -z: Nt.Number, +u: Nt.Number, one: {Nt.Prim.is_two(p) == False{} : Bool}, e: {Nt.Prim.run(p, x, y) == Some{u} : Maybe<&2, Nt.Number>}) -> {Nt.Prim.run(p, x, z) == Some{u} : Maybe<&2, Nt.Number>}:
  match x:
    case Nt.Number.nat{0n}: one.prim.at(p, Nt.Number.nat{0n}, y, z, u, one, e, {==})
    case Nt.Number.nat{1n+(+i)}: one.prim.at(p, Nt.Number.nat{1n+i}, y, z, u, one, e, {==})
    case Nt.Number.u32{U32{+q}}: one.prim.at(p, Nt.Number.u32{U32{q}}, y, z, u, one, e, {==})
    case Nt.Number.word{0n, +q}: one.prim.at(p, Nt.Number.word{0n, q}, y, z, u, one, e, {==})
    case Nt.Number.word{1n+(+i), WCon{+c, +q}}: one.prim.at(p, Nt.Number.word{1n+i, WCon{c, q}}, y, z, u, one, e, {==})

def map.some(-m: Maybe<&2, Nt.Number>, -u: Nt.Number, e: {m == Some{u} : Maybe<&2, Nt.Number>}) -> {Maybe.map(&2, Nt.Number, Nt.Wd, r => Nt.Number.wd(r), m) == Some{Nt.Number.wd(u)} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Number>, m, Some{u}, e) : {Maybe.map(&2, Nt.Number, Nt.Wd, r => Nt.Number.wd(r), _) == Some{Nt.Number.wd(u)} : Maybe<&2, Nt.Wd>}
  {==}

def prim.if(two: Bool, +p: Nt.Prim, +x: Nt.Number, +y: Nt.Number, +z: Maybe<&2, Nt.Number>, +u: Nt.Number, t: {Nt.Prim.is_two(p) == two : Bool}, second: Second(two, y, z), e: {Nt.Prim.run(p, x, y) == Some{u} : Maybe<&2, Nt.Number>}) ->
  {Maybe.bind(&2, Nt.Number, Nt.Wd, Nt.Number.second(two, x, z), b => Maybe.map(&2, Nt.Number, Nt.Wd, r => Nt.Number.wd(r), Nt.Prim.run(p, x, b))) == Some{Nt.Number.wd(u)} : Maybe<&2, Nt.Wd>}:
  match two:
    case True{}:
      %Equal.sym(Maybe<&2, Nt.Number>, z, Some{y}, second) : {Maybe.bind(&2, Nt.Number, Nt.Wd, _, b => Maybe.map(&2, Nt.Number, Nt.Wd, r => Nt.Number.wd(r), Nt.Prim.run(p, x, b))) == Some{Nt.Number.wd(u)} : Maybe<&2, Nt.Wd>}
      map.some(Nt.Prim.run(p, x, y), u, e)
    case False{}:
      map.some(Nt.Prim.run(p, x, x), u, one.prim(p, x, y, x, u, t, e))

# the operation p on numbers that words hold
def prim.maybe(+p: Nt.Prim, +x: Nt.Number, +y: Nt.Number, +z: Maybe<&2, Nt.Number>, +u: Nt.Number, second: Second(Nt.Prim.is_two(p), y, z), e: {Nt.Prim.run(p, x, y) == Some{u} : Maybe<&2, Nt.Number>}) ->
  {Nt.Prim.maybe(p, Some{x}, z) == Some{Nt.Number.wd(u)} : Maybe<&2, Nt.Wd>}:
  prim.if(Nt.Prim.is_two(p), p, x, y, z, u, {==}, second, e)
