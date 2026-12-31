# Calls: the result of an operation
# =================================
#
# Dr.Does.named gives a name for the value that the operation gives (call_num.bend,
# Does.val): a constant, or a node that says how to make it.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as Li
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_kit.bend as Tk
import ./tab_names.bend as Tn
import ./act_spec.bend as A
import ./code_kit.bend as Ki
import ./val_num.bend as Vn
import ./val_den.bend as Vd
import ./val_words.bend as Vw
import ./name_pair.bend as Np
import ./call_num.bend as Nu
import ./call_words.bend as Wo
import ./trie_kit.bend as Tk2
import ../../../Shared/f32.bend as F32
import ../../../Shared/proofs/nums.bend as Nms

# Kinds
# -----

# the number that m gives, if any, is of the kind t
def Gives(m: Maybe<&2, Nt.Number>, t: Nt.Num) -> Bool:
  match m:
    case Some{z}:
      Nt.Num.is_eq(Nt.Num.of(z), t)
    case None{}:
      True{}

def kind.if(b: Bool, -z: Nt.Number, -t: Nt.Num, h: R.True(Nt.Num.is_eq(Nt.Num.of(z), t))) -> R.True(Gives(Nt.Number.if(b, z), t)):
  match b:
    case True{}:
      h
    case False{}:
      {==}

def tail.kind(+m: Nat, +n: Nat, e: {Nat.is_eq(m, n) == True{} : Bool}) -> R.True(Nat.is_eq(n, m)):
  %Vn.eq.nat(m, n, e) : R.True(Nat.is_eq(_, m))
  Vn.nat.same(m)

def tail.if(b: Bool, +m: Nat, +n: Nat, +w: Word(n), e: {Nat.is_eq(m, n) == b : Bool}) -> R.True(Gives(Nt.Number.if(b, Nt.Number.word{n, w}), Nt.Num.word{m})):
  match b:
    case True{}:
      tail.kind(m, n, e)
    case False{}:
      {==}

def tail.of(+m: Nat, n: Nat, w: Word(n), -y: Nt.Number) -> R.True(Gives(Nt.Prim.run(Nt.Prim.word_tail{m}, Nt.Number.word{n, w}, y), Nt.Num.word{m})):
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n++p:
      match w:
        case WCon{_, +t}:
          tail.if(Nat.is_eq(m, p), m, p, t, {==})

def pred.of(n: Nat, -y: Nt.Number) -> R.True(Gives(Nt.Prim.run(Nt.Prim.nat_pred{}, Nt.Number.nat{n}, y), Nt.Num.nat{})):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def flo.kind(two: Bool, -o: F32.Flo, x: Maybe<&2, Word(Nms.n32())>, y: Maybe<&2, Word(Nms.n32())>) -> R.True(Gives(Nt.Flo.number(two, o, x, y), Nt.Num.word{Nms.n32()})):
  match two x y:
    case True{} Some{_} Some{_}:
      {==}
    case True{} Some{_} None{}:
      {==}
    case True{} None{} Some{_}:
      {==}
    case True{} None{} None{}:
      {==}
    case False{} Some{_} _:
      {==}
    case False{} None{} _:
      {==}

def ok.xy(x: Nt.Number, y: Nt.Number, -f: Nt.Number -> Nt.Number -> Bool,
  nn: @a: Nat -> @b: Nat -> R.True(f(Nt.Number.nat{a}, Nt.Number.nat{b})),
  nu: @a: Nat -> @b: Word(Nms.n32()) -> R.True(f(Nt.Number.nat{a}, Nt.Number.u32{U32{b}})),
  nw: @a: Nat -> @m: Nat -> @v: Word(m) -> R.True(f(Nt.Number.nat{a}, Nt.Number.word{m, v})),
  un: @a: Word(Nms.n32()) -> @b: Nat -> R.True(f(Nt.Number.u32{U32{a}}, Nt.Number.nat{b})),
  uu: @a: Word(Nms.n32()) -> @b: Word(Nms.n32()) -> R.True(f(Nt.Number.u32{U32{a}}, Nt.Number.u32{U32{b}})),
  uw: @a: Word(Nms.n32()) -> @m: Nat -> @v: Word(m) -> R.True(f(Nt.Number.u32{U32{a}}, Nt.Number.word{m, v})),
  wn: @n: Nat -> @w: Word(n) -> @b: Nat -> R.True(f(Nt.Number.word{n, w}, Nt.Number.nat{b})),
  wu: @n: Nat -> @w: Word(n) -> @b: Word(Nms.n32()) -> R.True(f(Nt.Number.word{n, w}, Nt.Number.u32{U32{b}})),
  ww: @n: Nat -> @w: Word(n) -> @m: Nat -> @v: Word(m) -> R.True(f(Nt.Number.word{n, w}, Nt.Number.word{m, v}))) -> R.True(f(x, y)):
  match x y:
    case Nt.Number.nat{a} Nt.Number.nat{b}: nn(a, b)
    case Nt.Number.nat{a} Nt.Number.u32{U32{b}}: nu(a, b)
    case Nt.Number.nat{a} Nt.Number.word{m, v}: nw(a, m, v)
    case Nt.Number.u32{U32{a}} Nt.Number.nat{b}: un(a, b)
    case Nt.Number.u32{U32{a}} Nt.Number.u32{U32{b}}: uu(a, b)
    case Nt.Number.u32{U32{a}} Nt.Number.word{m, v}: uw(a, m, v)
    case Nt.Number.word{n, w} Nt.Number.nat{b}: wn(n, w, b)
    case Nt.Number.word{n, w} Nt.Number.u32{U32{b}}: wu(n, w, b)
    case Nt.Number.word{n, w} Nt.Number.word{m, v}: ww(n, w, m, v)

# an operation gives a number of its kind
def prim.kind(p: Nt.Prim, x: Nt.Number, y: Nt.Number) -> R.True(Gives(Nt.Prim.run(p, x, y), Nt.Prim.num(p))):
  match p:
    case Nt.Prim.f32{+o}:
      flo.kind(F32.Flo.is_two(o), o, Nt.Number.float(x), Nt.Number.float(y))
    case Nt.Prim.nat_add{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.nat_add{}, a, b), Nt.Num.nat{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.nat_sub{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.nat_sub{}, a, b), Nt.Num.nat{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.nat_div{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.nat_div{}, a, b), Nt.Num.nat{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.nat_mod{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.nat_mod{}, a, b), Nt.Num.nat{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.nat_mul{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.nat_mul{}, a, b), Nt.Num.nat{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.nat_double{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.nat_double{}, a, b), Nt.Num.nat{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.nat_pred{}:
      match x:
        case Nt.Number.nat{+n}: pred.of(n, y)
        case Nt.Number.u32{_}: {==}
        case Nt.Number.word{_, _}: {==}
    case Nt.Prim.u32_add{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.u32_add{}, a, b), Nt.Num.u32{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.u32_sub{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.u32_sub{}, a, b), Nt.Num.u32{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.u32_mul{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.u32_mul{}, a, b), Nt.Num.u32{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.u32_div{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.u32_div{}, a, b), Nt.Num.u32{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.u32_mod{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.u32_mod{}, a, b), Nt.Num.u32{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.u32_and{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.u32_and{}, a, b), Nt.Num.u32{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.u32_or{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.u32_or{}, a, b), Nt.Num.u32{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.u32_xor{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.u32_xor{}, a, b), Nt.Num.u32{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.u32_not{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.u32_not{}, a, b), Nt.Num.u32{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.u32_inc{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.u32_inc{}, a, b), Nt.Num.u32{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.u32_shl{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.u32_shl{}, a, b), Nt.Num.u32{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.u32_shr{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.u32_shr{}, a, b), Nt.Num.u32{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.u32_shln{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.u32_shln{}, a, b), Nt.Num.u32{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.u32_shrn{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.u32_shrn{}, a, b), Nt.Num.u32{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.u32_to_nat{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.u32_to_nat{}, a, b), Nt.Num.nat{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.u32_count{+c0}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.u32_count{c0}, a, b), Nt.Num.nat{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.u32_from_nat{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.u32_from_nat{}, a, b), Nt.Num.u32{}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.u32_fit{+m}:
      match x:
        case Nt.Number.nat{_}: {==}
        case Nt.Number.u32{U32{+w}}: kind.if(Nat.is_le(m, Nms.n32()), Nt.Number.word{m, Sd.Word.resize(Nms.n32(), m, w)}, Nt.Num.word{m}, Vn.nat.same(m))
        case Nt.Number.word{_, _}: {==}
    case Nt.Prim.word_u32{+m}:
      match x:
        case Nt.Number.nat{_}: {==}
        case Nt.Number.u32{_}: {==}
        case Nt.Number.word{+n, +w}: kind.if(Nat.is_eq(m, n), Nt.Number.u32{U32{Sd.Word.resize(n, Nms.n32(), w)}}, Nt.Num.u32{}, {==})
    case Nt.Prim.word_nat{+m}:
      match x:
        case Nt.Number.nat{_}: {==}
        case Nt.Number.u32{_}: {==}
        case Nt.Number.word{+n, +w}: kind.if(Nat.is_eq(m, n), Nt.Number.nat{Word.to_nat(n, w)}, Nt.Num.nat{}, {==})
    case Nt.Prim.u32_word{}:
      ok.xy(x, y, a => b => Gives(Nt.Prim.run(Nt.Prim.u32_word{}, a, b), Nt.Num.word{Nms.n32()}),
        _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==})
    case Nt.Prim.word_tail{+m}:
      match x:
        case Nt.Number.nat{_}: {==}
        case Nt.Number.u32{_}: {==}
        case Nt.Number.word{+n, +w}: tail.of(m, n, w, y)

# two numbers that lt compares are of one kind
def lt.word(b: Bool, +n: Nat, +m: Nat, -i: Nat, -j: Nat, -c: Bool, e: {Nat.is_eq(n, m) == b : Bool}, h: {Nt.Rel.word(b, Nt.Rel.lt{}, i, j) == Some{c} : Maybe<&2, Bool>}) -> R.True(Nat.is_eq(m, n)):
  match b:
    case True{}:
      %Vn.eq.nat(n, m, e) : R.True(Nat.is_eq(_, n))
      Vn.nat.same(n)
    case False{}:
      Ki.none.some(Bool, R.True(Nat.is_eq(m, n)), c, h)

def lt.kind(a: Nt.Number, b: Nt.Number, -c: Bool, h: {Nt.Rel.run(Nt.Rel.lt{}, a, b) == Some{c} : Maybe<&2, Bool>}) -> Vn.Of(b, Nt.Num.of(a)):
  match a b:
    case Nt.Number.nat{_} Nt.Number.nat{_}:
      {==}
    case Nt.Number.u32{_} Nt.Number.u32{_}:
      {==}
    case Nt.Number.word{+n, +w} Nt.Number.word{+m, +v}:
      lt.word(Nat.is_eq(n, m), n, m, Word.to_nat(n, w), Word.to_nat(m, v), c, {==}, h)
    case Nt.Number.nat{+n} Nt.Number.u32{+m}:
      Ki.none.some(Bool, Vn.Of(Nt.Number.u32{m}, Nt.Num.of(Nt.Number.nat{n})), c, h)
    case Nt.Number.nat{+n} Nt.Number.word{+m, +v}:
      Ki.none.some(Bool, Vn.Of(Nt.Number.word{m, v}, Nt.Num.of(Nt.Number.nat{n})), c, h)
    case Nt.Number.u32{+n} Nt.Number.nat{+m}:
      Ki.none.some(Bool, Vn.Of(Nt.Number.nat{m}, Nt.Num.of(Nt.Number.u32{n})), c, h)
    case Nt.Number.u32{+n} Nt.Number.word{+m, +v}:
      Ki.none.some(Bool, Vn.Of(Nt.Number.word{m, v}, Nt.Num.of(Nt.Number.u32{n})), c, h)
    case Nt.Number.word{+n, +w} Nt.Number.nat{+m}:
      Ki.none.some(Bool, Vn.Of(Nt.Number.nat{m}, Nt.Num.of(Nt.Number.word{n, w})), c, h)
    case Nt.Number.word{+n, +w} Nt.Number.u32{+m}:
      Ki.none.some(Bool, Vn.Of(Nt.Number.u32{m}, Nt.Num.of(Nt.Number.word{n, w})), c, h)

# What the optimizer sees of a number
# -----------------------------------

# l is what it sees of the number a: a constant is stored as one
def Lit(l: Dr.Look, -a: Nt.Number) -> Data:
  match l:
    case Dr.Look.imm{v}:
      {v == Fl.Number.val(a) : Fl.Val}
    case _:
      Unit

# the symbol s stands for the number a
def Num(+t: Dr.Tab, +s: Dr.Sym, -x: R.Cx, -r: D.Rho(), -a: Nt.Number) -> Data:
  R.P2(R.Is(D.Sym.den(R.Cx.defs(x), r, s), D.K.num(a)), Lit(Dr.Tab.look(t, s), a))

def num.den(+t: Dr.Tab, +s: Dr.Sym, -x: R.Cx, -r: D.Rho(), -a: Nt.Number, n: Num(t, s, x, r, a)) -> R.Is(D.Sym.den(R.Cx.defs(x), r, s), D.K.num(a)):
  (d, _) = n
  d

def num.lit(+t: Dr.Tab, +s: Dr.Sym, -x: R.Cx, -r: D.Rho(), -a: Nt.Number, n: Num(t, s, x, r, a)) -> Lit(Dr.Tab.look(t, s), a):
  (_, l) = n
  l

# K held the value v
def Big(-v: Cd.Val, -x: R.Cx) -> Data:
  Sigma<&2, &2, Nat, w => R.P2(R.Ever(x, w), Ki.Le(Wo.one(v), w))>

def le.double(n: Nat) -> Ki.Le(n, Nat.double(n)):
  match n:
    case 0n:
      {==}
    case 1n++p:
      Ki.le.up(p, Nat.double(p), le.double(p))

# a number that K held is small enough
def few.ok(z: Nt.Number, -x: R.Cx, +i: Nat, h: Big(D.K.num(z), x)) -> R.Few(z, x, i):
  match z:
    case Nt.Number.nat{+n}:
      (+w, p) = h
      (e, l) = p
      +d = Nat.double(n)
      (w, (e, Li.lin([d, Nat.double(d), Wo.one(D.K.nat(n)), w, Nat.double(i)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, {==},
        (le.double(d), ((%Vw.nat.size(n) : Ki.Le(_, Wo.one(D.K.nat(n))); Ki.le.refl(Wo.one(D.K.nat(n)))), (l, {==}))))))
    case Nt.Number.u32{_}:
      Unit{}
    case Nt.Number.word{_, _}:
      Unit{}

def imm.num(-kd: List<&2, Cd.Def>, z: Nt.Number) -> R.Is(D.Imm.den(kd, Fl.Number.val(z)), D.K.num(z)):
  match z:
    case Nt.Number.nat{_}:
      {==}
    case Nt.Number.u32{_}:
      {==}
    case Nt.Number.word{_, _}:
      {==}

def num.ctor(z: Nt.Number) -> R.True(R.K.is_ctor(D.K.num(z))):
  match z:
    case Nt.Number.nat{0n}:
      {==}
    case Nt.Number.nat{1n+_}:
      {==}
    case Nt.Number.u32{U32{_}}:
      {==}
    case Nt.Number.word{+n, w}:
      match n:
        case 0n:
          match w:
            case WNil{}:
              {==}
        case 1n+_:
          match w:
            case WCon{_, _}:
              {==}

# Primitives
# ----------

# the constant m, if any, is the number z
def Folded(m: Maybe<&2, Fl.Val>, -z: Nt.Number) -> Data:
  match m:
    case Some{v}:
      {v == Fl.Number.val(z) : Fl.Val}
    case None{}:
      Unit

def small.if(b: Bool, -z: Nt.Number) -> Folded(Dr.Val.small.if(b, Fl.Number.val(z)), z):
  match b:
    case True{}:
      Unit{}
    case False{}:
      {==}

def small.ok(+z: Nt.Number) -> Folded(Dr.Val.small(Fl.Number.val(z), Fl.Val.number(Fl.Number.val(z))), z):
  %Equal.sym(Maybe<&2, Nt.Number>, Fl.Val.number(Fl.Number.val(z)), Some{z}, Vn.num.number(z)) : Folded(Dr.Val.small(Fl.Number.val(z), _), z)
  small.if(Nt.Wd.is_none(Nt.Number.wd(z)), z)

def prim.fold(l1: Dr.Look, l2: Dr.Look, +p: Nt.Prim, +a: Nt.Number, +b: Nt.Number, +z: Nt.Number, e: {Nt.Prim.run(p, a, b) == Some{z} : Maybe<&2, Nt.Number>}, h1: Lit(l1, a), h2: Lit(l2, b)) -> Folded(Dr.Prim.fold(p, l1, l2), z):
  match l1 l2:
    case Dr.Look.imm{+i} Dr.Look.imm{+j}:
      %Equal.sym(Fl.Val, i, Fl.Number.val(a), h1) : Folded(Dr.Prim.fold(p, Dr.Look.imm{_}, Dr.Look.imm{j}), z)
      %Equal.sym(Fl.Val, j, Fl.Number.val(b), h2) : Folded(Dr.Prim.fold(p, Dr.Look.imm{Fl.Number.val(a)}, Dr.Look.imm{_}), z)
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Prim.run(p, Fl.Number.val(a), Fl.Number.val(b)), Some{Fl.Number.val(z)}, Vn.prim.gives(p, a, b, z, e)) : Folded(Maybe.bind(&2, Fl.Val, Fl.Val, _, +v => Dr.Val.small(v, Fl.Val.number(v))), z)
      small.ok(z)
    case Dr.Look.imm{_} Dr.Look.nam{_, _}:
      Unit{}
    case Dr.Look.imm{_} Dr.Look.con{_, _}:
      Unit{}
    case Dr.Look.nam{_, _} _:
      Unit{}
    case Dr.Look.con{_, _} _:
      Unit{}

def gives.kind(-m: Maybe<&2, Nt.Number>, -t: Nt.Num, -z: Nt.Number, e: {m == Some{z} : Maybe<&2, Nt.Number>}, h: R.True(Gives(m, t))) -> Vn.Of(z, t):
  (%e : R.True(Gives(_, t)); h : R.True(Gives(Some{z}, t)))

def prim.few(m: Maybe<&2, Fl.Val>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +p: Nt.Prim, +s1: Dr.Sym, +s2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +z: Nt.Number,
  +d1: R.Is(D.Sym.den(R.Cx.defs(x), r, s1), D.K.num(a)), +d2: R.Is(D.Sym.den(R.Cx.defs(x), r, s2), D.K.num(b)), +e: {Nt.Prim.run(p, a, b) == Some{z} : Maybe<&2, Nt.Number>}, f: Folded(m, z), g: R.Few(z, x, D.Rho.length(r))) ->
  A.Makes(Dr.Prim.named.of(m, t, p, s1, s2), x, env, r, D.K.num(z)):
  match m:
    case Some{+v}:
      Np.same.makes(t, x, env, r, h, Dr.Sym.imm{v}, D.K.num(z), (%Equal.sym(Fl.Val, v, Fl.Number.val(z), f) : R.Is(D.Imm.den(R.Cx.defs(x), _), D.K.num(z)); imm.num(R.Cx.defs(x), z)))
    case None{}:
      +q = D.Rho.snoc(r, Some{D.K.num(z)})
      Np.node.makes(t, x, env, r, h, Dr.Node.prim{p, s1, s2}, Dr.Sort.num{Nt.Prim.num(p)}, D.K.num(z), Vd.num.clean(z), Unit{},
        (a, (b, (z, (T.sym.grow(R.Cx.defs(x), r, q, Np.grown.snoc(r, Some{D.K.num(z)}), s1, D.K.num(a), d1), (T.sym.grow(R.Cx.defs(x), r, q, Np.grown.snoc(r, Some{D.K.num(z)}), s2, D.K.num(b), d2), (e, {==})))))),
        (z, ({==}, (gives.kind(Nt.Prim.run(p, a, b), Nt.Prim.num(p), z, e, prim.kind(p, a, b)), (Unit{}, g)))))

def prim.ok(m: Maybe<&2, Fl.Val>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +p: Nt.Prim, +s1: Dr.Sym, +s2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +z: Nt.Number,
  +d1: R.Is(D.Sym.den(R.Cx.defs(x), r, s1), D.K.num(a)), +d2: R.Is(D.Sym.den(R.Cx.defs(x), r, s2), D.K.num(b)), +e: {Nt.Prim.run(p, a, b) == Some{z} : Maybe<&2, Nt.Number>}, f: Folded(m, z), g: Big(D.K.num(z), x)) ->
  A.Makes(Dr.Prim.named.of(m, t, p, s1, s2), x, env, r, D.K.num(z)):
  prim.few(m, t, x, env, r, h, p, s1, s2, a, b, z, d1, d2, e, f, few.ok(z, x, D.Rho.length(r), g))

# Tests of two numbers
# --------------------

# the test m, if it is known, says c
def Said(m: Maybe<&2, Bool>, -c: Bool) -> Data:
  match m:
    case Some{b}:
      {b == c : Bool}
    case None{}:
      Unit

def rel.fold(l1: Dr.Look, l2: Dr.Look, +q: Nt.Rel, +a: Nt.Number, +b: Nt.Number, +c: Bool, e: {Nt.Rel.run(q, a, b) == Some{c} : Maybe<&2, Bool>}, h1: Lit(l1, a), h2: Lit(l2, b)) -> Said(Dr.Rel.fold(q, l1, l2), c):
  match l1 l2:
    case Dr.Look.imm{+i} Dr.Look.imm{+j}:
      %Equal.sym(Fl.Val, i, Fl.Number.val(a), h1) : Said(Fl.Rel.run(q, _, j), c)
      %Equal.sym(Fl.Val, j, Fl.Number.val(b), h2) : Said(Fl.Rel.run(q, Fl.Number.val(a), _), c)
      %Equal.sym(Maybe<&2, Bool>, Fl.Rel.run(q, Fl.Number.val(a), Fl.Number.val(b)), Some{c}, Equal.trans(Maybe<&2, Bool>, Fl.Rel.run(q, Fl.Number.val(a), Fl.Number.val(b)), Nt.Rel.run(q, a, b), Some{c}, Vn.rel.run(q, a, b), e)) : Said(_, c)
      {==}
    case Dr.Look.imm{_} Dr.Look.nam{_, _}:
      Unit{}
    case Dr.Look.imm{_} Dr.Look.con{_, _}:
      Unit{}
    case Dr.Look.nam{_, _} _:
      Unit{}
    case Dr.Look.con{_, _} _:
      Unit{}

# u when c says so, else w
def choose(c: Bool, u: Cd.Val, w: Cd.Val) -> Cd.Val:
  match c:
    case True{}:
      u
    case False{}:
      w

def choose.den(c: Bool, +kd: List<&2, Cd.Def>, +r: D.Rho(), +su: Dr.Sym, +sw: Dr.Sym, +u: Cd.Val, +w: Cd.Val, du: R.Is(D.Sym.den(kd, r, su), u), dw: R.Is(D.Sym.den(kd, r, sw), w)) -> R.Is(D.Sym.den(kd, r, R.K.pick(c, su, sw)), choose(c, u, w)):
  match c:
    case True{}:
      du
    case False{}:
      dw

def choose.all(-P: Cd.Val -> Bool, c: Bool, -u: Cd.Val, -w: Cd.Val, hu: R.True(P(u)), hw: R.True(P(w))) -> R.True(P(choose(c, u, w))):
  match c:
    case True{}:
      hu
    case False{}:
      hw

# what the test m chooses
def pick.use(m: Maybe<&2, Bool>, +u: Cd.Val, +w: Cd.Val, -G: Cd.Val -> Type, -v: Cd.Val, e: {Nu.Pick.val(m, u, w) == Some{v} : Maybe<&2, Cd.Val>}, f: @+c: Bool -> @+q: {m == Some{c} : Maybe<&2, Bool>} -> G(choose(c, u, w))) -> G(v):
  match m:
    case Some{True{}}:
      (%Ki.some.inj(Cd.Val, u, v, e) : G(_); f(True{}, {==}))
    case Some{False{}}:
      (%Ki.some.inj(Cd.Val, w, v, e) : G(_); f(False{}, {==}))
    case None{}:
      Ki.none.some(Cd.Val, G(v), v, e)

# a name for the one of the values of su and sw that the numbers choose, which is v; j: the
# other one
def pick.ok(m: Maybe<&2, Bool>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +q: Nt.Rel, +s1: Dr.Sym, +s2: Dr.Sym, +su: Dr.Sym, +sw: Dr.Sym, +so: Dr.Sort, +a: Nt.Number, +b: Nt.Number, +c: Bool,
  +d1: R.Is(D.Sym.den(R.Cx.defs(x), r, s1), D.K.num(a)), +d2: R.Is(D.Sym.den(R.Cx.defs(x), r, s2), D.K.num(b)), +e: {Nt.Rel.run(q, a, b) == Some{c} : Maybe<&2, Bool>}, f: Said(m, c), +v: Cd.Val,
  +dv: R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(c, su, sw)), v), +ct: R.True(R.K.is_ctor(v)), +cl: R.True(Ks.Val.is_clean(v)), g: R.Sorted(so, None{}, x, D.Rho.length(r), env, v),
  +j: Cd.Val, dj: R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(Bool.not(c), su, sw)), j)) ->
  A.Makes(Dr.Pick.named.of(m, t, q, s1, s2, su, sw, so), x, env, r, v):
  match m:
    case Some{True{}}:
      Np.same.makes(t, x, env, r, h, su, v, (%Equal.sym(Bool, True{}, c, f) : R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(_, su, sw)), v); dv))
    case Some{False{}}:
      Np.same.makes(t, x, env, r, h, sw, v, (%Equal.sym(Bool, False{}, c, f) : R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(_, su, sw)), v); dv))
    case None{}:
      +p = D.Rho.snoc(r, Some{v})
      +gr = {Np.grown.snoc(r, Some{v}) : R.Grown(r, p)}
      Np.node.makes(t, x, env, r, h, Dr.Node.pick{q, s1, s2, su, sw}, so, v, cl, Unit{},
        (a, (b, (c, (T.sym.grow(R.Cx.defs(x), r, p, gr, s1, D.K.num(a), d1), (T.sym.grow(R.Cx.defs(x), r, p, gr, s2, D.K.num(b), d2), (e, (T.sym.grow(R.Cx.defs(x), r, p, gr, R.K.pick(c, su, sw), v, dv),
          (ct, (j, T.sym.grow(R.Cx.defs(x), r, p, gr, R.K.pick(Bool.not(c), su, sw), j, dj)))))))))), g)

# The Bool that says whether the numbers are so
# ---------------------------------------------

def rel.dir(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +q: Nt.Rel, +neg: Bool, +s1: Dr.Sym, +s2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, n1: Num(t, s1, x, r, a), n2: Num(t, s2, x, r, b),
  -v: Cd.Val, e: {Nu.Pick.val(Nt.Rel.run(q, a, b), D.K.bool(Bool.not(neg)), D.K.bool(neg)) == Some{v} : Maybe<&2, Cd.Val>}) ->
  A.Makes(Dr.Pick.named(t, q, s1, s2, Dr.Sym.bool(Bool.not(neg)), Dr.Sym.bool(neg), Dr.Sort.data{}), x, env, r, v):
  (d1, l1) = n1
  (d2, l2) = n2
  pick.use(Nt.Rel.run(q, a, b), D.K.bool(Bool.not(neg)), D.K.bool(neg), w => A.Makes(Dr.Pick.named(t, q, s1, s2, Dr.Sym.bool(Bool.not(neg)), Dr.Sym.bool(neg), Dr.Sort.data{}), x, env, r, w), v, e,
    c => k => pick.ok(Dr.Rel.fold(q, Dr.Tab.look(t, s1), Dr.Tab.look(t, s2)), t, x, env, r, h, q, s1, s2, Dr.Sym.bool(Bool.not(neg)), Dr.Sym.bool(neg), Dr.Sort.data{}, a, b, c, d1, d2, k,
      rel.fold(Dr.Tab.look(t, s1), Dr.Tab.look(t, s2), q, a, b, c, k, l1, l2), choose(c, D.K.bool(Bool.not(neg)), D.K.bool(neg)),
      choose.den(c, R.Cx.defs(x), r, Dr.Sym.bool(Bool.not(neg)), Dr.Sym.bool(neg), D.K.bool(Bool.not(neg)), D.K.bool(neg), {==}, {==}), choose.all(z => R.K.is_ctor(z), c, D.K.bool(Bool.not(neg)), D.K.bool(neg), {==}, {==}),
      choose.all(z => Ks.Val.is_clean(z), c, D.K.bool(Bool.not(neg)), D.K.bool(neg), {==}, {==}), choose.all(z => Cd.Val.is_data(z), c, D.K.bool(Bool.not(neg)), D.K.bool(neg), {==}, {==}),
      choose(Bool.not(c), D.K.bool(Bool.not(neg)), D.K.bool(neg)), choose.den(Bool.not(c), R.Cx.defs(x), r, Dr.Sym.bool(Bool.not(neg)), Dr.Sym.bool(neg), D.K.bool(Bool.not(neg)), D.K.bool(neg), {==}, {==})))

# A table with one name more
# --------------------------

def look.old(s: Dr.Sym, t: Dr.Tab, +e: Dr.Ent, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), -v: Cd.Val, d: R.Is(D.Sym.den(R.Cx.defs(x), r, s), v)) ->
  {Dr.Tab.look(Dr.Tab.add(t, e), s) == Dr.Tab.look(t, s) : Dr.Look}:
  match s t:
    case Dr.Sym.nam{+i} Dr.Tab{+es, +m, +n}:
      (_, p) = h
      (l, _) = p
      Equal.cong(Dr.Ent, Dr.Look, z => Dr.Look.of(i, z), Dr.Tab.at(Dr.Tab.add(Dr.Tab{es, m, n}, e), i), Dr.Tab.at(Dr.Tab{es, m, n}, i),
        Tk2.at.add(es, m, n, i, e, (%Equal.sym(Nat, m, D.Rho.length(r), l) : R.True(Nat.is_lt(i, _)); Tn.length.at(r, i, v, d))))
    case Dr.Sym.imm{_} _:
      {==}
    case Dr.Sym.con{_, _} _:
      {==}

def Named.tab(m: Dr.Named) -> Dr.Tab:
  match m:
    case Dr.Named{_, t}:
      t

# a number looks the same once the test has a name
def pick.keeps(m: Maybe<&2, Bool>, +t: Dr.Tab, +q: Nt.Rel, +s1: Dr.Sym, +s2: Dr.Sym, +su: Dr.Sym, +sw: Dr.Sym, +so: Dr.Sort, +s: Dr.Sym, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), -a: Nt.Number, n: Num(t, s, x, r, a)) ->
  Lit(Dr.Tab.look(Named.tab(Dr.Pick.named.of(m, t, q, s1, s2, su, sw, so)), s), a):
  match m:
    case Some{True{}}:
      (_, l) = n
      l
    case Some{False{}}:
      (_, l) = n
      l
    case None{}:
      (d, l) = n
      %Equal.sym(Dr.Look, Dr.Tab.look(Dr.Tab.add(t, Dr.Ent{None{}, Dr.Node.pick{q, s1, s2, su, sw}, so, None{}}), s), Dr.Tab.look(t, s), look.old(s, t, Dr.Ent{None{}, Dr.Node.pick{q, s1, s2, su, sw}, so, None{}}, x, env, r, h, D.K.num(a), d)) : Lit(_, a)
      l

def makes.trans(m: Dr.Named, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), +p: D.Rho(), g: R.Grown(r, p), -v: Cd.Val, h: A.Makes(m, x, env, p, v)) -> A.Makes(m, x, env, r, v):
  match m:
    case Dr.Named{_, _}:
      (+q, b) = h
      (k, c) = b
      (q, (Np.grown.trans(r, p, q, g, k), c))

# How two numbers compare
# -----------------------

def less.use(m1: Maybe<&2, Bool>, m2: Maybe<&2, Bool>, +u: Cd.Val, +w: Cd.Val, -G: Cd.Val -> Type, -v: Cd.Val, e: {Nu.Less.val(Nu.Pick.val(m1, u, w), m2) == Some{v} : Maybe<&2, Cd.Val>},
  f: @+c: Bool -> @+q: {m1 == Some{c} : Maybe<&2, Bool>} -> @+c2: Bool -> @+q2: {m2 == Some{c2} : Maybe<&2, Bool>} -> G(choose(c2, Nu.Name.val(Nt.Name.lt()), choose(c, u, w)))) -> G(v):
  match m1:
    case Some{True{}}:
      pick.use(m2, Nu.Name.val(Nt.Name.lt()), u, G, v, e, c2 => q2 => f(True{}, {==}, c2, q2))
    case Some{False{}}:
      pick.use(m2, Nu.Name.val(Nt.Name.lt()), w, G, v, e, c2 => q2 => f(False{}, {==}, c2, q2))
    case None{}:
      Ki.none.some(Cd.Val, G(v), v, e)

# z: a name for what the first test gives, which is z0
def cmp.next(n1: Dr.Named, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +s1: Dr.Sym, +s2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +d1: R.Is(D.Sym.den(R.Cx.defs(x), r, s1), D.K.num(a)), +d2: R.Is(D.Sym.den(R.Cx.defs(x), r, s2), D.K.num(b)),
  +z0: Cd.Val, mk: A.Makes(n1, x, env, r, z0), l1: Lit(Dr.Tab.look(Named.tab(n1), s1), a), l2: Lit(Dr.Tab.look(Named.tab(n1), s2), b), +c: Bool, +k: {Nt.Rel.run(Nt.Rel.lt{}, a, b) == Some{c} : Maybe<&2, Bool>},
  ct: R.True(R.K.is_ctor(z0)), cl: R.True(Ks.Val.is_clean(z0)), dt: R.True(Cd.Val.is_data(z0))) ->
  A.Makes(Dr.Named.with(n1, z => +t2 => Dr.Pick.named(t2, Nt.Rel.lt{}, s1, s2, Dr.Sym.name(Nt.Name.lt()), z, Dr.Sort.data{})), x, env, r, choose(c, Nu.Name.val(Nt.Name.lt()), z0)):
  match n1:
    case Dr.Named{+z, +t2}:
      (+p, q) = mk
      (+g, q2) = q
      +kd = R.Cx.defs(x)
      +lt = Dr.Sym.name(Nt.Name.lt())
      +v = choose(c, Nu.Name.val(Nt.Name.lt()), z0)
      Ki.p2.use(R.TabOk(t2, x, env, p), R.Is(D.Sym.den(kd, p, z), z0), A.Makes(Dr.Pick.named(t2, Nt.Rel.lt{}, s1, s2, lt, z, Dr.Sort.data{}), x, env, r, v), q2,
        tb => dz => makes.trans(Dr.Pick.named(t2, Nt.Rel.lt{}, s1, s2, lt, z, Dr.Sort.data{}), x, env, r, p, g, v,
          pick.ok(Dr.Rel.fold(Nt.Rel.lt{}, Dr.Tab.look(t2, s1), Dr.Tab.look(t2, s2)), t2, x, env, p, tb, Nt.Rel.lt{}, s1, s2, lt, z, Dr.Sort.data{}, a, b, c, T.sym.grow(kd, r, p, g, s1, D.K.num(a), d1), T.sym.grow(kd, r, p, g, s2, D.K.num(b), d2), k,
            rel.fold(Dr.Tab.look(t2, s1), Dr.Tab.look(t2, s2), Nt.Rel.lt{}, a, b, c, k, l1, l2), v, choose.den(c, kd, p, lt, z, Nu.Name.val(Nt.Name.lt()), z0, {==}, dz),
            choose.all(w => R.K.is_ctor(w), c, Nu.Name.val(Nt.Name.lt()), z0, {==}, ct), choose.all(w => Ks.Val.is_clean(w), c, Nu.Name.val(Nt.Name.lt()), z0, {==}, cl), choose.all(w => Cd.Val.is_data(w), c, Nu.Name.val(Nt.Name.lt()), z0, {==}, dt),
            choose(Bool.not(c), Nu.Name.val(Nt.Name.lt()), z0), choose.den(Bool.not(c), kd, p, lt, z, Nu.Name.val(Nt.Name.lt()), z0, {==}, dz))))

def cmp.ok(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +s1: Dr.Sym, +s2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +n1: Num(t, s1, x, r, a), +n2: Num(t, s2, x, r, b), -v: Cd.Val,
  e: {Nu.Does.val(Fc.Does.cmp{}, a, b) == Some{v} : Maybe<&2, Cd.Val>}) -> A.Makes(Dr.Cmp.named(t, s1, s2), x, env, r, v):
  +kd = R.Cx.defs(x)
  +eq = Dr.Sym.name(Nt.Name.eq())
  +gt = Dr.Sym.name(Nt.Name.gt())
  +u = Nu.Name.val(Nt.Name.eq())
  +w = Nu.Name.val(Nt.Name.gt())
  +m = Dr.Rel.fold(Nt.Rel.eq{}, Dr.Tab.look(t, s1), Dr.Tab.look(t, s2))
  +d1 = {num.den(t, s1, x, r, a, n1) : R.Is(D.Sym.den(kd, r, s1), D.K.num(a))}
  +d2 = {num.den(t, s2, x, r, b, n2) : R.Is(D.Sym.den(kd, r, s2), D.K.num(b))}
  less.use(Nt.Rel.run(Nt.Rel.eq{}, a, b), Nt.Rel.run(Nt.Rel.lt{}, a, b), u, w, z => A.Makes(Dr.Cmp.named(t, s1, s2), x, env, r, z), v, e,
    c => q => c2 => q2 => cmp.next(Dr.Pick.named.of(m, t, Nt.Rel.eq{}, s1, s2, eq, gt, Dr.Sort.data{}), x, env, r, s1, s2, a, b, d1, d2, choose(c, u, w),
      pick.ok(m, t, x, env, r, h, Nt.Rel.eq{}, s1, s2, eq, gt, Dr.Sort.data{}, a, b, c, d1, d2, q,
        rel.fold(Dr.Tab.look(t, s1), Dr.Tab.look(t, s2), Nt.Rel.eq{}, a, b, c, q, num.lit(t, s1, x, r, a, n1), num.lit(t, s2, x, r, b, n2)),
        choose(c, u, w), choose.den(c, kd, r, eq, gt, u, w, {==}, {==}), choose.all(z => R.K.is_ctor(z), c, u, w, {==}, {==}), choose.all(z => Ks.Val.is_clean(z), c, u, w, {==}, {==}), choose.all(z => Cd.Val.is_data(z), c, u, w, {==}, {==}),
        choose(Bool.not(c), u, w), choose.den(Bool.not(c), kd, r, eq, gt, u, w, {==}, {==})),
      pick.keeps(m, t, Nt.Rel.eq{}, s1, s2, eq, gt, Dr.Sort.data{}, s1, x, env, r, h, a, n1), pick.keeps(m, t, Nt.Rel.eq{}, s1, s2, eq, gt, Dr.Sort.data{}, s2, x, env, r, h, b, n2), c2, q2,
      choose.all(z => R.K.is_ctor(z), c, u, w, {==}, {==}), choose.all(z => Ks.Val.is_clean(z), c, u, w, {==}, {==}), choose.all(z => Cd.Val.is_data(z), c, u, w, {==}, {==})))

# The larger one and the smaller one
# ----------------------------------

# one of the numbers a and b, which are of the kind t
def num.sorted(c: Bool, +t: Nt.Num, +a: Nt.Number, +b: Nt.Number, ka: Vn.Of(a, t), kb: Vn.Of(b, t), -x: R.Cx, +i: Nat, -env: Fl.Val, g: Big(choose(c, D.K.num(a), D.K.num(b)), x)) ->
  R.Sorted(Dr.Sort.num{t}, None{}, x, i, env, choose(c, D.K.num(a), D.K.num(b))):
  match c:
    case True{}:
      (a, ({==}, (ka, (Unit{}, few.ok(a, x, i, g)))))
    case False{}:
      (b, ({==}, (kb, (Unit{}, few.ok(b, x, i, g)))))

def most.ok(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +u: Nt.Num, +s1: Dr.Sym, +s2: Dr.Sym, +su: Dr.Sym, +sw: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +i: Nt.Number, +j: Nt.Number,
  n1: Num(t, s1, x, r, a), n2: Num(t, s2, x, r, b), +du: R.Is(D.Sym.den(R.Cx.defs(x), r, su), D.K.num(i)), +dw: R.Is(D.Sym.den(R.Cx.defs(x), r, sw), D.K.num(j)),
  ks: @-c: Bool -> @q: {Nt.Rel.run(Nt.Rel.lt{}, a, b) == Some{c} : Maybe<&2, Bool>} -> R.P2(Vn.Of(i, u), Vn.Of(j, u)),
  -v: Cd.Val, e: {Nu.Pick.val(Nt.Rel.run(Nt.Rel.lt{}, a, b), D.K.num(i), D.K.num(j)) == Some{v} : Maybe<&2, Cd.Val>}, g: Big(v, x)) -> A.Makes(Dr.Pick.named(t, Nt.Rel.lt{}, s1, s2, su, sw, Dr.Sort.num{u}), x, env, r, v):
  (d1, l1) = n1
  (d2, l2) = n2
  pick.use(Nt.Rel.run(Nt.Rel.lt{}, a, b), D.K.num(i), D.K.num(j), w => @g: Big(w, x) -> A.Makes(Dr.Pick.named(t, Nt.Rel.lt{}, s1, s2, su, sw, Dr.Sort.num{u}), x, env, r, w), v, e,
    c => k => g => Ki.p2.use(Vn.Of(i, u), Vn.Of(j, u), A.Makes(Dr.Pick.named(t, Nt.Rel.lt{}, s1, s2, su, sw, Dr.Sort.num{u}), x, env, r, choose(c, D.K.num(i), D.K.num(j))), ks(c, k),
      ki => kj => pick.ok(Dr.Rel.fold(Nt.Rel.lt{}, Dr.Tab.look(t, s1), Dr.Tab.look(t, s2)), t, x, env, r, h, Nt.Rel.lt{}, s1, s2, su, sw, Dr.Sort.num{u}, a, b, c, d1, d2, k,
        rel.fold(Dr.Tab.look(t, s1), Dr.Tab.look(t, s2), Nt.Rel.lt{}, a, b, c, k, l1, l2), choose(c, D.K.num(i), D.K.num(j)), choose.den(c, R.Cx.defs(x), r, su, sw, D.K.num(i), D.K.num(j), du, dw),
        choose.all(z => R.K.is_ctor(z), c, D.K.num(i), D.K.num(j), num.ctor(i), num.ctor(j)), choose.all(z => Ks.Val.is_clean(z), c, D.K.num(i), D.K.num(j), Vd.num.clean(i), Vd.num.clean(j)),
        num.sorted(c, u, i, j, ki, kj, x, D.Rho.length(r), env, g),
        choose(Bool.not(c), D.K.num(i), D.K.num(j)), choose.den(Bool.not(c), R.Cx.defs(x), r, su, sw, D.K.num(i), D.K.num(j), du, dw))))(g)

# the second number is of the kind of the first one
def kind.two(+a: Nt.Number, +b: Nt.Number, +u: Nt.Num, +k: Vn.Of(a, u), -c: Bool, q: {Nt.Rel.run(Nt.Rel.lt{}, a, b) == Some{c} : Maybe<&2, Bool>}) -> Vn.Of(b, u):
  (%Vn.num.eq(Nt.Num.of(a), u, k) : Vn.Of(b, _); lt.kind(a, b, c, q))

# A quotient with its remainder
# -----------------------------

def num.term(z: Nt.Number) -> R.True(Ks.Val.is_term(D.K.num(z))):
  match z:
    case Nt.Number.nat{0n}:
      {==}
    case Nt.Number.nat{1n+_}:
      {==}
    case Nt.Number.u32{U32{_}}:
      {==}
    case Nt.Number.word{+n, w}:
      match n:
        case 0n:
          {==}
        case 1n+_:
          match w:
            case WCon{_, _}:
              {==}

# K held a pair, so it held its parts
def big.fst(+u: Cd.Val, +w: Cd.Val, -x: R.Cx, h: Big(Nu.Pair.of(u, w), x)) -> Big(u, x):
  (+n, p) = h
  (e, l) = p
  (n, (e, Li.lin([Wo.one(u), Wo.one(w), n], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}}}, Li.Ex.v{2n}}], Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (l, {==}))))

def big.snd(+u: Cd.Val, +w: Cd.Val, -x: R.Cx, h: Big(Nu.Pair.of(u, w), x)) -> Big(w, x):
  (+n, p) = h
  (e, l) = p
  (n, (e, Li.lin([Wo.one(u), Wo.one(w), n], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}}}, Li.Ex.v{2n}}], Li.Ex.v{1n}, Li.Ex.v{2n}, {==}, (l, {==}))))

# a number looks the same once the result has a name
def prim.keeps(m: Maybe<&2, Fl.Val>, +t: Dr.Tab, +p: Nt.Prim, +s1: Dr.Sym, +s2: Dr.Sym, +s: Dr.Sym, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), -a: Nt.Number, n: Num(t, s, x, r, a)) ->
  Lit(Dr.Tab.look(Named.tab(Dr.Prim.named.of(m, t, p, s1, s2)), s), a):
  match m:
    case Some{_}:
      (_, l) = n
      l
    case None{}:
      (d, l) = n
      +e = {Dr.Ent{None{}, Dr.Node.prim{p, s1, s2}, Dr.Sort.num{Nt.Prim.num(p)}, None{}} : Dr.Ent}
      %Equal.sym(Dr.Look, Dr.Tab.look(Dr.Tab.add(t, e), s), Dr.Tab.look(t, s), look.old(s, t, e, x, env, r, h, D.K.num(a), d)) : Lit(_, a)
      l

def two.den(+kd: List<&2, Cd.Def>, +r: D.Rho(), +q: Dr.Sym, +z: Dr.Sym, +u: Cd.Val, +w: Cd.Val, du: R.Is(D.Sym.den(kd, r, q), u), dw: R.Is(D.Sym.den(kd, r, z), w)) -> R.Is(D.Syms.den(kd, r, [q, z]), Cd.Val.con{u, Cd.Val.con{w, Cd.Val.nil{}}}):
  %Equal.sym(Maybe<&2, Cd.Val>, D.Sym.den(kd, r, q), Some{u}, du) : R.Is(Cd.Atom.vals.con(_, Cd.Atom.vals.con(D.Sym.den(kd, r, z), Some{Cd.Val.nil{}})), Cd.Val.con{u, Cd.Val.con{w, Cd.Val.nil{}}})
  %Equal.sym(Maybe<&2, Cd.Val>, D.Sym.den(kd, r, z), Some{w}, dw) : R.Is(Cd.Atom.vals.con(Some{u}, Cd.Atom.vals.con(_, Some{Cd.Val.nil{}})), Cd.Val.con{u, Cd.Val.con{w, Cd.Val.nil{}}})
  {==}

def two.terms(+i: Nt.Number, +j: Nt.Number) -> R.True(Ks.Val.are_terms(Cd.Val.con{D.K.num(i), Cd.Val.con{D.K.num(j), Cd.Val.nil{}}})):
  %Equal.sym(Bool, Ks.Val.is_term(D.K.num(i)), True{}, num.term(i)) : R.True(Bool.and(_, Bool.and(Ks.Val.is_term(D.K.num(j)), True{})))
  %Equal.sym(Bool, Ks.Val.is_term(D.K.num(j)), True{}, num.term(j)) : R.True(Bool.and(_, True{}))
  {==}

def two.clean(+i: Nt.Number, +j: Nt.Number) -> R.True(Ks.Val.is_clean(D.K.row(Cd.Val.con{D.K.num(i), Cd.Val.con{D.K.num(j), Cd.Val.nil{}}}))):
  %Equal.sym(Bool, Ks.Val.is_clean(D.K.num(i)), True{}, Vd.num.clean(i)) : R.True(Bool.and(_, Bool.and(Ks.Val.is_clean(D.K.num(j)), True{})))
  %Equal.sym(Bool, Ks.Val.is_clean(D.K.num(j)), True{}, Vd.num.clean(j)) : R.True(Bool.and(_, True{}))
  {==}

# the pair, once the quotient i has the name q and the remainder j has a name
def pair.next(n2: Dr.Named, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +q: Dr.Sym, +i: Nt.Number, +j: Nt.Number, +dq: R.Is(D.Sym.den(R.Cx.defs(x), r, q), D.K.num(i)), mk: A.Makes(n2, x, env, r, D.K.num(j))) ->
  A.Makes(Dr.Named.with(n2, z => t3 => Dr.Ctor.named(t3, Nt.Name.tuple(), [q, z])), x, env, r, Nu.Pair.of(D.K.num(i), D.K.num(j))):
  match n2:
    case Dr.Named{+z, +t3}:
      (+p, b1) = mk
      (+g, b2) = b1
      +kd = R.Cx.defs(x)
      Ki.p2.use(R.TabOk(t3, x, env, p), R.Is(D.Sym.den(kd, p, z), D.K.num(j)), A.Makes(Dr.Ctor.named(t3, Nt.Name.tuple(), [q, z]), x, env, r, Nu.Pair.of(D.K.num(i), D.K.num(j))), b2,
        tb => dz => makes.trans(Dr.Ctor.named(t3, Nt.Name.tuple(), [q, z]), x, env, r, p, g, Nu.Pair.of(D.K.num(i), D.K.num(j)),
          Np.ctor.named(t3, x, env, p, tb, Nt.Name.tuple(), [q, z], Cd.Val.con{D.K.num(i), Cd.Val.con{D.K.num(j), Cd.Val.nil{}}}, two.den(kd, p, q, z, D.K.num(i), D.K.num(j), T.sym.grow(kd, r, p, g, q, D.K.num(i), dq), dz), two.terms(i, j), two.clean(i, j))))

# the same, once the quotient has a name
def divmod.next(n1: Dr.Named, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +s1: Dr.Sym, +s2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +d1: R.Is(D.Sym.den(R.Cx.defs(x), r, s1), D.K.num(a)), +d2: R.Is(D.Sym.den(R.Cx.defs(x), r, s2), D.K.num(b)),
  +i: Nt.Number, +j: Nt.Number, mk: A.Makes(n1, x, env, r, D.K.num(i)), l1: Lit(Dr.Tab.look(Named.tab(n1), s1), a), l2: Lit(Dr.Tab.look(Named.tab(n1), s2), b), +e: {Nt.Prim.run(Nt.Prim.nat_mod{}, a, b) == Some{j} : Maybe<&2, Nt.Number>}, g2: Big(D.K.num(j), x)) ->
  A.Makes(Dr.Named.with(n1, +q => t2 => Dr.Named.with(Dr.Prim.named(t2, Nt.Prim.nat_mod{}, s1, s2), z => t3 => Dr.Ctor.named(t3, Nt.Name.tuple(), [q, z]))), x, env, r, Nu.Pair.of(D.K.num(i), D.K.num(j))):
  match n1:
    case Dr.Named{+q, +t2}:
      (+p, b1) = mk
      (+g, b2) = b1
      +kd = R.Cx.defs(x)
      +v = Nu.Pair.of(D.K.num(i), D.K.num(j))
      Ki.p2.use(R.TabOk(t2, x, env, p), R.Is(D.Sym.den(kd, p, q), D.K.num(i)), A.Makes(Dr.Named.with(Dr.Prim.named(t2, Nt.Prim.nat_mod{}, s1, s2), z => t3 => Dr.Ctor.named(t3, Nt.Name.tuple(), [q, z])), x, env, r, v), b2,
        tb => dq => makes.trans(Dr.Named.with(Dr.Prim.named(t2, Nt.Prim.nat_mod{}, s1, s2), z => t3 => Dr.Ctor.named(t3, Nt.Name.tuple(), [q, z])), x, env, r, p, g, v,
          pair.next(Dr.Prim.named(t2, Nt.Prim.nat_mod{}, s1, s2), x, env, p, q, i, j, dq,
            prim.ok(Dr.Prim.fold(Nt.Prim.nat_mod{}, Dr.Tab.look(t2, s1), Dr.Tab.look(t2, s2)), t2, x, env, p, tb, Nt.Prim.nat_mod{}, s1, s2, a, b, j, T.sym.grow(kd, r, p, g, s1, D.K.num(a), d1), T.sym.grow(kd, r, p, g, s2, D.K.num(b), d2), e,
              prim.fold(Dr.Tab.look(t2, s1), Dr.Tab.look(t2, s2), Nt.Prim.nat_mod{}, a, b, j, e, l1, l2), g2))))

def pair.use(m: Maybe<&2, Nt.Number>, n: Maybe<&2, Nt.Number>, -G: Cd.Val -> Type, -v: Cd.Val, e: {Nu.Pair.val(Nu.Num.val(m), Nu.Num.val(n)) == Some{v} : Maybe<&2, Cd.Val>},
  f: @+i: Nt.Number -> @+j: Nt.Number -> @+q1: {m == Some{i} : Maybe<&2, Nt.Number>} -> @+q2: {n == Some{j} : Maybe<&2, Nt.Number>} -> G(Nu.Pair.of(D.K.num(i), D.K.num(j)))) -> G(v):
  match m n:
    case Some{+i} Some{+j}:
      (%Ki.some.inj(Cd.Val, Nu.Pair.of(D.K.num(i), D.K.num(j)), v, e) : G(_); f(i, j, {==}, {==}))
    case Some{_} None{}:
      Ki.none.some(Cd.Val, G(v), v, e)
    case None{} _:
      Ki.none.some(Cd.Val, G(v), v, e)

def divmod.ok(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +s1: Dr.Sym, +s2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +n1: Num(t, s1, x, r, a), +n2: Num(t, s2, x, r, b), -v: Cd.Val,
  e: {Nu.Does.val(Fc.Does.divmod{}, a, b) == Some{v} : Maybe<&2, Cd.Val>}, g: Big(v, x)) -> A.Makes(Dr.Divmod.named(t, s1, s2), x, env, r, v):
  +d1 = {num.den(t, s1, x, r, a, n1) : R.Is(D.Sym.den(R.Cx.defs(x), r, s1), D.K.num(a))}
  +d2 = {num.den(t, s2, x, r, b, n2) : R.Is(D.Sym.den(R.Cx.defs(x), r, s2), D.K.num(b))}
  +m = Dr.Prim.fold(Nt.Prim.nat_div{}, Dr.Tab.look(t, s1), Dr.Tab.look(t, s2))
  pair.use(Nt.Prim.run(Nt.Prim.nat_div{}, a, b), Nt.Prim.run(Nt.Prim.nat_mod{}, a, b), w => @+g: Big(w, x) -> A.Makes(Dr.Divmod.named(t, s1, s2), x, env, r, w), v, e,
    i => j => q1 => q2 => g => divmod.next(Dr.Prim.named.of(m, t, Nt.Prim.nat_div{}, s1, s2), x, env, r, s1, s2, a, b, d1, d2, i, j,
      prim.ok(m, t, x, env, r, h, Nt.Prim.nat_div{}, s1, s2, a, b, i, d1, d2, q1, prim.fold(Dr.Tab.look(t, s1), Dr.Tab.look(t, s2), Nt.Prim.nat_div{}, a, b, i, q1, num.lit(t, s1, x, r, a, n1), num.lit(t, s2, x, r, b, n2)), big.fst(D.K.num(i), D.K.num(j), x, g)),
      prim.keeps(m, t, Nt.Prim.nat_div{}, s1, s2, s1, x, env, r, h, a, n1), prim.keeps(m, t, Nt.Prim.nat_div{}, s1, s2, s2, x, env, r, h, b, n2), q2, big.snd(D.K.num(i), D.K.num(j), x, g)))(g)

# All operations
# --------------

def num.use(m: Maybe<&2, Nt.Number>, -G: Cd.Val -> Type, -v: Cd.Val, e: {Nu.Num.val(m) == Some{v} : Maybe<&2, Cd.Val>}, f: @+z: Nt.Number -> @+q: {m == Some{z} : Maybe<&2, Nt.Number>} -> G(D.K.num(z))) -> G(v):
  match m:
    case Some{+z}:
      (%Ki.some.inj(Cd.Val, D.K.num(z), v, e) : G(_); f(z, {==}))
    case None{}:
      Ki.none.some(Cd.Val, G(v), v, e)

# LEMMA: the name that Drive gives for the operation d stands for its value v
def does.ok(d: Fc.Does, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +u: Nt.Num, +s1: Dr.Sym, +s2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +n1: Num(t, s1, x, r, a), +n2: Num(t, s2, x, r, b), +k: Vn.Of(a, u), +v: Cd.Val,
  e: {Nu.Does.val(d, a, b) == Some{v} : Maybe<&2, Cd.Val>}, g: Big(v, x)) -> A.Makes(Dr.Does.named(d, t, u, s1, s2), x, env, r, v):
  match d:
    case Fc.Does.prim{+p}:
      num.use(Nt.Prim.run(p, a, b), w => @g: Big(w, x) -> A.Makes(Dr.Prim.named(t, p, s1, s2), x, env, r, w), v, e,
        z => q => g => prim.ok(Dr.Prim.fold(p, Dr.Tab.look(t, s1), Dr.Tab.look(t, s2)), t, x, env, r, h, p, s1, s2, a, b, z, num.den(t, s1, x, r, a, n1), num.den(t, s2, x, r, b, n2), q,
          prim.fold(Dr.Tab.look(t, s1), Dr.Tab.look(t, s2), p, a, b, z, q, num.lit(t, s1, x, r, a, n1), num.lit(t, s2, x, r, b, n2)), g))(g)
    case Fc.Does.rel{+q, False{}, +neg}:
      rel.dir(t, x, env, r, h, q, neg, s1, s2, a, b, n1, n2, v, e)
    case Fc.Does.rel{+q, True{}, +neg}:
      rel.dir(t, x, env, r, h, q, neg, s2, s1, b, a, n2, n1, v, e)
    case Fc.Does.cmp{}:
      cmp.ok(t, x, env, r, h, s1, s2, a, b, n1, n2, v, e)
    case Fc.Does.zero{}:
      rel.dir(t, x, env, r, h, Nt.Rel.eq{}, False{}, s1, Dr.Sym.imm{Fl.Val.u32{0}}, a, Nt.Number.u32{0}, n1, ({==}, {==}), v, e)
    case Fc.Does.max{}:
      most.ok(t, x, env, r, h, u, s1, s2, s2, s1, a, b, b, a, n1, n2, num.den(t, s2, x, r, b, n2), num.den(t, s1, x, r, a, n1), c => q => (kind.two(a, b, u, k, c, q), k), v, e, g)
    case Fc.Does.min{}:
      most.ok(t, x, env, r, h, u, s1, s2, s1, s2, a, b, a, b, n1, n2, num.den(t, s1, x, r, a, n1), num.den(t, s2, x, r, b, n2), c => q => (k, kind.two(a, b, u, k, c, q)), v, e, g)
    case Fc.Does.divmod{}:
      divmod.ok(t, x, env, r, h, s1, s2, a, b, n1, n2, v, e, g)
