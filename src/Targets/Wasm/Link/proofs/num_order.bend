# Link: the orders of the linker
# ==============================
#
# An order is a function that compares. It says EQ of a thing and itself; the other way
# round it says the opposite; and what is less than something less is less.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../impl.bend as Lk
import ../../../../Shared/order.bend as Ord
import ../../../../Shared/proofs/order.bend as Ord1

def gt.eq(-G: Type, h: {GT{} == EQ{} : Cmp}) -> G:
  K.ff(G, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), GT{}, EQ{}, h))

def lt.eq(-G: Type, h: {LT{} == EQ{} : Cmp}) -> G:
  K.ff(G, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), LT{}, EQ{}, h))

def or.eq.l(c: Cmp, -d: Cmp, h: {Ord.Cmp.or(c, u => d) == EQ{} : Cmp}) -> {c == EQ{} : Cmp}:
  match c:
    case LT{}:
      lt.eq({LT{} == EQ{} : Cmp}, h)
    case EQ{}:
      {==}
    case GT{}:
      gt.eq({GT{} == EQ{} : Cmp}, h)

def or.eq.r(c: Cmp, -d: Cmp, h: {Ord.Cmp.or(c, u => d) == EQ{} : Cmp}) -> {d == EQ{} : Cmp}:
  match c:
    case LT{}:
      lt.eq({d == EQ{} : Cmp}, h)
    case EQ{}:
      h
    case GT{}:
      gt.eq({d == EQ{} : Cmp}, h)

# Numbers
# -------

def nat.eq(a: Nat, b: Nat, h: {Nat.cmp(a, b) == EQ{} : Cmp}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      lt.eq({0n == 1n+q : Nat}, h)
    case 1n+p 0n:
      gt.eq({1n+p == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, n => 1n+n, p, q, nat.eq(p, q, h))

def nat.flip(a: Nat, b: Nat) -> {Nat.cmp(b, a) == Ord1.flip(Nat.cmp(a, b)) : Cmp}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      nat.flip(p, q)

def nat.trans(a: Nat, b: Nat, c: Nat, h: {Nat.cmp(a, b) == LT{} : Cmp}, g: {Nat.cmp(b, c) == LT{} : Cmp}) -> {Nat.cmp(a, c) == LT{} : Cmp}:
  match a b c:
    case 0n _ 1n+r:
      {==}
    case 0n 0n 0n:
      h
    case 0n 1n+q 0n:
      Ord1.gt.lt({Nat.cmp(0n, 0n) == LT{} : Cmp}, g)
    case 1n+p 0n _:
      Ord1.gt.lt({Nat.cmp(1n+p, c) == LT{} : Cmp}, h)
    case 1n+p 1n+q 0n:
      Ord1.gt.lt({Nat.cmp(1n+p, 0n) == LT{} : Cmp}, g)
    case 1n+p 1n+q 1n+r:
      nat.trans(p, q, r, h, g)

# Names
# -----

def Name() -> Data:
  List<&2, Word(8n)>

def bits(u: U32) -> Word(32n):
  match u:
    case U32{w}:
      w

# a byte is the lowest 8 bits of its number
def byte.low(+a: Word(8n)) -> {Sd.Word.low(8n, 24n, bits(Sd.Byte.to_u32(a))) == a : Word(8n)}:
  %Equal.sym(Word(32n), Sd.Word.pad(8n, 24n, a), W.cat(8n, 24n, a, Word.zero(24n)), W.pad.cat(8n, 24n, a)) : {Sd.Word.low(8n, 24n, _) == a : Word(8n)}
  W.low.cat(8n, 24n, a, Word.zero(24n))

def byte.eq(+a: Word(8n), +b: Word(8n), h: {Sd.Byte.to_u32(a) == Sd.Byte.to_u32(b) : U32}) -> {a == b : Word(8n)}:
  Equal.trans(Word(8n), a, Sd.Word.low(8n, 24n, bits(Sd.Byte.to_u32(a))), b, Equal.sym(Word(8n), Sd.Word.low(8n, 24n, bits(Sd.Byte.to_u32(a))), a, byte.low(a)),
    Equal.trans(Word(8n), Sd.Word.low(8n, 24n, bits(Sd.Byte.to_u32(a))), Sd.Word.low(8n, 24n, bits(Sd.Byte.to_u32(b))), b,
      Equal.cong(U32, Word(8n), u => Sd.Word.low(8n, 24n, bits(u)), Sd.Byte.to_u32(a), Sd.Byte.to_u32(b), h), byte.low(b)))

def name.eq(j: Name(), k: Name(), h: {Lk.Name.cmp(j, k) == EQ{} : Cmp}) -> {j == k : Name()}:
  match j k:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{b, s}:
      lt.eq({Nil{} == Con{b, s} : Name()}, h)
    case Con{a, r} Nil{}:
      gt.eq({Con{a, r} == Nil{} : Name()}, h)
    case Con{+a, +r} Con{+b, +s}:
      +g = {h : {Ord.Cmp.or(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), u => Lk.Name.cmp(r, s)) == EQ{} : Cmp}}
      %byte.eq(a, b, Ord1.u32.eq(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b), or.eq.l(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), Lk.Name.cmp(r, s), g))) : {Con{a, r} == Con{_, s} : Name()}
      %name.eq(r, s, or.eq.r(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), Lk.Name.cmp(r, s), g)) : {Con{a, r} == Con{a, _} : Name()}
      {==}

def name.refl(k: Name()) -> {Lk.Name.cmp(k, k) == EQ{} : Cmp}:
  match k:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %Equal.sym(Cmp, U32.cmp(Sd.Byte.to_u32(b), Sd.Byte.to_u32(b)), EQ{}, Ord1.u32.refl(Sd.Byte.to_u32(b))) : {Ord.Cmp.or(_, u => Lk.Name.cmp(rest, rest)) == EQ{} : Cmp}
      name.refl(rest)

def name.flip(j: Name(), k: Name()) -> {Lk.Name.cmp(k, j) == Ord1.flip(Lk.Name.cmp(j, k)) : Cmp}:
  match j k:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{b, s}:
      {==}
    case Con{a, r} Nil{}:
      {==}
    case Con{+a, +r} Con{+b, +s}:
      %Equal.sym(Cmp, U32.cmp(Sd.Byte.to_u32(b), Sd.Byte.to_u32(a)), Ord1.flip(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b))), Ord1.u32.flip(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b))) :
        {Ord.Cmp.or(_, u => Lk.Name.cmp(s, r)) == Ord1.flip(Ord.Cmp.or(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), u => Lk.Name.cmp(r, s))) : Cmp}
      Ord1.or.flip(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), Lk.Name.cmp(r, s), Lk.Name.cmp(s, r), name.flip(r, s))

def u32.same.l(+a: U32, +b: U32, -c: U32, h: {U32.cmp(a, b) == EQ{} : Cmp}) -> {U32.cmp(a, c) == U32.cmp(b, c) : Cmp}:
  %Ord1.u32.eq(a, b, h) : {U32.cmp(a, c) == U32.cmp(_, c) : Cmp}
  {==}

def u32.same.r(+a: U32, +b: U32, -c: U32, h: {U32.cmp(a, b) == EQ{} : Cmp}) -> {U32.cmp(c, b) == U32.cmp(c, a) : Cmp}:
  %Ord1.u32.eq(a, b, h) : {U32.cmp(c, _) == U32.cmp(c, a) : Cmp}
  {==}

def name.trans(i: Name(), j: Name(), k: Name(), h: {Lk.Name.cmp(i, j) == LT{} : Cmp}, g: {Lk.Name.cmp(j, k) == LT{} : Cmp}) -> {Lk.Name.cmp(i, k) == LT{} : Cmp}:
  match i j k:
    case Nil{} _ Con{_, _}:
      {==}
    case Nil{} Nil{} Nil{}:
      h
    case Nil{} Con{_, _} Nil{}:
      Ord1.gt.lt({Lk.Name.cmp(Nil{}, Nil{}) == LT{} : Cmp}, g)
    case Con{a, r} Nil{} _:
      Ord1.gt.lt({Lk.Name.cmp(Con{a, r}, k) == LT{} : Cmp}, h)
    case Con{a, r} Con{_, _} Nil{}:
      Ord1.gt.lt({Lk.Name.cmp(Con{a, r}, Nil{}) == LT{} : Cmp}, g)
    case Con{+a, +r} Con{+b, +s} Con{+c, +t}:
      Ord1.or.trans(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), U32.cmp(Sd.Byte.to_u32(b), Sd.Byte.to_u32(c)), U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(c)), Lk.Name.cmp(r, s), Lk.Name.cmp(s, t), Lk.Name.cmp(r, t),
        x => y => Ord1.u32.trans(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b), Sd.Byte.to_u32(c), x, y),
        x => u32.same.l(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b), Sd.Byte.to_u32(c), x),
        x => u32.same.r(Sd.Byte.to_u32(b), Sd.Byte.to_u32(c), Sd.Byte.to_u32(a), x),
        x => y => name.trans(r, s, t, x, y), h, g)

# Homes
# -----

def side.eq(s: Nt.Side, t: Nt.Side, h: {Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)) == EQ{} : Cmp}) -> {s == t : Nt.Side}:
  match s t:
    case Nt.Side.call{} Nt.Side.call{}:
      {==}
    case Nt.Side.call{} Nt.Side.value{}:
      lt.eq({Nt.Side.call{} == Nt.Side.value{} : Nt.Side}, h)
    case Nt.Side.call{} Nt.Side.tree{}:
      lt.eq({Nt.Side.call{} == Nt.Side.tree{} : Nt.Side}, h)
    case Nt.Side.value{} Nt.Side.call{}:
      gt.eq({Nt.Side.value{} == Nt.Side.call{} : Nt.Side}, h)
    case Nt.Side.value{} Nt.Side.value{}:
      {==}
    case Nt.Side.value{} Nt.Side.tree{}:
      lt.eq({Nt.Side.value{} == Nt.Side.tree{} : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.call{}:
      gt.eq({Nt.Side.tree{} == Nt.Side.call{} : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.value{}:
      gt.eq({Nt.Side.tree{} == Nt.Side.value{} : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.tree{}:
      {==}

def home.eq(h: Nt.Home, i: Nt.Home, e: {Lk.Home.cmp(h, i) == EQ{} : Cmp}) -> {h == i : Nt.Home}:
  match h i:
    case Nt.Home.rt{} Nt.Home.rt{}:
      {==}
    case Nt.Home.rt{} Nt.Home.def{t, k}:
      lt.eq({Nt.Home.rt{} == Nt.Home.def{t, k} : Nt.Home}, e)
    case Nt.Home.def{s, j} Nt.Home.rt{}:
      gt.eq({Nt.Home.def{s, j} == Nt.Home.rt{} : Nt.Home}, e)
    case Nt.Home.def{+s, +j} Nt.Home.def{+t, +k}:
      +g = {e : {Ord.Cmp.or(Lk.Name.cmp(j, k), u => Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t))) == EQ{} : Cmp}}
      %name.eq(j, k, or.eq.l(Lk.Name.cmp(j, k), Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)), g)) : {Nt.Home.def{s, j} == Nt.Home.def{t, _} : Nt.Home}
      %side.eq(s, t, or.eq.r(Lk.Name.cmp(j, k), Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)), g)) : {Nt.Home.def{s, j} == Nt.Home.def{_, j} : Nt.Home}
      {==}

def home.refl(h: Nt.Home) -> {Lk.Home.cmp(h, h) == EQ{} : Cmp}:
  match h:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +k}:
      %Equal.sym(Cmp, Lk.Name.cmp(k, k), EQ{}, name.refl(k)) : {Ord.Cmp.or(_, u => Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(s))) == EQ{} : Cmp}
      K.cmp.refl(Lk.Side.rank(s))

def home.flip(h: Nt.Home, i: Nt.Home) -> {Lk.Home.cmp(i, h) == Ord1.flip(Lk.Home.cmp(h, i)) : Cmp}:
  match h i:
    case Nt.Home.rt{} Nt.Home.rt{}:
      {==}
    case Nt.Home.rt{} Nt.Home.def{t, k}:
      {==}
    case Nt.Home.def{s, j} Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +j} Nt.Home.def{+t, +k}:
      %Equal.sym(Cmp, Lk.Name.cmp(k, j), Ord1.flip(Lk.Name.cmp(j, k)), name.flip(j, k)) :
        {Ord.Cmp.or(_, u => Nat.cmp(Lk.Side.rank(t), Lk.Side.rank(s))) == Ord1.flip(Ord.Cmp.or(Lk.Name.cmp(j, k), u => Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)))) : Cmp}
      Ord1.or.flip(Lk.Name.cmp(j, k), Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)), Nat.cmp(Lk.Side.rank(t), Lk.Side.rank(s)), nat.flip(Lk.Side.rank(s), Lk.Side.rank(t)))

def name.same.l(+a: Name(), +b: Name(), -c: Name(), h: {Lk.Name.cmp(a, b) == EQ{} : Cmp}) -> {Lk.Name.cmp(a, c) == Lk.Name.cmp(b, c) : Cmp}:
  %name.eq(a, b, h) : {Lk.Name.cmp(a, c) == Lk.Name.cmp(_, c) : Cmp}
  {==}

def name.same.r(+a: Name(), +b: Name(), -c: Name(), h: {Lk.Name.cmp(a, b) == EQ{} : Cmp}) -> {Lk.Name.cmp(c, b) == Lk.Name.cmp(c, a) : Cmp}:
  %name.eq(a, b, h) : {Lk.Name.cmp(c, _) == Lk.Name.cmp(c, a) : Cmp}
  {==}

def home.trans(h: Nt.Home, i: Nt.Home, j: Nt.Home, x: {Lk.Home.cmp(h, i) == LT{} : Cmp}, y: {Lk.Home.cmp(i, j) == LT{} : Cmp}) -> {Lk.Home.cmp(h, j) == LT{} : Cmp}:
  match h i j:
    case Nt.Home.rt{} _ Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{} Nt.Home.rt{} Nt.Home.rt{}:
      x
    case Nt.Home.rt{} Nt.Home.def{_, _} Nt.Home.rt{}:
      Ord1.gt.lt({Lk.Home.cmp(Nt.Home.rt{}, Nt.Home.rt{}) == LT{} : Cmp}, y)
    case Nt.Home.def{s, a} Nt.Home.rt{} _:
      Ord1.gt.lt({Lk.Home.cmp(Nt.Home.def{s, a}, j) == LT{} : Cmp}, x)
    case Nt.Home.def{s, a} Nt.Home.def{_, _} Nt.Home.rt{}:
      Ord1.gt.lt({Lk.Home.cmp(Nt.Home.def{s, a}, Nt.Home.rt{}) == LT{} : Cmp}, y)
    case Nt.Home.def{+s, +a} Nt.Home.def{+t, +b} Nt.Home.def{+u, +c}:
      Ord1.or.trans(Lk.Name.cmp(a, b), Lk.Name.cmp(b, c), Lk.Name.cmp(a, c), Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)), Nat.cmp(Lk.Side.rank(t), Lk.Side.rank(u)), Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(u)),
        p => q => name.trans(a, b, c, p, q), p => name.same.l(a, b, c, p), p => name.same.r(b, c, a, p),
        p => q => nat.trans(Lk.Side.rank(s), Lk.Side.rank(t), Lk.Side.rank(u), p, q), x, y)
