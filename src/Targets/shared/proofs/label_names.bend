import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/word.bend as W
import ../../../Shared/order.bend as Ord
import ../../../Shared/proofs/order.bend as Ord1
import ../label.bend as Lb

# The order of names
# ==================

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

def name.eq(j: Name(), k: Name(), h: {Lb.Name.cmp(j, k) == EQ{} : Cmp}) -> {j == k : Name()}:
  match j k:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{b, s}:
      lt.eq({Nil{} == Con{b, s} : Name()}, h)
    case Con{a, r} Nil{}:
      gt.eq({Con{a, r} == Nil{} : Name()}, h)
    case Con{+a, +r} Con{+b, +s}:
      +g = {h : {Ord.Cmp.or(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), u => Lb.Name.cmp(r, s)) == EQ{} : Cmp}}
      %byte.eq(a, b, Ord1.u32.eq(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b), or.eq.l(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), Lb.Name.cmp(r, s), g))) : {Con{a, r} == Con{_, s} : Name()}
      %name.eq(r, s, or.eq.r(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), Lb.Name.cmp(r, s), g)) : {Con{a, r} == Con{a, _} : Name()}
      {==}

def name.refl(k: Name()) -> {Lb.Name.cmp(k, k) == EQ{} : Cmp}:
  match k:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %Equal.sym(Cmp, U32.cmp(Sd.Byte.to_u32(b), Sd.Byte.to_u32(b)), EQ{}, Ord1.u32.refl(Sd.Byte.to_u32(b))) : {Ord.Cmp.or(_, u => Lb.Name.cmp(rest, rest)) == EQ{} : Cmp}
      name.refl(rest)

def name.flip(j: Name(), k: Name()) -> {Lb.Name.cmp(k, j) == Ord1.flip(Lb.Name.cmp(j, k)) : Cmp}:
  match j k:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{b, s}:
      {==}
    case Con{a, r} Nil{}:
      {==}
    case Con{+a, +r} Con{+b, +s}:
      %Equal.sym(Cmp, U32.cmp(Sd.Byte.to_u32(b), Sd.Byte.to_u32(a)), Ord1.flip(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b))), Ord1.u32.flip(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b))) :
        {Ord.Cmp.or(_, u => Lb.Name.cmp(s, r)) == Ord1.flip(Ord.Cmp.or(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), u => Lb.Name.cmp(r, s))) : Cmp}
      Ord1.or.flip(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), Lb.Name.cmp(r, s), Lb.Name.cmp(s, r), name.flip(r, s))

def u32.same.l(+a: U32, +b: U32, -c: U32, h: {U32.cmp(a, b) == EQ{} : Cmp}) -> {U32.cmp(a, c) == U32.cmp(b, c) : Cmp}:
  %Ord1.u32.eq(a, b, h) : {U32.cmp(a, c) == U32.cmp(_, c) : Cmp}
  {==}

def u32.same.r(+a: U32, +b: U32, -c: U32, h: {U32.cmp(a, b) == EQ{} : Cmp}) -> {U32.cmp(c, b) == U32.cmp(c, a) : Cmp}:
  %Ord1.u32.eq(a, b, h) : {U32.cmp(c, _) == U32.cmp(c, a) : Cmp}
  {==}

def name.trans(i: Name(), j: Name(), k: Name(), h: {Lb.Name.cmp(i, j) == LT{} : Cmp}, g: {Lb.Name.cmp(j, k) == LT{} : Cmp}) -> {Lb.Name.cmp(i, k) == LT{} : Cmp}:
  match i j k:
    case Nil{} _ Con{_, _}:
      {==}
    case Nil{} Nil{} Nil{}:
      h
    case Nil{} Con{_, _} Nil{}:
      Ord1.gt.lt({Lb.Name.cmp(Nil{}, Nil{}) == LT{} : Cmp}, g)
    case Con{a, r} Nil{} _:
      Ord1.gt.lt({Lb.Name.cmp(Con{a, r}, k) == LT{} : Cmp}, h)
    case Con{a, r} Con{_, _} Nil{}:
      Ord1.gt.lt({Lb.Name.cmp(Con{a, r}, Nil{}) == LT{} : Cmp}, g)
    case Con{+a, +r} Con{+b, +s} Con{+c, +t}:
      Ord1.or.trans(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), U32.cmp(Sd.Byte.to_u32(b), Sd.Byte.to_u32(c)), U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(c)), Lb.Name.cmp(r, s), Lb.Name.cmp(s, t), Lb.Name.cmp(r, t),
        x => y => Ord1.u32.trans(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b), Sd.Byte.to_u32(c), x, y),
        x => u32.same.l(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b), Sd.Byte.to_u32(c), x),
        x => u32.same.r(Sd.Byte.to_u32(b), Sd.Byte.to_u32(c), Sd.Byte.to_u32(a), x),
        x => y => name.trans(r, s, t, x, y), h, g)

def name.same.l(+a: Name(), +b: Name(), -c: Name(), h: {Lb.Name.cmp(a, b) == EQ{} : Cmp}) -> {Lb.Name.cmp(a, c) == Lb.Name.cmp(b, c) : Cmp}:
  %name.eq(a, b, h) : {Lb.Name.cmp(a, c) == Lb.Name.cmp(_, c) : Cmp}
  {==}

def name.same.r(+a: Name(), +b: Name(), -c: Name(), h: {Lb.Name.cmp(a, b) == EQ{} : Cmp}) -> {Lb.Name.cmp(c, b) == Lb.Name.cmp(c, a) : Cmp}:
  %name.eq(a, b, h) : {Lb.Name.cmp(c, _) == Lb.Name.cmp(c, a) : Cmp}
  {==}
