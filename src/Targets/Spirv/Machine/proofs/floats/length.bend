import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Shared/num/int.bend as I
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/word.bend as W
import ../../../Shader/proofs/meaning.bend as Me
import ../operand.bend as O
import ../../../../../Shared/proofs/lin.bend as Li
import ../../../../../Shared/proofs/u32_group.bend as Gr
import ./digits.bend as Dg
import ./nearest.bend as Ne
import ../../../../../Shared/proofs/nums.bend as Nu

# How many bits a word needs
# ==========================
#
# The machine joins the word with itself, shifted right by 1, 2, 4, 8 and 16 bits: then each bit
# from the highest one on is 1, and it counts these.

def Same(-n: Nat, -a: Word(n), -b: Word(n)) -> Data:
  {a == b : Word(n)}

# whether one of the first j bits is 1
def Any(j: Nat, n: Nat, w: Word(n)) -> Bool:
  match j n w:
    case 0n _ _:
      False{}
    case 1n+_ 0n WNil{}:
      False{}
    case 1n+i 1n+p WCon{b, t}:
      Bool.or(b, Any(i, p, t))

# each bit: whether it or one of the j - 1 bits after it is 1
def Fill(+j: Nat, n: Nat, +w: Word(n)) -> Word(n):
  match n w:
    case 0n WNil{}:
      WNil{}
    case 1n++p WCon{+b, +t}:
      WCon{Any(j, 1n+p, WCon{b, t}), Fill(j, p, t)}

def any.pad(j: Nat, n: Nat, w: Word(n)) -> {Any(j, 1n+n, Word.shr.pad(n, w)) == Any(j, n, w) : Bool}:
  match j n w:
    case 0n _ _:
      {==}
    case 1n 0n WNil{}:
      {==}
    case 2n+_ 0n WNil{}:
      {==}
    case 1n+i 1n+p WCon{+b, +t}:
      Equal.cong(Bool, Bool, x => Bool.or(b, x), Any(i, 1n+p, Word.shr.pad(p, t)), Any(i, p, t), any.pad(i, p, t))

def any.none(j: Nat) -> {Any(j, 0n, WNil{}) == False{} : Bool}:
  match j:
    case 0n:
      {==}
    case 1n+_:
      {==}

def any.one(j: Nat) -> {Any(j, 1n, WCon{False{}, WNil{}}) == False{} : Bool}:
  match j:
    case 0n:
      {==}
    case 1n+i:
      any.none(i)

def fill.pad(+j: Nat, n: Nat, w: Word(n)) -> Same(1n+n, Fill(j, 1n+n, Word.shr.pad(n, w)), Word.shr.pad(n, Fill(j, n, w))):
  match n w:
    case 0n WNil{}:
      W.con2.eq(0n, Any(j, 1n, WCon{False{}, WNil{}}), False{}, WNil{}, WNil{}, any.one(j), {==})
    case 1n++p WCon{+b, +t}:
      W.con2.eq(1n+p, Any(j, 2n+p, WCon{b, Word.shr.pad(p, t)}), Any(j, 1n+p, WCon{b, t}), Fill(j, 1n+p, Word.shr.pad(p, t)), Word.shr.pad(p, Fill(j, p, t)), any.pad(j, 1n+p, WCon{b, t}), fill.pad(j, p, t))

def fill.shr(+j: Nat, n: Nat, w: Word(n)) -> Same(n, Word.shr(n, Fill(j, n, w)), Fill(j, n, Word.shr(n, w))):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      Equal.sym(Word(1n+p), Fill(j, 1n+p, Word.shr.pad(p, t)), Word.shr.pad(p, Fill(j, p, t)), fill.pad(j, p, t))

def fill.shift(k: Nat, +j: Nat, +n: Nat, +w: Word(n)) -> Same(n, Sd.Word.shr_by(n, k, Fill(j, n, w)), Fill(j, n, Sd.Word.shr_by(n, k, w))):
  match k:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Word(n), Word.shr(n, Fill(j, n, w)), Fill(j, n, Word.shr(n, w)), fill.shr(j, n, w)) : Same(n, Sd.Word.shr_by(n, p, _), Fill(j, n, Sd.Word.shr_by(n, p, Word.shr(n, w))))
      fill.shift(p, j, n, Word.shr(n, w))

def or.assoc(n: Nat, a: Word(n), b: Word(n), c: Word(n)) -> Same(n, Word.or(n, Word.or(n, a, b), c), Word.or(n, a, Word.or(n, b, c))):
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +a} WCon{+y, +b} WCon{+z, +c}:
      W.con2.eq(p, Bool.or(Bool.or(x, y), z), Bool.or(x, Bool.or(y, z)), Word.or(p, Word.or(p, a, b), c), Word.or(p, a, Word.or(p, b, c)), Dg.or.assoc(x, y, z), or.assoc(p, a, b, c))

def fill.none(n: Nat, w: Word(n)) -> Same(n, Fill(0n, n, w), Word.zero(n)):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      W.con.eq(p, False{}, Fill(0n, p, t), Word.zero(p), fill.none(p, t))

def first.pad(+j: Nat, n: Nat, +b: Bool, w: Word(n)) -> Same(1n+n, Fill(1n+j, 1n+n, WCon{b, w}), Word.or(1n+n, WCon{b, w}, Word.shr.pad(n, Fill(j, n, w)))):
  match n w:
    case 0n WNil{}:
      %Equal.sym(Bool, Any(j, 0n, WNil{}), False{}, any.none(j)) : Same(1n, WCon{Bool.or(b, _), WNil{}}, WCon{Bool.or(b, False{}), WNil{}})
      {==}
    case 1n++p WCon{+c, +t}:
      W.con.eq(1n+p, Bool.or(b, Any(j, 1n+p, WCon{c, t})), Fill(1n+j, 1n+p, WCon{c, t}), Word.or(1n+p, WCon{c, t}, Word.shr.pad(p, Fill(j, p, t))), first.pad(j, p, c, t))

# the first bit, and the j bits after it
def first(+j: Nat, n: Nat, w: Word(n)) -> Same(n, Fill(1n+j, n, w), Word.or(n, w, Fill(j, n, Word.shr(n, w)))):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      %Equal.sym(Word(1n+p), Fill(j, 1n+p, Word.shr.pad(p, t)), Word.shr.pad(p, Fill(j, p, t)), fill.pad(j, p, t)) : Same(1n+p, Fill(1n+j, 1n+p, WCon{b, t}), Word.or(1n+p, WCon{b, t}, _))
      first.pad(j, p, b, t)

# the first a bits, and the b bits after them
def fill.add(a: Nat, +b: Nat, +n: Nat, +w: Word(n)) -> Same(n, Word.or(n, Fill(a, n, w), Fill(b, n, Sd.Word.shr_by(n, a, w))), Fill(Nat.add(a, b), n, w)):
  match a:
    case 0n:
      %Equal.sym(Word(n), Fill(0n, n, w), Word.zero(n), fill.none(n, w)) : Same(n, Word.or(n, _, Fill(b, n, w)), Fill(b, n, w))
      W.zero.or(n, Fill(b, n, w))
    case 1n++p:
      %Equal.sym(Word(n), Fill(1n+p, n, w), Word.or(n, w, Fill(p, n, Word.shr(n, w))), first(p, n, w)) : Same(n, Word.or(n, _, Fill(b, n, Sd.Word.shr_by(n, p, Word.shr(n, w)))), Fill(1n+Nat.add(p, b), n, w))
      %Equal.sym(Word(n), Fill(1n+Nat.add(p, b), n, w), Word.or(n, w, Fill(Nat.add(p, b), n, Word.shr(n, w))), first(Nat.add(p, b), n, w)) : Same(n, Word.or(n, Word.or(n, w, Fill(p, n, Word.shr(n, w))), Fill(b, n, Sd.Word.shr_by(n, p, Word.shr(n, w)))), _)
      %fill.add(p, b, n, Word.shr(n, w)) : Same(n, Word.or(n, Word.or(n, w, Fill(p, n, Word.shr(n, w))), Fill(b, n, Sd.Word.shr_by(n, p, Word.shr(n, w)))), Word.or(n, w, _))
      or.assoc(n, w, Fill(p, n, Word.shr(n, w)), Fill(b, n, Sd.Word.shr_by(n, p, Word.shr(n, w))))

def double(+a: Nat, +n: Nat, +w: Word(n)) -> Same(n, Word.or(n, Fill(a, n, w), Sd.Word.shr_by(n, a, Fill(a, n, w))), Fill(Nat.add(a, a), n, w)):
  %Equal.sym(Word(n), Sd.Word.shr_by(n, a, Fill(a, n, w)), Fill(a, n, Sd.Word.shr_by(n, a, w)), fill.shift(a, a, n, w)) : Same(n, Word.or(n, Fill(a, n, w), _), Fill(Nat.add(a, a), n, w))
  fill.add(a, a, n, w)

def fill.one(n: Nat, w: Word(n)) -> Same(n, Fill(1n, n, w), w):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      W.con2.eq(p, Bool.or(b, False{}), b, Fill(1n, p, t), t, K.or.f(b), fill.one(p, t))

# The count
# ---------

def any.yes(k: Nat, +j: Nat, +p: Nat, +n: Nat, +h: Dg.Top(k, n), l: Li.Le(1n+k, j), g: Li.Le(1n+k, p)) -> {Any(j, p, N.from(p, n)) == True{} : Bool}:
  match k j p:
    case _ 0n _:
      K.ff({False{} == True{} : Bool}, l)
    case _ 1n+_ 0n:
      K.ff({Any(j, 0n, N.from(0n, n)) == True{} : Bool}, g)
    case 0n 1n++i 1n++q:
      %Equal.sym(Word(1n+q), N.from(1n+q, n), WCon{Q.odd(n), N.from(q, Q.half(n))}, Q.from.half(n, q)) : {Any(1n+i, 1n+q, _) == True{} : Bool}
      %Equal.sym(Nat, n, 1n, h) : {Bool.or(Q.odd(_), Any(i, q, N.from(q, Q.half(_)))) == True{} : Bool}
      {==}
    case 1n++m 1n++i 1n++q:
      %Equal.sym(Word(1n+q), N.from(1n+q, n), WCon{Q.odd(n), N.from(q, Q.half(n))}, Q.from.half(n, q)) : {Any(1n+i, 1n+q, _) == True{} : Bool}
      %Equal.sym(Bool, Any(i, q, N.from(q, Q.half(n))), True{}, any.yes(m, i, q, Q.half(n), h, l, g)) : {Bool.or(Q.odd(n), _) == True{} : Bool}
      K.or.t(Q.odd(n))

def any.zero(j: Nat, p: Nat) -> {Any(j, p, Word.zero(p)) == False{} : Bool}:
  match j p:
    case 0n _:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+i 1n+q:
      any.zero(i, q)

def fill.zero(+j: Nat, p: Nat) -> Same(p, Fill(j, p, Word.zero(p)), Word.zero(p)):
  match p:
    case 0n:
      {==}
    case 1n++q:
      W.con2.eq(q, Any(j, 1n+q, Word.zero(1n+q)), False{}, Fill(j, q, Word.zero(q)), Word.zero(q), any.zero(j, 1n+q), fill.zero(j, q))

def count.zero(p: Nat) -> Same(p, I.Int.popcnt(p, Word.zero(p)), Word.zero(p)):
  match p:
    case 0n:
      {==}
    case 1n++q:
      %Equal.sym(Word(q), I.Int.popcnt(q, Word.zero(q)), Word.zero(q), count.zero(q)) : Same(1n+q, Word.shr.pad(q, _), Word.zero(1n+q))
      Q.pad1.zero(q)

def fits.self(m: Nat, p: Nat, h: Li.Le(m, p)) -> {N.fits(p, m) == True{} : Bool}:
  match m p:
    case 0n +p:
      N.eq.fits(p, 0n, N.to.zero(p))
    case 1n+_ 0n:
      K.ff({N.fits(0n, m) == True{} : Bool}, h)
    case 1n++m 1n++p:
      N.fits.le(1n+p, 1n+m, 1n+Nat.double(m), Li.le([m], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Unit{}, {==}), Q.fits.bit(True{}, m, p, fits.self(m, p, h)))

# the bits of the word n that are 1 when each bit has those after it
def count(k: Nat, +j: Nat, +p: Nat, +n: Nat, +h: Dg.Top(k, n), +l: Li.Le(1n+k, j), +g: Li.Le(1n+k, p)) -> Same(p, I.Int.popcnt(p, Fill(j, p, N.from(p, n))), N.from(p, 1n+k)):
  match k p:
    case _ 0n:
      K.ff(Same(0n, I.Int.popcnt(0n, Fill(j, 0n, N.from(0n, n))), N.from(0n, 1n+k)), g)
    case 0n 1n++q:
      %Equal.sym(Nat, n, 1n, h) : Same(1n+q, I.Int.popcnt(1n+q, Fill(j, 1n+q, N.from(1n+q, _))), N.from(1n+q, 1n))
      %Equal.sym(Bool, Any(j, 1n+q, WCon{True{}, Word.zero(q)}), True{}, any.yes(0n, j, 1n+q, 1n, {==}, l, g)) : Same(1n+q, I.Int.popcnt.if(q, _, I.Int.popcnt(q, Fill(j, q, Word.zero(q)))), N.from(1n+q, 1n))
      %Equal.sym(Word(q), Fill(j, q, Word.zero(q)), Word.zero(q), fill.zero(j, q)) : Same(1n+q, Word.inc(1n+q, Word.shr.pad(q, I.Int.popcnt(q, _))), N.from(1n+q, 1n))
      %Equal.sym(Word(q), I.Int.popcnt(q, Word.zero(q)), Word.zero(q), count.zero(q)) : Same(1n+q, Word.inc(1n+q, Word.shr.pad(q, _)), N.from(1n+q, 1n))
      Equal.cong(Word(1n+q), Word(1n+q), w => Word.inc(1n+q, w), Word.shr.pad(q, Word.zero(q)), Word.zero(1n+q), Q.pad1.zero(q))
    case 1n++m 1n++q:
      %Equal.sym(Word(1n+q), N.from(1n+q, n), WCon{Q.odd(n), N.from(q, Q.half(n))}, Q.from.half(n, q)) : Same(1n+q, I.Int.popcnt(1n+q, Fill(j, 1n+q, _)), N.from(1n+q, 2n+m))
      %Q.from.half(n, q) : Same(1n+q, I.Int.popcnt.if(q, Any(j, 1n+q, _), I.Int.popcnt(q, Fill(j, q, N.from(q, Q.half(n))))), N.from(1n+q, 2n+m))
      %Equal.sym(Bool, Any(j, 1n+q, N.from(1n+q, n)), True{}, any.yes(1n+m, j, 1n+q, n, h, l, g)) : Same(1n+q, I.Int.popcnt.if(q, _, I.Int.popcnt(q, Fill(j, q, N.from(q, Q.half(n))))), N.from(1n+q, 2n+m))
      %Equal.sym(Word(q), I.Int.popcnt(q, Fill(j, q, N.from(q, Q.half(n)))), N.from(q, 1n+m), count(m, j, q, Q.half(n), h, Li.le([m, j], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (l, Unit{}), {==}), g)) : Same(1n+q, Word.inc(1n+q, Word.shr.pad(q, _)), N.from(1n+q, 2n+m))
      %Equal.sym(Word(1n+q), Word.shr.pad(q, N.from(q, 1n+m)), N.from(1n+q, 1n+m), Q.pad1(1n+m, q, fits.self(1n+m, q, g))) : Same(1n+q, Word.inc(1n+q, _), N.from(1n+q, 2n+m))
      {==}

# In the machine
# --------------

def Join(+k: Nat, +x: U32) -> U32:
  U32.or(x, O.Right(x, k))

def Smear(x: U32) -> U32:
  Join(Nu.n16(), Join(8n, Join(4n, Join(2n, Join(1n, x)))))

def join(+k: Nat, +w: Word(Nu.n32())) -> {Join(k, U32{Fill(k, Nu.n32(), w)}) == U32{Fill(Nat.add(k, k), Nu.n32(), w)} : U32}:
  Equal.cong(Word(Nu.n32()), U32, v => U32{v}, Word.or(Nu.n32(), Fill(k, Nu.n32(), w), Sd.Word.shr_by(Nu.n32(), k, Fill(k, Nu.n32(), w))), Fill(Nat.add(k, k), Nu.n32(), w), double(k, Nu.n32(), w))

def smear(+w: Word(Nu.n32())) -> {Smear(U32{w}) == U32{Fill(Nu.n32(), Nu.n32(), w)} : U32}:
  %fill.one(Nu.n32(), w) : {Smear(U32{_}) == U32{Fill(Nu.n32(), Nu.n32(), w)} : U32}
  %Equal.sym(U32, Join(1n, U32{Fill(1n, Nu.n32(), w)}), U32{Fill(2n, Nu.n32(), w)}, join(1n, w)) : {Join(Nu.n16(), Join(8n, Join(4n, Join(2n, _)))) == U32{Fill(Nu.n32(), Nu.n32(), w)} : U32}
  %Equal.sym(U32, Join(2n, U32{Fill(2n, Nu.n32(), w)}), U32{Fill(4n, Nu.n32(), w)}, join(2n, w)) : {Join(Nu.n16(), Join(8n, Join(4n, _))) == U32{Fill(Nu.n32(), Nu.n32(), w)} : U32}
  %Equal.sym(U32, Join(4n, U32{Fill(4n, Nu.n32(), w)}), U32{Fill(8n, Nu.n32(), w)}, join(4n, w)) : {Join(Nu.n16(), Join(8n, _)) == U32{Fill(Nu.n32(), Nu.n32(), w)} : U32}
  %Equal.sym(U32, Join(8n, U32{Fill(8n, Nu.n32(), w)}), U32{Fill(Nu.n16(), Nu.n32(), w)}, join(8n, w)) : {Join(Nu.n16(), _) == U32{Fill(Nu.n32(), Nu.n32(), w)} : U32}
  join(Nu.n16(), w)

def Len(x: U32) -> U32:
  Me.Ones(Smear(x))

# FACT: a number of 1 + k digits needs 1 + k bits
def len(+k: Nat, +n: Nat, h: Dg.Top(k, n), +l: Li.Le(1n+k, Nu.n32())) -> {Len(Gr.U(n)) == Gr.U(1n+k) : U32}:
  %Equal.sym(U32, Smear(Gr.U(n)), U32{Fill(Nu.n32(), Nu.n32(), N.from(Nu.n32(), n))}, smear(N.from(Nu.n32(), n))) : {Me.Ones(_) == Gr.U(1n+k) : U32}
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, I.Int.popcnt(Nu.n32(), Fill(Nu.n32(), Nu.n32(), N.from(Nu.n32(), n))), N.from(Nu.n32(), 1n+k), count(k, Nu.n32(), Nu.n32(), n, h, l, l))
