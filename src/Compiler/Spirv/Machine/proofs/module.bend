import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/shared/proofs/tree.bend as T
import ../../../../Spirv/shared/decode.bend as De
import ../../../../Spirv/shared/valid.bend as Va
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../impl.bend as Ma
import ./ks.bend as Ks
import ./raws.bend as Rw
import ./tree.bend as Tf

# Validity of the machine module
# ==============================

# Nat and U32 arithmetic helpers
# ------------------------------

def nat.lt.trans(+a: Nat, +b: Nat, +c: Nat, hab: {Nat.is_lt(a, b) == True{} : Bool}, hbc: {Nat.is_lt(b, c) == True{} : Bool}) ->
  {Nat.is_lt(a, c) == True{} : Bool}:
  K.lt.le.lt(a, b, c, hab, K.lt.weak(b, c, hbc))

def nat.le.lt.lt(+a: Nat, +b: Nat, +c: Nat, hab: {Nat.is_le(a, b) == True{} : Bool}, hbc: {Nat.is_lt(b, c) == True{} : Bool}) ->
  {Nat.is_lt(a, c) == True{} : Bool}:
  K.le.lt(a, c, K.le.trans(1n+a, 1n+b, c, hab, K.lt.le(b, c, hbc)))

def nat.add.le.r(+a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.add(a, b)) == True{} : Bool}:
  %K.add.comm(b, a) : {Nat.is_le(b, _) == True{} : Bool}
  K.le.add(b, a)

def nat.le.mono.l(+a: Nat, +b: Nat, +c: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, c), Nat.add(b, c)) == True{} : Bool}:
  %K.add.comm(c, a) : {Nat.is_le(_, Nat.add(b, c)) == True{} : Bool}
  %K.add.comm(c, b) : {Nat.is_le(Nat.add(c, a), _) == True{} : Bool}
  K.le.mono(c, a, b, h)

def nat.lt.mono.r(a: Nat, +b: Nat, +c: Nat, h: {Nat.is_lt(b, c) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(a, b), Nat.add(a, c)) == True{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+p:
      nat.lt.mono.r(p, b, c, h)

def nat.lt.add(+a: Nat, +b: Nat, +c: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(a, Nat.add(b, c)) == True{} : Bool}:
  K.lt.le.lt(a, b, Nat.add(b, c), h, K.le.add(b, c))

def nat.lt.add.l(+a: Nat, +b: Nat, h: {Nat.is_lt(0n, b) == True{} : Bool}) ->
  {Nat.is_lt(a, Nat.add(a, b)) == True{} : Bool}:
  %K.add.zero(a) : {Nat.is_lt(_, Nat.add(a, b)) == True{} : Bool}
  nat.lt.mono.r(a, 0n, b, h)

def add.eq(+a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat, ha: {a1 == a2 : Nat}, hb: {b1 == b2 : Nat}) -> {Nat.add(a1, b1) == Nat.add(a2, b2) : Nat}:
  Equal.trans(Nat, Nat.add(a1, b1), Nat.add(a2, b1), Nat.add(a2, b2),
    Equal.cong(Nat, Nat, k => Nat.add(k, b1), a1, a2, ha), Equal.cong(Nat, Nat, k => Nat.add(a2, k), b1, b2, hb))

def u32.eq.nat(+a: Nat, +b: Nat, +fa: {N.fits(32n, a) == True{} : Bool}, +fb: {N.fits(32n, b) == True{} : Bool}) ->
  {U32.is_eq(U.U(a), U.U(b)) == Nat.is_eq(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(U.U(a), U.U(b)), Nat.cmp(a, b), U.cmp(a, b, fa, fb))

def u32.ne.of.lt(+a: Nat, +b: Nat, +fa: {N.fits(32n, a) == True{} : Bool}, +fb: {N.fits(32n, b) == True{} : Bool},
  hlt: {Nat.is_lt(a, b) == True{} : Bool}) -> {U32.is_eq(U.U(a), U.U(b)) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(U.U(a), U.U(b)), Nat.is_eq(a, b), False{}, u32.eq.nat(a, b, fa, fb), K.lt.ne(a, b, hlt))

def u32.ne.of.gt(+a: Nat, +b: Nat, +fa: {N.fits(32n, a) == True{} : Bool}, +fb: {N.fits(32n, b) == True{} : Bool},
  hlt: {Nat.is_lt(b, a) == True{} : Bool}) -> {U32.is_eq(U.U(a), U.U(b)) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(U.U(a), U.U(b)), Nat.is_eq(a, b), False{}, u32.eq.nat(a, b, fa, fb),
    Rw.nat.ne.sym(Nat.is_eq(a, b), a, b, {==}, K.lt.ne(b, a, hlt)))

def u32.lt.true(+a: Nat, +b: Nat, +fa: {N.fits(32n, a) == True{} : Bool}, +fb: {N.fits(32n, b) == True{} : Bool},
  hlt: {Nat.is_lt(a, b) == True{} : Bool}) -> {U32.is_lt(U.U(a), U.U(b)) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(U.U(a), U.U(b)), Nat.is_lt(a, b), True{}, U321.lt.nat(a, b, fa, fb), hlt)

def u32.add1(+n: Nat) -> {U32.add(U.U(n), 1) == U.U(1n+n) : U32}:
  Equal.trans(U32, U32.add(U.U(n), U.U(1n)), U.U(Nat.add(n, 1n)), U.U(1n+n),
    U.add(n, 1n), Equal.cong(Nat, U32, k => U.U(k), Nat.add(n, 1n), 1n+n,
      Equal.trans(Nat, Nat.add(n, 1n), 1n+Nat.add(n, 0n), 1n+n, K.add.succ(n, 0n), Equal.cong(Nat, Nat, k => 1n+k, Nat.add(n, 0n), n, K.add.zero(n)))))

def u32.add2(+n: Nat) -> {U32.add(U.U(n), 2) == U.U(2n+n) : U32}:
  Equal.trans(U32, U32.add(U.U(n), U.U(2n)), U.U(Nat.add(n, 2n)), U.U(2n+n),
    U.add(n, 2n), Equal.cong(Nat, U32, k => U.U(k), Nat.add(n, 2n), 2n+n,
      Equal.trans(Nat, Nat.add(n, 2n), 1n+Nat.add(n, 1n), 2n+n, K.add.succ(n, 1n),
        Equal.cong(Nat, Nat, k => 1n+k, Nat.add(n, 1n), 1n+n,
          Equal.trans(Nat, Nat.add(n, 1n), 1n+Nat.add(n, 0n), 1n+n, K.add.succ(n, 0n), Equal.cong(Nat, Nat, k => 1n+k, Nat.add(n, 0n), n, K.add.zero(n)))))))

def u32.add3(+n: Nat) -> {U32.add(U.U(n), 3) == U.U(3n+n) : U32}:
  Equal.trans(U32, U32.add(U.U(n), U.U(3n)), U.U(Nat.add(n, 3n)), U.U(3n+n),
    U.add(n, 3n), Equal.cong(Nat, U32, k => U.U(k), Nat.add(n, 3n), 3n+n,
      Equal.trans(Nat, Nat.add(n, 3n), 1n+Nat.add(n, 2n), 3n+n, K.add.succ(n, 2n),
        Equal.cong(Nat, Nat, k => 1n+k, Nat.add(n, 2n), 2n+n,
          Equal.trans(Nat, Nat.add(n, 2n), 1n+Nat.add(n, 1n), 2n+n, K.add.succ(n, 1n),
            Equal.cong(Nat, Nat, k => 1n+k, Nat.add(n, 1n), 1n+n,
              Equal.trans(Nat, Nat.add(n, 1n), 1n+Nat.add(n, 0n), 1n+n, K.add.succ(n, 0n), Equal.cong(Nat, Nat, k => 1n+k, Nat.add(n, 0n), n, K.add.zero(n)))))))))

def u32.add4(+n: Nat) -> {U32.add(U.U(n), 4) == U.U(4n+n) : U32}:
  Equal.trans(U32, U32.add(U.U(n), U.U(4n)), U.U(Nat.add(n, 4n)), U.U(4n+n),
    U.add(n, 4n), Equal.cong(Nat, U32, k => U.U(k), Nat.add(n, 4n), 4n+n,
      Equal.trans(Nat, Nat.add(n, 4n), 1n+Nat.add(n, 3n), 4n+n, K.add.succ(n, 3n),
        Equal.cong(Nat, Nat, k => 1n+k, Nat.add(n, 3n), 3n+n,
          Equal.trans(Nat, Nat.add(n, 3n), 1n+Nat.add(n, 2n), 3n+n, K.add.succ(n, 2n),
            Equal.cong(Nat, Nat, k => 1n+k, Nat.add(n, 2n), 2n+n,
              Equal.trans(Nat, Nat.add(n, 2n), 1n+Nat.add(n, 1n), 2n+n, K.add.succ(n, 1n),
                Equal.cong(Nat, Nat, k => 1n+k, Nat.add(n, 1n), 1n+n,
                  Equal.trans(Nat, Nat.add(n, 1n), 1n+Nat.add(n, 0n), 1n+n, K.add.succ(n, 0n), Equal.cong(Nat, Nat, k => 1n+k, Nat.add(n, 0n), n, K.add.zero(n)))))))))))

def word.low.pad(d: Nat, +k: Nat, w: Word(d)) -> {Sd.Word.low(d, k, Sd.Word.pad(d, k, w)) == w : Word(d)}:
  match d w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{b, r}, Sd.Word.low(p, k, Sd.Word.pad(p, k, t)), t, word.low.pad(p, k, t))

def Range(len: Nat, +lo: Nat) -> List<&2, U32>:
  match len:
    case 0n:
      Nil{}
    case 1n+p:
      Con{U.U(lo), Range(p, 1n+lo)}

def numbers.less.range(len: Nat, +lo: Nat, +x: Nat,
  +hx: {Nat.is_lt(x, lo) == True{} : Bool},
  +hf: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}) ->
  {Va.Numbers.less(Range(len, lo), U.U(x)) == Range(len, lo) : List<&2, U32>}:
  match len:
    case 0n:
      {==}
    case 1n++p:
      +flo = N.fits.le(32n, lo, Nat.add(lo, 1n+p), K.le.add(lo, 1n+p), hf)
      +fx = N.fits.le(32n, x, lo, K.lt.weak(x, lo, hx), flo)
      +ne = u32.ne.of.gt(lo, x, flo, fx, hx)
      +hf2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; hf)
      %Equal.sym(Bool, U32.is_eq(U.U(lo), U.U(x)), False{}, ne) :
        {Va.Numbers.con(_, U.U(lo), Va.Numbers.less(Range(p, 1n+lo), U.U(x))) == Con{U.U(lo), Range(p, 1n+lo)} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, xs => Con{U.U(lo), xs},
        Va.Numbers.less(Range(p, 1n+lo), U.U(x)), Range(p, 1n+lo), numbers.less.range(p, 1n+lo, x, K.lt.succ(x, lo, hx), hf2))

def numbers.once.range(len: Nat, +lo: Nat, +hf: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}) ->
  {Va.Numbers.once(Range(len, lo)) == Range(len, lo) : List<&2, U32>}:
  match len:
    case 0n:
      {==}
    case 1n++p:
      +hf2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; hf)
      +ih = numbers.once.range(p, 1n+lo, hf2)
      Equal.cong(List<&2, U32>, List<&2, U32>, xs => Con{U.U(lo), xs},
        Va.Numbers.less(Va.Numbers.once(Range(p, 1n+lo)), U.U(lo)), Range(p, 1n+lo),
        Equal.trans(List<&2, U32>, Va.Numbers.less(Va.Numbers.once(Range(p, 1n+lo)), U.U(lo)),
          Va.Numbers.less(Range(p, 1n+lo), U.U(lo)), Range(p, 1n+lo),
          Equal.cong(List<&2, U32>, List<&2, U32>, xs => Va.Numbers.less(xs, U.U(lo)), Va.Numbers.once(Range(p, 1n+lo)), Range(p, 1n+lo), ih),
          numbers.less.range(p, 1n+lo, lo, Rw.nat.lt.succ(lo), hf2)))

def numbers.distinct.range(+len: Nat, +lo: Nat, +hf: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}) ->
  {Va.Numbers.are_distinct(Range(len, lo)) == True{} : Bool}:
  %Equal.sym(List<&2, U32>, Va.Numbers.once(Range(len, lo)), Range(len, lo), numbers.once.range(len, lo, hf)) :
    {Nat.is_eq(List.length(&2, U32, Range(len, lo)), List.length(&2, U32, _)) == True{} : Bool}
  K.eq.refl(List.length(&2, U32, Range(len, lo)))

# Exact id sizes of expressions and code
# --------------------------------------

def Bin.size(is_test: Bool) -> Nat:
  match is_test:
    case True{}:
      2n
    case False{}:
      1n

def Exp.size(e: Sh.Exp) -> Nat:
  match e:
    case Sh.Exp.k{_}:
      0n
    case Sh.Exp.var{_}:
      1n
    case Sh.Exp.at{_, i}:
      2n+Exp.size(i)
    case Sh.Exp.op{o, x, y}:
      Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))
    case Sh.Exp.ones{x}:
      1n+Exp.size(x)
    case Sh.Exp.pick{c, x, y}:
      Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))
    case Sh.Exp.lane{}:
      2n

def Cases.len(cs: Sh.Code) -> Nat:
  match cs:
    case Sh.Code.case{_, rest}:
      1n+Cases.len(rest)
    case _:
      0n

def Code.size(c: Sh.Code) -> Nat:
  match c:
    case Sh.Code.end{}:
      0n
    case Sh.Code.set{_, e, d}:
      Nat.add(Exp.size(e), Code.size(d))
    case Sh.Code.put{_, i, e, d}:
      Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))
    case Sh.Code.if{t, a, b, d}:
      Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d))))
    case Sh.Code.switch{e, +cs, d}:
      Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d))))
    case Sh.Code.case{a, cs}:
      Nat.add(Code.size(a), Code.size(cs))

def Shader.size(a: Sh.Code, t: Sh.Exp, b: Sh.Code, c: Sh.Code) -> Nat:
  Nat.add(121n, Nat.add(Code.size(a), 5n+Nat.add(Exp.size(t), Nat.add(Code.size(b), Code.size(c)))))

def bin.next.size(is_test: Bool, +ny: Nat) ->
  {Tt.Bin.next(is_test, U.U(ny)) == U.U(Nat.add(ny, Bin.size(is_test))) : U32}:
  match is_test:
    case True{}:
      Equal.cong(Nat, U32, k => U.U(k), 2n+ny, Nat.add(ny, 2n),
        Equal.sym(Nat, Nat.add(ny, 2n), 2n+ny, Equal.trans(Nat, Nat.add(ny, 2n), 1n+Nat.add(ny, 1n), 2n+ny, K.add.succ(ny, 1n),
          Equal.cong(Nat, Nat, k => 1n+k, Nat.add(ny, 1n), 1n+ny, Equal.trans(Nat, Nat.add(ny, 1n), 1n+Nat.add(ny, 0n), 1n+ny, K.add.succ(ny, 0n), Equal.cong(Nat, Nat, k => 1n+k, Nat.add(ny, 0n), ny, K.add.zero(ny)))))))
    case False{}:
      Equal.cong(Nat, U32, k => U.U(k), 1n+ny, Nat.add(ny, 1n),
        Equal.sym(Nat, Nat.add(ny, 1n), 1n+ny, Equal.trans(Nat, Nat.add(ny, 1n), 1n+Nat.add(ny, 0n), 1n+ny, K.add.succ(ny, 0n), Equal.cong(Nat, Nat, k => 1n+k, Nat.add(ny, 0n), ny, K.add.zero(ny)))))

def exp.next.size(e: Sh.Exp, +n: Nat) -> {Tt.Exp.next(e, U.U(n)) == U.U(Nat.add(n, Exp.size(e))) : U32}:
  match e:
    case Sh.Exp.k{_}:
      Equal.cong(Nat, U32, k => U.U(k), n, Nat.add(n, 0n), Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)))
    case Sh.Exp.var{_}:
      Equal.cong(Nat, U32, k => U.U(k), 1n+n, Nat.add(n, 1n),
        Equal.sym(Nat, Nat.add(n, 1n), 1n+n, Equal.trans(Nat, Nat.add(n, 1n), 1n+Nat.add(n, 0n), 1n+n, K.add.succ(n, 0n), Equal.cong(Nat, Nat, k => 1n+k, Nat.add(n, 0n), n, K.add.zero(n)))))
    case Sh.Exp.at{_, +i}:
      Equal.trans(U32, U32.inc(U32.inc(Tt.Exp.next(i, U.U(n)))), U.U(2n+Nat.add(n, Exp.size(i))), U.U(Nat.add(n, 2n+Exp.size(i))),
        Equal.cong(U32, U32, z => U32.inc(U32.inc(z)), Tt.Exp.next(i, U.U(n)), U.U(Nat.add(n, Exp.size(i))), exp.next.size(i, n)),
        Equal.cong(Nat, U32, k => U.U(k), 2n+Nat.add(n, Exp.size(i)), Nat.add(n, 2n+Exp.size(i)),
          Equal.sym(Nat, Nat.add(n, 2n+Exp.size(i)), 2n+Nat.add(n, Exp.size(i)),
            Equal.trans(Nat, Nat.add(n, 2n+Exp.size(i)), 1n+Nat.add(n, 1n+Exp.size(i)), 2n+Nat.add(n, Exp.size(i)),
              K.add.succ(n, 1n+Exp.size(i)), Equal.cong(Nat, Nat, k => 1n+k, Nat.add(n, 1n+Exp.size(i)), 1n+Nat.add(n, Exp.size(i)), K.add.succ(n, Exp.size(i)))))))
    case Sh.Exp.op{+o, +x, +y}:
      +nx = Nat.add(n, Exp.size(x))
      +ny = Nat.add(nx, Exp.size(y))
      +hy : {Tt.Exp.next(y, Tt.Exp.next(x, U.U(n))) == U.U(ny) : U32} =
        Equal.trans(U32, Tt.Exp.next(y, Tt.Exp.next(x, U.U(n))), Tt.Exp.next(y, U.U(nx)), U.U(ny),
          Equal.cong(U32, U32, z => Tt.Exp.next(y, z), Tt.Exp.next(x, U.U(n)), U.U(nx), exp.next.size(x, n)),
          exp.next.size(y, nx))
      Equal.trans(U32,
        Tt.Bin.next(Sh.Bin.is_test(o), Tt.Exp.next(y, Tt.Exp.next(x, U.U(n)))),
        Tt.Bin.next(Sh.Bin.is_test(o), U.U(ny)),
        U.U(Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o)))))),
        Equal.cong(U32, U32, z => Tt.Bin.next(Sh.Bin.is_test(o), z), Tt.Exp.next(y, Tt.Exp.next(x, U.U(n))), U.U(ny), hy),
        Equal.trans(U32, Tt.Bin.next(Sh.Bin.is_test(o), U.U(ny)),
          U.U(Nat.add(ny, Bin.size(Sh.Bin.is_test(o)))),
          U.U(Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o)))))),
          bin.next.size(Sh.Bin.is_test(o), ny),
          Equal.cong(Nat, U32, k => U.U(k), Nat.add(ny, Bin.size(Sh.Bin.is_test(o))),
            Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))),
            Equal.trans(Nat, Nat.add(Nat.add(nx, Exp.size(y)), Bin.size(Sh.Bin.is_test(o))),
              Nat.add(nx, Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o)))),
              Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))),
              K.add.assoc(nx, Exp.size(y), Bin.size(Sh.Bin.is_test(o))),
              K.add.assoc(n, Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))))))
    case Sh.Exp.ones{+x}:
      Equal.trans(U32, U32.inc(Tt.Exp.next(x, U.U(n))), U.U(1n+Nat.add(n, Exp.size(x))), U.U(Nat.add(n, 1n+Exp.size(x))),
        Equal.cong(U32, U32, z => U32.inc(z), Tt.Exp.next(x, U.U(n)), U.U(Nat.add(n, Exp.size(x))), exp.next.size(x, n)),
        Equal.cong(Nat, U32, k => U.U(k), 1n+Nat.add(n, Exp.size(x)), Nat.add(n, 1n+Exp.size(x)), Equal.sym(Nat, Nat.add(n, 1n+Exp.size(x)), 1n+Nat.add(n, Exp.size(x)), K.add.succ(n, Exp.size(x)))))
    case Sh.Exp.pick{+c, +x, +y}:
      +nc = Nat.add(n, Exp.size(c))
      +nx = Nat.add(1n+nc, Exp.size(x))
      +ny = Nat.add(nx, Exp.size(y))
      +hx : {Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n)))) == U.U(nx) : U32} =
        Equal.trans(U32, Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n)))), Tt.Exp.next(x, U.U(1n+nc)), U.U(nx),
          Equal.cong(U32, U32, z => Tt.Exp.next(x, U32.inc(z)), Tt.Exp.next(c, U.U(n)), U.U(nc), exp.next.size(c, n)),
          exp.next.size(x, 1n+nc))
      +hy : {Tt.Exp.next(y, Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n))))) == U.U(ny) : U32} =
        Equal.trans(U32, Tt.Exp.next(y, Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n))))), Tt.Exp.next(y, U.U(nx)), U.U(ny),
          Equal.cong(U32, U32, z => Tt.Exp.next(y, z), Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n)))), U.U(nx), hx),
          exp.next.size(y, nx))
      +eq_n : {1n+ny == Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))) : Nat} =
        Equal.trans(Nat, 1n+Nat.add(nx, Exp.size(y)), Nat.add(nx, 1n+Exp.size(y)), Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
          Equal.sym(Nat, Nat.add(nx, 1n+Exp.size(y)), 1n+Nat.add(nx, Exp.size(y)), K.add.succ(nx, Exp.size(y))),
          Equal.trans(Nat, Nat.add(Nat.add(1n+nc, Exp.size(x)), 1n+Exp.size(y)),
            1n+Nat.add(nc, Nat.add(Exp.size(x), 1n+Exp.size(y))),
            Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
            K.add.assoc(1n+nc, Exp.size(x), 1n+Exp.size(y)),
            Equal.trans(Nat, 1n+Nat.add(nc, Nat.add(Exp.size(x), 1n+Exp.size(y))),
              Nat.add(nc, 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))),
              Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
              Equal.sym(Nat, Nat.add(nc, 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))), 1n+Nat.add(nc, Nat.add(Exp.size(x), 1n+Exp.size(y))), K.add.succ(nc, Nat.add(Exp.size(x), 1n+Exp.size(y)))),
              K.add.assoc(n, Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))))))
      Equal.trans(U32, U32.inc(Tt.Exp.next(y, Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n)))))), U.U(1n+ny),
        U.U(Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))))),
        Equal.cong(U32, U32, z => U32.inc(z), Tt.Exp.next(y, Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n))))), U.U(ny), hy),
        Equal.cong(Nat, U32, k => U.U(k), 1n+ny, Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))), eq_n))
    case Sh.Exp.lane{}:
      Equal.cong(Nat, U32, k => U.U(k), 2n+n, Nat.add(n, 2n),
        Equal.sym(Nat, Nat.add(n, 2n), 2n+n, Equal.trans(Nat, Nat.add(n, 2n), 1n+Nat.add(n, 1n), 2n+n, K.add.succ(n, 1n),
          Equal.cong(Nat, Nat, k => 1n+k, Nat.add(n, 1n), 1n+n, Equal.trans(Nat, Nat.add(n, 1n), 1n+Nat.add(n, 0n), 1n+n, K.add.succ(n, 0n), Equal.cong(Nat, Nat, k => 1n+k, Nat.add(n, 0n), n, K.add.zero(n)))))))

def cases.count.len(cs: Sh.Code, +n: Nat) -> {Tt.Cases.count(cs, U.U(n)) == U.U(Nat.add(n, Cases.len(cs))) : U32}:
  match cs:
    case Sh.Code.case{_, +rest}:
      Equal.trans(U32, Tt.Cases.count(rest, U.U(1n+n)), U.U(Nat.add(1n+n, Cases.len(rest))), U.U(Nat.add(n, 1n+Cases.len(rest))),
        cases.count.len(rest, 1n+n),
        Equal.cong(Nat, U32, k => U.U(k), 1n+Nat.add(n, Cases.len(rest)), Nat.add(n, 1n+Cases.len(rest)), Equal.sym(Nat, Nat.add(n, 1n+Cases.len(rest)), 1n+Nat.add(n, Cases.len(rest)), K.add.succ(n, Cases.len(rest)))))
    case Sh.Code.end{}:
      Equal.cong(Nat, U32, k => U.U(k), n, Nat.add(n, 0n), Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)))
    case Sh.Code.set{_, _, _}:
      Equal.cong(Nat, U32, k => U.U(k), n, Nat.add(n, 0n), Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)))
    case Sh.Code.put{_, _, _, _}:
      Equal.cong(Nat, U32, k => U.U(k), n, Nat.add(n, 0n), Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)))
    case Sh.Code.if{_, _, _, _}:
      Equal.cong(Nat, U32, k => U.U(k), n, Nat.add(n, 0n), Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)))
    case Sh.Code.switch{_, _, _}:
      Equal.cong(Nat, U32, k => U.U(k), n, Nat.add(n, 0n), Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)))

def code.next.size(c: Sh.Code, +n: Nat) -> {Tt.Code.next(c, U.U(n)) == U.U(Nat.add(n, Code.size(c))) : U32}:
  match c:
    case Sh.Code.end{}:
      Equal.cong(Nat, U32, k => U.U(k), n, Nat.add(n, 0n), Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)))
    case Sh.Code.set{_, +e, +d}:
      +ne = Nat.add(n, Exp.size(e))
      Equal.trans(U32, Tt.Code.next(d, Tt.Exp.next(e, U.U(n))), Tt.Code.next(d, U.U(ne)), U.U(Nat.add(n, Nat.add(Exp.size(e), Code.size(d)))),
        Equal.cong(U32, U32, z => Tt.Code.next(d, z), Tt.Exp.next(e, U.U(n)), U.U(ne), exp.next.size(e, n)),
        Equal.trans(U32, Tt.Code.next(d, U.U(ne)), U.U(Nat.add(ne, Code.size(d))), U.U(Nat.add(n, Nat.add(Exp.size(e), Code.size(d)))),
          code.next.size(d, ne), Equal.cong(Nat, U32, k => U.U(k), Nat.add(ne, Code.size(d)), Nat.add(n, Nat.add(Exp.size(e), Code.size(d))), K.add.assoc(n, Exp.size(e), Code.size(d)))))
    case Sh.Code.put{_, +i, +e, +d}:
      +ni = Nat.add(n, Exp.size(i))
      +ne = Nat.add(ni, Exp.size(e))
      +he : {Tt.Exp.next(e, Tt.Exp.next(i, U.U(n))) == U.U(ne) : U32} =
        Equal.trans(U32, Tt.Exp.next(e, Tt.Exp.next(i, U.U(n))), Tt.Exp.next(e, U.U(ni)), U.U(ne),
          Equal.cong(U32, U32, z => Tt.Exp.next(e, z), Tt.Exp.next(i, U.U(n)), U.U(ni), exp.next.size(i, n)), exp.next.size(e, ni))
      +eq_n : {Nat.add(1n+ne, Code.size(d)) == Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))) : Nat} =
        Equal.trans(Nat, 1n+Nat.add(ne, Code.size(d)), Nat.add(ne, 1n+Code.size(d)), Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))),
          Equal.sym(Nat, Nat.add(ne, 1n+Code.size(d)), 1n+Nat.add(ne, Code.size(d)), K.add.succ(ne, Code.size(d))),
          Equal.trans(Nat, Nat.add(Nat.add(ni, Exp.size(e)), 1n+Code.size(d)), Nat.add(ni, Nat.add(Exp.size(e), 1n+Code.size(d))),
            Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))),
            K.add.assoc(ni, Exp.size(e), 1n+Code.size(d)), K.add.assoc(n, Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))))
      Equal.trans(U32, Tt.Code.next(d, U32.inc(Tt.Exp.next(e, Tt.Exp.next(i, U.U(n))))), Tt.Code.next(d, U.U(1n+ne)),
        U.U(Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d))))),
        Equal.cong(U32, U32, z => Tt.Code.next(d, U32.inc(z)), Tt.Exp.next(e, Tt.Exp.next(i, U.U(n))), U.U(ne), he),
        Equal.trans(U32, Tt.Code.next(d, U.U(1n+ne)), U.U(Nat.add(1n+ne, Code.size(d))),
          U.U(Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d))))),
          code.next.size(d, 1n+ne), Equal.cong(Nat, U32, k => U.U(k), Nat.add(1n+ne, Code.size(d)), Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))), eq_n)))
    case Sh.Code.if{+t, +a, +b, +d}:
      +l = Nat.add(n, Exp.size(t))
      +na : Nat = 4n+l
      +nb = Nat.add(na, Code.size(a))
      +nd = Nat.add(nb, Code.size(b))
      +hl : {U32.add(Tt.Exp.next(t, U.U(n)), 4) == U.U(na) : U32} =
        Equal.trans(U32, U32.add(Tt.Exp.next(t, U.U(n)), 4), U32.add(U.U(l), 4), U.U(na),
          Equal.cong(U32, U32, z => U32.add(z, 4), Tt.Exp.next(t, U.U(n)), U.U(l), exp.next.size(t, n)), u32.add4(l))
      +ha : {Tt.Code.next(a, U32.add(Tt.Exp.next(t, U.U(n)), 4)) == U.U(nb) : U32} =
        Equal.trans(U32, Tt.Code.next(a, U32.add(Tt.Exp.next(t, U.U(n)), 4)), Tt.Code.next(a, U.U(na)), U.U(nb),
          Equal.cong(U32, U32, z => Tt.Code.next(a, z), U32.add(Tt.Exp.next(t, U.U(n)), 4), U.U(na), hl), code.next.size(a, na))
      +hb : {Tt.Code.next(b, Tt.Code.next(a, U32.add(Tt.Exp.next(t, U.U(n)), 4))) == U.U(nd) : U32} =
        Equal.trans(U32, Tt.Code.next(b, Tt.Code.next(a, U32.add(Tt.Exp.next(t, U.U(n)), 4))), Tt.Code.next(b, U.U(nb)), U.U(nd),
          Equal.cong(U32, U32, z => Tt.Code.next(b, z), Tt.Code.next(a, U32.add(Tt.Exp.next(t, U.U(n)), 4)), U.U(nb), ha), code.next.size(b, nb))
      +s_abd = Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d)))
      +eq_4 : {4n+Nat.add(l, s_abd) == Nat.add(l, 4n+s_abd) : Nat} =
        Equal.sym(Nat, Nat.add(l, 4n+s_abd), 4n+Nat.add(l, s_abd),
          Equal.trans(Nat, Nat.add(l, 4n+s_abd), 1n+Nat.add(l, 3n+s_abd), 4n+Nat.add(l, s_abd), K.add.succ(l, 3n+s_abd),
            Equal.cong(Nat, Nat, k => 1n+k, Nat.add(l, 3n+s_abd), 3n+Nat.add(l, s_abd),
              Equal.trans(Nat, Nat.add(l, 3n+s_abd), 1n+Nat.add(l, 2n+s_abd), 3n+Nat.add(l, s_abd), K.add.succ(l, 2n+s_abd),
                Equal.cong(Nat, Nat, k => 1n+k, Nat.add(l, 2n+s_abd), 2n+Nat.add(l, s_abd),
                  Equal.trans(Nat, Nat.add(l, 2n+s_abd), 1n+Nat.add(l, 1n+s_abd), 2n+Nat.add(l, s_abd), K.add.succ(l, 1n+s_abd),
                    Equal.cong(Nat, Nat, k => 1n+k, Nat.add(l, 1n+s_abd), 1n+Nat.add(l, s_abd), K.add.succ(l, s_abd))))))))
      +eq_n : {Nat.add(nd, Code.size(d)) == Nat.add(n, Nat.add(Exp.size(t), 4n+s_abd)) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(nb, Code.size(b)), Code.size(d)), Nat.add(nb, Nat.add(Code.size(b), Code.size(d))),
          Nat.add(n, Nat.add(Exp.size(t), 4n+s_abd)),
          K.add.assoc(nb, Code.size(b), Code.size(d)),
          Equal.trans(Nat, Nat.add(Nat.add(4n+l, Code.size(a)), Nat.add(Code.size(b), Code.size(d))), 4n+Nat.add(l, s_abd),
            Nat.add(n, Nat.add(Exp.size(t), 4n+s_abd)),
            K.add.assoc(4n+l, Code.size(a), Nat.add(Code.size(b), Code.size(d))),
            Equal.trans(Nat, 4n+Nat.add(l, s_abd), Nat.add(l, 4n+s_abd), Nat.add(n, Nat.add(Exp.size(t), 4n+s_abd)),
              eq_4, K.add.assoc(n, Exp.size(t), 4n+s_abd))))
      Equal.trans(U32, Tt.Code.next(d, Tt.Code.next(b, Tt.Code.next(a, U32.add(Tt.Exp.next(t, U.U(n)), 4)))), Tt.Code.next(d, U.U(nd)),
        U.U(Nat.add(n, Nat.add(Exp.size(t), 4n+s_abd))),
        Equal.cong(U32, U32, z => Tt.Code.next(d, z), Tt.Code.next(b, Tt.Code.next(a, U32.add(Tt.Exp.next(t, U.U(n)), 4))), U.U(nd), hb),
        Equal.trans(U32, Tt.Code.next(d, U.U(nd)), U.U(Nat.add(nd, Code.size(d))), U.U(Nat.add(n, Nat.add(Exp.size(t), 4n+s_abd))),
          code.next.size(d, nd), Equal.cong(Nat, U32, k => U.U(k), Nat.add(nd, Code.size(d)), Nat.add(n, Nat.add(Exp.size(t), 4n+s_abd)), eq_n)))
    case Sh.Code.switch{+e, +cs, +d}:
      +l = Nat.add(n, Exp.size(e))
      +na = Nat.add(1n+l, Cases.len(cs))
      +nd = Nat.add(na, Code.size(cs))
      +hna : {Tt.Cases.count(cs, U32.inc(Tt.Exp.next(e, U.U(n)))) == U.U(na) : U32} =
        Equal.trans(U32, Tt.Cases.count(cs, U32.inc(Tt.Exp.next(e, U.U(n)))), Tt.Cases.count(cs, U.U(1n+l)), U.U(na),
          Equal.cong(U32, U32, z => Tt.Cases.count(cs, U32.inc(z)), Tt.Exp.next(e, U.U(n)), U.U(l), exp.next.size(e, n)), cases.count.len(cs, 1n+l))
      +hnd : {Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(Tt.Exp.next(e, U.U(n))))) == U.U(nd) : U32} =
        Equal.trans(U32, Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(Tt.Exp.next(e, U.U(n))))), Tt.Code.next(cs, U.U(na)), U.U(nd),
          Equal.cong(U32, U32, z => Tt.Code.next(cs, z), Tt.Cases.count(cs, U32.inc(Tt.Exp.next(e, U.U(n)))), U.U(na), hna), code.next.size(cs, na))
      +s_cd = Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)))
      +eq_n : {Nat.add(nd, Code.size(d)) == Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(na, Code.size(cs)), Code.size(d)), Nat.add(na, Nat.add(Code.size(cs), Code.size(d))),
          Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)),
          K.add.assoc(na, Code.size(cs), Code.size(d)),
          Equal.trans(Nat, Nat.add(Nat.add(1n+l, Cases.len(cs)), Nat.add(Code.size(cs), Code.size(d))), 1n+Nat.add(l, s_cd),
            Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)),
            K.add.assoc(1n+l, Cases.len(cs), Nat.add(Code.size(cs), Code.size(d))),
            Equal.trans(Nat, 1n+Nat.add(l, s_cd), Nat.add(l, 1n+s_cd), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)),
              Equal.sym(Nat, Nat.add(l, 1n+s_cd), 1n+Nat.add(l, s_cd), K.add.succ(l, s_cd)),
              K.add.assoc(n, Exp.size(e), 1n+s_cd))))
      Equal.trans(U32, Tt.Code.next(d, Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(Tt.Exp.next(e, U.U(n)))))), Tt.Code.next(d, U.U(nd)),
        U.U(Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd))),
        Equal.cong(U32, U32, z => Tt.Code.next(d, z), Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(Tt.Exp.next(e, U.U(n))))), U.U(nd), hnd),
        Equal.trans(U32, Tt.Code.next(d, U.U(nd)), U.U(Nat.add(nd, Code.size(d))), U.U(Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd))),
          code.next.size(d, nd), Equal.cong(Nat, U32, k => U.U(k), Nat.add(nd, Code.size(d)), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)), eq_n)))
    case Sh.Code.case{+a, +cs}:
      +na = Nat.add(n, Code.size(a))
      Equal.trans(U32, Tt.Code.next(cs, Tt.Code.next(a, U.U(n))), Tt.Code.next(cs, U.U(na)), U.U(Nat.add(n, Nat.add(Code.size(a), Code.size(cs)))),
        Equal.cong(U32, U32, z => Tt.Code.next(cs, z), Tt.Code.next(a, U.U(n)), U.U(na), code.next.size(a, n)),
        Equal.trans(U32, Tt.Code.next(cs, U.U(na)), U.U(Nat.add(na, Code.size(cs))), U.U(Nat.add(n, Nat.add(Code.size(a), Code.size(cs)))),
          code.next.size(cs, na), Equal.cong(Nat, U32, k => U.U(k), Nat.add(na, Code.size(cs)), Nat.add(n, Nat.add(Code.size(a), Code.size(cs))), K.add.assoc(n, Code.size(a), Code.size(cs)))))

def u32.c120() -> {U.U(120n) == 120 : U32}:
  {==}

def shader.end.size(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) ->
  {Rw.Shader.end(a, t, b, c, 120) == U.U(Shader.size(a, t, b, c)) : U32}:
  +h = Nat.add(121n, Code.size(a))
  +y = Nat.add(4n+h, Exp.size(t))
  +nb : Nat = 1n+y
  +nc = Nat.add(nb, Code.size(b))
  +hh : {Tt.Code.next(a, U32.inc(120)) == U.U(h) : U32} =
    (%u32.c120() : {Tt.Code.next(a, U32.inc(_)) == U.U(h) : U32}; code.next.size(a, 121n))
  +ht : {Tt.Exp.next(t, U32.add(Tt.Code.next(a, U32.inc(120)), 4)) == U.U(y) : U32} =
    Equal.trans(U32, Tt.Exp.next(t, U32.add(Tt.Code.next(a, U32.inc(120)), 4)), Tt.Exp.next(t, U.U(4n+h)), U.U(y),
      Equal.cong(U32, U32, z => Tt.Exp.next(t, z), U32.add(Tt.Code.next(a, U32.inc(120)), 4), U.U(4n+h),
        Equal.trans(U32, U32.add(Tt.Code.next(a, U32.inc(120)), 4), U32.add(U.U(h), 4), U.U(4n+h),
          Equal.cong(U32, U32, z => U32.add(z, 4), Tt.Code.next(a, U32.inc(120)), U.U(h), hh), u32.add4(h))),
      exp.next.size(t, 4n+h))
  +hb : {Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(Tt.Code.next(a, U32.inc(120)), 4)))) == U.U(nc) : U32} =
    Equal.trans(U32, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(Tt.Code.next(a, U32.inc(120)), 4)))), Tt.Code.next(b, U.U(nb)), U.U(nc),
      Equal.cong(U32, U32, z => Tt.Code.next(b, U32.inc(z)), Tt.Exp.next(t, U32.add(Tt.Code.next(a, U32.inc(120)), 4)), U.U(y), ht),
      code.next.size(b, nb))
  +s_tbc = Nat.add(Exp.size(t), Nat.add(Code.size(b), Code.size(c)))
  +eq_5 : {5n+Nat.add(h, s_tbc) == Nat.add(h, 5n+s_tbc) : Nat} =
    Equal.sym(Nat, Nat.add(h, 5n+s_tbc), 5n+Nat.add(h, s_tbc),
      Equal.trans(Nat, Nat.add(h, 5n+s_tbc), 1n+Nat.add(h, 4n+s_tbc), 5n+Nat.add(h, s_tbc), K.add.succ(h, 4n+s_tbc),
        Equal.cong(Nat, Nat, k => 1n+k, Nat.add(h, 4n+s_tbc), 4n+Nat.add(h, s_tbc),
          Equal.trans(Nat, Nat.add(h, 4n+s_tbc), 1n+Nat.add(h, 3n+s_tbc), 4n+Nat.add(h, s_tbc), K.add.succ(h, 3n+s_tbc),
            Equal.cong(Nat, Nat, k => 1n+k, Nat.add(h, 3n+s_tbc), 3n+Nat.add(h, s_tbc),
              Equal.trans(Nat, Nat.add(h, 3n+s_tbc), 1n+Nat.add(h, 2n+s_tbc), 3n+Nat.add(h, s_tbc), K.add.succ(h, 2n+s_tbc),
                Equal.cong(Nat, Nat, k => 1n+k, Nat.add(h, 2n+s_tbc), 2n+Nat.add(h, s_tbc),
                  Equal.trans(Nat, Nat.add(h, 2n+s_tbc), 1n+Nat.add(h, 1n+s_tbc), 2n+Nat.add(h, s_tbc), K.add.succ(h, 1n+s_tbc),
                    Equal.cong(Nat, Nat, k => 1n+k, Nat.add(h, 1n+s_tbc), 1n+Nat.add(h, s_tbc), K.add.succ(h, s_tbc))))))))))
  +eq_n : {Nat.add(nc, Code.size(c)) == Shader.size(a, t, b, c) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(1n+Nat.add(4n+h, Exp.size(t)), Code.size(b)), Code.size(c)),
      Nat.add(1n+Nat.add(4n+h, Exp.size(t)), Nat.add(Code.size(b), Code.size(c))),
      Shader.size(a, t, b, c),
      K.add.assoc(1n+Nat.add(4n+h, Exp.size(t)), Code.size(b), Code.size(c)),
      Equal.trans(Nat, 1n+Nat.add(Nat.add(4n+h, Exp.size(t)), Nat.add(Code.size(b), Code.size(c))),
        5n+Nat.add(h, s_tbc), Shader.size(a, t, b, c),
        Equal.cong(Nat, Nat, k => 1n+k, Nat.add(Nat.add(4n+h, Exp.size(t)), Nat.add(Code.size(b), Code.size(c))), 4n+Nat.add(h, s_tbc),
          K.add.assoc(4n+h, Exp.size(t), Nat.add(Code.size(b), Code.size(c)))),
        Equal.trans(Nat, 5n+Nat.add(h, s_tbc), Nat.add(h, 5n+s_tbc), Shader.size(a, t, b, c),
          eq_5, K.add.assoc(121n, Code.size(a), 5n+s_tbc))))
  Equal.trans(U32, Tt.Code.next(c, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(Tt.Code.next(a, U32.inc(120)), 4))))),
    Tt.Code.next(c, U.U(nc)), U.U(Shader.size(a, t, b, c)),
    Equal.cong(U32, U32, z => Tt.Code.next(c, z), Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(Tt.Code.next(a, U32.inc(120)), 4)))), U.U(nc), hb),
    Equal.trans(U32, Tt.Code.next(c, U.U(nc)), U.U(Nat.add(nc, Code.size(c))), U.U(Shader.size(a, t, b, c)),
      code.next.size(c, nc), Equal.cong(Nat, U32, k => U.U(k), Nat.add(nc, Code.size(c)), Shader.size(a, t, b, c), eq_n)))

# Computing the exact bound of the machine shader in chunks
# ---------------------------------------------------------

def code.size.seq(c: Sh.Code, +k: Sh.Code) -> {Code.size(Ks.Seq(c, k)) == Nat.add(Code.size(c), Code.size(k)) : Nat}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{_, +e, +d}:
      Equal.trans(Nat, Nat.add(Exp.size(e), Code.size(Ks.Seq(d, k))), Nat.add(Exp.size(e), Nat.add(Code.size(d), Code.size(k))),
        Nat.add(Nat.add(Exp.size(e), Code.size(d)), Code.size(k)),
        Equal.cong(Nat, Nat, z => Nat.add(Exp.size(e), z), Code.size(Ks.Seq(d, k)), Nat.add(Code.size(d), Code.size(k)), code.size.seq(d, k)),
        Equal.sym(Nat, Nat.add(Nat.add(Exp.size(e), Code.size(d)), Code.size(k)), Nat.add(Exp.size(e), Nat.add(Code.size(d), Code.size(k))), K.add.assoc(Exp.size(e), Code.size(d), Code.size(k))))
    case Sh.Code.put{_, +i, +e, +d}:
      +ih = code.size.seq(d, k)
      +h1 : {Nat.add(Exp.size(e), 1n+Nat.add(Code.size(d), Code.size(k))) == Nat.add(Nat.add(Exp.size(e), 1n+Code.size(d)), Code.size(k)) : Nat} =
        Equal.sym(Nat, Nat.add(Nat.add(Exp.size(e), 1n+Code.size(d)), Code.size(k)), Nat.add(Exp.size(e), 1n+Nat.add(Code.size(d), Code.size(k))),
          K.add.assoc(Exp.size(e), 1n+Code.size(d), Code.size(k)))
      Equal.trans(Nat, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(Ks.Seq(d, k)))),
        Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Nat.add(Code.size(d), Code.size(k)))),
        Nat.add(Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d))), Code.size(k)),
        Equal.cong(Nat, Nat, z => Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+z)), Code.size(Ks.Seq(d, k)), Nat.add(Code.size(d), Code.size(k)), ih),
        Equal.trans(Nat, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Nat.add(Code.size(d), Code.size(k)))),
          Nat.add(Exp.size(i), Nat.add(Nat.add(Exp.size(e), 1n+Code.size(d)), Code.size(k))),
          Nat.add(Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d))), Code.size(k)),
          Equal.cong(Nat, Nat, z => Nat.add(Exp.size(i), z), Nat.add(Exp.size(e), 1n+Nat.add(Code.size(d), Code.size(k))), Nat.add(Nat.add(Exp.size(e), 1n+Code.size(d)), Code.size(k)), h1),
          Equal.sym(Nat, Nat.add(Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d))), Code.size(k)),
            Nat.add(Exp.size(i), Nat.add(Nat.add(Exp.size(e), 1n+Code.size(d)), Code.size(k))),
            K.add.assoc(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)), Code.size(k)))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +ih = code.size.seq(d, k)
      +h1 : {Nat.add(Code.size(b), Nat.add(Code.size(d), Code.size(k))) == Nat.add(Nat.add(Code.size(b), Code.size(d)), Code.size(k)) : Nat} =
        Equal.sym(Nat, Nat.add(Nat.add(Code.size(b), Code.size(d)), Code.size(k)), Nat.add(Code.size(b), Nat.add(Code.size(d), Code.size(k))), K.add.assoc(Code.size(b), Code.size(d), Code.size(k)))
      +h2 : {Nat.add(Code.size(a), Nat.add(Nat.add(Code.size(b), Code.size(d)), Code.size(k))) == Nat.add(Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d))), Code.size(k)) : Nat} =
        Equal.sym(Nat, Nat.add(Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d))), Code.size(k)),
          Nat.add(Code.size(a), Nat.add(Nat.add(Code.size(b), Code.size(d)), Code.size(k))),
          K.add.assoc(Code.size(a), Nat.add(Code.size(b), Code.size(d)), Code.size(k)))
      +h3 : {Nat.add(Exp.size(t), 4n+Nat.add(Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d))), Code.size(k))) ==
        Nat.add(Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d)))), Code.size(k)) : Nat} =
        Equal.sym(Nat, Nat.add(Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d)))), Code.size(k)),
          Nat.add(Exp.size(t), 4n+Nat.add(Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d))), Code.size(k))),
          K.add.assoc(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d))), Code.size(k)))
      Equal.trans(Nat, Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(Ks.Seq(d, k))))),
        Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Nat.add(Code.size(d), Code.size(k))))),
        Nat.add(Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d)))), Code.size(k)),
        Equal.cong(Nat, Nat, z => Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), z))), Code.size(Ks.Seq(d, k)), Nat.add(Code.size(d), Code.size(k)), ih),
        Equal.trans(Nat, Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Nat.add(Code.size(d), Code.size(k))))),
          Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Nat.add(Code.size(b), Code.size(d)), Code.size(k)))),
          Nat.add(Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d)))), Code.size(k)),
          Equal.cong(Nat, Nat, z => Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), z)), Nat.add(Code.size(b), Nat.add(Code.size(d), Code.size(k))), Nat.add(Nat.add(Code.size(b), Code.size(d)), Code.size(k)), h1),
          Equal.trans(Nat, Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Nat.add(Code.size(b), Code.size(d)), Code.size(k)))),
            Nat.add(Exp.size(t), 4n+Nat.add(Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d))), Code.size(k))),
            Nat.add(Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d)))), Code.size(k)),
            Equal.cong(Nat, Nat, z => Nat.add(Exp.size(t), 4n+z), Nat.add(Code.size(a), Nat.add(Nat.add(Code.size(b), Code.size(d)), Code.size(k))), Nat.add(Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d))), Code.size(k)), h2),
            h3)))
    case Sh.Code.switch{+e, +cs, +d}:
      +ih = code.size.seq(d, k)
      +h1 : {Nat.add(Code.size(cs), Nat.add(Code.size(d), Code.size(k))) == Nat.add(Nat.add(Code.size(cs), Code.size(d)), Code.size(k)) : Nat} =
        Equal.sym(Nat, Nat.add(Nat.add(Code.size(cs), Code.size(d)), Code.size(k)), Nat.add(Code.size(cs), Nat.add(Code.size(d), Code.size(k))), K.add.assoc(Code.size(cs), Code.size(d), Code.size(k)))
      +h2 : {Nat.add(Cases.len(cs), Nat.add(Nat.add(Code.size(cs), Code.size(d)), Code.size(k))) == Nat.add(Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d))), Code.size(k)) : Nat} =
        Equal.sym(Nat, Nat.add(Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d))), Code.size(k)),
          Nat.add(Cases.len(cs), Nat.add(Nat.add(Code.size(cs), Code.size(d)), Code.size(k))),
          K.add.assoc(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)), Code.size(k)))
      +h3 : {Nat.add(Exp.size(e), 1n+Nat.add(Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d))), Code.size(k))) ==
        Nat.add(Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)))), Code.size(k)) : Nat} =
        Equal.sym(Nat, Nat.add(Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)))), Code.size(k)),
          Nat.add(Exp.size(e), 1n+Nat.add(Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d))), Code.size(k))),
          K.add.assoc(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d))), Code.size(k)))
      Equal.trans(Nat, Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(Ks.Seq(d, k))))),
        Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Nat.add(Code.size(d), Code.size(k))))),
        Nat.add(Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)))), Code.size(k)),
        Equal.cong(Nat, Nat, z => Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), z))), Code.size(Ks.Seq(d, k)), Nat.add(Code.size(d), Code.size(k)), ih),
        Equal.trans(Nat, Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Nat.add(Code.size(d), Code.size(k))))),
          Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Nat.add(Code.size(cs), Code.size(d)), Code.size(k)))),
          Nat.add(Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)))), Code.size(k)),
          Equal.cong(Nat, Nat, z => Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), z)), Nat.add(Code.size(cs), Nat.add(Code.size(d), Code.size(k))), Nat.add(Nat.add(Code.size(cs), Code.size(d)), Code.size(k)), h1),
          Equal.trans(Nat, Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Nat.add(Code.size(cs), Code.size(d)), Code.size(k)))),
            Nat.add(Exp.size(e), 1n+Nat.add(Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d))), Code.size(k))),
            Nat.add(Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)))), Code.size(k)),
            Equal.cong(Nat, Nat, z => Nat.add(Exp.size(e), 1n+z), Nat.add(Cases.len(cs), Nat.add(Nat.add(Code.size(cs), Code.size(d)), Code.size(k))), Nat.add(Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d))), Code.size(k)), h2),
            h3)))
    case Sh.Code.case{+a, +cs}:
      Equal.trans(Nat, Nat.add(Code.size(a), Code.size(Ks.Seq(cs, k))), Nat.add(Code.size(a), Nat.add(Code.size(cs), Code.size(k))),
        Nat.add(Nat.add(Code.size(a), Code.size(cs)), Code.size(k)),
        Equal.cong(Nat, Nat, z => Nat.add(Code.size(a), z), Code.size(Ks.Seq(cs, k)), Nat.add(Code.size(cs), Code.size(k)), code.size.seq(cs, k)),
        Equal.sym(Nat, Nat.add(Nat.add(Code.size(a), Code.size(cs)), Code.size(k)), Nat.add(Code.size(a), Nat.add(Code.size(cs), Code.size(k))), K.add.assoc(Code.size(a), Code.size(cs), Code.size(k))))

def code.size.cases.app(xs: List<&2, Ma.Op>, +ys: List<&2, Ma.Op>) ->
  {Code.size(Ma.Ops.cases(List.append(&2, Ma.Op, xs, ys))) == Nat.add(Code.size(Ma.Ops.cases(xs)), Code.size(Ma.Ops.cases(ys))) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Nat, Nat.add(Code.size(Ma.Op.code(x)), Code.size(Ma.Ops.cases(List.append(&2, Ma.Op, rest, ys)))),
        Nat.add(Code.size(Ma.Op.code(x)), Nat.add(Code.size(Ma.Ops.cases(rest)), Code.size(Ma.Ops.cases(ys)))),
        Nat.add(Nat.add(Code.size(Ma.Op.code(x)), Code.size(Ma.Ops.cases(rest))), Code.size(Ma.Ops.cases(ys))),
        Equal.cong(Nat, Nat, z => Nat.add(Code.size(Ma.Op.code(x)), z),
          Code.size(Ma.Ops.cases(List.append(&2, Ma.Op, rest, ys))), Nat.add(Code.size(Ma.Ops.cases(rest)), Code.size(Ma.Ops.cases(ys))),
          code.size.cases.app(rest, ys)),
        Equal.sym(Nat, Nat.add(Nat.add(Code.size(Ma.Op.code(x)), Code.size(Ma.Ops.cases(rest))), Code.size(Ma.Ops.cases(ys))),
          Nat.add(Code.size(Ma.Op.code(x)), Nat.add(Code.size(Ma.Ops.cases(rest)), Code.size(Ma.Ops.cases(ys)))),
          K.add.assoc(Code.size(Ma.Op.code(x)), Code.size(Ma.Ops.cases(rest)), Code.size(Ma.Ops.cases(ys)))))

def cases.len.ops(xs: List<&2, Ma.Op>) -> {Cases.len(Ma.Ops.cases(xs)) == K.len(Ma.Op, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, k => 1n+k, Cases.len(Ma.Ops.cases(rest)), K.len(Ma.Op, rest), cases.len.ops(rest))

def size.a() -> {Code.size(Ks.A(Ma.Machine.shader())) == 34n : Nat}:
  {==}

def size.t() -> {Exp.size(Ks.T(Ma.Machine.shader())) == 1n : Nat}:
  {==}

def size.z() -> {Code.size(Ks.Z(Ma.Machine.shader())) == 16n : Nat}:
  {==}

def size.turn.head() -> {Code.size(Ks.Turn.head()) == 140n : Nat}:
  {==}

def size.ops1() -> {Code.size(Ma.Ops.cases(Ks.Ops1())) == 116n : Nat}:
  {==}

def size.ops2() -> {Code.size(Ma.Ops.cases(Ks.Ops2())) == 201n : Nat}:
  {==}

def size.ops3() -> {Code.size(Ma.Ops.cases(Ks.Ops3())) == 117n : Nat}:
  {==}

def size.ops4() -> {Code.size(Ma.Ops.cases(Ks.Ops4())) == 238n : Nat}:
  {==}

def size.fadd() -> {Code.size(Ks.Fl.add()) == 300n : Nat}:
  {==}

def size.ftimes() -> {Code.size(Ks.Fl.times()) == 438n : Nat}:
  {==}

def size.froot() -> {Code.size(Ma.Float.root()) == 668n : Nat}:
  {==}

def size.frest() -> {Code.size(Ks.Fl.rest()) == 162n : Nat}:
  {==}

def size.fgive() -> {Code.size(Ma.Give()) == 0n : Nat}:
  {==}

def size.given() -> {Code.size(Ma.Given()) == 31n : Nat}:
  {==}

def size.tail() -> {Code.size(Ks.Turn.tail()) == 8n : Nat}:
  {==}

def size.ops.all() -> {Code.size(Ma.Ops.cases(Ma.Ops.all())) == 672n : Nat}:
  +o234 = List.append(&2, Ma.Op, Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4()))
  +o34 = List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4())
  +o1234 = List.append(&2, Ma.Op, Ks.Ops1(), o234)
  +h34 : {Code.size(Ma.Ops.cases(o34)) == 355n : Nat} =
    Equal.trans(Nat, Code.size(Ma.Ops.cases(o34)), Nat.add(Code.size(Ma.Ops.cases(Ks.Ops3())), Code.size(Ma.Ops.cases(Ks.Ops4()))), 355n,
      code.size.cases.app(Ks.Ops3(), Ks.Ops4()), add.eq(Code.size(Ma.Ops.cases(Ks.Ops3())), 117n, Code.size(Ma.Ops.cases(Ks.Ops4())), 238n, size.ops3(), size.ops4()))
  +h234 : {Code.size(Ma.Ops.cases(o234)) == 556n : Nat} =
    Equal.trans(Nat, Code.size(Ma.Ops.cases(o234)), Nat.add(Code.size(Ma.Ops.cases(Ks.Ops2())), Code.size(Ma.Ops.cases(o34))), 556n,
      code.size.cases.app(Ks.Ops2(), o34), add.eq(Code.size(Ma.Ops.cases(Ks.Ops2())), 201n, Code.size(Ma.Ops.cases(o34)), 355n, size.ops2(), h34))
  Equal.trans(Nat, Code.size(Ma.Ops.cases(Ma.Ops.all())), Code.size(Ma.Ops.cases(o1234)), 672n,
    Equal.cong(List<&2, Ma.Op>, Nat, xs => Code.size(Ma.Ops.cases(xs)), Ma.Ops.all(), o1234, Ks.ops.split()),
    Equal.trans(Nat, Code.size(Ma.Ops.cases(o1234)), Nat.add(Code.size(Ma.Ops.cases(Ks.Ops1())), Code.size(Ma.Ops.cases(o234))), 672n,
      code.size.cases.app(Ks.Ops1(), o234), add.eq(Code.size(Ma.Ops.cases(Ks.Ops1())), 116n, Code.size(Ma.Ops.cases(o234)), 556n, size.ops1(), h234)))

def size.floats() -> {Code.size(Ma.Floats()) == 1592n : Nat}:
  +h3 : {Code.size(Ks.Fl.b3()) == 838n : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(4n, 4n+z), Nat.add(Code.size(Ma.Float.root()), Nat.add(Code.size(Ks.Fl.rest()), 0n)), 830n,
      add.eq(Code.size(Ma.Float.root()), 668n, Nat.add(Code.size(Ks.Fl.rest()), 0n), 162n, size.froot(),
        Equal.trans(Nat, Nat.add(Code.size(Ks.Fl.rest()), 0n), Code.size(Ks.Fl.rest()), 162n, K.add.zero(Code.size(Ks.Fl.rest())), size.frest())))
  +h2 : {Code.size(Ks.Fl.b2()) == 1284n : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(4n, 4n+z), Nat.add(Code.size(Ks.Fl.times()), Nat.add(Code.size(Ks.Fl.b3()), 0n)), 1276n,
      add.eq(Code.size(Ks.Fl.times()), 438n, Nat.add(Code.size(Ks.Fl.b3()), 0n), 838n, size.ftimes(),
        Equal.trans(Nat, Nat.add(Code.size(Ks.Fl.b3()), 0n), Code.size(Ks.Fl.b3()), 838n, K.add.zero(Code.size(Ks.Fl.b3())), h3)))
  Equal.trans(Nat, Code.size(Ma.Floats()), Code.size(Sh.Code.if{Ma.Until(1), Ks.Fl.add(), Ks.Fl.b2(), Ma.Give()}), 1592n,
    Equal.cong(Sh.Code, Nat, c => Code.size(c), Ma.Floats(), Sh.Code.if{Ma.Until(1), Ks.Fl.add(), Ks.Fl.b2(), Ma.Give()}, Ks.floats.eq()),
    Equal.cong(Nat, Nat, z => Nat.add(4n, 4n+z), Nat.add(Code.size(Ks.Fl.add()), Nat.add(Code.size(Ks.Fl.b2()), Code.size(Ma.Give()))), 1584n,
      add.eq(Code.size(Ks.Fl.add()), 300n, Nat.add(Code.size(Ks.Fl.b2()), Code.size(Ma.Give())), 1284n, size.fadd(),
        add.eq(Code.size(Ks.Fl.b2()), 1284n, Code.size(Ma.Give()), 0n, h2, size.fgive()))))

def size.tested() -> {Code.size(Ma.Tested(Ks.Turn.tail())) == 1659n : Nat}:
  +b2 : Sh.Code = Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()}
  +hb2 : {Code.size(b2) == 1631n : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(4n, 4n+z), Nat.add(0n, Nat.add(Code.size(Ma.Floats()), Code.size(Ma.Given()))), 1623n,
      add.eq(Code.size(Ma.Floats()), 1592n, Code.size(Ma.Given()), 31n, size.floats(), size.given()))
  Equal.trans(Nat, Code.size(Ma.Tested(Ks.Turn.tail())), Code.size(Sh.Code.if{Ks.Tested.e1(), Ks.Tested.b1(), b2, Ks.Turn.tail()}), 1659n,
    Equal.cong(Sh.Code, Nat, c => Code.size(c), Ma.Tested(Ks.Turn.tail()), Sh.Code.if{Ks.Tested.e1(), Ks.Tested.b1(), b2, Ks.Turn.tail()}, Ks.tested.eq()),
    Equal.cong(Nat, Nat, z => Nat.add(4n, 4n+Nat.add(12n, z)), Nat.add(Code.size(b2), Code.size(Ks.Turn.tail())), 1639n,
      add.eq(Code.size(b2), 1631n, Code.size(Ks.Turn.tail()), 8n, hb2, size.tail())))

def size.turn() -> {Code.size(Ma.Turn()) == 2545n : Nat}:
  +hlen : {Cases.len(Ma.Ops.cases(Ma.Ops.all())) == 71n : Nat} =
    Equal.trans(Nat, Cases.len(Ma.Ops.cases(Ma.Ops.all())), K.len(Ma.Op, Ma.Ops.all()), 71n, cases.len.ops(Ma.Ops.all()), Rw.ops.all.len())
  +hsw : {Code.size(Ks.Turn.sw()) == 2405n : Nat} =
    Equal.trans(Nat, Code.size(Ks.Turn.sw()), Code.size(Sh.Code.switch{Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(Ks.Turn.tail())}), 2405n,
      Equal.cong(Sh.Code, Nat, c => Code.size(c), Ks.Turn.sw(), Sh.Code.switch{Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(Ks.Turn.tail())}, Ks.turn.sw.eq()),
      Equal.cong(Nat, Nat, z => Nat.add(2n, 1n+z), Nat.add(Cases.len(Ma.Ops.cases(Ma.Ops.all())), Nat.add(Code.size(Ma.Ops.cases(Ma.Ops.all())), Code.size(Ma.Tested(Ks.Turn.tail())))), 2402n,
        add.eq(Cases.len(Ma.Ops.cases(Ma.Ops.all())), 71n, Nat.add(Code.size(Ma.Ops.cases(Ma.Ops.all())), Code.size(Ma.Tested(Ks.Turn.tail()))), 2331n, hlen,
          add.eq(Code.size(Ma.Ops.cases(Ma.Ops.all())), 672n, Code.size(Ma.Tested(Ks.Turn.tail())), 1659n, size.ops.all(), size.tested()))))
  Equal.trans(Nat, Code.size(Ma.Turn()), Code.size(Ks.Seq(Ks.Turn.head(), Ks.Turn.sw())), 2545n,
    Equal.cong(Sh.Code, Nat, c => Code.size(c), Ma.Turn(), Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), Ks.turn.split()),
    Equal.trans(Nat, Code.size(Ks.Seq(Ks.Turn.head(), Ks.Turn.sw())), Nat.add(Code.size(Ks.Turn.head()), Code.size(Ks.Turn.sw())), 2545n,
      code.size.seq(Ks.Turn.head(), Ks.Turn.sw()), add.eq(Code.size(Ks.Turn.head()), 140n, Code.size(Ks.Turn.sw()), 2405n, size.turn.head(), hsw)))

def BoundNat() -> Nat:
  Nat.add(121n, Nat.add(34n, 5n+Nat.add(1n, Nat.add(2545n, 16n))))

def shader.size.machine() -> {Shader.size(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader())) == BoundNat() : Nat}:
  add.eq(121n, 121n, Nat.add(Code.size(Ks.A(Ma.Machine.shader())), 5n+Nat.add(Exp.size(Ks.T(Ma.Machine.shader())), Nat.add(Code.size(Ma.Turn()), Code.size(Ks.Z(Ma.Machine.shader()))))),
    Nat.add(34n, 5n+Nat.add(1n, Nat.add(2545n, 16n))), {==},
    add.eq(Code.size(Ks.A(Ma.Machine.shader())), 34n, 5n+Nat.add(Exp.size(Ks.T(Ma.Machine.shader())), Nat.add(Code.size(Ma.Turn()), Code.size(Ks.Z(Ma.Machine.shader())))),
      5n+Nat.add(1n, Nat.add(2545n, 16n)), size.a(),
      Equal.cong(Nat, Nat, k => 5n+k, Nat.add(Exp.size(Ks.T(Ma.Machine.shader())), Nat.add(Code.size(Ma.Turn()), Code.size(Ks.Z(Ma.Machine.shader())))), Nat.add(1n, Nat.add(2545n, 16n)),
        add.eq(Exp.size(Ks.T(Ma.Machine.shader())), 1n, Nat.add(Code.size(Ma.Turn()), Code.size(Ks.Z(Ma.Machine.shader()))), Nat.add(2545n, 16n), size.t(),
          add.eq(Code.size(Ma.Turn()), 2545n, Code.size(Ks.Z(Ma.Machine.shader())), 16n, size.turn(), size.z())))))

def bound.u32() -> {U.U(BoundNat()) == 2722 : U32}:
  +u500 : {U.U(500n) == 500 : U32} = {==}
  +u545 : {U.U(545n) == 545 : U32} = {==}
  +u1000 : {U.U(Nat.add(500n, 500n)) == 1000 : U32} =
    Equal.trans(U32, U.U(Nat.add(500n, 500n)), U32.add(U.U(500n), U.U(500n)), 1000, Equal.sym(U32, U32.add(U.U(500n), U.U(500n)), U.U(Nat.add(500n, 500n)), U.add(500n, 500n)),
      Equal.trans(U32, U32.add(U.U(500n), U.U(500n)), U32.add(500, 500), 1000,
        Equal.trans(U32, U32.add(U.U(500n), U.U(500n)), U32.add(500, U.U(500n)), U32.add(500, 500),
          Equal.cong(U32, U32, z => U32.add(z, U.U(500n)), U.U(500n), 500, u500), Equal.cong(U32, U32, z => U32.add(500, z), U.U(500n), 500, u500)), {==}))
  +u2000 : {U.U(Nat.add(Nat.add(500n, 500n), Nat.add(500n, 500n))) == 2000 : U32} =
    Equal.trans(U32, U.U(Nat.add(Nat.add(500n, 500n), Nat.add(500n, 500n))), U32.add(U.U(Nat.add(500n, 500n)), U.U(Nat.add(500n, 500n))), 2000,
      Equal.sym(U32, U32.add(U.U(Nat.add(500n, 500n)), U.U(Nat.add(500n, 500n))), U.U(Nat.add(Nat.add(500n, 500n), Nat.add(500n, 500n))), U.add(Nat.add(500n, 500n), Nat.add(500n, 500n))),
      Equal.trans(U32, U32.add(U.U(Nat.add(500n, 500n)), U.U(Nat.add(500n, 500n))), U32.add(1000, 1000), 2000,
        Equal.trans(U32, U32.add(U.U(Nat.add(500n, 500n)), U.U(Nat.add(500n, 500n))), U32.add(1000, U.U(Nat.add(500n, 500n))), U32.add(1000, 1000),
          Equal.cong(U32, U32, z => U32.add(z, U.U(Nat.add(500n, 500n))), U.U(Nat.add(500n, 500n)), 1000, u1000),
          Equal.cong(U32, U32, z => U32.add(1000, z), U.U(Nat.add(500n, 500n)), 1000, u1000)), {==}))
  +u2545 : {U.U(2545n) == 2545 : U32} =
    Equal.trans(U32, U.U(2545n), U.U(Nat.add(Nat.add(Nat.add(500n, 500n), Nat.add(500n, 500n)), 545n)), 2545, {==},
      Equal.trans(U32, U.U(Nat.add(Nat.add(Nat.add(500n, 500n), Nat.add(500n, 500n)), 545n)),
        U32.add(U.U(Nat.add(Nat.add(500n, 500n), Nat.add(500n, 500n))), U.U(545n)), 2545,
        Equal.sym(U32, U32.add(U.U(Nat.add(Nat.add(500n, 500n), Nat.add(500n, 500n))), U.U(545n)), U.U(Nat.add(Nat.add(Nat.add(500n, 500n), Nat.add(500n, 500n)), 545n)),
          U.add(Nat.add(Nat.add(500n, 500n), Nat.add(500n, 500n)), 545n)),
        Equal.trans(U32, U32.add(U.U(Nat.add(Nat.add(500n, 500n), Nat.add(500n, 500n))), U.U(545n)), U32.add(2000, 545), 2545,
          Equal.trans(U32, U32.add(U.U(Nat.add(Nat.add(500n, 500n), Nat.add(500n, 500n))), U.U(545n)), U32.add(2000, U.U(545n)), U32.add(2000, 545),
            Equal.cong(U32, U32, z => U32.add(z, U.U(545n)), U.U(Nat.add(Nat.add(500n, 500n), Nat.add(500n, 500n))), 2000, u2000),
            Equal.cong(U32, U32, z => U32.add(2000, z), U.U(545n), 545, u545)), {==})))
  +u177 : {U.U(177n) == 177 : U32} = {==}
  +eq_bn : {BoundNat() == Nat.add(177n, 2545n) : Nat} =
    Equal.trans(Nat, BoundNat(), Nat.add(161n, Nat.add(2545n, 16n)), Nat.add(177n, 2545n), {==},
      Equal.trans(Nat, Nat.add(161n, Nat.add(2545n, 16n)), Nat.add(161n, Nat.add(16n, 2545n)), Nat.add(177n, 2545n),
        Equal.cong(Nat, Nat, k => Nat.add(161n, k), Nat.add(2545n, 16n), Nat.add(16n, 2545n), K.add.comm(2545n, 16n)),
        Equal.sym(Nat, Nat.add(Nat.add(161n, 16n), 2545n), Nat.add(161n, Nat.add(16n, 2545n)), K.add.assoc(161n, 16n, 2545n))))
  Equal.trans(U32, U.U(BoundNat()), U.U(Nat.add(177n, 2545n)), 2722, Equal.cong(Nat, U32, k => U.U(k), BoundNat(), Nat.add(177n, 2545n), eq_bn),
    Equal.trans(U32, U.U(Nat.add(177n, 2545n)), U32.add(U.U(177n), U.U(2545n)), 2722, Equal.sym(U32, U32.add(U.U(177n), U.U(2545n)), U.U(Nat.add(177n, 2545n)), U.add(177n, 2545n)),
      Equal.trans(U32, U32.add(U.U(177n), U.U(2545n)), U32.add(177, 2545), 2722,
        Equal.trans(U32, U32.add(U.U(177n), U.U(2545n)), U32.add(177, U.U(2545n)), U32.add(177, 2545),
          Equal.cong(U32, U32, z => U32.add(z, U.U(2545n)), U.U(177n), 177, u177),
          Equal.cong(U32, U32, z => U32.add(177, z), U.U(2545n), 2545, u2545)), {==})))

def bound.fits() -> {N.fits(32n, BoundNat()) == True{} : Bool}:
  +f500 : {N.fits(10n, 500n) == True{} : Bool} = {==}
  +f545 : {N.fits(10n, 545n) == True{} : Bool} = {==}
  +f177 : {N.fits(10n, 177n) == True{} : Bool} = {==}
  +f1000 : {N.fits(11n, Nat.add(500n, 500n)) == True{} : Bool} = U.fits.sum(500n, 500n, 10n, f500, f500)
  +f2000 : {N.fits(12n, Nat.add(Nat.add(500n, 500n), Nat.add(500n, 500n))) == True{} : Bool} = U.fits.sum(Nat.add(500n, 500n), Nat.add(500n, 500n), 11n, f1000, f1000)
  +f2545 : {N.fits(13n, 2545n) == True{} : Bool} = U.fits.sum(Nat.add(Nat.add(500n, 500n), Nat.add(500n, 500n)), 545n, 12n, f2000, N.fits.more(10n, 2n, 545n, f545))
  +f2722 : {N.fits(14n, Nat.add(177n, 2545n)) == True{} : Bool} = U.fits.sum(177n, 2545n, 13n, N.fits.more(10n, 3n, 177n, f177), f2545)
  +eq_bn : {BoundNat() == Nat.add(177n, 2545n) : Nat} =
    Equal.trans(Nat, BoundNat(), Nat.add(161n, Nat.add(2545n, 16n)), Nat.add(177n, 2545n), {==},
      Equal.trans(Nat, Nat.add(161n, Nat.add(2545n, 16n)), Nat.add(161n, Nat.add(16n, 2545n)), Nat.add(177n, 2545n),
        Equal.cong(Nat, Nat, k => Nat.add(161n, k), Nat.add(2545n, 16n), Nat.add(16n, 2545n), K.add.comm(2545n, 16n)),
        Equal.sym(Nat, Nat.add(Nat.add(161n, 16n), 2545n), Nat.add(161n, Nat.add(16n, 2545n)), K.add.assoc(161n, 16n, 2545n))))
  %Equal.sym(Nat, BoundNat(), Nat.add(177n, 2545n), eq_bn) : {N.fits(32n, _) == True{} : Bool}
  N.fits.more(14n, 18n, Nat.add(177n, 2545n), f2722)

def bound.lt.limit() -> {U32.is_lt(2722, 4194304) == True{} : Bool}:
  {==}

# Part 1: Order.go on Shader.raws (via deterministic OpcTree)
# -----------------------------------------------------------

def nat.le.zero(n: Nat) -> {Nat.is_le(0n, n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def nat.add1(+n: Nat) -> {Nat.add(n, 1n) == 1n+n : Nat}:
  Equal.trans(Nat, Nat.add(n, 1n), 1n+Nat.add(n, 0n), 1n+n, K.add.succ(n, 0n), Equal.cong(Nat, Nat, k => 1n+k, Nat.add(n, 0n), n, K.add.zero(n)))

def nat.add2(+n: Nat) -> {Nat.add(n, 2n) == 2n+n : Nat}:
  Equal.trans(Nat, Nat.add(n, 2n), 1n+Nat.add(n, 1n), 2n+n, K.add.succ(n, 1n), Equal.cong(Nat, Nat, k => 1n+k, Nat.add(n, 1n), 1n+n, nat.add1(n)))

def nat.add4.l(+a: Nat, +b: Nat) -> {Nat.add(a, 4n+b) == 4n+Nat.add(a, b) : Nat}:
  Equal.trans(Nat, Nat.add(a, 4n+b), 1n+Nat.add(a, 3n+b), 4n+Nat.add(a, b), K.add.succ(a, 3n+b),
    Equal.cong(Nat, Nat, k => 1n+k, Nat.add(a, 3n+b), 3n+Nat.add(a, b),
      Equal.trans(Nat, Nat.add(a, 3n+b), 1n+Nat.add(a, 2n+b), 3n+Nat.add(a, b), K.add.succ(a, 2n+b),
        Equal.cong(Nat, Nat, k => 1n+k, Nat.add(a, 2n+b), 2n+Nat.add(a, b),
          Equal.trans(Nat, Nat.add(a, 2n+b), 1n+Nat.add(a, 1n+b), 2n+Nat.add(a, b), K.add.succ(a, 1n+b),
            Equal.cong(Nat, Nat, k => 1n+k, Nat.add(a, 1n+b), 1n+Nat.add(a, b), K.add.succ(a, b)))))))

def nat.lt.pred2(+a: Nat, +b: Nat, h: {Nat.is_le(2n+a, b) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  K.lt.pred(a, b, K.lt.le.lt(1n+a, 2n+a, b, Rw.nat.lt.succ(1n+a), h))

def nat.lt.succ.of(+a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  K.lt.succ(a, b, h)

def bin.seat(o: Sh.Bin) -> {Va.Opc.seat(Tt.Bin.opc(o)) == Some{Va.Seat{9, 2}} : Maybe<&2, Va.Seat>}:
  match o:
    case Sh.Bin.add{}: {==}
    case Sh.Bin.sub{}: {==}
    case Sh.Bin.mul{}: {==}
    case Sh.Bin.div{}: {==}
    case Sh.Bin.mod{}: {==}
    case Sh.Bin.and{}: {==}
    case Sh.Bin.or{}: {==}
    case Sh.Bin.xor{}: {==}
    case Sh.Bin.shl{}: {==}
    case Sh.Bin.shr{}: {==}
    case Sh.Bin.eq{}: {==}
    case Sh.Bin.ne{}: {==}
    case Sh.Bin.lt{}: {==}
    case Sh.Bin.ge{}: {==}

def order.add.step(+t: Tr.Tree<Sx.Opc>, +m: Nat, +o: Sx.Opc, +bound: Nat, +part: U32,
  +hpos: {Nat.is_lt(0n, m) == True{} : Bool}, +hlt: {Nat.is_lt(m, bound) == True{} : Bool},
  +fb: {N.fits(32n, bound) == True{} : Bool}, hfree: {Tr.Tree.get(Sx.Opc, t, U.U(m)) == None{} : Maybe<&2, Sx.Opc>}) ->
  {Va.Order.made(t, U.U(m), o, U.U(bound), part) == Some{Va.Order{part, Tr.Tree.set(Sx.Opc, t, U.U(m), o)}} : Maybe<&2, Va.Order>}:
  +fm = N.fits.le(32n, m, bound, K.lt.weak(m, bound, hlt), fb)
  +h1 = u32.lt.true(0n, m, U321.zero.fits(), fm, hpos)
  +h2 = u32.lt.true(m, bound, fm, fb, hlt)
  %Equal.sym(Bool, U32.is_lt(0, U.U(m)), True{}, h1) :
    {Bool.pick(Maybe<&2, Va.Order>, _ && U32.is_lt(U.U(m), U.U(bound)),
      Maybe.map(&2, Tr.Tree<Sx.Opc>, Va.Order, tr => Va.Order{part, tr}, Tr.Tree.add(Sx.Opc, t, U.U(m), o)), None{}) ==
     Some{Va.Order{part, Tr.Tree.set(Sx.Opc, t, U.U(m), o)}} : Maybe<&2, Va.Order>}
  %Equal.sym(Bool, U32.is_lt(U.U(m), U.U(bound)), True{}, h2) :
    {Bool.pick(Maybe<&2, Va.Order>, _,
      Maybe.map(&2, Tr.Tree<Sx.Opc>, Va.Order, tr => Va.Order{part, tr}, Tr.Tree.add(Sx.Opc, t, U.U(m), o)), None{}) ==
     Some{Va.Order{part, Tr.Tree.set(Sx.Opc, t, U.U(m), o)}} : Maybe<&2, Va.Order>}
  %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t, U.U(m)), None{}, hfree) :
    {Maybe.map(&2, Tr.Tree<Sx.Opc>, Va.Order, tr => Va.Order{part, tr}, Tr.Tree.add.if(Sx.Opc, Maybe.is_some(&2, Sx.Opc, _), t, U.U(m), o)) ==
     Some{Va.Order{part, Tr.Tree.set(Sx.Opc, t, U.U(m), o)}} : Maybe<&2, Va.Order>}
  {==}

def order.go.nores(+o: Sx.Opc, +xs: List<&2, U32>, +rest: List<&2, De.Raw>, +t: Tr.Tree<Sx.Opc>, +bound: U32,
  +hseat: {Va.Opc.seat(o) == Some{Va.Seat{9, 0}} : Maybe<&2, Va.Seat>}) ->
  {Va.Order.go(Con{De.Raw{o, xs}, rest}, Some{Va.Order{9, t}}, bound) == Va.Order.go(rest, Some{Va.Order{9, t}}, bound) : Maybe<&2, Va.Order>}:
  %Equal.sym(Maybe<&2, Va.Seat>, Va.Opc.seat(o), Some{Va.Seat{9, 0}}, hseat) :
    {Va.Order.go(rest, Maybe.bind(&2, Va.Seat, Va.Order, _, e => Va.Order.step(Va.Order{9, t}, De.Raw{o, xs}, e, bound)), bound) ==
     Va.Order.go(rest, Some{Va.Order{9, t}}, bound) : Maybe<&2, Va.Order>}
  {==}

def order.go.res2(+o: Sx.Opc, +ty: U32, +m: Nat, +more: List<&2, U32>, +rest: List<&2, De.Raw>, +t: Tr.Tree<Sx.Opc>, +bound: Nat,
  +hseat: {Va.Opc.seat(o) == Some{Va.Seat{9, 2}} : Maybe<&2, Va.Seat>},
  +hpos: {Nat.is_lt(0n, m) == True{} : Bool}, +hlt: {Nat.is_lt(m, bound) == True{} : Bool},
  +fb: {N.fits(32n, bound) == True{} : Bool}, hfree: {Tr.Tree.get(Sx.Opc, t, U.U(m)) == None{} : Maybe<&2, Sx.Opc>}) ->
  {Va.Order.go(Con{De.Raw{o, Con{ty, Con{U.U(m), more}}}, rest}, Some{Va.Order{9, t}}, U.U(bound)) ==
   Va.Order.go(rest, Some{Va.Order{9, Tr.Tree.set(Sx.Opc, t, U.U(m), o)}}, U.U(bound)) : Maybe<&2, Va.Order>}:
  %Equal.sym(Maybe<&2, Va.Seat>, Va.Opc.seat(o), Some{Va.Seat{9, 2}}, hseat) :
    {Va.Order.go(rest, Maybe.bind(&2, Va.Seat, Va.Order, _, e => Va.Order.step(Va.Order{9, t}, De.Raw{o, Con{ty, Con{U.U(m), more}}}, e, U.U(bound))), U.U(bound)) ==
     Va.Order.go(rest, Some{Va.Order{9, Tr.Tree.set(Sx.Opc, t, U.U(m), o)}}, U.U(bound)) : Maybe<&2, Va.Order>}
  Equal.cong(Maybe<&2, Va.Order>, Maybe<&2, Va.Order>, s => Va.Order.go(rest, s, U.U(bound)),
    Va.Order.made(t, U.U(m), o, U.U(bound), 9), Some{Va.Order{9, Tr.Tree.set(Sx.Opc, t, U.U(m), o)}},
    order.add.step(t, m, o, bound, 9, hpos, hlt, fb, hfree))

def order.go.label(+m: Nat, +rest: List<&2, De.Raw>, +t: Tr.Tree<Sx.Opc>, +bound: Nat,
  +hpos: {Nat.is_lt(0n, m) == True{} : Bool}, +hlt: {Nat.is_lt(m, bound) == True{} : Bool},
  +fb: {N.fits(32n, bound) == True{} : Bool}, hfree: {Tr.Tree.get(Sx.Opc, t, U.U(m)) == None{} : Maybe<&2, Sx.Opc>}) ->
  {Va.Order.go(Con{De.Raw{Sx.Opc.Label{}, [U.U(m)]}, rest}, Some{Va.Order{9, t}}, U.U(bound)) ==
   Va.Order.go(rest, Some{Va.Order{9, Tr.Tree.set(Sx.Opc, t, U.U(m), Sx.Opc.Label{})}}, U.U(bound)) : Maybe<&2, Va.Order>}:
  Equal.cong(Maybe<&2, Va.Order>, Maybe<&2, Va.Order>, s => Va.Order.go(rest, s, U.U(bound)),
    Va.Order.made(t, U.U(m), Sx.Opc.Label{}, U.U(bound), 9), Some{Va.Order{9, Tr.Tree.set(Sx.Opc, t, U.U(m), Sx.Opc.Label{})}},
    order.add.step(t, m, Sx.Opc.Label{}, bound, 9, hpos, hlt, fb, hfree))

def OpcTree.head() -> Tr.Tree<Sx.Opc>:
  t1 = Tr.Tree.set(Sx.Opc, Tr.Tree.none{}, 1, Sx.Opc.TypeVoid{})
  t2 = Tr.Tree.set(Sx.Opc, t1, 2, Sx.Opc.TypeBool{})
  t3 = Tr.Tree.set(Sx.Opc, t2, 3, Sx.Opc.TypeInt{})
  t4 = Tr.Tree.set(Sx.Opc, t3, 4, Sx.Opc.TypeVector{})
  t5 = Tr.Tree.set(Sx.Opc, t4, 5, Sx.Opc.TypeRuntimeArray{})
  t6 = Tr.Tree.set(Sx.Opc, t5, 6, Sx.Opc.TypeStruct{})
  t7 = Tr.Tree.set(Sx.Opc, t6, 7, Sx.Opc.TypePointer{})
  t8 = Tr.Tree.set(Sx.Opc, t7, 8, Sx.Opc.TypePointer{})
  t9 = Tr.Tree.set(Sx.Opc, t8, 9, Sx.Opc.TypePointer{})
  t10 = Tr.Tree.set(Sx.Opc, t9, 10, Sx.Opc.TypePointer{})
  Tr.Tree.set(Sx.Opc, t10, 11, Sx.Opc.TypeFunction{})

def OpcTree.consts(ks: List<&2, U32>, +n: Nat, t: Tr.Tree<Sx.Opc>) -> Tr.Tree<Sx.Opc>:
  match ks:
    case Nil{}:
      t
    case Con{_, more}:
      OpcTree.consts(more, 1n+n, Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Constant{}))

def OpcTree.globals(t: Tr.Tree<Sx.Opc>) -> Tr.Tree<Sx.Opc>:
  t1 = Tr.Tree.set(Sx.Opc, t, 12, Sx.Opc.Variable{})
  t2 = Tr.Tree.set(Sx.Opc, t1, 14, Sx.Opc.Variable{})
  t3 = Tr.Tree.set(Sx.Opc, t2, 15, Sx.Opc.Variable{})
  t4 = Tr.Tree.set(Sx.Opc, t3, 16, Sx.Opc.Variable{})
  Tr.Tree.set(Sx.Opc, t4, 17, Sx.Opc.Variable{})

def OpcTree.vars(m: Nat, +n: Nat, t: Tr.Tree<Sx.Opc>) -> Tr.Tree<Sx.Opc>:
  match m:
    case 0n:
      t
    case 1n+p:
      OpcTree.vars(p, 1n+n, Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Variable{}))

def OpcTree.bin(is_test: Bool, opc: Sx.Opc, +u: Nat, t: Tr.Tree<Sx.Opc>) -> Tr.Tree<Sx.Opc>:
  match is_test:
    case True{}:
      Tr.Tree.set(Sx.Opc, Tr.Tree.set(Sx.Opc, t, U.U(u), opc), U.U(1n+u), Sx.Opc.Select{})
    case False{}:
      Tr.Tree.set(Sx.Opc, t, U.U(u), opc)

def OpcTree.exp(e: Sh.Exp, +n: Nat, t: Tr.Tree<Sx.Opc>) -> Tr.Tree<Sx.Opc>:
  match e:
    case Sh.Exp.k{_}:
      t
    case Sh.Exp.var{_}:
      Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Load{})
    case Sh.Exp.at{_, +i}:
      +j = Nat.add(n, Exp.size(i))
      Tr.Tree.set(Sx.Opc, Tr.Tree.set(Sx.Opc, OpcTree.exp(i, n, t), U.U(j), Sx.Opc.AccessChain{}), U.U(1n+j), Sx.Opc.Load{})
    case Sh.Exp.op{+o, +x, +y}:
      +jx = Nat.add(n, Exp.size(x))
      +u = Nat.add(jx, Exp.size(y))
      OpcTree.bin(Sh.Bin.is_test(o), Tt.Bin.opc(o), u, OpcTree.exp(y, jx, OpcTree.exp(x, n, t)))
    case Sh.Exp.ones{+x}:
      Tr.Tree.set(Sx.Opc, OpcTree.exp(x, n, t), U.U(Nat.add(n, Exp.size(x))), Sx.Opc.BitCount{})
    case Sh.Exp.pick{+c, +x, +y}:
      +tc = Nat.add(n, Exp.size(c))
      +nx = Nat.add(1n+tc, Exp.size(x))
      +ny = Nat.add(nx, Exp.size(y))
      +t1 = Tr.Tree.set(Sx.Opc, OpcTree.exp(c, n, t), U.U(tc), Sx.Opc.INotEqual{})
      Tr.Tree.set(Sx.Opc, OpcTree.exp(y, nx, OpcTree.exp(x, 1n+tc, t1)), U.U(ny), Sx.Opc.Select{})
    case Sh.Exp.lane{}:
      Tr.Tree.set(Sx.Opc, Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Load{}), U.U(1n+n), Sx.Opc.CompositeExtract{})

def OpcTree.code(c: Sh.Code, +n: Nat, +j: Nat, t: Tr.Tree<Sx.Opc>) -> Tr.Tree<Sx.Opc>:
  match c:
    case Sh.Code.end{}:
      t
    case Sh.Code.set{_, +e, d}:
      OpcTree.code(d, Nat.add(n, Exp.size(e)), j, OpcTree.exp(e, n, t))
    case Sh.Code.put{_, +i, +e, d}:
      +ni = Nat.add(n, Exp.size(i))
      +p = Nat.add(ni, Exp.size(e))
      OpcTree.code(d, 1n+p, j, Tr.Tree.set(Sx.Opc, OpcTree.exp(e, ni, OpcTree.exp(i, n, t)), U.U(p), Sx.Opc.AccessChain{}))
    case Sh.Code.if{+e, +a, +b, d}:
      +l = Nat.add(n, Exp.size(e))
      +na : Nat = 4n+l
      +nb = Nat.add(na, Code.size(a))
      +nd = Nat.add(nb, Code.size(b))
      +t1 = Tr.Tree.set(Sx.Opc, Tr.Tree.set(Sx.Opc, OpcTree.exp(e, n, t), U.U(3n+l), Sx.Opc.INotEqual{}), U.U(1n+l), Sx.Opc.Label{})
      +t2 = Tr.Tree.set(Sx.Opc, OpcTree.code(a, na, j, t1), U.U(2n+l), Sx.Opc.Label{})
      +t3 = Tr.Tree.set(Sx.Opc, OpcTree.code(b, nb, j, t2), U.U(l), Sx.Opc.Label{})
      OpcTree.code(d, nd, j, t3)
    case Sh.Code.switch{+e, +cs, d}:
      +l = Nat.add(n, Exp.size(e))
      +na = Nat.add(1n+l, Cases.len(cs))
      +nd = Nat.add(na, Code.size(cs))
      +t1 = Tr.Tree.set(Sx.Opc, OpcTree.code(cs, na, l, OpcTree.exp(e, n, t)), U.U(l), Sx.Opc.Label{})
      OpcTree.code(d, nd, j, t1)
    case Sh.Code.case{+a, cs}:
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(1n+j), Sx.Opc.Label{})
      OpcTree.code(cs, Nat.add(n, Code.size(a)), 1n+j, OpcTree.code(a, n, j, t1))

def OpcTree.loop(+h: Nat, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, t0: Tr.Tree<Sx.Opc>) -> Tr.Tree<Sx.Opc>:
  +nt : Nat = 4n+h
  +y = Nat.add(nt, Exp.size(t))
  +nb : Nat = 1n+y
  +nc = Nat.add(nb, Code.size(b))
  +t1 = Tr.Tree.set(Sx.Opc, t0, U.U(h), Sx.Opc.Label{})
  +t2 = Tr.Tree.set(Sx.Opc, OpcTree.exp(t, nt, t1), U.U(y), Sx.Opc.INotEqual{})
  +t3 = Tr.Tree.set(Sx.Opc, t2, U.U(1n+h), Sx.Opc.Label{})
  +t4 = Tr.Tree.set(Sx.Opc, OpcTree.code(b, nb, 0n, t3), U.U(2n+h), Sx.Opc.Label{})
  +t5 = Tr.Tree.set(Sx.Opc, t4, U.U(3n+h), Sx.Opc.Label{})
  OpcTree.code(c, nc, 0n, t5)

def OpcTree.main(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, t0: Tr.Tree<Sx.Opc>) -> Tr.Tree<Sx.Opc>:
  +t1 = Tr.Tree.set(Sx.Opc, t0, 13, Sx.Opc.Function{})
  +t2 = Tr.Tree.set(Sx.Opc, t1, 120, Sx.Opc.Label{})
  +t3 = OpcTree.vars(28n, 92n, t2)
  +t4 = OpcTree.code(a, 121n, 0n, t3)
  OpcTree.loop(Nat.add(121n, Code.size(a)), t, b, c, t4)

def OpcTree.shader(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) -> Tr.Tree<Sx.Opc>:
  OpcTree.main(a, t, b, c, OpcTree.globals(OpcTree.consts(Ks.KS(), 18n, OpcTree.head())))

# Outside-interval preservation for OpcTree
# -----------------------------------------

def opc.set.ne(+t: Tr.Tree<Sx.Opc>, +m: Nat, +o: Sx.Opc, +k: Nat, +fm: {N.fits(32n, m) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  hne: {Nat.is_eq(k, m) == False{} : Bool}) -> {Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, t, U.U(m), o), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  T.other(Sx.Opc, U.U(k), U.U(m), o, t, Equal.trans(Bool, U32.is_eq(U.U(k), U.U(m)), Nat.is_eq(k, m), False{}, u32.eq.nat(k, m, fk, fm), hne))

def opc.set.lt(+t: Tr.Tree<Sx.Opc>, +m: Nat, +o: Sx.Opc, +k: Nat, +fm: {N.fits(32n, m) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  hlt: {Nat.is_lt(k, m) == True{} : Bool}) -> {Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, t, U.U(m), o), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  T.other(Sx.Opc, U.U(k), U.U(m), o, t, u32.ne.of.lt(k, m, fk, fm, hlt))

def opc.set.gt(+t: Tr.Tree<Sx.Opc>, +m: Nat, +o: Sx.Opc, +k: Nat, +fm: {N.fits(32n, m) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  hle: {Nat.is_le(1n+m, k) == True{} : Bool}) -> {Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, t, U.U(m), o), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  T.other(Sx.Opc, U.U(k), U.U(m), o, t, u32.ne.of.gt(k, m, fk, fm, K.le.lt(m, k, hle)))

def opc.head.free(+k: Nat, +fk: {N.fits(32n, k) == True{} : Bool}, +h12: {Nat.is_le(12n, k) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.head(), U.U(k)) == None{} : Maybe<&2, Sx.Opc>}:
  +t1 = Tr.Tree.set(Sx.Opc, Tr.Tree.none{}, 1, Sx.Opc.TypeVoid{})
  +t2 = Tr.Tree.set(Sx.Opc, t1, 2, Sx.Opc.TypeBool{})
  +t3 = Tr.Tree.set(Sx.Opc, t2, 3, Sx.Opc.TypeInt{})
  +t4 = Tr.Tree.set(Sx.Opc, t3, 4, Sx.Opc.TypeVector{})
  +t5 = Tr.Tree.set(Sx.Opc, t4, 5, Sx.Opc.TypeRuntimeArray{})
  +t6 = Tr.Tree.set(Sx.Opc, t5, 6, Sx.Opc.TypeStruct{})
  +t7 = Tr.Tree.set(Sx.Opc, t6, 7, Sx.Opc.TypePointer{})
  +t8 = Tr.Tree.set(Sx.Opc, t7, 8, Sx.Opc.TypePointer{})
  +t9 = Tr.Tree.set(Sx.Opc, t8, 9, Sx.Opc.TypePointer{})
  +t10 = Tr.Tree.set(Sx.Opc, t9, 10, Sx.Opc.TypePointer{})
  +h11 = K.le.trans(11n, 12n, k, {==}, h12)
  +h10 = K.le.trans(10n, 12n, k, {==}, h12)
  +h9 = K.le.trans(9n, 12n, k, {==}, h12)
  +h8 = K.le.trans(8n, 12n, k, {==}, h12)
  +h7 = K.le.trans(7n, 12n, k, {==}, h12)
  +h6 = K.le.trans(6n, 12n, k, {==}, h12)
  +h5 = K.le.trans(5n, 12n, k, {==}, h12)
  +h4 = K.le.trans(4n, 12n, k, {==}, h12)
  +h3 = K.le.trans(3n, 12n, k, {==}, h12)
  +h2 = K.le.trans(2n, 12n, k, {==}, h12)
  Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.head(), U.U(k)), Tr.Tree.get(Sx.Opc, t10, U.U(k)), None{},
    opc.set.gt(t10, 11n, Sx.Opc.TypeFunction{}, k, {==}, fk, h12),
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t10, U.U(k)), Tr.Tree.get(Sx.Opc, t9, U.U(k)), None{},
      opc.set.gt(t9, 10n, Sx.Opc.TypePointer{}, k, {==}, fk, h11),
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t9, U.U(k)), Tr.Tree.get(Sx.Opc, t8, U.U(k)), None{},
        opc.set.gt(t8, 9n, Sx.Opc.TypePointer{}, k, {==}, fk, h10),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t8, U.U(k)), Tr.Tree.get(Sx.Opc, t7, U.U(k)), None{},
          opc.set.gt(t7, 8n, Sx.Opc.TypePointer{}, k, {==}, fk, h9),
          Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t7, U.U(k)), Tr.Tree.get(Sx.Opc, t6, U.U(k)), None{},
            opc.set.gt(t6, 7n, Sx.Opc.TypePointer{}, k, {==}, fk, h8),
            Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t6, U.U(k)), Tr.Tree.get(Sx.Opc, t5, U.U(k)), None{},
              opc.set.gt(t5, 6n, Sx.Opc.TypeStruct{}, k, {==}, fk, h7),
              Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t5, U.U(k)), Tr.Tree.get(Sx.Opc, t4, U.U(k)), None{},
                opc.set.gt(t4, 5n, Sx.Opc.TypeRuntimeArray{}, k, {==}, fk, h6),
                Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t4, U.U(k)), Tr.Tree.get(Sx.Opc, t3, U.U(k)), None{},
                  opc.set.gt(t3, 4n, Sx.Opc.TypeVector{}, k, {==}, fk, h5),
                  Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t3, U.U(k)), Tr.Tree.get(Sx.Opc, t2, U.U(k)), None{},
                    opc.set.gt(t2, 3n, Sx.Opc.TypeInt{}, k, {==}, fk, h4),
                    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t2, U.U(k)), Tr.Tree.get(Sx.Opc, t1, U.U(k)), None{},
                      opc.set.gt(t1, 2n, Sx.Opc.TypeBool{}, k, {==}, fk, h3),
                      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, Tr.Tree.none{}, U.U(k)), None{},
                        opc.set.gt(Tr.Tree.none{}, 1n, Sx.Opc.TypeVoid{}, k, {==}, fk, h2),
                        T.none(Sx.Opc, U.U(k)))))))))))))

def opc.consts.below(ks: List<&2, U32>, +n: Nat, +t: Tr.Tree<Sx.Opc>, +k: Nat,
  +fh: {N.fits(32n, Nat.add(n, K.len(U32, ks))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +hlt: {Nat.is_lt(k, n) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.consts(ks, n, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  match ks:
    case Nil{}:
      {==}
    case Con{_, +more}:
      +fn = N.fits.le(32n, n, Nat.add(n, 1n+K.len(U32, more)), K.le.add(n, 1n+K.len(U32, more)), fh)
      +fh2 : {N.fits(32n, Nat.add(1n+n, K.len(U32, more))) == True{} : Bool} = (%K.add.succ(n, K.len(U32, more)) : {N.fits(32n, _) == True{} : Bool}; fh)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Constant{})
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.consts(more, 1n+n, t1), U.U(k)), Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.consts.below(more, 1n+n, t1, k, fh2, fk, K.lt.succ(k, n, hlt)),
        opc.set.lt(t, n, Sx.Opc.Constant{}, k, fn, fk, hlt))

def opc.consts.above(ks: List<&2, U32>, +n: Nat, +t: Tr.Tree<Sx.Opc>, +k: Nat,
  +fh: {N.fits(32n, Nat.add(n, K.len(U32, ks))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(n, K.len(U32, ks)), k) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.consts(ks, n, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  match ks hle:
    case Nil{} _:
      {==}
    case Con{_, +more} +hle0:
      +fn = N.fits.le(32n, n, Nat.add(n, 1n+K.len(U32, more)), K.le.add(n, 1n+K.len(U32, more)), fh)
      +fh2 : {N.fits(32n, Nat.add(1n+n, K.len(U32, more))) == True{} : Bool} = (%K.add.succ(n, K.len(U32, more)) : {N.fits(32n, _) == True{} : Bool}; fh)
      +hle2 : {Nat.is_le(Nat.add(1n+n, K.len(U32, more)), k) == True{} : Bool} = (%K.add.succ(n, K.len(U32, more)) : {Nat.is_le(_, k) == True{} : Bool}; hle0)
      +h1k = K.le.trans(1n+n, Nat.add(1n+n, K.len(U32, more)), k, K.le.add(1n+n, K.len(U32, more)), hle2)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Constant{})
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.consts(more, 1n+n, t1), U.U(k)), Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.consts.above(more, 1n+n, t1, k, fh2, fk, hle2),
        opc.set.gt(t, n, Sx.Opc.Constant{}, k, fn, fk, h1k))

def opc.vars.below(m: Nat, +n: Nat, +t: Tr.Tree<Sx.Opc>, +k: Nat,
  +fh: {N.fits(32n, Nat.add(n, m)) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +hlt: {Nat.is_lt(k, n) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.vars(m, n, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  match m:
    case 0n:
      {==}
    case 1n++p:
      +fn = N.fits.le(32n, n, Nat.add(n, 1n+p), K.le.add(n, 1n+p), fh)
      +fh2 : {N.fits(32n, Nat.add(1n+n, p)) == True{} : Bool} = (%K.add.succ(n, p) : {N.fits(32n, _) == True{} : Bool}; fh)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Variable{})
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.vars(p, 1n+n, t1), U.U(k)), Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.vars.below(p, 1n+n, t1, k, fh2, fk, K.lt.succ(k, n, hlt)),
        opc.set.lt(t, n, Sx.Opc.Variable{}, k, fn, fk, hlt))

def opc.vars.above(m: Nat, +n: Nat, +t: Tr.Tree<Sx.Opc>, +k: Nat,
  +fh: {N.fits(32n, Nat.add(n, m)) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(n, m), k) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.vars(m, n, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  match m hle:
    case 0n _:
      {==}
    case 1n++p +hle0:
      +fn = N.fits.le(32n, n, Nat.add(n, 1n+p), K.le.add(n, 1n+p), fh)
      +fh2 : {N.fits(32n, Nat.add(1n+n, p)) == True{} : Bool} = (%K.add.succ(n, p) : {N.fits(32n, _) == True{} : Bool}; fh)
      +hle2 : {Nat.is_le(Nat.add(1n+n, p), k) == True{} : Bool} = (%K.add.succ(n, p) : {Nat.is_le(_, k) == True{} : Bool}; hle0)
      +h1k = K.le.trans(1n+n, Nat.add(1n+n, p), k, K.le.add(1n+n, p), hle2)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Variable{})
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.vars(p, 1n+n, t1), U.U(k)), Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.vars.above(p, 1n+n, t1, k, fh2, fk, hle2),
        opc.set.gt(t, n, Sx.Opc.Variable{}, k, fn, fk, h1k))

def opc.bin.below(is_test: Bool, +opc: Sx.Opc, +u: Nat, +t: Tr.Tree<Sx.Opc>, +k: Nat,
  +fh: {N.fits(32n, Nat.add(u, Bin.size(is_test))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +hlt: {Nat.is_lt(k, u) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.bin(is_test, opc, u, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  match is_test fh:
    case True{} +fh0:
      +fh2 : {N.fits(32n, 2n+u) == True{} : Bool} = (%nat.add2(u) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fu1 = N.fits.le(32n, 1n+u, 2n+u, K.le.succ(1n+u, 1n+u, K.le.refl(1n+u)), fh2)
      +fu = N.fits.le(32n, u, 1n+u, K.le.succ(u, u, K.le.refl(u)), fu1)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(u), opc)
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, t1, U.U(1n+u), Sx.Opc.Select{}), U.U(k)), Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.set.lt(t1, 1n+u, Sx.Opc.Select{}, k, fu1, fk, K.lt.succ(k, u, hlt)),
        opc.set.lt(t, u, opc, k, fu, fk, hlt))
    case False{} +fh0:
      +fu = N.fits.le(32n, u, Nat.add(u, 1n), K.le.add(u, 1n), fh0)
      opc.set.lt(t, u, opc, k, fu, fk, hlt)

def opc.bin.above(is_test: Bool, +opc: Sx.Opc, +u: Nat, +t: Tr.Tree<Sx.Opc>, +k: Nat,
  +fh: {N.fits(32n, Nat.add(u, Bin.size(is_test))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(u, Bin.size(is_test)), k) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.bin(is_test, opc, u, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  match is_test fh hle:
    case True{} +fh0 +hle0:
      +fh2 : {N.fits(32n, 2n+u) == True{} : Bool} = (%nat.add2(u) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +hle2 : {Nat.is_le(2n+u, k) == True{} : Bool} = (%nat.add2(u) : {Nat.is_le(_, k) == True{} : Bool}; hle0)
      +fu1 = N.fits.le(32n, 1n+u, 2n+u, K.le.succ(1n+u, 1n+u, K.le.refl(1n+u)), fh2)
      +fu = N.fits.le(32n, u, 1n+u, K.le.succ(u, u, K.le.refl(u)), fu1)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(u), opc)
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, t1, U.U(1n+u), Sx.Opc.Select{}), U.U(k)), Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.set.gt(t1, 1n+u, Sx.Opc.Select{}, k, fu1, fk, hle2),
        opc.set.gt(t, u, opc, k, fu, fk, K.le.trans(1n+u, 2n+u, k, K.le.succ(1n+u, 1n+u, K.le.refl(1n+u)), hle2)))
    case False{} +fh0 +hle0:
      +hle1 : {Nat.is_le(1n+u, k) == True{} : Bool} = (%nat.add1(u) : {Nat.is_le(_, k) == True{} : Bool}; hle0)
      +fu = N.fits.le(32n, u, Nat.add(u, 1n), K.le.add(u, 1n), fh0)
      opc.set.gt(t, u, opc, k, fu, fk, hle1)

def opc.exp.below(e: Sh.Exp, +n: Nat, +t: Tr.Tree<Sx.Opc>, +k: Nat,
  +fh: {N.fits(32n, Nat.add(n, Exp.size(e))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +hlt: {Nat.is_lt(k, n) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.exp(e, n, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  match e fh:
    case Sh.Exp.k{_} _:
      {==}
    case Sh.Exp.var{_} +fh0:
      +fn = N.fits.le(32n, n, Nat.add(n, 1n), K.le.add(n, 1n), fh0)
      opc.set.lt(t, n, Sx.Opc.Load{}, k, fn, fk, hlt)
    case Sh.Exp.at{_, +i} +fh0:
      +j = Nat.add(n, Exp.size(i))
      +eq2 : {Nat.add(n, 2n+Exp.size(i)) == 2n+j : Nat} =
        Equal.trans(Nat, Nat.add(n, 2n+Exp.size(i)), 1n+Nat.add(n, 1n+Exp.size(i)), 2n+j, K.add.succ(n, 1n+Exp.size(i)),
          Equal.cong(Nat, Nat, z => 1n+z, Nat.add(n, 1n+Exp.size(i)), 1n+j, K.add.succ(n, Exp.size(i))))
      +fh2 : {N.fits(32n, 2n+j) == True{} : Bool} = (%eq2 : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fj1 = N.fits.le(32n, 1n+j, 2n+j, K.le.succ(1n+j, 1n+j, K.le.refl(1n+j)), fh2)
      +fj = N.fits.le(32n, j, 1n+j, K.le.succ(j, j, K.le.refl(j)), fj1)
      +hkj = K.lt.le.lt(k, n, j, hlt, K.le.add(n, Exp.size(i)))
      +ti = OpcTree.exp(i, n, t)
      +ta = Tr.Tree.set(Sx.Opc, ti, U.U(j), Sx.Opc.AccessChain{})
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, ta, U.U(1n+j), Sx.Opc.Load{}), U.U(k)), Tr.Tree.get(Sx.Opc, ta, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.set.lt(ta, 1n+j, Sx.Opc.Load{}, k, fj1, fk, K.lt.succ(k, j, hkj)),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, ta, U.U(k)), Tr.Tree.get(Sx.Opc, ti, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
          opc.set.lt(ti, j, Sx.Opc.AccessChain{}, k, fj, fk, hkj),
          opc.exp.below(i, n, t, k, fj, fk, hlt)))
    case Sh.Exp.op{+o, +x, +y} +fh0:
      +jx = Nat.add(n, Exp.size(x))
      +u = Nat.add(jx, Exp.size(y))
      +end = Nat.add(u, Bin.size(Sh.Bin.is_test(o)))
      +eq_e : {Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))) == end : Nat} =
        Equal.sym(Nat, end, Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))),
          Equal.trans(Nat, Nat.add(Nat.add(jx, Exp.size(y)), Bin.size(Sh.Bin.is_test(o))),
            Nat.add(jx, Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o)))),
            Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))),
            K.add.assoc(jx, Exp.size(y), Bin.size(Sh.Bin.is_test(o))),
            K.add.assoc(n, Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))))
      +fe : {N.fits(32n, end) == True{} : Bool} = (%eq_e : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fu = N.fits.le(32n, u, end, K.le.add(u, Bin.size(Sh.Bin.is_test(o))), fe)
      +fjx = N.fits.le(32n, jx, u, K.le.add(jx, Exp.size(y)), fu)
      +tx = OpcTree.exp(x, n, t)
      +ty = OpcTree.exp(y, jx, tx)
      +hkjx = K.lt.le.lt(k, n, jx, hlt, K.le.add(n, Exp.size(x)))
      +hku = K.lt.le.lt(k, jx, u, hkjx, K.le.add(jx, Exp.size(y)))
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.bin(Sh.Bin.is_test(o), Tt.Bin.opc(o), u, ty), U.U(k)), Tr.Tree.get(Sx.Opc, ty, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.bin.below(Sh.Bin.is_test(o), Tt.Bin.opc(o), u, ty, k, fe, fk, hku),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, ty, U.U(k)), Tr.Tree.get(Sx.Opc, tx, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
          opc.exp.below(y, jx, tx, k, fu, fk, hkjx),
          opc.exp.below(x, n, t, k, fjx, fk, hlt)))
    case Sh.Exp.ones{+x} +fh0:
      +jx = Nat.add(n, Exp.size(x))
      +fh1 : {N.fits(32n, 1n+jx) == True{} : Bool} = (%K.add.succ(n, Exp.size(x)) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fjx = N.fits.le(32n, jx, 1n+jx, K.le.succ(jx, jx, K.le.refl(jx)), fh1)
      +tx = OpcTree.exp(x, n, t)
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, tx, U.U(jx), Sx.Opc.BitCount{}), U.U(k)), Tr.Tree.get(Sx.Opc, tx, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.set.lt(tx, jx, Sx.Opc.BitCount{}, k, fjx, fk, K.lt.le.lt(k, n, jx, hlt, K.le.add(n, Exp.size(x)))),
        opc.exp.below(x, n, t, k, fjx, fk, hlt))
    case Sh.Exp.pick{+c, +x, +y} +fh0:
      +tc = Nat.add(n, Exp.size(c))
      +nx = Nat.add(1n+tc, Exp.size(x))
      +ny = Nat.add(nx, Exp.size(y))
      +eq_e : {Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))) == 1n+ny : Nat} =
        Equal.sym(Nat, 1n+ny, Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
          Equal.trans(Nat, 1n+Nat.add(nx, Exp.size(y)), Nat.add(nx, 1n+Exp.size(y)),
            Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
            Equal.sym(Nat, Nat.add(nx, 1n+Exp.size(y)), 1n+Nat.add(nx, Exp.size(y)), K.add.succ(nx, Exp.size(y))),
            Equal.trans(Nat, Nat.add(Nat.add(1n+tc, Exp.size(x)), 1n+Exp.size(y)), 1n+Nat.add(tc, Nat.add(Exp.size(x), 1n+Exp.size(y))),
              Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
              K.add.assoc(1n+tc, Exp.size(x), 1n+Exp.size(y)),
              Equal.trans(Nat, 1n+Nat.add(tc, Nat.add(Exp.size(x), 1n+Exp.size(y))), Nat.add(tc, 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))),
                Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
                Equal.sym(Nat, Nat.add(tc, 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))), 1n+Nat.add(tc, Nat.add(Exp.size(x), 1n+Exp.size(y))), K.add.succ(tc, Nat.add(Exp.size(x), 1n+Exp.size(y)))),
                K.add.assoc(n, Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))))))
      +fe : {N.fits(32n, 1n+ny) == True{} : Bool} = (%eq_e : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fny = N.fits.le(32n, ny, 1n+ny, K.le.succ(ny, ny, K.le.refl(ny)), fe)
      +fnx = N.fits.le(32n, nx, ny, K.le.add(nx, Exp.size(y)), fny)
      +ftc1 = N.fits.le(32n, 1n+tc, nx, K.le.add(1n+tc, Exp.size(x)), fnx)
      +ftc = N.fits.le(32n, tc, 1n+tc, K.le.succ(tc, tc, K.le.refl(tc)), ftc1)
      +hktc = K.lt.le.lt(k, n, tc, hlt, K.le.add(n, Exp.size(c)))
      +hktc1 = K.lt.succ(k, tc, hktc)
      +hknx = K.lt.le.lt(k, 1n+tc, nx, hktc1, K.le.add(1n+tc, Exp.size(x)))
      +hkny = K.lt.le.lt(k, nx, ny, hknx, K.le.add(nx, Exp.size(y)))
      +tc0 = OpcTree.exp(c, n, t)
      +t1 = Tr.Tree.set(Sx.Opc, tc0, U.U(tc), Sx.Opc.INotEqual{})
      +t2 = OpcTree.exp(x, 1n+tc, t1)
      +t3 = OpcTree.exp(y, nx, t2)
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, t3, U.U(ny), Sx.Opc.Select{}), U.U(k)), Tr.Tree.get(Sx.Opc, t3, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.set.lt(t3, ny, Sx.Opc.Select{}, k, fny, fk, hkny),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t3, U.U(k)), Tr.Tree.get(Sx.Opc, t2, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
          opc.exp.below(y, nx, t2, k, fny, fk, hknx),
          Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t2, U.U(k)), Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
            opc.exp.below(x, 1n+tc, t1, k, fnx, fk, hktc1),
            Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, tc0, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
              opc.set.lt(tc0, tc, Sx.Opc.INotEqual{}, k, ftc, fk, hktc),
              opc.exp.below(c, n, t, k, ftc, fk, hlt)))))
    case Sh.Exp.lane{} +fh0:
      +fh2 : {N.fits(32n, 2n+n) == True{} : Bool} = (%nat.add2(n) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fn1 = N.fits.le(32n, 1n+n, 2n+n, K.le.succ(1n+n, 1n+n, K.le.refl(1n+n)), fh2)
      +fn = N.fits.le(32n, n, 1n+n, K.le.succ(n, n, K.le.refl(n)), fn1)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Load{})
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, t1, U.U(1n+n), Sx.Opc.CompositeExtract{}), U.U(k)), Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.set.lt(t1, 1n+n, Sx.Opc.CompositeExtract{}, k, fn1, fk, K.lt.succ(k, n, hlt)),
        opc.set.lt(t, n, Sx.Opc.Load{}, k, fn, fk, hlt))

def opc.exp.above(e: Sh.Exp, +n: Nat, +t: Tr.Tree<Sx.Opc>, +k: Nat,
  +fh: {N.fits(32n, Nat.add(n, Exp.size(e))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(n, Exp.size(e)), k) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.exp(e, n, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  match e fh hle:
    case Sh.Exp.k{_} _ _:
      {==}
    case Sh.Exp.var{_} +fh0 +hle0:
      +hle1 : {Nat.is_le(1n+n, k) == True{} : Bool} = (%nat.add1(n) : {Nat.is_le(_, k) == True{} : Bool}; hle0)
      +fn = N.fits.le(32n, n, Nat.add(n, 1n), K.le.add(n, 1n), fh0)
      opc.set.gt(t, n, Sx.Opc.Load{}, k, fn, fk, hle1)
    case Sh.Exp.at{_, +i} +fh0 +hle0:
      +j = Nat.add(n, Exp.size(i))
      +eq2 : {Nat.add(n, 2n+Exp.size(i)) == 2n+j : Nat} =
        Equal.trans(Nat, Nat.add(n, 2n+Exp.size(i)), 1n+Nat.add(n, 1n+Exp.size(i)), 2n+j, K.add.succ(n, 1n+Exp.size(i)),
          Equal.cong(Nat, Nat, z => 1n+z, Nat.add(n, 1n+Exp.size(i)), 1n+j, K.add.succ(n, Exp.size(i))))
      +fh2 : {N.fits(32n, 2n+j) == True{} : Bool} = (%eq2 : {N.fits(32n, _) == True{} : Bool}; fh0)
      +hle2 : {Nat.is_le(2n+j, k) == True{} : Bool} = (%eq2 : {Nat.is_le(_, k) == True{} : Bool}; hle0)
      +fj1 = N.fits.le(32n, 1n+j, 2n+j, K.le.succ(1n+j, 1n+j, K.le.refl(1n+j)), fh2)
      +fj = N.fits.le(32n, j, 1n+j, K.le.succ(j, j, K.le.refl(j)), fj1)
      +hle1 = K.le.trans(1n+j, 2n+j, k, K.le.succ(1n+j, 1n+j, K.le.refl(1n+j)), hle2)
      +hlej = K.le.trans(j, 1n+j, k, K.le.succ(j, j, K.le.refl(j)), hle1)
      +ti = OpcTree.exp(i, n, t)
      +ta = Tr.Tree.set(Sx.Opc, ti, U.U(j), Sx.Opc.AccessChain{})
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, ta, U.U(1n+j), Sx.Opc.Load{}), U.U(k)), Tr.Tree.get(Sx.Opc, ta, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.set.gt(ta, 1n+j, Sx.Opc.Load{}, k, fj1, fk, hle2),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, ta, U.U(k)), Tr.Tree.get(Sx.Opc, ti, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
          opc.set.gt(ti, j, Sx.Opc.AccessChain{}, k, fj, fk, hle1),
          opc.exp.above(i, n, t, k, fj, fk, hlej)))
    case Sh.Exp.op{+o, +x, +y} +fh0 +hle0:
      +jx = Nat.add(n, Exp.size(x))
      +u = Nat.add(jx, Exp.size(y))
      +end = Nat.add(u, Bin.size(Sh.Bin.is_test(o)))
      +eq_e : {Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))) == end : Nat} =
        Equal.sym(Nat, end, Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))),
          Equal.trans(Nat, Nat.add(Nat.add(jx, Exp.size(y)), Bin.size(Sh.Bin.is_test(o))),
            Nat.add(jx, Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o)))),
            Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))),
            K.add.assoc(jx, Exp.size(y), Bin.size(Sh.Bin.is_test(o))),
            K.add.assoc(n, Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))))
      +fe : {N.fits(32n, end) == True{} : Bool} = (%eq_e : {N.fits(32n, _) == True{} : Bool}; fh0)
      +hlee : {Nat.is_le(end, k) == True{} : Bool} = (%eq_e : {Nat.is_le(_, k) == True{} : Bool}; hle0)
      +fu = N.fits.le(32n, u, end, K.le.add(u, Bin.size(Sh.Bin.is_test(o))), fe)
      +fjx = N.fits.le(32n, jx, u, K.le.add(jx, Exp.size(y)), fu)
      +hlu = K.le.trans(u, end, k, K.le.add(u, Bin.size(Sh.Bin.is_test(o))), hlee)
      +hljx = K.le.trans(jx, u, k, K.le.add(jx, Exp.size(y)), hlu)
      +tx = OpcTree.exp(x, n, t)
      +ty = OpcTree.exp(y, jx, tx)
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.bin(Sh.Bin.is_test(o), Tt.Bin.opc(o), u, ty), U.U(k)), Tr.Tree.get(Sx.Opc, ty, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.bin.above(Sh.Bin.is_test(o), Tt.Bin.opc(o), u, ty, k, fe, fk, hlee),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, ty, U.U(k)), Tr.Tree.get(Sx.Opc, tx, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
          opc.exp.above(y, jx, tx, k, fu, fk, hlu),
          opc.exp.above(x, n, t, k, fjx, fk, hljx)))
    case Sh.Exp.ones{+x} +fh0 +hle0:
      +jx = Nat.add(n, Exp.size(x))
      +fh1 : {N.fits(32n, 1n+jx) == True{} : Bool} = (%K.add.succ(n, Exp.size(x)) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +hle1 : {Nat.is_le(1n+jx, k) == True{} : Bool} = (%K.add.succ(n, Exp.size(x)) : {Nat.is_le(_, k) == True{} : Bool}; hle0)
      +fjx = N.fits.le(32n, jx, 1n+jx, K.le.succ(jx, jx, K.le.refl(jx)), fh1)
      +tx = OpcTree.exp(x, n, t)
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, tx, U.U(jx), Sx.Opc.BitCount{}), U.U(k)), Tr.Tree.get(Sx.Opc, tx, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.set.gt(tx, jx, Sx.Opc.BitCount{}, k, fjx, fk, hle1),
        opc.exp.above(x, n, t, k, fjx, fk, K.le.trans(jx, 1n+jx, k, K.le.succ(jx, jx, K.le.refl(jx)), hle1)))
    case Sh.Exp.pick{+c, +x, +y} +fh0 +hle0:
      +tc = Nat.add(n, Exp.size(c))
      +nx = Nat.add(1n+tc, Exp.size(x))
      +ny = Nat.add(nx, Exp.size(y))
      +eq_e : {Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))) == 1n+ny : Nat} =
        Equal.sym(Nat, 1n+ny, Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
          Equal.trans(Nat, 1n+Nat.add(nx, Exp.size(y)), Nat.add(nx, 1n+Exp.size(y)),
            Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
            Equal.sym(Nat, Nat.add(nx, 1n+Exp.size(y)), 1n+Nat.add(nx, Exp.size(y)), K.add.succ(nx, Exp.size(y))),
            Equal.trans(Nat, Nat.add(Nat.add(1n+tc, Exp.size(x)), 1n+Exp.size(y)), 1n+Nat.add(tc, Nat.add(Exp.size(x), 1n+Exp.size(y))),
              Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
              K.add.assoc(1n+tc, Exp.size(x), 1n+Exp.size(y)),
              Equal.trans(Nat, 1n+Nat.add(tc, Nat.add(Exp.size(x), 1n+Exp.size(y))), Nat.add(tc, 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))),
                Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
                Equal.sym(Nat, Nat.add(tc, 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))), 1n+Nat.add(tc, Nat.add(Exp.size(x), 1n+Exp.size(y))), K.add.succ(tc, Nat.add(Exp.size(x), 1n+Exp.size(y)))),
                K.add.assoc(n, Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))))))
      +fe : {N.fits(32n, 1n+ny) == True{} : Bool} = (%eq_e : {N.fits(32n, _) == True{} : Bool}; fh0)
      +hle1 : {Nat.is_le(1n+ny, k) == True{} : Bool} = (%eq_e : {Nat.is_le(_, k) == True{} : Bool}; hle0)
      +fny = N.fits.le(32n, ny, 1n+ny, K.le.succ(ny, ny, K.le.refl(ny)), fe)
      +fnx = N.fits.le(32n, nx, ny, K.le.add(nx, Exp.size(y)), fny)
      +ftc1 = N.fits.le(32n, 1n+tc, nx, K.le.add(1n+tc, Exp.size(x)), fnx)
      +ftc = N.fits.le(32n, tc, 1n+tc, K.le.succ(tc, tc, K.le.refl(tc)), ftc1)
      +hny = K.le.trans(ny, 1n+ny, k, K.le.succ(ny, ny, K.le.refl(ny)), hle1)
      +hnx = K.le.trans(nx, ny, k, K.le.add(nx, Exp.size(y)), hny)
      +htc1 = K.le.trans(1n+tc, nx, k, K.le.add(1n+tc, Exp.size(x)), hnx)
      +htc = K.le.trans(tc, 1n+tc, k, K.le.succ(tc, tc, K.le.refl(tc)), htc1)
      +tc0 = OpcTree.exp(c, n, t)
      +t1 = Tr.Tree.set(Sx.Opc, tc0, U.U(tc), Sx.Opc.INotEqual{})
      +t2 = OpcTree.exp(x, 1n+tc, t1)
      +t3 = OpcTree.exp(y, nx, t2)
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, t3, U.U(ny), Sx.Opc.Select{}), U.U(k)), Tr.Tree.get(Sx.Opc, t3, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.set.gt(t3, ny, Sx.Opc.Select{}, k, fny, fk, hle1),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t3, U.U(k)), Tr.Tree.get(Sx.Opc, t2, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
          opc.exp.above(y, nx, t2, k, fny, fk, hny),
          Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t2, U.U(k)), Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
            opc.exp.above(x, 1n+tc, t1, k, fnx, fk, hnx),
            Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, tc0, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
              opc.set.gt(tc0, tc, Sx.Opc.INotEqual{}, k, ftc, fk, htc1),
              opc.exp.above(c, n, t, k, ftc, fk, htc)))))
    case Sh.Exp.lane{} +fh0 +hle0:
      +fh2 : {N.fits(32n, 2n+n) == True{} : Bool} = (%nat.add2(n) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +hle2 : {Nat.is_le(2n+n, k) == True{} : Bool} = (%nat.add2(n) : {Nat.is_le(_, k) == True{} : Bool}; hle0)
      +fn1 = N.fits.le(32n, 1n+n, 2n+n, K.le.succ(1n+n, 1n+n, K.le.refl(1n+n)), fh2)
      +fn = N.fits.le(32n, n, 1n+n, K.le.succ(n, n, K.le.refl(n)), fn1)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Load{})
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, t1, U.U(1n+n), Sx.Opc.CompositeExtract{}), U.U(k)), Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.set.gt(t1, 1n+n, Sx.Opc.CompositeExtract{}, k, fn1, fk, hle2),
        opc.set.gt(t, n, Sx.Opc.Load{}, k, fn, fk, K.le.trans(1n+n, 2n+n, k, K.le.succ(1n+n, 1n+n, K.le.refl(1n+n)), hle2)))

def opc.code.below(c: Sh.Code, is_case: Bool, +n: Nat, +j: Nat, +t: Tr.Tree<Sx.Opc>, +k: Nat,
  +hs: {Tf.StructOk(c, is_case) == True{} : Bool},
  +hj: {Nat.is_le(Bool.pick(Nat, is_case, Nat.add(1n+j, Cases.len(c)), 0n), n) == True{} : Bool},
  +fh: {N.fits(32n, Nat.add(n, Code.size(c))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +hlt: {Nat.is_lt(k, Bool.pick(Nat, is_case, 1n+j, n)) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.code(c, n, j, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  match c is_case hs hj fh hlt:
    case Sh.Code.end{} _ _ _ _ _:
      {==}
    case Sh.Code.set{_, +e, +d} False{} +hd _ +fh0 +hlt0:
      +ne = Nat.add(n, Exp.size(e))
      +fh_d : {N.fits(32n, Nat.add(ne, Code.size(d))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(ne, Code.size(d)), Nat.add(n, Nat.add(Exp.size(e), Code.size(d))), K.add.assoc(n, Exp.size(e), Code.size(d))) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fe = N.fits.le(32n, ne, Nat.add(ne, Code.size(d)), K.le.add(ne, Code.size(d)), fh_d)
      +te = OpcTree.exp(e, n, t)
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.code(d, ne, j, te), U.U(k)), Tr.Tree.get(Sx.Opc, te, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.code.below(d, False{}, ne, j, te, k, hd, nat.le.zero(ne), fh_d, fk, K.lt.le.lt(k, n, ne, hlt0, K.le.add(n, Exp.size(e)))),
        opc.exp.below(e, n, t, k, fe, fk, hlt0))
    case Sh.Code.put{_, +i, +e, +d} False{} +hd _ +fh0 +hlt0:
      +ni = Nat.add(n, Exp.size(i))
      +p = Nat.add(ni, Exp.size(e))
      +eq_d : {Nat.add(1n+p, Code.size(d)) == Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))) : Nat} =
        Equal.trans(Nat, 1n+Nat.add(p, Code.size(d)), Nat.add(p, 1n+Code.size(d)), Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))),
          Equal.sym(Nat, Nat.add(p, 1n+Code.size(d)), 1n+Nat.add(p, Code.size(d)), K.add.succ(p, Code.size(d))),
          Equal.trans(Nat, Nat.add(Nat.add(ni, Exp.size(e)), 1n+Code.size(d)), Nat.add(ni, Nat.add(Exp.size(e), 1n+Code.size(d))),
            Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))),
            K.add.assoc(ni, Exp.size(e), 1n+Code.size(d)), K.add.assoc(n, Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))))
      +fh_d : {N.fits(32n, Nat.add(1n+p, Code.size(d))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(1n+p, Code.size(d)), Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))), eq_d) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fp1 = N.fits.le(32n, 1n+p, Nat.add(1n+p, Code.size(d)), K.le.add(1n+p, Code.size(d)), fh_d)
      +fp = N.fits.le(32n, p, 1n+p, K.le.succ(p, p, K.le.refl(p)), fp1)
      +fni = N.fits.le(32n, ni, p, K.le.add(ni, Exp.size(e)), fp)
      +hkni = K.lt.le.lt(k, n, ni, hlt0, K.le.add(n, Exp.size(i)))
      +hkp = K.lt.le.lt(k, ni, p, hkni, K.le.add(ni, Exp.size(e)))
      +ti = OpcTree.exp(i, n, t)
      +te = OpcTree.exp(e, ni, ti)
      +tp = Tr.Tree.set(Sx.Opc, te, U.U(p), Sx.Opc.AccessChain{})
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.code(d, 1n+p, j, tp), U.U(k)), Tr.Tree.get(Sx.Opc, tp, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.code.below(d, False{}, 1n+p, j, tp, k, hd, nat.le.zero(1n+p), fh_d, fk, K.lt.succ(k, p, hkp)),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tp, U.U(k)), Tr.Tree.get(Sx.Opc, te, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
          opc.set.lt(te, p, Sx.Opc.AccessChain{}, k, fp, fk, hkp),
          Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, te, U.U(k)), Tr.Tree.get(Sx.Opc, ti, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
            opc.exp.below(e, ni, ti, k, fp, fk, hkni),
            opc.exp.below(i, n, t, k, fni, fk, hlt0))))
    case Sh.Code.if{+e, +a, +b, +d} False{} +hi _ +fh0 +hlt0:
      +ha = K.and.l(Tf.StructOk(a, False{}), Tf.StructOk(b, False{}) && Tf.StructOk(d, False{}), hi)
      +hbd = K.and.r(Tf.StructOk(a, False{}), Tf.StructOk(b, False{}) && Tf.StructOk(d, False{}), hi)
      +hb = K.and.l(Tf.StructOk(b, False{}), Tf.StructOk(d, False{}), hbd)
      +hd = K.and.r(Tf.StructOk(b, False{}), Tf.StructOk(d, False{}), hbd)
      +l = Nat.add(n, Exp.size(e))
      +na : Nat = 4n+l
      +nb = Nat.add(na, Code.size(a))
      +nd = Nat.add(nb, Code.size(b))
      +s_abd = Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d)))
      +eq_d : {Nat.add(nd, Code.size(d)) == Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(nb, Code.size(b)), Code.size(d)), Nat.add(nb, Nat.add(Code.size(b), Code.size(d))), Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)),
          K.add.assoc(nb, Code.size(b), Code.size(d)),
          Equal.trans(Nat, Nat.add(Nat.add(4n+l, Code.size(a)), Nat.add(Code.size(b), Code.size(d))), 4n+Nat.add(l, s_abd), Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)),
            K.add.assoc(4n+l, Code.size(a), Nat.add(Code.size(b), Code.size(d))),
            Equal.trans(Nat, 4n+Nat.add(l, s_abd), Nat.add(l, 4n+s_abd), Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)),
              Equal.sym(Nat, Nat.add(l, 4n+s_abd), 4n+Nat.add(l, s_abd), nat.add4.l(l, s_abd)), K.add.assoc(n, Exp.size(e), 4n+s_abd))))
      +fh_d : {N.fits(32n, Nat.add(nd, Code.size(d))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(nd, Code.size(d)), Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)), eq_d) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fnd = N.fits.le(32n, nd, Nat.add(nd, Code.size(d)), K.le.add(nd, Code.size(d)), fh_d)
      +fnb = N.fits.le(32n, nb, nd, K.le.add(nb, Code.size(b)), fnd)
      +fna = N.fits.le(32n, na, nb, K.le.add(na, Code.size(a)), fnb)
      +fl3 = N.fits.le(32n, 3n+l, na, K.le.succ(3n+l, 3n+l, K.le.refl(3n+l)), fna)
      +fl2 = N.fits.le(32n, 2n+l, 3n+l, K.le.succ(2n+l, 2n+l, K.le.refl(2n+l)), fl3)
      +fl1 = N.fits.le(32n, 1n+l, 2n+l, K.le.succ(1n+l, 1n+l, K.le.refl(1n+l)), fl2)
      +fl = N.fits.le(32n, l, 1n+l, K.le.succ(l, l, K.le.refl(l)), fl1)
      +hkl = K.lt.le.lt(k, n, l, hlt0, K.le.add(n, Exp.size(e)))
      +hkl1 = K.lt.succ(k, l, hkl)
      +hkl2 = K.lt.succ(k, 1n+l, hkl1)
      +hkl3 = K.lt.succ(k, 2n+l, hkl2)
      +hkna = K.lt.succ(k, 3n+l, hkl3)
      +hknb = K.lt.le.lt(k, na, nb, hkna, K.le.add(na, Code.size(a)))
      +hknd = K.lt.le.lt(k, nb, nd, hknb, K.le.add(nb, Code.size(b)))
      +te = OpcTree.exp(e, n, t)
      +t0a = Tr.Tree.set(Sx.Opc, te, U.U(3n+l), Sx.Opc.INotEqual{})
      +t1 = Tr.Tree.set(Sx.Opc, t0a, U.U(1n+l), Sx.Opc.Label{})
      +ta = OpcTree.code(a, na, j, t1)
      +t2 = Tr.Tree.set(Sx.Opc, ta, U.U(2n+l), Sx.Opc.Label{})
      +tb = OpcTree.code(b, nb, j, t2)
      +t3 = Tr.Tree.set(Sx.Opc, tb, U.U(l), Sx.Opc.Label{})
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.code(d, nd, j, t3), U.U(k)), Tr.Tree.get(Sx.Opc, t3, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.code.below(d, False{}, nd, j, t3, k, hd, nat.le.zero(nd), fh_d, fk, hknd),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t3, U.U(k)), Tr.Tree.get(Sx.Opc, tb, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
          opc.set.lt(tb, l, Sx.Opc.Label{}, k, fl, fk, hkl),
          Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tb, U.U(k)), Tr.Tree.get(Sx.Opc, t2, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
            opc.code.below(b, False{}, nb, j, t2, k, hb, nat.le.zero(nb), fnd, fk, hknb),
            Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t2, U.U(k)), Tr.Tree.get(Sx.Opc, ta, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
              opc.set.lt(ta, 2n+l, Sx.Opc.Label{}, k, fl2, fk, hkl2),
              Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, ta, U.U(k)), Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
                opc.code.below(a, False{}, na, j, t1, k, ha, nat.le.zero(na), fnb, fk, hkna),
                Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t0a, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
                  opc.set.lt(t0a, 1n+l, Sx.Opc.Label{}, k, fl1, fk, hkl1),
                  Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t0a, U.U(k)), Tr.Tree.get(Sx.Opc, te, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
                    opc.set.lt(te, 3n+l, Sx.Opc.INotEqual{}, k, fl3, fk, hkl3),
                    opc.exp.below(e, n, t, k, fl, fk, hlt0))))))))
    case Sh.Code.switch{+e, +cs, +d} False{} +hsw _ +fh0 +hlt0:
      +hcs = K.and.l(Tf.StructOk(cs, True{}), Tf.StructOk(d, False{}), hsw)
      +hd = K.and.r(Tf.StructOk(cs, True{}), Tf.StructOk(d, False{}), hsw)
      +l = Nat.add(n, Exp.size(e))
      +na = Nat.add(1n+l, Cases.len(cs))
      +nd = Nat.add(na, Code.size(cs))
      +s_cd = Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)))
      +eq_d : {Nat.add(nd, Code.size(d)) == Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(na, Code.size(cs)), Code.size(d)), Nat.add(na, Nat.add(Code.size(cs), Code.size(d))), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)),
          K.add.assoc(na, Code.size(cs), Code.size(d)),
          Equal.trans(Nat, Nat.add(Nat.add(1n+l, Cases.len(cs)), Nat.add(Code.size(cs), Code.size(d))), 1n+Nat.add(l, s_cd), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)),
            K.add.assoc(1n+l, Cases.len(cs), Nat.add(Code.size(cs), Code.size(d))),
            Equal.trans(Nat, 1n+Nat.add(l, s_cd), Nat.add(l, 1n+s_cd), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)),
              Equal.sym(Nat, Nat.add(l, 1n+s_cd), 1n+Nat.add(l, s_cd), K.add.succ(l, s_cd)), K.add.assoc(n, Exp.size(e), 1n+s_cd))))
      +fh_d : {N.fits(32n, Nat.add(nd, Code.size(d))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(nd, Code.size(d)), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)), eq_d) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fnd = N.fits.le(32n, nd, Nat.add(nd, Code.size(d)), K.le.add(nd, Code.size(d)), fh_d)
      +fna = N.fits.le(32n, na, nd, K.le.add(na, Code.size(cs)), fnd)
      +fl1 = N.fits.le(32n, 1n+l, na, K.le.add(1n+l, Cases.len(cs)), fna)
      +fl = N.fits.le(32n, l, 1n+l, K.le.succ(l, l, K.le.refl(l)), fl1)
      +hkl = K.lt.le.lt(k, n, l, hlt0, K.le.add(n, Exp.size(e)))
      +hkl1 = K.lt.succ(k, l, hkl)
      +hkna = K.lt.le.lt(k, 1n+l, na, hkl1, K.le.add(1n+l, Cases.len(cs)))
      +hknd = K.lt.le.lt(k, na, nd, hkna, K.le.add(na, Code.size(cs)))
      +te = OpcTree.exp(e, n, t)
      +tcs = OpcTree.code(cs, na, l, te)
      +t1 = Tr.Tree.set(Sx.Opc, tcs, U.U(l), Sx.Opc.Label{})
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.code(d, nd, j, t1), U.U(k)), Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.code.below(d, False{}, nd, j, t1, k, hd, nat.le.zero(nd), fh_d, fk, hknd),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, tcs, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
          opc.set.lt(tcs, l, Sx.Opc.Label{}, k, fl, fk, hkl),
          Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tcs, U.U(k)), Tr.Tree.get(Sx.Opc, te, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
            opc.code.below(cs, True{}, na, l, te, k, hcs, K.le.refl(na), fnd, fk, hkl1),
            opc.exp.below(e, n, t, k, fl, fk, hlt0))))
    case Sh.Code.case{+a, +cs} True{} +hc +hj0 +fh0 +hlt0:
      +ha = K.and.l(Tf.StructOk(a, False{}), Tf.StructOk(cs, True{}), hc)
      +hcs = K.and.r(Tf.StructOk(a, False{}), Tf.StructOk(cs, True{}), hc)
      +na = Nat.add(n, Code.size(a))
      +fh_cs : {N.fits(32n, Nat.add(na, Code.size(cs))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(na, Code.size(cs)), Nat.add(n, Nat.add(Code.size(a), Code.size(cs))), K.add.assoc(n, Code.size(a), Code.size(cs))) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fna = N.fits.le(32n, na, Nat.add(na, Code.size(cs)), K.le.add(na, Code.size(cs)), fh_cs)
      +fn = N.fits.le(32n, n, na, K.le.add(n, Code.size(a)), fna)
      +hj1 : {Nat.is_le(Nat.add(2n+j, Cases.len(cs)), n) == True{} : Bool} = (%K.add.succ(1n+j, Cases.len(cs)) : {Nat.is_le(_, n) == True{} : Bool}; hj0)
      +hj_le_n = K.le.trans(1n+j, Nat.add(2n+j, Cases.len(cs)), n, K.le.succ(1n+j, Nat.add(1n+j, Cases.len(cs)), K.le.add(1n+j, Cases.len(cs))), hj1)
      +fj1 = N.fits.le(32n, 1n+j, n, hj_le_n, fn)
      +hkn = K.lt.le.lt(k, 1n+j, n, hlt0, hj_le_n)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(1n+j), Sx.Opc.Label{})
      +ta = OpcTree.code(a, n, j, t1)
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.code(cs, na, 1n+j, ta), U.U(k)), Tr.Tree.get(Sx.Opc, ta, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.code.below(cs, True{}, na, 1n+j, ta, k, hcs, K.le.trans(Nat.add(2n+j, Cases.len(cs)), n, na, hj1, K.le.add(n, Code.size(a))), fh_cs, fk, K.lt.succ(k, 1n+j, hlt0)),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, ta, U.U(k)), Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
          opc.code.below(a, False{}, n, j, t1, k, ha, nat.le.zero(n), fna, fk, hkn),
          opc.set.lt(t, 1n+j, Sx.Opc.Label{}, k, fj1, fk, hlt0)))
    case Sh.Code.set{v, e, d} True{} h _ _ _:
      K.ft({Tr.Tree.get(Sx.Opc, OpcTree.code(Sh.Code.set{v, e, d}, n, j, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Code.put{b, i, e, d} True{} h _ _ _:
      K.ft({Tr.Tree.get(Sx.Opc, OpcTree.code(Sh.Code.put{b, i, e, d}, n, j, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Code.if{e, a, b, d} True{} h _ _ _:
      K.ft({Tr.Tree.get(Sx.Opc, OpcTree.code(Sh.Code.if{e, a, b, d}, n, j, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Code.switch{e, cs, d} True{} h _ _ _:
      K.ft({Tr.Tree.get(Sx.Opc, OpcTree.code(Sh.Code.switch{e, cs, d}, n, j, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Code.case{a, cs} False{} h _ _ _:
      K.ft({Tr.Tree.get(Sx.Opc, OpcTree.code(Sh.Code.case{a, cs}, n, j, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}, Equal.sym(Bool, False{}, True{}, h))

def opc.code.above(c: Sh.Code, is_case: Bool, +n: Nat, +j: Nat, +t: Tr.Tree<Sx.Opc>, +k: Nat,
  +hs: {Tf.StructOk(c, is_case) == True{} : Bool},
  +hj: {Nat.is_le(Bool.pick(Nat, is_case, Nat.add(1n+j, Cases.len(c)), 0n), n) == True{} : Bool},
  +fh: {N.fits(32n, Nat.add(n, Code.size(c))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(n, Code.size(c)), k) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.code(c, n, j, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  match c is_case hs hj fh hle:
    case Sh.Code.end{} _ _ _ _ _:
      {==}
    case Sh.Code.set{_, +e, +d} False{} +hd _ +fh0 +hle0:
      +ne = Nat.add(n, Exp.size(e))
      +fh_d : {N.fits(32n, Nat.add(ne, Code.size(d))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(ne, Code.size(d)), Nat.add(n, Nat.add(Exp.size(e), Code.size(d))), K.add.assoc(n, Exp.size(e), Code.size(d))) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +hle_d : {Nat.is_le(Nat.add(ne, Code.size(d)), k) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(ne, Code.size(d)), Nat.add(n, Nat.add(Exp.size(e), Code.size(d))), K.add.assoc(n, Exp.size(e), Code.size(d))) : {Nat.is_le(_, k) == True{} : Bool}; hle0)
      +fe = N.fits.le(32n, ne, Nat.add(ne, Code.size(d)), K.le.add(ne, Code.size(d)), fh_d)
      +te = OpcTree.exp(e, n, t)
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.code(d, ne, j, te), U.U(k)), Tr.Tree.get(Sx.Opc, te, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.code.above(d, False{}, ne, j, te, k, hd, nat.le.zero(ne), fh_d, fk, hle_d),
        opc.exp.above(e, n, t, k, fe, fk, K.le.trans(ne, Nat.add(ne, Code.size(d)), k, K.le.add(ne, Code.size(d)), hle_d)))
    case Sh.Code.put{_, +i, +e, +d} False{} +hd _ +fh0 +hle0:
      +ni = Nat.add(n, Exp.size(i))
      +p = Nat.add(ni, Exp.size(e))
      +eq_d : {Nat.add(1n+p, Code.size(d)) == Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))) : Nat} =
        Equal.trans(Nat, 1n+Nat.add(p, Code.size(d)), Nat.add(p, 1n+Code.size(d)), Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))),
          Equal.sym(Nat, Nat.add(p, 1n+Code.size(d)), 1n+Nat.add(p, Code.size(d)), K.add.succ(p, Code.size(d))),
          Equal.trans(Nat, Nat.add(Nat.add(ni, Exp.size(e)), 1n+Code.size(d)), Nat.add(ni, Nat.add(Exp.size(e), 1n+Code.size(d))),
            Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))),
            K.add.assoc(ni, Exp.size(e), 1n+Code.size(d)), K.add.assoc(n, Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))))
      +fh_d : {N.fits(32n, Nat.add(1n+p, Code.size(d))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(1n+p, Code.size(d)), Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))), eq_d) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +hle_d : {Nat.is_le(Nat.add(1n+p, Code.size(d)), k) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(1n+p, Code.size(d)), Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))), eq_d) : {Nat.is_le(_, k) == True{} : Bool}; hle0)
      +fp1 = N.fits.le(32n, 1n+p, Nat.add(1n+p, Code.size(d)), K.le.add(1n+p, Code.size(d)), fh_d)
      +fp = N.fits.le(32n, p, 1n+p, K.le.succ(p, p, K.le.refl(p)), fp1)
      +fni = N.fits.le(32n, ni, p, K.le.add(ni, Exp.size(e)), fp)
      +hp1 = K.le.trans(1n+p, Nat.add(1n+p, Code.size(d)), k, K.le.add(1n+p, Code.size(d)), hle_d)
      +hp = K.le.trans(p, 1n+p, k, K.le.succ(p, p, K.le.refl(p)), hp1)
      +hni = K.le.trans(ni, p, k, K.le.add(ni, Exp.size(e)), hp)
      +ti = OpcTree.exp(i, n, t)
      +te = OpcTree.exp(e, ni, ti)
      +tp = Tr.Tree.set(Sx.Opc, te, U.U(p), Sx.Opc.AccessChain{})
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.code(d, 1n+p, j, tp), U.U(k)), Tr.Tree.get(Sx.Opc, tp, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.code.above(d, False{}, 1n+p, j, tp, k, hd, nat.le.zero(1n+p), fh_d, fk, hle_d),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tp, U.U(k)), Tr.Tree.get(Sx.Opc, te, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
          opc.set.gt(te, p, Sx.Opc.AccessChain{}, k, fp, fk, hp1),
          Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, te, U.U(k)), Tr.Tree.get(Sx.Opc, ti, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
            opc.exp.above(e, ni, ti, k, fp, fk, hp),
            opc.exp.above(i, n, t, k, fni, fk, hni))))
    case Sh.Code.if{+e, +a, +b, +d} False{} +hi _ +fh0 +hle0:
      +ha = K.and.l(Tf.StructOk(a, False{}), Tf.StructOk(b, False{}) && Tf.StructOk(d, False{}), hi)
      +hbd = K.and.r(Tf.StructOk(a, False{}), Tf.StructOk(b, False{}) && Tf.StructOk(d, False{}), hi)
      +hb = K.and.l(Tf.StructOk(b, False{}), Tf.StructOk(d, False{}), hbd)
      +hd = K.and.r(Tf.StructOk(b, False{}), Tf.StructOk(d, False{}), hbd)
      +l = Nat.add(n, Exp.size(e))
      +na : Nat = 4n+l
      +nb = Nat.add(na, Code.size(a))
      +nd = Nat.add(nb, Code.size(b))
      +s_abd = Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d)))
      +eq_d : {Nat.add(nd, Code.size(d)) == Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(nb, Code.size(b)), Code.size(d)), Nat.add(nb, Nat.add(Code.size(b), Code.size(d))), Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)),
          K.add.assoc(nb, Code.size(b), Code.size(d)),
          Equal.trans(Nat, Nat.add(Nat.add(4n+l, Code.size(a)), Nat.add(Code.size(b), Code.size(d))), 4n+Nat.add(l, s_abd), Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)),
            K.add.assoc(4n+l, Code.size(a), Nat.add(Code.size(b), Code.size(d))),
            Equal.trans(Nat, 4n+Nat.add(l, s_abd), Nat.add(l, 4n+s_abd), Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)),
              Equal.sym(Nat, Nat.add(l, 4n+s_abd), 4n+Nat.add(l, s_abd), nat.add4.l(l, s_abd)), K.add.assoc(n, Exp.size(e), 4n+s_abd))))
      +fh_d : {N.fits(32n, Nat.add(nd, Code.size(d))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(nd, Code.size(d)), Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)), eq_d) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +hle_d : {Nat.is_le(Nat.add(nd, Code.size(d)), k) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(nd, Code.size(d)), Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)), eq_d) : {Nat.is_le(_, k) == True{} : Bool}; hle0)
      +fnd = N.fits.le(32n, nd, Nat.add(nd, Code.size(d)), K.le.add(nd, Code.size(d)), fh_d)
      +fnb = N.fits.le(32n, nb, nd, K.le.add(nb, Code.size(b)), fnd)
      +fna = N.fits.le(32n, na, nb, K.le.add(na, Code.size(a)), fnb)
      +fl3 = N.fits.le(32n, 3n+l, na, K.le.succ(3n+l, 3n+l, K.le.refl(3n+l)), fna)
      +fl2 = N.fits.le(32n, 2n+l, 3n+l, K.le.succ(2n+l, 2n+l, K.le.refl(2n+l)), fl3)
      +fl1 = N.fits.le(32n, 1n+l, 2n+l, K.le.succ(1n+l, 1n+l, K.le.refl(1n+l)), fl2)
      +fl = N.fits.le(32n, l, 1n+l, K.le.succ(l, l, K.le.refl(l)), fl1)
      +hnd = K.le.trans(nd, Nat.add(nd, Code.size(d)), k, K.le.add(nd, Code.size(d)), hle_d)
      +hnb = K.le.trans(nb, nd, k, K.le.add(nb, Code.size(b)), hnd)
      +hna = K.le.trans(na, nb, k, K.le.add(na, Code.size(a)), hnb)
      +hl3 = K.le.trans(3n+l, na, k, K.le.succ(3n+l, 3n+l, K.le.refl(3n+l)), hna)
      +hl2 = K.le.trans(2n+l, 3n+l, k, K.le.succ(2n+l, 2n+l, K.le.refl(2n+l)), hl3)
      +hl1 = K.le.trans(1n+l, 2n+l, k, K.le.succ(1n+l, 1n+l, K.le.refl(1n+l)), hl2)
      +hl = K.le.trans(l, 1n+l, k, K.le.succ(l, l, K.le.refl(l)), hl1)
      +te = OpcTree.exp(e, n, t)
      +t0a = Tr.Tree.set(Sx.Opc, te, U.U(3n+l), Sx.Opc.INotEqual{})
      +t1 = Tr.Tree.set(Sx.Opc, t0a, U.U(1n+l), Sx.Opc.Label{})
      +ta = OpcTree.code(a, na, j, t1)
      +t2 = Tr.Tree.set(Sx.Opc, ta, U.U(2n+l), Sx.Opc.Label{})
      +tb = OpcTree.code(b, nb, j, t2)
      +t3 = Tr.Tree.set(Sx.Opc, tb, U.U(l), Sx.Opc.Label{})
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.code(d, nd, j, t3), U.U(k)), Tr.Tree.get(Sx.Opc, t3, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.code.above(d, False{}, nd, j, t3, k, hd, nat.le.zero(nd), fh_d, fk, hle_d),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t3, U.U(k)), Tr.Tree.get(Sx.Opc, tb, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
          opc.set.gt(tb, l, Sx.Opc.Label{}, k, fl, fk, hl1),
          Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tb, U.U(k)), Tr.Tree.get(Sx.Opc, t2, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
            opc.code.above(b, False{}, nb, j, t2, k, hb, nat.le.zero(nb), fnd, fk, hnd),
            Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t2, U.U(k)), Tr.Tree.get(Sx.Opc, ta, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
              opc.set.gt(ta, 2n+l, Sx.Opc.Label{}, k, fl2, fk, hl3),
              Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, ta, U.U(k)), Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
                opc.code.above(a, False{}, na, j, t1, k, ha, nat.le.zero(na), fnb, fk, hnb),
                Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t0a, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
                  opc.set.gt(t0a, 1n+l, Sx.Opc.Label{}, k, fl1, fk, hl2),
                  Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t0a, U.U(k)), Tr.Tree.get(Sx.Opc, te, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
                    opc.set.gt(te, 3n+l, Sx.Opc.INotEqual{}, k, fl3, fk, hna),
                    opc.exp.above(e, n, t, k, fl, fk, hl))))))))
    case Sh.Code.switch{+e, +cs, +d} False{} +hsw _ +fh0 +hle0:
      +hcs = K.and.l(Tf.StructOk(cs, True{}), Tf.StructOk(d, False{}), hsw)
      +hd = K.and.r(Tf.StructOk(cs, True{}), Tf.StructOk(d, False{}), hsw)
      +l = Nat.add(n, Exp.size(e))
      +na = Nat.add(1n+l, Cases.len(cs))
      +nd = Nat.add(na, Code.size(cs))
      +s_cd = Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)))
      +eq_d : {Nat.add(nd, Code.size(d)) == Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(na, Code.size(cs)), Code.size(d)), Nat.add(na, Nat.add(Code.size(cs), Code.size(d))), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)),
          K.add.assoc(na, Code.size(cs), Code.size(d)),
          Equal.trans(Nat, Nat.add(Nat.add(1n+l, Cases.len(cs)), Nat.add(Code.size(cs), Code.size(d))), 1n+Nat.add(l, s_cd), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)),
            K.add.assoc(1n+l, Cases.len(cs), Nat.add(Code.size(cs), Code.size(d))),
            Equal.trans(Nat, 1n+Nat.add(l, s_cd), Nat.add(l, 1n+s_cd), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)),
              Equal.sym(Nat, Nat.add(l, 1n+s_cd), 1n+Nat.add(l, s_cd), K.add.succ(l, s_cd)), K.add.assoc(n, Exp.size(e), 1n+s_cd))))
      +fh_d : {N.fits(32n, Nat.add(nd, Code.size(d))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(nd, Code.size(d)), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)), eq_d) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +hle_d : {Nat.is_le(Nat.add(nd, Code.size(d)), k) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(nd, Code.size(d)), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)), eq_d) : {Nat.is_le(_, k) == True{} : Bool}; hle0)
      +fnd = N.fits.le(32n, nd, Nat.add(nd, Code.size(d)), K.le.add(nd, Code.size(d)), fh_d)
      +fna = N.fits.le(32n, na, nd, K.le.add(na, Code.size(cs)), fnd)
      +fl1 = N.fits.le(32n, 1n+l, na, K.le.add(1n+l, Cases.len(cs)), fna)
      +fl = N.fits.le(32n, l, 1n+l, K.le.succ(l, l, K.le.refl(l)), fl1)
      +hnd = K.le.trans(nd, Nat.add(nd, Code.size(d)), k, K.le.add(nd, Code.size(d)), hle_d)
      +hna = K.le.trans(na, nd, k, K.le.add(na, Code.size(cs)), hnd)
      +hl1 = K.le.trans(1n+l, na, k, K.le.add(1n+l, Cases.len(cs)), hna)
      +hl = K.le.trans(l, 1n+l, k, K.le.succ(l, l, K.le.refl(l)), hl1)
      +te = OpcTree.exp(e, n, t)
      +tcs = OpcTree.code(cs, na, l, te)
      +t1 = Tr.Tree.set(Sx.Opc, tcs, U.U(l), Sx.Opc.Label{})
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.code(d, nd, j, t1), U.U(k)), Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.code.above(d, False{}, nd, j, t1, k, hd, nat.le.zero(nd), fh_d, fk, hle_d),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, tcs, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
          opc.set.gt(tcs, l, Sx.Opc.Label{}, k, fl, fk, hl1),
          Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tcs, U.U(k)), Tr.Tree.get(Sx.Opc, te, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
            opc.code.above(cs, True{}, na, l, te, k, hcs, K.le.refl(na), fnd, fk, hnd),
            opc.exp.above(e, n, t, k, fl, fk, hl))))
    case Sh.Code.case{+a, +cs} True{} +hc +hj0 +fh0 +hle0:
      +ha = K.and.l(Tf.StructOk(a, False{}), Tf.StructOk(cs, True{}), hc)
      +hcs = K.and.r(Tf.StructOk(a, False{}), Tf.StructOk(cs, True{}), hc)
      +na = Nat.add(n, Code.size(a))
      +fh_cs : {N.fits(32n, Nat.add(na, Code.size(cs))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(na, Code.size(cs)), Nat.add(n, Nat.add(Code.size(a), Code.size(cs))), K.add.assoc(n, Code.size(a), Code.size(cs))) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +hle_cs : {Nat.is_le(Nat.add(na, Code.size(cs)), k) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(na, Code.size(cs)), Nat.add(n, Nat.add(Code.size(a), Code.size(cs))), K.add.assoc(n, Code.size(a), Code.size(cs))) : {Nat.is_le(_, k) == True{} : Bool}; hle0)
      +fna = N.fits.le(32n, na, Nat.add(na, Code.size(cs)), K.le.add(na, Code.size(cs)), fh_cs)
      +fn = N.fits.le(32n, n, na, K.le.add(n, Code.size(a)), fna)
      +hj1 : {Nat.is_le(Nat.add(2n+j, Cases.len(cs)), n) == True{} : Bool} = (%K.add.succ(1n+j, Cases.len(cs)) : {Nat.is_le(_, n) == True{} : Bool}; hj0)
      +hj2 = K.le.trans(2n+j, Nat.add(2n+j, Cases.len(cs)), n, K.le.add(2n+j, Cases.len(cs)), hj1)
      +fj1 = N.fits.le(32n, 1n+j, n, K.le.trans(1n+j, 2n+j, n, K.le.succ(1n+j, 1n+j, K.le.refl(1n+j)), hj2), fn)
      +hna = K.le.trans(na, Nat.add(na, Code.size(cs)), k, K.le.add(na, Code.size(cs)), hle_cs)
      +hn = K.le.trans(n, na, k, K.le.add(n, Code.size(a)), hna)
      +hj2k = K.le.trans(2n+j, n, k, hj2, hn)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(1n+j), Sx.Opc.Label{})
      +ta = OpcTree.code(a, n, j, t1)
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.code(cs, na, 1n+j, ta), U.U(k)), Tr.Tree.get(Sx.Opc, ta, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.code.above(cs, True{}, na, 1n+j, ta, k, hcs, K.le.trans(Nat.add(2n+j, Cases.len(cs)), n, na, hj1, K.le.add(n, Code.size(a))), fh_cs, fk, hle_cs),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, ta, U.U(k)), Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
          opc.code.above(a, False{}, n, j, t1, k, ha, nat.le.zero(n), fna, fk, hna),
          opc.set.gt(t, 1n+j, Sx.Opc.Label{}, k, fj1, fk, hj2k)))
    case Sh.Code.set{v, e, d} True{} h _ _ _:
      K.ft({Tr.Tree.get(Sx.Opc, OpcTree.code(Sh.Code.set{v, e, d}, n, j, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Code.put{b, i, e, d} True{} h _ _ _:
      K.ft({Tr.Tree.get(Sx.Opc, OpcTree.code(Sh.Code.put{b, i, e, d}, n, j, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Code.if{e, a, b, d} True{} h _ _ _:
      K.ft({Tr.Tree.get(Sx.Opc, OpcTree.code(Sh.Code.if{e, a, b, d}, n, j, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Code.switch{e, cs, d} True{} h _ _ _:
      K.ft({Tr.Tree.get(Sx.Opc, OpcTree.code(Sh.Code.switch{e, cs, d}, n, j, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Code.case{a, cs} False{} h _ _ _:
      K.ft({Tr.Tree.get(Sx.Opc, OpcTree.code(Sh.Code.case{a, cs}, n, j, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}, Equal.sym(Bool, False{}, True{}, h))

def opc.loop.below(+h: Nat, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +t0: Tr.Tree<Sx.Opc>, +k: Nat,
  +sb: {Tf.StructOk(b, False{}) == True{} : Bool}, +sc: {Tf.StructOk(c, False{}) == True{} : Bool},
  +fh: {N.fits(32n, Nat.add(Nat.add(1n+Nat.add(4n+h, Exp.size(t)), Code.size(b)), Code.size(c))) == True{} : Bool},
  +fk: {N.fits(32n, k) == True{} : Bool}, +hlt: {Nat.is_lt(k, h) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.loop(h, t, b, c, t0), U.U(k)) == Tr.Tree.get(Sx.Opc, t0, U.U(k)) : Maybe<&2, Sx.Opc>}:
  +nt : Nat = 4n+h
  +y = Nat.add(nt, Exp.size(t))
  +nb : Nat = 1n+y
  +nc = Nat.add(nb, Code.size(b))
  +fnc = N.fits.le(32n, nc, Nat.add(nc, Code.size(c)), K.le.add(nc, Code.size(c)), fh)
  +fnb = N.fits.le(32n, nb, nc, K.le.add(nb, Code.size(b)), fnc)
  +fy = N.fits.le(32n, y, nb, K.le.succ(y, y, K.le.refl(y)), fnb)
  +fnt = N.fits.le(32n, nt, y, K.le.add(nt, Exp.size(t)), fy)
  +fh3 = N.fits.le(32n, 3n+h, nt, K.le.succ(3n+h, 3n+h, K.le.refl(3n+h)), fnt)
  +fh2 = N.fits.le(32n, 2n+h, 3n+h, K.le.succ(2n+h, 2n+h, K.le.refl(2n+h)), fh3)
  +fh1 = N.fits.le(32n, 1n+h, 2n+h, K.le.succ(1n+h, 1n+h, K.le.refl(1n+h)), fh2)
  +fh0 = N.fits.le(32n, h, 1n+h, K.le.succ(h, h, K.le.refl(h)), fh1)
  +hk1 = K.lt.succ(k, h, hlt)
  +hk2 = K.lt.succ(k, 1n+h, hk1)
  +hk3 = K.lt.succ(k, 2n+h, hk2)
  +hknt = K.lt.succ(k, 3n+h, hk3)
  +hky = K.lt.le.lt(k, nt, y, hknt, K.le.add(nt, Exp.size(t)))
  +hknb = K.lt.succ(k, y, hky)
  +hknc = K.lt.le.lt(k, nb, nc, hknb, K.le.add(nb, Code.size(b)))
  +t1 = Tr.Tree.set(Sx.Opc, t0, U.U(h), Sx.Opc.Label{})
  +te = OpcTree.exp(t, nt, t1)
  +t2 = Tr.Tree.set(Sx.Opc, te, U.U(y), Sx.Opc.INotEqual{})
  +t3 = Tr.Tree.set(Sx.Opc, t2, U.U(1n+h), Sx.Opc.Label{})
  +tb = OpcTree.code(b, nb, 0n, t3)
  +t4 = Tr.Tree.set(Sx.Opc, tb, U.U(2n+h), Sx.Opc.Label{})
  +t5 = Tr.Tree.set(Sx.Opc, t4, U.U(3n+h), Sx.Opc.Label{})
  Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.code(c, nc, 0n, t5), U.U(k)), Tr.Tree.get(Sx.Opc, t5, U.U(k)), Tr.Tree.get(Sx.Opc, t0, U.U(k)),
    opc.code.below(c, False{}, nc, 0n, t5, k, sc, nat.le.zero(nc), fh, fk, hknc),
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t5, U.U(k)), Tr.Tree.get(Sx.Opc, t4, U.U(k)), Tr.Tree.get(Sx.Opc, t0, U.U(k)),
      opc.set.lt(t4, 3n+h, Sx.Opc.Label{}, k, fh3, fk, hk3),
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t4, U.U(k)), Tr.Tree.get(Sx.Opc, tb, U.U(k)), Tr.Tree.get(Sx.Opc, t0, U.U(k)),
        opc.set.lt(tb, 2n+h, Sx.Opc.Label{}, k, fh2, fk, hk2),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tb, U.U(k)), Tr.Tree.get(Sx.Opc, t3, U.U(k)), Tr.Tree.get(Sx.Opc, t0, U.U(k)),
          opc.code.below(b, False{}, nb, 0n, t3, k, sb, nat.le.zero(nb), fnc, fk, hknb),
          Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t3, U.U(k)), Tr.Tree.get(Sx.Opc, t2, U.U(k)), Tr.Tree.get(Sx.Opc, t0, U.U(k)),
            opc.set.lt(t2, 1n+h, Sx.Opc.Label{}, k, fh1, fk, hk1),
            Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t2, U.U(k)), Tr.Tree.get(Sx.Opc, te, U.U(k)), Tr.Tree.get(Sx.Opc, t0, U.U(k)),
              opc.set.lt(te, y, Sx.Opc.INotEqual{}, k, fy, fk, hky),
              Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, te, U.U(k)), Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t0, U.U(k)),
                opc.exp.below(t, nt, t1, k, fy, fk, hknt),
                opc.set.lt(t0, h, Sx.Opc.Label{}, k, fh0, fk, hlt))))))))
# FreeOpc (Data-level interval freedom) and Order.go proofs
# ---------------------------------------------------------

def FreeOpc(t: Tr.Tree<Sx.Opc>, lo: Nat, len: Nat) -> Data:
  match len:
    case 0n:
      Unit
    case 1n+p:
      K.P2({Tr.Tree.get(Sx.Opc, t, U.U(lo)) == None{} : Maybe<&2, Sx.Opc>}, FreeOpc(t, 1n+lo, p))

def free.opc.take(a: Nat, +b: Nat, +t: Tr.Tree<Sx.Opc>, +lo: Nat, fr: FreeOpc(t, lo, Nat.add(a, b))) -> FreeOpc(t, lo, a):
  match a fr:
    case 0n _:
      Unit{}
    case 1n++p Tuple{h0, fr1}:
      (h0, free.opc.take(p, b, t, 1n+lo, fr1))

def free.opc.drop(a: Nat, +b: Nat, +t: Tr.Tree<Sx.Opc>, +lo: Nat, fr: FreeOpc(t, lo, Nat.add(a, b))) -> FreeOpc(t, Nat.add(lo, a), b):
  match a fr:
    case 0n fr0:
      %Equal.sym(Nat, Nat.add(lo, 0n), lo, K.add.zero(lo)) : FreeOpc(t, _, b)
      fr0
    case 1n++p Tuple{_, fr1}:
      %Equal.sym(Nat, Nat.add(lo, 1n+p), 1n+Nat.add(lo, p), K.add.succ(lo, p)) : FreeOpc(t, _, b)
      free.opc.drop(p, b, t, 1n+lo, fr1)

def free.opc.hd(+t: Tr.Tree<Sx.Opc>, +lo: Nat, +p: Nat, fr: FreeOpc(t, lo, 1n+p)) -> {Tr.Tree.get(Sx.Opc, t, U.U(lo)) == None{} : Maybe<&2, Sx.Opc>}:
  (h0, _) = fr
  h0

def free.opc.tl(+t: Tr.Tree<Sx.Opc>, +lo: Nat, +p: Nat, fr: FreeOpc(t, lo, 1n+p)) -> FreeOpc(t, 1n+lo, p):
  (_, fr1) = fr
  fr1

def free.opc.after.set.gt(len: Nat, +t: Tr.Tree<Sx.Opc>, +m: Nat, +o: Sx.Opc, +lo: Nat,
  +fm: {N.fits(32n, m) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool},
  +hle: {Nat.is_le(1n+m, lo) == True{} : Bool}, fr: FreeOpc(t, lo, len)) ->
  FreeOpc(Tr.Tree.set(Sx.Opc, t, U.U(m), o), lo, len):
  match len fr:
    case 0n _:
      Unit{}
    case 1n++p Tuple{h0, fr1}:
      +flo = N.fits.le(32n, lo, Nat.add(lo, 1n+p), K.le.add(lo, 1n+p), fh)
      +fh2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; fh)
      (Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, t, U.U(m), o), U.U(lo)), Tr.Tree.get(Sx.Opc, t, U.U(lo)), None{},
        opc.set.gt(t, m, o, lo, fm, flo, hle), h0),
       free.opc.after.set.gt(p, t, m, o, 1n+lo, fm, fh2, K.le.succ(1n+m, lo, hle), fr1))

def free.opc.after.set.lt(len: Nat, +t: Tr.Tree<Sx.Opc>, +m: Nat, +o: Sx.Opc, +lo: Nat,
  +fm: {N.fits(32n, m) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(lo, len), m) == True{} : Bool}, fr: FreeOpc(t, lo, len)) ->
  FreeOpc(Tr.Tree.set(Sx.Opc, t, U.U(m), o), lo, len):
  match len hle fr:
    case 0n _ _:
      Unit{}
    case 1n++p +hle0 Tuple{h0, fr1}:
      +flo = N.fits.le(32n, lo, Nat.add(lo, 1n+p), K.le.add(lo, 1n+p), fh)
      +fh2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; fh)
      +hle2 : {Nat.is_le(Nat.add(1n+lo, p), m) == True{} : Bool} = (%K.add.succ(lo, p) : {Nat.is_le(_, m) == True{} : Bool}; hle0)
      +hlt = K.le.lt(lo, m, K.le.trans(1n+lo, Nat.add(1n+lo, p), m, K.le.add(1n+lo, p), hle2))
      (Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, t, U.U(m), o), U.U(lo)), Tr.Tree.get(Sx.Opc, t, U.U(lo)), None{},
        opc.set.lt(t, m, o, lo, fm, flo, hlt), h0),
       free.opc.after.set.lt(p, t, m, o, 1n+lo, fm, fh2, hle2, fr1))

def free.opc.after.exp(len: Nat, +e: Sh.Exp, +n: Nat, +t: Tr.Tree<Sx.Opc>, +lo: Nat,
  +fe: {N.fits(32n, Nat.add(n, Exp.size(e))) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(n, Exp.size(e)), lo) == True{} : Bool}, fr: FreeOpc(t, lo, len)) ->
  FreeOpc(OpcTree.exp(e, n, t), lo, len):
  match len fr:
    case 0n _:
      Unit{}
    case 1n++p Tuple{h0, fr1}:
      +flo = N.fits.le(32n, lo, Nat.add(lo, 1n+p), K.le.add(lo, 1n+p), fh)
      +fh2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; fh)
      (Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.exp(e, n, t), U.U(lo)), Tr.Tree.get(Sx.Opc, t, U.U(lo)), None{},
        opc.exp.above(e, n, t, lo, fe, flo, hle), h0),
       free.opc.after.exp(p, e, n, t, 1n+lo, fe, fh2, K.le.succ(Nat.add(n, Exp.size(e)), lo, hle), fr1))

def free.opc.after.code.above(len: Nat, +c: Sh.Code, +is_case: Bool, +n: Nat, +j: Nat, +t: Tr.Tree<Sx.Opc>, +lo: Nat,
  +hs: {Tf.StructOk(c, is_case) == True{} : Bool},
  +hj: {Nat.is_le(Bool.pick(Nat, is_case, Nat.add(1n+j, Cases.len(c)), 0n), n) == True{} : Bool},
  +fc: {N.fits(32n, Nat.add(n, Code.size(c))) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(n, Code.size(c)), lo) == True{} : Bool}, fr: FreeOpc(t, lo, len)) ->
  FreeOpc(OpcTree.code(c, n, j, t), lo, len):
  match len fr:
    case 0n _:
      Unit{}
    case 1n++p Tuple{h0, fr1}:
      +flo = N.fits.le(32n, lo, Nat.add(lo, 1n+p), K.le.add(lo, 1n+p), fh)
      +fh2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; fh)
      (Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.code(c, n, j, t), U.U(lo)), Tr.Tree.get(Sx.Opc, t, U.U(lo)), None{},
        opc.code.above(c, is_case, n, j, t, lo, hs, hj, fc, flo, hle), h0),
       free.opc.after.code.above(p, c, is_case, n, j, t, 1n+lo, hs, hj, fc, fh2, K.le.succ(Nat.add(n, Code.size(c)), lo, hle), fr1))

def free.opc.after.code.below(len: Nat, +c: Sh.Code, +is_case: Bool, +n: Nat, +j: Nat, +t: Tr.Tree<Sx.Opc>, +lo: Nat,
  +hs: {Tf.StructOk(c, is_case) == True{} : Bool},
  +hj: {Nat.is_le(Bool.pick(Nat, is_case, Nat.add(1n+j, Cases.len(c)), 0n), n) == True{} : Bool},
  +fc: {N.fits(32n, Nat.add(n, Code.size(c))) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(lo, len), Bool.pick(Nat, is_case, 1n+j, n)) == True{} : Bool}, fr: FreeOpc(t, lo, len)) ->
  FreeOpc(OpcTree.code(c, n, j, t), lo, len):
  match len hle fr:
    case 0n _ _:
      Unit{}
    case 1n++p +hle0 Tuple{h0, fr1}:
      +flo = N.fits.le(32n, lo, Nat.add(lo, 1n+p), K.le.add(lo, 1n+p), fh)
      +fh2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; fh)
      +hle2 : {Nat.is_le(Nat.add(1n+lo, p), Bool.pick(Nat, is_case, 1n+j, n)) == True{} : Bool} = (%K.add.succ(lo, p) : {Nat.is_le(_, Bool.pick(Nat, is_case, 1n+j, n)) == True{} : Bool}; hle0)
      +hlt = K.le.lt(lo, Bool.pick(Nat, is_case, 1n+j, n), K.le.trans(1n+lo, Nat.add(1n+lo, p), Bool.pick(Nat, is_case, 1n+j, n), K.le.add(1n+lo, p), hle2))
      (Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.code(c, n, j, t), U.U(lo)), Tr.Tree.get(Sx.Opc, t, U.U(lo)), None{},
        opc.code.below(c, is_case, n, j, t, lo, hs, hj, fc, flo, hlt), h0),
       free.opc.after.code.below(p, c, is_case, n, j, t, 1n+lo, hs, hj, fc, fh2, hle2, fr1))

def free.opc.head(len: Nat, +lo: Nat, +h12: {Nat.is_le(12n, lo) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}) ->
  FreeOpc(OpcTree.head(), lo, len):
  match len:
    case 0n:
      Unit{}
    case 1n++p:
      +flo = N.fits.le(32n, lo, Nat.add(lo, 1n+p), K.le.add(lo, 1n+p), fh)
      +fh2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; fh)
      (opc.head.free(lo, flo, h12), free.opc.head(p, 1n+lo, K.le.succ(12n, lo, h12), fh2))

def free.opc.after.consts(len: Nat, +ks: List<&2, U32>, +n: Nat, +t: Tr.Tree<Sx.Opc>, +lo: Nat,
  +fc: {N.fits(32n, Nat.add(n, K.len(U32, ks))) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(n, K.len(U32, ks)), lo) == True{} : Bool}, fr: FreeOpc(t, lo, len)) ->
  FreeOpc(OpcTree.consts(ks, n, t), lo, len):
  match len fr:
    case 0n _:
      Unit{}
    case 1n++p Tuple{h0, fr1}:
      +flo = N.fits.le(32n, lo, Nat.add(lo, 1n+p), K.le.add(lo, 1n+p), fh)
      +fh2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; fh)
      (Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.consts(ks, n, t), U.U(lo)), Tr.Tree.get(Sx.Opc, t, U.U(lo)), None{},
        opc.consts.above(ks, n, t, lo, fc, flo, hle), h0),
       free.opc.after.consts(p, ks, n, t, 1n+lo, fc, fh2, K.le.succ(Nat.add(n, K.len(U32, ks)), lo, hle), fr1))

def free.opc.after.vars(len: Nat, +m: Nat, +n: Nat, +t: Tr.Tree<Sx.Opc>, +lo: Nat,
  +fv: {N.fits(32n, Nat.add(n, m)) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(n, m), lo) == True{} : Bool}, fr: FreeOpc(t, lo, len)) ->
  FreeOpc(OpcTree.vars(m, n, t), lo, len):
  match len fr:
    case 0n _:
      Unit{}
    case 1n++p Tuple{h0, fr1}:
      +flo = N.fits.le(32n, lo, Nat.add(lo, 1n+p), K.le.add(lo, 1n+p), fh)
      +fh2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; fh)
      (Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.vars(m, n, t), U.U(lo)), Tr.Tree.get(Sx.Opc, t, U.U(lo)), None{},
        opc.vars.above(m, n, t, lo, fv, flo, hle), h0),
       free.opc.after.vars(p, m, n, t, 1n+lo, fv, fh2, K.le.succ(Nat.add(n, m), lo, hle), fr1))

def order.bin(is_test: Bool, +opc: Sx.Opc, +hseat: {Va.Opc.seat(opc) == Some{Va.Seat{9, 2}} : Maybe<&2, Va.Seat>},
  +vx: U32, +vy: U32, +ids: Sh.Ids, +u: Nat, +rest: List<&2, De.Raw>, +t: Tr.Tree<Sx.Opc>, +bound: Nat,
  +hpos: {Nat.is_lt(0n, u) == True{} : Bool}, +hle: {Nat.is_le(Nat.add(u, Bin.size(is_test)), bound) == True{} : Bool},
  +fb: {N.fits(32n, bound) == True{} : Bool}, fr: FreeOpc(t, u, Bin.size(is_test))) ->
  {Va.Order.go(Rw.Bin.raws(is_test, opc, vx, vy, ids, U.U(u), rest), Some{Va.Order{9, t}}, U.U(bound)) ==
   Va.Order.go(rest, Some{Va.Order{9, OpcTree.bin(is_test, opc, u, t)}}, U.U(bound)) : Maybe<&2, Va.Order>}:
  match is_test hle fr:
    case True{} +hle0 Tuple{hu0, Tuple{hu1, _}}:
      +hle2 : {Nat.is_le(2n+u, bound) == True{} : Bool} = (%nat.add2(u) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hu_lt = nat.lt.pred2(u, bound, hle2)
      +hu1_lt = K.le.lt(1n+u, bound, hle2)
      +fu = N.fits.le(32n, u, bound, K.lt.weak(u, bound, hu_lt), fb)
      +fu1 = N.fits.le(32n, 1n+u, bound, K.lt.weak(1n+u, bound, hu1_lt), fb)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(u), opc)
      +r_sel : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Select{}, [3, U.U(1n+u), U.U(u), Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)]}, rest}
      +hu1_t1 : {Tr.Tree.get(Sx.Opc, t1, U.U(1n+u)) == None{} : Maybe<&2, Sx.Opc>} =
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t1, U.U(1n+u)), Tr.Tree.get(Sx.Opc, t, U.U(1n+u)), None{},
          opc.set.gt(t, u, opc, 1n+u, fu, fu1, K.le.refl(1n+u)), hu1)
      Equal.trans(Maybe<&2, Va.Order>,
        Va.Order.go(Rw.Bin.raws(True{}, opc, vx, vy, ids, U.U(u), rest), Some{Va.Order{9, t}}, U.U(bound)),
        Va.Order.go(r_sel, Some{Va.Order{9, t1}}, U.U(bound)),
        Va.Order.go(rest, Some{Va.Order{9, Tr.Tree.set(Sx.Opc, t1, U.U(1n+u), Sx.Opc.Select{})}}, U.U(bound)),
        order.go.res2(opc, 2, u, [vx, vy], r_sel, t, bound, hseat, hpos, hu_lt, fb, hu0),
        order.go.res2(Sx.Opc.Select{}, 3, 1n+u, [U.U(u), Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)], rest, t1, bound, {==}, K.lt.succ(0n, u, hpos), hu1_lt, fb, hu1_t1))
    case False{} +hle0 Tuple{hu0, _}:
      +hle1 : {Nat.is_le(1n+u, bound) == True{} : Bool} = (%nat.add1(u) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      order.go.res2(opc, 3, u, [vx, vy], rest, t, bound, hseat, hpos, K.le.lt(u, bound, hle1), fb, hu0)

def order.exp(e: Sh.Exp, +ids: Sh.Ids, +n: Nat, +rest: List<&2, De.Raw>, +t: Tr.Tree<Sx.Opc>, +bound: Nat,
  +hpos: {Nat.is_lt(0n, n) == True{} : Bool}, +hle: {Nat.is_le(Nat.add(n, Exp.size(e)), bound) == True{} : Bool},
  +fb: {N.fits(32n, bound) == True{} : Bool}, fr: FreeOpc(t, n, Exp.size(e))) ->
  {Va.Order.go(Rw.Exp.raws(e, ids, U.U(n), rest), Some{Va.Order{9, t}}, U.U(bound)) ==
   Va.Order.go(rest, Some{Va.Order{9, OpcTree.exp(e, n, t)}}, U.U(bound)) : Maybe<&2, Va.Order>}:
  match e hle fr:
    case Sh.Exp.k{_} _ _:
      {==}
    case Sh.Exp.var{+v} +hle0 Tuple{hn0, _}:
      +hle1 : {Nat.is_le(1n+n, bound) == True{} : Bool} = (%nat.add1(n) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      order.go.res2(Sx.Opc.Load{}, 3, n, [Sh.Ids.var(ids, v)], rest, t, bound, {==}, hpos, K.le.lt(n, bound, hle1), fb, hn0)
    case Sh.Exp.at{+b, +i} +hle0 +fr0:
      +j = Nat.add(n, Exp.size(i))
      +eq2 : {Nat.add(n, 2n+Exp.size(i)) == 2n+j : Nat} =
        Equal.trans(Nat, Nat.add(n, 2n+Exp.size(i)), 1n+Nat.add(n, 1n+Exp.size(i)), 2n+j, K.add.succ(n, 1n+Exp.size(i)),
          Equal.cong(Nat, Nat, z => 1n+z, Nat.add(n, 1n+Exp.size(i)), 1n+j, K.add.succ(n, Exp.size(i))))
      +hle2 : {Nat.is_le(2n+j, bound) == True{} : Bool} = (%eq2 : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hj_lt = nat.lt.pred2(j, bound, hle2)
      +hj1_lt = K.le.lt(1n+j, bound, hle2)
      +fj = N.fits.le(32n, j, bound, K.lt.weak(j, bound, hj_lt), fb)
      +fj1 = N.fits.le(32n, 1n+j, bound, K.lt.weak(1n+j, bound, hj1_lt), fb)
      +f2 = N.fits.le(32n, 2n+j, bound, hle2, fb)
      +hj_pos = K.lt.le.lt(0n, n, j, hpos, K.le.add(n, Exp.size(i)))
      +eq_sz : {2n+Exp.size(i) == Nat.add(Exp.size(i), 2n) : Nat} = Equal.sym(Nat, Nat.add(Exp.size(i), 2n), 2n+Exp.size(i), nat.add2(Exp.size(i)))
      +fr_sz : FreeOpc(t, n, Nat.add(Exp.size(i), 2n)) = (%eq_sz : FreeOpc(t, n, _); fr0)
      +fri = free.opc.take(Exp.size(i), 2n, t, n, fr_sz)
      +fr2 = free.opc.drop(Exp.size(i), 2n, t, n, fr_sz)
      +fr2a = free.opc.after.exp(2n, i, n, t, j, fj, (%Equal.sym(Nat, Nat.add(j, 2n), 2n+j, nat.add2(j)) : {N.fits(32n, _) == True{} : Bool}; f2), K.le.refl(j), fr2)
      +hj_f = free.opc.hd(OpcTree.exp(i, n, t), j, 1n, fr2a)
      +hj1_f = free.opc.hd(OpcTree.exp(i, n, t), 1n+j, 0n, free.opc.tl(OpcTree.exp(i, n, t), j, 1n, fr2a))
      +ti = OpcTree.exp(i, n, t)
      +ta = Tr.Tree.set(Sx.Opc, ti, U.U(j), Sx.Opc.AccessChain{})
      +hj1_ta : {Tr.Tree.get(Sx.Opc, ta, U.U(1n+j)) == None{} : Maybe<&2, Sx.Opc>} =
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, ta, U.U(1n+j)), Tr.Tree.get(Sx.Opc, ti, U.U(1n+j)), None{},
          opc.set.gt(ti, j, Sx.Opc.AccessChain{}, 1n+j, fj, fj1, K.le.refl(1n+j)), hj1_f)
      +r2 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Load{}, [3, U.U(1n+j), U.U(j), 32]}, rest}
      +r1 : List<&2, De.Raw> = Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, U.U(n)), ids, U.U(j)), r2}
      +hrw : {Rw.Exp.raws(Sh.Exp.at{b, i}, ids, U.U(n), rest) == Rw.Exp.raws(i, ids, U.U(n), r1) : List<&2, De.Raw>} =
        Equal.cong(U32, List<&2, De.Raw>, z => Rw.Exp.raws(i, ids, U.U(n), Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, U.U(n)), ids, z), Con{De.Raw{Sx.Opc.Load{}, [3, U32.inc(z), z, 32]}, rest}}),
          Tt.Exp.next(i, U.U(n)), U.U(j), exp.next.size(i, n))
      Equal.trans(Maybe<&2, Va.Order>,
        Va.Order.go(Rw.Exp.raws(Sh.Exp.at{b, i}, ids, U.U(n), rest), Some{Va.Order{9, t}}, U.U(bound)),
        Va.Order.go(Rw.Exp.raws(i, ids, U.U(n), r1), Some{Va.Order{9, t}}, U.U(bound)),
        Va.Order.go(rest, Some{Va.Order{9, Tr.Tree.set(Sx.Opc, ta, U.U(1n+j), Sx.Opc.Load{})}}, U.U(bound)),
        Equal.cong(List<&2, De.Raw>, Maybe<&2, Va.Order>, rs => Va.Order.go(rs, Some{Va.Order{9, t}}, U.U(bound)), Rw.Exp.raws(Sh.Exp.at{b, i}, ids, U.U(n), rest), Rw.Exp.raws(i, ids, U.U(n), r1), hrw),
        Equal.trans(Maybe<&2, Va.Order>,
          Va.Order.go(Rw.Exp.raws(i, ids, U.U(n), r1), Some{Va.Order{9, t}}, U.U(bound)),
          Va.Order.go(r1, Some{Va.Order{9, ti}}, U.U(bound)),
          Va.Order.go(rest, Some{Va.Order{9, Tr.Tree.set(Sx.Opc, ta, U.U(1n+j), Sx.Opc.Load{})}}, U.U(bound)),
          order.exp(i, ids, n, r1, t, bound, hpos, K.lt.weak(j, bound, hj_lt), fb, fri),
          Equal.trans(Maybe<&2, Va.Order>,
            Va.Order.go(r1, Some{Va.Order{9, ti}}, U.U(bound)),
            Va.Order.go(r2, Some{Va.Order{9, ta}}, U.U(bound)),
            Va.Order.go(rest, Some{Va.Order{9, Tr.Tree.set(Sx.Opc, ta, U.U(1n+j), Sx.Opc.Load{})}}, U.U(bound)),
            order.go.res2(Sx.Opc.AccessChain{}, 9, j, [U32.add(14, b), Sh.Ids.const(ids, 0), Tt.Exp.id(i, ids, U.U(n))], r2, ti, bound, {==}, hj_pos, hj_lt, fb, hj_f),
            order.go.res2(Sx.Opc.Load{}, 3, 1n+j, [U.U(j), 32], rest, ta, bound, {==}, K.lt.succ(0n, j, hj_pos), hj1_lt, fb, hj1_ta))))
    case Sh.Exp.op{+o, +x, +y} +hle0 +fr0:
      +jx = Nat.add(n, Exp.size(x))
      +u = Nat.add(jx, Exp.size(y))
      +db = Bin.size(Sh.Bin.is_test(o))
      +end = Nat.add(u, db)
      +eq_e : {Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), db))) == end : Nat} =
        Equal.sym(Nat, end, Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), db))),
          Equal.trans(Nat, Nat.add(Nat.add(jx, Exp.size(y)), db), Nat.add(jx, Nat.add(Exp.size(y), db)),
            Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), db))), K.add.assoc(jx, Exp.size(y), db), K.add.assoc(n, Exp.size(x), Nat.add(Exp.size(y), db))))
      +hle_e : {Nat.is_le(end, bound) == True{} : Bool} = (%eq_e : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +h_le_u = K.le.trans(u, end, bound, K.le.add(u, db), hle_e)
      +h_le_jx = K.le.trans(jx, u, bound, K.le.add(jx, Exp.size(y)), h_le_u)
      +fe = N.fits.le(32n, end, bound, hle_e, fb)
      +fu = N.fits.le(32n, u, bound, h_le_u, fb)
      +fjx = N.fits.le(32n, jx, bound, h_le_jx, fb)
      +frx = free.opc.take(Exp.size(x), Nat.add(Exp.size(y), db), t, n, fr0)
      +fryb = free.opc.drop(Exp.size(x), Nat.add(Exp.size(y), db), t, n, fr0)
      +fyb : {N.fits(32n, Nat.add(jx, Nat.add(Exp.size(y), db))) == True{} : Bool} =
        (%K.add.assoc(jx, Exp.size(y), db) : {N.fits(32n, _) == True{} : Bool}; fe)
      +tx = OpcTree.exp(x, n, t)
      +fryb1 = free.opc.after.exp(Nat.add(Exp.size(y), db), x, n, t, jx, fjx, fyb, K.le.refl(jx), fryb)
      +fry = free.opc.take(Exp.size(y), db, tx, jx, fryb1)
      +frb = free.opc.drop(Exp.size(y), db, tx, jx, fryb1)
      +ty = OpcTree.exp(y, jx, tx)
      frb2 = free.opc.after.exp(db, y, jx, tx, u, fu, fe, K.le.refl(u), frb)
      +r_bin = Rw.Bin.raws(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, U.U(n)), Tt.Exp.id(y, ids, U.U(jx)), ids, U.U(u), rest)
      +r_y = Rw.Exp.raws(y, ids, U.U(jx), r_bin)
      +hrw : {Rw.Exp.raws(Sh.Exp.op{o, x, y}, ids, U.U(n), rest) == Rw.Exp.raws(x, ids, U.U(n), r_y) : List<&2, De.Raw>} =
        Equal.trans(List<&2, De.Raw>, Rw.Exp.raws(Sh.Exp.op{o, x, y}, ids, U.U(n), rest),
          Rw.Exp.raws(x, ids, U.U(n), Rw.Exp.raws(y, ids, U.U(jx), Rw.Bin.raws(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, U.U(n)), Tt.Exp.id(y, ids, U.U(jx)), ids, Tt.Exp.next(y, U.U(jx)), rest))),
          Rw.Exp.raws(x, ids, U.U(n), r_y),
          Equal.cong(U32, List<&2, De.Raw>, z => Rw.Exp.raws(x, ids, U.U(n), Rw.Exp.raws(y, ids, z, Rw.Bin.raws(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, U.U(n)), Tt.Exp.id(y, ids, z), ids, Tt.Exp.next(y, z), rest))),
            Tt.Exp.next(x, U.U(n)), U.U(jx), exp.next.size(x, n)),
          Equal.cong(U32, List<&2, De.Raw>, z => Rw.Exp.raws(x, ids, U.U(n), Rw.Exp.raws(y, ids, U.U(jx), Rw.Bin.raws(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, U.U(n)), Tt.Exp.id(y, ids, U.U(jx)), ids, z, rest))),
            Tt.Exp.next(y, U.U(jx)), U.U(u), exp.next.size(y, jx)))
      Equal.trans(Maybe<&2, Va.Order>,
        Va.Order.go(Rw.Exp.raws(Sh.Exp.op{o, x, y}, ids, U.U(n), rest), Some{Va.Order{9, t}}, U.U(bound)),
        Va.Order.go(Rw.Exp.raws(x, ids, U.U(n), r_y), Some{Va.Order{9, t}}, U.U(bound)),
        Va.Order.go(rest, Some{Va.Order{9, OpcTree.bin(Sh.Bin.is_test(o), Tt.Bin.opc(o), u, ty)}}, U.U(bound)),
        Equal.cong(List<&2, De.Raw>, Maybe<&2, Va.Order>, rs => Va.Order.go(rs, Some{Va.Order{9, t}}, U.U(bound)), Rw.Exp.raws(Sh.Exp.op{o, x, y}, ids, U.U(n), rest), Rw.Exp.raws(x, ids, U.U(n), r_y), hrw),
        Equal.trans(Maybe<&2, Va.Order>,
          Va.Order.go(Rw.Exp.raws(x, ids, U.U(n), r_y), Some{Va.Order{9, t}}, U.U(bound)),
          Va.Order.go(r_y, Some{Va.Order{9, tx}}, U.U(bound)),
          Va.Order.go(rest, Some{Va.Order{9, OpcTree.bin(Sh.Bin.is_test(o), Tt.Bin.opc(o), u, ty)}}, U.U(bound)),
          order.exp(x, ids, n, r_y, t, bound, hpos, h_le_jx, fb, frx),
          Equal.trans(Maybe<&2, Va.Order>,
            Va.Order.go(r_y, Some{Va.Order{9, tx}}, U.U(bound)),
            Va.Order.go(r_bin, Some{Va.Order{9, ty}}, U.U(bound)),
            Va.Order.go(rest, Some{Va.Order{9, OpcTree.bin(Sh.Bin.is_test(o), Tt.Bin.opc(o), u, ty)}}, U.U(bound)),
            order.exp(y, ids, jx, r_bin, tx, bound, K.lt.le.lt(0n, n, jx, hpos, K.le.add(n, Exp.size(x))), h_le_u, fb, fry),
            order.bin(Sh.Bin.is_test(o), Tt.Bin.opc(o), bin.seat(o), Tt.Exp.id(x, ids, U.U(n)), Tt.Exp.id(y, ids, U.U(jx)), ids, u, rest, ty, bound,
              K.lt.le.lt(0n, n, u, hpos, K.le.trans(n, jx, u, K.le.add(n, Exp.size(x)), K.le.add(jx, Exp.size(y)))), hle_e, fb, frb2))))
    case Sh.Exp.ones{+x} +hle0 +fr0:
      +jx = Nat.add(n, Exp.size(x))
      +hle1 : {Nat.is_le(1n+jx, bound) == True{} : Bool} = (%K.add.succ(n, Exp.size(x)) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hj_lt = K.le.lt(jx, bound, hle1)
      +fjx = N.fits.le(32n, jx, bound, K.lt.weak(jx, bound, hj_lt), fb)
      +f1 = N.fits.le(32n, 1n+jx, bound, hle1, fb)
      +eq_sz : {1n+Exp.size(x) == Nat.add(Exp.size(x), 1n) : Nat} = Equal.sym(Nat, Nat.add(Exp.size(x), 1n), 1n+Exp.size(x), nat.add1(Exp.size(x)))
      +fr_sz : FreeOpc(t, n, Nat.add(Exp.size(x), 1n)) = (%eq_sz : FreeOpc(t, n, _); fr0)
      +frx = free.opc.take(Exp.size(x), 1n, t, n, fr_sz)
      +fr1 = free.opc.drop(Exp.size(x), 1n, t, n, fr_sz)
      +tx = OpcTree.exp(x, n, t)
      +hj_f = free.opc.hd(tx, jx, 0n, free.opc.after.exp(1n, x, n, t, jx, fjx, (%Equal.sym(Nat, Nat.add(jx, 1n), 1n+jx, nat.add1(jx)) : {N.fits(32n, _) == True{} : Bool}; f1), K.le.refl(jx), fr1))
      +r1 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.BitCount{}, [3, U.U(jx), Tt.Exp.id(x, ids, U.U(n))]}, rest}
      +hrw : {Rw.Exp.raws(Sh.Exp.ones{x}, ids, U.U(n), rest) == Rw.Exp.raws(x, ids, U.U(n), r1) : List<&2, De.Raw>} =
        Equal.cong(U32, List<&2, De.Raw>, z => Rw.Exp.raws(x, ids, U.U(n), Con{De.Raw{Sx.Opc.BitCount{}, [3, z, Tt.Exp.id(x, ids, U.U(n))]}, rest}),
          Tt.Exp.next(x, U.U(n)), U.U(jx), exp.next.size(x, n))
      Equal.trans(Maybe<&2, Va.Order>,
        Va.Order.go(Rw.Exp.raws(Sh.Exp.ones{x}, ids, U.U(n), rest), Some{Va.Order{9, t}}, U.U(bound)),
        Va.Order.go(Rw.Exp.raws(x, ids, U.U(n), r1), Some{Va.Order{9, t}}, U.U(bound)),
        Va.Order.go(rest, Some{Va.Order{9, Tr.Tree.set(Sx.Opc, tx, U.U(jx), Sx.Opc.BitCount{})}}, U.U(bound)),
        Equal.cong(List<&2, De.Raw>, Maybe<&2, Va.Order>, rs => Va.Order.go(rs, Some{Va.Order{9, t}}, U.U(bound)), Rw.Exp.raws(Sh.Exp.ones{x}, ids, U.U(n), rest), Rw.Exp.raws(x, ids, U.U(n), r1), hrw),
        Equal.trans(Maybe<&2, Va.Order>,
          Va.Order.go(Rw.Exp.raws(x, ids, U.U(n), r1), Some{Va.Order{9, t}}, U.U(bound)),
          Va.Order.go(r1, Some{Va.Order{9, tx}}, U.U(bound)),
          Va.Order.go(rest, Some{Va.Order{9, Tr.Tree.set(Sx.Opc, tx, U.U(jx), Sx.Opc.BitCount{})}}, U.U(bound)),
          order.exp(x, ids, n, r1, t, bound, hpos, K.lt.weak(jx, bound, hj_lt), fb, frx),
          order.go.res2(Sx.Opc.BitCount{}, 3, jx, [Tt.Exp.id(x, ids, U.U(n))], rest, tx, bound, {==}, K.lt.le.lt(0n, n, jx, hpos, K.le.add(n, Exp.size(x))), hj_lt, fb, hj_f)))
    case Sh.Exp.pick{+c, +x, +y} +hle0 +fr0:
      +tc = Nat.add(n, Exp.size(c))
      +nx = Nat.add(1n+tc, Exp.size(x))
      +ny = Nat.add(nx, Exp.size(y))
      +eq_e : {Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))) == 1n+ny : Nat} =
        Equal.sym(Nat, 1n+ny, Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
          Equal.trans(Nat, 1n+Nat.add(nx, Exp.size(y)), Nat.add(nx, 1n+Exp.size(y)),
            Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
            Equal.sym(Nat, Nat.add(nx, 1n+Exp.size(y)), 1n+Nat.add(nx, Exp.size(y)), K.add.succ(nx, Exp.size(y))),
            Equal.trans(Nat, Nat.add(Nat.add(1n+tc, Exp.size(x)), 1n+Exp.size(y)), 1n+Nat.add(tc, Nat.add(Exp.size(x), 1n+Exp.size(y))),
              Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
              K.add.assoc(1n+tc, Exp.size(x), 1n+Exp.size(y)),
              Equal.trans(Nat, 1n+Nat.add(tc, Nat.add(Exp.size(x), 1n+Exp.size(y))), Nat.add(tc, 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))),
                Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
                Equal.sym(Nat, Nat.add(tc, 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))), 1n+Nat.add(tc, Nat.add(Exp.size(x), 1n+Exp.size(y))), K.add.succ(tc, Nat.add(Exp.size(x), 1n+Exp.size(y)))),
                K.add.assoc(n, Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))))))
      +hle_e : {Nat.is_le(1n+ny, bound) == True{} : Bool} = (%eq_e : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hny_lt = K.le.lt(ny, bound, hle_e)
      +hnx_le = K.le.trans(nx, ny, bound, K.le.add(nx, Exp.size(y)), K.lt.weak(ny, bound, hny_lt))
      +htc1_le = K.le.trans(1n+tc, nx, bound, K.le.add(1n+tc, Exp.size(x)), hnx_le)
      +htc_lt = K.le.lt(tc, bound, htc1_le)
      +fe = N.fits.le(32n, 1n+ny, bound, hle_e, fb)
      +fny = N.fits.le(32n, ny, 1n+ny, K.le.succ(ny, ny, K.le.refl(ny)), fe)
      +fnx = N.fits.le(32n, nx, ny, K.le.add(nx, Exp.size(y)), fny)
      +ftc1 = N.fits.le(32n, 1n+tc, nx, K.le.add(1n+tc, Exp.size(x)), fnx)
      +ftc = N.fits.le(32n, tc, 1n+tc, K.le.succ(tc, tc, K.le.refl(tc)), ftc1)
      +frc = free.opc.take(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)), t, n, fr0)
      +fr_rest = free.opc.drop(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)), t, n, fr0)
      +f_rest : {N.fits(32n, Nat.add(tc, 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(tc, 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))), Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
           K.add.assoc(n, Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))) : {N.fits(32n, _) == True{} : Bool};
         N.fits.le(32n, Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))), bound, hle0, fb))
      +tc0 = OpcTree.exp(c, n, t)
      +fr_rest1 = free.opc.after.exp(1n+Nat.add(Exp.size(x), 1n+Exp.size(y)), c, n, t, tc, ftc, f_rest, K.le.refl(tc), fr_rest)
      +htc_f = free.opc.hd(tc0, tc, Nat.add(Exp.size(x), 1n+Exp.size(y)), fr_rest1)
      +fr_xy0 = free.opc.tl(tc0, tc, Nat.add(Exp.size(x), 1n+Exp.size(y)), fr_rest1)
      +t1 = Tr.Tree.set(Sx.Opc, tc0, U.U(tc), Sx.Opc.INotEqual{})
      +f_xy : {N.fits(32n, Nat.add(1n+tc, Nat.add(Exp.size(x), 1n+Exp.size(y)))) == True{} : Bool} =
        (%K.add.succ(tc, Nat.add(Exp.size(x), 1n+Exp.size(y))) : {N.fits(32n, _) == True{} : Bool}; f_rest)
      +fr_xy1 = free.opc.after.set.gt(Nat.add(Exp.size(x), 1n+Exp.size(y)), tc0, tc, Sx.Opc.INotEqual{}, 1n+tc, ftc, f_xy, K.le.refl(1n+tc), fr_xy0)
      +frx = free.opc.take(Exp.size(x), 1n+Exp.size(y), t1, 1n+tc, fr_xy1)
      +fr_y0 = free.opc.drop(Exp.size(x), 1n+Exp.size(y), t1, 1n+tc, fr_xy1)
      +t2 = OpcTree.exp(x, 1n+tc, t1)
      +f_y1 : {N.fits(32n, Nat.add(nx, 1n+Exp.size(y))) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(nx, 1n+Exp.size(y)), 1n+ny, K.add.succ(nx, Exp.size(y))) : {N.fits(32n, _) == True{} : Bool}; fe)
      +fr_y1 : FreeOpc(t2, nx, Nat.add(Exp.size(y), 1n)) =
        (%Equal.sym(Nat, Nat.add(Exp.size(y), 1n), 1n+Exp.size(y), nat.add1(Exp.size(y))) : FreeOpc(t2, nx, _);
         free.opc.after.exp(1n+Exp.size(y), x, 1n+tc, t1, nx, fnx, f_y1, K.le.refl(nx), fr_y0))
      +fry = free.opc.take(Exp.size(y), 1n, t2, nx, fr_y1)
      +fr_sel0 = free.opc.drop(Exp.size(y), 1n, t2, nx, fr_y1)
      +t3 = OpcTree.exp(y, nx, t2)
      +hny_f = free.opc.hd(t3, ny, 0n, free.opc.after.exp(1n, y, nx, t2, ny, fny, (%Equal.sym(Nat, Nat.add(ny, 1n), 1n+ny, nat.add1(ny)) : {N.fits(32n, _) == True{} : Bool}; fe), K.le.refl(ny), fr_sel0))
      +r_sel : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Select{}, [3, U.U(ny), U.U(tc), Tt.Exp.id(x, ids, U.U(1n+tc)), Tt.Exp.id(y, ids, U.U(nx))]}, rest}
      +r_y = Rw.Exp.raws(y, ids, U.U(nx), r_sel)
      +r_x = Rw.Exp.raws(x, ids, U.U(1n+tc), r_y)
      +r_t : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(c, ids, U.U(n)), ids, U.U(tc)), r_x}
      +hrw : {Rw.Exp.raws(Sh.Exp.pick{c, x, y}, ids, U.U(n), rest) == Rw.Exp.raws(c, ids, U.U(n), r_t) : List<&2, De.Raw>} =
        Equal.trans(List<&2, De.Raw>, Rw.Exp.raws(Sh.Exp.pick{c, x, y}, ids, U.U(n), rest),
          Rw.Exp.raws(c, ids, U.U(n), Con{Rw.Test.raw(Tt.Exp.id(c, ids, U.U(n)), ids, U.U(tc)), Rw.Exp.raws(x, ids, U.U(1n+tc), Rw.Exp.raws(y, ids, Tt.Exp.next(x, U.U(1n+tc)), Con{De.Raw{Sx.Opc.Select{}, [3, Tt.Exp.next(y, Tt.Exp.next(x, U.U(1n+tc))), U.U(tc), Tt.Exp.id(x, ids, U.U(1n+tc)), Tt.Exp.id(y, ids, Tt.Exp.next(x, U.U(1n+tc)))]}, rest}))}),
          Rw.Exp.raws(c, ids, U.U(n), r_t),
          Equal.cong(U32, List<&2, De.Raw>, z => Rw.Exp.raws(c, ids, U.U(n), Con{Rw.Test.raw(Tt.Exp.id(c, ids, U.U(n)), ids, z), Rw.Exp.raws(x, ids, U32.inc(z), Rw.Exp.raws(y, ids, Tt.Exp.next(x, U32.inc(z)), Con{De.Raw{Sx.Opc.Select{}, [3, Tt.Exp.next(y, Tt.Exp.next(x, U32.inc(z))), z, Tt.Exp.id(x, ids, U32.inc(z)), Tt.Exp.id(y, ids, Tt.Exp.next(x, U32.inc(z)))]}, rest}))}),
            Tt.Exp.next(c, U.U(n)), U.U(tc), exp.next.size(c, n)),
          Equal.trans(List<&2, De.Raw>,
            Rw.Exp.raws(c, ids, U.U(n), Con{Rw.Test.raw(Tt.Exp.id(c, ids, U.U(n)), ids, U.U(tc)), Rw.Exp.raws(x, ids, U.U(1n+tc), Rw.Exp.raws(y, ids, Tt.Exp.next(x, U.U(1n+tc)), Con{De.Raw{Sx.Opc.Select{}, [3, Tt.Exp.next(y, Tt.Exp.next(x, U.U(1n+tc))), U.U(tc), Tt.Exp.id(x, ids, U.U(1n+tc)), Tt.Exp.id(y, ids, Tt.Exp.next(x, U.U(1n+tc)))]}, rest}))}),
            Rw.Exp.raws(c, ids, U.U(n), Con{Rw.Test.raw(Tt.Exp.id(c, ids, U.U(n)), ids, U.U(tc)), Rw.Exp.raws(x, ids, U.U(1n+tc), Rw.Exp.raws(y, ids, U.U(nx), Con{De.Raw{Sx.Opc.Select{}, [3, Tt.Exp.next(y, U.U(nx)), U.U(tc), Tt.Exp.id(x, ids, U.U(1n+tc)), Tt.Exp.id(y, ids, U.U(nx))]}, rest}))}),
            Rw.Exp.raws(c, ids, U.U(n), r_t),
            Equal.cong(U32, List<&2, De.Raw>, z => Rw.Exp.raws(c, ids, U.U(n), Con{Rw.Test.raw(Tt.Exp.id(c, ids, U.U(n)), ids, U.U(tc)), Rw.Exp.raws(x, ids, U.U(1n+tc), Rw.Exp.raws(y, ids, z, Con{De.Raw{Sx.Opc.Select{}, [3, Tt.Exp.next(y, z), U.U(tc), Tt.Exp.id(x, ids, U.U(1n+tc)), Tt.Exp.id(y, ids, z)]}, rest}))}),
              Tt.Exp.next(x, U.U(1n+tc)), U.U(nx), exp.next.size(x, 1n+tc)),
            Equal.cong(U32, List<&2, De.Raw>, z => Rw.Exp.raws(c, ids, U.U(n), Con{Rw.Test.raw(Tt.Exp.id(c, ids, U.U(n)), ids, U.U(tc)), Rw.Exp.raws(x, ids, U.U(1n+tc), Rw.Exp.raws(y, ids, U.U(nx), Con{De.Raw{Sx.Opc.Select{}, [3, z, U.U(tc), Tt.Exp.id(x, ids, U.U(1n+tc)), Tt.Exp.id(y, ids, U.U(nx))]}, rest}))}),
              Tt.Exp.next(y, U.U(nx)), U.U(ny), exp.next.size(y, nx))))
      +htc_pos = K.lt.le.lt(0n, n, tc, hpos, K.le.add(n, Exp.size(c)))
      Equal.trans(Maybe<&2, Va.Order>,
        Va.Order.go(Rw.Exp.raws(Sh.Exp.pick{c, x, y}, ids, U.U(n), rest), Some{Va.Order{9, t}}, U.U(bound)),
        Va.Order.go(Rw.Exp.raws(c, ids, U.U(n), r_t), Some{Va.Order{9, t}}, U.U(bound)),
        Va.Order.go(rest, Some{Va.Order{9, Tr.Tree.set(Sx.Opc, t3, U.U(ny), Sx.Opc.Select{})}}, U.U(bound)),
        Equal.cong(List<&2, De.Raw>, Maybe<&2, Va.Order>, rs => Va.Order.go(rs, Some{Va.Order{9, t}}, U.U(bound)), Rw.Exp.raws(Sh.Exp.pick{c, x, y}, ids, U.U(n), rest), Rw.Exp.raws(c, ids, U.U(n), r_t), hrw),
        Equal.trans(Maybe<&2, Va.Order>,
          Va.Order.go(Rw.Exp.raws(c, ids, U.U(n), r_t), Some{Va.Order{9, t}}, U.U(bound)),
          Va.Order.go(r_t, Some{Va.Order{9, tc0}}, U.U(bound)),
          Va.Order.go(rest, Some{Va.Order{9, Tr.Tree.set(Sx.Opc, t3, U.U(ny), Sx.Opc.Select{})}}, U.U(bound)),
          order.exp(c, ids, n, r_t, t, bound, hpos, K.lt.weak(tc, bound, htc_lt), fb, frc),
          Equal.trans(Maybe<&2, Va.Order>,
            Va.Order.go(r_t, Some{Va.Order{9, tc0}}, U.U(bound)),
            Va.Order.go(r_x, Some{Va.Order{9, t1}}, U.U(bound)),
            Va.Order.go(rest, Some{Va.Order{9, Tr.Tree.set(Sx.Opc, t3, U.U(ny), Sx.Opc.Select{})}}, U.U(bound)),
            order.go.res2(Sx.Opc.INotEqual{}, 2, tc, [Tt.Exp.id(c, ids, U.U(n)), Sh.Ids.const(ids, 0)], r_x, tc0, bound, {==}, htc_pos, htc_lt, fb, htc_f),
            Equal.trans(Maybe<&2, Va.Order>,
              Va.Order.go(r_x, Some{Va.Order{9, t1}}, U.U(bound)),
              Va.Order.go(r_y, Some{Va.Order{9, t2}}, U.U(bound)),
              Va.Order.go(rest, Some{Va.Order{9, Tr.Tree.set(Sx.Opc, t3, U.U(ny), Sx.Opc.Select{})}}, U.U(bound)),
              order.exp(x, ids, 1n+tc, r_y, t1, bound, K.lt.succ(0n, tc, htc_pos), hnx_le, fb, frx),
              Equal.trans(Maybe<&2, Va.Order>,
                Va.Order.go(r_y, Some{Va.Order{9, t2}}, U.U(bound)),
                Va.Order.go(r_sel, Some{Va.Order{9, t3}}, U.U(bound)),
                Va.Order.go(rest, Some{Va.Order{9, Tr.Tree.set(Sx.Opc, t3, U.U(ny), Sx.Opc.Select{})}}, U.U(bound)),
                order.exp(y, ids, nx, r_sel, t2, bound, K.lt.le.lt(0n, 1n+tc, nx, K.lt.succ(0n, tc, htc_pos), K.le.add(1n+tc, Exp.size(x))), K.lt.weak(ny, bound, hny_lt), fb, fry),
                order.go.res2(Sx.Opc.Select{}, 3, ny, [U.U(tc), Tt.Exp.id(x, ids, U.U(1n+tc)), Tt.Exp.id(y, ids, U.U(nx))], rest, t3, bound, {==},
                  K.lt.le.lt(0n, 1n+tc, ny, K.lt.succ(0n, tc, htc_pos), K.le.trans(1n+tc, nx, ny, K.le.add(1n+tc, Exp.size(x)), K.le.add(nx, Exp.size(y)))), hny_lt, fb, hny_f))))))
    case Sh.Exp.lane{} +hle0 Tuple{hn0, Tuple{hn1, _}}:
      +hle2 : {Nat.is_le(2n+n, bound) == True{} : Bool} = (%nat.add2(n) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hn_lt = nat.lt.pred2(n, bound, hle2)
      +hn1_lt = K.le.lt(1n+n, bound, hle2)
      +fn = N.fits.le(32n, n, bound, K.lt.weak(n, bound, hn_lt), fb)
      +fn1 = N.fits.le(32n, 1n+n, bound, K.lt.weak(1n+n, bound, hn1_lt), fb)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Load{})
      +r2 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.CompositeExtract{}, [3, U.U(1n+n), U.U(n), 0]}, rest}
      +hn1_t1 : {Tr.Tree.get(Sx.Opc, t1, U.U(1n+n)) == None{} : Maybe<&2, Sx.Opc>} =
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t1, U.U(1n+n)), Tr.Tree.get(Sx.Opc, t, U.U(1n+n)), None{},
          opc.set.gt(t, n, Sx.Opc.Load{}, 1n+n, fn, fn1, K.le.refl(1n+n)), hn1)
      Equal.trans(Maybe<&2, Va.Order>,
        Va.Order.go(Rw.Exp.raws(Sh.Exp.lane{}, ids, U.U(n), rest), Some{Va.Order{9, t}}, U.U(bound)),
        Va.Order.go(r2, Some{Va.Order{9, t1}}, U.U(bound)),
        Va.Order.go(rest, Some{Va.Order{9, Tr.Tree.set(Sx.Opc, t1, U.U(1n+n), Sx.Opc.CompositeExtract{})}}, U.U(bound)),
        order.go.res2(Sx.Opc.Load{}, 4, n, [12], r2, t, bound, {==}, hpos, hn_lt, fb, hn0),
        order.go.res2(Sx.Opc.CompositeExtract{}, 3, 1n+n, [U.U(n), 0], rest, t1, bound, {==}, K.lt.succ(0n, n, hpos), hn1_lt, fb, hn1_t1))
def CaseFree(is_case: Bool, t: Tr.Tree<Sx.Opc>, j: Nat, c: Sh.Code) -> Data:
  match is_case:
    case True{}:
      FreeOpc(t, 1n+j, Cases.len(c))
    case False{}:
      Unit

def order.code(c: Sh.Code, is_case: Bool, +ids: Sh.Ids, +n: Nat, +m: U32, +j: Nat, +rest: List<&2, De.Raw>, +t: Tr.Tree<Sx.Opc>, +bound: Nat,
  +hs: {Tf.StructOk(c, is_case) == True{} : Bool},
  +hj: {Nat.is_le(Bool.pick(Nat, is_case, Nat.add(1n+j, Cases.len(c)), 0n), n) == True{} : Bool},
  +hpos: {Nat.is_lt(0n, n) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(n, Code.size(c)), bound) == True{} : Bool},
  +fb: {N.fits(32n, bound) == True{} : Bool},
  fr: FreeOpc(t, n, Code.size(c)), cf: CaseFree(is_case, t, j, c)) ->
  {Va.Order.go(Rw.Code.raws(c, ids, U.U(n), m, U.U(j), rest), Some{Va.Order{9, t}}, U.U(bound)) ==
   Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(c, n, j, t)}}, U.U(bound)) : Maybe<&2, Va.Order>}:
  match c is_case hs hj hle fr cf:
    case Sh.Code.end{} _ _ _ _ _ _:
      {==}
    case Sh.Code.set{+v, +e, +d} False{} +hd _ +hle0 +fr0 _:
      +ne = Nat.add(n, Exp.size(e))
      +hle_d : {Nat.is_le(Nat.add(ne, Code.size(d)), bound) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(ne, Code.size(d)), Nat.add(n, Nat.add(Exp.size(e), Code.size(d))), K.add.assoc(n, Exp.size(e), Code.size(d))) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +h_le_ne = K.le.trans(ne, Nat.add(ne, Code.size(d)), bound, K.le.add(ne, Code.size(d)), hle_d)
      +fne = N.fits.le(32n, ne, bound, h_le_ne, fb)
      +fnd = N.fits.le(32n, Nat.add(ne, Code.size(d)), bound, hle_d, fb)
      +fre = free.opc.take(Exp.size(e), Code.size(d), t, n, fr0)
      +frd = free.opc.after.exp(Code.size(d), e, n, t, ne, fne, fnd, K.le.refl(ne), free.opc.drop(Exp.size(e), Code.size(d), t, n, fr0))
      +te = OpcTree.exp(e, n, t)
      +rd = Rw.Code.raws(d, ids, U.U(ne), m, U.U(j), rest)
      +r1 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, v), Tt.Exp.id(e, ids, U.U(n))]}, rd}
      +hrw : {Rw.Code.raws(Sh.Code.set{v, e, d}, ids, U.U(n), m, U.U(j), rest) == Rw.Exp.raws(e, ids, U.U(n), r1) : List<&2, De.Raw>} =
        Equal.cong(U32, List<&2, De.Raw>, z => Rw.Exp.raws(e, ids, U.U(n), Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, v), Tt.Exp.id(e, ids, U.U(n))]}, Rw.Code.raws(d, ids, z, m, U.U(j), rest)}),
          Tt.Exp.next(e, U.U(n)), U.U(ne), exp.next.size(e, n))
      Equal.trans(Maybe<&2, Va.Order>,
        Va.Order.go(Rw.Code.raws(Sh.Code.set{v, e, d}, ids, U.U(n), m, U.U(j), rest), Some{Va.Order{9, t}}, U.U(bound)),
        Va.Order.go(Rw.Exp.raws(e, ids, U.U(n), r1), Some{Va.Order{9, t}}, U.U(bound)),
        Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, ne, j, te)}}, U.U(bound)),
        Equal.cong(List<&2, De.Raw>, Maybe<&2, Va.Order>, rs => Va.Order.go(rs, Some{Va.Order{9, t}}, U.U(bound)), Rw.Code.raws(Sh.Code.set{v, e, d}, ids, U.U(n), m, U.U(j), rest), Rw.Exp.raws(e, ids, U.U(n), r1), hrw),
        Equal.trans(Maybe<&2, Va.Order>,
          Va.Order.go(Rw.Exp.raws(e, ids, U.U(n), r1), Some{Va.Order{9, t}}, U.U(bound)),
          Va.Order.go(r1, Some{Va.Order{9, te}}, U.U(bound)),
          Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, ne, j, te)}}, U.U(bound)),
          order.exp(e, ids, n, r1, t, bound, hpos, h_le_ne, fb, fre),
          Equal.trans(Maybe<&2, Va.Order>,
            Va.Order.go(r1, Some{Va.Order{9, te}}, U.U(bound)),
            Va.Order.go(rd, Some{Va.Order{9, te}}, U.U(bound)),
            Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, ne, j, te)}}, U.U(bound)),
            order.go.nores(Sx.Opc.Store{}, [Sh.Ids.var(ids, v), Tt.Exp.id(e, ids, U.U(n))], rd, te, U.U(bound), {==}),
            order.code(d, False{}, ids, ne, m, j, rest, te, bound, hd, nat.le.zero(ne), K.lt.le.lt(0n, n, ne, hpos, K.le.add(n, Exp.size(e))), hle_d, fb, frd, Unit{}))))
    case Sh.Code.put{+b, +i, +e, +d} False{} +hd _ +hle0 +fr0 _:
      +ni = Nat.add(n, Exp.size(i))
      +p = Nat.add(ni, Exp.size(e))
      +eq_d : {Nat.add(1n+p, Code.size(d)) == Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))) : Nat} =
        Equal.trans(Nat, 1n+Nat.add(p, Code.size(d)), Nat.add(p, 1n+Code.size(d)), Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))),
          Equal.sym(Nat, Nat.add(p, 1n+Code.size(d)), 1n+Nat.add(p, Code.size(d)), K.add.succ(p, Code.size(d))),
          Equal.trans(Nat, Nat.add(Nat.add(ni, Exp.size(e)), 1n+Code.size(d)), Nat.add(ni, Nat.add(Exp.size(e), 1n+Code.size(d))),
            Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))),
            K.add.assoc(ni, Exp.size(e), 1n+Code.size(d)), K.add.assoc(n, Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))))
      +hle_d : {Nat.is_le(Nat.add(1n+p, Code.size(d)), bound) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(1n+p, Code.size(d)), Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))), eq_d) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +h_le_p1 = K.le.trans(1n+p, Nat.add(1n+p, Code.size(d)), bound, K.le.add(1n+p, Code.size(d)), hle_d)
      +hp_lt = K.le.lt(p, bound, h_le_p1)
      +h_le_ni = K.le.trans(ni, p, bound, K.le.add(ni, Exp.size(e)), K.lt.weak(p, bound, hp_lt))
      +fd = N.fits.le(32n, Nat.add(1n+p, Code.size(d)), bound, hle_d, fb)
      +fp = N.fits.le(32n, p, bound, K.lt.weak(p, bound, hp_lt), fb)
      +fni = N.fits.le(32n, ni, bound, h_le_ni, fb)
      +fri = free.opc.take(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)), t, n, fr0)
      +fr_ed0 = free.opc.drop(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)), t, n, fr0)
      +f_ed : {N.fits(32n, Nat.add(ni, Nat.add(Exp.size(e), 1n+Code.size(d)))) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(ni, Nat.add(Exp.size(e), 1n+Code.size(d))), Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))),
           K.add.assoc(n, Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))) : {N.fits(32n, _) == True{} : Bool};
         N.fits.le(32n, Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))), bound, hle0, fb))
      +ti = OpcTree.exp(i, n, t)
      +fr_ed1 = free.opc.after.exp(Nat.add(Exp.size(e), 1n+Code.size(d)), i, n, t, ni, fni, f_ed, K.le.refl(ni), fr_ed0)
      +fre = free.opc.take(Exp.size(e), 1n+Code.size(d), ti, ni, fr_ed1)
      +fr_pd0 = free.opc.drop(Exp.size(e), 1n+Code.size(d), ti, ni, fr_ed1)
      +f_pd : {N.fits(32n, Nat.add(p, 1n+Code.size(d))) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(p, 1n+Code.size(d)), 1n+Nat.add(p, Code.size(d)), K.add.succ(p, Code.size(d))) : {N.fits(32n, _) == True{} : Bool}; fd)
      +te = OpcTree.exp(e, ni, ti)
      +fr_pd1 = free.opc.after.exp(1n+Code.size(d), e, ni, ti, p, fp, f_pd, K.le.refl(p), fr_pd0)
      +hp_f = free.opc.hd(te, p, Code.size(d), fr_pd1)
      +tp = Tr.Tree.set(Sx.Opc, te, U.U(p), Sx.Opc.AccessChain{})
      +frd = free.opc.after.set.gt(Code.size(d), te, p, Sx.Opc.AccessChain{}, 1n+p, fp, fd, K.le.refl(1n+p), free.opc.tl(te, p, Code.size(d), fr_pd1))
      +rd = Rw.Code.raws(d, ids, U.U(1n+p), m, U.U(j), rest)
      +r_st : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Store{}, [U.U(p), Tt.Exp.id(e, ids, U.U(ni)), 32]}, rd}
      +r_pl : List<&2, De.Raw> = Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, U.U(n)), ids, U.U(p)), r_st}
      +r_e = Rw.Exp.raws(e, ids, U.U(ni), r_pl)
      +hrw : {Rw.Code.raws(Sh.Code.put{b, i, e, d}, ids, U.U(n), m, U.U(j), rest) == Rw.Exp.raws(i, ids, U.U(n), r_e) : List<&2, De.Raw>} =
        Equal.trans(List<&2, De.Raw>, Rw.Code.raws(Sh.Code.put{b, i, e, d}, ids, U.U(n), m, U.U(j), rest),
          Rw.Exp.raws(i, ids, U.U(n), Rw.Exp.raws(e, ids, U.U(ni), Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, U.U(n)), ids, Tt.Exp.next(e, U.U(ni))),
            Con{De.Raw{Sx.Opc.Store{}, [Tt.Exp.next(e, U.U(ni)), Tt.Exp.id(e, ids, U.U(ni)), 32]}, Rw.Code.raws(d, ids, U32.inc(Tt.Exp.next(e, U.U(ni))), m, U.U(j), rest)}})),
          Rw.Exp.raws(i, ids, U.U(n), r_e),
          Equal.cong(U32, List<&2, De.Raw>, z => Rw.Exp.raws(i, ids, U.U(n), Rw.Exp.raws(e, ids, z, Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, U.U(n)), ids, Tt.Exp.next(e, z)),
            Con{De.Raw{Sx.Opc.Store{}, [Tt.Exp.next(e, z), Tt.Exp.id(e, ids, z), 32]}, Rw.Code.raws(d, ids, U32.inc(Tt.Exp.next(e, z)), m, U.U(j), rest)}})),
            Tt.Exp.next(i, U.U(n)), U.U(ni), exp.next.size(i, n)),
          Equal.cong(U32, List<&2, De.Raw>, z => Rw.Exp.raws(i, ids, U.U(n), Rw.Exp.raws(e, ids, U.U(ni), Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, U.U(n)), ids, z),
            Con{De.Raw{Sx.Opc.Store{}, [z, Tt.Exp.id(e, ids, U.U(ni)), 32]}, Rw.Code.raws(d, ids, U32.inc(z), m, U.U(j), rest)}})),
            Tt.Exp.next(e, U.U(ni)), U.U(p), exp.next.size(e, ni)))
      +hni_pos = K.lt.le.lt(0n, n, ni, hpos, K.le.add(n, Exp.size(i)))
      +hp_pos = K.lt.le.lt(0n, ni, p, hni_pos, K.le.add(ni, Exp.size(e)))
      Equal.trans(Maybe<&2, Va.Order>,
        Va.Order.go(Rw.Code.raws(Sh.Code.put{b, i, e, d}, ids, U.U(n), m, U.U(j), rest), Some{Va.Order{9, t}}, U.U(bound)),
        Va.Order.go(Rw.Exp.raws(i, ids, U.U(n), r_e), Some{Va.Order{9, t}}, U.U(bound)),
        Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, 1n+p, j, tp)}}, U.U(bound)),
        Equal.cong(List<&2, De.Raw>, Maybe<&2, Va.Order>, rs => Va.Order.go(rs, Some{Va.Order{9, t}}, U.U(bound)), Rw.Code.raws(Sh.Code.put{b, i, e, d}, ids, U.U(n), m, U.U(j), rest), Rw.Exp.raws(i, ids, U.U(n), r_e), hrw),
        Equal.trans(Maybe<&2, Va.Order>,
          Va.Order.go(Rw.Exp.raws(i, ids, U.U(n), r_e), Some{Va.Order{9, t}}, U.U(bound)),
          Va.Order.go(r_e, Some{Va.Order{9, ti}}, U.U(bound)),
          Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, 1n+p, j, tp)}}, U.U(bound)),
          order.exp(i, ids, n, r_e, t, bound, hpos, h_le_ni, fb, fri),
          Equal.trans(Maybe<&2, Va.Order>,
            Va.Order.go(r_e, Some{Va.Order{9, ti}}, U.U(bound)),
            Va.Order.go(r_pl, Some{Va.Order{9, te}}, U.U(bound)),
            Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, 1n+p, j, tp)}}, U.U(bound)),
            order.exp(e, ids, ni, r_pl, ti, bound, hni_pos, K.lt.weak(p, bound, hp_lt), fb, fre),
            Equal.trans(Maybe<&2, Va.Order>,
              Va.Order.go(r_pl, Some{Va.Order{9, te}}, U.U(bound)),
              Va.Order.go(r_st, Some{Va.Order{9, tp}}, U.U(bound)),
              Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, 1n+p, j, tp)}}, U.U(bound)),
              order.go.res2(Sx.Opc.AccessChain{}, 9, p, [U32.add(14, b), Sh.Ids.const(ids, 0), Tt.Exp.id(i, ids, U.U(n))], r_st, te, bound, {==}, hp_pos, hp_lt, fb, hp_f),
              Equal.trans(Maybe<&2, Va.Order>,
                Va.Order.go(r_st, Some{Va.Order{9, tp}}, U.U(bound)),
                Va.Order.go(rd, Some{Va.Order{9, tp}}, U.U(bound)),
                Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, 1n+p, j, tp)}}, U.U(bound)),
                order.go.nores(Sx.Opc.Store{}, [U.U(p), Tt.Exp.id(e, ids, U.U(ni)), 32], rd, tp, U.U(bound), {==}),
                order.code(d, False{}, ids, 1n+p, m, j, rest, tp, bound, hd, nat.le.zero(1n+p), K.lt.succ(0n, p, hp_pos), hle_d, fb, frd, Unit{}))))))
    case Sh.Code.if{+e, +a, +b, +d} False{} +hi _ +hle0 +fr0 _:
      +ha = K.and.l(Tf.StructOk(a, False{}), Tf.StructOk(b, False{}) && Tf.StructOk(d, False{}), hi)
      +hbd = K.and.r(Tf.StructOk(a, False{}), Tf.StructOk(b, False{}) && Tf.StructOk(d, False{}), hi)
      +hb = K.and.l(Tf.StructOk(b, False{}), Tf.StructOk(d, False{}), hbd)
      +hd = K.and.r(Tf.StructOk(b, False{}), Tf.StructOk(d, False{}), hbd)
      +l = Nat.add(n, Exp.size(e))
      +na : Nat = 4n+l
      +nb = Nat.add(na, Code.size(a))
      +nd = Nat.add(nb, Code.size(b))
      +s_abd = Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d)))
      +eq_d : {Nat.add(nd, Code.size(d)) == Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(nb, Code.size(b)), Code.size(d)), Nat.add(nb, Nat.add(Code.size(b), Code.size(d))), Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)),
          K.add.assoc(nb, Code.size(b), Code.size(d)),
          Equal.trans(Nat, Nat.add(Nat.add(4n+l, Code.size(a)), Nat.add(Code.size(b), Code.size(d))), 4n+Nat.add(l, s_abd), Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)),
            K.add.assoc(4n+l, Code.size(a), Nat.add(Code.size(b), Code.size(d))),
            Equal.trans(Nat, 4n+Nat.add(l, s_abd), Nat.add(l, 4n+s_abd), Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)),
              Equal.sym(Nat, Nat.add(l, 4n+s_abd), 4n+Nat.add(l, s_abd), nat.add4.l(l, s_abd)), K.add.assoc(n, Exp.size(e), 4n+s_abd))))
      +hle_d : {Nat.is_le(Nat.add(nd, Code.size(d)), bound) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(nd, Code.size(d)), Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)), eq_d) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hnd_le = K.le.trans(nd, Nat.add(nd, Code.size(d)), bound, K.le.add(nd, Code.size(d)), hle_d)
      +hnb_le = K.le.trans(nb, nd, bound, K.le.add(nb, Code.size(b)), hnd_le)
      +hna_le = K.le.trans(na, nb, bound, K.le.add(na, Code.size(a)), hnb_le)
      +hl3_lt = K.le.lt(3n+l, bound, hna_le)
      +hl2_lt = K.lt.pred(2n+l, bound, hl3_lt)
      +hl1_lt = K.lt.pred(1n+l, bound, hl2_lt)
      +hl_lt = K.lt.pred(l, bound, hl1_lt)
      +fd = N.fits.le(32n, Nat.add(nd, Code.size(d)), bound, hle_d, fb)
      +fnd = N.fits.le(32n, nd, bound, hnd_le, fb)
      +fnb = N.fits.le(32n, nb, bound, hnb_le, fb)
      +fna = N.fits.le(32n, na, bound, hna_le, fb)
      +fl3 = N.fits.le(32n, 3n+l, bound, K.lt.weak(3n+l, bound, hl3_lt), fb)
      +fl2 = N.fits.le(32n, 2n+l, bound, K.lt.weak(2n+l, bound, hl2_lt), fb)
      +fl1 = N.fits.le(32n, 1n+l, bound, K.lt.weak(1n+l, bound, hl1_lt), fb)
      +fl = N.fits.le(32n, l, bound, K.lt.weak(l, bound, hl_lt), fb)
      +fre = free.opc.take(Exp.size(e), 4n+s_abd, t, n, fr0)
      +fr_40 = free.opc.drop(Exp.size(e), 4n+s_abd, t, n, fr0)
      +f_4 : {N.fits(32n, Nat.add(l, 4n+s_abd)) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(l, 4n+s_abd), Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)), K.add.assoc(n, Exp.size(e), 4n+s_abd)) : {N.fits(32n, _) == True{} : Bool};
         N.fits.le(32n, Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)), bound, hle0, fb))
      +te = OpcTree.exp(e, n, t)
      +fr_4 = free.opc.after.exp(4n+s_abd, e, n, t, l, fl, f_4, K.le.refl(l), fr_40)
      +hl0_te = free.opc.hd(te, l, 3n+s_abd, fr_4)
      +fr_3 = free.opc.tl(te, l, 3n+s_abd, fr_4)
      +hl1_te = free.opc.hd(te, 1n+l, 2n+s_abd, fr_3)
      +fr_2 = free.opc.tl(te, 1n+l, 2n+s_abd, fr_3)
      +hl2_te = free.opc.hd(te, 2n+l, 1n+s_abd, fr_2)
      +fr_1 = free.opc.tl(te, 2n+l, 1n+s_abd, fr_2)
      +hl3_te = free.opc.hd(te, 3n+l, s_abd, fr_1)
      +fr_abd0 = free.opc.tl(te, 3n+l, s_abd, fr_1)
      +f_abd : {N.fits(32n, Nat.add(na, s_abd)) == True{} : Bool} =
        (%nat.add4.l(l, s_abd) : {N.fits(32n, _) == True{} : Bool}; f_4)
      +t0a = Tr.Tree.set(Sx.Opc, te, U.U(3n+l), Sx.Opc.INotEqual{})
      +t1 = Tr.Tree.set(Sx.Opc, t0a, U.U(1n+l), Sx.Opc.Label{})
      +hl1_t0a : {Tr.Tree.get(Sx.Opc, t0a, U.U(1n+l)) == None{} : Maybe<&2, Sx.Opc>} =
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t0a, U.U(1n+l)), Tr.Tree.get(Sx.Opc, te, U.U(1n+l)), None{},
          opc.set.lt(te, 3n+l, Sx.Opc.INotEqual{}, 1n+l, fl3, fl1, K.lt.succ(1n+l, 2n+l, Rw.nat.lt.succ(1n+l))), hl1_te)
      +fr_abd1 = free.opc.after.set.gt(s_abd, t0a, 1n+l, Sx.Opc.Label{}, na, fl1, f_abd, K.le.succ(2n+l, 3n+l, K.le.succ(2n+l, 2n+l, K.le.refl(2n+l))),
        free.opc.after.set.gt(s_abd, te, 3n+l, Sx.Opc.INotEqual{}, na, fl3, f_abd, K.le.refl(na), fr_abd0))
      +fra = free.opc.take(Code.size(a), Nat.add(Code.size(b), Code.size(d)), t1, na, fr_abd1)
      +fr_bd0 = free.opc.drop(Code.size(a), Nat.add(Code.size(b), Code.size(d)), t1, na, fr_abd1)
      +ta = OpcTree.code(a, na, j, t1)
      +hl2_t1 : {Tr.Tree.get(Sx.Opc, t1, U.U(2n+l)) == None{} : Maybe<&2, Sx.Opc>} =
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t1, U.U(2n+l)), Tr.Tree.get(Sx.Opc, t0a, U.U(2n+l)), None{},
          opc.set.gt(t0a, 1n+l, Sx.Opc.Label{}, 2n+l, fl1, fl2, K.le.refl(2n+l)),
          Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t0a, U.U(2n+l)), Tr.Tree.get(Sx.Opc, te, U.U(2n+l)), None{},
            opc.set.lt(te, 3n+l, Sx.Opc.INotEqual{}, 2n+l, fl3, fl2, Rw.nat.lt.succ(2n+l)), hl2_te))
      +hl2_ta : {Tr.Tree.get(Sx.Opc, ta, U.U(2n+l)) == None{} : Maybe<&2, Sx.Opc>} =
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, ta, U.U(2n+l)), Tr.Tree.get(Sx.Opc, t1, U.U(2n+l)), None{},
          opc.code.below(a, False{}, na, j, t1, 2n+l, ha, nat.le.zero(na), fnb, fl2, K.lt.succ(2n+l, 3n+l, Rw.nat.lt.succ(2n+l))), hl2_t1)
      +t2 = Tr.Tree.set(Sx.Opc, ta, U.U(2n+l), Sx.Opc.Label{})
      +f_bd : {N.fits(32n, Nat.add(nb, Nat.add(Code.size(b), Code.size(d)))) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(nb, Nat.add(Code.size(b), Code.size(d))), Nat.add(na, s_abd), K.add.assoc(na, Code.size(a), Nat.add(Code.size(b), Code.size(d)))) : {N.fits(32n, _) == True{} : Bool}; f_abd)
      +fr_bd1 = free.opc.after.set.gt(Nat.add(Code.size(b), Code.size(d)), ta, 2n+l, Sx.Opc.Label{}, nb, fl2, f_bd,
        K.le.trans(3n+l, na, nb, K.le.succ(3n+l, 3n+l, K.le.refl(3n+l)), K.le.add(na, Code.size(a))),
        free.opc.after.code.above(Nat.add(Code.size(b), Code.size(d)), a, False{}, na, j, t1, nb, ha, nat.le.zero(na), fnb, f_bd, K.le.refl(nb), fr_bd0))
      +frb = free.opc.take(Code.size(b), Code.size(d), t2, nb, fr_bd1)
      +fr_d0 = free.opc.drop(Code.size(b), Code.size(d), t2, nb, fr_bd1)
      +tb = OpcTree.code(b, nb, j, t2)
      +hl0_t1 : {Tr.Tree.get(Sx.Opc, t1, U.U(l)) == None{} : Maybe<&2, Sx.Opc>} =
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t1, U.U(l)), Tr.Tree.get(Sx.Opc, t0a, U.U(l)), None{},
          opc.set.lt(t0a, 1n+l, Sx.Opc.Label{}, l, fl1, fl, Rw.nat.lt.succ(l)),
          Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t0a, U.U(l)), Tr.Tree.get(Sx.Opc, te, U.U(l)), None{},
            opc.set.lt(te, 3n+l, Sx.Opc.INotEqual{}, l, fl3, fl, K.lt.succ(l, 2n+l, K.lt.succ(l, 1n+l, Rw.nat.lt.succ(l)))), hl0_te))
      +hl0_tb : {Tr.Tree.get(Sx.Opc, tb, U.U(l)) == None{} : Maybe<&2, Sx.Opc>} =
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tb, U.U(l)), Tr.Tree.get(Sx.Opc, t2, U.U(l)), None{},
          opc.code.below(b, False{}, nb, j, t2, l, hb, nat.le.zero(nb), fnd, fl,
            K.lt.le.lt(l, na, nb, K.lt.succ(l, 3n+l, K.lt.succ(l, 2n+l, K.lt.succ(l, 1n+l, Rw.nat.lt.succ(l)))), K.le.add(na, Code.size(a)))),
          Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t2, U.U(l)), Tr.Tree.get(Sx.Opc, ta, U.U(l)), None{},
            opc.set.lt(ta, 2n+l, Sx.Opc.Label{}, l, fl2, fl, K.lt.succ(l, 1n+l, Rw.nat.lt.succ(l))),
            Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, ta, U.U(l)), Tr.Tree.get(Sx.Opc, t1, U.U(l)), None{},
              opc.code.below(a, False{}, na, j, t1, l, ha, nat.le.zero(na), fnb, fl,
                K.lt.succ(l, 3n+l, K.lt.succ(l, 2n+l, K.lt.succ(l, 1n+l, Rw.nat.lt.succ(l))))), hl0_t1)))
      +t3 = Tr.Tree.set(Sx.Opc, tb, U.U(l), Sx.Opc.Label{})
      +frd = free.opc.after.set.gt(Code.size(d), tb, l, Sx.Opc.Label{}, nd, fl, fd,
        K.le.trans(1n+l, na, nd, K.le.succ(1n+l, 3n+l, K.le.succ(1n+l, 2n+l, K.le.succ(1n+l, 1n+l, K.le.refl(1n+l)))),
          K.le.trans(na, nb, nd, K.le.add(na, Code.size(a)), K.le.add(nb, Code.size(b)))),
        free.opc.after.code.above(Code.size(d), b, False{}, nb, j, t2, nd, hb, nat.le.zero(nb), fnd, fd, K.le.refl(nd), fr_d0))
      +rd = Rw.Code.raws(d, ids, U.U(nd), m, U.U(j), rest)
      +rl0 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [U.U(l)]}, rd}
      +rbl : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [U.U(l)]}, rl0}
      +rb = Rw.Code.raws(b, ids, U.U(nb), m, U.U(j), rbl)
      +rl2 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [U.U(2n+l)]}, rb}
      +rab : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [U.U(l)]}, rl2}
      +ra = Rw.Code.raws(a, ids, U.U(na), m, U.U(j), rab)
      +rl1 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [U.U(1n+l)]}, ra}
      +rbc : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.BranchConditional{}, [U.U(3n+l), U.U(1n+l), U.U(2n+l)]}, rl1}
      +rsm : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.SelectionMerge{}, [U.U(l), 0]}, rbc}
      +rt : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(e, ids, U.U(n)), ids, U.U(3n+l)), rsm}
      +el = exp.next.size(e, n)
      +el1 : {U32.add(U.U(l), 1) == U.U(1n+l) : U32} = u32.add1(l)
      +el2 : {U32.add(U.U(l), 2) == U.U(2n+l) : U32} = u32.add2(l)
      +el3 : {U32.add(U.U(l), 3) == U.U(3n+l) : U32} = u32.add3(l)
      +el4 : {U32.add(U.U(l), 4) == U.U(na) : U32} = u32.add4(l)
      +enb : {Tt.Code.next(a, U32.add(U.U(l), 4)) == U.U(nb) : U32} =
        Equal.trans(U32, Tt.Code.next(a, U32.add(U.U(l), 4)), Tt.Code.next(a, U.U(na)), U.U(nb),
          Equal.cong(U32, U32, z => Tt.Code.next(a, z), U32.add(U.U(l), 4), U.U(na), el4), code.next.size(a, na))
      +end_e : {Tt.Code.next(b, Tt.Code.next(a, U32.add(U.U(l), 4))) == U.U(nd) : U32} =
        Equal.trans(U32, Tt.Code.next(b, Tt.Code.next(a, U32.add(U.U(l), 4))), Tt.Code.next(b, U.U(nb)), U.U(nd),
          Equal.cong(U32, U32, z => Tt.Code.next(b, z), Tt.Code.next(a, U32.add(U.U(l), 4)), U.U(nb), enb), code.next.size(b, nb))
      +hrw : {Rw.Code.raws(Sh.Code.if{e, a, b, d}, ids, U.U(n), m, U.U(j), rest) == Rw.Exp.raws(e, ids, U.U(n), rt) : List<&2, De.Raw>} =
        (%Equal.sym(U32, Tt.Exp.next(e, U.U(n)), U.U(l), el) :
          {Rw.Exp.raws(e, ids, U.U(n), Con{Rw.Test.raw(Tt.Exp.id(e, ids, U.U(n)), ids, U32.add(_, 3)),
            Con{De.Raw{Sx.Opc.SelectionMerge{}, [_, 0]}, Con{De.Raw{Sx.Opc.BranchConditional{}, [U32.add(_, 3), U32.add(_, 1), U32.add(_, 2)]},
            Con{De.Raw{Sx.Opc.Label{}, [U32.add(_, 1)]}, Rw.Code.raws(a, ids, U32.add(_, 4), m, U.U(j),
              Con{De.Raw{Sx.Opc.Branch{}, [_]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(_, 2)]}, Rw.Code.raws(b, ids, Tt.Code.next(a, U32.add(_, 4)), m, U.U(j),
                Con{De.Raw{Sx.Opc.Branch{}, [_]}, Con{De.Raw{Sx.Opc.Label{}, [_]}, Rw.Code.raws(d, ids, Tt.Code.next(b, Tt.Code.next(a, U32.add(_, 4))), m, U.U(j), rest)}})}})}}}}) ==
           Rw.Exp.raws(e, ids, U.U(n), rt) : List<&2, De.Raw>};
         %Equal.sym(U32, Tt.Code.next(b, Tt.Code.next(a, U32.add(U.U(l), 4))), U.U(nd), end_e) :
          {Rw.Exp.raws(e, ids, U.U(n), Con{Rw.Test.raw(Tt.Exp.id(e, ids, U.U(n)), ids, U32.add(U.U(l), 3)),
            Con{De.Raw{Sx.Opc.SelectionMerge{}, [U.U(l), 0]}, Con{De.Raw{Sx.Opc.BranchConditional{}, [U32.add(U.U(l), 3), U32.add(U.U(l), 1), U32.add(U.U(l), 2)]},
            Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(l), 1)]}, Rw.Code.raws(a, ids, U32.add(U.U(l), 4), m, U.U(j),
              Con{De.Raw{Sx.Opc.Branch{}, [U.U(l)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(l), 2)]}, Rw.Code.raws(b, ids, Tt.Code.next(a, U32.add(U.U(l), 4)), m, U.U(j),
                Con{De.Raw{Sx.Opc.Branch{}, [U.U(l)]}, Con{De.Raw{Sx.Opc.Label{}, [U.U(l)]}, Rw.Code.raws(d, ids, _, m, U.U(j), rest)}})}})}}}}) ==
           Rw.Exp.raws(e, ids, U.U(n), rt) : List<&2, De.Raw>};
         %Equal.sym(U32, Tt.Code.next(a, U32.add(U.U(l), 4)), U.U(nb), enb) :
          {Rw.Exp.raws(e, ids, U.U(n), Con{Rw.Test.raw(Tt.Exp.id(e, ids, U.U(n)), ids, U32.add(U.U(l), 3)),
            Con{De.Raw{Sx.Opc.SelectionMerge{}, [U.U(l), 0]}, Con{De.Raw{Sx.Opc.BranchConditional{}, [U32.add(U.U(l), 3), U32.add(U.U(l), 1), U32.add(U.U(l), 2)]},
            Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(l), 1)]}, Rw.Code.raws(a, ids, U32.add(U.U(l), 4), m, U.U(j),
              Con{De.Raw{Sx.Opc.Branch{}, [U.U(l)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(l), 2)]}, Rw.Code.raws(b, ids, _, m, U.U(j), rbl)}})}}}}) ==
           Rw.Exp.raws(e, ids, U.U(n), rt) : List<&2, De.Raw>};
         %Equal.sym(U32, U32.add(U.U(l), 4), U.U(na), el4) :
          {Rw.Exp.raws(e, ids, U.U(n), Con{Rw.Test.raw(Tt.Exp.id(e, ids, U.U(n)), ids, U32.add(U.U(l), 3)),
            Con{De.Raw{Sx.Opc.SelectionMerge{}, [U.U(l), 0]}, Con{De.Raw{Sx.Opc.BranchConditional{}, [U32.add(U.U(l), 3), U32.add(U.U(l), 1), U32.add(U.U(l), 2)]},
            Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(l), 1)]}, Rw.Code.raws(a, ids, _, m, U.U(j),
              Con{De.Raw{Sx.Opc.Branch{}, [U.U(l)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(l), 2)]}, rb}})}}}}) ==
           Rw.Exp.raws(e, ids, U.U(n), rt) : List<&2, De.Raw>};
         %Equal.sym(U32, U32.add(U.U(l), 3), U.U(3n+l), el3) :
          {Rw.Exp.raws(e, ids, U.U(n), Con{Rw.Test.raw(Tt.Exp.id(e, ids, U.U(n)), ids, _),
            Con{De.Raw{Sx.Opc.SelectionMerge{}, [U.U(l), 0]}, Con{De.Raw{Sx.Opc.BranchConditional{}, [_, U32.add(U.U(l), 1), U32.add(U.U(l), 2)]},
            Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(l), 1)]}, Rw.Code.raws(a, ids, U.U(na), m, U.U(j),
              Con{De.Raw{Sx.Opc.Branch{}, [U.U(l)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(l), 2)]}, rb}})}}}}) ==
           Rw.Exp.raws(e, ids, U.U(n), rt) : List<&2, De.Raw>};
         %Equal.sym(U32, U32.add(U.U(l), 2), U.U(2n+l), el2) :
          {Rw.Exp.raws(e, ids, U.U(n), Con{Rw.Test.raw(Tt.Exp.id(e, ids, U.U(n)), ids, U.U(3n+l)),
            Con{De.Raw{Sx.Opc.SelectionMerge{}, [U.U(l), 0]}, Con{De.Raw{Sx.Opc.BranchConditional{}, [U.U(3n+l), U32.add(U.U(l), 1), _]},
            Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(l), 1)]}, Rw.Code.raws(a, ids, U.U(na), m, U.U(j),
              Con{De.Raw{Sx.Opc.Branch{}, [U.U(l)]}, Con{De.Raw{Sx.Opc.Label{}, [_]}, rb}})}}}}) ==
           Rw.Exp.raws(e, ids, U.U(n), rt) : List<&2, De.Raw>};
         %Equal.sym(U32, U32.add(U.U(l), 1), U.U(1n+l), el1) :
          {Rw.Exp.raws(e, ids, U.U(n), Con{Rw.Test.raw(Tt.Exp.id(e, ids, U.U(n)), ids, U.U(3n+l)),
            Con{De.Raw{Sx.Opc.SelectionMerge{}, [U.U(l), 0]}, Con{De.Raw{Sx.Opc.BranchConditional{}, [U.U(3n+l), _, U.U(2n+l)]},
            Con{De.Raw{Sx.Opc.Label{}, [_]}, ra}}}}) ==
           Rw.Exp.raws(e, ids, U.U(n), rt) : List<&2, De.Raw>};
         {==})
      +hl_pos = K.lt.le.lt(0n, n, l, hpos, K.le.add(n, Exp.size(e)))
      +hl1_pos = K.lt.succ(0n, l, hl_pos)
      +hl2_pos = K.lt.succ(0n, 1n+l, hl1_pos)
      +hl3_pos = K.lt.succ(0n, 2n+l, hl2_pos)
      +hna_pos = K.lt.succ(0n, 3n+l, hl3_pos)
      +hnb_pos = K.lt.le.lt(0n, na, nb, hna_pos, K.le.add(na, Code.size(a)))
      +hnd_pos = K.lt.le.lt(0n, nb, nd, hnb_pos, K.le.add(nb, Code.size(b)))
      Equal.trans(Maybe<&2, Va.Order>,
        Va.Order.go(Rw.Code.raws(Sh.Code.if{e, a, b, d}, ids, U.U(n), m, U.U(j), rest), Some{Va.Order{9, t}}, U.U(bound)),
        Va.Order.go(Rw.Exp.raws(e, ids, U.U(n), rt), Some{Va.Order{9, t}}, U.U(bound)),
        Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, nd, j, t3)}}, U.U(bound)),
        Equal.cong(List<&2, De.Raw>, Maybe<&2, Va.Order>, rs => Va.Order.go(rs, Some{Va.Order{9, t}}, U.U(bound)), Rw.Code.raws(Sh.Code.if{e, a, b, d}, ids, U.U(n), m, U.U(j), rest), Rw.Exp.raws(e, ids, U.U(n), rt), hrw),
        Equal.trans(Maybe<&2, Va.Order>,
          Va.Order.go(Rw.Exp.raws(e, ids, U.U(n), rt), Some{Va.Order{9, t}}, U.U(bound)),
          Va.Order.go(rt, Some{Va.Order{9, te}}, U.U(bound)),
          Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, nd, j, t3)}}, U.U(bound)),
          order.exp(e, ids, n, rt, t, bound, hpos, K.lt.weak(l, bound, hl_lt), fb, fre),
          Equal.trans(Maybe<&2, Va.Order>,
            Va.Order.go(rt, Some{Va.Order{9, te}}, U.U(bound)),
            Va.Order.go(rsm, Some{Va.Order{9, t0a}}, U.U(bound)),
            Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, nd, j, t3)}}, U.U(bound)),
            order.go.res2(Sx.Opc.INotEqual{}, 2, 3n+l, [Tt.Exp.id(e, ids, U.U(n)), Sh.Ids.const(ids, 0)], rsm, te, bound, {==}, hl3_pos, hl3_lt, fb, hl3_te),
            Equal.trans(Maybe<&2, Va.Order>,
              Va.Order.go(rsm, Some{Va.Order{9, t0a}}, U.U(bound)),
              Va.Order.go(rl1, Some{Va.Order{9, t0a}}, U.U(bound)),
              Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, nd, j, t3)}}, U.U(bound)),
              Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(rsm, Some{Va.Order{9, t0a}}, U.U(bound)), Va.Order.go(rbc, Some{Va.Order{9, t0a}}, U.U(bound)), Va.Order.go(rl1, Some{Va.Order{9, t0a}}, U.U(bound)),
                order.go.nores(Sx.Opc.SelectionMerge{}, [U.U(l), 0], rbc, t0a, U.U(bound), {==}),
                order.go.nores(Sx.Opc.BranchConditional{}, [U.U(3n+l), U.U(1n+l), U.U(2n+l)], rl1, t0a, U.U(bound), {==})),
              Equal.trans(Maybe<&2, Va.Order>,
                Va.Order.go(rl1, Some{Va.Order{9, t0a}}, U.U(bound)),
                Va.Order.go(ra, Some{Va.Order{9, t1}}, U.U(bound)),
                Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, nd, j, t3)}}, U.U(bound)),
                order.go.label(1n+l, ra, t0a, bound, hl1_pos, hl1_lt, fb, hl1_t0a),
                Equal.trans(Maybe<&2, Va.Order>,
                  Va.Order.go(ra, Some{Va.Order{9, t1}}, U.U(bound)),
                  Va.Order.go(rab, Some{Va.Order{9, ta}}, U.U(bound)),
                  Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, nd, j, t3)}}, U.U(bound)),
                  order.code(a, False{}, ids, na, m, j, rab, t1, bound, ha, nat.le.zero(na), hna_pos, hnb_le, fb, fra, Unit{}),
                  Equal.trans(Maybe<&2, Va.Order>,
                    Va.Order.go(rab, Some{Va.Order{9, ta}}, U.U(bound)),
                    Va.Order.go(rb, Some{Va.Order{9, t2}}, U.U(bound)),
                    Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, nd, j, t3)}}, U.U(bound)),
                    Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(rab, Some{Va.Order{9, ta}}, U.U(bound)), Va.Order.go(rl2, Some{Va.Order{9, ta}}, U.U(bound)), Va.Order.go(rb, Some{Va.Order{9, t2}}, U.U(bound)),
                      order.go.nores(Sx.Opc.Branch{}, [U.U(l)], rl2, ta, U.U(bound), {==}),
                      order.go.label(2n+l, rb, ta, bound, hl2_pos, hl2_lt, fb, hl2_ta)),
                    Equal.trans(Maybe<&2, Va.Order>,
                      Va.Order.go(rb, Some{Va.Order{9, t2}}, U.U(bound)),
                      Va.Order.go(rbl, Some{Va.Order{9, tb}}, U.U(bound)),
                      Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, nd, j, t3)}}, U.U(bound)),
                      order.code(b, False{}, ids, nb, m, j, rbl, t2, bound, hb, nat.le.zero(nb), hnb_pos, hnd_le, fb, frb, Unit{}),
                      Equal.trans(Maybe<&2, Va.Order>,
                        Va.Order.go(rbl, Some{Va.Order{9, tb}}, U.U(bound)),
                        Va.Order.go(rd, Some{Va.Order{9, t3}}, U.U(bound)),
                        Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, nd, j, t3)}}, U.U(bound)),
                        Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(rbl, Some{Va.Order{9, tb}}, U.U(bound)), Va.Order.go(rl0, Some{Va.Order{9, tb}}, U.U(bound)), Va.Order.go(rd, Some{Va.Order{9, t3}}, U.U(bound)),
                          order.go.nores(Sx.Opc.Branch{}, [U.U(l)], rl0, tb, U.U(bound), {==}),
                          order.go.label(l, rd, tb, bound, hl_pos, hl_lt, fb, hl0_tb)),
                        order.code(d, False{}, ids, nd, m, j, rest, t3, bound, hd, nat.le.zero(nd), hnd_pos, hle_d, fb, frd, Unit{}))))))))))
    case Sh.Code.switch{+e, +cs, +d} False{} +hsw _ +hle0 +fr0 _:
      +hcs = K.and.l(Tf.StructOk(cs, True{}), Tf.StructOk(d, False{}), hsw)
      +hd = K.and.r(Tf.StructOk(cs, True{}), Tf.StructOk(d, False{}), hsw)
      +l = Nat.add(n, Exp.size(e))
      +na = Nat.add(1n+l, Cases.len(cs))
      +nd = Nat.add(na, Code.size(cs))
      +s_cd = Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)))
      +eq_d : {Nat.add(nd, Code.size(d)) == Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(na, Code.size(cs)), Code.size(d)), Nat.add(na, Nat.add(Code.size(cs), Code.size(d))), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)),
          K.add.assoc(na, Code.size(cs), Code.size(d)),
          Equal.trans(Nat, Nat.add(Nat.add(1n+l, Cases.len(cs)), Nat.add(Code.size(cs), Code.size(d))), 1n+Nat.add(l, s_cd), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)),
            K.add.assoc(1n+l, Cases.len(cs), Nat.add(Code.size(cs), Code.size(d))),
            Equal.trans(Nat, 1n+Nat.add(l, s_cd), Nat.add(l, 1n+s_cd), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)),
              Equal.sym(Nat, Nat.add(l, 1n+s_cd), 1n+Nat.add(l, s_cd), K.add.succ(l, s_cd)), K.add.assoc(n, Exp.size(e), 1n+s_cd))))
      +hle_d : {Nat.is_le(Nat.add(nd, Code.size(d)), bound) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(nd, Code.size(d)), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)), eq_d) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hnd_le = K.le.trans(nd, Nat.add(nd, Code.size(d)), bound, K.le.add(nd, Code.size(d)), hle_d)
      +hna_le = K.le.trans(na, nd, bound, K.le.add(na, Code.size(cs)), hnd_le)
      +hl1_le = K.le.trans(1n+l, na, bound, K.le.add(1n+l, Cases.len(cs)), hna_le)
      +hl_lt = K.le.lt(l, bound, hl1_le)
      +fd = N.fits.le(32n, Nat.add(nd, Code.size(d)), bound, hle_d, fb)
      +fnd = N.fits.le(32n, nd, bound, hnd_le, fb)
      +fl = N.fits.le(32n, l, bound, K.lt.weak(l, bound, hl_lt), fb)
      +fre = free.opc.take(Exp.size(e), 1n+s_cd, t, n, fr0)
      +fr_10 = free.opc.drop(Exp.size(e), 1n+s_cd, t, n, fr0)
      +f_1 : {N.fits(32n, Nat.add(l, 1n+s_cd)) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(l, 1n+s_cd), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)), K.add.assoc(n, Exp.size(e), 1n+s_cd)) : {N.fits(32n, _) == True{} : Bool};
         N.fits.le(32n, Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)), bound, hle0, fb))
      +te = OpcTree.exp(e, n, t)
      +fr_1 = free.opc.after.exp(1n+s_cd, e, n, t, l, fl, f_1, K.le.refl(l), fr_10)
      +hl0_te = free.opc.hd(te, l, s_cd, fr_1)
      +fr_scd = free.opc.tl(te, l, s_cd, fr_1)
      +fr_lbl = free.opc.take(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)), te, 1n+l, fr_scd)
      +fr_cd = free.opc.drop(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)), te, 1n+l, fr_scd)
      +fr_cs = free.opc.take(Code.size(cs), Code.size(d), te, na, fr_cd)
      +fr_d0 = free.opc.drop(Code.size(cs), Code.size(d), te, na, fr_cd)
      +tcs = OpcTree.code(cs, na, l, te)
      +hl0_tcs : {Tr.Tree.get(Sx.Opc, tcs, U.U(l)) == None{} : Maybe<&2, Sx.Opc>} =
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tcs, U.U(l)), Tr.Tree.get(Sx.Opc, te, U.U(l)), None{},
          opc.code.below(cs, True{}, na, l, te, l, hcs, K.le.refl(na), fnd, fl, Rw.nat.lt.succ(l)), hl0_te)
      +t1 = Tr.Tree.set(Sx.Opc, tcs, U.U(l), Sx.Opc.Label{})
      +frd = free.opc.after.set.gt(Code.size(d), tcs, l, Sx.Opc.Label{}, nd, fl, fd,
        K.le.trans(1n+l, na, nd, K.le.add(1n+l, Cases.len(cs)), K.le.add(na, Code.size(cs))),
        free.opc.after.code.above(Code.size(d), cs, True{}, na, l, te, nd, hcs, K.le.refl(na), fnd, fd, K.le.refl(nd), fr_d0))
      +rd = Rw.Code.raws(d, ids, U.U(nd), m, U.U(j), rest)
      +rl0 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [U.U(l)]}, rd}
      +rcs = Rw.Code.raws(cs, ids, U.U(na), U.U(l), U.U(l), rl0)
      +rsw : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Switch{}, Con{Tt.Exp.id(e, ids, U.U(n)), Con{U.U(l), Sh.Cases.words(cs, 0, U.U(l))}}}, rcs}
      +rsm : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.SelectionMerge{}, [U.U(l), 0]}, rsw}
      +el = exp.next.size(e, n)
      +ena : {Tt.Cases.count(cs, U32.inc(U.U(l))) == U.U(na) : U32} = cases.count.len(cs, 1n+l)
      +end_e : {Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(U.U(l)))) == U.U(nd) : U32} =
        Equal.trans(U32, Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(U.U(l)))), Tt.Code.next(cs, U.U(na)), U.U(nd),
          Equal.cong(U32, U32, z => Tt.Code.next(cs, z), Tt.Cases.count(cs, U32.inc(U.U(l))), U.U(na), ena), code.next.size(cs, na))
      +hrw : {Rw.Code.raws(Sh.Code.switch{e, cs, d}, ids, U.U(n), m, U.U(j), rest) == Rw.Exp.raws(e, ids, U.U(n), rsm) : List<&2, De.Raw>} =
        (%Equal.sym(U32, Tt.Exp.next(e, U.U(n)), U.U(l), el) :
          {Rw.Exp.raws(e, ids, U.U(n), Con{De.Raw{Sx.Opc.SelectionMerge{}, [_, 0]}, Con{De.Raw{Sx.Opc.Switch{}, Con{Tt.Exp.id(e, ids, U.U(n)), Con{_, Sh.Cases.words(cs, 0, _)}}},
            Rw.Code.raws(cs, ids, Tt.Cases.count(cs, U32.inc(_)), _, _, Con{De.Raw{Sx.Opc.Label{}, [_]}, Rw.Code.raws(d, ids, Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(_))), m, U.U(j), rest)})}}) ==
           Rw.Exp.raws(e, ids, U.U(n), rsm) : List<&2, De.Raw>};
         %Equal.sym(U32, Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(U.U(l)))), U.U(nd), end_e) :
          {Rw.Exp.raws(e, ids, U.U(n), Con{De.Raw{Sx.Opc.SelectionMerge{}, [U.U(l), 0]}, Con{De.Raw{Sx.Opc.Switch{}, Con{Tt.Exp.id(e, ids, U.U(n)), Con{U.U(l), Sh.Cases.words(cs, 0, U.U(l))}}},
            Rw.Code.raws(cs, ids, Tt.Cases.count(cs, U32.inc(U.U(l))), U.U(l), U.U(l), Con{De.Raw{Sx.Opc.Label{}, [U.U(l)]}, Rw.Code.raws(d, ids, _, m, U.U(j), rest)})}}) ==
           Rw.Exp.raws(e, ids, U.U(n), rsm) : List<&2, De.Raw>};
         %Equal.sym(U32, Tt.Cases.count(cs, U32.inc(U.U(l))), U.U(na), ena) :
          {Rw.Exp.raws(e, ids, U.U(n), Con{De.Raw{Sx.Opc.SelectionMerge{}, [U.U(l), 0]}, Con{De.Raw{Sx.Opc.Switch{}, Con{Tt.Exp.id(e, ids, U.U(n)), Con{U.U(l), Sh.Cases.words(cs, 0, U.U(l))}}},
            Rw.Code.raws(cs, ids, _, U.U(l), U.U(l), rl0)}}) ==
           Rw.Exp.raws(e, ids, U.U(n), rsm) : List<&2, De.Raw>};
         {==})
      +hl_pos = K.lt.le.lt(0n, n, l, hpos, K.le.add(n, Exp.size(e)))
      +hna_pos = K.lt.le.lt(0n, 1n+l, na, K.lt.succ(0n, l, hl_pos), K.le.add(1n+l, Cases.len(cs)))
      +hnd_pos = K.lt.le.lt(0n, na, nd, hna_pos, K.le.add(na, Code.size(cs)))
      Equal.trans(Maybe<&2, Va.Order>,
        Va.Order.go(Rw.Code.raws(Sh.Code.switch{e, cs, d}, ids, U.U(n), m, U.U(j), rest), Some{Va.Order{9, t}}, U.U(bound)),
        Va.Order.go(Rw.Exp.raws(e, ids, U.U(n), rsm), Some{Va.Order{9, t}}, U.U(bound)),
        Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, nd, j, t1)}}, U.U(bound)),
        Equal.cong(List<&2, De.Raw>, Maybe<&2, Va.Order>, rs => Va.Order.go(rs, Some{Va.Order{9, t}}, U.U(bound)), Rw.Code.raws(Sh.Code.switch{e, cs, d}, ids, U.U(n), m, U.U(j), rest), Rw.Exp.raws(e, ids, U.U(n), rsm), hrw),
        Equal.trans(Maybe<&2, Va.Order>,
          Va.Order.go(Rw.Exp.raws(e, ids, U.U(n), rsm), Some{Va.Order{9, t}}, U.U(bound)),
          Va.Order.go(rsm, Some{Va.Order{9, te}}, U.U(bound)),
          Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, nd, j, t1)}}, U.U(bound)),
          order.exp(e, ids, n, rsm, t, bound, hpos, K.lt.weak(l, bound, hl_lt), fb, fre),
          Equal.trans(Maybe<&2, Va.Order>,
            Va.Order.go(rsm, Some{Va.Order{9, te}}, U.U(bound)),
            Va.Order.go(rcs, Some{Va.Order{9, te}}, U.U(bound)),
            Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, nd, j, t1)}}, U.U(bound)),
            Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(rsm, Some{Va.Order{9, te}}, U.U(bound)), Va.Order.go(rsw, Some{Va.Order{9, te}}, U.U(bound)), Va.Order.go(rcs, Some{Va.Order{9, te}}, U.U(bound)),
              order.go.nores(Sx.Opc.SelectionMerge{}, [U.U(l), 0], rsw, te, U.U(bound), {==}),
              order.go.nores(Sx.Opc.Switch{}, Con{Tt.Exp.id(e, ids, U.U(n)), Con{U.U(l), Sh.Cases.words(cs, 0, U.U(l))}}, rcs, te, U.U(bound), {==})),
            Equal.trans(Maybe<&2, Va.Order>,
              Va.Order.go(rcs, Some{Va.Order{9, te}}, U.U(bound)),
              Va.Order.go(rl0, Some{Va.Order{9, tcs}}, U.U(bound)),
              Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, nd, j, t1)}}, U.U(bound)),
              order.code(cs, True{}, ids, na, U.U(l), l, rl0, te, bound, hcs, K.le.refl(na), hna_pos, hnd_le, fb, fr_cs, fr_lbl),
              Equal.trans(Maybe<&2, Va.Order>,
                Va.Order.go(rl0, Some{Va.Order{9, tcs}}, U.U(bound)),
                Va.Order.go(rd, Some{Va.Order{9, t1}}, U.U(bound)),
                Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(d, nd, j, t1)}}, U.U(bound)),
                order.go.label(l, rd, tcs, bound, hl_pos, hl_lt, fb, hl0_tcs),
                order.code(d, False{}, ids, nd, m, j, rest, t1, bound, hd, nat.le.zero(nd), hnd_pos, hle_d, fb, frd, Unit{}))))))
    case Sh.Code.case{+a, +cs} True{} +hc +hj0 +hle0 +fr0 Tuple{hj1_f, cf_rest}:
      +ha = K.and.l(Tf.StructOk(a, False{}), Tf.StructOk(cs, True{}), hc)
      +hcs = K.and.r(Tf.StructOk(a, False{}), Tf.StructOk(cs, True{}), hc)
      +na = Nat.add(n, Code.size(a))
      +hle_cs : {Nat.is_le(Nat.add(na, Code.size(cs)), bound) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(na, Code.size(cs)), Nat.add(n, Nat.add(Code.size(a), Code.size(cs))), K.add.assoc(n, Code.size(a), Code.size(cs))) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hna_le = K.le.trans(na, Nat.add(na, Code.size(cs)), bound, K.le.add(na, Code.size(cs)), hle_cs)
      +hn_le = K.le.trans(n, na, bound, K.le.add(n, Code.size(a)), hna_le)
      +hj1 : {Nat.is_le(Nat.add(2n+j, Cases.len(cs)), n) == True{} : Bool} = (%K.add.succ(1n+j, Cases.len(cs)) : {Nat.is_le(_, n) == True{} : Bool}; hj0)
      +hj2_le_n = K.le.trans(2n+j, Nat.add(2n+j, Cases.len(cs)), n, K.le.add(2n+j, Cases.len(cs)), hj1)
      +hj1_lt = K.lt.le.lt(1n+j, n, bound, K.le.lt(1n+j, n, hj2_le_n), hn_le)
      +fj1 = N.fits.le(32n, 1n+j, bound, K.lt.weak(1n+j, bound, hj1_lt), fb)
      +f_lbl = N.fits.le(32n, Nat.add(2n+j, Cases.len(cs)), bound, K.le.trans(Nat.add(2n+j, Cases.len(cs)), n, bound, hj1, hn_le), fb)
      +fna = N.fits.le(32n, na, bound, hna_le, fb)
      +f_all = N.fits.le(32n, Nat.add(n, Code.size(Sh.Code.case{a, cs})), bound, hle0, fb)
      +f_cs = N.fits.le(32n, Nat.add(na, Code.size(cs)), bound, hle_cs, fb)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(1n+j), Sx.Opc.Label{})
      +fr1 = free.opc.after.set.gt(Code.size(Sh.Code.case{a, cs}), t, 1n+j, Sx.Opc.Label{}, n, fj1, f_all, hj2_le_n, fr0)
      +fra = free.opc.take(Code.size(a), Code.size(cs), t1, n, fr1)
      +fr_cs0 = free.opc.drop(Code.size(a), Code.size(cs), t1, n, fr1)
      +ta = OpcTree.code(a, n, j, t1)
      +fr_cs = free.opc.after.code.above(Code.size(cs), a, False{}, n, j, t1, na, ha, nat.le.zero(n), fna, f_cs, K.le.refl(na), fr_cs0)
      +cf1 = free.opc.after.set.gt(Cases.len(cs), t, 1n+j, Sx.Opc.Label{}, 2n+j, fj1, f_lbl, K.le.refl(2n+j), cf_rest)
      +cf_cs = free.opc.after.code.below(Cases.len(cs), a, False{}, n, j, t1, 2n+j, ha, nat.le.zero(n), fna, f_lbl, hj1, cf1)
      +rcs = Rw.Code.raws(cs, ids, U.U(na), m, U.U(1n+j), rest)
      +rbr : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [m]}, rcs}
      +ra = Rw.Code.raws(a, ids, U.U(n), m, U.U(j), rbr)
      +hrw : {Rw.Code.raws(Sh.Code.case{a, cs}, ids, U.U(n), m, U.U(j), rest) == Con{De.Raw{Sx.Opc.Label{}, [U.U(1n+j)]}, ra} : List<&2, De.Raw>} =
        Equal.cong(U32, List<&2, De.Raw>, z => Con{De.Raw{Sx.Opc.Label{}, [U.U(1n+j)]}, Rw.Code.raws(a, ids, U.U(n), m, U.U(j), Con{De.Raw{Sx.Opc.Branch{}, [m]}, Rw.Code.raws(cs, ids, z, m, U.U(1n+j), rest)})},
          Tt.Code.next(a, U.U(n)), U.U(na), code.next.size(a, n))
      Equal.trans(Maybe<&2, Va.Order>,
        Va.Order.go(Rw.Code.raws(Sh.Code.case{a, cs}, ids, U.U(n), m, U.U(j), rest), Some{Va.Order{9, t}}, U.U(bound)),
        Va.Order.go(Con{De.Raw{Sx.Opc.Label{}, [U.U(1n+j)]}, ra}, Some{Va.Order{9, t}}, U.U(bound)),
        Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(cs, na, 1n+j, ta)}}, U.U(bound)),
        Equal.cong(List<&2, De.Raw>, Maybe<&2, Va.Order>, rs => Va.Order.go(rs, Some{Va.Order{9, t}}, U.U(bound)), Rw.Code.raws(Sh.Code.case{a, cs}, ids, U.U(n), m, U.U(j), rest), Con{De.Raw{Sx.Opc.Label{}, [U.U(1n+j)]}, ra}, hrw),
        Equal.trans(Maybe<&2, Va.Order>,
          Va.Order.go(Con{De.Raw{Sx.Opc.Label{}, [U.U(1n+j)]}, ra}, Some{Va.Order{9, t}}, U.U(bound)),
          Va.Order.go(ra, Some{Va.Order{9, t1}}, U.U(bound)),
          Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(cs, na, 1n+j, ta)}}, U.U(bound)),
          order.go.label(1n+j, ra, t, bound, {==}, hj1_lt, fb, hj1_f),
          Equal.trans(Maybe<&2, Va.Order>,
            Va.Order.go(ra, Some{Va.Order{9, t1}}, U.U(bound)),
            Va.Order.go(rbr, Some{Va.Order{9, ta}}, U.U(bound)),
            Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(cs, na, 1n+j, ta)}}, U.U(bound)),
            order.code(a, False{}, ids, n, m, j, rbr, t1, bound, ha, nat.le.zero(n), hpos, hna_le, fb, fra, Unit{}),
            Equal.trans(Maybe<&2, Va.Order>,
              Va.Order.go(rbr, Some{Va.Order{9, ta}}, U.U(bound)),
              Va.Order.go(rcs, Some{Va.Order{9, ta}}, U.U(bound)),
              Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(cs, na, 1n+j, ta)}}, U.U(bound)),
              order.go.nores(Sx.Opc.Branch{}, [m], rcs, ta, U.U(bound), {==}),
              order.code(cs, True{}, ids, na, m, 1n+j, rest, ta, bound, hcs, K.le.trans(Nat.add(2n+j, Cases.len(cs)), n, na, hj1, K.le.add(n, Code.size(a))),
                K.lt.le.lt(0n, n, na, hpos, K.le.add(n, Code.size(a))), hle_cs, fb, fr_cs, cf_cs)))))
    case Sh.Code.set{v, e, d} True{} h _ _ _ _:
      K.ft({Va.Order.go(Rw.Code.raws(Sh.Code.set{v, e, d}, ids, U.U(n), m, U.U(j), rest), Some{Va.Order{9, t}}, U.U(bound)) == Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(Sh.Code.set{v, e, d}, n, j, t)}}, U.U(bound)) : Maybe<&2, Va.Order>}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Code.put{b, i, e, d} True{} h _ _ _ _:
      K.ft({Va.Order.go(Rw.Code.raws(Sh.Code.put{b, i, e, d}, ids, U.U(n), m, U.U(j), rest), Some{Va.Order{9, t}}, U.U(bound)) == Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(Sh.Code.put{b, i, e, d}, n, j, t)}}, U.U(bound)) : Maybe<&2, Va.Order>}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Code.if{e, a, b, d} True{} h _ _ _ _:
      K.ft({Va.Order.go(Rw.Code.raws(Sh.Code.if{e, a, b, d}, ids, U.U(n), m, U.U(j), rest), Some{Va.Order{9, t}}, U.U(bound)) == Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(Sh.Code.if{e, a, b, d}, n, j, t)}}, U.U(bound)) : Maybe<&2, Va.Order>}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Code.switch{e, cs, d} True{} h _ _ _ _:
      K.ft({Va.Order.go(Rw.Code.raws(Sh.Code.switch{e, cs, d}, ids, U.U(n), m, U.U(j), rest), Some{Va.Order{9, t}}, U.U(bound)) == Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(Sh.Code.switch{e, cs, d}, n, j, t)}}, U.U(bound)) : Maybe<&2, Va.Order>}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Code.case{a, cs} False{} h _ _ _ _:
      K.ft({Va.Order.go(Rw.Code.raws(Sh.Code.case{a, cs}, ids, U.U(n), m, U.U(j), rest), Some{Va.Order{9, t}}, U.U(bound)) == Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(Sh.Code.case{a, cs}, n, j, t)}}, U.U(bound)) : Maybe<&2, Va.Order>}, Equal.sym(Bool, False{}, True{}, h))

def order.loop(+h: Nat, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +rest: List<&2, De.Raw>, +t0: Tr.Tree<Sx.Opc>, +bound: Nat,
  +sb: {Tf.StructOk(b, False{}) == True{} : Bool}, +sc: {Tf.StructOk(c, False{}) == True{} : Bool},
  +hpos: {Nat.is_lt(0n, h) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(h, 5n+Nat.add(Exp.size(t), Nat.add(Code.size(b), Code.size(c)))), bound) == True{} : Bool},
  +fb: {N.fits(32n, bound) == True{} : Bool},
  +fr0: FreeOpc(t0, h, 5n+Nat.add(Exp.size(t), Nat.add(Code.size(b), Code.size(c))))) ->
  {Va.Order.go(Rw.Loop.raws(U.U(h), t, b, c, ids, rest), Some{Va.Order{9, t0}}, U.U(bound)) ==
   Va.Order.go(rest, Some{Va.Order{9, OpcTree.loop(h, t, b, c, t0)}}, U.U(bound)) : Maybe<&2, Va.Order>}:
  +nt : Nat = 4n+h
  +y = Nat.add(nt, Exp.size(t))
  +nb : Nat = 1n+y
  +nc = Nat.add(nb, Code.size(b))
  +s_bc = Nat.add(Code.size(b), Code.size(c))
  +s_tbc = Nat.add(Exp.size(t), s_bc)
  +eq_end : {Nat.add(nc, Code.size(c)) == Nat.add(h, 5n+s_tbc) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(nb, Code.size(b)), Code.size(c)), Nat.add(nb, s_bc), Nat.add(h, 5n+s_tbc),
      K.add.assoc(nb, Code.size(b), Code.size(c)),
      Equal.trans(Nat, 1n+Nat.add(Nat.add(4n+h, Exp.size(t)), s_bc), 5n+Nat.add(h, s_tbc), Nat.add(h, 5n+s_tbc),
        Equal.cong(Nat, Nat, k => 1n+k, Nat.add(Nat.add(4n+h, Exp.size(t)), s_bc), 4n+Nat.add(h, s_tbc), K.add.assoc(4n+h, Exp.size(t), s_bc)),
        Equal.sym(Nat, Nat.add(h, 5n+s_tbc), 5n+Nat.add(h, s_tbc),
          Equal.trans(Nat, Nat.add(h, 5n+s_tbc), 1n+Nat.add(h, 4n+s_tbc), 5n+Nat.add(h, s_tbc), K.add.succ(h, 4n+s_tbc),
            Equal.cong(Nat, Nat, k => 1n+k, Nat.add(h, 4n+s_tbc), 4n+Nat.add(h, s_tbc), nat.add4.l(h, s_tbc))))))
  +hle_c : {Nat.is_le(Nat.add(nc, Code.size(c)), bound) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(nc, Code.size(c)), Nat.add(h, 5n+s_tbc), eq_end) : {Nat.is_le(_, bound) == True{} : Bool}; hle)
  +hnc_le = K.le.trans(nc, Nat.add(nc, Code.size(c)), bound, K.le.add(nc, Code.size(c)), hle_c)
  +hnb_le = K.le.trans(nb, nc, bound, K.le.add(nb, Code.size(b)), hnc_le)
  +hy_lt = K.le.lt(y, bound, hnb_le)
  +hnt_le = K.le.trans(nt, y, bound, K.le.add(nt, Exp.size(t)), K.lt.weak(y, bound, hy_lt))
  +hh3_lt = K.le.lt(3n+h, bound, hnt_le)
  +hh2_lt = K.lt.pred(2n+h, bound, hh3_lt)
  +hh1_lt = K.lt.pred(1n+h, bound, hh2_lt)
  +hh_lt = K.lt.pred(h, bound, hh1_lt)
  +fc = N.fits.le(32n, Nat.add(nc, Code.size(c)), bound, hle_c, fb)
  +fnc = N.fits.le(32n, nc, bound, hnc_le, fb)
  +fnb = N.fits.le(32n, nb, bound, hnb_le, fb)
  +fy = N.fits.le(32n, y, bound, K.lt.weak(y, bound, hy_lt), fb)
  +fh3 = N.fits.le(32n, 3n+h, bound, K.lt.weak(3n+h, bound, hh3_lt), fb)
  +fh2 = N.fits.le(32n, 2n+h, bound, K.lt.weak(2n+h, bound, hh2_lt), fb)
  +fh1 = N.fits.le(32n, 1n+h, bound, K.lt.weak(1n+h, bound, hh1_lt), fb)
  +fh0 = N.fits.le(32n, h, bound, K.lt.weak(h, bound, hh_lt), fb)
  +hh0_f = free.opc.hd(t0, h, 4n+s_tbc, fr0)
  +fr1 = free.opc.tl(t0, h, 4n+s_tbc, fr0)
  +hh1_0 = free.opc.hd(t0, 1n+h, 3n+s_tbc, fr1)
  +fr2 = free.opc.tl(t0, 1n+h, 3n+s_tbc, fr1)
  +hh2_0 = free.opc.hd(t0, 2n+h, 2n+s_tbc, fr2)
  +fr3 = free.opc.tl(t0, 2n+h, 2n+s_tbc, fr2)
  +hh3_0 = free.opc.hd(t0, 3n+h, 1n+s_tbc, fr3)
  +fr_tb0 = free.opc.tl(t0, 3n+h, 1n+s_tbc, fr3)
  +t1 = Tr.Tree.set(Sx.Opc, t0, U.U(h), Sx.Opc.Label{})
  +f_1tbc : {N.fits(32n, Nat.add(nt, 1n+s_tbc)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(nt, 1n+s_tbc), 5n+Nat.add(h, s_tbc),
       Equal.trans(Nat, Nat.add(4n+h, 1n+s_tbc), 1n+Nat.add(4n+h, s_tbc), 5n+Nat.add(h, s_tbc), K.add.succ(4n+h, s_tbc), {==})) : {N.fits(32n, _) == True{} : Bool};
     (%Equal.trans(Nat, Nat.add(nc, Code.size(c)), Nat.add(h, 5n+s_tbc), 5n+Nat.add(h, s_tbc), eq_end,
        Equal.trans(Nat, Nat.add(h, 5n+s_tbc), 1n+Nat.add(h, 4n+s_tbc), 5n+Nat.add(h, s_tbc), K.add.succ(h, 4n+s_tbc),
          Equal.cong(Nat, Nat, k => 1n+k, Nat.add(h, 4n+s_tbc), 4n+Nat.add(h, s_tbc), nat.add4.l(h, s_tbc)))) : {N.fits(32n, _) == True{} : Bool}; fc))
  +fr_tb1 : FreeOpc(t1, nt, Nat.add(Exp.size(t), 1n+s_bc)) =
    (%Equal.sym(Nat, Nat.add(Exp.size(t), 1n+s_bc), 1n+s_tbc, K.add.succ(Exp.size(t), s_bc)) : FreeOpc(t1, nt, _);
     free.opc.after.set.gt(1n+s_tbc, t0, h, Sx.Opc.Label{}, nt, fh0, f_1tbc, K.le.succ(1n+h, 3n+h, K.le.succ(1n+h, 2n+h, K.le.succ(1n+h, 1n+h, K.le.refl(1n+h)))), fr_tb0))
  +frt = free.opc.take(Exp.size(t), 1n+s_bc, t1, nt, fr_tb1)
  +fr_ybc0 = free.opc.drop(Exp.size(t), 1n+s_bc, t1, nt, fr_tb1)
  +te = OpcTree.exp(t, nt, t1)
  +f_ybc : {N.fits(32n, Nat.add(y, 1n+s_bc)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(y, 1n+s_bc), 1n+Nat.add(y, s_bc), K.add.succ(y, s_bc)) : {N.fits(32n, _) == True{} : Bool};
     (%K.add.assoc(nb, Code.size(b), Code.size(c)) : {N.fits(32n, _) == True{} : Bool}; fc))
  +fr_ybc = free.opc.after.exp(1n+s_bc, t, nt, t1, y, fy, f_ybc, K.le.refl(y), fr_ybc0)
  +hy_f = free.opc.hd(te, y, s_bc, fr_ybc)
  +fr_bc0 = free.opc.tl(te, y, s_bc, fr_ybc)
  +t2 = Tr.Tree.set(Sx.Opc, te, U.U(y), Sx.Opc.INotEqual{})
  +hh1_t2 : {Tr.Tree.get(Sx.Opc, t2, U.U(1n+h)) == None{} : Maybe<&2, Sx.Opc>} =
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t2, U.U(1n+h)), Tr.Tree.get(Sx.Opc, te, U.U(1n+h)), None{},
      opc.set.lt(te, y, Sx.Opc.INotEqual{}, 1n+h, fy, fh1, K.lt.le.lt(1n+h, nt, y, K.lt.succ(1n+h, 3n+h, K.lt.succ(1n+h, 2n+h, Rw.nat.lt.succ(1n+h))), K.le.add(nt, Exp.size(t)))),
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, te, U.U(1n+h)), Tr.Tree.get(Sx.Opc, t1, U.U(1n+h)), None{},
        opc.exp.below(t, nt, t1, 1n+h, fy, fh1, K.lt.succ(1n+h, 3n+h, K.lt.succ(1n+h, 2n+h, Rw.nat.lt.succ(1n+h)))),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t1, U.U(1n+h)), Tr.Tree.get(Sx.Opc, t0, U.U(1n+h)), None{},
          opc.set.gt(t0, h, Sx.Opc.Label{}, 1n+h, fh0, fh1, K.le.refl(1n+h)), hh1_0)))
  +t3 = Tr.Tree.set(Sx.Opc, t2, U.U(1n+h), Sx.Opc.Label{})
  +f_bc : {N.fits(32n, Nat.add(nb, s_bc)) == True{} : Bool} = (%K.add.succ(y, s_bc) : {N.fits(32n, _) == True{} : Bool}; f_ybc)
  +fr_bc1 = free.opc.after.set.gt(s_bc, t2, 1n+h, Sx.Opc.Label{}, nb, fh1, f_bc,
    K.le.trans(2n+h, nt, nb, K.le.succ(2n+h, 3n+h, K.le.succ(2n+h, 2n+h, K.le.refl(2n+h))), K.le.succ(nt, y, K.le.add(nt, Exp.size(t)))),
    free.opc.after.set.gt(s_bc, te, y, Sx.Opc.INotEqual{}, nb, fy, f_bc, K.le.refl(nb), fr_bc0))
  +frb = free.opc.take(Code.size(b), Code.size(c), t3, nb, fr_bc1)
  +fr_c0 = free.opc.drop(Code.size(b), Code.size(c), t3, nb, fr_bc1)
  +tb = OpcTree.code(b, nb, 0n, t3)
  +hh2_t3 : {Tr.Tree.get(Sx.Opc, t3, U.U(2n+h)) == None{} : Maybe<&2, Sx.Opc>} =
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t3, U.U(2n+h)), Tr.Tree.get(Sx.Opc, t2, U.U(2n+h)), None{},
      opc.set.gt(t2, 1n+h, Sx.Opc.Label{}, 2n+h, fh1, fh2, K.le.refl(2n+h)),
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t2, U.U(2n+h)), Tr.Tree.get(Sx.Opc, te, U.U(2n+h)), None{},
        opc.set.lt(te, y, Sx.Opc.INotEqual{}, 2n+h, fy, fh2, K.lt.le.lt(2n+h, nt, y, K.lt.succ(2n+h, 3n+h, Rw.nat.lt.succ(2n+h)), K.le.add(nt, Exp.size(t)))),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, te, U.U(2n+h)), Tr.Tree.get(Sx.Opc, t1, U.U(2n+h)), None{},
          opc.exp.below(t, nt, t1, 2n+h, fy, fh2, K.lt.succ(2n+h, 3n+h, Rw.nat.lt.succ(2n+h))),
          Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t1, U.U(2n+h)), Tr.Tree.get(Sx.Opc, t0, U.U(2n+h)), None{},
            opc.set.gt(t0, h, Sx.Opc.Label{}, 2n+h, fh0, fh2, K.le.succ(1n+h, 1n+h, K.le.refl(1n+h))), hh2_0))))
  +hh2_tb : {Tr.Tree.get(Sx.Opc, tb, U.U(2n+h)) == None{} : Maybe<&2, Sx.Opc>} =
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tb, U.U(2n+h)), Tr.Tree.get(Sx.Opc, t3, U.U(2n+h)), None{},
      opc.code.below(b, False{}, nb, 0n, t3, 2n+h, sb, nat.le.zero(nb), fnc, fh2,
        K.lt.le.lt(2n+h, nt, nb, K.lt.succ(2n+h, 3n+h, Rw.nat.lt.succ(2n+h)), K.le.succ(nt, y, K.le.add(nt, Exp.size(t))))), hh2_t3)
  +t4 = Tr.Tree.set(Sx.Opc, tb, U.U(2n+h), Sx.Opc.Label{})
  +hh3_t3 : {Tr.Tree.get(Sx.Opc, t3, U.U(3n+h)) == None{} : Maybe<&2, Sx.Opc>} =
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t3, U.U(3n+h)), Tr.Tree.get(Sx.Opc, t2, U.U(3n+h)), None{},
      opc.set.gt(t2, 1n+h, Sx.Opc.Label{}, 3n+h, fh1, fh3, K.le.succ(2n+h, 2n+h, K.le.refl(2n+h))),
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t2, U.U(3n+h)), Tr.Tree.get(Sx.Opc, te, U.U(3n+h)), None{},
        opc.set.lt(te, y, Sx.Opc.INotEqual{}, 3n+h, fy, fh3, K.lt.le.lt(3n+h, nt, y, Rw.nat.lt.succ(3n+h), K.le.add(nt, Exp.size(t)))),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, te, U.U(3n+h)), Tr.Tree.get(Sx.Opc, t1, U.U(3n+h)), None{},
          opc.exp.below(t, nt, t1, 3n+h, fy, fh3, Rw.nat.lt.succ(3n+h)),
          Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t1, U.U(3n+h)), Tr.Tree.get(Sx.Opc, t0, U.U(3n+h)), None{},
            opc.set.gt(t0, h, Sx.Opc.Label{}, 3n+h, fh0, fh3, K.le.succ(1n+h, 2n+h, K.le.succ(1n+h, 1n+h, K.le.refl(1n+h)))), hh3_0))))
  +hh3_t4 : {Tr.Tree.get(Sx.Opc, t4, U.U(3n+h)) == None{} : Maybe<&2, Sx.Opc>} =
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t4, U.U(3n+h)), Tr.Tree.get(Sx.Opc, tb, U.U(3n+h)), None{},
      opc.set.gt(tb, 2n+h, Sx.Opc.Label{}, 3n+h, fh2, fh3, K.le.refl(3n+h)),
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tb, U.U(3n+h)), Tr.Tree.get(Sx.Opc, t3, U.U(3n+h)), None{},
        opc.code.below(b, False{}, nb, 0n, t3, 3n+h, sb, nat.le.zero(nb), fnc, fh3,
          K.lt.le.lt(3n+h, nt, nb, Rw.nat.lt.succ(3n+h), K.le.succ(nt, y, K.le.add(nt, Exp.size(t))))), hh3_t3))
  +t5 = Tr.Tree.set(Sx.Opc, t4, U.U(3n+h), Sx.Opc.Label{})
  +frc = free.opc.after.set.gt(Code.size(c), t4, 3n+h, Sx.Opc.Label{}, nc, fh3, fc,
    K.le.trans(nt, nb, nc, K.le.succ(nt, y, K.le.add(nt, Exp.size(t))), K.le.add(nb, Code.size(b))),
    free.opc.after.set.gt(Code.size(c), tb, 2n+h, Sx.Opc.Label{}, nc, fh2, fc,
      K.le.trans(3n+h, nb, nc, K.le.trans(3n+h, nt, nb, K.le.succ(3n+h, 3n+h, K.le.refl(3n+h)), K.le.succ(nt, y, K.le.add(nt, Exp.size(t)))), K.le.add(nb, Code.size(b))),
      free.opc.after.code.above(Code.size(c), b, False{}, nb, 0n, t3, nc, sb, nat.le.zero(nb), fnc, fc, K.le.refl(nc), fr_c0)))
  +r_end : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Return{}, Nil{}}, Con{De.Raw{Sx.Opc.FunctionEnd{}, Nil{}}, rest}}
  +rc = Rw.Code.raws(c, ids, U.U(nc), 0, 0, r_end)
  +rl3 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [U.U(3n+h)]}, rc}
  +rbh : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, rl3}
  +rl2 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [U.U(2n+h)]}, rbh}
  +rb2 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [U.U(2n+h)]}, rl2}
  +rb = Rw.Code.raws(b, ids, U.U(nb), 0, 0, rb2)
  +rl1 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [U.U(1n+h)]}, rb}
  +rbc : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.BranchConditional{}, [U.U(y), U.U(1n+h), U.U(3n+h)]}, rl1}
  +rlm : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.LoopMerge{}, [U.U(3n+h), U.U(2n+h), 0]}, rbc}
  +rt0 : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(t, ids, U.U(nt)), ids, U.U(y)), rlm}
  +re = Rw.Exp.raws(t, ids, U.U(nt), rt0)
  +rl0 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [U.U(h)]}, re}
  +eh1 = u32.add1(h)
  +eh2 = u32.add2(h)
  +eh3 = u32.add3(h)
  +eh4 = u32.add4(h)
  +ey : {Tt.Exp.next(t, U32.add(U.U(h), 4)) == U.U(y) : U32} =
    Equal.trans(U32, Tt.Exp.next(t, U32.add(U.U(h), 4)), Tt.Exp.next(t, U.U(nt)), U.U(y),
      Equal.cong(U32, U32, z => Tt.Exp.next(t, z), U32.add(U.U(h), 4), U.U(nt), eh4), exp.next.size(t, nt))
  +enc : {Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4)))) == U.U(nc) : U32} =
    Equal.trans(U32, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4)))), Tt.Code.next(b, U.U(nb)), U.U(nc),
      Equal.cong(U32, U32, z => Tt.Code.next(b, U32.inc(z)), Tt.Exp.next(t, U32.add(U.U(h), 4)), U.U(y), ey), code.next.size(b, nb))
  +hrw : {Rw.Loop.raws(U.U(h), t, b, c, ids, rest) == Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, rl0} : List<&2, De.Raw>} =
    (%Equal.sym(U32, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4)))), U.U(nc), enc) :
      {Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, Con{De.Raw{Sx.Opc.Label{}, [U.U(h)]}, Rw.Exp.raws(t, ids, U32.add(U.U(h), 4),
        Con{Rw.Test.raw(Tt.Exp.id(t, ids, U32.add(U.U(h), 4)), ids, Tt.Exp.next(t, U32.add(U.U(h), 4))),
        Con{De.Raw{Sx.Opc.LoopMerge{}, [U32.add(U.U(h), 3), U32.add(U.U(h), 2), 0]},
        Con{De.Raw{Sx.Opc.BranchConditional{}, [Tt.Exp.next(t, U32.add(U.U(h), 4)), U32.add(U.U(h), 1), U32.add(U.U(h), 3)]},
        Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(h), 1)]}, Rw.Code.raws(b, ids, U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4))), 0, 0,
          Con{De.Raw{Sx.Opc.Branch{}, [U32.add(U.U(h), 2)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(h), 2)]},
          Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(h), 3)]}, Rw.Code.raws(c, ids, _, 0, 0, r_end)}}}})}}}})}} ==
       Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, rl0} : List<&2, De.Raw>};
     %Equal.sym(U32, Tt.Exp.next(t, U32.add(U.U(h), 4)), U.U(y), ey) :
      {Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, Con{De.Raw{Sx.Opc.Label{}, [U.U(h)]}, Rw.Exp.raws(t, ids, U32.add(U.U(h), 4),
        Con{Rw.Test.raw(Tt.Exp.id(t, ids, U32.add(U.U(h), 4)), ids, _),
        Con{De.Raw{Sx.Opc.LoopMerge{}, [U32.add(U.U(h), 3), U32.add(U.U(h), 2), 0]},
        Con{De.Raw{Sx.Opc.BranchConditional{}, [_, U32.add(U.U(h), 1), U32.add(U.U(h), 3)]},
        Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(h), 1)]}, Rw.Code.raws(b, ids, U32.inc(_), 0, 0,
          Con{De.Raw{Sx.Opc.Branch{}, [U32.add(U.U(h), 2)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(h), 2)]},
          Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(h), 3)]}, rc}}}})}}}})}} ==
       Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, rl0} : List<&2, De.Raw>};
     %Equal.sym(U32, U32.add(U.U(h), 4), U.U(nt), eh4) :
      {Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, Con{De.Raw{Sx.Opc.Label{}, [U.U(h)]}, Rw.Exp.raws(t, ids, _,
        Con{Rw.Test.raw(Tt.Exp.id(t, ids, _), ids, U.U(y)),
        Con{De.Raw{Sx.Opc.LoopMerge{}, [U32.add(U.U(h), 3), U32.add(U.U(h), 2), 0]},
        Con{De.Raw{Sx.Opc.BranchConditional{}, [U.U(y), U32.add(U.U(h), 1), U32.add(U.U(h), 3)]},
        Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(h), 1)]}, Rw.Code.raws(b, ids, U.U(nb), 0, 0,
          Con{De.Raw{Sx.Opc.Branch{}, [U32.add(U.U(h), 2)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(h), 2)]},
          Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(h), 3)]}, rc}}}})}}}})}} ==
       Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, rl0} : List<&2, De.Raw>};
     %Equal.sym(U32, U32.add(U.U(h), 3), U.U(3n+h), eh3) :
      {Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, Con{De.Raw{Sx.Opc.Label{}, [U.U(h)]}, Rw.Exp.raws(t, ids, U.U(nt),
        Con{Rw.Test.raw(Tt.Exp.id(t, ids, U.U(nt)), ids, U.U(y)),
        Con{De.Raw{Sx.Opc.LoopMerge{}, [_, U32.add(U.U(h), 2), 0]},
        Con{De.Raw{Sx.Opc.BranchConditional{}, [U.U(y), U32.add(U.U(h), 1), _]},
        Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(h), 1)]}, Rw.Code.raws(b, ids, U.U(nb), 0, 0,
          Con{De.Raw{Sx.Opc.Branch{}, [U32.add(U.U(h), 2)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(h), 2)]},
          Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, Con{De.Raw{Sx.Opc.Label{}, [_]}, rc}}}})}}}})}} ==
       Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, rl0} : List<&2, De.Raw>};
     %Equal.sym(U32, U32.add(U.U(h), 2), U.U(2n+h), eh2) :
      {Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, Con{De.Raw{Sx.Opc.Label{}, [U.U(h)]}, Rw.Exp.raws(t, ids, U.U(nt),
        Con{Rw.Test.raw(Tt.Exp.id(t, ids, U.U(nt)), ids, U.U(y)),
        Con{De.Raw{Sx.Opc.LoopMerge{}, [U.U(3n+h), _, 0]},
        Con{De.Raw{Sx.Opc.BranchConditional{}, [U.U(y), U32.add(U.U(h), 1), U.U(3n+h)]},
        Con{De.Raw{Sx.Opc.Label{}, [U32.add(U.U(h), 1)]}, Rw.Code.raws(b, ids, U.U(nb), 0, 0,
          Con{De.Raw{Sx.Opc.Branch{}, [_]}, Con{De.Raw{Sx.Opc.Label{}, [_]}, rbh}})}}}})}} ==
       Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, rl0} : List<&2, De.Raw>};
     %Equal.sym(U32, U32.add(U.U(h), 1), U.U(1n+h), eh1) :
      {Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, Con{De.Raw{Sx.Opc.Label{}, [U.U(h)]}, Rw.Exp.raws(t, ids, U.U(nt),
        Con{Rw.Test.raw(Tt.Exp.id(t, ids, U.U(nt)), ids, U.U(y)),
        Con{De.Raw{Sx.Opc.LoopMerge{}, [U.U(3n+h), U.U(2n+h), 0]},
        Con{De.Raw{Sx.Opc.BranchConditional{}, [U.U(y), _, U.U(3n+h)]},
        Con{De.Raw{Sx.Opc.Label{}, [_]}, rb}}}})}} ==
       Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, rl0} : List<&2, De.Raw>};
     {==})
  +hh1_pos = K.lt.succ(0n, h, hpos)
  +hh2_pos = K.lt.succ(0n, 1n+h, hh1_pos)
  +hh3_pos = K.lt.succ(0n, 2n+h, hh2_pos)
  +hnt_pos = K.lt.succ(0n, 3n+h, hh3_pos)
  +hy_pos = K.lt.le.lt(0n, nt, y, hnt_pos, K.le.add(nt, Exp.size(t)))
  +hnb_pos = K.lt.succ(0n, y, hy_pos)
  +hnc_pos = K.lt.le.lt(0n, nb, nc, hnb_pos, K.le.add(nb, Code.size(b)))
  +tc_end = OpcTree.code(c, nc, 0n, t5)
  Equal.trans(Maybe<&2, Va.Order>,
    Va.Order.go(Rw.Loop.raws(U.U(h), t, b, c, ids, rest), Some{Va.Order{9, t0}}, U.U(bound)),
    Va.Order.go(Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, rl0}, Some{Va.Order{9, t0}}, U.U(bound)),
    Va.Order.go(rest, Some{Va.Order{9, tc_end}}, U.U(bound)),
    Equal.cong(List<&2, De.Raw>, Maybe<&2, Va.Order>, rs => Va.Order.go(rs, Some{Va.Order{9, t0}}, U.U(bound)), Rw.Loop.raws(U.U(h), t, b, c, ids, rest), Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, rl0}, hrw),
    Equal.trans(Maybe<&2, Va.Order>,
      Va.Order.go(Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, rl0}, Some{Va.Order{9, t0}}, U.U(bound)),
      Va.Order.go(re, Some{Va.Order{9, t1}}, U.U(bound)),
      Va.Order.go(rest, Some{Va.Order{9, tc_end}}, U.U(bound)),
      Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, rl0}, Some{Va.Order{9, t0}}, U.U(bound)), Va.Order.go(rl0, Some{Va.Order{9, t0}}, U.U(bound)), Va.Order.go(re, Some{Va.Order{9, t1}}, U.U(bound)),
        order.go.nores(Sx.Opc.Branch{}, [U.U(h)], rl0, t0, U.U(bound), {==}),
        order.go.label(h, re, t0, bound, hpos, hh_lt, fb, hh0_f)),
      Equal.trans(Maybe<&2, Va.Order>,
        Va.Order.go(re, Some{Va.Order{9, t1}}, U.U(bound)),
        Va.Order.go(rt0, Some{Va.Order{9, te}}, U.U(bound)),
        Va.Order.go(rest, Some{Va.Order{9, tc_end}}, U.U(bound)),
        order.exp(t, ids, nt, rt0, t1, bound, hnt_pos, K.lt.weak(y, bound, hy_lt), fb, frt),
        Equal.trans(Maybe<&2, Va.Order>,
          Va.Order.go(rt0, Some{Va.Order{9, te}}, U.U(bound)),
          Va.Order.go(rlm, Some{Va.Order{9, t2}}, U.U(bound)),
          Va.Order.go(rest, Some{Va.Order{9, tc_end}}, U.U(bound)),
          order.go.res2(Sx.Opc.INotEqual{}, 2, y, [Tt.Exp.id(t, ids, U.U(nt)), Sh.Ids.const(ids, 0)], rlm, te, bound, {==}, hy_pos, hy_lt, fb, hy_f),
          Equal.trans(Maybe<&2, Va.Order>,
            Va.Order.go(rlm, Some{Va.Order{9, t2}}, U.U(bound)),
            Va.Order.go(rb, Some{Va.Order{9, t3}}, U.U(bound)),
            Va.Order.go(rest, Some{Va.Order{9, tc_end}}, U.U(bound)),
            Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(rlm, Some{Va.Order{9, t2}}, U.U(bound)), Va.Order.go(rl1, Some{Va.Order{9, t2}}, U.U(bound)), Va.Order.go(rb, Some{Va.Order{9, t3}}, U.U(bound)),
              Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(rlm, Some{Va.Order{9, t2}}, U.U(bound)), Va.Order.go(rbc, Some{Va.Order{9, t2}}, U.U(bound)), Va.Order.go(rl1, Some{Va.Order{9, t2}}, U.U(bound)),
                order.go.nores(Sx.Opc.LoopMerge{}, [U.U(3n+h), U.U(2n+h), 0], rbc, t2, U.U(bound), {==}),
                order.go.nores(Sx.Opc.BranchConditional{}, [U.U(y), U.U(1n+h), U.U(3n+h)], rl1, t2, U.U(bound), {==})),
              order.go.label(1n+h, rb, t2, bound, hh1_pos, hh1_lt, fb, hh1_t2)),
            Equal.trans(Maybe<&2, Va.Order>,
              Va.Order.go(rb, Some{Va.Order{9, t3}}, U.U(bound)),
              Va.Order.go(rb2, Some{Va.Order{9, tb}}, U.U(bound)),
              Va.Order.go(rest, Some{Va.Order{9, tc_end}}, U.U(bound)),
              order.code(b, False{}, ids, nb, 0, 0n, rb2, t3, bound, sb, nat.le.zero(nb), hnb_pos, hnc_le, fb, frb, Unit{}),
              Equal.trans(Maybe<&2, Va.Order>,
                Va.Order.go(rb2, Some{Va.Order{9, tb}}, U.U(bound)),
                Va.Order.go(rc, Some{Va.Order{9, t5}}, U.U(bound)),
                Va.Order.go(rest, Some{Va.Order{9, tc_end}}, U.U(bound)),
                Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(rb2, Some{Va.Order{9, tb}}, U.U(bound)), Va.Order.go(rbh, Some{Va.Order{9, t4}}, U.U(bound)), Va.Order.go(rc, Some{Va.Order{9, t5}}, U.U(bound)),
                  Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(rb2, Some{Va.Order{9, tb}}, U.U(bound)), Va.Order.go(rl2, Some{Va.Order{9, tb}}, U.U(bound)), Va.Order.go(rbh, Some{Va.Order{9, t4}}, U.U(bound)),
                    order.go.nores(Sx.Opc.Branch{}, [U.U(2n+h)], rl2, tb, U.U(bound), {==}),
                    order.go.label(2n+h, rbh, tb, bound, hh2_pos, hh2_lt, fb, hh2_tb)),
                  Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(rbh, Some{Va.Order{9, t4}}, U.U(bound)), Va.Order.go(rl3, Some{Va.Order{9, t4}}, U.U(bound)), Va.Order.go(rc, Some{Va.Order{9, t5}}, U.U(bound)),
                    order.go.nores(Sx.Opc.Branch{}, [U.U(h)], rl3, t4, U.U(bound), {==}),
                    order.go.label(3n+h, rc, t4, bound, hh3_pos, hh3_lt, fb, hh3_t4))),
                Equal.trans(Maybe<&2, Va.Order>,
                  Va.Order.go(rc, Some{Va.Order{9, t5}}, U.U(bound)),
                  Va.Order.go(r_end, Some{Va.Order{9, tc_end}}, U.U(bound)),
                  Va.Order.go(rest, Some{Va.Order{9, tc_end}}, U.U(bound)),
                  order.code(c, False{}, ids, nc, 0, 0n, r_end, t5, bound, sc, nat.le.zero(nc), hnc_pos, hle_c, fb, frc, Unit{}),
                  Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(r_end, Some{Va.Order{9, tc_end}}, U.U(bound)),
                    Va.Order.go(Con{De.Raw{Sx.Opc.FunctionEnd{}, Nil{}}, rest}, Some{Va.Order{9, tc_end}}, U.U(bound)),
                    Va.Order.go(rest, Some{Va.Order{9, tc_end}}, U.U(bound)),
                    order.go.nores(Sx.Opc.Return{}, Nil{}, Con{De.Raw{Sx.Opc.FunctionEnd{}, Nil{}}, rest}, tc_end, U.U(bound), {==}),
                    order.go.nores(Sx.Opc.FunctionEnd{}, Nil{}, rest, tc_end, U.U(bound), {==}))))))))))

def order.head(+rest: List<&2, De.Raw>) ->
  {Va.Order.go(Rw.Head.raws(rest), Some{Va.Order{0, Tr.Tree.none{}}}, 2722) == Va.Order.go(rest, Some{Va.Order{5, OpcTree.head()}}, 2722) : Maybe<&2, Va.Order>}:
  {==}

def order.consts(ks: List<&2, U32>, +n: Nat, +rest: List<&2, De.Raw>, +t: Tr.Tree<Sx.Opc>, +bound: Nat,
  +hpos: {Nat.is_lt(0n, n) == True{} : Bool}, +hle: {Nat.is_le(Nat.add(n, K.len(U32, ks)), bound) == True{} : Bool},
  +fb: {N.fits(32n, bound) == True{} : Bool}, fr: FreeOpc(t, n, K.len(U32, ks))) ->
  {Va.Order.go(Rw.Consts.raws(ks, U.U(n), rest), Some{Va.Order{5, t}}, U.U(bound)) ==
   Va.Order.go(rest, Some{Va.Order{5, OpcTree.consts(ks, n, t)}}, U.U(bound)) : Maybe<&2, Va.Order>}:
  match ks hle fr:
    case Nil{} _ _:
      {==}
    case Con{w, +more} +hle0 Tuple{hn0, fr1}:
      +hle2 : {Nat.is_le(Nat.add(1n+n, K.len(U32, more)), bound) == True{} : Bool} = (%K.add.succ(n, K.len(U32, more)) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hn_lt = K.le.lt(n, bound, K.le.trans(1n+n, Nat.add(1n+n, K.len(U32, more)), bound, K.le.add(1n+n, K.len(U32, more)), hle2))
      +fn = N.fits.le(32n, n, bound, K.lt.weak(n, bound, hn_lt), fb)
      +f_rest = N.fits.le(32n, Nat.add(1n+n, K.len(U32, more)), bound, hle2, fb)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Constant{})
      Equal.trans(Maybe<&2, Va.Order>,
        Va.Order.go(Rw.Consts.raws(more, U.U(1n+n), rest), Va.Order.made(t, U.U(n), Sx.Opc.Constant{}, U.U(bound), 5), U.U(bound)),
        Va.Order.go(Rw.Consts.raws(more, U.U(1n+n), rest), Some{Va.Order{5, t1}}, U.U(bound)),
        Va.Order.go(rest, Some{Va.Order{5, OpcTree.consts(more, 1n+n, t1)}}, U.U(bound)),
        Equal.cong(Maybe<&2, Va.Order>, Maybe<&2, Va.Order>, s => Va.Order.go(Rw.Consts.raws(more, U.U(1n+n), rest), s, U.U(bound)),
          Va.Order.made(t, U.U(n), Sx.Opc.Constant{}, U.U(bound), 5), Some{Va.Order{5, t1}},
          order.add.step(t, n, Sx.Opc.Constant{}, bound, 5, hpos, hn_lt, fb, hn0)),
        order.consts(more, 1n+n, rest, t1, bound, K.lt.succ(0n, n, hpos), hle2, fb,
          free.opc.after.set.gt(K.len(U32, more), t, n, Sx.Opc.Constant{}, 1n+n, fn, f_rest, K.le.refl(1n+n), fr1)))

def order.globals(+rest: List<&2, De.Raw>, +t: Tr.Tree<Sx.Opc>,
  h12: {Tr.Tree.get(Sx.Opc, t, 12) == None{} : Maybe<&2, Sx.Opc>},
  h14: {Tr.Tree.get(Sx.Opc, t, 14) == None{} : Maybe<&2, Sx.Opc>},
  h15: {Tr.Tree.get(Sx.Opc, t, 15) == None{} : Maybe<&2, Sx.Opc>},
  h16: {Tr.Tree.get(Sx.Opc, t, 16) == None{} : Maybe<&2, Sx.Opc>},
  h17: {Tr.Tree.get(Sx.Opc, t, 17) == None{} : Maybe<&2, Sx.Opc>}) ->
  {Va.Order.go(Rw.Globals.raws(rest), Some{Va.Order{5, t}}, 2722) == Va.Order.go(rest, Some{Va.Order{5, OpcTree.globals(t)}}, 2722) : Maybe<&2, Va.Order>}:
  +t1 = Tr.Tree.set(Sx.Opc, t, 12, Sx.Opc.Variable{})
  +t2 = Tr.Tree.set(Sx.Opc, t1, 14, Sx.Opc.Variable{})
  +t3 = Tr.Tree.set(Sx.Opc, t2, 15, Sx.Opc.Variable{})
  +t4 = Tr.Tree.set(Sx.Opc, t3, 16, Sx.Opc.Variable{})
  +g14 : {Tr.Tree.get(Sx.Opc, t1, 14) == None{} : Maybe<&2, Sx.Opc>} = Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t1, 14), Tr.Tree.get(Sx.Opc, t, 14), None{}, T.other(Sx.Opc, 14, 12, Sx.Opc.Variable{}, t, {==}), h14)
  +g15 : {Tr.Tree.get(Sx.Opc, t2, 15) == None{} : Maybe<&2, Sx.Opc>} = Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t2, 15), Tr.Tree.get(Sx.Opc, t1, 15), None{}, T.other(Sx.Opc, 15, 14, Sx.Opc.Variable{}, t1, {==}),
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t1, 15), Tr.Tree.get(Sx.Opc, t, 15), None{}, T.other(Sx.Opc, 15, 12, Sx.Opc.Variable{}, t, {==}), h15))
  +g16 : {Tr.Tree.get(Sx.Opc, t3, 16) == None{} : Maybe<&2, Sx.Opc>} = Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t3, 16), Tr.Tree.get(Sx.Opc, t2, 16), None{}, T.other(Sx.Opc, 16, 15, Sx.Opc.Variable{}, t2, {==}),
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t2, 16), Tr.Tree.get(Sx.Opc, t1, 16), None{}, T.other(Sx.Opc, 16, 14, Sx.Opc.Variable{}, t1, {==}),
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t1, 16), Tr.Tree.get(Sx.Opc, t, 16), None{}, T.other(Sx.Opc, 16, 12, Sx.Opc.Variable{}, t, {==}), h16)))
  +g17 : {Tr.Tree.get(Sx.Opc, t4, 17) == None{} : Maybe<&2, Sx.Opc>} = Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t4, 17), Tr.Tree.get(Sx.Opc, t3, 17), None{}, T.other(Sx.Opc, 17, 16, Sx.Opc.Variable{}, t3, {==}),
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t3, 17), Tr.Tree.get(Sx.Opc, t2, 17), None{}, T.other(Sx.Opc, 17, 15, Sx.Opc.Variable{}, t2, {==}),
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t2, 17), Tr.Tree.get(Sx.Opc, t1, 17), None{}, T.other(Sx.Opc, 17, 14, Sx.Opc.Variable{}, t1, {==}),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t1, 17), Tr.Tree.get(Sx.Opc, t, 17), None{}, T.other(Sx.Opc, 17, 12, Sx.Opc.Variable{}, t, {==}), h17))))
  %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t, 12), None{}, h12) :
    {Va.Order.go(Con{De.Raw{Sx.Opc.Variable{}, [8, 14, 12]}, Con{De.Raw{Sx.Opc.Variable{}, [8, 15, 12]}, Con{De.Raw{Sx.Opc.Variable{}, [8, 16, 12]}, Con{De.Raw{Sx.Opc.Variable{}, [8, 17, 12]}, rest}}}},
      Maybe.map(&2, Tr.Tree<Sx.Opc>, Va.Order, tr => Va.Order{5, tr}, Tr.Tree.add.if(Sx.Opc, Maybe.is_some(&2, Sx.Opc, _), t, 12, Sx.Opc.Variable{})), 2722) ==
     Va.Order.go(rest, Some{Va.Order{5, OpcTree.globals(t)}}, 2722) : Maybe<&2, Va.Order>}
  %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t1, 14), None{}, g14) :
    {Va.Order.go(Con{De.Raw{Sx.Opc.Variable{}, [8, 15, 12]}, Con{De.Raw{Sx.Opc.Variable{}, [8, 16, 12]}, Con{De.Raw{Sx.Opc.Variable{}, [8, 17, 12]}, rest}}},
      Maybe.map(&2, Tr.Tree<Sx.Opc>, Va.Order, tr => Va.Order{5, tr}, Tr.Tree.add.if(Sx.Opc, Maybe.is_some(&2, Sx.Opc, _), t1, 14, Sx.Opc.Variable{})), 2722) ==
     Va.Order.go(rest, Some{Va.Order{5, OpcTree.globals(t)}}, 2722) : Maybe<&2, Va.Order>}
  %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t2, 15), None{}, g15) :
    {Va.Order.go(Con{De.Raw{Sx.Opc.Variable{}, [8, 16, 12]}, Con{De.Raw{Sx.Opc.Variable{}, [8, 17, 12]}, rest}},
      Maybe.map(&2, Tr.Tree<Sx.Opc>, Va.Order, tr => Va.Order{5, tr}, Tr.Tree.add.if(Sx.Opc, Maybe.is_some(&2, Sx.Opc, _), t2, 15, Sx.Opc.Variable{})), 2722) ==
     Va.Order.go(rest, Some{Va.Order{5, OpcTree.globals(t)}}, 2722) : Maybe<&2, Va.Order>}
  %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t3, 16), None{}, g16) :
    {Va.Order.go(Con{De.Raw{Sx.Opc.Variable{}, [8, 17, 12]}, rest},
      Maybe.map(&2, Tr.Tree<Sx.Opc>, Va.Order, tr => Va.Order{5, tr}, Tr.Tree.add.if(Sx.Opc, Maybe.is_some(&2, Sx.Opc, _), t3, 16, Sx.Opc.Variable{})), 2722) ==
     Va.Order.go(rest, Some{Va.Order{5, OpcTree.globals(t)}}, 2722) : Maybe<&2, Va.Order>}
  %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t4, 17), None{}, g17) :
    {Va.Order.go(rest, Maybe.map(&2, Tr.Tree<Sx.Opc>, Va.Order, tr => Va.Order{5, tr}, Tr.Tree.add.if(Sx.Opc, Maybe.is_some(&2, Sx.Opc, _), t4, 17, Sx.Opc.Variable{})), 2722) ==
     Va.Order.go(rest, Some{Va.Order{5, OpcTree.globals(t)}}, 2722) : Maybe<&2, Va.Order>}
  {==}

def order.vars(m: Nat, +n: Nat, +rest: List<&2, De.Raw>, +t: Tr.Tree<Sx.Opc>, +bound: Nat,
  +hpos: {Nat.is_lt(0n, n) == True{} : Bool}, +hle: {Nat.is_le(Nat.add(n, m), bound) == True{} : Bool},
  +fb: {N.fits(32n, bound) == True{} : Bool}, fr: FreeOpc(t, n, m)) ->
  {Va.Order.go(Rw.Vars.raws(m, U.U(n), rest), Some{Va.Order{9, t}}, U.U(bound)) ==
   Va.Order.go(rest, Some{Va.Order{9, OpcTree.vars(m, n, t)}}, U.U(bound)) : Maybe<&2, Va.Order>}:
  match m hle fr:
    case 0n _ _:
      {==}
    case 1n++p +hle0 Tuple{hn0, fr1}:
      +hle2 : {Nat.is_le(Nat.add(1n+n, p), bound) == True{} : Bool} = (%K.add.succ(n, p) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hn_lt = K.le.lt(n, bound, K.le.trans(1n+n, Nat.add(1n+n, p), bound, K.le.add(1n+n, p), hle2))
      +fn = N.fits.le(32n, n, bound, K.lt.weak(n, bound, hn_lt), fb)
      +f_rest = N.fits.le(32n, Nat.add(1n+n, p), bound, hle2, fb)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Variable{})
      Equal.trans(Maybe<&2, Va.Order>,
        Va.Order.go(Rw.Vars.raws(p, U.U(1n+n), rest), Va.Order.made(t, U.U(n), Sx.Opc.Variable{}, U.U(bound), 9), U.U(bound)),
        Va.Order.go(Rw.Vars.raws(p, U.U(1n+n), rest), Some{Va.Order{9, t1}}, U.U(bound)),
        Va.Order.go(rest, Some{Va.Order{9, OpcTree.vars(p, 1n+n, t1)}}, U.U(bound)),
        Equal.cong(Maybe<&2, Va.Order>, Maybe<&2, Va.Order>, s => Va.Order.go(Rw.Vars.raws(p, U.U(1n+n), rest), s, U.U(bound)),
          Va.Order.made(t, U.U(n), Sx.Opc.Variable{}, U.U(bound), 9), Some{Va.Order{9, t1}},
          order.add.step(t, n, Sx.Opc.Variable{}, bound, 9, hpos, hn_lt, fb, hn0)),
        order.vars(p, 1n+n, rest, t1, bound, K.lt.succ(0n, n, hpos), hle2, fb,
          free.opc.after.set.gt(p, t, n, Sx.Opc.Variable{}, 1n+n, fn, f_rest, K.le.refl(1n+n), fr1)))

def order.clear(m: Nat, +id: U32, +z: U32, +rest: List<&2, De.Raw>, +t: Tr.Tree<Sx.Opc>, +bound: U32) ->
  {Va.Order.go(Rw.Clear.raws(m, id, z, rest), Some{Va.Order{9, t}}, bound) == Va.Order.go(rest, Some{Va.Order{9, t}}, bound) : Maybe<&2, Va.Order>}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      order.clear(p, U32.inc(id), z, rest, t, bound)

def ks.len74() -> {K.len(U32, Ks.KS()) == 74n : Nat}:
  {==}

def u32.c18() -> {U.U(18n) == 18 : U32}:
  {==}

def u32.c92() -> {U.U(92n) == 92 : U32}:
  {==}

def u32.c121() -> {U.U(121n) == 121 : U32}:
  {==}

def opc.globals.above(+t: Tr.Tree<Sx.Opc>, +k: Nat, +fk: {N.fits(32n, k) == True{} : Bool}, +h18: {Nat.is_le(18n, k) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.globals(t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  +t1 = Tr.Tree.set(Sx.Opc, t, 12, Sx.Opc.Variable{})
  +t2 = Tr.Tree.set(Sx.Opc, t1, 14, Sx.Opc.Variable{})
  +t3 = Tr.Tree.set(Sx.Opc, t2, 15, Sx.Opc.Variable{})
  +t4 = Tr.Tree.set(Sx.Opc, t3, 16, Sx.Opc.Variable{})
  Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.globals(t), U.U(k)), Tr.Tree.get(Sx.Opc, t4, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
    opc.set.gt(t4, 17n, Sx.Opc.Variable{}, k, {==}, fk, h18),
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t4, U.U(k)), Tr.Tree.get(Sx.Opc, t3, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
      opc.set.gt(t3, 16n, Sx.Opc.Variable{}, k, {==}, fk, K.le.trans(17n, 18n, k, {==}, h18)),
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t3, U.U(k)), Tr.Tree.get(Sx.Opc, t2, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
        opc.set.gt(t2, 15n, Sx.Opc.Variable{}, k, {==}, fk, K.le.trans(16n, 18n, k, {==}, h18)),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t2, U.U(k)), Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)),
          opc.set.gt(t1, 14n, Sx.Opc.Variable{}, k, {==}, fk, K.le.trans(15n, 18n, k, {==}, h18)),
          opc.set.gt(t, 12n, Sx.Opc.Variable{}, k, {==}, fk, K.le.trans(13n, 18n, k, {==}, h18))))))

def free.opc.after.globals(len: Nat, +t: Tr.Tree<Sx.Opc>, +lo: Nat,
  +fh: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}, +h18: {Nat.is_le(18n, lo) == True{} : Bool}, fr: FreeOpc(t, lo, len)) ->
  FreeOpc(OpcTree.globals(t), lo, len):
  match len fr:
    case 0n _:
      Unit{}
    case 1n++p Tuple{h0, fr1}:
      +flo = N.fits.le(32n, lo, Nat.add(lo, 1n+p), K.le.add(lo, 1n+p), fh)
      +fh2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; fh)
      (Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.globals(t), U.U(lo)), Tr.Tree.get(Sx.Opc, t, U.U(lo)), None{},
        opc.globals.above(t, lo, flo, h18), h0),
       free.opc.after.globals(p, t, 1n+lo, fh2, K.le.succ(18n, lo, h18), fr1))

def order.fn13(+rest: List<&2, De.Raw>, +t: Tr.Tree<Sx.Opc>, h13: {Tr.Tree.get(Sx.Opc, t, 13) == None{} : Maybe<&2, Sx.Opc>}) ->
  {Va.Order.go(Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, rest}, Some{Va.Order{5, t}}, 2722) ==
   Va.Order.go(rest, Some{Va.Order{9, Tr.Tree.set(Sx.Opc, t, 13, Sx.Opc.Function{})}}, 2722) : Maybe<&2, Va.Order>}:
  %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t, 13), None{}, h13) :
    {Va.Order.go(rest, Maybe.map(&2, Tr.Tree<Sx.Opc>, Va.Order, tr => Va.Order{9, tr}, Tr.Tree.add.if(Sx.Opc, Maybe.is_some(&2, Sx.Opc, _), t, 13, Sx.Opc.Function{})), 2722) ==
     Va.Order.go(rest, Some{Va.Order{9, Tr.Tree.set(Sx.Opc, t, 13, Sx.Opc.Function{})}}, 2722) : Maybe<&2, Va.Order>}
  {==}

def order.shader(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code,
  +sa: {Tf.StructOk(a, False{}) == True{} : Bool}, +sb: {Tf.StructOk(b, False{}) == True{} : Bool}, +sc: {Tf.StructOk(c, False{}) == True{} : Bool},
  +esz: {Shader.size(a, t, b, c) == BoundNat() : Nat}) ->
  {Va.Order.go(Rw.Shader.raws(a, t, b, c), Some{Va.Order{0, Tr.Tree.none{}}}, 2722) == Some{Va.Order{9, OpcTree.shader(a, t, b, c)}} : Maybe<&2, Va.Order>}:
  +fb = bound.fits()
  +s_tbc = Nat.add(Exp.size(t), Nat.add(Code.size(b), Code.size(c)))
  +h_loop_len = Nat.add(Code.size(a), 5n+s_tbc)
  +h = Nat.add(121n, Code.size(a))
  +hle_all : {Nat.is_le(Nat.add(121n, h_loop_len), BoundNat()) == True{} : Bool} =
    (%Equal.sym(Nat, Shader.size(a, t, b, c), BoundNat(), esz) : {Nat.is_le(_, BoundNat()) == True{} : Bool}; K.le.refl(BoundNat()))
  +hle_a = K.le.trans(h, Nat.add(121n, h_loop_len), BoundNat(), K.le.mono(121n, Code.size(a), h_loop_len, K.le.add(Code.size(a), 5n+s_tbc)), hle_all)
  +hle_loop : {Nat.is_le(Nat.add(h, 5n+s_tbc), BoundNat()) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(h, 5n+s_tbc), Nat.add(121n, h_loop_len), K.add.assoc(121n, Code.size(a), 5n+s_tbc)) : {Nat.is_le(_, BoundNat()) == True{} : Bool}; hle_all)
  +f_all = N.fits.le(32n, Nat.add(121n, h_loop_len), BoundNat(), hle_all, fb)
  +fh = N.fits.le(32n, h, BoundNat(), hle_a, fb)
  +f_loop = N.fits.le(32n, Nat.add(h, 5n+s_tbc), BoundNat(), hle_loop, fb)
  +th = OpcTree.head()
  +tc = OpcTree.consts(Ks.KS(), 18n, th)
  +tg = OpcTree.globals(tc)
  +tf13 = Tr.Tree.set(Sx.Opc, tg, 13, Sx.Opc.Function{})
  +tl120 = Tr.Tree.set(Sx.Opc, tf13, 120, Sx.Opc.Label{})
  +tv = OpcTree.vars(28n, 92n, tl120)
  +ta = OpcTree.code(a, 121n, 0n, tv)
  +t_fin = OpcTree.loop(h, t, b, c, ta)
  +fc74 : {N.fits(32n, Nat.add(18n, K.len(U32, Ks.KS()))) == True{} : Bool} = (%Equal.sym(Nat, K.len(U32, Ks.KS()), 74n, ks.len74()) : {N.fits(32n, Nat.add(18n, _)) == True{} : Bool}; {==})
  +hle74 : {Nat.is_le(Nat.add(18n, K.len(U32, Ks.KS())), BoundNat()) == True{} : Bool} =
    (%Equal.sym(Nat, K.len(U32, Ks.KS()), 74n, ks.len74()) : {Nat.is_le(Nat.add(18n, _), BoundNat()) == True{} : Bool}; K.le.trans(92n, 121n, BoundNat(), {==}, K.le.trans(121n, h, BoundNat(), K.le.add(121n, Code.size(a)), hle_a)))
  +fr_k = free.opc.head(K.len(U32, Ks.KS()), 18n, {==}, fc74)
  +g12 : {Tr.Tree.get(Sx.Opc, tc, 12) == None{} : Maybe<&2, Sx.Opc>} = Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tc, 12), Tr.Tree.get(Sx.Opc, th, 12), None{}, opc.consts.below(Ks.KS(), 18n, th, 12n, fc74, {==}, {==}), opc.head.free(12n, {==}, {==}))
  +g13_tc : {Tr.Tree.get(Sx.Opc, tc, 13) == None{} : Maybe<&2, Sx.Opc>} = Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tc, 13), Tr.Tree.get(Sx.Opc, th, 13), None{}, opc.consts.below(Ks.KS(), 18n, th, 13n, fc74, {==}, {==}), opc.head.free(13n, {==}, {==}))
  +g14 : {Tr.Tree.get(Sx.Opc, tc, 14) == None{} : Maybe<&2, Sx.Opc>} = Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tc, 14), Tr.Tree.get(Sx.Opc, th, 14), None{}, opc.consts.below(Ks.KS(), 18n, th, 14n, fc74, {==}, {==}), opc.head.free(14n, {==}, {==}))
  +g15 : {Tr.Tree.get(Sx.Opc, tc, 15) == None{} : Maybe<&2, Sx.Opc>} = Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tc, 15), Tr.Tree.get(Sx.Opc, th, 15), None{}, opc.consts.below(Ks.KS(), 18n, th, 15n, fc74, {==}, {==}), opc.head.free(15n, {==}, {==}))
  +g16 : {Tr.Tree.get(Sx.Opc, tc, 16) == None{} : Maybe<&2, Sx.Opc>} = Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tc, 16), Tr.Tree.get(Sx.Opc, th, 16), None{}, opc.consts.below(Ks.KS(), 18n, th, 16n, fc74, {==}, {==}), opc.head.free(16n, {==}, {==}))
  +g17 : {Tr.Tree.get(Sx.Opc, tc, 17) == None{} : Maybe<&2, Sx.Opc>} = Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tc, 17), Tr.Tree.get(Sx.Opc, th, 17), None{}, opc.consts.below(Ks.KS(), 18n, th, 17n, fc74, {==}, {==}), opc.head.free(17n, {==}, {==}))
  +tg1 = Tr.Tree.set(Sx.Opc, tc, 12, Sx.Opc.Variable{})
  +tg2 = Tr.Tree.set(Sx.Opc, tg1, 14, Sx.Opc.Variable{})
  +tg3 = Tr.Tree.set(Sx.Opc, tg2, 15, Sx.Opc.Variable{})
  +tg4 = Tr.Tree.set(Sx.Opc, tg3, 16, Sx.Opc.Variable{})
  +g13_tg : {Tr.Tree.get(Sx.Opc, tg, 13) == None{} : Maybe<&2, Sx.Opc>} =
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg, 13), Tr.Tree.get(Sx.Opc, tg4, 13), None{}, T.other(Sx.Opc, 13, 17, Sx.Opc.Variable{}, tg4, {==}),
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg4, 13), Tr.Tree.get(Sx.Opc, tg3, 13), None{}, T.other(Sx.Opc, 13, 16, Sx.Opc.Variable{}, tg3, {==}),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg3, 13), Tr.Tree.get(Sx.Opc, tg2, 13), None{}, T.other(Sx.Opc, 13, 15, Sx.Opc.Variable{}, tg2, {==}),
          Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg2, 13), Tr.Tree.get(Sx.Opc, tg1, 13), None{}, T.other(Sx.Opc, 13, 14, Sx.Opc.Variable{}, tg1, {==}),
            Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg1, 13), Tr.Tree.get(Sx.Opc, tc, 13), None{}, T.other(Sx.Opc, 13, 12, Sx.Opc.Variable{}, tc, {==}), g13_tc)))))
  +h92_eq : {Nat.is_le(Nat.add(18n, K.len(U32, Ks.KS())), 92n) == True{} : Bool} = (%Equal.sym(Nat, K.len(U32, Ks.KS()), 74n, ks.len74()) : {Nat.is_le(Nat.add(18n, _), 92n) == True{} : Bool}; {==})
  +h120_le : {Nat.is_le(Nat.add(18n, K.len(U32, Ks.KS())), 120n) == True{} : Bool} = (%Equal.sym(Nat, K.len(U32, Ks.KS()), 74n, ks.len74()) : {Nat.is_le(Nat.add(18n, _), 120n) == True{} : Bool}; {==})
  +h121_le : {Nat.is_le(Nat.add(18n, K.len(U32, Ks.KS())), 121n) == True{} : Bool} = (%Equal.sym(Nat, K.len(U32, Ks.KS()), 74n, ks.len74()) : {Nat.is_le(Nat.add(18n, _), 121n) == True{} : Bool}; {==})
  +g120_f : {Tr.Tree.get(Sx.Opc, tf13, 120) == None{} : Maybe<&2, Sx.Opc>} =
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tf13, 120), Tr.Tree.get(Sx.Opc, tg, 120), None{}, T.other(Sx.Opc, 120, 13, Sx.Opc.Function{}, tg, {==}),
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg, 120), Tr.Tree.get(Sx.Opc, tc, 120), None{}, opc.globals.above(tc, 120n, {==}, {==}),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tc, 120), Tr.Tree.get(Sx.Opc, th, 120), None{}, opc.consts.above(Ks.KS(), 18n, th, 120n, fc74, {==}, h120_le), opc.head.free(120n, {==}, {==}))))
  +fr_v0 = free.opc.after.set.lt(28n, tf13, 120n, Sx.Opc.Label{}, 92n, {==}, {==}, {==},
    free.opc.after.set.gt(28n, tg, 13n, Sx.Opc.Function{}, 92n, {==}, {==}, {==},
      free.opc.after.globals(28n, tc, 92n, {==}, {==},
        free.opc.after.consts(28n, Ks.KS(), 18n, th, 92n, fc74, {==}, h92_eq, free.opc.head(28n, 92n, {==}, {==})))))
  +fr_al0 = free.opc.after.vars(h_loop_len, 28n, 92n, tl120, 121n, {==}, f_all, {==},
    free.opc.after.set.gt(h_loop_len, tf13, 120n, Sx.Opc.Label{}, 121n, {==}, f_all, {==},
      free.opc.after.set.gt(h_loop_len, tg, 13n, Sx.Opc.Function{}, 121n, {==}, f_all, {==},
        free.opc.after.globals(h_loop_len, tc, 121n, f_all, {==},
          free.opc.after.consts(h_loop_len, Ks.KS(), 18n, th, 121n, fc74, f_all, h121_le, free.opc.head(h_loop_len, 121n, {==}, f_all))))))
  +fra = free.opc.take(Code.size(a), 5n+s_tbc, tv, 121n, fr_al0)
  +fr_loop = free.opc.after.code.above(5n+s_tbc, a, False{}, 121n, 0n, tv, h, sa, {==}, fh, f_loop, K.le.refl(h), free.opc.drop(Code.size(a), 5n+s_tbc, tv, 121n, fr_al0))
  +r_loop = Rw.Loop.raws(U.U(h), t, b, c, Ks.Ids0(), Nil{})
  +r_a = Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0, r_loop)
  +r_cl = Rw.Clear.raws(28n, 92, 18, r_a)
  +r_v = Rw.Vars.raws(28n, 92, r_cl)
  +r_l120 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [120]}, r_v}
  +mr0 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, r_l120}
  +hmr : {Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{}) == mr0 : List<&2, De.Raw>} =
    Equal.cong(U32, List<&2, De.Raw>, z => Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, Con{De.Raw{Sx.Opc.Label{}, [120]},
      Rw.Vars.raws(28n, 92, Rw.Clear.raws(28n, 92, 18, Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0, Rw.Loop.raws(z, t, b, c, Ks.Ids0(), Nil{}))))}},
      Tt.Code.next(a, 121), U.U(h), (%u32.c121() : {Tt.Code.next(a, _) == U.U(h) : U32}; code.next.size(a, 121n)))
  +h_consts : {Va.Order.go(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr0)), Some{Va.Order{5, th}}, 2722) == Va.Order.go(Rw.Globals.raws(mr0), Some{Va.Order{5, tc}}, 2722) : Maybe<&2, Va.Order>} =
    (%bound.u32() : {Va.Order.go(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr0)), Some{Va.Order{5, th}}, _) == Va.Order.go(Rw.Globals.raws(mr0), Some{Va.Order{5, tc}}, _) : Maybe<&2, Va.Order>};
     %u32.c18() : {Va.Order.go(Rw.Consts.raws(Ks.KS(), _, Rw.Globals.raws(mr0)), Some{Va.Order{5, th}}, U.U(BoundNat())) == Va.Order.go(Rw.Globals.raws(mr0), Some{Va.Order{5, tc}}, U.U(BoundNat())) : Maybe<&2, Va.Order>};
     order.consts(Ks.KS(), 18n, Rw.Globals.raws(mr0), th, BoundNat(), {==}, hle74, fb, fr_k))
  +h_l120 : {Va.Order.go(r_l120, Some{Va.Order{9, tf13}}, 2722) == Va.Order.go(r_v, Some{Va.Order{9, tl120}}, 2722) : Maybe<&2, Va.Order>} =
    (%bound.u32() : {Va.Order.go(r_l120, Some{Va.Order{9, tf13}}, _) == Va.Order.go(r_v, Some{Va.Order{9, tl120}}, _) : Maybe<&2, Va.Order>};
     %u32.c120() : {Va.Order.go(Con{De.Raw{Sx.Opc.Label{}, [_]}, r_v}, Some{Va.Order{9, tf13}}, U.U(BoundNat())) == Va.Order.go(r_v, Some{Va.Order{9, Tr.Tree.set(Sx.Opc, tf13, _, Sx.Opc.Label{})}}, U.U(BoundNat())) : Maybe<&2, Va.Order>};
     order.go.label(120n, r_v, tf13, BoundNat(), {==}, K.lt.le.lt(120n, h, BoundNat(), K.le.lt(120n, h, K.le.add(121n, Code.size(a))), hle_a), fb, g120_f))
  +h_vars : {Va.Order.go(r_v, Some{Va.Order{9, tl120}}, 2722) == Va.Order.go(r_cl, Some{Va.Order{9, tv}}, 2722) : Maybe<&2, Va.Order>} =
    (%bound.u32() : {Va.Order.go(r_v, Some{Va.Order{9, tl120}}, _) == Va.Order.go(r_cl, Some{Va.Order{9, tv}}, _) : Maybe<&2, Va.Order>};
     %u32.c92() : {Va.Order.go(Rw.Vars.raws(28n, _, r_cl), Some{Va.Order{9, tl120}}, U.U(BoundNat())) == Va.Order.go(r_cl, Some{Va.Order{9, tv}}, U.U(BoundNat())) : Maybe<&2, Va.Order>};
     order.vars(28n, 92n, r_cl, tl120, BoundNat(), {==}, K.le.trans(120n, h, BoundNat(), K.le.trans(120n, 121n, h, {==}, K.le.add(121n, Code.size(a))), hle_a), fb, fr_v0))
  +h_a : {Va.Order.go(r_a, Some{Va.Order{9, tv}}, 2722) == Va.Order.go(r_loop, Some{Va.Order{9, ta}}, 2722) : Maybe<&2, Va.Order>} =
    (%bound.u32() : {Va.Order.go(r_a, Some{Va.Order{9, tv}}, _) == Va.Order.go(r_loop, Some{Va.Order{9, ta}}, _) : Maybe<&2, Va.Order>};
     %u32.c121() : {Va.Order.go(Rw.Code.raws(a, Ks.Ids0(), _, 0, 0, r_loop), Some{Va.Order{9, tv}}, U.U(BoundNat())) == Va.Order.go(r_loop, Some{Va.Order{9, ta}}, U.U(BoundNat())) : Maybe<&2, Va.Order>};
     order.code(a, False{}, Ks.Ids0(), 121n, 0, 0n, r_loop, tv, BoundNat(), sa, {==}, {==}, hle_a, fb, fra, Unit{}))
  +h_loop : {Va.Order.go(r_loop, Some{Va.Order{9, ta}}, 2722) == Some{Va.Order{9, t_fin}} : Maybe<&2, Va.Order>} =
    (%bound.u32() : {Va.Order.go(r_loop, Some{Va.Order{9, ta}}, _) == Some{Va.Order{9, t_fin}} : Maybe<&2, Va.Order>};
     order.loop(h, t, b, c, Ks.Ids0(), Nil{}, ta, BoundNat(), sb, sc, K.lt.le.lt(0n, 121n, h, {==}, K.le.add(121n, Code.size(a))), hle_loop, fb, fr_loop))
  %Equal.sym(List<&2, De.Raw>, Rw.Shader.raws(a, t, b, c), Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{})))), Tf.shader.raws.open(a, t, b, c)) :
    {Va.Order.go(_, Some{Va.Order{0, Tr.Tree.none{}}}, 2722) == Some{Va.Order{9, t_fin}} : Maybe<&2, Va.Order>}
  %Equal.sym(List<&2, De.Raw>, Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{}), mr0, hmr) :
    {Va.Order.go(Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(_))), Some{Va.Order{0, Tr.Tree.none{}}}, 2722) == Some{Va.Order{9, t_fin}} : Maybe<&2, Va.Order>}
  Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr0))), Some{Va.Order{0, Tr.Tree.none{}}}, 2722),
    Va.Order.go(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr0)), Some{Va.Order{5, th}}, 2722), Some{Va.Order{9, t_fin}},
    order.head(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr0))),
    Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr0)), Some{Va.Order{5, th}}, 2722),
      Va.Order.go(Rw.Globals.raws(mr0), Some{Va.Order{5, tc}}, 2722), Some{Va.Order{9, t_fin}}, h_consts,
      Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(Rw.Globals.raws(mr0), Some{Va.Order{5, tc}}, 2722),
        Va.Order.go(mr0, Some{Va.Order{5, tg}}, 2722), Some{Va.Order{9, t_fin}},
        order.globals(mr0, tc, g12, g14, g15, g16, g17),
        Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(mr0, Some{Va.Order{5, tg}}, 2722),
          Va.Order.go(r_l120, Some{Va.Order{9, tf13}}, 2722), Some{Va.Order{9, t_fin}},
          order.fn13(r_l120, tg, g13_tg),
          Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(r_l120, Some{Va.Order{9, tf13}}, 2722),
            Va.Order.go(r_v, Some{Va.Order{9, tl120}}, 2722), Some{Va.Order{9, t_fin}}, h_l120,
            Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(r_v, Some{Va.Order{9, tl120}}, 2722),
              Va.Order.go(r_cl, Some{Va.Order{9, tv}}, 2722), Some{Va.Order{9, t_fin}}, h_vars,
              Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(r_cl, Some{Va.Order{9, tv}}, 2722),
                Va.Order.go(r_a, Some{Va.Order{9, tv}}, 2722), Some{Va.Order{9, t_fin}},
                order.clear(28n, 92, 18, r_a, tv, 2722),
                Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(r_a, Some{Va.Order{9, tv}}, 2722),
                  Va.Order.go(r_loop, Some{Va.Order{9, ta}}, 2722), Some{Va.Order{9, t_fin}}, h_a, h_loop))))))))

def MakersOk(ids: Tr.Tree<Sx.Opc>) -> Data:
  K.P2({Tr.Tree.get(Sx.Opc, ids, 5) == Some{Sx.Opc.TypeRuntimeArray{}} : Maybe<&2, Sx.Opc>},
  K.P2({Tr.Tree.get(Sx.Opc, ids, 6) == Some{Sx.Opc.TypeStruct{}} : Maybe<&2, Sx.Opc>},
  K.P2({Tr.Tree.get(Sx.Opc, ids, 12) == Some{Sx.Opc.Variable{}} : Maybe<&2, Sx.Opc>},
  K.P2({Tr.Tree.get(Sx.Opc, ids, 14) == Some{Sx.Opc.Variable{}} : Maybe<&2, Sx.Opc>},
  K.P2({Tr.Tree.get(Sx.Opc, ids, 15) == Some{Sx.Opc.Variable{}} : Maybe<&2, Sx.Opc>},
  K.P2({Tr.Tree.get(Sx.Opc, ids, 16) == Some{Sx.Opc.Variable{}} : Maybe<&2, Sx.Opc>},
       {Tr.Tree.get(Sx.Opc, ids, 17) == Some{Sx.Opc.Variable{}} : Maybe<&2, Sx.Opc>}))))))

def opc.main.below(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +t0: Tr.Tree<Sx.Opc>, +k: Nat,
  +sa: {Tf.StructOk(a, False{}) == True{} : Bool}, +sb: {Tf.StructOk(b, False{}) == True{} : Bool}, +sc: {Tf.StructOk(c, False{}) == True{} : Bool},
  +esz: {Shader.size(a, t, b, c) == BoundNat() : Nat}, +fk: {N.fits(32n, k) == True{} : Bool},
  +hlt: {Nat.is_lt(k, 18n) == True{} : Bool}, +hne13: {Nat.is_eq(k, 13n) == False{} : Bool}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.main(a, t, b, c, t0), U.U(k)) == Tr.Tree.get(Sx.Opc, t0, U.U(k)) : Maybe<&2, Sx.Opc>}:
  +fb = bound.fits()
  +s_tbc = Nat.add(Exp.size(t), Nat.add(Code.size(b), Code.size(c)))
  +h = Nat.add(121n, Code.size(a))
  +hle_all : {Nat.is_le(Nat.add(121n, Nat.add(Code.size(a), 5n+s_tbc)), BoundNat()) == True{} : Bool} =
    (%Equal.sym(Nat, Shader.size(a, t, b, c), BoundNat(), esz) : {Nat.is_le(_, BoundNat()) == True{} : Bool}; K.le.refl(BoundNat()))
  +hle_a = K.le.trans(h, Nat.add(121n, Nat.add(Code.size(a), 5n+s_tbc)), BoundNat(), K.le.mono(121n, Code.size(a), Nat.add(Code.size(a), 5n+s_tbc), K.le.add(Code.size(a), 5n+s_tbc)), hle_all)
  +fh = N.fits.le(32n, h, BoundNat(), hle_a, fb)
  +eq_end : {Nat.add(Nat.add(1n+Nat.add(4n+h, Exp.size(t)), Code.size(b)), Code.size(c)) == Nat.add(121n, Nat.add(Code.size(a), 5n+s_tbc)) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(1n+Nat.add(4n+h, Exp.size(t)), Code.size(b)), Code.size(c)), Nat.add(h, 5n+s_tbc), Nat.add(121n, Nat.add(Code.size(a), 5n+s_tbc)),
      Equal.trans(Nat, Nat.add(Nat.add(1n+Nat.add(4n+h, Exp.size(t)), Code.size(b)), Code.size(c)), Nat.add(1n+Nat.add(4n+h, Exp.size(t)), Nat.add(Code.size(b), Code.size(c))), Nat.add(h, 5n+s_tbc),
        K.add.assoc(1n+Nat.add(4n+h, Exp.size(t)), Code.size(b), Code.size(c)),
        Equal.trans(Nat, 1n+Nat.add(Nat.add(4n+h, Exp.size(t)), Nat.add(Code.size(b), Code.size(c))), 5n+Nat.add(h, s_tbc), Nat.add(h, 5n+s_tbc),
          Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(4n+h, Exp.size(t)), Nat.add(Code.size(b), Code.size(c))), 4n+Nat.add(h, s_tbc), K.add.assoc(4n+h, Exp.size(t), Nat.add(Code.size(b), Code.size(c)))),
          Equal.sym(Nat, Nat.add(h, 5n+s_tbc), 5n+Nat.add(h, s_tbc), Equal.trans(Nat, Nat.add(h, 5n+s_tbc), 1n+Nat.add(h, 4n+s_tbc), 5n+Nat.add(h, s_tbc), K.add.succ(h, 4n+s_tbc),
            Equal.cong(Nat, Nat, z => 1n+z, Nat.add(h, 4n+s_tbc), 4n+Nat.add(h, s_tbc), nat.add4.l(h, s_tbc)))))),
      K.add.assoc(121n, Code.size(a), 5n+s_tbc))
  +f_end : {N.fits(32n, Nat.add(Nat.add(1n+Nat.add(4n+h, Exp.size(t)), Code.size(b)), Code.size(c))) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(Nat.add(1n+Nat.add(4n+h, Exp.size(t)), Code.size(b)), Code.size(c)), Nat.add(121n, Nat.add(Code.size(a), 5n+s_tbc)), eq_end) : {N.fits(32n, _) == True{} : Bool}; N.fits.le(32n, Nat.add(121n, Nat.add(Code.size(a), 5n+s_tbc)), BoundNat(), hle_all, fb))
  +t1 = Tr.Tree.set(Sx.Opc, t0, 13, Sx.Opc.Function{})
  +t2 = Tr.Tree.set(Sx.Opc, t1, 120, Sx.Opc.Label{})
  +t3 = OpcTree.vars(28n, 92n, t2)
  +t4 = OpcTree.code(a, 121n, 0n, t3)
  +hk92 = K.lt.le.lt(k, 18n, 92n, hlt, {==})
  +hk120 = K.lt.le.lt(k, 18n, 120n, hlt, {==})
  +hk121 = K.lt.le.lt(k, 18n, 121n, hlt, {==})
  +hkh = K.lt.le.lt(k, 121n, h, hk121, K.le.add(121n, Code.size(a)))
  Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.loop(h, t, b, c, t4), U.U(k)), Tr.Tree.get(Sx.Opc, t4, U.U(k)), Tr.Tree.get(Sx.Opc, t0, U.U(k)),
    opc.loop.below(h, t, b, c, t4, k, sb, sc, f_end, fk, hkh),
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t4, U.U(k)), Tr.Tree.get(Sx.Opc, t3, U.U(k)), Tr.Tree.get(Sx.Opc, t0, U.U(k)),
      opc.code.below(a, False{}, 121n, 0n, t3, k, sa, {==}, fh, fk, hk121),
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t3, U.U(k)), Tr.Tree.get(Sx.Opc, t2, U.U(k)), Tr.Tree.get(Sx.Opc, t0, U.U(k)),
        opc.vars.below(28n, 92n, t2, k, {==}, fk, hk92),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t2, U.U(k)), Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t0, U.U(k)),
          opc.set.lt(t1, 120n, Sx.Opc.Label{}, k, {==}, fk, hk120),
          opc.set.ne(t0, 13n, Sx.Opc.Function{}, k, {==}, fk, hne13)))))

def makers.shader(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code,
  +sa: {Tf.StructOk(a, False{}) == True{} : Bool}, +sb: {Tf.StructOk(b, False{}) == True{} : Bool}, +sc: {Tf.StructOk(c, False{}) == True{} : Bool},
  +esz: {Shader.size(a, t, b, c) == BoundNat() : Nat}) -> MakersOk(OpcTree.shader(a, t, b, c)):
  +th = OpcTree.head()
  +tc = OpcTree.consts(Ks.KS(), 18n, th)
  +tg = OpcTree.globals(tc)
  +tg1 = Tr.Tree.set(Sx.Opc, tc, 12, Sx.Opc.Variable{})
  +tg2 = Tr.Tree.set(Sx.Opc, tg1, 14, Sx.Opc.Variable{})
  +tg3 = Tr.Tree.set(Sx.Opc, tg2, 15, Sx.Opc.Variable{})
  +tg4 = Tr.Tree.set(Sx.Opc, tg3, 16, Sx.Opc.Variable{})
  +fc74 : {N.fits(32n, Nat.add(18n, K.len(U32, Ks.KS()))) == True{} : Bool} = (%Equal.sym(Nat, K.len(U32, Ks.KS()), 74n, ks.len74()) : {N.fits(32n, Nat.add(18n, _)) == True{} : Bool}; {==})
  +g5 : {Tr.Tree.get(Sx.Opc, tg, 5) == Some{Sx.Opc.TypeRuntimeArray{}} : Maybe<&2, Sx.Opc>} =
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg, 5), Tr.Tree.get(Sx.Opc, tg4, 5), Some{Sx.Opc.TypeRuntimeArray{}}, T.other(Sx.Opc, 5, 17, Sx.Opc.Variable{}, tg4, {==}),
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg4, 5), Tr.Tree.get(Sx.Opc, tg3, 5), Some{Sx.Opc.TypeRuntimeArray{}}, T.other(Sx.Opc, 5, 16, Sx.Opc.Variable{}, tg3, {==}),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg3, 5), Tr.Tree.get(Sx.Opc, tg2, 5), Some{Sx.Opc.TypeRuntimeArray{}}, T.other(Sx.Opc, 5, 15, Sx.Opc.Variable{}, tg2, {==}),
          Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg2, 5), Tr.Tree.get(Sx.Opc, tg1, 5), Some{Sx.Opc.TypeRuntimeArray{}}, T.other(Sx.Opc, 5, 14, Sx.Opc.Variable{}, tg1, {==}),
            Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg1, 5), Tr.Tree.get(Sx.Opc, tc, 5), Some{Sx.Opc.TypeRuntimeArray{}}, T.other(Sx.Opc, 5, 12, Sx.Opc.Variable{}, tc, {==}),
              Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tc, 5), Tr.Tree.get(Sx.Opc, th, 5), Some{Sx.Opc.TypeRuntimeArray{}}, opc.consts.below(Ks.KS(), 18n, th, 5n, fc74, {==}, {==}), {==}))))))
  +g6 : {Tr.Tree.get(Sx.Opc, tg, 6) == Some{Sx.Opc.TypeStruct{}} : Maybe<&2, Sx.Opc>} =
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg, 6), Tr.Tree.get(Sx.Opc, tg4, 6), Some{Sx.Opc.TypeStruct{}}, T.other(Sx.Opc, 6, 17, Sx.Opc.Variable{}, tg4, {==}),
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg4, 6), Tr.Tree.get(Sx.Opc, tg3, 6), Some{Sx.Opc.TypeStruct{}}, T.other(Sx.Opc, 6, 16, Sx.Opc.Variable{}, tg3, {==}),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg3, 6), Tr.Tree.get(Sx.Opc, tg2, 6), Some{Sx.Opc.TypeStruct{}}, T.other(Sx.Opc, 6, 15, Sx.Opc.Variable{}, tg2, {==}),
          Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg2, 6), Tr.Tree.get(Sx.Opc, tg1, 6), Some{Sx.Opc.TypeStruct{}}, T.other(Sx.Opc, 6, 14, Sx.Opc.Variable{}, tg1, {==}),
            Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg1, 6), Tr.Tree.get(Sx.Opc, tc, 6), Some{Sx.Opc.TypeStruct{}}, T.other(Sx.Opc, 6, 12, Sx.Opc.Variable{}, tc, {==}),
              Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tc, 6), Tr.Tree.get(Sx.Opc, th, 6), Some{Sx.Opc.TypeStruct{}}, opc.consts.below(Ks.KS(), 18n, th, 6n, fc74, {==}, {==}), {==}))))))
  +g12 : {Tr.Tree.get(Sx.Opc, tg, 12) == Some{Sx.Opc.Variable{}} : Maybe<&2, Sx.Opc>} =
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg, 12), Tr.Tree.get(Sx.Opc, tg4, 12), Some{Sx.Opc.Variable{}}, T.other(Sx.Opc, 12, 17, Sx.Opc.Variable{}, tg4, {==}),
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg4, 12), Tr.Tree.get(Sx.Opc, tg3, 12), Some{Sx.Opc.Variable{}}, T.other(Sx.Opc, 12, 16, Sx.Opc.Variable{}, tg3, {==}),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg3, 12), Tr.Tree.get(Sx.Opc, tg2, 12), Some{Sx.Opc.Variable{}}, T.other(Sx.Opc, 12, 15, Sx.Opc.Variable{}, tg2, {==}),
          Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg2, 12), Tr.Tree.get(Sx.Opc, tg1, 12), Some{Sx.Opc.Variable{}}, T.other(Sx.Opc, 12, 14, Sx.Opc.Variable{}, tg1, {==}),
            T.set(Sx.Opc, 12, Sx.Opc.Variable{}, tc)))))
  +g14 : {Tr.Tree.get(Sx.Opc, tg, 14) == Some{Sx.Opc.Variable{}} : Maybe<&2, Sx.Opc>} =
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg, 14), Tr.Tree.get(Sx.Opc, tg4, 14), Some{Sx.Opc.Variable{}}, T.other(Sx.Opc, 14, 17, Sx.Opc.Variable{}, tg4, {==}),
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg4, 14), Tr.Tree.get(Sx.Opc, tg3, 14), Some{Sx.Opc.Variable{}}, T.other(Sx.Opc, 14, 16, Sx.Opc.Variable{}, tg3, {==}),
        Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg3, 14), Tr.Tree.get(Sx.Opc, tg2, 14), Some{Sx.Opc.Variable{}}, T.other(Sx.Opc, 14, 15, Sx.Opc.Variable{}, tg2, {==}),
          T.set(Sx.Opc, 14, Sx.Opc.Variable{}, tg1))))
  +g15 : {Tr.Tree.get(Sx.Opc, tg, 15) == Some{Sx.Opc.Variable{}} : Maybe<&2, Sx.Opc>} =
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg, 15), Tr.Tree.get(Sx.Opc, tg4, 15), Some{Sx.Opc.Variable{}}, T.other(Sx.Opc, 15, 17, Sx.Opc.Variable{}, tg4, {==}),
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg4, 15), Tr.Tree.get(Sx.Opc, tg3, 15), Some{Sx.Opc.Variable{}}, T.other(Sx.Opc, 15, 16, Sx.Opc.Variable{}, tg3, {==}),
        T.set(Sx.Opc, 15, Sx.Opc.Variable{}, tg2)))
  +g16 : {Tr.Tree.get(Sx.Opc, tg, 16) == Some{Sx.Opc.Variable{}} : Maybe<&2, Sx.Opc>} =
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg, 16), Tr.Tree.get(Sx.Opc, tg4, 16), Some{Sx.Opc.Variable{}}, T.other(Sx.Opc, 16, 17, Sx.Opc.Variable{}, tg4, {==}),
      T.set(Sx.Opc, 16, Sx.Opc.Variable{}, tg3))
  +g17 : {Tr.Tree.get(Sx.Opc, tg, 17) == Some{Sx.Opc.Variable{}} : Maybe<&2, Sx.Opc>} = T.set(Sx.Opc, 17, Sx.Opc.Variable{}, tg4)
  (Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.shader(a, t, b, c), 5), Tr.Tree.get(Sx.Opc, tg, 5), Some{Sx.Opc.TypeRuntimeArray{}}, opc.main.below(a, t, b, c, tg, 5n, sa, sb, sc, esz, {==}, {==}, {==}), g5),
  (Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.shader(a, t, b, c), 6), Tr.Tree.get(Sx.Opc, tg, 6), Some{Sx.Opc.TypeStruct{}}, opc.main.below(a, t, b, c, tg, 6n, sa, sb, sc, esz, {==}, {==}, {==}), g6),
  (Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.shader(a, t, b, c), 12), Tr.Tree.get(Sx.Opc, tg, 12), Some{Sx.Opc.Variable{}}, opc.main.below(a, t, b, c, tg, 12n, sa, sb, sc, esz, {==}, {==}, {==}), g12),
  (Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.shader(a, t, b, c), 14), Tr.Tree.get(Sx.Opc, tg, 14), Some{Sx.Opc.Variable{}}, opc.main.below(a, t, b, c, tg, 14n, sa, sb, sc, esz, {==}, {==}, {==}), g14),
  (Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.shader(a, t, b, c), 15), Tr.Tree.get(Sx.Opc, tg, 15), Some{Sx.Opc.Variable{}}, opc.main.below(a, t, b, c, tg, 15n, sa, sb, sc, esz, {==}, {==}, {==}), g15),
  (Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.shader(a, t, b, c), 16), Tr.Tree.get(Sx.Opc, tg, 16), Some{Sx.Opc.Variable{}}, opc.main.below(a, t, b, c, tg, 16n, sa, sb, sc, esz, {==}, {==}, {==}), g16),
   Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.shader(a, t, b, c), 17), Tr.Tree.get(Sx.Opc, tg, 17), Some{Sx.Opc.Variable{}}, opc.main.below(a, t, b, c, tg, 17n, sa, sb, sc, esz, {==}, {==}, {==}), g17)))))))

# Env0 projections without unfolding Rw.Env0
# ------------------------------------------

def env.with_globals.vulkan(e: De.Env, +gs: List<&2, Sx.Global>) -> {De.Env.vulkan(Rw.Env.with_globals(e, gs)) == De.Env.vulkan(e) : Bool}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env.with_consts.vulkan(e: De.Env, +cs: Tr.Tree<Sx.Const>) -> {De.Env.vulkan(Rw.Env.with_consts(e, cs)) == De.Env.vulkan(e) : Bool}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env.with_globals.decos(e: De.Env, +gs: List<&2, Sx.Global>) -> {Va.Env.decorations(Rw.Env.with_globals(e, gs)) == Va.Env.decorations(e) : Tr.Tree<List<&2, De.Deco>>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env.with_consts.decos(e: De.Env, +cs: Tr.Tree<Sx.Const>) -> {Va.Env.decorations(Rw.Env.with_consts(e, cs)) == Va.Env.decorations(e) : Tr.Tree<List<&2, De.Deco>>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env.with_globals.tlist(e: De.Env, +gs: List<&2, Sx.Global>) -> {Va.Env.types_list(Rw.Env.with_globals(e, gs)) == Va.Env.types_list(e) : List<&2, Sx.Ty>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env.with_consts.tlist(e: De.Env, +cs: Tr.Tree<Sx.Const>) -> {Va.Env.types_list(Rw.Env.with_consts(e, cs)) == Va.Env.types_list(e) : List<&2, Sx.Ty>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env.with_globals.type(e: De.Env, +gs: List<&2, Sx.Global>, +t: U32) -> {De.Env.type(Rw.Env.with_globals(e, gs), t) == De.Env.type(e, t) : Maybe<&2, Sx.Ty>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env.with_globals.has(e: De.Env, +gs: List<&2, Sx.Global>, +x: U32, +k: U32) -> {De.Env.has(Rw.Env.with_globals(e, gs), x, k) == De.Env.has(e, x, k) : Bool}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env.with_consts.has(e: De.Env, +cs: Tr.Tree<Sx.Const>, +x: U32, +k: U32) -> {De.Env.has(Rw.Env.with_consts(e, cs), x, k) == De.Env.has(e, x, k) : Bool}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env.with_globals.num(e: De.Env, +gs: List<&2, Sx.Global>, +x: U32, +m: Maybe<&2, U32>, +k: U32) ->
  {De.Env.number(Rw.Env.with_globals(e, gs), x, m, k) == De.Env.number(e, x, m, k) : Maybe<&2, U32>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env.with_consts.num(e: De.Env, +cs: Tr.Tree<Sx.Const>, +x: U32, +m: Maybe<&2, U32>, +k: U32) ->
  {De.Env.number(Rw.Env.with_consts(e, cs), x, m, k) == De.Env.number(e, x, m, k) : Maybe<&2, U32>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env0.vulkan.head() -> {De.Env.vulkan(Rw.head.env0()) == True{} : Bool}:
  {==}

def env0.vulkan() -> {De.Env.vulkan(Rw.Env0()) == True{} : Bool}:
  Equal.trans(Bool, De.Env.vulkan(Rw.Env0()), De.Env.vulkan(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))), True{},
    env.with_globals.vulkan(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), Tt.Globals()),
    Equal.trans(Bool, De.Env.vulkan(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))), De.Env.vulkan(Rw.head.env0()), True{},
      env.with_consts.vulkan(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), env0.vulkan.head()))

def env0.decos() -> {Va.Env.decorations(Rw.Env0()) == Va.Env.decorations(Rw.head.env0()) : Tr.Tree<List<&2, De.Deco>>}:
  Equal.trans(Tr.Tree<List<&2, De.Deco>>, Va.Env.decorations(Rw.Env0()), Va.Env.decorations(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))), Va.Env.decorations(Rw.head.env0()),
    env.with_globals.decos(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), Tt.Globals()),
    env.with_consts.decos(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})))

def env0.tlist() -> {Va.Env.types_list(Rw.Env0()) == Va.Env.types_list(Rw.head.env0()) : List<&2, Sx.Ty>}:
  Equal.trans(List<&2, Sx.Ty>, Va.Env.types_list(Rw.Env0()), Va.Env.types_list(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))), Va.Env.types_list(Rw.head.env0()),
    env.with_globals.tlist(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), Tt.Globals()),
    env.with_consts.tlist(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})))

def env0.type(+t: U32) -> {De.Env.type(Rw.Env0(), t) == De.Env.type(Rw.head.env0(), t) : Maybe<&2, Sx.Ty>}:
  Equal.trans(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), t), De.Env.type(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), t), De.Env.type(Rw.head.env0(), t),
    env.with_globals.type(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), Tt.Globals(), t),
    Rw.env.with_consts.type(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), t))

def env0.has(+x: U32, +k: U32) -> {De.Env.has(Rw.Env0(), x, k) == De.Env.has(Rw.head.env0(), x, k) : Bool}:
  Equal.trans(Bool, De.Env.has(Rw.Env0(), x, k), De.Env.has(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), x, k), De.Env.has(Rw.head.env0(), x, k),
    env.with_globals.has(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), Tt.Globals(), x, k),
    env.with_consts.has(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), x, k))

def env0.num(+x: U32, +m: Maybe<&2, U32>, +k: U32) -> {De.Env.number(Rw.Env0(), x, m, k) == De.Env.number(Rw.head.env0(), x, m, k) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, De.Env.number(Rw.Env0(), x, m, k), De.Env.number(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), x, m, k), De.Env.number(Rw.head.env0(), x, m, k),
    env.with_globals.num(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), Tt.Globals(), x, m, k),
    env.with_consts.num(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), x, m, k))

# Part 2: Raws.models == 1n and Raws.are_valid
# --------------------------------------------

def models.bin(o: Sh.Bin, +x: U32, +y: U32, +ids: Sh.Ids, +n: U32, +rest: List<&2, De.Raw>, +k: Nat) ->
  {Va.Raws.models(Rw.Bin.raws(Sh.Bin.is_test(o), Tt.Bin.opc(o), x, y, ids, n, rest), k) == Va.Raws.models(rest, k) : Nat}:
  match o:
    case Sh.Bin.add{}:
      {==}
    case Sh.Bin.sub{}:
      {==}
    case Sh.Bin.mul{}:
      {==}
    case Sh.Bin.div{}:
      {==}
    case Sh.Bin.mod{}:
      {==}
    case Sh.Bin.and{}:
      {==}
    case Sh.Bin.or{}:
      {==}
    case Sh.Bin.xor{}:
      {==}
    case Sh.Bin.shl{}:
      {==}
    case Sh.Bin.shr{}:
      {==}
    case Sh.Bin.eq{}:
      {==}
    case Sh.Bin.ne{}:
      {==}
    case Sh.Bin.lt{}:
      {==}
    case Sh.Bin.ge{}:
      {==}

def models.exp(e: Sh.Exp, +ids: Sh.Ids, +n: U32, +rest: List<&2, De.Raw>, +k: Nat) ->
  {Va.Raws.models(Rw.Exp.raws(e, ids, n, rest), k) == Va.Raws.models(rest, k) : Nat}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.at{+b, +i}:
      +j = Tt.Exp.next(i, n)
      models.exp(i, ids, n, Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, n), ids, j), Con{De.Raw{Sx.Opc.Load{}, [3, U32.inc(j), j, 32]}, rest}}, k)
    case Sh.Exp.op{+o, +x, +y}:
      +j = Tt.Exp.next(x, n)
      +rb = Rw.Bin.raws(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, Tt.Exp.next(y, j), rest)
      Equal.trans(Nat, Va.Raws.models(Rw.Exp.raws(x, ids, n, Rw.Exp.raws(y, ids, j, rb)), k), Va.Raws.models(Rw.Exp.raws(y, ids, j, rb), k), Va.Raws.models(rest, k),
        models.exp(x, ids, n, Rw.Exp.raws(y, ids, j, rb), k),
        Equal.trans(Nat, Va.Raws.models(Rw.Exp.raws(y, ids, j, rb), k), Va.Raws.models(rb, k), Va.Raws.models(rest, k),
          models.exp(y, ids, j, rb, k), models.bin(o, Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, Tt.Exp.next(y, j), rest, k)))
    case Sh.Exp.ones{+x}:
      models.exp(x, ids, n, Con{De.Raw{Sx.Opc.BitCount{}, [3, Tt.Exp.next(x, n), Tt.Exp.id(x, ids, n)]}, rest}, k)
    case Sh.Exp.pick{+c, +x, +y}:
      +t = Tt.Exp.next(c, n)
      +j = Tt.Exp.next(x, U32.inc(t))
      +rsel : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Select{}, [3, Tt.Exp.next(y, j), t, Tt.Exp.id(x, ids, U32.inc(t)), Tt.Exp.id(y, ids, j)]}, rest}
      +ry = Rw.Exp.raws(y, ids, j, rsel)
      +rx = Rw.Exp.raws(x, ids, U32.inc(t), ry)
      +rt : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(c, ids, n), ids, t), rx}
      Equal.trans(Nat, Va.Raws.models(Rw.Exp.raws(c, ids, n, rt), k), Va.Raws.models(rt, k), Va.Raws.models(rest, k),
        models.exp(c, ids, n, rt, k),
        Equal.trans(Nat, Va.Raws.models(rx, k), Va.Raws.models(ry, k), Va.Raws.models(rest, k),
          models.exp(x, ids, U32.inc(t), ry, k), models.exp(y, ids, j, rsel, k)))
    case Sh.Exp.lane{}:
      {==}

def models.code(c: Sh.Code, +ids: Sh.Ids, +n: U32, +m: U32, +j: U32, +rest: List<&2, De.Raw>, +k: Nat) ->
  {Va.Raws.models(Rw.Code.raws(c, ids, n, m, j, rest), k) == Va.Raws.models(rest, k) : Nat}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+v, +e, +d}:
      +rd = Rw.Code.raws(d, ids, Tt.Exp.next(e, n), m, j, rest)
      +rs : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, v), Tt.Exp.id(e, ids, n)]}, rd}
      Equal.trans(Nat, Va.Raws.models(Rw.Exp.raws(e, ids, n, rs), k), Va.Raws.models(rs, k), Va.Raws.models(rest, k),
        models.exp(e, ids, n, rs, k), models.code(d, ids, Tt.Exp.next(e, n), m, j, rest, k))
    case Sh.Code.put{+b, +i, +e, +d}:
      +ni = Tt.Exp.next(i, n)
      +p = Tt.Exp.next(e, ni)
      +rd = Rw.Code.raws(d, ids, U32.inc(p), m, j, rest)
      +rp : List<&2, De.Raw> = Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, n), ids, p), Con{De.Raw{Sx.Opc.Store{}, [p, Tt.Exp.id(e, ids, ni), 32]}, rd}}
      +re = Rw.Exp.raws(e, ids, ni, rp)
      Equal.trans(Nat, Va.Raws.models(Rw.Exp.raws(i, ids, n, re), k), Va.Raws.models(re, k), Va.Raws.models(rest, k),
        models.exp(i, ids, n, re, k),
        Equal.trans(Nat, Va.Raws.models(re, k), Va.Raws.models(rp, k), Va.Raws.models(rest, k),
          models.exp(e, ids, ni, rp, k), models.code(d, ids, U32.inc(p), m, j, rest, k)))
    case Sh.Code.if{+e, +a, +b, +d}:
      +l = Tt.Exp.next(e, n)
      +na = U32.add(l, 4)
      +nb = Tt.Code.next(a, na)
      +nd = Tt.Code.next(b, nb)
      +rd = Rw.Code.raws(d, ids, nd, m, j, rest)
      +rbl : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [l]}, Con{De.Raw{Sx.Opc.Label{}, [l]}, rd}}
      +rb = Rw.Code.raws(b, ids, nb, m, j, rbl)
      +rab : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [l]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 2)]}, rb}}
      +ra = Rw.Code.raws(a, ids, na, m, j, rab)
      +rt : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(e, ids, n), ids, U32.add(l, 3)), Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]},
        Con{De.Raw{Sx.Opc.BranchConditional{}, [U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 1)]}, ra}}}}
      Equal.trans(Nat, Va.Raws.models(Rw.Exp.raws(e, ids, n, rt), k), Va.Raws.models(rt, k), Va.Raws.models(rest, k),
        models.exp(e, ids, n, rt, k),
        Equal.trans(Nat, Va.Raws.models(ra, k), Va.Raws.models(rab, k), Va.Raws.models(rest, k),
          models.code(a, ids, na, m, j, rab, k),
          Equal.trans(Nat, Va.Raws.models(rb, k), Va.Raws.models(rbl, k), Va.Raws.models(rest, k),
            models.code(b, ids, nb, m, j, rbl, k), models.code(d, ids, nd, m, j, rest, k))))
    case Sh.Code.switch{+e, +cs, +d}:
      +l = Tt.Exp.next(e, n)
      +na = Tt.Cases.count(cs, U32.inc(l))
      +nd = Tt.Code.next(cs, na)
      +rd = Rw.Code.raws(d, ids, nd, m, j, rest)
      +rl : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [l]}, rd}
      +rcs = Rw.Code.raws(cs, ids, na, l, l, rl)
      +rsm : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]}, Con{De.Raw{Sx.Opc.Switch{}, Con{Tt.Exp.id(e, ids, n), Con{l, Sh.Cases.words(cs, 0, l)}}}, rcs}}
      Equal.trans(Nat, Va.Raws.models(Rw.Exp.raws(e, ids, n, rsm), k), Va.Raws.models(rsm, k), Va.Raws.models(rest, k),
        models.exp(e, ids, n, rsm, k),
        Equal.trans(Nat, Va.Raws.models(rcs, k), Va.Raws.models(rl, k), Va.Raws.models(rest, k),
          models.code(cs, ids, na, l, l, rl, k), models.code(d, ids, nd, m, j, rest, k)))
    case Sh.Code.case{+a, +cs}:
      +rcs = Rw.Code.raws(cs, ids, Tt.Code.next(a, n), m, U32.inc(j), rest)
      +rbr : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [m]}, rcs}
      Equal.trans(Nat, Va.Raws.models(Rw.Code.raws(a, ids, n, m, j, rbr), k), Va.Raws.models(rbr, k), Va.Raws.models(rest, k),
        models.code(a, ids, n, m, j, rbr, k), models.code(cs, ids, Tt.Code.next(a, n), m, U32.inc(j), rest, k))

def models.loop(+h: U32, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +rest: List<&2, De.Raw>, +k: Nat) ->
  {Va.Raws.models(Rw.Loop.raws(h, t, b, c, ids, rest), k) == Va.Raws.models(rest, k) : Nat}:
  +nt = U32.add(h, 4)
  +y = Tt.Exp.next(t, nt)
  +nb = U32.inc(y)
  +nc = Tt.Code.next(b, nb)
  +r_end : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Return{}, Nil{}}, Con{De.Raw{Sx.Opc.FunctionEnd{}, Nil{}}, rest}}
  +rc = Rw.Code.raws(c, ids, nc, 0, 0, r_end)
  +rb2 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [U32.add(h, 2)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 2)]}, Con{De.Raw{Sx.Opc.Branch{}, [h]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 3)]}, rc}}}}
  +rb = Rw.Code.raws(b, ids, nb, 0, 0, rb2)
  +rt : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(t, ids, nt), ids, y), Con{De.Raw{Sx.Opc.LoopMerge{}, [U32.add(h, 3), U32.add(h, 2), 0]},
    Con{De.Raw{Sx.Opc.BranchConditional{}, [y, U32.add(h, 1), U32.add(h, 3)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 1)]}, rb}}}}
  Equal.trans(Nat, Va.Raws.models(Rw.Exp.raws(t, ids, nt, rt), k), Va.Raws.models(rt, k), Va.Raws.models(rest, k),
    models.exp(t, ids, nt, rt, k),
    Equal.trans(Nat, Va.Raws.models(rb, k), Va.Raws.models(rb2, k), Va.Raws.models(rest, k),
      models.code(b, ids, nb, 0, 0, rb2, k), models.code(c, ids, nc, 0, 0, r_end, k)))

def models.consts(ks: List<&2, U32>, +n: U32, +rest: List<&2, De.Raw>, +k: Nat) ->
  {Va.Raws.models(Rw.Consts.raws(ks, n, rest), k) == Va.Raws.models(rest, k) : Nat}:
  match ks:
    case Nil{}:
      {==}
    case Con{_, more}:
      models.consts(more, U32.inc(n), rest, k)

def models.vars(m: Nat, +n: U32, +rest: List<&2, De.Raw>, +k: Nat) ->
  {Va.Raws.models(Rw.Vars.raws(m, n, rest), k) == Va.Raws.models(rest, k) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      models.vars(p, U32.inc(n), rest, k)

def models.clear(m: Nat, +n: U32, +z: U32, +rest: List<&2, De.Raw>, +k: Nat) ->
  {Va.Raws.models(Rw.Clear.raws(m, n, z, rest), k) == Va.Raws.models(rest, k) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      models.clear(p, U32.inc(n), z, rest, k)

def models.shader(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) ->
  {Va.Raws.models(Rw.Shader.raws(a, t, b, c), 0n) == 1n : Nat}:
  +r_loop = Rw.Loop.raws(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{})
  +r_a = Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0, r_loop)
  +r_cl = Rw.Clear.raws(28n, 92, 18, r_a)
  +r_v = Rw.Vars.raws(28n, 92, r_cl)
  +mr = Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{})
  %Equal.sym(List<&2, De.Raw>, Rw.Shader.raws(a, t, b, c), Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr))), Tf.shader.raws.open(a, t, b, c)) :
    {Va.Raws.models(_, 0n) == 1n : Nat}
  Equal.trans(Nat, Va.Raws.models(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr)), 1n), Va.Raws.models(Rw.Globals.raws(mr), 1n), 1n,
    models.consts(Ks.KS(), 18, Rw.Globals.raws(mr), 1n),
    Equal.trans(Nat, Va.Raws.models(r_v, 1n), Va.Raws.models(r_cl, 1n), 1n,
      models.vars(28n, 92, r_cl, 1n),
      Equal.trans(Nat, Va.Raws.models(r_cl, 1n), Va.Raws.models(r_a, 1n), 1n,
        models.clear(28n, 92, 18, r_a, 1n),
        Equal.trans(Nat, Va.Raws.models(r_a, 1n), Va.Raws.models(r_loop, 1n), 1n,
          models.code(a, Ks.Ids0(), 121, 0, 0, r_loop, 1n),
          models.loop(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{}, 1n)))))

def raws.valid.bin(o: Sh.Bin, +x: U32, +y: U32, +ids: Sh.Ids, +n: U32, +rest: List<&2, De.Raw>, +w: Va.Whole) ->
  {Va.Raws.are_valid(Rw.Bin.raws(Sh.Bin.is_test(o), Tt.Bin.opc(o), x, y, ids, n, rest), w) == Va.Raws.are_valid(rest, w) : Bool}:
  match o:
    case Sh.Bin.add{}:
      {==}
    case Sh.Bin.sub{}:
      {==}
    case Sh.Bin.mul{}:
      {==}
    case Sh.Bin.div{}:
      {==}
    case Sh.Bin.mod{}:
      {==}
    case Sh.Bin.and{}:
      {==}
    case Sh.Bin.or{}:
      {==}
    case Sh.Bin.xor{}:
      {==}
    case Sh.Bin.shl{}:
      {==}
    case Sh.Bin.shr{}:
      {==}
    case Sh.Bin.eq{}:
      {==}
    case Sh.Bin.ne{}:
      {==}
    case Sh.Bin.lt{}:
      {==}
    case Sh.Bin.ge{}:
      {==}

def raws.valid.load32(+r: U32, +p: U32, +rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>) ->
  {Va.Raws.are_valid(Con{De.Raw{Sx.Opc.Load{}, [3, r, p, 32]}, rest}, Va.Whole{66816, Rw.Env0(), oids, 13}) ==
   Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) : Bool}:
  %Equal.sym(Bool, De.Env.vulkan(Rw.Env0()), True{}, env0.vulkan()) :
    {Bool.and(_, Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13})) == Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) : Bool}
  {==}

def raws.valid.store32(+p: U32, +x: U32, +rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>) ->
  {Va.Raws.are_valid(Con{De.Raw{Sx.Opc.Store{}, [p, x, 32]}, rest}, Va.Whole{66816, Rw.Env0(), oids, 13}) ==
   Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) : Bool}:
  %Equal.sym(Bool, De.Env.vulkan(Rw.Env0()), True{}, env0.vulkan()) :
    {Bool.and(_, Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13})) == Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) : Bool}
  {==}

def raws.valid.exp(e: Sh.Exp, +ids: Sh.Ids, +n: U32, +rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>) ->
  {Va.Raws.are_valid(Rw.Exp.raws(e, ids, n, rest), Va.Whole{66816, Rw.Env0(), oids, 13}) ==
   Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) : Bool}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.at{+b, +i}:
      +w : Va.Whole = Va.Whole{66816, Rw.Env0(), oids, 13}
      +j = Tt.Exp.next(i, n)
      +rl : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Load{}, [3, U32.inc(j), j, 32]}, rest}
      +rp : List<&2, De.Raw> = Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, n), ids, j), rl}
      Equal.trans(Bool, Va.Raws.are_valid(Rw.Exp.raws(i, ids, n, rp), w), Va.Raws.are_valid(rp, w), Va.Raws.are_valid(rest, w),
        raws.valid.exp(i, ids, n, rp, oids), raws.valid.load32(U32.inc(j), j, rest, oids))
    case Sh.Exp.op{+o, +x, +y}:
      +w : Va.Whole = Va.Whole{66816, Rw.Env0(), oids, 13}
      +j = Tt.Exp.next(x, n)
      +rb = Rw.Bin.raws(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, Tt.Exp.next(y, j), rest)
      Equal.trans(Bool, Va.Raws.are_valid(Rw.Exp.raws(x, ids, n, Rw.Exp.raws(y, ids, j, rb)), w), Va.Raws.are_valid(Rw.Exp.raws(y, ids, j, rb), w), Va.Raws.are_valid(rest, w),
        raws.valid.exp(x, ids, n, Rw.Exp.raws(y, ids, j, rb), oids),
        Equal.trans(Bool, Va.Raws.are_valid(Rw.Exp.raws(y, ids, j, rb), w), Va.Raws.are_valid(rb, w), Va.Raws.are_valid(rest, w),
          raws.valid.exp(y, ids, j, rb, oids), raws.valid.bin(o, Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, Tt.Exp.next(y, j), rest, w)))
    case Sh.Exp.ones{+x}:
      raws.valid.exp(x, ids, n, Con{De.Raw{Sx.Opc.BitCount{}, [3, Tt.Exp.next(x, n), Tt.Exp.id(x, ids, n)]}, rest}, oids)
    case Sh.Exp.pick{+c, +x, +y}:
      +w : Va.Whole = Va.Whole{66816, Rw.Env0(), oids, 13}
      +t = Tt.Exp.next(c, n)
      +j = Tt.Exp.next(x, U32.inc(t))
      +rsel : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Select{}, [3, Tt.Exp.next(y, j), t, Tt.Exp.id(x, ids, U32.inc(t)), Tt.Exp.id(y, ids, j)]}, rest}
      +ry = Rw.Exp.raws(y, ids, j, rsel)
      +rx = Rw.Exp.raws(x, ids, U32.inc(t), ry)
      +rt : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(c, ids, n), ids, t), rx}
      Equal.trans(Bool, Va.Raws.are_valid(Rw.Exp.raws(c, ids, n, rt), w), Va.Raws.are_valid(rt, w), Va.Raws.are_valid(rest, w),
        raws.valid.exp(c, ids, n, rt, oids),
        Equal.trans(Bool, Va.Raws.are_valid(rx, w), Va.Raws.are_valid(ry, w), Va.Raws.are_valid(rest, w),
          raws.valid.exp(x, ids, U32.inc(t), ry, oids), raws.valid.exp(y, ids, j, rsel, oids)))
    case Sh.Exp.lane{}:
      {==}

def raws.valid.code(c: Sh.Code, +ids: Sh.Ids, +n: U32, +m: U32, +j: U32, +rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>) ->
  {Va.Raws.are_valid(Rw.Code.raws(c, ids, n, m, j, rest), Va.Whole{66816, Rw.Env0(), oids, 13}) ==
   Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) : Bool}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+v, +e, +d}:
      +w : Va.Whole = Va.Whole{66816, Rw.Env0(), oids, 13}
      +rd = Rw.Code.raws(d, ids, Tt.Exp.next(e, n), m, j, rest)
      +rs : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, v), Tt.Exp.id(e, ids, n)]}, rd}
      Equal.trans(Bool, Va.Raws.are_valid(Rw.Exp.raws(e, ids, n, rs), w), Va.Raws.are_valid(rs, w), Va.Raws.are_valid(rest, w),
        raws.valid.exp(e, ids, n, rs, oids), raws.valid.code(d, ids, Tt.Exp.next(e, n), m, j, rest, oids))
    case Sh.Code.put{+b, +i, +e, +d}:
      +w : Va.Whole = Va.Whole{66816, Rw.Env0(), oids, 13}
      +ni = Tt.Exp.next(i, n)
      +p = Tt.Exp.next(e, ni)
      +rd = Rw.Code.raws(d, ids, U32.inc(p), m, j, rest)
      +rst : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Store{}, [p, Tt.Exp.id(e, ids, ni), 32]}, rd}
      +rp : List<&2, De.Raw> = Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, n), ids, p), rst}
      +re = Rw.Exp.raws(e, ids, ni, rp)
      Equal.trans(Bool, Va.Raws.are_valid(Rw.Exp.raws(i, ids, n, re), w), Va.Raws.are_valid(re, w), Va.Raws.are_valid(rest, w),
        raws.valid.exp(i, ids, n, re, oids),
        Equal.trans(Bool, Va.Raws.are_valid(re, w), Va.Raws.are_valid(rp, w), Va.Raws.are_valid(rest, w),
          raws.valid.exp(e, ids, ni, rp, oids),
          Equal.trans(Bool, Va.Raws.are_valid(rst, w), Va.Raws.are_valid(rd, w), Va.Raws.are_valid(rest, w),
            raws.valid.store32(p, Tt.Exp.id(e, ids, ni), rd, oids), raws.valid.code(d, ids, U32.inc(p), m, j, rest, oids))))
    case Sh.Code.if{+e, +a, +b, +d}:
      +w : Va.Whole = Va.Whole{66816, Rw.Env0(), oids, 13}
      +l = Tt.Exp.next(e, n)
      +na = U32.add(l, 4)
      +nb = Tt.Code.next(a, na)
      +nd = Tt.Code.next(b, nb)
      +rd = Rw.Code.raws(d, ids, nd, m, j, rest)
      +rbl : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [l]}, Con{De.Raw{Sx.Opc.Label{}, [l]}, rd}}
      +rb = Rw.Code.raws(b, ids, nb, m, j, rbl)
      +rab : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [l]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 2)]}, rb}}
      +ra = Rw.Code.raws(a, ids, na, m, j, rab)
      +rt : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(e, ids, n), ids, U32.add(l, 3)), Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]},
        Con{De.Raw{Sx.Opc.BranchConditional{}, [U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 1)]}, ra}}}}
      Equal.trans(Bool, Va.Raws.are_valid(Rw.Exp.raws(e, ids, n, rt), w), Va.Raws.are_valid(rt, w), Va.Raws.are_valid(rest, w),
        raws.valid.exp(e, ids, n, rt, oids),
        Equal.trans(Bool, Va.Raws.are_valid(ra, w), Va.Raws.are_valid(rab, w), Va.Raws.are_valid(rest, w),
          raws.valid.code(a, ids, na, m, j, rab, oids),
          Equal.trans(Bool, Va.Raws.are_valid(rb, w), Va.Raws.are_valid(rbl, w), Va.Raws.are_valid(rest, w),
            raws.valid.code(b, ids, nb, m, j, rbl, oids), raws.valid.code(d, ids, nd, m, j, rest, oids))))
    case Sh.Code.switch{+e, +cs, +d}:
      +w : Va.Whole = Va.Whole{66816, Rw.Env0(), oids, 13}
      +l = Tt.Exp.next(e, n)
      +na = Tt.Cases.count(cs, U32.inc(l))
      +nd = Tt.Code.next(cs, na)
      +rd = Rw.Code.raws(d, ids, nd, m, j, rest)
      +rl : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [l]}, rd}
      +rcs = Rw.Code.raws(cs, ids, na, l, l, rl)
      +rsm : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]}, Con{De.Raw{Sx.Opc.Switch{}, Con{Tt.Exp.id(e, ids, n), Con{l, Sh.Cases.words(cs, 0, l)}}}, rcs}}
      Equal.trans(Bool, Va.Raws.are_valid(Rw.Exp.raws(e, ids, n, rsm), w), Va.Raws.are_valid(rsm, w), Va.Raws.are_valid(rest, w),
        raws.valid.exp(e, ids, n, rsm, oids),
        Equal.trans(Bool, Va.Raws.are_valid(rcs, w), Va.Raws.are_valid(rl, w), Va.Raws.are_valid(rest, w),
          raws.valid.code(cs, ids, na, l, l, rl, oids), raws.valid.code(d, ids, nd, m, j, rest, oids)))
    case Sh.Code.case{+a, +cs}:
      +w : Va.Whole = Va.Whole{66816, Rw.Env0(), oids, 13}
      +rcs = Rw.Code.raws(cs, ids, Tt.Code.next(a, n), m, U32.inc(j), rest)
      +rbr : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [m]}, rcs}
      Equal.trans(Bool, Va.Raws.are_valid(Rw.Code.raws(a, ids, n, m, j, rbr), w), Va.Raws.are_valid(rbr, w), Va.Raws.are_valid(rest, w),
        raws.valid.code(a, ids, n, m, j, rbr, oids), raws.valid.code(cs, ids, Tt.Code.next(a, n), m, U32.inc(j), rest, oids))

def raws.valid.loop(+h: U32, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>) ->
  {Va.Raws.are_valid(Rw.Loop.raws(h, t, b, c, ids, rest), Va.Whole{66816, Rw.Env0(), oids, 13}) ==
   Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) : Bool}:
  +w : Va.Whole = Va.Whole{66816, Rw.Env0(), oids, 13}
  +nt = U32.add(h, 4)
  +y = Tt.Exp.next(t, nt)
  +nb = U32.inc(y)
  +nc = Tt.Code.next(b, nb)
  +r_end : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Return{}, Nil{}}, Con{De.Raw{Sx.Opc.FunctionEnd{}, Nil{}}, rest}}
  +rc = Rw.Code.raws(c, ids, nc, 0, 0, r_end)
  +rb2 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [U32.add(h, 2)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 2)]}, Con{De.Raw{Sx.Opc.Branch{}, [h]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 3)]}, rc}}}}
  +rb = Rw.Code.raws(b, ids, nb, 0, 0, rb2)
  +rt : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(t, ids, nt), ids, y), Con{De.Raw{Sx.Opc.LoopMerge{}, [U32.add(h, 3), U32.add(h, 2), 0]},
    Con{De.Raw{Sx.Opc.BranchConditional{}, [y, U32.add(h, 1), U32.add(h, 3)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 1)]}, rb}}}}
  Equal.trans(Bool, Va.Raws.are_valid(Rw.Exp.raws(t, ids, nt, rt), w), Va.Raws.are_valid(rt, w), Va.Raws.are_valid(rest, w),
    raws.valid.exp(t, ids, nt, rt, oids),
    Equal.trans(Bool, Va.Raws.are_valid(rb, w), Va.Raws.are_valid(rb2, w), Va.Raws.are_valid(rest, w),
      raws.valid.code(b, ids, nb, 0, 0, rb2, oids), raws.valid.code(c, ids, nc, 0, 0, r_end, oids)))

def raws.valid.consts(ks: List<&2, U32>, +n: U32, +rest: List<&2, De.Raw>, +w: Va.Whole) ->
  {Va.Raws.are_valid(Rw.Consts.raws(ks, n, rest), w) == Va.Raws.are_valid(rest, w) : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{_, more}:
      raws.valid.consts(more, U32.inc(n), rest, w)

def raws.valid.clear(m: Nat, +n: U32, +z: U32, +rest: List<&2, De.Raw>, +w: Va.Whole) ->
  {Va.Raws.are_valid(Rw.Clear.raws(m, n, z, rest), w) == Va.Raws.are_valid(rest, w) : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      raws.valid.clear(p, U32.inc(n), z, rest, w)

def head.env0.t6() -> {De.Env.type(Rw.head.env0(), 6) == Some{Tt.Ty.buffer()} : Maybe<&2, Sx.Ty>}:
  {==}

def head.env0.t7() -> {De.Env.type(Rw.head.env0(), 7) == Some{Sx.Ty{7, Sx.Shape.pointer{Sx.Storage.input{}, Tt.Ty.three()}}} : Maybe<&2, Sx.Ty>}:
  {==}

def head.env0.t8() -> {De.Env.type(Rw.head.env0(), 8) == Some{Sx.Ty{8, Sx.Shape.pointer{Sx.Storage.buffer{}, Tt.Ty.buffer()}}} : Maybe<&2, Sx.Ty>}:
  {==}

def head.env0.t10() -> {De.Env.type(Rw.head.env0(), 10) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>}:
  {==}

def head.env0.t11() -> {De.Env.type(Rw.head.env0(), 11) == Some{Tt.Ty.main()} : Maybe<&2, Sx.Ty>}:
  {==}

def raws.valid.var10(+id: U32, +rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>) ->
  {Va.Raws.are_valid(Con{De.Raw{Sx.Opc.Variable{}, [10, id, 7]}, rest}, Va.Whole{66816, Rw.Env0(), oids, 13}) ==
   Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) : Bool}:
  +e10 : {De.Env.type(Rw.Env0(), 10) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>} =
    Equal.trans(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), 10), De.Env.type(Rw.head.env0(), 10), Some{Tt.Ty.to_var()}, env0.type(10), head.env0.t10())
  %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), 10), Some{Tt.Ty.to_var()}, e10) :
    {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, x => U32.is_eq(Va.Shape.pointer_class(Sx.Ty.shape(x)), 7), _)),
      Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13})) == Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) : Bool}
  {==}

def raws.valid.vars(m: Nat, +n: U32, +rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>) ->
  {Va.Raws.are_valid(Rw.Vars.raws(m, n, rest), Va.Whole{66816, Rw.Env0(), oids, 13}) ==
   Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) : Bool}:
  match m:
    case 0n:
      {==}
    case 1n++p:
      +w : Va.Whole = Va.Whole{66816, Rw.Env0(), oids, 13}
      Equal.trans(Bool, Va.Raws.are_valid(Con{De.Raw{Sx.Opc.Variable{}, [10, n, 7]}, Rw.Vars.raws(p, U32.inc(n), rest)}, w),
        Va.Raws.are_valid(Rw.Vars.raws(p, U32.inc(n), rest), w), Va.Raws.are_valid(rest, w),
        raws.valid.var10(n, Rw.Vars.raws(p, U32.inc(n), rest), oids), raws.valid.vars(p, U32.inc(n), rest, oids))

def raws.valid.fn13(+rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>) ->
  {Va.Raws.are_valid(Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, rest}, Va.Whole{66816, Rw.Env0(), oids, 13}) ==
   Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) : Bool}:
  +e11 : {De.Env.type(Rw.Env0(), 11) == Some{Tt.Ty.main()} : Maybe<&2, Sx.Ty>} =
    Equal.trans(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), 11), De.Env.type(Rw.head.env0(), 11), Some{Tt.Ty.main()}, env0.type(11), head.env0.t11())
  %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), 11), Some{Tt.Ty.main()}, e11) :
    {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, x => Va.Ty.gives(x, 1), _)),
      Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13})) == Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) : Bool}
  {==}

def raws.valid.globals(+rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>) ->
  {Va.Raws.are_valid(Rw.Globals.raws(rest), Va.Whole{66816, Rw.Env0(), oids, 13}) ==
   Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) : Bool}:
  +t7 : Sx.Ty = Sx.Ty{7, Sx.Shape.pointer{Sx.Storage.input{}, Tt.Ty.three()}}
  +t8 : Sx.Ty = Sx.Ty{8, Sx.Shape.pointer{Sx.Storage.buffer{}, Tt.Ty.buffer()}}
  +e7 : {De.Env.type(Rw.Env0(), 7) == Some{t7} : Maybe<&2, Sx.Ty>} = Equal.trans(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), 7), De.Env.type(Rw.head.env0(), 7), Some{t7}, env0.type(7), head.env0.t7())
  +e8 : {De.Env.type(Rw.Env0(), 8) == Some{t8} : Maybe<&2, Sx.Ty>} = Equal.trans(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), 8), De.Env.type(Rw.head.env0(), 8), Some{t8}, env0.type(8), head.env0.t8())
  +w : Va.Whole = Va.Whole{66816, Rw.Env0(), oids, 13}
  %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), 7), Some{t7}, e7) :
    {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, x => U32.is_eq(Va.Shape.pointer_class(Sx.Ty.shape(x)), 1), _)),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, x => U32.is_eq(Va.Shape.pointer_class(Sx.Ty.shape(x)), 2), De.Env.type(Rw.Env0(), 8))),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, x => U32.is_eq(Va.Shape.pointer_class(Sx.Ty.shape(x)), 2), De.Env.type(Rw.Env0(), 8))),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, x => U32.is_eq(Va.Shape.pointer_class(Sx.Ty.shape(x)), 2), De.Env.type(Rw.Env0(), 8))),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, x => U32.is_eq(Va.Shape.pointer_class(Sx.Ty.shape(x)), 2), De.Env.type(Rw.Env0(), 8))), Va.Raws.are_valid(rest, w)))))) == Va.Raws.are_valid(rest, w) : Bool}
  %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), 8), Some{t8}, e8) :
    {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, x => U32.is_eq(Va.Shape.pointer_class(Sx.Ty.shape(x)), 2), _)),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, x => U32.is_eq(Va.Shape.pointer_class(Sx.Ty.shape(x)), 2), _)),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, x => U32.is_eq(Va.Shape.pointer_class(Sx.Ty.shape(x)), 2), _)),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, x => U32.is_eq(Va.Shape.pointer_class(Sx.Ty.shape(x)), 2), _)), Va.Raws.are_valid(rest, w))))) == Va.Raws.are_valid(rest, w) : Bool}
  {==}

def raw.valid.step(+o: Sx.Opc, +xs: List<&2, U32>, +rest: List<&2, De.Raw>, +w: Va.Whole, h: {Va.Raw.is_valid(o, xs, w) == True{} : Bool}) ->
  {Va.Raws.are_valid(Con{De.Raw{o, xs}, rest}, w) == Va.Raws.are_valid(rest, w) : Bool}:
  %Equal.sym(Bool, Va.Raw.is_valid(o, xs, w), True{}, h) : {Bool.and(_, Va.Raws.are_valid(rest, w)) == Va.Raws.are_valid(rest, w) : Bool}
  {==}

def raw.valid.inner1(+x: U32, +oids: Tr.Tree<Sx.Opc>, h2: {De.Env.has(Rw.head.env0(), x, 2) == False{} : Bool}, h3: {De.Env.has(Rw.head.env0(), x, 3) == False{} : Bool}) ->
  {Va.Whole.are_inner([x], Va.Whole{66816, Rw.Env0(), oids, 13}) == True{} : Bool}:
  +e2 : {De.Env.has(Rw.Env0(), x, 2) == False{} : Bool} = Equal.trans(Bool, De.Env.has(Rw.Env0(), x, 2), De.Env.has(Rw.head.env0(), x, 2), False{}, env0.has(x, 2), h2)
  +e3 : {De.Env.has(Rw.Env0(), x, 3) == False{} : Bool} = Equal.trans(Bool, De.Env.has(Rw.Env0(), x, 3), De.Env.has(Rw.head.env0(), x, 3), False{}, env0.has(x, 3), h3)
  %Equal.sym(Bool, De.Env.has(Rw.Env0(), x, 2), False{}, e2) : {Bool.and(Bool.and(Bool.not(_), Bool.not(De.Env.has(Rw.Env0(), x, 3))), True{}) == True{} : Bool}
  %Equal.sym(Bool, De.Env.has(Rw.Env0(), x, 3), False{}, e3) : {Bool.and(Bool.not(_), True{}) == True{} : Bool}
  {==}

def raws.valid.head(+rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>, mk: MakersOk(oids)) ->
  {Va.Raws.are_valid(Rw.Head.raws(rest), Va.Whole{66816, Rw.Env0(), oids, 13}) ==
   Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) : Bool}:
  match mk:
    case Tuple{g5, Tuple{g6, Tuple{g12, Tuple{g14, Tuple{g15, Tuple{g16, g17}}}}}}:
      +w : Va.Whole = Va.Whole{66816, Rw.Env0(), oids, 13}
      +e6 : {De.Env.type(Rw.Env0(), 6) == Some{Tt.Ty.buffer()} : Maybe<&2, Sx.Ty>} =
        Equal.trans(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), 6), De.Env.type(Rw.head.env0(), 6), Some{Tt.Ty.buffer()}, env0.type(6), head.env0.t6())
      +hi1 = raw.valid.inner1(1, oids, {==}, {==})
      +hi3 = raw.valid.inner1(3, oids, {==}, {==})
      +hi4 = raw.valid.inner1(4, oids, {==}, {==})
      +hi5 = raw.valid.inner1(5, oids, {==}, {==})
      +r_types : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.TypeRuntimeArray{}, [5, 3]}, Con{De.Raw{Sx.Opc.TypeStruct{}, [6, 5]},
        Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]}, Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]},
        Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]}, Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}}}}}}
      +h_types : {Va.Raws.are_valid(r_types, w) == Va.Raws.are_valid(rest, w) : Bool} =
        Equal.trans(Bool, Va.Raws.are_valid(r_types, w),
          Va.Raws.are_valid(Con{De.Raw{Sx.Opc.TypeStruct{}, [6, 5]}, Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]}, Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]},
            Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]}, Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}}}}}, w),
          Va.Raws.are_valid(rest, w),
          raw.valid.step(Sx.Opc.TypeRuntimeArray{}, [5, 3], Con{De.Raw{Sx.Opc.TypeStruct{}, [6, 5]}, Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]}, Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]},
            Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]}, Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}}}}}, w, hi3),
          Equal.trans(Bool, Va.Raws.are_valid(Con{De.Raw{Sx.Opc.TypeStruct{}, [6, 5]}, Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]}, Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]},
            Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]}, Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}}}}}, w),
            Va.Raws.are_valid(Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]}, Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]},
              Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]}, Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}}}}, w),
            Va.Raws.are_valid(rest, w),
            raw.valid.step(Sx.Opc.TypeStruct{}, [6, 5], Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]}, Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]},
              Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]}, Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}}}}, w, hi5),
            Equal.trans(Bool, Va.Raws.are_valid(Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]}, Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]},
              Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]}, Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}}}}, w),
              Va.Raws.are_valid(Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}, w),
              Va.Raws.are_valid(rest, w),
              raw.valid.step(Sx.Opc.TypePointer{}, [7, 1, 4], Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]},
                Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]}, Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}}}, w, hi4),
              Equal.trans(Bool, Va.Raws.are_valid(Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}, w),
                Va.Raws.are_valid(Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}, w), Va.Raws.are_valid(rest, w),
                raw.valid.step(Sx.Opc.TypePointer{}, [10, 7, 3], Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}, w, hi3),
                raw.valid.step(Sx.Opc.TypeFunction{}, [11, 1], rest, w, hi1)))))
      %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, oids, 12), Some{Sx.Opc.Variable{}}, g12) :
        {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([28], p, 11), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([4], p, 6), Tr.Tree.get(Sx.Opc, oids, 5))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits(Nil{}, p, 2), Tr.Tree.get(Sx.Opc, oids, 6))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, t => Nat.is_lt(0n, Va.Ty.members(t)), De.Env.type(Rw.Env0(), 6))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 14))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 33), Tr.Tree.get(Sx.Opc, oids, 14))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 15))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([1], p, 33), Tr.Tree.get(Sx.Opc, oids, 15))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([2], p, 33), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 17))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([3], p, 33), Tr.Tree.get(Sx.Opc, oids, 17))), Va.Raws.are_valid(r_types, w))))))))))))) == Va.Raws.are_valid(rest, w) : Bool}
      %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, oids, 5), Some{Sx.Opc.TypeRuntimeArray{}}, g5) :
        {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([4], p, 6), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits(Nil{}, p, 2), Tr.Tree.get(Sx.Opc, oids, 6))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, t => Nat.is_lt(0n, Va.Ty.members(t)), De.Env.type(Rw.Env0(), 6))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 14))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 33), Tr.Tree.get(Sx.Opc, oids, 14))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 15))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([1], p, 33), Tr.Tree.get(Sx.Opc, oids, 15))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([2], p, 33), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 17))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([3], p, 33), Tr.Tree.get(Sx.Opc, oids, 17))), Va.Raws.are_valid(r_types, w)))))))))))) == Va.Raws.are_valid(rest, w) : Bool}
      %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, oids, 6), Some{Sx.Opc.TypeStruct{}}, g6) :
        {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits(Nil{}, p, 2), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, t => Nat.is_lt(0n, Va.Ty.members(t)), De.Env.type(Rw.Env0(), 6))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 14))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 33), Tr.Tree.get(Sx.Opc, oids, 14))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 15))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([1], p, 33), Tr.Tree.get(Sx.Opc, oids, 15))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([2], p, 33), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 17))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([3], p, 33), Tr.Tree.get(Sx.Opc, oids, 17))), Va.Raws.are_valid(r_types, w))))))))))) == Va.Raws.are_valid(rest, w) : Bool}
      %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), 6), Some{Tt.Ty.buffer()}, e6) :
        {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, t => Nat.is_lt(0n, Va.Ty.members(t)), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 14))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 33), Tr.Tree.get(Sx.Opc, oids, 14))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 15))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([1], p, 33), Tr.Tree.get(Sx.Opc, oids, 15))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([2], p, 33), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 17))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([3], p, 33), Tr.Tree.get(Sx.Opc, oids, 17))), Va.Raws.are_valid(r_types, w)))))))))) == Va.Raws.are_valid(rest, w) : Bool}
      %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, oids, 14), Some{Sx.Opc.Variable{}}, g14) :
        {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 33), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 15))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([1], p, 33), Tr.Tree.get(Sx.Opc, oids, 15))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([2], p, 33), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 17))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([3], p, 33), Tr.Tree.get(Sx.Opc, oids, 17))), Va.Raws.are_valid(r_types, w))))))))) == Va.Raws.are_valid(rest, w) : Bool}
      %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, oids, 15), Some{Sx.Opc.Variable{}}, g15) :
        {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([1], p, 33), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([2], p, 33), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 17))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([3], p, 33), Tr.Tree.get(Sx.Opc, oids, 17))), Va.Raws.are_valid(r_types, w))))))) == Va.Raws.are_valid(rest, w) : Bool}
      %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, oids, 16), Some{Sx.Opc.Variable{}}, g16) :
        {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([2], p, 33), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 17))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([3], p, 33), Tr.Tree.get(Sx.Opc, oids, 17))), Va.Raws.are_valid(r_types, w))))) == Va.Raws.are_valid(rest, w) : Bool}
      %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, oids, 17), Some{Sx.Opc.Variable{}}, g17) :
        {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([3], p, 33), _)), Va.Raws.are_valid(r_types, w))) == Va.Raws.are_valid(rest, w) : Bool}
      h_types

def main.raws.eq(+n: Nat, +v0: U32, +c0: U32, +na: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code,
  en: {n == 28n : Nat}, ev: {v0 == 92 : U32}, ec: {c0 == 18 : U32}, ena: {na == 121 : U32}) ->
  {Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]},
     Con{De.Raw{Sx.Opc.Label{}, [120]},
       Rw.Vars.raws(n, v0, Rw.Clear.raws(n, v0, c0,
         Rw.Code.raws(a, Ks.Ids0(), na, 0, 0,
           Rw.Loop.raws(Tt.Code.next(a, na), t, b, c, Ks.Ids0(), Nil{}))))}} ==
   Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]},
     Con{De.Raw{Sx.Opc.Label{}, [120]},
       Rw.Vars.raws(28n, 92, Rw.Clear.raws(28n, 92, 18,
         Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0,
           Rw.Loop.raws(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{}))))}} : List<&2, De.Raw>}:
  %en :
    {Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]},
       Con{De.Raw{Sx.Opc.Label{}, [120]},
         Rw.Vars.raws(n, v0, Rw.Clear.raws(n, v0, c0,
           Rw.Code.raws(a, Ks.Ids0(), na, 0, 0,
             Rw.Loop.raws(Tt.Code.next(a, na), t, b, c, Ks.Ids0(), Nil{}))))}} ==
     Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]},
       Con{De.Raw{Sx.Opc.Label{}, [120]},
         Rw.Vars.raws(_, 92, Rw.Clear.raws(_, 92, 18,
           Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0,
             Rw.Loop.raws(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{}))))}} : List<&2, De.Raw>}
  %ev :
    {Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]},
       Con{De.Raw{Sx.Opc.Label{}, [120]},
         Rw.Vars.raws(n, v0, Rw.Clear.raws(n, v0, c0,
           Rw.Code.raws(a, Ks.Ids0(), na, 0, 0,
             Rw.Loop.raws(Tt.Code.next(a, na), t, b, c, Ks.Ids0(), Nil{}))))}} ==
     Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]},
       Con{De.Raw{Sx.Opc.Label{}, [120]},
         Rw.Vars.raws(n, _, Rw.Clear.raws(n, _, 18,
           Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0,
             Rw.Loop.raws(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{}))))}} : List<&2, De.Raw>}
  %ec :
    {Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]},
       Con{De.Raw{Sx.Opc.Label{}, [120]},
         Rw.Vars.raws(n, v0, Rw.Clear.raws(n, v0, c0,
           Rw.Code.raws(a, Ks.Ids0(), na, 0, 0,
             Rw.Loop.raws(Tt.Code.next(a, na), t, b, c, Ks.Ids0(), Nil{}))))}} ==
     Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]},
       Con{De.Raw{Sx.Opc.Label{}, [120]},
         Rw.Vars.raws(n, v0, Rw.Clear.raws(n, v0, _,
           Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0,
             Rw.Loop.raws(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{}))))}} : List<&2, De.Raw>}
  %ena :
    {Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]},
       Con{De.Raw{Sx.Opc.Label{}, [120]},
         Rw.Vars.raws(n, v0, Rw.Clear.raws(n, v0, c0,
           Rw.Code.raws(a, Ks.Ids0(), na, 0, 0,
             Rw.Loop.raws(Tt.Code.next(a, na), t, b, c, Ks.Ids0(), Nil{}))))}} ==
     Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]},
       Con{De.Raw{Sx.Opc.Label{}, [120]},
         Rw.Vars.raws(n, v0, Rw.Clear.raws(n, v0, c0,
           Rw.Code.raws(a, Ks.Ids0(), _, 0, 0,
             Rw.Loop.raws(Tt.Code.next(a, _), t, b, c, Ks.Ids0(), Nil{}))))}} : List<&2, De.Raw>}
  {==}

def main.raws.open(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) ->
  {Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{}) ==
   Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]},
     Con{De.Raw{Sx.Opc.Label{}, [120]},
       Rw.Vars.raws(28n, 92, Rw.Clear.raws(28n, 92, 18,
         Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0,
           Rw.Loop.raws(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{}))))}} : List<&2, De.Raw>}:
  main.raws.eq(U32.to_nat(Ma.Vars.count()), Sh.Ids.var(Ks.Ids0(), 0), Sh.Ids.const(Ks.Ids0(), 0), U32.inc(120),
    a, t, b, c, {==}, {==}, {==}, {==})

def raws.valid.label(+id: U32, +rest: List<&2, De.Raw>, +w: Va.Whole) ->
  {Va.Raws.are_valid(Con{De.Raw{Sx.Opc.Label{}, [id]}, rest}, w) == Va.Raws.are_valid(rest, w) : Bool}:
  {==}

def raws.valid.chain(+w: Va.Whole,
  +rs: List<&2, De.Raw>, +r_hd: List<&2, De.Raw>, +r_co: List<&2, De.Raw>,
  +r_gl: List<&2, De.Raw>, +r_mr: List<&2, De.Raw>, +r_fn: List<&2, De.Raw>,
  +r_l120: List<&2, De.Raw>, +r_v: List<&2, De.Raw>, +r_cl: List<&2, De.Raw>,
  +r_a: List<&2, De.Raw>, +r_loop: List<&2, De.Raw>,
  e_open: {rs == r_hd : List<&2, De.Raw>},
  h_hd: {Va.Raws.are_valid(r_hd, w) == Va.Raws.are_valid(r_co, w) : Bool},
  h_co: {Va.Raws.are_valid(r_co, w) == Va.Raws.are_valid(r_gl, w) : Bool},
  h_gl: {Va.Raws.are_valid(r_gl, w) == Va.Raws.are_valid(r_mr, w) : Bool},
  e_mr: {r_mr == r_fn : List<&2, De.Raw>},
  h_fn: {Va.Raws.are_valid(r_fn, w) == Va.Raws.are_valid(r_l120, w) : Bool},
  h_l120: {Va.Raws.are_valid(r_l120, w) == Va.Raws.are_valid(r_v, w) : Bool},
  h_v: {Va.Raws.are_valid(r_v, w) == Va.Raws.are_valid(r_cl, w) : Bool},
  h_cl: {Va.Raws.are_valid(r_cl, w) == Va.Raws.are_valid(r_a, w) : Bool},
  h_a: {Va.Raws.are_valid(r_a, w) == Va.Raws.are_valid(r_loop, w) : Bool},
  h_loop: {Va.Raws.are_valid(r_loop, w) == Va.Raws.are_valid(Nil{}, w) : Bool}) ->
  {Va.Raws.are_valid(rs, w) == True{} : Bool}:
  %Equal.sym(List<&2, De.Raw>, rs, r_hd, e_open) : {Va.Raws.are_valid(_, w) == True{} : Bool}
  %Equal.sym(Bool, Va.Raws.are_valid(r_hd, w), Va.Raws.are_valid(r_co, w), h_hd) : {_ == True{} : Bool}
  %Equal.sym(Bool, Va.Raws.are_valid(r_co, w), Va.Raws.are_valid(r_gl, w), h_co) : {_ == True{} : Bool}
  %Equal.sym(Bool, Va.Raws.are_valid(r_gl, w), Va.Raws.are_valid(r_mr, w), h_gl) : {_ == True{} : Bool}
  %Equal.sym(List<&2, De.Raw>, r_mr, r_fn, e_mr) : {Va.Raws.are_valid(_, w) == True{} : Bool}
  %Equal.sym(Bool, Va.Raws.are_valid(r_fn, w), Va.Raws.are_valid(r_l120, w), h_fn) : {_ == True{} : Bool}
  %Equal.sym(Bool, Va.Raws.are_valid(r_l120, w), Va.Raws.are_valid(r_v, w), h_l120) : {_ == True{} : Bool}
  %Equal.sym(Bool, Va.Raws.are_valid(r_v, w), Va.Raws.are_valid(r_cl, w), h_v) : {_ == True{} : Bool}
  %Equal.sym(Bool, Va.Raws.are_valid(r_cl, w), Va.Raws.are_valid(r_a, w), h_cl) : {_ == True{} : Bool}
  %Equal.sym(Bool, Va.Raws.are_valid(r_a, w), Va.Raws.are_valid(r_loop, w), h_a) : {_ == True{} : Bool}
  %Equal.sym(Bool, Va.Raws.are_valid(r_loop, w), Va.Raws.are_valid(Nil{}, w), h_loop) : {_ == True{} : Bool}
  {==}

def raws.valid.shader(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +oids: Tr.Tree<Sx.Opc>, mk: MakersOk(oids)) ->
  {Va.Raws.are_valid(Rw.Shader.raws(a, t, b, c), Va.Whole{66816, Rw.Env0(), oids, 13}) == True{} : Bool}:
  raws.valid.chain(
    Va.Whole{66816, Rw.Env0(), oids, 13},
    Rw.Shader.raws(a, t, b, c),
    Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{})))),
    Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{}))),
    Rw.Globals.raws(Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{})),
    Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{}),
    Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, Con{De.Raw{Sx.Opc.Label{}, [120]}, Rw.Vars.raws(28n, 92, Rw.Clear.raws(28n, 92, 18, Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0, Rw.Loop.raws(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{}))))}},
    Con{De.Raw{Sx.Opc.Label{}, [120]}, Rw.Vars.raws(28n, 92, Rw.Clear.raws(28n, 92, 18, Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0, Rw.Loop.raws(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{}))))},
    Rw.Vars.raws(28n, 92, Rw.Clear.raws(28n, 92, 18, Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0, Rw.Loop.raws(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{})))),
    Rw.Clear.raws(28n, 92, 18, Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0, Rw.Loop.raws(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{}))),
    Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0, Rw.Loop.raws(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{})),
    Rw.Loop.raws(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{}),
    Tf.shader.raws.open(a, t, b, c),
    raws.valid.head(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{}))), oids, mk),
    raws.valid.consts(Ks.KS(), 18, Rw.Globals.raws(Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{})), Va.Whole{66816, Rw.Env0(), oids, 13}),
    raws.valid.globals(Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{}), oids),
    main.raws.open(a, t, b, c),
    raws.valid.fn13(Con{De.Raw{Sx.Opc.Label{}, [120]}, Rw.Vars.raws(28n, 92, Rw.Clear.raws(28n, 92, 18, Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0, Rw.Loop.raws(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{}))))}, oids),
    raws.valid.label(120, Rw.Vars.raws(28n, 92, Rw.Clear.raws(28n, 92, 18, Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0, Rw.Loop.raws(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{})))), Va.Whole{66816, Rw.Env0(), oids, 13}),
    raws.valid.vars(28n, 92, Rw.Clear.raws(28n, 92, 18, Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0, Rw.Loop.raws(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{}))), oids),
    raws.valid.clear(28n, 92, 18, Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0, Rw.Loop.raws(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{})), Va.Whole{66816, Rw.Env0(), oids, 13}),
    raws.valid.code(a, Ks.Ids0(), 121, 0, 0, Rw.Loop.raws(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{}), oids),
    raws.valid.loop(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{}, oids))

# Part 3: Capabilities, types, modes, and globals
# -----------------------------------------------

def raws.caps(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) ->
  {Va.Raws.capabilities(Rw.Shader.raws(a, t, b, c)) == [1, 5345] : List<&2, U32>}:
  %Equal.sym(List<&2, De.Raw>, Rw.Shader.raws(a, t, b, c), Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{})))), Tf.shader.raws.open(a, t, b, c)) :
    {Va.Raws.capabilities(_) == [1, 5345] : List<&2, U32>}
  {==}

def head.env0.types.ok() ->
  {Bool.and(Va.Types.are_valid(Va.Env.types_list(Rw.head.env0())), Bool.and(Bool.or(Bool.not(Va.Types.have_wide(Va.Env.types_list(Rw.head.env0()))), Va.Numbers.has([1, 5345], 11)), Va.Decos.are_valid(Va.Env.decorations(Rw.head.env0())))) == True{} : Bool}:
  {==}

def whole.has_types(+oids: Tr.Tree<Sx.Opc>) ->
  {Va.Whole.has_types(Va.Whole{66816, Rw.Env0(), oids, 13}, [1, 5345], Va.Env.types_list(Rw.Env0())) == True{} : Bool}:
  %Equal.sym(List<&2, Sx.Ty>, Va.Env.types_list(Rw.Env0()), Va.Env.types_list(Rw.head.env0()), env0.tlist()) :
    {Bool.and(Va.Types.are_valid(_), Bool.and(Bool.or(Bool.not(Va.Types.have_wide(_)), Va.Numbers.has([1, 5345], 11)), Va.Decos.are_valid(Va.Env.decorations(Rw.Env0())))) == True{} : Bool}
  %Equal.sym(Tr.Tree<List<&2, De.Deco>>, Va.Env.decorations(Rw.Env0()), Va.Env.decorations(Rw.head.env0()), env0.decos()) :
    {Bool.and(Va.Types.are_valid(Va.Env.types_list(Rw.head.env0())), Bool.and(Bool.or(Bool.not(Va.Types.have_wide(Va.Env.types_list(Rw.head.env0()))), Va.Numbers.has([1, 5345], 11)), Va.Decos.are_valid(_))) == True{} : Bool}
  head.env0.types.ok()

def head.env0.modes.ok() ->
  {Bool.and(Nat.is_eq(List.length(&2, De.Entry, De.Env.entries(Rw.head.env0())), 1n),
   Bool.and(Va.Modes.are_valid(De.Env.modes(Rw.head.env0()), 13, [1, 5345]),
            Va.Numbers.are_distinct(Va.Modes.kinds(De.Env.modes(Rw.head.env0()))))) == True{} : Bool}:
  {==}

def whole.has_modes(+oids: Tr.Tree<Sx.Opc>) ->
  {Va.Whole.has_modes(Va.Whole{66816, Rw.Env0(), oids, 13}, 13, [1, 5345], Sx.Three{1, 1, 1}) == True{} : Bool}:
  %Equal.sym(Bool, De.Env.vulkan(Rw.Env0()), True{}, env0.vulkan()) :
    {Bool.and(Bool.not(Bool.xor(True{}, _)),
     Bool.and(Nat.is_eq(List.length(&2, De.Entry, De.Env.entries(Rw.Env0())), 1n),
     Bool.and(Va.Modes.are_valid(De.Env.modes(Rw.Env0()), 13, [1, 5345]),
              Va.Numbers.are_distinct(Va.Modes.kinds(De.Env.modes(Rw.Env0())))))) == True{} : Bool}
  %Equal.sym(List<&2, De.Entry>, De.Env.entries(Rw.Env0()), De.Env.entries(Rw.head.env0()), Tf.env0.entries()) :
    {Bool.and(Nat.is_eq(List.length(&2, De.Entry, _), 1n),
     Bool.and(Va.Modes.are_valid(De.Env.modes(Rw.Env0()), 13, [1, 5345]),
              Va.Numbers.are_distinct(Va.Modes.kinds(De.Env.modes(Rw.Env0()))))) == True{} : Bool}
  %Equal.sym(List<&2, De.Mode>, De.Env.modes(Rw.Env0()), De.Env.modes(Rw.head.env0()), Tf.env0.modes()) :
    {Bool.and(Nat.is_eq(List.length(&2, De.Entry, De.Env.entries(Rw.head.env0())), 1n),
     Bool.and(Va.Modes.are_valid(_, 13, [1, 5345]),
              Va.Numbers.are_distinct(Va.Modes.kinds(_)))) == True{} : Bool}
  head.env0.modes.ok()

def head.env0.globals.ok() ->
  {Va.Whole.has_globals(Va.Whole{66816, Rw.head.env0(), Tr.Tree.none{}, 13}, Tt.Globals()) == True{} : Bool}:
  {==}

def whole.has_globals(+oids: Tr.Tree<Sx.Opc>) ->
  {Va.Whole.has_globals(Va.Whole{66816, Rw.Env0(), oids, 13}, Tt.Globals()) == True{} : Bool}:
  %Equal.sym(Maybe<&2, U32>, De.Env.number(Rw.Env0(), 17, None{}, 34), De.Env.number(Rw.head.env0(), 17, None{}, 34), env0.num(17, None{}, 34)) :
    {Bool.and(Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), _)), Bool.and(De.Env.has(Rw.Env0(), 6, 2),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.Env0(), 16, None{}, 34))), Bool.and(De.Env.has(Rw.Env0(), 6, 2),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.Env0(), 15, None{}, 34))), Bool.and(De.Env.has(Rw.Env0(), 6, 2),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.Env0(), 14, None{}, 34))), Bool.and(De.Env.has(Rw.Env0(), 6, 2),
              Bool.not(De.Env.has(Rw.Env0(), 12, 34)))))))))),
     Va.Numbers.are_all([17, 16, 15, 14, 12], Va.Entries.ids(De.Env.entries(Rw.Env0())))) == True{} : Bool}
  %Equal.sym(Maybe<&2, U32>, De.Env.number(Rw.Env0(), 16, None{}, 34), De.Env.number(Rw.head.env0(), 16, None{}, 34), env0.num(16, None{}, 34)) :
    {Bool.and(Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.head.env0(), 17, None{}, 34))), Bool.and(De.Env.has(Rw.Env0(), 6, 2),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), _)), Bool.and(De.Env.has(Rw.Env0(), 6, 2),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.Env0(), 15, None{}, 34))), Bool.and(De.Env.has(Rw.Env0(), 6, 2),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.Env0(), 14, None{}, 34))), Bool.and(De.Env.has(Rw.Env0(), 6, 2),
              Bool.not(De.Env.has(Rw.Env0(), 12, 34)))))))))),
     Va.Numbers.are_all([17, 16, 15, 14, 12], Va.Entries.ids(De.Env.entries(Rw.Env0())))) == True{} : Bool}
  %Equal.sym(Maybe<&2, U32>, De.Env.number(Rw.Env0(), 15, None{}, 34), De.Env.number(Rw.head.env0(), 15, None{}, 34), env0.num(15, None{}, 34)) :
    {Bool.and(Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.head.env0(), 17, None{}, 34))), Bool.and(De.Env.has(Rw.Env0(), 6, 2),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.head.env0(), 16, None{}, 34))), Bool.and(De.Env.has(Rw.Env0(), 6, 2),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), _)), Bool.and(De.Env.has(Rw.Env0(), 6, 2),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.Env0(), 14, None{}, 34))), Bool.and(De.Env.has(Rw.Env0(), 6, 2),
              Bool.not(De.Env.has(Rw.Env0(), 12, 34)))))))))),
     Va.Numbers.are_all([17, 16, 15, 14, 12], Va.Entries.ids(De.Env.entries(Rw.Env0())))) == True{} : Bool}
  %Equal.sym(Maybe<&2, U32>, De.Env.number(Rw.Env0(), 14, None{}, 34), De.Env.number(Rw.head.env0(), 14, None{}, 34), env0.num(14, None{}, 34)) :
    {Bool.and(Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.head.env0(), 17, None{}, 34))), Bool.and(De.Env.has(Rw.Env0(), 6, 2),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.head.env0(), 16, None{}, 34))), Bool.and(De.Env.has(Rw.Env0(), 6, 2),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.head.env0(), 15, None{}, 34))), Bool.and(De.Env.has(Rw.Env0(), 6, 2),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), _)), Bool.and(De.Env.has(Rw.Env0(), 6, 2),
              Bool.not(De.Env.has(Rw.Env0(), 12, 34)))))))))),
     Va.Numbers.are_all([17, 16, 15, 14, 12], Va.Entries.ids(De.Env.entries(Rw.Env0())))) == True{} : Bool}
  %Equal.sym(Bool, De.Env.has(Rw.Env0(), 6, 2), De.Env.has(Rw.head.env0(), 6, 2), env0.has(6, 2)) :
    {Bool.and(Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.head.env0(), 17, None{}, 34))), Bool.and(_,
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.head.env0(), 16, None{}, 34))), Bool.and(_,
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.head.env0(), 15, None{}, 34))), Bool.and(_,
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.head.env0(), 14, None{}, 34))), Bool.and(_,
              Bool.not(De.Env.has(Rw.Env0(), 12, 34)))))))))),
     Va.Numbers.are_all([17, 16, 15, 14, 12], Va.Entries.ids(De.Env.entries(Rw.Env0())))) == True{} : Bool}
  %Equal.sym(Bool, De.Env.has(Rw.Env0(), 12, 34), De.Env.has(Rw.head.env0(), 12, 34), env0.has(12, 34)) :
    {Bool.and(Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.head.env0(), 17, None{}, 34))), Bool.and(De.Env.has(Rw.head.env0(), 6, 2),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.head.env0(), 16, None{}, 34))), Bool.and(De.Env.has(Rw.head.env0(), 6, 2),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.head.env0(), 15, None{}, 34))), Bool.and(De.Env.has(Rw.head.env0(), 6, 2),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.head.env0(), 14, None{}, 34))), Bool.and(De.Env.has(Rw.head.env0(), 6, 2),
              Bool.not(_))))))))),
     Va.Numbers.are_all([17, 16, 15, 14, 12], Va.Entries.ids(De.Env.entries(Rw.Env0())))) == True{} : Bool}
  %Equal.sym(List<&2, De.Entry>, De.Env.entries(Rw.Env0()), De.Env.entries(Rw.head.env0()), Tf.env0.entries()) :
    {Bool.and(Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.head.env0(), 17, None{}, 34))), Bool.and(De.Env.has(Rw.head.env0(), 6, 2),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.head.env0(), 16, None{}, 34))), Bool.and(De.Env.has(Rw.head.env0(), 6, 2),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.head.env0(), 15, None{}, 34))), Bool.and(De.Env.has(Rw.head.env0(), 6, 2),
     Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), De.Env.number(Rw.head.env0(), 14, None{}, 34))), Bool.and(De.Env.has(Rw.head.env0(), 6, 2),
              Bool.not(De.Env.has(Rw.head.env0(), 12, 34)))))))))),
     Va.Numbers.are_all([17, 16, 15, 14, 12], Va.Entries.ids(_))) == True{} : Bool}
  head.env0.globals.ok()

# Part 4A: CodeOk / ExpOk on the machine shader
# ---------------------------------------------

def ExpOk(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{x}:
      Va.Numbers.has(Ks.KS(), x)
    case Sh.Exp.var{i}:
      U32.is_lt(i, 28)
    case Sh.Exp.at{b, i}:
      U32.is_lt(b, 4) && ExpOk(i)
    case Sh.Exp.op{_, x, y}:
      ExpOk(x) && ExpOk(y)
    case Sh.Exp.ones{x}:
      ExpOk(x)
    case Sh.Exp.pick{c, x, y}:
      Bool.and(ExpOk(c), Bool.and(ExpOk(x), ExpOk(y)))
    case Sh.Exp.lane{}:
      True{}

def CodeOk(c: Sh.Code, is_case: Bool) -> Bool:
  match c is_case:
    case Sh.Code.end{} _:
      True{}
    case Sh.Code.set{i, e, d} False{}:
      Bool.and(U32.is_lt(i, 28), Bool.and(ExpOk(e), CodeOk(d, False{})))
    case Sh.Code.put{b, i, e, d} False{}:
      Bool.and(U32.is_lt(b, 4), Bool.and(ExpOk(i), Bool.and(ExpOk(e), CodeOk(d, False{}))))
    case Sh.Code.if{t, a, b, d} False{}:
      Bool.and(ExpOk(t), Bool.and(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(d, False{}))))
    case Sh.Code.switch{e, +cs, d} False{}:
      Bool.and(ExpOk(e), Bool.and(Bool.not(Nat.is_eq(Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(d, False{}))))
    case Sh.Code.case{a, cs} True{}:
      Bool.and(CodeOk(a, False{}), CodeOk(cs, True{}))
    case _ _:
      False{}

def code.ok.seq(c: Sh.Code, +k: Sh.Code, +hc: {CodeOk(c, False{}) == True{} : Bool}, +hk: {CodeOk(k, False{}) == True{} : Bool}) ->
  {CodeOk(Ks.Seq(c, k), False{}) == True{} : Bool}:
  match c hc:
    case Sh.Code.end{} _:
      hk
    case Sh.Code.set{+i, +e, +d} +h0:
      +hi = K.and.l(U32.is_lt(i, 28), Bool.and(ExpOk(e), CodeOk(d, False{})), h0)
      +hed = K.and.r(U32.is_lt(i, 28), Bool.and(ExpOk(e), CodeOk(d, False{})), h0)
      Rw.and.both(U32.is_lt(i, 28), Bool.and(ExpOk(e), CodeOk(Ks.Seq(d, k), False{})), hi,
        Rw.and.both(ExpOk(e), CodeOk(Ks.Seq(d, k), False{}), K.and.l(ExpOk(e), CodeOk(d, False{}), hed),
          code.ok.seq(d, k, K.and.r(ExpOk(e), CodeOk(d, False{}), hed), hk)))
    case Sh.Code.put{+b, +i, +e, +d} +h0:
      +hb = K.and.l(U32.is_lt(b, 4), Bool.and(ExpOk(i), Bool.and(ExpOk(e), CodeOk(d, False{}))), h0)
      +hied = K.and.r(U32.is_lt(b, 4), Bool.and(ExpOk(i), Bool.and(ExpOk(e), CodeOk(d, False{}))), h0)
      +hi = K.and.l(ExpOk(i), Bool.and(ExpOk(e), CodeOk(d, False{})), hied)
      +hed = K.and.r(ExpOk(i), Bool.and(ExpOk(e), CodeOk(d, False{})), hied)
      Rw.and.both(U32.is_lt(b, 4), Bool.and(ExpOk(i), Bool.and(ExpOk(e), CodeOk(Ks.Seq(d, k), False{}))), hb,
        Rw.and.both(ExpOk(i), Bool.and(ExpOk(e), CodeOk(Ks.Seq(d, k), False{})), hi,
          Rw.and.both(ExpOk(e), CodeOk(Ks.Seq(d, k), False{}), K.and.l(ExpOk(e), CodeOk(d, False{}), hed),
            code.ok.seq(d, k, K.and.r(ExpOk(e), CodeOk(d, False{}), hed), hk))))
    case Sh.Code.if{+t, +a, +b, +d} +h0:
      +ht = K.and.l(ExpOk(t), Bool.and(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(d, False{}))), h0)
      +habd = K.and.r(ExpOk(t), Bool.and(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(d, False{}))), h0)
      +ha = K.and.l(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(d, False{})), habd)
      +hbd = K.and.r(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(d, False{})), habd)
      Rw.and.both(ExpOk(t), Bool.and(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(Ks.Seq(d, k), False{}))), ht,
        Rw.and.both(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(Ks.Seq(d, k), False{})), ha,
          Rw.and.both(CodeOk(b, False{}), CodeOk(Ks.Seq(d, k), False{}), K.and.l(CodeOk(b, False{}), CodeOk(d, False{}), hbd),
            code.ok.seq(d, k, K.and.r(CodeOk(b, False{}), CodeOk(d, False{}), hbd), hk))))
    case Sh.Code.switch{+e, +cs, +d} +h0:
      +he = K.and.l(ExpOk(e), Bool.and(Bool.not(Nat.is_eq(Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(d, False{}))), h0)
      +h1 = K.and.r(ExpOk(e), Bool.and(Bool.not(Nat.is_eq(Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(d, False{}))), h0)
      +hne = K.and.l(Bool.not(Nat.is_eq(Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(d, False{})), h1)
      +hcd = K.and.r(Bool.not(Nat.is_eq(Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(d, False{})), h1)
      Rw.and.both(ExpOk(e), Bool.and(Bool.not(Nat.is_eq(Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(Ks.Seq(d, k), False{}))), he,
        Rw.and.both(Bool.not(Nat.is_eq(Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(Ks.Seq(d, k), False{})), hne,
          Rw.and.both(CodeOk(cs, True{}), CodeOk(Ks.Seq(d, k), False{}), K.and.l(CodeOk(cs, True{}), CodeOk(d, False{}), hcd),
            code.ok.seq(d, k, K.and.r(CodeOk(cs, True{}), CodeOk(d, False{}), hcd), hk))))
    case Sh.Code.case{a, cs} h:
      K.ff({CodeOk(Ks.Seq(Sh.Code.case{a, cs}, k), False{}) == True{} : Bool}, h)

def code.ok.cases.app(xs: List<&2, Ma.Op>, +ys: List<&2, Ma.Op>,
  +hx: {CodeOk(Ma.Ops.cases(xs), True{}) == True{} : Bool}, +hy: {CodeOk(Ma.Ops.cases(ys), True{}) == True{} : Bool}) ->
  {CodeOk(Ma.Ops.cases(List.append(&2, Ma.Op, xs, ys)), True{}) == True{} : Bool}:
  match xs hx:
    case Nil{} _:
      hy
    case Con{+x, +rest} +h0:
      Rw.and.both(CodeOk(Ma.Op.code(x), False{}), CodeOk(Ma.Ops.cases(List.append(&2, Ma.Op, rest, ys)), True{}),
        K.and.l(CodeOk(Ma.Op.code(x), False{}), CodeOk(Ma.Ops.cases(rest), True{}), h0),
        code.ok.cases.app(rest, ys, K.and.r(CodeOk(Ma.Op.code(x), False{}), CodeOk(Ma.Ops.cases(rest), True{}), h0), hy))

def code.ok.a() -> {CodeOk(Ks.A(Ma.Machine.shader()), False{}) == True{} : Bool}:
  {==}

def exp.ok.t() -> {ExpOk(Ks.T(Ma.Machine.shader())) == True{} : Bool}:
  {==}

def code.ok.z() -> {CodeOk(Ks.Z(Ma.Machine.shader()), False{}) == True{} : Bool}:
  {==}

def code.ok.turn.head() -> {CodeOk(Ks.Turn.head(), False{}) == True{} : Bool}:
  {==}

def code.ok.o1() -> {CodeOk(Ma.Ops.cases(Ks.Ops1()), True{}) == True{} : Bool}:
  {==}

def code.ok.o2() -> {CodeOk(Ma.Ops.cases(Ks.Ops2()), True{}) == True{} : Bool}:
  {==}

def code.ok.o3() -> {CodeOk(Ma.Ops.cases(Ks.Ops3()), True{}) == True{} : Bool}:
  {==}

def code.ok.o4() -> {CodeOk(Ma.Ops.cases(Ks.Ops4()), True{}) == True{} : Bool}:
  {==}

def code.ok.fadd() -> {CodeOk(Ks.Fl.add(), False{}) == True{} : Bool}:
  {==}

def code.ok.ftimes() -> {CodeOk(Ks.Fl.times(), False{}) == True{} : Bool}:
  {==}

def code.ok.froot() -> {CodeOk(Ma.Float.root(), False{}) == True{} : Bool}:
  {==}

def code.ok.frest() -> {CodeOk(Ks.Fl.rest(), False{}) == True{} : Bool}:
  {==}

def code.ok.fgive() -> {CodeOk(Ma.Give(), False{}) == True{} : Bool}:
  {==}

def code.ok.given() -> {CodeOk(Ma.Given(), False{}) == True{} : Bool}:
  {==}

def code.ok.tail() -> {CodeOk(Ks.Turn.tail(), False{}) == True{} : Bool}:
  {==}

def code.ok.floats() -> {CodeOk(Ma.Floats(), False{}) == True{} : Bool}:
  %Equal.sym(Sh.Code, Ma.Floats(), Sh.Code.if{Ma.Until(1), Ks.Fl.add(), Ks.Fl.b2(), Ma.Give()}, Ks.floats.eq()) : {CodeOk(_, False{}) == True{} : Bool}
  +h3 : {CodeOk(Ks.Fl.b3(), False{}) == True{} : Bool} =
    Rw.and.both(ExpOk(Ma.Until(4)), Bool.and(CodeOk(Ma.Float.root(), False{}), Bool.and(CodeOk(Ks.Fl.rest(), False{}), True{})), {==},
      Rw.and.both(CodeOk(Ma.Float.root(), False{}), Bool.and(CodeOk(Ks.Fl.rest(), False{}), True{}), code.ok.froot(),
        Rw.and.both(CodeOk(Ks.Fl.rest(), False{}), True{}, code.ok.frest(), {==})))
  +h2 : {CodeOk(Ks.Fl.b2(), False{}) == True{} : Bool} =
    Rw.and.both(ExpOk(Ma.Until(3)), Bool.and(CodeOk(Ks.Fl.times(), False{}), Bool.and(CodeOk(Ks.Fl.b3(), False{}), True{})), {==},
      Rw.and.both(CodeOk(Ks.Fl.times(), False{}), Bool.and(CodeOk(Ks.Fl.b3(), False{}), True{}), code.ok.ftimes(),
        Rw.and.both(CodeOk(Ks.Fl.b3(), False{}), True{}, h3, {==})))
  Rw.and.both(ExpOk(Ma.Until(1)), Bool.and(CodeOk(Ks.Fl.add(), False{}), Bool.and(CodeOk(Ks.Fl.b2(), False{}), CodeOk(Ma.Give(), False{}))), {==},
    Rw.and.both(CodeOk(Ks.Fl.add(), False{}), Bool.and(CodeOk(Ks.Fl.b2(), False{}), CodeOk(Ma.Give(), False{})), code.ok.fadd(),
      Rw.and.both(CodeOk(Ks.Fl.b2(), False{}), CodeOk(Ma.Give(), False{}), h2, code.ok.fgive())))

def code.ok.tested() -> {CodeOk(Ma.Tested(Ks.Turn.tail()), False{}) == True{} : Bool}:
  %Equal.sym(Sh.Code, Ma.Tested(Ks.Turn.tail()), Sh.Code.if{Ks.Tested.e1(), Ks.Tested.b1(), Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()}, Ks.Turn.tail()}, Ks.tested.eq()) :
    {CodeOk(_, False{}) == True{} : Bool}
  +h2 : {CodeOk(Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()}, False{}) == True{} : Bool} =
    Rw.and.both(ExpOk(Ks.Tested.e2()), Bool.and(True{}, Bool.and(CodeOk(Ma.Floats(), False{}), CodeOk(Ma.Given(), False{}))), {==},
      Rw.and.both(True{}, Bool.and(CodeOk(Ma.Floats(), False{}), CodeOk(Ma.Given(), False{})), {==},
        Rw.and.both(CodeOk(Ma.Floats(), False{}), CodeOk(Ma.Given(), False{}), code.ok.floats(), code.ok.given())))
  Rw.and.both(ExpOk(Ks.Tested.e1()), Bool.and(CodeOk(Ks.Tested.b1(), False{}), Bool.and(CodeOk(Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()}, False{}), CodeOk(Ks.Turn.tail(), False{}))), {==},
    Rw.and.both(CodeOk(Ks.Tested.b1(), False{}), Bool.and(CodeOk(Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()}, False{}), CodeOk(Ks.Turn.tail(), False{})), {==},
      Rw.and.both(CodeOk(Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()}, False{}), CodeOk(Ks.Turn.tail(), False{}), h2, code.ok.tail())))

def code.ok.ops.all() -> {CodeOk(Ma.Ops.cases(Ma.Ops.all()), True{}) == True{} : Bool}:
  %Equal.sym(List<&2, Ma.Op>, Ma.Ops.all(), List.append(&2, Ma.Op, Ks.Ops1(), List.append(&2, Ma.Op, Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4()))), Ks.ops.split()) :
    {CodeOk(Ma.Ops.cases(_), True{}) == True{} : Bool}
  code.ok.cases.app(Ks.Ops1(), List.append(&2, Ma.Op, Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4())), code.ok.o1(),
    code.ok.cases.app(Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4()), code.ok.o2(),
      code.ok.cases.app(Ks.Ops3(), Ks.Ops4(), code.ok.o3(), code.ok.o4())))

def ops.cases.nonempty() -> {Bool.not(Nat.is_eq(Cases.len(Ma.Ops.cases(Ma.Ops.all())), 0n)) == True{} : Bool}:
  +e71 : {Cases.len(Ma.Ops.cases(Ma.Ops.all())) == 71n : Nat} =
    Equal.trans(Nat, Cases.len(Ma.Ops.cases(Ma.Ops.all())), K.len(Ma.Op, Ma.Ops.all()), 71n, cases.len.ops(Ma.Ops.all()), Rw.ops.all.len())
  %Equal.sym(Nat, Cases.len(Ma.Ops.cases(Ma.Ops.all())), 71n, e71) : {Bool.not(Nat.is_eq(_, 0n)) == True{} : Bool}
  {==}

def code.ok.b() -> {CodeOk(Ma.Turn(), False{}) == True{} : Bool}:
  %Equal.sym(Sh.Code, Ma.Turn(), Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), Ks.turn.split()) : {CodeOk(_, False{}) == True{} : Bool}
  code.ok.seq(Ks.Turn.head(), Ks.Turn.sw(), code.ok.turn.head(),
    Rw.and.both(ExpOk(Ma.And(Ma.V(Ma.Code()), Ma.K(127))), Bool.and(Bool.not(Nat.is_eq(Cases.len(Ma.Ops.cases(Ma.Ops.all())), 0n)), Bool.and(CodeOk(Ma.Ops.cases(Ma.Ops.all()), True{}), CodeOk(Ma.Tested(Ks.Turn.tail()), False{}))), {==},
      Rw.and.both(Bool.not(Nat.is_eq(Cases.len(Ma.Ops.cases(Ma.Ops.all())), 0n)), Bool.and(CodeOk(Ma.Ops.cases(Ma.Ops.all()), True{}), CodeOk(Ma.Tested(Ks.Turn.tail()), False{})), ops.cases.nonempty(),
        Rw.and.both(CodeOk(Ma.Ops.cases(Ma.Ops.all()), True{}), CodeOk(Ma.Tested(Ks.Turn.tail()), False{}), code.ok.ops.all(), code.ok.tested()))))

# Part 4B: Known0, AllTy, BaseVs, and expression ids
# --------------------------------------------------

def Ty.to_three() -> Sx.Ty:
  Sx.Ty{7, Sx.Shape.pointer{Sx.Storage.input{}, Tt.Ty.three()}}

def Ty.to_buf() -> Sx.Ty:
  Sx.Ty{8, Sx.Shape.pointer{Sx.Storage.buffer{}, Tt.Ty.buffer()}}

def Known0(+f0: Sx.Fun) -> Va.Known:
  Va.Known{Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Va.Funs.callees([f0], 0, Tr.Tree.none{}), 13, True{}}

def u32.fits(+u: U32) -> {N.fits(32n, U32.to_nat(u)) == True{} : Bool}:
  N.eq.fits(32n, U32.to_nat(u),
    Equal.trans(Nat, N.to(32n, N.from(32n, U32.to_nat(u))), U32.to_nat(U32.from_nat(U32.to_nat(u))), U32.to_nat(u),
      Equal.cong(U32, Nat, x => U32.to_nat(x), U32{N.from(32n, U32.to_nat(u))}, U32.from_nat(U32.to_nat(u)),
        Equal.sym(U32, U32.from_nat(U32.to_nat(u)), U32{N.from(32n, U32.to_nat(u))}, N.u32.from(U32.to_nat(u)))),
      Equal.cong(U32, Nat, x => U32.to_nat(x), U32.from_nat(U32.to_nat(u)), u, U321.back(u))))

def u32.lt.to_nat(+u: U32, +k: Nat, +fk: {N.fits(32n, k) == True{} : Bool}, h: {U32.is_lt(u, U.U(k)) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(u), k) == True{} : Bool}:
  +hu : {U32.is_lt(U.U(U32.to_nat(u)), U.U(k)) == True{} : Bool} = (%Equal.sym(U32, U.U(U32.to_nat(u)), u, U321.back(u)) : {U32.is_lt(_, U.U(k)) == True{} : Bool}; h)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(u), k), U32.is_lt(U.U(U32.to_nat(u)), U.U(k)), True{},
    Equal.sym(Bool, U32.is_lt(U.U(U32.to_nat(u)), U.U(k)), Nat.is_lt(U32.to_nat(u), k), U321.lt.nat(U32.to_nat(u), k, u32.fits(u), fk)), hu)

def u32.eq.refl(+u: U32) -> {U32.is_eq(u, u) == True{} : Bool}:
  %U321.back(u) : {U32.is_eq(_, _) == True{} : Bool}
  Equal.trans(Bool, U32.is_eq(U.U(U32.to_nat(u)), U.U(U32.to_nat(u))), Nat.is_eq(U32.to_nat(u), U32.to_nat(u)), True{},
    u32.eq.nat(U32.to_nat(u), U32.to_nat(u), u32.fits(u), u32.fits(u)), K.eq.refl(U32.to_nat(u)))

def consts.of.below(ks: List<&2, U32>, +lo: Nat, +acc: Tr.Tree<Sx.Const>, +k: Nat,
  +hf: {N.fits(32n, Nat.add(lo, K.len(U32, ks))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +hlt: {Nat.is_lt(k, lo) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Const, Tt.Consts.of(ks, U.U(lo), acc), U.U(k)) == Tr.Tree.get(Sx.Const, acc, U.U(k)) : Maybe<&2, Sx.Const>}:
  match ks:
    case Nil{}:
      {==}
    case Con{U32{+w}, +more}:
      +flo = N.fits.le(32n, lo, Nat.add(lo, 1n+K.len(U32, more)), K.le.add(lo, 1n+K.len(U32, more)), hf)
      +hf2 : {N.fits(32n, Nat.add(1n+lo, K.len(U32, more))) == True{} : Bool} = (%K.add.succ(lo, K.len(U32, more)) : {N.fits(32n, _) == True{} : Bool}; hf)
      +acc1 = Tr.Tree.set(Sx.Const, acc, U.U(lo), Sx.Const{Tt.Ty.word(), Sx.Val.w32{w}})
      Equal.trans(Maybe<&2, Sx.Const>, Tr.Tree.get(Sx.Const, Tt.Consts.of(more, U.U(1n+lo), acc1), U.U(k)),
        Tr.Tree.get(Sx.Const, acc1, U.U(k)), Tr.Tree.get(Sx.Const, acc, U.U(k)),
        consts.of.below(more, 1n+lo, acc1, k, hf2, fk, K.lt.succ(k, lo, hlt)),
        T.other(Sx.Const, U.U(k), U.U(lo), Sx.Const{Tt.Ty.word(), Sx.Val.w32{w}}, acc, u32.ne.of.lt(k, lo, fk, flo, hlt)))

def list.tail(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Con{_, rest}:
      rest
    case Nil{}:
      Nil{}

def KS.tail() -> List<&2, U32>:
  list.tail(Ks.KS())

def ks.tail.len() -> {K.len(U32, KS.tail()) == 73n : Nat}:
  {==}

def known0.num18(+f0: Sx.Fun) -> {Va.Known.number(Known0(f0), 18) == Some{0} : Maybe<&2, U32>}:
  +acc1 = Tr.Tree.set(Sx.Const, Tr.Tree.none{}, 18, Sx.Const{Tt.Ty.word(), Sx.Val.w32{Sd.Word.from_nat(32n, 0n)}})
  +fc : {N.fits(32n, Nat.add(19n, K.len(U32, KS.tail()))) == True{} : Bool} =
    (%Equal.sym(Nat, K.len(U32, KS.tail()), 73n, ks.tail.len()) : {N.fits(32n, Nat.add(19n, _)) == True{} : Bool}; {==})
  +hg : {Tr.Tree.get(Sx.Const, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), 18) == Some{Sx.Const{Tt.Ty.word(), Sx.Val.w32{Sd.Word.from_nat(32n, 0n)}}} : Maybe<&2, Sx.Const>} =
    Equal.trans(Maybe<&2, Sx.Const>, Tr.Tree.get(Sx.Const, Tt.Consts.of(KS.tail(), 19, acc1), 18), Tr.Tree.get(Sx.Const, acc1, 18),
      Some{Sx.Const{Tt.Ty.word(), Sx.Val.w32{Sd.Word.from_nat(32n, 0n)}}},
      consts.of.below(KS.tail(), 19n, acc1, 18n, fc, {==}, {==}), {==})
  %Equal.sym(Maybe<&2, Sx.Const>, Tr.Tree.get(Sx.Const, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), 18),
     Some{Sx.Const{Tt.Ty.word(), Sx.Val.w32{Sd.Word.from_nat(32n, 0n)}}}, hg) :
    {Maybe.bind(&2, Sx.Const, U32, _, c => De.Const.number(c)) == Some{0} : Maybe<&2, U32>}
  {==}

def consts.types.get.go(d: Nat, k: Word(d), t: Tr.Tree<Sx.Const>) ->
  {Tr.Tree.get.go(Sx.Ty, d, k, Va.Consts.types(t)) == Maybe.map(&2, Sx.Const, Sx.Ty, c => Va.Const.type(c), Tr.Tree.get.go(Sx.Const, d, k, t)) : Maybe<&2, Sx.Ty>}:
  match d k t:
    case 0n WNil{} Tr.Tree.none{}:
      {==}
    case 0n WNil{} Tr.Tree.leaf{_}:
      {==}
    case 0n WNil{} Tr.Tree.node{_, _}:
      {==}
    case 1n+_ WCon{False{}, _} Tr.Tree.none{}:
      {==}
    case 1n+_ WCon{True{}, _} Tr.Tree.none{}:
      {==}
    case 1n+_ WCon{False{}, _} Tr.Tree.leaf{_}:
      {==}
    case 1n+_ WCon{True{}, _} Tr.Tree.leaf{_}:
      {==}
    case 1n+p WCon{False{}, r} Tr.Tree.node{a, _}:
      consts.types.get.go(p, r, a)
    case 1n+p WCon{True{}, r} Tr.Tree.node{_, b}:
      consts.types.get.go(p, r, b)

def consts.types.get(k: U32, t: Tr.Tree<Sx.Const>) ->
  {Tr.Tree.get(Sx.Ty, Va.Consts.types(t), k) == Maybe.map(&2, Sx.Const, Sx.Ty, c => Va.Const.type(c), Tr.Tree.get(Sx.Const, t, k)) : Maybe<&2, Sx.Ty>}:
  match k:
    case U32{w}:
      consts.types.get.go(32n, w, t)

def AllTy(vs: Tr.Tree<Sx.Ty>, ty: Sx.Ty, lo: Nat, len: Nat) -> Data:
  match len:
    case 0n:
      Unit
    case 1n+p:
      K.P2({Tr.Tree.get(Sx.Ty, vs, U.U(lo)) == Some{ty} : Maybe<&2, Sx.Ty>}, AllTy(vs, ty, 1n+lo, p))

def nat.le.branch(-G: Type, a: Nat, b: Nat, hle: {Nat.is_le(a, b) == True{} : Bool},
  keq: {a == b : Nat} -> G, klt: {Nat.is_le(1n+a, b) == True{} : Bool} -> G) -> G:
  match a b hle:
    case 0n 0n _:
      keq({==})
    case 0n 1n+q _:
      klt(nat.le.zero(q))
    case 1n+_ 0n h:
      K.ff(G, h)
    case 1n++p 1n++q h1:
      nat.le.branch(G, p, q, h1, e => keq(Equal.cong(Nat, Nat, z => 1n+z, p, q, e)), h => klt(h))

def all.ty.get(len: Nat, +vs: Tr.Tree<Sx.Ty>, +ty: Sx.Ty, +lo: Nat, +k: Nat,
  +hlo: {Nat.is_le(lo, k) == True{} : Bool}, +hlt: {Nat.is_lt(k, Nat.add(lo, len)) == True{} : Bool}, all: AllTy(vs, ty, lo, len)) ->
  {Tr.Tree.get(Sx.Ty, vs, U.U(k)) == Some{ty} : Maybe<&2, Sx.Ty>}:
  match len hlt all:
    case 0n h0 _:
      K.ff({Tr.Tree.get(Sx.Ty, vs, U.U(k)) == Some{ty} : Maybe<&2, Sx.Ty>},
        Equal.trans(Bool, False{}, Nat.is_lt(k, lo), True{},
          Equal.sym(Bool, Nat.is_lt(k, lo), False{}, U321.lt.no(k, lo, hlo)),
          (%K.add.zero(lo) : {Nat.is_lt(k, _) == True{} : Bool}; h0)))
    case 1n++p +h1 Tuple{hhead, htail}:
      nat.le.branch({Tr.Tree.get(Sx.Ty, vs, U.U(k)) == Some{ty} : Maybe<&2, Sx.Ty>}, lo, k, hlo,
        et => (%et : {Tr.Tree.get(Sx.Ty, vs, U.U(_)) == Some{ty} : Maybe<&2, Sx.Ty>}; hhead),
        hgt => all.ty.get(p, vs, ty, 1n+lo, k, hgt, (%K.add.succ(lo, p) : {Nat.is_lt(k, _) == True{} : Bool}; h1), htail))

def all.ty.set.gt(len: Nat, +vs: Tr.Tree<Sx.Ty>, +ty: Sx.Ty, +lo: Nat, +key: Nat, +val: Sx.Ty,
  +f_end: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}, +f_key: {N.fits(32n, key) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(lo, len), key) == True{} : Bool}, all: AllTy(vs, ty, lo, len)) ->
  AllTy(Tr.Tree.set(Sx.Ty, vs, U.U(key), val), ty, lo, len):
  match len all:
    case 0n _:
      Unit{}
    case 1n++p Tuple{hhead, htail}:
      +flo = N.fits.le(32n, lo, Nat.add(lo, 1n+p), K.le.add(lo, 1n+p), f_end)
      +h1 : {Nat.is_le(1n+lo, key) == True{} : Bool} = K.le.trans(1n+lo, Nat.add(lo, 1n+p), key,
        (%Equal.sym(Nat, Nat.add(lo, 1n+p), 1n+Nat.add(lo, p), K.add.succ(lo, p)) : {Nat.is_le(1n+lo, _) == True{} : Bool}; K.le.add(lo, p)), hle)
      +f2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; f_end)
      +hle2 : {Nat.is_le(Nat.add(1n+lo, p), key) == True{} : Bool} = (%K.add.succ(lo, p) : {Nat.is_le(_, key) == True{} : Bool}; hle)
      (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, vs, U.U(key), val), U.U(lo)), Tr.Tree.get(Sx.Ty, vs, U.U(lo)), Some{ty},
         T.other(Sx.Ty, U.U(lo), U.U(key), val, vs, u32.ne.of.lt(lo, key, flo, f_key, K.le.lt(lo, key, h1))), hhead),
       all.ty.set.gt(p, vs, ty, 1n+lo, key, val, f2, f_key, hle2, htail))

def all.ty.set.lt(len: Nat, +vs: Tr.Tree<Sx.Ty>, +ty: Sx.Ty, +lo: Nat, +key: Nat, +val: Sx.Ty,
  +f_end: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}, +f_key: {N.fits(32n, key) == True{} : Bool},
  +hlt: {Nat.is_lt(key, lo) == True{} : Bool}, all: AllTy(vs, ty, lo, len)) ->
  AllTy(Tr.Tree.set(Sx.Ty, vs, U.U(key), val), ty, lo, len):
  match len all:
    case 0n _:
      Unit{}
    case 1n++p Tuple{hhead, htail}:
      +flo = N.fits.le(32n, lo, Nat.add(lo, 1n+p), K.le.add(lo, 1n+p), f_end)
      +f2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; f_end)
      (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, vs, U.U(key), val), U.U(lo)), Tr.Tree.get(Sx.Ty, vs, U.U(lo)), Some{ty},
         T.other(Sx.Ty, U.U(lo), U.U(key), val, vs, u32.ne.of.gt(lo, key, flo, f_key, hlt)), hhead),
       all.ty.set.lt(p, vs, ty, 1n+lo, key, val, f2, f_key, K.lt.succ(key, lo, hlt), htail))

def all.ty.consts.of(ks: List<&2, U32>, +lo: Nat, +acc: Tr.Tree<Sx.Const>,
  +f_end: {N.fits(32n, Nat.add(lo, K.len(U32, ks))) == True{} : Bool}) ->
  AllTy(Va.Consts.types(Tt.Consts.of(ks, U.U(lo), acc)), Tt.Ty.word(), lo, K.len(U32, ks)):
  match ks:
    case Nil{}:
      Unit{}
    case Con{U32{+w}, +more}:
      +flo = N.fits.le(32n, lo, Nat.add(lo, 1n+K.len(U32, more)), K.le.add(lo, 1n+K.len(U32, more)), f_end)
      +f2 : {N.fits(32n, Nat.add(1n+lo, K.len(U32, more))) == True{} : Bool} = (%K.add.succ(lo, K.len(U32, more)) : {N.fits(32n, _) == True{} : Bool}; f_end)
      +acc1 = Tr.Tree.set(Sx.Const, acc, U.U(lo), Sx.Const{Tt.Ty.word(), Sx.Val.w32{w}})
      +hget : {Tr.Tree.get(Sx.Const, Tt.Consts.of(more, U.U(1n+lo), acc1), U.U(lo)) == Some{Sx.Const{Tt.Ty.word(), Sx.Val.w32{w}}} : Maybe<&2, Sx.Const>} =
        Equal.trans(Maybe<&2, Sx.Const>, Tr.Tree.get(Sx.Const, Tt.Consts.of(more, U.U(1n+lo), acc1), U.U(lo)),
          Tr.Tree.get(Sx.Const, acc1, U.U(lo)), Some{Sx.Const{Tt.Ty.word(), Sx.Val.w32{w}}},
          consts.of.below(more, 1n+lo, acc1, lo, f2, flo, Rw.nat.lt.succ(lo)),
          T.set(Sx.Const, U.U(lo), Sx.Const{Tt.Ty.word(), Sx.Val.w32{w}}, acc))
      +h0 : {Tr.Tree.get(Sx.Ty, Va.Consts.types(Tt.Consts.of(more, U.U(1n+lo), acc1)), U.U(lo)) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>} =
        Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, Va.Consts.types(Tt.Consts.of(more, U.U(1n+lo), acc1)), U.U(lo)),
          Maybe.map(&2, Sx.Const, Sx.Ty, c => Va.Const.type(c), Tr.Tree.get(Sx.Const, Tt.Consts.of(more, U.U(1n+lo), acc1), U.U(lo))), Some{Tt.Ty.word()},
          consts.types.get(U.U(lo), Tt.Consts.of(more, U.U(1n+lo), acc1)),
          Equal.cong(Maybe<&2, Sx.Const>, Maybe<&2, Sx.Ty>, m => Maybe.map(&2, Sx.Const, Sx.Ty, c => Va.Const.type(c), m),
            Tr.Tree.get(Sx.Const, Tt.Consts.of(more, U.U(1n+lo), acc1), U.U(lo)), Some{Sx.Const{Tt.Ty.word(), Sx.Val.w32{w}}}, hget))
      (h0, all.ty.consts.of(more, 1n+lo, acc1, f2))

def VsTree.vars(m: Nat, +lo: Nat, vs: Tr.Tree<Sx.Ty>) -> Tr.Tree<Sx.Ty>:
  match m:
    case 0n:
      vs
    case 1n+p:
      VsTree.vars(p, 1n+lo, Tr.Tree.set(Sx.Ty, vs, U.U(lo), Tt.Ty.to_var()))

def vs.vars.below(m: Nat, +lo: Nat, +vs: Tr.Tree<Sx.Ty>, +k: Nat,
  +f_end: {N.fits(32n, Nat.add(lo, m)) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool}, +hlt: {Nat.is_lt(k, lo) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Ty, VsTree.vars(m, lo, vs), U.U(k)) == Tr.Tree.get(Sx.Ty, vs, U.U(k)) : Maybe<&2, Sx.Ty>}:
  match m:
    case 0n:
      {==}
    case 1n++p:
      +flo = N.fits.le(32n, lo, Nat.add(lo, 1n+p), K.le.add(lo, 1n+p), f_end)
      +f2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; f_end)
      +vs1 = Tr.Tree.set(Sx.Ty, vs, U.U(lo), Tt.Ty.to_var())
      Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, VsTree.vars(p, 1n+lo, vs1), U.U(k)), Tr.Tree.get(Sx.Ty, vs1, U.U(k)), Tr.Tree.get(Sx.Ty, vs, U.U(k)),
        vs.vars.below(p, 1n+lo, vs1, k, f2, fk, K.lt.succ(k, lo, hlt)),
        T.other(Sx.Ty, U.U(k), U.U(lo), Tt.Ty.to_var(), vs, u32.ne.of.lt(k, lo, fk, flo, hlt)))

def all.ty.vars.init(m: Nat, +lo: Nat, +vs: Tr.Tree<Sx.Ty>, +f_end: {N.fits(32n, Nat.add(lo, m)) == True{} : Bool}) ->
  AllTy(VsTree.vars(m, lo, vs), Tt.Ty.to_var(), lo, m):
  match m:
    case 0n:
      Unit{}
    case 1n++p:
      +flo = N.fits.le(32n, lo, Nat.add(lo, 1n+p), K.le.add(lo, 1n+p), f_end)
      +f2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; f_end)
      +vs1 = Tr.Tree.set(Sx.Ty, vs, U.U(lo), Tt.Ty.to_var())
      (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, VsTree.vars(p, 1n+lo, vs1), U.U(lo)), Tr.Tree.get(Sx.Ty, vs1, U.U(lo)), Some{Tt.Ty.to_var()},
         vs.vars.below(p, 1n+lo, vs1, lo, f2, flo, Rw.nat.lt.succ(lo)), T.set(Sx.Ty, U.U(lo), Tt.Ty.to_var(), vs)),
       all.ty.vars.init(p, 1n+lo, vs1, f2))

def all.ty.after.vars(len: Nat, +m: Nat, +v_lo: Nat, +vs: Tr.Tree<Sx.Ty>, +ty: Sx.Ty, +lo: Nat,
  +f_end: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}, +f_v: {N.fits(32n, Nat.add(v_lo, m)) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(lo, len), v_lo) == True{} : Bool}, all: AllTy(vs, ty, lo, len)) ->
  AllTy(VsTree.vars(m, v_lo, vs), ty, lo, len):
  match len all:
    case 0n _:
      Unit{}
    case 1n++p Tuple{hhead, htail}:
      +flo = N.fits.le(32n, lo, Nat.add(lo, 1n+p), K.le.add(lo, 1n+p), f_end)
      +h1 : {Nat.is_le(1n+lo, v_lo) == True{} : Bool} = K.le.trans(1n+lo, Nat.add(lo, 1n+p), v_lo,
        (%Equal.sym(Nat, Nat.add(lo, 1n+p), 1n+Nat.add(lo, p), K.add.succ(lo, p)) : {Nat.is_le(1n+lo, _) == True{} : Bool}; K.le.add(lo, p)), hle)
      +f2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; f_end)
      +hle2 : {Nat.is_le(Nat.add(1n+lo, p), v_lo) == True{} : Bool} = (%K.add.succ(lo, p) : {Nat.is_le(_, v_lo) == True{} : Bool}; hle)
      (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, VsTree.vars(m, v_lo, vs), U.U(lo)), Tr.Tree.get(Sx.Ty, vs, U.U(lo)), Some{ty},
         vs.vars.below(m, v_lo, vs, lo, f_v, flo, K.le.lt(lo, v_lo, h1)), hhead),
       all.ty.after.vars(p, m, v_lo, vs, ty, 1n+lo, f2, f_v, hle2, htail))

def BaseVs(vs: Tr.Tree<Sx.Ty>) -> Data:
  K.P2({Tr.Tree.get(Sx.Ty, vs, 12) == Some{Ty.to_three()} : Maybe<&2, Sx.Ty>},
  K.P2({Tr.Tree.get(Sx.Ty, vs, 14) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>},
  K.P2({Tr.Tree.get(Sx.Ty, vs, 15) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>},
  K.P2({Tr.Tree.get(Sx.Ty, vs, 16) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>},
  K.P2({Tr.Tree.get(Sx.Ty, vs, 17) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>},
  K.P2(AllTy(vs, Tt.Ty.word(), 18n, 74n),
       AllTy(vs, Tt.Ty.to_var(), 92n, 28n)))))))

def base.vs.init() ->
  BaseVs(VsTree.vars(28n, 92n, Va.Globals.types(Tt.Globals(), Va.Consts.types(Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))))):
  +vc = Va.Consts.types(Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))
  +vg1 = Tr.Tree.set(Sx.Ty, vc, 17, Ty.to_buf())
  +vg2 = Tr.Tree.set(Sx.Ty, vg1, 16, Ty.to_buf())
  +vg3 = Tr.Tree.set(Sx.Ty, vg2, 15, Ty.to_buf())
  +vg4 = Tr.Tree.set(Sx.Ty, vg3, 14, Ty.to_buf())
  +vg = Tr.Tree.set(Sx.Ty, vg4, 12, Ty.to_three())
  +vv = VsTree.vars(28n, 92n, vg)
  +fc74 : {N.fits(32n, Nat.add(18n, K.len(U32, Ks.KS()))) == True{} : Bool} = (%Equal.sym(Nat, K.len(U32, Ks.KS()), 74n, ks.len74()) : {N.fits(32n, Nat.add(18n, _)) == True{} : Bool}; {==})
  +ak0 : AllTy(vc, Tt.Ty.word(), 18n, 74n) = (%ks.len74() : AllTy(vc, Tt.Ty.word(), 18n, _); all.ty.consts.of(Ks.KS(), 18n, Tr.Tree.none{}, fc74))
  +ak_g = all.ty.set.lt(74n, vg4, Tt.Ty.word(), 18n, 12n, Ty.to_three(), {==}, {==}, {==},
    all.ty.set.lt(74n, vg3, Tt.Ty.word(), 18n, 14n, Ty.to_buf(), {==}, {==}, {==},
      all.ty.set.lt(74n, vg2, Tt.Ty.word(), 18n, 15n, Ty.to_buf(), {==}, {==}, {==},
        all.ty.set.lt(74n, vg1, Tt.Ty.word(), 18n, 16n, Ty.to_buf(), {==}, {==}, {==},
          all.ty.set.lt(74n, vc, Tt.Ty.word(), 18n, 17n, Ty.to_buf(), {==}, {==}, {==}, ak0)))))
  +g12 : {Tr.Tree.get(Sx.Ty, vg, 12) == Some{Ty.to_three()} : Maybe<&2, Sx.Ty>} = T.set(Sx.Ty, 12, Ty.to_three(), vg4)
  +g14 : {Tr.Tree.get(Sx.Ty, vg, 14) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>} =
    Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vg, 14), Tr.Tree.get(Sx.Ty, vg4, 14), Some{Ty.to_buf()}, T.other(Sx.Ty, 14, 12, Ty.to_three(), vg4, {==}), T.set(Sx.Ty, 14, Ty.to_buf(), vg3))
  +g15 : {Tr.Tree.get(Sx.Ty, vg, 15) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>} =
    Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vg, 15), Tr.Tree.get(Sx.Ty, vg4, 15), Some{Ty.to_buf()}, T.other(Sx.Ty, 15, 12, Ty.to_three(), vg4, {==}),
      Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vg4, 15), Tr.Tree.get(Sx.Ty, vg3, 15), Some{Ty.to_buf()}, T.other(Sx.Ty, 15, 14, Ty.to_buf(), vg3, {==}), T.set(Sx.Ty, 15, Ty.to_buf(), vg2)))
  +g16 : {Tr.Tree.get(Sx.Ty, vg, 16) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>} =
    Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vg, 16), Tr.Tree.get(Sx.Ty, vg4, 16), Some{Ty.to_buf()}, T.other(Sx.Ty, 16, 12, Ty.to_three(), vg4, {==}),
      Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vg4, 16), Tr.Tree.get(Sx.Ty, vg3, 16), Some{Ty.to_buf()}, T.other(Sx.Ty, 16, 14, Ty.to_buf(), vg3, {==}),
        Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vg3, 16), Tr.Tree.get(Sx.Ty, vg2, 16), Some{Ty.to_buf()}, T.other(Sx.Ty, 16, 15, Ty.to_buf(), vg2, {==}), T.set(Sx.Ty, 16, Ty.to_buf(), vg1))))
  +g17 : {Tr.Tree.get(Sx.Ty, vg, 17) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>} =
    Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vg, 17), Tr.Tree.get(Sx.Ty, vg4, 17), Some{Ty.to_buf()}, T.other(Sx.Ty, 17, 12, Ty.to_three(), vg4, {==}),
      Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vg4, 17), Tr.Tree.get(Sx.Ty, vg3, 17), Some{Ty.to_buf()}, T.other(Sx.Ty, 17, 14, Ty.to_buf(), vg3, {==}),
        Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vg3, 17), Tr.Tree.get(Sx.Ty, vg2, 17), Some{Ty.to_buf()}, T.other(Sx.Ty, 17, 15, Ty.to_buf(), vg2, {==}),
          Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vg2, 17), Tr.Tree.get(Sx.Ty, vg1, 17), Some{Ty.to_buf()}, T.other(Sx.Ty, 17, 16, Ty.to_buf(), vg1, {==}), T.set(Sx.Ty, 17, Ty.to_buf(), vc)))))
  (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vv, 12), Tr.Tree.get(Sx.Ty, vg, 12), Some{Ty.to_three()}, vs.vars.below(28n, 92n, vg, 12n, {==}, {==}, {==}), g12),
  (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vv, 14), Tr.Tree.get(Sx.Ty, vg, 14), Some{Ty.to_buf()}, vs.vars.below(28n, 92n, vg, 14n, {==}, {==}, {==}), g14),
  (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vv, 15), Tr.Tree.get(Sx.Ty, vg, 15), Some{Ty.to_buf()}, vs.vars.below(28n, 92n, vg, 15n, {==}, {==}, {==}), g15),
  (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vv, 16), Tr.Tree.get(Sx.Ty, vg, 16), Some{Ty.to_buf()}, vs.vars.below(28n, 92n, vg, 16n, {==}, {==}, {==}), g16),
  (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vv, 17), Tr.Tree.get(Sx.Ty, vg, 17), Some{Ty.to_buf()}, vs.vars.below(28n, 92n, vg, 17n, {==}, {==}, {==}), g17),
  (all.ty.after.vars(74n, 28n, 92n, vg, Tt.Ty.word(), 18n, {==}, {==}, {==}, ak_g),
   all.ty.vars.init(28n, 92n, vg, {==})))))))

def base.vs.set(+vs: Tr.Tree<Sx.Ty>, +key: Nat, +val: Sx.Ty, +fkey: {N.fits(32n, key) == True{} : Bool},
  +h120: {Nat.is_le(120n, key) == True{} : Bool}, bv: BaseVs(vs)) -> BaseVs(Tr.Tree.set(Sx.Ty, vs, U.U(key), val)):
  match bv:
    case Tuple{g12, Tuple{g14, Tuple{g15, Tuple{g16, Tuple{g17, Tuple{ak, av}}}}}}:
      +vs1 = Tr.Tree.set(Sx.Ty, vs, U.U(key), val)
      (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs1, 12), Tr.Tree.get(Sx.Ty, vs, 12), Some{Ty.to_three()}, T.other(Sx.Ty, 12, U.U(key), val, vs, u32.ne.of.lt(12n, key, {==}, fkey, K.lt.le.lt(12n, 120n, key, {==}, h120))), g12),
      (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs1, 14), Tr.Tree.get(Sx.Ty, vs, 14), Some{Ty.to_buf()}, T.other(Sx.Ty, 14, U.U(key), val, vs, u32.ne.of.lt(14n, key, {==}, fkey, K.lt.le.lt(14n, 120n, key, {==}, h120))), g14),
      (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs1, 15), Tr.Tree.get(Sx.Ty, vs, 15), Some{Ty.to_buf()}, T.other(Sx.Ty, 15, U.U(key), val, vs, u32.ne.of.lt(15n, key, {==}, fkey, K.lt.le.lt(15n, 120n, key, {==}, h120))), g15),
      (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs1, 16), Tr.Tree.get(Sx.Ty, vs, 16), Some{Ty.to_buf()}, T.other(Sx.Ty, 16, U.U(key), val, vs, u32.ne.of.lt(16n, key, {==}, fkey, K.lt.le.lt(16n, 120n, key, {==}, h120))), g16),
      (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs1, 17), Tr.Tree.get(Sx.Ty, vs, 17), Some{Ty.to_buf()}, T.other(Sx.Ty, 17, U.U(key), val, vs, u32.ne.of.lt(17n, key, {==}, fkey, K.lt.le.lt(17n, 120n, key, {==}, h120))), g17),
      (all.ty.set.gt(74n, vs, Tt.Ty.word(), 18n, key, val, {==}, fkey, K.le.trans(92n, 120n, key, {==}, h120), ak),
       all.ty.set.gt(28n, vs, Tt.Ty.to_var(), 92n, key, val, {==}, fkey, h120, av)))))))

def base.vs.lane(+vs: Tr.Tree<Sx.Ty>, bv: BaseVs(vs)) -> {Tr.Tree.get(Sx.Ty, vs, 12) == Some{Ty.to_three()} : Maybe<&2, Sx.Ty>}:
  match bv:
    case Tuple{g12, _}:
      g12

def base.vs.buf.nat(k: Nat, +vs: Tr.Tree<Sx.Ty>, h: {Nat.is_lt(k, 4n) == True{} : Bool}, bv: BaseVs(vs)) ->
  {Tr.Tree.get(Sx.Ty, vs, U.U(Nat.add(14n, k))) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>}:
  match k h bv:
    case 0n _ Tuple{_, Tuple{g14, _}}:
      g14
    case 1n _ Tuple{_, Tuple{_, Tuple{g15, _}}}:
      g15
    case 2n _ Tuple{_, Tuple{_, Tuple{_, Tuple{g16, _}}}}:
      g16
    case 3n _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{g17, _}}}}}:
      g17
    case 4n++p hf _:
      K.ff({Tr.Tree.get(Sx.Ty, vs, U.U(Nat.add(14n, 4n+p))) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>},
        Equal.trans(Bool, False{}, Nat.is_lt(4n+p, 4n), True{},
          Equal.sym(Bool, Nat.is_lt(4n+p, 4n), False{}, U321.lt.no(4n+p, 4n, nat.le.zero(p))), hf))

def base.vs.buf(+vs: Tr.Tree<Sx.Ty>, +b: U32, +hb: {U32.is_lt(b, 4) == True{} : Bool}, bv: BaseVs(vs)) ->
  {Tr.Tree.get(Sx.Ty, vs, U32.add(14, b)) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>}:
  +e : {U32.add(14, b) == U.U(Nat.add(14n, U32.to_nat(b))) : U32} =
    Equal.trans(U32, U32.add(14, b), U32.add(U.U(14n), U.U(U32.to_nat(b))), U.U(Nat.add(14n, U32.to_nat(b))),
      Equal.cong(U32, U32, z => U32.add(14, z), b, U.U(U32.to_nat(b)), Equal.sym(U32, U.U(U32.to_nat(b)), b, U321.back(b))),
      U.add(14n, U32.to_nat(b)))
  %Equal.sym(U32, U32.add(14, b), U.U(Nat.add(14n, U32.to_nat(b))), e) : {Tr.Tree.get(Sx.Ty, vs, _) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>}
  base.vs.buf.nat(U32.to_nat(b), vs, u32.lt.to_nat(b, 4n, {==}, hb), bv)

def base.vs.var(+vs: Tr.Tree<Sx.Ty>, +i: U32, +hi: {U32.is_lt(i, 28) == True{} : Bool}, bv: BaseVs(vs)) ->
  {Tr.Tree.get(Sx.Ty, vs, Sh.Ids.var(Ks.Ids0(), i)) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>}:
  match bv:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, av}}}}}}:
      +k = Nat.add(92n, U32.to_nat(i))
      +e : {U32.add(92, i) == U.U(k) : U32} =
        Equal.trans(U32, U32.add(92, i), U32.add(U.U(92n), U.U(U32.to_nat(i))), U.U(k),
          Equal.cong(U32, U32, z => U32.add(92, z), i, U.U(U32.to_nat(i)), Equal.sym(U32, U.U(U32.to_nat(i)), i, U321.back(i))),
          U.add(92n, U32.to_nat(i)))
      %Equal.sym(U32, U32.add(92, i), U.U(k), e) : {Tr.Tree.get(Sx.Ty, vs, _) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>}
      all.ty.get(28n, vs, Tt.Ty.to_var(), 92n, k, K.le.add(92n, U32.to_nat(i)), nat.lt.mono.r(92n, U32.to_nat(i), 28n, u32.lt.to_nat(i, 28n, {==}, hi)), av)

def ConstPos(ks: List<&2, U32>, +x: U32, +lo: Nat) -> Nat:
  match ks:
    case Nil{}:
      lo
    case Con{k, rest}:
      Bool.pick(Nat, U32.is_eq(k, x), lo, ConstPos(rest, x, 1n+lo))

def ks.id.pos.pick(b: Bool, +lo: Nat, +u1: U32, +k2: Nat, h: {u1 == U.U(k2) : U32}) ->
  {Bool.pick(U32, b, U.U(lo), u1) == U.U(Bool.pick(Nat, b, lo, k2)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def ks.id.pos(ks: List<&2, U32>, +x: U32, +lo: Nat) -> {Sh.Ks.id(ks, x, U.U(lo)) == U.U(ConstPos(ks, x, lo)) : U32}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      ks.id.pos.pick(U32.is_eq(k, x), lo, Sh.Ks.id(rest, x, U.U(1n+lo)), ConstPos(rest, x, 1n+lo), ks.id.pos(rest, x, 1n+lo))

def ks.pos.ge.pick(b: Bool, +lo: Nat, +k2: Nat, h: {Nat.is_le(1n+lo, k2) == True{} : Bool}) ->
  {Nat.is_le(lo, Bool.pick(Nat, b, lo, k2)) == True{} : Bool}:
  match b:
    case True{}:
      K.le.refl(lo)
    case False{}:
      K.le.trans(lo, 1n+lo, k2, K.le.succ(lo, lo, K.le.refl(lo)), h)

def ks.pos.ge(ks: List<&2, U32>, +x: U32, +lo: Nat) -> {Nat.is_le(lo, ConstPos(ks, x, lo)) == True{} : Bool}:
  match ks:
    case Nil{}:
      K.le.refl(lo)
    case Con{+k, +rest}:
      ks.pos.ge.pick(U32.is_eq(k, x), lo, ConstPos(rest, x, 1n+lo), ks.pos.ge(rest, x, 1n+lo))

def ks.pos.lt.pick(b: Bool, +lo: Nat, +len: Nat, +k2: Nat, +hb: Bool,
  h1: {Bool.or(b, hb) == True{} : Bool}, ih: {hb == True{} : Bool} -> {Nat.is_lt(k2, Nat.add(1n+lo, len)) == True{} : Bool}) ->
  {Nat.is_lt(Bool.pick(Nat, b, lo, k2), Nat.add(lo, 1n+len)) == True{} : Bool}:
  match b h1:
    case True{} _:
      %Equal.sym(Nat, Nat.add(lo, 1n+len), 1n+Nat.add(lo, len), K.add.succ(lo, len)) : {Nat.is_lt(lo, _) == True{} : Bool}
      K.lt.le.lt(lo, 1n+lo, 1n+Nat.add(lo, len), Rw.nat.lt.succ(lo), K.le.add(lo, len))
    case False{} hr:
      %Equal.sym(Nat, Nat.add(lo, 1n+len), Nat.add(1n+lo, len), K.add.succ(lo, len)) : {Nat.is_lt(k2, _) == True{} : Bool}
      ih(hr)

def ks.pos.lt(ks: List<&2, U32>, +x: U32, +lo: Nat, hhas: {Va.Numbers.has(ks, x) == True{} : Bool}) ->
  {Nat.is_lt(ConstPos(ks, x, lo), Nat.add(lo, K.len(U32, ks))) == True{} : Bool}:
  match ks hhas:
    case Nil{} h0:
      K.ff({Nat.is_lt(lo, Nat.add(lo, 0n)) == True{} : Bool}, h0)
    case Con{+k, +rest} +h1:
      ks.pos.lt.pick(U32.is_eq(k, x), lo, K.len(U32, rest), ConstPos(rest, x, 1n+lo), Va.Numbers.has(rest, x), h1, hr => ks.pos.lt(rest, x, 1n+lo, hr))

def base.vs.const(+vs: Tr.Tree<Sx.Ty>, +x: U32, +hhas: {Va.Numbers.has(Ks.KS(), x) == True{} : Bool}, bv: BaseVs(vs)) ->
  {Tr.Tree.get(Sx.Ty, vs, Sh.Ids.const(Ks.Ids0(), x)) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}:
  match bv:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{ak, _}}}}}}:
      +k = ConstPos(Ks.KS(), x, 18n)
      +hge = ks.pos.ge(Ks.KS(), x, 18n)
      +hlt : {Nat.is_lt(k, 92n) == True{} : Bool} =
        (%ks.len74() : {Nat.is_lt(k, Nat.add(18n, _)) == True{} : Bool}; ks.pos.lt(Ks.KS(), x, 18n, hhas))
      %Equal.sym(U32, Sh.Ks.id(Ks.KS(), x, 18), U.U(k), ks.id.pos(Ks.KS(), x, 18n)) : {Tr.Tree.get(Sx.Ty, vs, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}
      all.ty.get(74n, vs, Tt.Ty.word(), 18n, k, hge, hlt, ak)

def base.vs.zero(+vs: Tr.Tree<Sx.Ty>, bv: BaseVs(vs)) -> {Tr.Tree.get(Sx.Ty, vs, 18) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}:
  match bv:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{h18, _}, _}}}}}}:
      h18

def base.vs.one(+vs: Tr.Tree<Sx.Ty>, bv: BaseVs(vs)) -> {Tr.Tree.get(Sx.Ty, vs, 19) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}:
  match bv:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{h19, _}}, _}}}}}}:
      h19

# Part 4C: Deterministic VsTree.exp and Block.types
# -------------------------------------------------

def VsTree.bin(is_test: Bool, +n: Nat, vs: Tr.Tree<Sx.Ty>) -> Tr.Tree<Sx.Ty>:
  match is_test:
    case True{}:
      Tr.Tree.set(Sx.Ty, Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.bool()), U.U(1n+n), Tt.Ty.word())
    case False{}:
      Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.word())

def VsTree.exp(e: Sh.Exp, +n: Nat, vs: Tr.Tree<Sx.Ty>) -> Tr.Tree<Sx.Ty>:
  match e:
    case Sh.Exp.k{_}:
      vs
    case Sh.Exp.var{_}:
      Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.word())
    case Sh.Exp.at{_, +i}:
      +j = Nat.add(n, Exp.size(i))
      Tr.Tree.set(Sx.Ty, Tr.Tree.set(Sx.Ty, VsTree.exp(i, n, vs), U.U(j), Tt.Ty.to_word()), U.U(1n+j), Tt.Ty.word())
    case Sh.Exp.op{+o, +x, +y}:
      +j = Nat.add(n, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      VsTree.bin(Sh.Bin.is_test(o), u, VsTree.exp(y, j, VsTree.exp(x, n, vs)))
    case Sh.Exp.ones{+x}:
      Tr.Tree.set(Sx.Ty, VsTree.exp(x, n, vs), U.U(Nat.add(n, Exp.size(x))), Tt.Ty.word())
    case Sh.Exp.pick{+c, +x, +y}:
      +t = Nat.add(n, Exp.size(c))
      +j = Nat.add(1n+t, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      +vc = Tr.Tree.set(Sx.Ty, VsTree.exp(c, n, vs), U.U(t), Tt.Ty.bool())
      Tr.Tree.set(Sx.Ty, VsTree.exp(y, j, VsTree.exp(x, 1n+t, vc)), U.U(u), Tt.Ty.word())
    case Sh.Exp.lane{}:
      Tr.Tree.set(Sx.Ty, Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.three()), U.U(1n+n), Tt.Ty.word())

def Exp.id_nat(e: Sh.Exp, +n: Nat) -> Nat:
  match e:
    case Sh.Exp.k{x}:
      ConstPos(Ks.KS(), x, 18n)
    case Sh.Exp.var{_}:
      n
    case Sh.Exp.at{_, i}:
      1n+Nat.add(n, Exp.size(i))
    case Sh.Exp.op{o, +x, +y}:
      Bool.pick(Nat, Sh.Bin.is_test(o), 1n+Nat.add(Nat.add(n, Exp.size(x)), Exp.size(y)), Nat.add(Nat.add(n, Exp.size(x)), Exp.size(y)))
    case Sh.Exp.ones{x}:
      Nat.add(n, Exp.size(x))
    case Sh.Exp.pick{+c, +x, y}:
      Nat.add(Nat.add(1n+Nat.add(n, Exp.size(c)), Exp.size(x)), Exp.size(y))
    case Sh.Exp.lane{}:
      1n+n

def bin.id.nat(is_test: Bool, +u: Nat) -> {Tt.Bin.id(is_test, U.U(u)) == U.U(Bool.pick(Nat, is_test, 1n+u, u)) : U32}:
  match is_test:
    case True{}:
      {==}
    case False{}:
      {==}

def exp.id.nat(e: Sh.Exp, +n: Nat) -> {Tt.Exp.id(e, Ks.Ids0(), U.U(n)) == U.U(Exp.id_nat(e, n)) : U32}:
  match e:
    case Sh.Exp.k{x}:
      ks.id.pos(Ks.KS(), x, 18n)
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.at{_, i}:
      Equal.cong(U32, U32, z => U32.inc(z), Tt.Exp.next(i, U.U(n)), U.U(Nat.add(n, Exp.size(i))), exp.next.size(i, n))
    case Sh.Exp.op{+o, +x, +y}:
      +j = Nat.add(n, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      +eu : {Tt.Exp.next(y, Tt.Exp.next(x, U.U(n))) == U.U(u) : U32} =
        Equal.trans(U32, Tt.Exp.next(y, Tt.Exp.next(x, U.U(n))), Tt.Exp.next(y, U.U(j)), U.U(u),
          Equal.cong(U32, U32, z => Tt.Exp.next(y, z), Tt.Exp.next(x, U.U(n)), U.U(j), exp.next.size(x, n)), exp.next.size(y, j))
      Equal.trans(U32, Tt.Bin.id(Sh.Bin.is_test(o), Tt.Exp.next(y, Tt.Exp.next(x, U.U(n)))), Tt.Bin.id(Sh.Bin.is_test(o), U.U(u)),
        U.U(Bool.pick(Nat, Sh.Bin.is_test(o), 1n+u, u)),
        Equal.cong(U32, U32, z => Tt.Bin.id(Sh.Bin.is_test(o), z), Tt.Exp.next(y, Tt.Exp.next(x, U.U(n))), U.U(u), eu), bin.id.nat(Sh.Bin.is_test(o), u))
    case Sh.Exp.ones{x}:
      exp.next.size(x, n)
    case Sh.Exp.pick{+c, +x, +y}:
      +t = Nat.add(n, Exp.size(c))
      +j = Nat.add(1n+t, Exp.size(x))
      +ej : {Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n)))) == U.U(j) : U32} =
        Equal.trans(U32, Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n)))), Tt.Exp.next(x, U.U(1n+t)), U.U(j),
          Equal.cong(U32, U32, z => Tt.Exp.next(x, U32.inc(z)), Tt.Exp.next(c, U.U(n)), U.U(t), exp.next.size(c, n)), exp.next.size(x, 1n+t))
      Equal.trans(U32, Tt.Exp.next(y, Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n))))), Tt.Exp.next(y, U.U(j)), U.U(Nat.add(j, Exp.size(y))),
        Equal.cong(U32, U32, z => Tt.Exp.next(y, z), Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n)))), U.U(j), ej), exp.next.size(y, j))
    case Sh.Exp.lane{}:
      {==}

def bin.id.lt(is_test: Bool, +u: Nat) -> {Nat.is_lt(Bool.pick(Nat, is_test, 1n+u, u), Nat.add(u, Bin.size(is_test))) == True{} : Bool}:
  match is_test:
    case True{}:
      %Equal.sym(Nat, Nat.add(u, 2n), 2n+u, nat.add2(u)) : {Nat.is_lt(1n+u, _) == True{} : Bool}
      Rw.nat.lt.succ(1n+u)
    case False{}:
      %Equal.sym(Nat, Nat.add(u, 1n), 1n+u, nat.add1(u)) : {Nat.is_lt(u, _) == True{} : Bool}
      Rw.nat.lt.succ(u)

def exp.id.lt(e: Sh.Exp, +n: Nat, +he: {ExpOk(e) == True{} : Bool}, +h120: {Nat.is_le(120n, n) == True{} : Bool}) ->
  {Nat.is_lt(Exp.id_nat(e, n), Nat.add(n, Exp.size(e))) == True{} : Bool}:
  match e he:
    case Sh.Exp.k{+x} +hhas:
      +hlt92 : {Nat.is_lt(ConstPos(Ks.KS(), x, 18n), 92n) == True{} : Bool} =
        (%ks.len74() : {Nat.is_lt(ConstPos(Ks.KS(), x, 18n), Nat.add(18n, _)) == True{} : Bool}; ks.pos.lt(Ks.KS(), x, 18n, hhas))
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {Nat.is_lt(ConstPos(Ks.KS(), x, 18n), _) == True{} : Bool}
      K.lt.le.lt(ConstPos(Ks.KS(), x, 18n), 92n, n, hlt92, K.le.trans(92n, 120n, n, {==}, h120))
    case Sh.Exp.var{_} _:
      %Equal.sym(Nat, Nat.add(n, 1n), 1n+n, nat.add1(n)) : {Nat.is_lt(n, _) == True{} : Bool}
      Rw.nat.lt.succ(n)
    case Sh.Exp.at{_, +i} _:
      %Equal.sym(Nat, Nat.add(n, 2n+Exp.size(i)), 2n+Nat.add(n, Exp.size(i)),
         Equal.trans(Nat, Nat.add(n, 2n+Exp.size(i)), 1n+Nat.add(n, 1n+Exp.size(i)), 2n+Nat.add(n, Exp.size(i)), K.add.succ(n, 1n+Exp.size(i)),
           Equal.cong(Nat, Nat, k => 1n+k, Nat.add(n, 1n+Exp.size(i)), 1n+Nat.add(n, Exp.size(i)), K.add.succ(n, Exp.size(i))))) :
        {Nat.is_lt(1n+Nat.add(n, Exp.size(i)), _) == True{} : Bool}
      Rw.nat.lt.succ(1n+Nat.add(n, Exp.size(i)))
    case Sh.Exp.op{+o, +x, +y} _:
      +j = Nat.add(n, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      +eq : {Nat.add(u, Bin.size(Sh.Bin.is_test(o))) == Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(j, Exp.size(y)), Bin.size(Sh.Bin.is_test(o))), Nat.add(j, Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o)))),
          Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))),
          K.add.assoc(j, Exp.size(y), Bin.size(Sh.Bin.is_test(o))), K.add.assoc(n, Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o)))))
      %eq : {Nat.is_lt(Bool.pick(Nat, Sh.Bin.is_test(o), 1n+u, u), _) == True{} : Bool}
      bin.id.lt(Sh.Bin.is_test(o), u)
    case Sh.Exp.ones{+x} _:
      %Equal.sym(Nat, Nat.add(n, 1n+Exp.size(x)), 1n+Nat.add(n, Exp.size(x)), K.add.succ(n, Exp.size(x))) : {Nat.is_lt(Nat.add(n, Exp.size(x)), _) == True{} : Bool}
      Rw.nat.lt.succ(Nat.add(n, Exp.size(x)))
    case Sh.Exp.pick{+c, +x, +y} _:
      +t = Nat.add(n, Exp.size(c))
      +j = Nat.add(1n+t, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      +eq : {1n+u == Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))) : Nat} =
        Equal.trans(Nat, 1n+Nat.add(j, Exp.size(y)), Nat.add(j, 1n+Exp.size(y)), Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
          Equal.sym(Nat, Nat.add(j, 1n+Exp.size(y)), 1n+Nat.add(j, Exp.size(y)), K.add.succ(j, Exp.size(y))),
          Equal.trans(Nat, Nat.add(Nat.add(1n+t, Exp.size(x)), 1n+Exp.size(y)), 1n+Nat.add(t, Nat.add(Exp.size(x), 1n+Exp.size(y))),
            Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
            K.add.assoc(1n+t, Exp.size(x), 1n+Exp.size(y)),
            Equal.trans(Nat, 1n+Nat.add(t, Nat.add(Exp.size(x), 1n+Exp.size(y))), Nat.add(t, 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))),
              Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
              Equal.sym(Nat, Nat.add(t, 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))), 1n+Nat.add(t, Nat.add(Exp.size(x), 1n+Exp.size(y))),
                K.add.succ(t, Nat.add(Exp.size(x), 1n+Exp.size(y)))),
              K.add.assoc(n, Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))))))
      %eq : {Nat.is_lt(u, _) == True{} : Bool}
      Rw.nat.lt.succ(u)
    case Sh.Exp.lane{} _:
      %Equal.sym(Nat, Nat.add(n, 2n), 2n+n, nat.add2(n)) : {Nat.is_lt(1n+n, _) == True{} : Bool}
      Rw.nat.lt.succ(1n+n)

def vs.bin.below(is_test: Bool, +n: Nat, +vs: Tr.Tree<Sx.Ty>, +k: Nat,
  +fh: {N.fits(32n, Nat.add(n, Bin.size(is_test))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool}, +hlt: {Nat.is_lt(k, n) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Ty, VsTree.bin(is_test, n, vs), U.U(k)) == Tr.Tree.get(Sx.Ty, vs, U.U(k)) : Maybe<&2, Sx.Ty>}:
  match is_test fh:
    case True{} +fh2:
      +fn1 = N.fits.le(32n, 1n+n, Nat.add(n, 2n), (%Equal.sym(Nat, Nat.add(n, 2n), 2n+n, nat.add2(n)) : {Nat.is_le(1n+n, _) == True{} : Bool}; K.le.succ(1n+n, 1n+n, K.le.refl(1n+n))), fh2)
      +fn = N.fits.le(32n, n, 1n+n, K.le.succ(n, n, K.le.refl(n)), fn1)
      +vs1 = Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.bool())
      Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, vs1, U.U(1n+n), Tt.Ty.word()), U.U(k)), Tr.Tree.get(Sx.Ty, vs1, U.U(k)), Tr.Tree.get(Sx.Ty, vs, U.U(k)),
        T.other(Sx.Ty, U.U(k), U.U(1n+n), Tt.Ty.word(), vs1, u32.ne.of.lt(k, 1n+n, fk, fn1, K.lt.succ(k, n, hlt))),
        T.other(Sx.Ty, U.U(k), U.U(n), Tt.Ty.bool(), vs, u32.ne.of.lt(k, n, fk, fn, hlt)))
    case False{} +fh1:
      +fn = N.fits.le(32n, n, Nat.add(n, 1n), K.le.add(n, 1n), fh1)
      T.other(Sx.Ty, U.U(k), U.U(n), Tt.Ty.word(), vs, u32.ne.of.lt(k, n, fk, fn, hlt))

def vs.exp.below(e: Sh.Exp, +n: Nat, +vs: Tr.Tree<Sx.Ty>, +k: Nat,
  +fh: {N.fits(32n, Nat.add(n, Exp.size(e))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool}, +hlt: {Nat.is_lt(k, n) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Ty, VsTree.exp(e, n, vs), U.U(k)) == Tr.Tree.get(Sx.Ty, vs, U.U(k)) : Maybe<&2, Sx.Ty>}:
  match e fh:
    case Sh.Exp.k{_} _:
      {==}
    case Sh.Exp.var{_} +fh1:
      +fn = N.fits.le(32n, n, Nat.add(n, 1n), K.le.add(n, 1n), fh1)
      T.other(Sx.Ty, U.U(k), U.U(n), Tt.Ty.word(), vs, u32.ne.of.lt(k, n, fk, fn, hlt))
    case Sh.Exp.at{_, +i} +fh0:
      +j = Nat.add(n, Exp.size(i))
      +eq2 : {Nat.add(n, 2n+Exp.size(i)) == 2n+j : Nat} =
        Equal.trans(Nat, Nat.add(n, 2n+Exp.size(i)), 1n+Nat.add(n, 1n+Exp.size(i)), 2n+j, K.add.succ(n, 1n+Exp.size(i)),
          Equal.cong(Nat, Nat, m => 1n+m, Nat.add(n, 1n+Exp.size(i)), 1n+j, K.add.succ(n, Exp.size(i))))
      +fj2 : {N.fits(32n, 2n+j) == True{} : Bool} = (%eq2 : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fj1 = N.fits.le(32n, 1n+j, 2n+j, K.le.succ(1n+j, 1n+j, K.le.refl(1n+j)), fj2)
      +fj = N.fits.le(32n, j, 1n+j, K.le.succ(j, j, K.le.refl(j)), fj1)
      +hkj = K.lt.le.lt(k, n, j, hlt, K.le.add(n, Exp.size(i)))
      +vi = VsTree.exp(i, n, vs)
      +v1 = Tr.Tree.set(Sx.Ty, vi, U.U(j), Tt.Ty.to_word())
      Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, v1, U.U(1n+j), Tt.Ty.word()), U.U(k)), Tr.Tree.get(Sx.Ty, v1, U.U(k)), Tr.Tree.get(Sx.Ty, vs, U.U(k)),
        T.other(Sx.Ty, U.U(k), U.U(1n+j), Tt.Ty.word(), v1, u32.ne.of.lt(k, 1n+j, fk, fj1, K.lt.succ(k, j, hkj))),
        Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, v1, U.U(k)), Tr.Tree.get(Sx.Ty, vi, U.U(k)), Tr.Tree.get(Sx.Ty, vs, U.U(k)),
          T.other(Sx.Ty, U.U(k), U.U(j), Tt.Ty.to_word(), vi, u32.ne.of.lt(k, j, fk, fj, hkj)),
          vs.exp.below(i, n, vs, k, fj, fk, hlt)))
    case Sh.Exp.op{+o, +x, +y} +fh0:
      +j = Nat.add(n, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      +eq : {Nat.add(u, Bin.size(Sh.Bin.is_test(o))) == Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(j, Exp.size(y)), Bin.size(Sh.Bin.is_test(o))), Nat.add(j, Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o)))),
          Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))),
          K.add.assoc(j, Exp.size(y), Bin.size(Sh.Bin.is_test(o))), K.add.assoc(n, Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o)))))
      +fb : {N.fits(32n, Nat.add(u, Bin.size(Sh.Bin.is_test(o)))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(u, Bin.size(Sh.Bin.is_test(o))), Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))), eq) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fu = N.fits.le(32n, u, Nat.add(u, Bin.size(Sh.Bin.is_test(o))), K.le.add(u, Bin.size(Sh.Bin.is_test(o))), fb)
      +fj = N.fits.le(32n, j, u, K.le.add(j, Exp.size(y)), fu)
      +hkj = K.lt.le.lt(k, n, j, hlt, K.le.add(n, Exp.size(x)))
      +hku = K.lt.le.lt(k, j, u, hkj, K.le.add(j, Exp.size(y)))
      +vx = VsTree.exp(x, n, vs)
      +vy = VsTree.exp(y, j, vx)
      Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, VsTree.bin(Sh.Bin.is_test(o), u, vy), U.U(k)), Tr.Tree.get(Sx.Ty, vy, U.U(k)), Tr.Tree.get(Sx.Ty, vs, U.U(k)),
        vs.bin.below(Sh.Bin.is_test(o), u, vy, k, fb, fk, hku),
        Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vy, U.U(k)), Tr.Tree.get(Sx.Ty, vx, U.U(k)), Tr.Tree.get(Sx.Ty, vs, U.U(k)),
          vs.exp.below(y, j, vx, k, fu, fk, hkj), vs.exp.below(x, n, vs, k, fj, fk, hlt)))
    case Sh.Exp.ones{+x} +fh0:
      +j = Nat.add(n, Exp.size(x))
      +fj1 : {N.fits(32n, 1n+j) == True{} : Bool} = (%K.add.succ(n, Exp.size(x)) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fj = N.fits.le(32n, j, 1n+j, K.le.succ(j, j, K.le.refl(j)), fj1)
      +vx = VsTree.exp(x, n, vs)
      Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, vx, U.U(j), Tt.Ty.word()), U.U(k)), Tr.Tree.get(Sx.Ty, vx, U.U(k)), Tr.Tree.get(Sx.Ty, vs, U.U(k)),
        T.other(Sx.Ty, U.U(k), U.U(j), Tt.Ty.word(), vx, u32.ne.of.lt(k, j, fk, fj, K.lt.le.lt(k, n, j, hlt, K.le.add(n, Exp.size(x))))),
        vs.exp.below(x, n, vs, k, fj, fk, hlt))
    case Sh.Exp.pick{+c, +x, +y} +fh0:
      +t = Nat.add(n, Exp.size(c))
      +j = Nat.add(1n+t, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      +eq : {1n+u == Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))) : Nat} =
        Equal.trans(Nat, 1n+Nat.add(j, Exp.size(y)), Nat.add(j, 1n+Exp.size(y)), Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
          Equal.sym(Nat, Nat.add(j, 1n+Exp.size(y)), 1n+Nat.add(j, Exp.size(y)), K.add.succ(j, Exp.size(y))),
          Equal.trans(Nat, Nat.add(Nat.add(1n+t, Exp.size(x)), 1n+Exp.size(y)), 1n+Nat.add(t, Nat.add(Exp.size(x), 1n+Exp.size(y))),
            Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
            K.add.assoc(1n+t, Exp.size(x), 1n+Exp.size(y)),
            Equal.trans(Nat, 1n+Nat.add(t, Nat.add(Exp.size(x), 1n+Exp.size(y))), Nat.add(t, 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))),
              Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
              Equal.sym(Nat, Nat.add(t, 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))), 1n+Nat.add(t, Nat.add(Exp.size(x), 1n+Exp.size(y))),
                K.add.succ(t, Nat.add(Exp.size(x), 1n+Exp.size(y)))),
              K.add.assoc(n, Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))))))
      +fu1 : {N.fits(32n, 1n+u) == True{} : Bool} = (%Equal.sym(Nat, 1n+u, Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))), eq) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fu = N.fits.le(32n, u, 1n+u, K.le.succ(u, u, K.le.refl(u)), fu1)
      +fj = N.fits.le(32n, j, u, K.le.add(j, Exp.size(y)), fu)
      +ft1 = N.fits.le(32n, 1n+t, j, K.le.add(1n+t, Exp.size(x)), fj)
      +ft = N.fits.le(32n, t, 1n+t, K.le.succ(t, t, K.le.refl(t)), ft1)
      +hkt = K.lt.le.lt(k, n, t, hlt, K.le.add(n, Exp.size(c)))
      +hkt1 = K.lt.succ(k, t, hkt)
      +hkj = K.lt.le.lt(k, 1n+t, j, hkt1, K.le.add(1n+t, Exp.size(x)))
      +hku = K.lt.le.lt(k, j, u, hkj, K.le.add(j, Exp.size(y)))
      +vc0 = VsTree.exp(c, n, vs)
      +vc = Tr.Tree.set(Sx.Ty, vc0, U.U(t), Tt.Ty.bool())
      +vx = VsTree.exp(x, 1n+t, vc)
      +vy = VsTree.exp(y, j, vx)
      Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, vy, U.U(u), Tt.Ty.word()), U.U(k)), Tr.Tree.get(Sx.Ty, vy, U.U(k)), Tr.Tree.get(Sx.Ty, vs, U.U(k)),
        T.other(Sx.Ty, U.U(k), U.U(u), Tt.Ty.word(), vy, u32.ne.of.lt(k, u, fk, fu, hku)),
        Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vy, U.U(k)), Tr.Tree.get(Sx.Ty, vx, U.U(k)), Tr.Tree.get(Sx.Ty, vs, U.U(k)),
          vs.exp.below(y, j, vx, k, fu, fk, hkj),
          Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vx, U.U(k)), Tr.Tree.get(Sx.Ty, vc, U.U(k)), Tr.Tree.get(Sx.Ty, vs, U.U(k)),
            vs.exp.below(x, 1n+t, vc, k, fj, fk, hkt1),
            Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vc, U.U(k)), Tr.Tree.get(Sx.Ty, vc0, U.U(k)), Tr.Tree.get(Sx.Ty, vs, U.U(k)),
              T.other(Sx.Ty, U.U(k), U.U(t), Tt.Ty.bool(), vc0, u32.ne.of.lt(k, t, fk, ft, hkt)),
              vs.exp.below(c, n, vs, k, ft, fk, hlt)))))
    case Sh.Exp.lane{} +fh2:
      +fn1 = N.fits.le(32n, 1n+n, Nat.add(n, 2n), (%Equal.sym(Nat, Nat.add(n, 2n), 2n+n, nat.add2(n)) : {Nat.is_le(1n+n, _) == True{} : Bool}; K.le.succ(1n+n, 1n+n, K.le.refl(1n+n))), fh2)
      +fn = N.fits.le(32n, n, 1n+n, K.le.succ(n, n, K.le.refl(n)), fn1)
      +v1 = Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.three())
      Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, v1, U.U(1n+n), Tt.Ty.word()), U.U(k)), Tr.Tree.get(Sx.Ty, v1, U.U(k)), Tr.Tree.get(Sx.Ty, vs, U.U(k)),
        T.other(Sx.Ty, U.U(k), U.U(1n+n), Tt.Ty.word(), v1, u32.ne.of.lt(k, 1n+n, fk, fn1, K.lt.succ(k, n, hlt))),
        T.other(Sx.Ty, U.U(k), U.U(n), Tt.Ty.three(), vs, u32.ne.of.lt(k, n, fk, fn, hlt)))

def base.vs.bin(is_test: Bool, +n: Nat, +vs: Tr.Tree<Sx.Ty>, +fh: {N.fits(32n, Nat.add(n, Bin.size(is_test))) == True{} : Bool},
  +h120: {Nat.is_le(120n, n) == True{} : Bool}, bv: BaseVs(vs)) -> BaseVs(VsTree.bin(is_test, n, vs)):
  match is_test fh:
    case True{} +fh2:
      +fn1 = N.fits.le(32n, 1n+n, Nat.add(n, 2n), (%Equal.sym(Nat, Nat.add(n, 2n), 2n+n, nat.add2(n)) : {Nat.is_le(1n+n, _) == True{} : Bool}; K.le.succ(1n+n, 1n+n, K.le.refl(1n+n))), fh2)
      +fn = N.fits.le(32n, n, 1n+n, K.le.succ(n, n, K.le.refl(n)), fn1)
      base.vs.set(Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.bool()), 1n+n, Tt.Ty.word(), fn1, K.le.succ(120n, n, h120),
        base.vs.set(vs, n, Tt.Ty.bool(), fn, h120, bv))
    case False{} +fh1:
      +fn = N.fits.le(32n, n, Nat.add(n, 1n), K.le.add(n, 1n), fh1)
      base.vs.set(vs, n, Tt.Ty.word(), fn, h120, bv)

def base.vs.exp(e: Sh.Exp, +n: Nat, +vs: Tr.Tree<Sx.Ty>, +fh: {N.fits(32n, Nat.add(n, Exp.size(e))) == True{} : Bool},
  +h120: {Nat.is_le(120n, n) == True{} : Bool}, bv: BaseVs(vs)) -> BaseVs(VsTree.exp(e, n, vs)):
  match e fh:
    case Sh.Exp.k{_} _:
      bv
    case Sh.Exp.var{_} +fh1:
      base.vs.set(vs, n, Tt.Ty.word(), N.fits.le(32n, n, Nat.add(n, 1n), K.le.add(n, 1n), fh1), h120, bv)
    case Sh.Exp.at{_, +i} +fh0:
      +j = Nat.add(n, Exp.size(i))
      +eq2 : {Nat.add(n, 2n+Exp.size(i)) == 2n+j : Nat} =
        Equal.trans(Nat, Nat.add(n, 2n+Exp.size(i)), 1n+Nat.add(n, 1n+Exp.size(i)), 2n+j, K.add.succ(n, 1n+Exp.size(i)),
          Equal.cong(Nat, Nat, m => 1n+m, Nat.add(n, 1n+Exp.size(i)), 1n+j, K.add.succ(n, Exp.size(i))))
      +fj2 : {N.fits(32n, 2n+j) == True{} : Bool} = (%eq2 : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fj1 = N.fits.le(32n, 1n+j, 2n+j, K.le.succ(1n+j, 1n+j, K.le.refl(1n+j)), fj2)
      +fj = N.fits.le(32n, j, 1n+j, K.le.succ(j, j, K.le.refl(j)), fj1)
      +hj = K.le.trans(120n, n, j, h120, K.le.add(n, Exp.size(i)))
      +vi = VsTree.exp(i, n, vs)
      base.vs.set(Tr.Tree.set(Sx.Ty, vi, U.U(j), Tt.Ty.to_word()), 1n+j, Tt.Ty.word(), fj1, K.le.succ(120n, j, hj),
        base.vs.set(vi, j, Tt.Ty.to_word(), fj, hj, base.vs.exp(i, n, vs, fj, h120, bv)))
    case Sh.Exp.op{+o, +x, +y} +fh0:
      +j = Nat.add(n, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      +eq : {Nat.add(u, Bin.size(Sh.Bin.is_test(o))) == Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(j, Exp.size(y)), Bin.size(Sh.Bin.is_test(o))), Nat.add(j, Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o)))),
          Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))),
          K.add.assoc(j, Exp.size(y), Bin.size(Sh.Bin.is_test(o))), K.add.assoc(n, Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o)))))
      +fb : {N.fits(32n, Nat.add(u, Bin.size(Sh.Bin.is_test(o)))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(u, Bin.size(Sh.Bin.is_test(o))), Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))), eq) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fu = N.fits.le(32n, u, Nat.add(u, Bin.size(Sh.Bin.is_test(o))), K.le.add(u, Bin.size(Sh.Bin.is_test(o))), fb)
      +fj = N.fits.le(32n, j, u, K.le.add(j, Exp.size(y)), fu)
      +hj = K.le.trans(120n, n, j, h120, K.le.add(n, Exp.size(x)))
      +hu = K.le.trans(120n, j, u, hj, K.le.add(j, Exp.size(y)))
      base.vs.bin(Sh.Bin.is_test(o), u, VsTree.exp(y, j, VsTree.exp(x, n, vs)), fb, hu,
        base.vs.exp(y, j, VsTree.exp(x, n, vs), fu, hj, base.vs.exp(x, n, vs, fj, h120, bv)))
    case Sh.Exp.ones{+x} +fh0:
      +j = Nat.add(n, Exp.size(x))
      +fj1 : {N.fits(32n, 1n+j) == True{} : Bool} = (%K.add.succ(n, Exp.size(x)) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fj = N.fits.le(32n, j, 1n+j, K.le.succ(j, j, K.le.refl(j)), fj1)
      base.vs.set(VsTree.exp(x, n, vs), j, Tt.Ty.word(), fj, K.le.trans(120n, n, j, h120, K.le.add(n, Exp.size(x))), base.vs.exp(x, n, vs, fj, h120, bv))
    case Sh.Exp.pick{+c, +x, +y} +fh0:
      +t = Nat.add(n, Exp.size(c))
      +j = Nat.add(1n+t, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      +eq : {1n+u == Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))) : Nat} =
        Equal.trans(Nat, 1n+Nat.add(j, Exp.size(y)), Nat.add(j, 1n+Exp.size(y)), Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
          Equal.sym(Nat, Nat.add(j, 1n+Exp.size(y)), 1n+Nat.add(j, Exp.size(y)), K.add.succ(j, Exp.size(y))),
          Equal.trans(Nat, Nat.add(Nat.add(1n+t, Exp.size(x)), 1n+Exp.size(y)), 1n+Nat.add(t, Nat.add(Exp.size(x), 1n+Exp.size(y))),
            Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
            K.add.assoc(1n+t, Exp.size(x), 1n+Exp.size(y)),
            Equal.trans(Nat, 1n+Nat.add(t, Nat.add(Exp.size(x), 1n+Exp.size(y))), Nat.add(t, 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))),
              Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
              Equal.sym(Nat, Nat.add(t, 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))), 1n+Nat.add(t, Nat.add(Exp.size(x), 1n+Exp.size(y))),
                K.add.succ(t, Nat.add(Exp.size(x), 1n+Exp.size(y)))),
              K.add.assoc(n, Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))))))
      +fu1 : {N.fits(32n, 1n+u) == True{} : Bool} = (%Equal.sym(Nat, 1n+u, Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))), eq) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fu = N.fits.le(32n, u, 1n+u, K.le.succ(u, u, K.le.refl(u)), fu1)
      +fj = N.fits.le(32n, j, u, K.le.add(j, Exp.size(y)), fu)
      +ft1 = N.fits.le(32n, 1n+t, j, K.le.add(1n+t, Exp.size(x)), fj)
      +ft = N.fits.le(32n, t, 1n+t, K.le.succ(t, t, K.le.refl(t)), ft1)
      +ht = K.le.trans(120n, n, t, h120, K.le.add(n, Exp.size(c)))
      +ht1 = K.le.succ(120n, t, ht)
      +hj = K.le.trans(120n, 1n+t, j, ht1, K.le.add(1n+t, Exp.size(x)))
      +hu = K.le.trans(120n, j, u, hj, K.le.add(j, Exp.size(y)))
      +vc = Tr.Tree.set(Sx.Ty, VsTree.exp(c, n, vs), U.U(t), Tt.Ty.bool())
      base.vs.set(VsTree.exp(y, j, VsTree.exp(x, 1n+t, vc)), u, Tt.Ty.word(), fu, hu,
        base.vs.exp(y, j, VsTree.exp(x, 1n+t, vc), fu, hj,
          base.vs.exp(x, 1n+t, vc, fj, ht1, base.vs.set(VsTree.exp(c, n, vs), t, Tt.Ty.bool(), ft, ht, base.vs.exp(c, n, vs, ft, h120, bv)))))
    case Sh.Exp.lane{} +fh2:
      +fn1 = N.fits.le(32n, 1n+n, Nat.add(n, 2n), (%Equal.sym(Nat, Nat.add(n, 2n), 2n+n, nat.add2(n)) : {Nat.is_le(1n+n, _) == True{} : Bool}; K.le.succ(1n+n, 1n+n, K.le.refl(1n+n))), fh2)
      +fn = N.fits.le(32n, n, 1n+n, K.le.succ(n, n, K.le.refl(n)), fn1)
      base.vs.set(Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.three()), 1n+n, Tt.Ty.word(), fn1, K.le.succ(120n, n, h120),
        base.vs.set(vs, n, Tt.Ty.three(), fn, h120, bv))

def vs.bin.id(is_test: Bool, +u: Nat, +vs: Tr.Tree<Sx.Ty>) ->
  {Tr.Tree.get(Sx.Ty, VsTree.bin(is_test, u, vs), Tt.Bin.id(is_test, U.U(u))) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}:
  match is_test:
    case True{}:
      T.set(Sx.Ty, U.U(1n+u), Tt.Ty.word(), Tr.Tree.set(Sx.Ty, vs, U.U(u), Tt.Ty.bool()))
    case False{}:
      T.set(Sx.Ty, U.U(u), Tt.Ty.word(), vs)

def vs.exp.id(e: Sh.Exp, +n: Nat, +vs: Tr.Tree<Sx.Ty>, +he: {ExpOk(e) == True{} : Bool}, bv: BaseVs(vs)) ->
  {Tr.Tree.get(Sx.Ty, VsTree.exp(e, n, vs), Tt.Exp.id(e, Ks.Ids0(), U.U(n))) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}:
  match e he:
    case Sh.Exp.k{+x} +hhas:
      base.vs.const(vs, x, hhas, bv)
    case Sh.Exp.var{_} _:
      T.set(Sx.Ty, U.U(n), Tt.Ty.word(), vs)
    case Sh.Exp.at{_, +i} _:
      +j = Nat.add(n, Exp.size(i))
      %Equal.sym(U32, Tt.Exp.next(i, U.U(n)), U.U(j), exp.next.size(i, n)) :
        {Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, Tr.Tree.set(Sx.Ty, VsTree.exp(i, n, vs), U.U(j), Tt.Ty.to_word()), U.U(1n+j), Tt.Ty.word()), U32.inc(_)) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}
      T.set(Sx.Ty, U.U(1n+j), Tt.Ty.word(), Tr.Tree.set(Sx.Ty, VsTree.exp(i, n, vs), U.U(j), Tt.Ty.to_word()))
    case Sh.Exp.op{+o, +x, +y} _:
      +j = Nat.add(n, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      +eu : {Tt.Exp.next(y, Tt.Exp.next(x, U.U(n))) == U.U(u) : U32} =
        Equal.trans(U32, Tt.Exp.next(y, Tt.Exp.next(x, U.U(n))), Tt.Exp.next(y, U.U(j)), U.U(u),
          Equal.cong(U32, U32, z => Tt.Exp.next(y, z), Tt.Exp.next(x, U.U(n)), U.U(j), exp.next.size(x, n)), exp.next.size(y, j))
      %Equal.sym(U32, Tt.Exp.next(y, Tt.Exp.next(x, U.U(n))), U.U(u), eu) :
        {Tr.Tree.get(Sx.Ty, VsTree.bin(Sh.Bin.is_test(o), u, VsTree.exp(y, j, VsTree.exp(x, n, vs))), Tt.Bin.id(Sh.Bin.is_test(o), _)) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}
      vs.bin.id(Sh.Bin.is_test(o), u, VsTree.exp(y, j, VsTree.exp(x, n, vs)))
    case Sh.Exp.ones{+x} _:
      +j = Nat.add(n, Exp.size(x))
      %Equal.sym(U32, Tt.Exp.next(x, U.U(n)), U.U(j), exp.next.size(x, n)) :
        {Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, VsTree.exp(x, n, vs), U.U(j), Tt.Ty.word()), _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}
      T.set(Sx.Ty, U.U(j), Tt.Ty.word(), VsTree.exp(x, n, vs))
    case Sh.Exp.pick{+c, +x, +y} _:
      +t = Nat.add(n, Exp.size(c))
      +j = Nat.add(1n+t, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      +ej : {Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n)))) == U.U(j) : U32} =
        Equal.trans(U32, Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n)))), Tt.Exp.next(x, U.U(1n+t)), U.U(j),
          Equal.cong(U32, U32, z => Tt.Exp.next(x, U32.inc(z)), Tt.Exp.next(c, U.U(n)), U.U(t), exp.next.size(c, n)), exp.next.size(x, 1n+t))
      +eu : {Tt.Exp.next(y, Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n))))) == U.U(u) : U32} =
        Equal.trans(U32, Tt.Exp.next(y, Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n))))), Tt.Exp.next(y, U.U(j)), U.U(u),
          Equal.cong(U32, U32, z => Tt.Exp.next(y, z), Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n)))), U.U(j), ej), exp.next.size(y, j))
      +vc = Tr.Tree.set(Sx.Ty, VsTree.exp(c, n, vs), U.U(t), Tt.Ty.bool())
      %Equal.sym(U32, Tt.Exp.next(y, Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n))))), U.U(u), eu) :
        {Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, VsTree.exp(y, j, VsTree.exp(x, 1n+t, vc)), U.U(u), Tt.Ty.word()), _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}
      T.set(Sx.Ty, U.U(u), Tt.Ty.word(), VsTree.exp(y, j, VsTree.exp(x, 1n+t, vc)))
    case Sh.Exp.lane{} _:
      T.set(Sx.Ty, U.U(1n+n), Tt.Ty.word(), Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.three()))

def block.types.place(+b: U32, +ix: U32, +p: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hbuf: {Tr.Tree.get(Sx.Ty, vs, U32.add(14, b)) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>},
  +h0: {Tr.Tree.get(Sx.Ty, vs, 18) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>},
  +hi: {Tr.Tree.get(Sx.Ty, vs, ix) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Tt.Place.ins(b, ix, Ks.Ids0(), p), rest}, True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, U32.add(14, b)), Some{Ty.to_buf()}, hbuf) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.bind(&2, Va.Points, Bool, Maybe.bind(&2, Sx.Ty, Va.Points, _, t => Va.Ty.points(t)),
       q => Maybe.map(&2, Va.Points, Bool, r => Va.Points.chains(q, r, [18, ix], vs, Known0(f0)), Some{Va.Points{2, Tt.Ty.word()}}))), True{}), False{}, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, 18), Some{Tt.Ty.word()}, h0) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, q => Sx.Ty.is_eq(q, Tt.Ty.word()),
       Bool.pick(Maybe<&2, Sx.Ty>, Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, i => Va.Ty.is_int(i), _)),
         Maybe.bind(&2, Sx.Ty, Sx.Ty, Va.Ty.chosen(Tt.Ty.buffer(), Va.Known.number(Known0(f0), 18)), q => Va.Ty.chain([ix], q, vs, Known0(f0))), None{}))), True{}),
       False{}, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  %Equal.sym(Maybe<&2, U32>, Va.Known.number(Known0(f0), 18), Some{0}, known0.num18(f0)) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, q => Sx.Ty.is_eq(q, Tt.Ty.word()),
       Maybe.bind(&2, Sx.Ty, Sx.Ty, Va.Ty.chosen(Tt.Ty.buffer(), _), q => Va.Ty.chain([ix], q, vs, Known0(f0))))), True{}),
       False{}, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, ix), Some{Tt.Ty.word()}, hi) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, q => Sx.Ty.is_eq(q, Tt.Ty.word()),
       Bool.pick(Maybe<&2, Sx.Ty>, Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, i => Va.Ty.is_int(i), _)), Some{Tt.Ty.word()}, None{}))), True{}),
       False{}, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  {==}

def block.types.test(+x: U32, +t: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>},
  +h0: {Tr.Tree.get(Sx.Ty, vs, 18) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Tt.Test.ins(x, Ks.Ids0(), t), rest}, True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, t, Tt.Ty.bool()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, x), Some{Tt.Ty.word()}, hx) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Va.Pure.is_valid(Sx.Opc.INotEqual{}, ts, Nil{}, Tt.Ty.bool()),
       Maybe.bind(&2, Sx.Ty, List<&2, Sx.Ty>, _, a => Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>, ts => Con{a, ts}, Va.Env.types([18], vs))))), True{}),
       False{}, Tr.Tree.set(Sx.Ty, vs, t, Tt.Ty.bool()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, t, Tt.Ty.bool()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, 18), Some{Tt.Ty.word()}, h0) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Va.Pure.is_valid(Sx.Opc.INotEqual{}, ts, Nil{}, Tt.Ty.bool()),
       Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>, ts => Con{Tt.Ty.word(), ts}, Maybe.bind(&2, Sx.Ty, List<&2, Sx.Ty>, _, b => Some{[b]})))), True{}),
       False{}, Tr.Tree.set(Sx.Ty, vs, t, Tt.Ty.bool()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, t, Tt.Ty.bool()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  {==}

def block.types.select(+c: U32, +x: U32, +y: U32, +r: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hc: {Tr.Tree.get(Sx.Ty, vs, c) == Some{Tt.Ty.bool()} : Maybe<&2, Sx.Ty>},
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>},
  +hy: {Tr.Tree.get(Sx.Ty, vs, y) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Tt.Pure(r, Tt.Ty.word(), Sx.Opc.Select{}, [c, x, y]), rest}, True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, c), Some{Tt.Ty.bool()}, hc) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Va.Pure.is_valid(Sx.Opc.Select{}, ts, Nil{}, Tt.Ty.word()),
       Maybe.bind(&2, Sx.Ty, List<&2, Sx.Ty>, _, a => Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>, ts => Con{a, ts}, Va.Env.types([x, y], vs))))), True{}),
       False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, x), Some{Tt.Ty.word()}, hx) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Va.Pure.is_valid(Sx.Opc.Select{}, ts, Nil{}, Tt.Ty.word()),
       Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>, ts => Con{Tt.Ty.bool(), ts},
         Maybe.bind(&2, Sx.Ty, List<&2, Sx.Ty>, _, b => Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>, ts => Con{b, ts}, Va.Env.types([y], vs)))))), True{}),
       False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, y), Some{Tt.Ty.word()}, hy) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Va.Pure.is_valid(Sx.Opc.Select{}, ts, Nil{}, Tt.Ty.word()),
       Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>, ts => Con{Tt.Ty.bool(), ts},
         Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>, ts => Con{Tt.Ty.word(), ts}, Maybe.bind(&2, Sx.Ty, List<&2, Sx.Ty>, _, z => Some{[z]}))))), True{}),
       False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  {==}

def pure.bin.valid(o: Sh.Bin) ->
  {Va.Pure.is_valid(Tt.Bin.opc(o), [Tt.Ty.word(), Tt.Ty.word()], Nil{}, Bool.pick(Sx.Ty, Sh.Bin.is_test(o), Tt.Ty.bool(), Tt.Ty.word())) == True{} : Bool}:
  match o:
    case Sh.Bin.add{}:
      {==}
    case Sh.Bin.sub{}:
      {==}
    case Sh.Bin.mul{}:
      {==}
    case Sh.Bin.div{}:
      {==}
    case Sh.Bin.mod{}:
      {==}
    case Sh.Bin.and{}:
      {==}
    case Sh.Bin.or{}:
      {==}
    case Sh.Bin.xor{}:
      {==}
    case Sh.Bin.shl{}:
      {==}
    case Sh.Bin.shr{}:
      {==}
    case Sh.Bin.eq{}:
      {==}
    case Sh.Bin.ne{}:
      {==}
    case Sh.Bin.lt{}:
      {==}
    case Sh.Bin.ge{}:
      {==}

def block.types.pure2(+o: Sx.Opc, +ty: Sx.Ty, +r: U32, +x: U32, +y: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hv: {Va.Pure.is_valid(o, [Tt.Ty.word(), Tt.Ty.word()], Nil{}, ty) == True{} : Bool},
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>},
  +hy: {Tr.Tree.get(Sx.Ty, vs, y) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Tt.Pure(r, ty, o, [x, y]), rest}, True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, ty), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, x), Some{Tt.Ty.word()}, hx) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Va.Pure.is_valid(o, ts, Nil{}, ty),
       Maybe.bind(&2, Sx.Ty, List<&2, Sx.Ty>, _, a => Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>, ts => Con{a, ts}, Va.Env.types([y], vs))))), True{}),
       False{}, Tr.Tree.set(Sx.Ty, vs, r, ty), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, ty), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, y), Some{Tt.Ty.word()}, hy) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Va.Pure.is_valid(o, ts, Nil{}, ty),
       Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>, ts => Con{Tt.Ty.word(), ts}, Maybe.bind(&2, Sx.Ty, List<&2, Sx.Ty>, _, b => Some{[b]})))), True{}),
       False{}, Tr.Tree.set(Sx.Ty, vs, r, ty), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, ty), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  %Equal.sym(Bool, Va.Pure.is_valid(o, [Tt.Ty.word(), Tt.Ty.word()], Nil{}, ty), True{}, hv) :
    {Va.Block.types(rest, Bool.and(_, True{}), False{}, Tr.Tree.set(Sx.Ty, vs, r, ty), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, ty), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  {==}

def block.types.bin.go(is_test: Bool, +o: Sx.Opc, +x: U32, +y: U32, +u: Nat, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hv: {Va.Pure.is_valid(o, [Tt.Ty.word(), Tt.Ty.word()], Nil{}, Bool.pick(Sx.Ty, is_test, Tt.Ty.bool(), Tt.Ty.word())) == True{} : Bool},
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>},
  +hy: {Tr.Tree.get(Sx.Ty, vs, y) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>},
  +fu: {N.fits(32n, u) == True{} : Bool}, +h120: {Nat.is_le(120n, u) == True{} : Bool}, bv: BaseVs(vs)) ->
  {Va.Block.types(Tt.Bin.ins(is_test, o, x, y, Ks.Ids0(), U.U(u), rest), True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, VsTree.bin(is_test, u, vs), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  match is_test hv:
    case True{} +hv1:
      +vs1 = Tr.Tree.set(Sx.Ty, vs, U.U(u), Tt.Ty.bool())
      +bv1 = base.vs.set(vs, u, Tt.Ty.bool(), fu, h120, bv)
      Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>,
        Va.Block.types(Con{Tt.Pure(U.U(u), Tt.Ty.bool(), o, [x, y]), Con{Tt.Pure(U.U(1n+u), Tt.Ty.word(), Sx.Opc.Select{}, [U.U(u), 19, 18]), rest}}, True{}, False{}, vs, Known0(f0), 0),
        Va.Block.types(Con{Tt.Pure(U.U(1n+u), Tt.Ty.word(), Sx.Opc.Select{}, [U.U(u), 19, 18]), rest}, True{}, False{}, vs1, Known0(f0), 0),
        Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs1, U.U(1n+u), Tt.Ty.word()), Known0(f0), 0),
        block.types.pure2(o, Tt.Ty.bool(), U.U(u), x, y, Con{Tt.Pure(U.U(1n+u), Tt.Ty.word(), Sx.Opc.Select{}, [U.U(u), 19, 18]), rest}, vs, f0, hv1, hx, hy),
        block.types.select(U.U(u), 19, 18, U.U(1n+u), rest, vs1, f0, T.set(Sx.Ty, U.U(u), Tt.Ty.bool(), vs), base.vs.one(vs1, bv1), base.vs.zero(vs1, bv1)))
    case False{} +hv0:
      block.types.pure2(o, Tt.Ty.word(), U.U(u), x, y, rest, vs, f0, hv0, hx, hy)

def block.types.load.var(+r: U32, +p: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hp: {Tr.Tree.get(Sx.Ty, vs, p) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Sx.Ins.load{r, Tt.Ty.word(), p, False{}}, rest}, True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, p), Some{Tt.Ty.to_var()}, hp) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, Va.Points, Bool, q => Va.Points.loads(q, Tt.Ty.word(), False{}),
       Maybe.bind(&2, Sx.Ty, Va.Points, _, t => Va.Ty.points(t)))), True{}), False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  {==}

def block.types.load.buf(+r: U32, +p: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hp: {Tr.Tree.get(Sx.Ty, vs, p) == Some{Tt.Ty.to_word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Sx.Ins.load{r, Tt.Ty.word(), p, True{}}, rest}, True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, p), Some{Tt.Ty.to_word()}, hp) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, Va.Points, Bool, q => Va.Points.loads(q, Tt.Ty.word(), True{}),
       Maybe.bind(&2, Sx.Ty, Va.Points, _, t => Va.Ty.points(t)))), True{}), False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  {==}

def block.types.bitcount(+r: U32, +x: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Tt.Pure(r, Tt.Ty.word(), Sx.Opc.BitCount{}, [x]), rest}, True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, x), Some{Tt.Ty.word()}, hx) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Va.Pure.is_valid(Sx.Opc.BitCount{}, ts, Nil{}, Tt.Ty.word()),
       Maybe.bind(&2, Sx.Ty, List<&2, Sx.Ty>, _, a => Some{[a]}))), True{}), False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  {==}

def block.types.lane(+n: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +h12: {Tr.Tree.get(Sx.Ty, vs, 12) == Some{Ty.to_three()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Sx.Ins.load{n, Tt.Ty.three(), 12, False{}}, Con{Sx.Ins.pure{U32.inc(n), Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [n], [0]}, rest}}, True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, Tr.Tree.set(Sx.Ty, vs, n, Tt.Ty.three()), U32.inc(n), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  +v1 = Tr.Tree.set(Sx.Ty, vs, n, Tt.Ty.three())
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, 12), Some{Ty.to_three()}, h12) :
    {Va.Block.types(Con{Sx.Ins.pure{U32.inc(n), Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [n], [0]}, rest},
       Bool.and(Va.Maybe.holds(Maybe.map(&2, Va.Points, Bool, q => Va.Points.loads(q, Tt.Ty.three(), False{}), Maybe.bind(&2, Sx.Ty, Va.Points, _, t => Va.Ty.points(t)))), True{}),
       False{}, v1, Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, v1, U32.inc(n), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, v1, n), Some{Tt.Ty.three()}, T.set(Sx.Ty, n, Tt.Ty.three(), vs)) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Va.Pure.is_valid(Sx.Opc.CompositeExtract{}, ts, [0], Tt.Ty.word()),
       Maybe.bind(&2, Sx.Ty, List<&2, Sx.Ty>, _, a => Some{[a]}))), True{}), False{}, Tr.Tree.set(Sx.Ty, v1, U32.inc(n), Tt.Ty.word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, v1, U32.inc(n), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  {==}

def block.types.exp(e: Sh.Exp, +n: Nat, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +he: {ExpOk(e) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(n, Exp.size(e))) == True{} : Bool},
  +h120: {Nat.is_le(120n, n) == True{} : Bool}, +bv: BaseVs(vs)) ->
  {Va.Block.types(Tt.Exp.ins(e, Ks.Ids0(), U.U(n), rest), True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, VsTree.exp(e, n, vs), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  match e he fh:
    case Sh.Exp.k{_} _ _:
      {==}
    case Sh.Exp.var{+i} +hi _:
      block.types.load.var(U.U(n), Sh.Ids.var(Ks.Ids0(), i), rest, vs, f0, base.vs.var(vs, i, hi, bv))
    case Sh.Exp.at{+b, +i} +hat +fh0:
      +hb = K.and.l(U32.is_lt(b, 4), ExpOk(i), hat)
      +hi = K.and.r(U32.is_lt(b, 4), ExpOk(i), hat)
      +j = Nat.add(n, Exp.size(i))
      +eq2 : {Nat.add(n, 2n+Exp.size(i)) == 2n+j : Nat} =
        Equal.trans(Nat, Nat.add(n, 2n+Exp.size(i)), 1n+Nat.add(n, 1n+Exp.size(i)), 2n+j, K.add.succ(n, 1n+Exp.size(i)),
          Equal.cong(Nat, Nat, m => 1n+m, Nat.add(n, 1n+Exp.size(i)), 1n+j, K.add.succ(n, Exp.size(i))))
      +fj2 : {N.fits(32n, 2n+j) == True{} : Bool} = (%eq2 : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fj = N.fits.le(32n, j, 2n+j, K.le.succ(j, 1n+j, K.le.succ(j, j, K.le.refl(j))), fj2)
      +vi = VsTree.exp(i, n, vs)
      +bvi = base.vs.exp(i, n, vs, fj, h120, bv)
      +v1 = Tr.Tree.set(Sx.Ty, vi, U.U(j), Tt.Ty.to_word())
      +r2 : List<&2, Sx.Ins> = Con{Sx.Ins.load{U.U(1n+j), Tt.Ty.word(), U.U(j), True{}}, rest}
      +r1 : List<&2, Sx.Ins> = Con{Tt.Place.ins(b, Tt.Exp.id(i, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(j)), r2}
      %Equal.sym(U32, Tt.Exp.next(i, U.U(n)), U.U(j), exp.next.size(i, n)) :
        {Va.Block.types(Tt.Exp.ins(i, Ks.Ids0(), U.U(n), Con{Tt.Place.ins(b, Tt.Exp.id(i, Ks.Ids0(), U.U(n)), Ks.Ids0(), _), Con{Sx.Ins.load{U32.inc(_), Tt.Ty.word(), _, True{}}, rest}}), True{}, False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, v1, U.U(1n+j), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Exp.ins(i, Ks.Ids0(), U.U(n), r1), True{}, False{}, vs, Known0(f0), 0),
        Va.Block.types(r1, True{}, False{}, vi, Known0(f0), 0), Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, v1, U.U(1n+j), Tt.Ty.word()), Known0(f0), 0),
        block.types.exp(i, n, r1, vs, f0, hi, fj, h120, bv),
        Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(r1, True{}, False{}, vi, Known0(f0), 0),
          Va.Block.types(r2, True{}, False{}, v1, Known0(f0), 0), Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, v1, U.U(1n+j), Tt.Ty.word()), Known0(f0), 0),
          block.types.place(b, Tt.Exp.id(i, Ks.Ids0(), U.U(n)), U.U(j), r2, vi, f0, base.vs.buf(vi, b, hb, bvi), base.vs.zero(vi, bvi), vs.exp.id(i, n, vs, hi, bv)),
          block.types.load.buf(U.U(1n+j), U.U(j), rest, v1, f0, T.set(Sx.Ty, U.U(j), Tt.Ty.to_word(), vi))))
    case Sh.Exp.op{+o, +x, +y} +hop +fh0:
      +hx = K.and.l(ExpOk(x), ExpOk(y), hop)
      +hy = K.and.r(ExpOk(x), ExpOk(y), hop)
      +j = Nat.add(n, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      +eq : {Nat.add(u, Bin.size(Sh.Bin.is_test(o))) == Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(j, Exp.size(y)), Bin.size(Sh.Bin.is_test(o))), Nat.add(j, Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o)))),
          Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))),
          K.add.assoc(j, Exp.size(y), Bin.size(Sh.Bin.is_test(o))), K.add.assoc(n, Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o)))))
      +fb : {N.fits(32n, Nat.add(u, Bin.size(Sh.Bin.is_test(o)))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(u, Bin.size(Sh.Bin.is_test(o))), Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))), eq) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fu = N.fits.le(32n, u, Nat.add(u, Bin.size(Sh.Bin.is_test(o))), K.le.add(u, Bin.size(Sh.Bin.is_test(o))), fb)
      +fj = N.fits.le(32n, j, u, K.le.add(j, Exp.size(y)), fu)
      +hj = K.le.trans(120n, n, j, h120, K.le.add(n, Exp.size(x)))
      +hu = K.le.trans(120n, j, u, hj, K.le.add(j, Exp.size(y)))
      +vx = VsTree.exp(x, n, vs)
      +bvx = base.vs.exp(x, n, vs, fj, h120, bv)
      +vy = VsTree.exp(y, j, vx)
      +bvy = base.vs.exp(y, j, vx, fu, hj, bvx)
      +rb = Tt.Bin.ins(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, Ks.Ids0(), U.U(n)), Tt.Exp.id(y, Ks.Ids0(), U.U(j)), Ks.Ids0(), U.U(u), rest)
      +ry = Tt.Exp.ins(y, Ks.Ids0(), U.U(j), rb)
      +kx = Exp.id_nat(x, n)
      +hkx = exp.id.lt(x, n, hx, h120)
      +fkx = N.fits.le(32n, kx, j, K.lt.weak(kx, j, hkx), fj)
      +hx_vy : {Tr.Tree.get(Sx.Ty, vy, Tt.Exp.id(x, Ks.Ids0(), U.U(n))) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>} =
        (%Equal.sym(U32, Tt.Exp.id(x, Ks.Ids0(), U.U(n)), U.U(kx), exp.id.nat(x, n)) : {Tr.Tree.get(Sx.Ty, vy, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>};
         Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vy, U.U(kx)), Tr.Tree.get(Sx.Ty, vx, U.U(kx)), Some{Tt.Ty.word()},
           vs.exp.below(y, j, vx, kx, fu, fkx, hkx),
           (%exp.id.nat(x, n) : {Tr.Tree.get(Sx.Ty, vx, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}; vs.exp.id(x, n, vs, hx, bv))))
      %Equal.sym(U32, Tt.Exp.next(x, U.U(n)), U.U(j), exp.next.size(x, n)) :
        {Va.Block.types(Tt.Exp.ins(x, Ks.Ids0(), U.U(n), Tt.Exp.ins(y, Ks.Ids0(), _, Tt.Bin.ins(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, Ks.Ids0(), U.U(n)), Tt.Exp.id(y, Ks.Ids0(), _), Ks.Ids0(), Tt.Exp.next(y, _), rest))), True{}, False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, VsTree.bin(Sh.Bin.is_test(o), u, vy), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(U32, Tt.Exp.next(y, U.U(j)), U.U(u), exp.next.size(y, j)) :
        {Va.Block.types(Tt.Exp.ins(x, Ks.Ids0(), U.U(n), Tt.Exp.ins(y, Ks.Ids0(), U.U(j), Tt.Bin.ins(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, Ks.Ids0(), U.U(n)), Tt.Exp.id(y, Ks.Ids0(), U.U(j)), Ks.Ids0(), _, rest))), True{}, False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, VsTree.bin(Sh.Bin.is_test(o), u, vy), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Exp.ins(x, Ks.Ids0(), U.U(n), ry), True{}, False{}, vs, Known0(f0), 0),
        Va.Block.types(ry, True{}, False{}, vx, Known0(f0), 0), Va.Block.types(rest, True{}, False{}, VsTree.bin(Sh.Bin.is_test(o), u, vy), Known0(f0), 0),
        block.types.exp(x, n, ry, vs, f0, hx, fj, h120, bv),
        Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(ry, True{}, False{}, vx, Known0(f0), 0),
          Va.Block.types(rb, True{}, False{}, vy, Known0(f0), 0), Va.Block.types(rest, True{}, False{}, VsTree.bin(Sh.Bin.is_test(o), u, vy), Known0(f0), 0),
          block.types.exp(y, j, rb, vx, f0, hy, fu, hj, bvx),
          block.types.bin.go(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, Ks.Ids0(), U.U(n)), Tt.Exp.id(y, Ks.Ids0(), U.U(j)), u, rest, vy, f0,
            pure.bin.valid(o), hx_vy, vs.exp.id(y, j, vx, hy, bvx), fu, hu, bvy)))
    case Sh.Exp.ones{+x} +hx +fh0:
      +j = Nat.add(n, Exp.size(x))
      +fj1 : {N.fits(32n, 1n+j) == True{} : Bool} = (%K.add.succ(n, Exp.size(x)) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fj = N.fits.le(32n, j, 1n+j, K.le.succ(j, j, K.le.refl(j)), fj1)
      +vx = VsTree.exp(x, n, vs)
      +r1 : List<&2, Sx.Ins> = Con{Tt.Pure(U.U(j), Tt.Ty.word(), Sx.Opc.BitCount{}, [Tt.Exp.id(x, Ks.Ids0(), U.U(n))]), rest}
      %Equal.sym(U32, Tt.Exp.next(x, U.U(n)), U.U(j), exp.next.size(x, n)) :
        {Va.Block.types(Tt.Exp.ins(x, Ks.Ids0(), U.U(n), Con{Tt.Pure(_, Tt.Ty.word(), Sx.Opc.BitCount{}, [Tt.Exp.id(x, Ks.Ids0(), U.U(n))]), rest}), True{}, False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vx, U.U(j), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Exp.ins(x, Ks.Ids0(), U.U(n), r1), True{}, False{}, vs, Known0(f0), 0),
        Va.Block.types(r1, True{}, False{}, vx, Known0(f0), 0), Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vx, U.U(j), Tt.Ty.word()), Known0(f0), 0),
        block.types.exp(x, n, r1, vs, f0, hx, fj, h120, bv),
        block.types.bitcount(U.U(j), Tt.Exp.id(x, Ks.Ids0(), U.U(n)), rest, vx, f0, vs.exp.id(x, n, vs, hx, bv)))
    case Sh.Exp.pick{+c, +x, +y} +hp +fh0:
      +hc = K.and.l(ExpOk(c), Bool.and(ExpOk(x), ExpOk(y)), hp)
      +hxy = K.and.r(ExpOk(c), Bool.and(ExpOk(x), ExpOk(y)), hp)
      +hx = K.and.l(ExpOk(x), ExpOk(y), hxy)
      +hy = K.and.r(ExpOk(x), ExpOk(y), hxy)
      +t = Nat.add(n, Exp.size(c))
      +j = Nat.add(1n+t, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      +eq : {1n+u == Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))) : Nat} =
        Equal.trans(Nat, 1n+Nat.add(j, Exp.size(y)), Nat.add(j, 1n+Exp.size(y)), Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
          Equal.sym(Nat, Nat.add(j, 1n+Exp.size(y)), 1n+Nat.add(j, Exp.size(y)), K.add.succ(j, Exp.size(y))),
          Equal.trans(Nat, Nat.add(Nat.add(1n+t, Exp.size(x)), 1n+Exp.size(y)), 1n+Nat.add(t, Nat.add(Exp.size(x), 1n+Exp.size(y))),
            Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
            K.add.assoc(1n+t, Exp.size(x), 1n+Exp.size(y)),
            Equal.trans(Nat, 1n+Nat.add(t, Nat.add(Exp.size(x), 1n+Exp.size(y))), Nat.add(t, 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))),
              Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
              Equal.sym(Nat, Nat.add(t, 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))), 1n+Nat.add(t, Nat.add(Exp.size(x), 1n+Exp.size(y))),
                K.add.succ(t, Nat.add(Exp.size(x), 1n+Exp.size(y)))),
              K.add.assoc(n, Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))))))
      +fu1 : {N.fits(32n, 1n+u) == True{} : Bool} = (%Equal.sym(Nat, 1n+u, Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))), eq) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fu = N.fits.le(32n, u, 1n+u, K.le.succ(u, u, K.le.refl(u)), fu1)
      +fj = N.fits.le(32n, j, u, K.le.add(j, Exp.size(y)), fu)
      +ft1 = N.fits.le(32n, 1n+t, j, K.le.add(1n+t, Exp.size(x)), fj)
      +ft = N.fits.le(32n, t, 1n+t, K.le.succ(t, t, K.le.refl(t)), ft1)
      +ht = K.le.trans(120n, n, t, h120, K.le.add(n, Exp.size(c)))
      +ht1 = K.le.succ(120n, t, ht)
      +hj = K.le.trans(120n, 1n+t, j, ht1, K.le.add(1n+t, Exp.size(x)))
      +vc0 = VsTree.exp(c, n, vs)
      +bvc0 = base.vs.exp(c, n, vs, ft, h120, bv)
      +vc = Tr.Tree.set(Sx.Ty, vc0, U.U(t), Tt.Ty.bool())
      +bvc = base.vs.set(vc0, t, Tt.Ty.bool(), ft, ht, bvc0)
      +vx = VsTree.exp(x, 1n+t, vc)
      +bvx = base.vs.exp(x, 1n+t, vc, fj, ht1, bvc)
      +vy = VsTree.exp(y, j, vx)
      +rsel : List<&2, Sx.Ins> = Con{Tt.Pure(U.U(u), Tt.Ty.word(), Sx.Opc.Select{}, [U.U(t), Tt.Exp.id(x, Ks.Ids0(), U.U(1n+t)), Tt.Exp.id(y, Ks.Ids0(), U.U(j))]), rest}
      +ry = Tt.Exp.ins(y, Ks.Ids0(), U.U(j), rsel)
      +rx = Tt.Exp.ins(x, Ks.Ids0(), U.U(1n+t), ry)
      +rt : List<&2, Sx.Ins> = Con{Tt.Test.ins(Tt.Exp.id(c, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(t)), rx}
      +ht_vy : {Tr.Tree.get(Sx.Ty, vy, U.U(t)) == Some{Tt.Ty.bool()} : Maybe<&2, Sx.Ty>} =
        Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vy, U.U(t)), Tr.Tree.get(Sx.Ty, vx, U.U(t)), Some{Tt.Ty.bool()},
          vs.exp.below(y, j, vx, t, fu, ft, K.lt.le.lt(t, 1n+t, j, Rw.nat.lt.succ(t), K.le.add(1n+t, Exp.size(x)))),
          Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vx, U.U(t)), Tr.Tree.get(Sx.Ty, vc, U.U(t)), Some{Tt.Ty.bool()},
            vs.exp.below(x, 1n+t, vc, t, fj, ft, Rw.nat.lt.succ(t)), T.set(Sx.Ty, U.U(t), Tt.Ty.bool(), vc0)))
      +kx = Exp.id_nat(x, 1n+t)
      +hkx = exp.id.lt(x, 1n+t, hx, ht1)
      +fkx = N.fits.le(32n, kx, j, K.lt.weak(kx, j, hkx), fj)
      +hx_vy : {Tr.Tree.get(Sx.Ty, vy, Tt.Exp.id(x, Ks.Ids0(), U.U(1n+t))) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>} =
        (%Equal.sym(U32, Tt.Exp.id(x, Ks.Ids0(), U.U(1n+t)), U.U(kx), exp.id.nat(x, 1n+t)) : {Tr.Tree.get(Sx.Ty, vy, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>};
         Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vy, U.U(kx)), Tr.Tree.get(Sx.Ty, vx, U.U(kx)), Some{Tt.Ty.word()},
           vs.exp.below(y, j, vx, kx, fu, fkx, hkx),
           (%exp.id.nat(x, 1n+t) : {Tr.Tree.get(Sx.Ty, vx, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}; vs.exp.id(x, 1n+t, vc, hx, bvc))))
      %Equal.sym(U32, Tt.Exp.next(c, U.U(n)), U.U(t), exp.next.size(c, n)) :
        {Va.Block.types(Tt.Exp.ins(c, Ks.Ids0(), U.U(n), Con{Tt.Test.ins(Tt.Exp.id(c, Ks.Ids0(), U.U(n)), Ks.Ids0(), _),
           Tt.Exp.ins(x, Ks.Ids0(), U32.inc(_), Tt.Exp.ins(y, Ks.Ids0(), Tt.Exp.next(x, U32.inc(_)),
             Con{Tt.Pure(Tt.Exp.next(y, Tt.Exp.next(x, U32.inc(_))), Tt.Ty.word(), Sx.Opc.Select{}, [_, Tt.Exp.id(x, Ks.Ids0(), U32.inc(_)), Tt.Exp.id(y, Ks.Ids0(), Tt.Exp.next(x, U32.inc(_)))]), rest}))}), True{}, False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vy, U.U(u), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(U32, Tt.Exp.next(x, U.U(1n+t)), U.U(j), exp.next.size(x, 1n+t)) :
        {Va.Block.types(Tt.Exp.ins(c, Ks.Ids0(), U.U(n), Con{Tt.Test.ins(Tt.Exp.id(c, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(t)),
           Tt.Exp.ins(x, Ks.Ids0(), U.U(1n+t), Tt.Exp.ins(y, Ks.Ids0(), _,
             Con{Tt.Pure(Tt.Exp.next(y, _), Tt.Ty.word(), Sx.Opc.Select{}, [U.U(t), Tt.Exp.id(x, Ks.Ids0(), U.U(1n+t)), Tt.Exp.id(y, Ks.Ids0(), _)]), rest}))}), True{}, False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vy, U.U(u), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(U32, Tt.Exp.next(y, U.U(j)), U.U(u), exp.next.size(y, j)) :
        {Va.Block.types(Tt.Exp.ins(c, Ks.Ids0(), U.U(n), Con{Tt.Test.ins(Tt.Exp.id(c, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(t)),
           Tt.Exp.ins(x, Ks.Ids0(), U.U(1n+t), Tt.Exp.ins(y, Ks.Ids0(), U.U(j),
             Con{Tt.Pure(_, Tt.Ty.word(), Sx.Opc.Select{}, [U.U(t), Tt.Exp.id(x, Ks.Ids0(), U.U(1n+t)), Tt.Exp.id(y, Ks.Ids0(), U.U(j))]), rest}))}), True{}, False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vy, U.U(u), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Exp.ins(c, Ks.Ids0(), U.U(n), rt), True{}, False{}, vs, Known0(f0), 0),
        Va.Block.types(rt, True{}, False{}, vc0, Known0(f0), 0), Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vy, U.U(u), Tt.Ty.word()), Known0(f0), 0),
        block.types.exp(c, n, rt, vs, f0, hc, ft, h120, bv),
        Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(rt, True{}, False{}, vc0, Known0(f0), 0),
          Va.Block.types(rx, True{}, False{}, vc, Known0(f0), 0), Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vy, U.U(u), Tt.Ty.word()), Known0(f0), 0),
          block.types.test(Tt.Exp.id(c, Ks.Ids0(), U.U(n)), U.U(t), rx, vc0, f0, vs.exp.id(c, n, vs, hc, bv), base.vs.zero(vc0, bvc0)),
          Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(rx, True{}, False{}, vc, Known0(f0), 0),
            Va.Block.types(ry, True{}, False{}, vx, Known0(f0), 0), Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vy, U.U(u), Tt.Ty.word()), Known0(f0), 0),
            block.types.exp(x, 1n+t, ry, vc, f0, hx, fj, ht1, bvc),
            Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(ry, True{}, False{}, vx, Known0(f0), 0),
              Va.Block.types(rsel, True{}, False{}, vy, Known0(f0), 0), Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vy, U.U(u), Tt.Ty.word()), Known0(f0), 0),
              block.types.exp(y, j, rsel, vx, f0, hy, fu, hj, bvx),
              block.types.select(U.U(t), Tt.Exp.id(x, Ks.Ids0(), U.U(1n+t)), Tt.Exp.id(y, Ks.Ids0(), U.U(j)), U.U(u), rest, vy, f0, ht_vy, hx_vy, vs.exp.id(y, j, vx, hy, bvx))))))
    case Sh.Exp.lane{} _ _:
      block.types.lane(U.U(n), rest, vs, f0, base.vs.lane(vs, bv))

def block.types.vars(m: Nat, +lo: Nat, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun) ->
  {Va.Block.types(Tt.Vars.make(m, U.U(lo), rest), True{}, True{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, True{}, VsTree.vars(m, lo, vs), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      block.types.vars(p, 1n+lo, rest, Tr.Tree.set(Sx.Ty, vs, U.U(lo), Tt.Ty.to_var()), f0)

def block.types.store.var(+p: U32, +x: U32, free: Bool, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hp: {Tr.Tree.get(Sx.Ty, vs, p) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>},
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Sx.Ins.store{p, x, False{}}, rest}, True{}, free, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  match free:
    case True{}:
      %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, p), Some{Tt.Ty.to_var()}, hp) :
        {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.bind(&2, Va.Points, Bool, Maybe.bind(&2, Sx.Ty, Va.Points, _, t => Va.Ty.points(t)),
           q => Maybe.map(&2, Sx.Ty, Bool, t => Va.Points.stores(q, t, False{}), Tr.Tree.get(Sx.Ty, vs, x)))), True{}), False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, x), Some{Tt.Ty.word()}, hx) :
        {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, t => Va.Points.stores(Va.Points{7, Tt.Ty.word()}, t, False{}), _)), True{}), False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, p), Some{Tt.Ty.to_var()}, hp) :
        {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.bind(&2, Va.Points, Bool, Maybe.bind(&2, Sx.Ty, Va.Points, _, t => Va.Ty.points(t)),
           q => Maybe.map(&2, Sx.Ty, Bool, t => Va.Points.stores(q, t, False{}), Tr.Tree.get(Sx.Ty, vs, x)))), True{}), False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, x), Some{Tt.Ty.word()}, hx) :
        {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, t => Va.Points.stores(Va.Points{7, Tt.Ty.word()}, t, False{}), _)), True{}), False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      {==}

def block.types.store.buf(+p: U32, +x: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hp: {Tr.Tree.get(Sx.Ty, vs, p) == Some{Tt.Ty.to_word()} : Maybe<&2, Sx.Ty>},
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Sx.Ins.store{p, x, True{}}, rest}, True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, p), Some{Tt.Ty.to_word()}, hp) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.bind(&2, Va.Points, Bool, Maybe.bind(&2, Sx.Ty, Va.Points, _, t => Va.Ty.points(t)),
       q => Maybe.map(&2, Sx.Ty, Bool, t => Va.Points.stores(q, t, True{}), Tr.Tree.get(Sx.Ty, vs, x)))), True{}), False{}, vs, Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, x), Some{Tt.Ty.word()}, hx) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, t => Va.Points.stores(Va.Points{2, Tt.Ty.word()}, t, True{}), _)), True{}), False{}, vs, Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  {==}

def base.vs.var.nat(+vs: Tr.Tree<Sx.Ty>, +k: Nat, +hlo: {Nat.is_le(92n, k) == True{} : Bool}, +hlt: {Nat.is_lt(k, 120n) == True{} : Bool}, bv: BaseVs(vs)) ->
  {Tr.Tree.get(Sx.Ty, vs, U.U(k)) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>}:
  match bv:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, av}}}}}}:
      all.ty.get(28n, vs, Tt.Ty.to_var(), 92n, k, hlo, hlt, av)

def block.types.clear.false(m: Nat, +lo: Nat, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hlo: {Nat.is_le(92n, lo) == True{} : Bool}, +hle: {Nat.is_le(Nat.add(lo, m), 120n) == True{} : Bool}, +bv: BaseVs(vs)) ->
  {Va.Block.types(Tt.Vars.clear(m, U.U(lo), 18, rest), True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  match m hle:
    case 0n _:
      {==}
    case 1n++p +hle1:
      +h1 : {Nat.is_le(1n+lo, 120n) == True{} : Bool} = K.le.trans(1n+lo, Nat.add(lo, 1n+p), 120n,
        (%Equal.sym(Nat, Nat.add(lo, 1n+p), 1n+Nat.add(lo, p), K.add.succ(lo, p)) : {Nat.is_le(1n+lo, _) == True{} : Bool}; K.le.add(lo, p)), hle1)
      +hle2 : {Nat.is_le(Nat.add(1n+lo, p), 120n) == True{} : Bool} = (%K.add.succ(lo, p) : {Nat.is_le(_, 120n) == True{} : Bool}; hle1)
      +hp : {Tr.Tree.get(Sx.Ty, vs, U.U(lo)) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>} =
        base.vs.var.nat(vs, lo, hlo, K.le.lt(lo, 120n, h1), bv)
      Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>,
        Va.Block.types(Con{Sx.Ins.store{U.U(lo), 18, False{}}, Tt.Vars.clear(p, U.U(1n+lo), 18, rest)}, True{}, False{}, vs, Known0(f0), 0),
        Va.Block.types(Tt.Vars.clear(p, U.U(1n+lo), 18, rest), True{}, False{}, vs, Known0(f0), 0),
        Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0),
        block.types.store.var(U.U(lo), 18, False{}, Tt.Vars.clear(p, U.U(1n+lo), 18, rest), vs, f0, hp, base.vs.zero(vs, bv)),
        block.types.clear.false(p, 1n+lo, rest, vs, f0, K.le.succ(92n, lo, hlo), hle2, bv))

# Part 4D: Walk.go on Code.blocks, Shader.blocks, and Whole.has_funs
# ------------------------------------------------------------------

def AllLt(xs: List<&2, U32>, cut: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      K.P2({Nat.is_lt(U32.to_nat(x), cut) == True{} : Bool}, AllLt(rest, cut))

def all.lt.mono(xs: List<&2, U32>, +c1: Nat, +c2: Nat, +hle: {Nat.is_le(c1, c2) == True{} : Bool}, al: AllLt(xs, c1)) -> AllLt(xs, c2):
  match xs al:
    case Nil{} _:
      Unit{}
    case Con{x, rest} Tuple{h0, al1}:
      (K.lt.le.lt(U32.to_nat(x), c1, c2, h0, hle), all.lt.mono(rest, c1, c2, hle, al1))

def numbers.without.nil(ms: List<&2, U32>) -> {Va.Numbers.without(ms, Nil{}) == Nil{} : List<&2, U32>}:
  match ms:
    case Nil{}:
      {==}
    case Con{_, rest}:
      numbers.without.nil(rest)

def numbers.without.hd(+x: U32, +xs: List<&2, U32>) -> {Va.Numbers.without(Con{x, xs}, [x]) == Nil{} : List<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(x, x), True{}, u32.eq.refl(x)) : {Va.Numbers.without(xs, Va.Numbers.con(_, x, Nil{})) == Nil{} : List<&2, U32>}
  numbers.without.nil(xs)

def numbers.without.snd.pick(b: Bool, +a: U32, +y: U32) ->
  {Va.Numbers.without([y], Va.Numbers.con(b, y, Nil{})) == Nil{} : List<&2, U32>}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(y, y), True{}, u32.eq.refl(y)) : {Va.Numbers.con(_, y, Nil{}) == Nil{} : List<&2, U32>}
      {==}

def numbers.without.snd(+a: U32, +y: U32) -> {Va.Numbers.without([a, y], [y]) == Nil{} : List<&2, U32>}:
  numbers.without.snd.pick(U32.is_eq(y, a), a, y)

def numbers.less.pair.gt(+a: Nat, +b: Nat, +x: Nat, +fa: {N.fits(32n, a) == True{} : Bool}, +fb: {N.fits(32n, b) == True{} : Bool},
  +fx: {N.fits(32n, x) == True{} : Bool}, +ha: {Nat.is_lt(x, a) == True{} : Bool}, +hb: {Nat.is_lt(x, b) == True{} : Bool}) ->
  {Va.Numbers.less([U.U(a), U.U(b)], U.U(x)) == [U.U(a), U.U(b)] : List<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(U.U(a), U.U(x)), False{}, u32.ne.of.gt(a, x, fa, fx, ha)) :
    {Va.Numbers.con(_, U.U(a), Va.Numbers.con(U32.is_eq(U.U(b), U.U(x)), U.U(b), Nil{})) == [U.U(a), U.U(b)] : List<&2, U32>}
  %Equal.sym(Bool, U32.is_eq(U.U(b), U.U(x)), False{}, u32.ne.of.gt(b, x, fb, fx, hb)) :
    {Con{U.U(a), Va.Numbers.con(_, U.U(b), Nil{})} == [U.U(a), U.U(b)] : List<&2, U32>}
  {==}

def numbers.without.pair.gt(xs: List<&2, U32>, +cut: Nat, +a: Nat, +b: Nat, +fa: {N.fits(32n, a) == True{} : Bool}, +fb: {N.fits(32n, b) == True{} : Bool},
  al: AllLt(xs, cut), +ha: {Nat.is_le(cut, a) == True{} : Bool}, +hb: {Nat.is_le(cut, b) == True{} : Bool}) ->
  {Va.Numbers.without(xs, [U.U(a), U.U(b)]) == [U.U(a), U.U(b)] : List<&2, U32>}:
  match xs al:
    case Nil{} _:
      {==}
    case Con{+x, +rest} Tuple{+hx, al1}:
      +ex : {Va.Numbers.less([U.U(a), U.U(b)], x) == [U.U(a), U.U(b)] : List<&2, U32>} =
        (%U321.back(x) : {Va.Numbers.less([U.U(a), U.U(b)], _) == [U.U(a), U.U(b)] : List<&2, U32>};
         numbers.less.pair.gt(a, b, U32.to_nat(x), fa, fb, u32.fits(x), K.lt.le.lt(U32.to_nat(x), cut, a, hx, ha), K.lt.le.lt(U32.to_nat(x), cut, b, hx, hb)))
      Equal.trans(List<&2, U32>, Va.Numbers.without(rest, Va.Numbers.less([U.U(a), U.U(b)], x)), Va.Numbers.without(rest, [U.U(a), U.U(b)]), [U.U(a), U.U(b)],
        Equal.cong(List<&2, U32>, List<&2, U32>, ys => Va.Numbers.without(rest, ys), Va.Numbers.less([U.U(a), U.U(b)], x), [U.U(a), U.U(b)], ex),
        numbers.without.pair.gt(rest, cut, a, b, fa, fb, al1, ha, hb))

def cases.list.head(a: Sh.Code, cs: Sh.Code, i: U32, j: U32) ->
  {Va.Case.numbers(Tt.Cases.list(Sh.Code.case{a, cs}, i, j)) == Con{i, Va.Case.numbers(Tt.Cases.list(cs, U32.inc(i), U32.inc(j)))} : List<&2, U32>}:
  match i:
    case U32{+w}:
      Equal.cong(Word(32n), List<&2, U32>, r => Con{U32{r}, Va.Case.numbers(Tt.Cases.list(cs, U32.inc(U32{w}), U32.inc(j)))},
        Sd.Word.low(32n, 32n, Sd.Word.pad(32n, 32n, w)), w, word.low.pad(32n, 32n, w))

def cases.list.targets.head(a: Sh.Code, cs: Sh.Code, i: U32, j: U32) ->
  {Va.Case.targets(Tt.Cases.list(Sh.Code.case{a, cs}, i, j)) == Con{U32.inc(j), Va.Case.targets(Tt.Cases.list(cs, U32.inc(i), U32.inc(j)))} : List<&2, U32>}:
  match i:
    case U32{_}:
      {==}

def cases.numbers.range(cs: Sh.Code, +i: Nat, +j: U32, hcs: {CodeOk(cs, True{}) == True{} : Bool}) ->
  {Va.Case.numbers(Tt.Cases.list(cs, U.U(i), j)) == Range(Cases.len(cs), i) : List<&2, U32>}:
  match cs hcs:
    case Sh.Code.end{} _:
      {==}
    case Sh.Code.case{+a, +rest} +h0:
      Equal.trans(List<&2, U32>, Va.Case.numbers(Tt.Cases.list(Sh.Code.case{a, rest}, U.U(i), j)),
        Con{U.U(i), Va.Case.numbers(Tt.Cases.list(rest, U.U(1n+i), U32.inc(j)))}, Con{U.U(i), Range(Cases.len(rest), 1n+i)},
        cases.list.head(a, rest, U.U(i), j),
        Equal.cong(List<&2, U32>, List<&2, U32>, xs => Con{U.U(i), xs},
          Va.Case.numbers(Tt.Cases.list(rest, U.U(1n+i), U32.inc(j))), Range(Cases.len(rest), 1n+i),
          cases.numbers.range(rest, 1n+i, U32.inc(j), K.and.r(CodeOk(a, False{}), CodeOk(rest, True{}), h0))))
    case Sh.Code.set{v, e, d} h:
      K.ff({Va.Case.numbers(Tt.Cases.list(Sh.Code.set{v, e, d}, U.U(i), j)) == Range(Cases.len(Sh.Code.set{v, e, d}), i) : List<&2, U32>}, h)
    case Sh.Code.put{b, ix, e, d} h:
      K.ff({Va.Case.numbers(Tt.Cases.list(Sh.Code.put{b, ix, e, d}, U.U(i), j)) == Range(Cases.len(Sh.Code.put{b, ix, e, d}), i) : List<&2, U32>}, h)
    case Sh.Code.if{t, a, b, d} h:
      K.ff({Va.Case.numbers(Tt.Cases.list(Sh.Code.if{t, a, b, d}, U.U(i), j)) == Range(Cases.len(Sh.Code.if{t, a, b, d}), i) : List<&2, U32>}, h)
    case Sh.Code.switch{e, c2, d} h:
      K.ff({Va.Case.numbers(Tt.Cases.list(Sh.Code.switch{e, c2, d}, U.U(i), j)) == Range(Cases.len(Sh.Code.switch{e, c2, d}), i) : List<&2, U32>}, h)

def cases.targets.range(cs: Sh.Code, +i: U32, +j: Nat, hcs: {CodeOk(cs, True{}) == True{} : Bool}) ->
  {Va.Case.targets(Tt.Cases.list(cs, i, U.U(j))) == Range(Cases.len(cs), 1n+j) : List<&2, U32>}:
  match cs hcs:
    case Sh.Code.end{} _:
      {==}
    case Sh.Code.case{+a, +rest} +h0:
      Equal.trans(List<&2, U32>, Va.Case.targets(Tt.Cases.list(Sh.Code.case{a, rest}, i, U.U(j))),
        Con{U.U(1n+j), Va.Case.targets(Tt.Cases.list(rest, U32.inc(i), U.U(1n+j)))}, Con{U.U(1n+j), Range(Cases.len(rest), 2n+j)},
        cases.list.targets.head(a, rest, i, U.U(j)),
        Equal.cong(List<&2, U32>, List<&2, U32>, xs => Con{U.U(1n+j), xs},
          Va.Case.targets(Tt.Cases.list(rest, U32.inc(i), U.U(1n+j))), Range(Cases.len(rest), 2n+j),
          cases.targets.range(rest, U32.inc(i), 1n+j, K.and.r(CodeOk(a, False{}), CodeOk(rest, True{}), h0))))
    case Sh.Code.set{v, e, d} h:
      K.ff({Va.Case.targets(Tt.Cases.list(Sh.Code.set{v, e, d}, i, U.U(j))) == Range(Cases.len(Sh.Code.set{v, e, d}), 1n+j) : List<&2, U32>}, h)
    case Sh.Code.put{b, ix, e, d} h:
      K.ff({Va.Case.targets(Tt.Cases.list(Sh.Code.put{b, ix, e, d}, i, U.U(j))) == Range(Cases.len(Sh.Code.put{b, ix, e, d}), 1n+j) : List<&2, U32>}, h)
    case Sh.Code.if{t, a, b, d} h:
      K.ff({Va.Case.targets(Tt.Cases.list(Sh.Code.if{t, a, b, d}, i, U.U(j))) == Range(Cases.len(Sh.Code.if{t, a, b, d}), 1n+j) : List<&2, U32>}, h)
    case Sh.Code.switch{e, c2, d} h:
      K.ff({Va.Case.targets(Tt.Cases.list(Sh.Code.switch{e, c2, d}, i, U.U(j))) == Range(Cases.len(Sh.Code.switch{e, c2, d}), 1n+j) : List<&2, U32>}, h)

def range.not.one(len: Nat, +lo: Nat, hne: {Bool.not(Nat.is_eq(len, 0n)) == True{} : Bool}) ->
  {Bool.not(Va.Numbers.is_one_at_most(Range(1n+len, lo))) == True{} : Bool}:
  match len hne:
    case 0n h:
      K.ff({False{} == True{} : Bool}, h)
    case 1n+_ _:
      {==}

def edges.to.add(+b: U32, +to: U32, +es: List<&2, Va.Edge>, hne: {U32.is_eq(to, 120) == False{} : Bool}, he: {Va.Edges.to(es, 120) == Nil{} : List<&2, U32>}) ->
  {Va.Edges.to(Con{Va.Edge{b, to}, es}, 120) == Nil{} : List<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(to, 120), False{}, hne) : {Va.Numbers.con(Bool.not(_), b, Va.Edges.to(es, 120)) == Nil{} : List<&2, U32>}
  he

def edges.to.range(len: Nat, +b: U32, +lo: Nat, +es: List<&2, Va.Edge>,
  +hf: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}, +hgt: {Nat.is_lt(120n, lo) == True{} : Bool},
  +he: {Va.Edges.to(es, 120) == Nil{} : List<&2, U32>}) ->
  {Va.Edges.to(Va.Edges.from(b, Range(len, lo), es), 120) == Nil{} : List<&2, U32>}:
  match len:
    case 0n:
      he
    case 1n++p:
      +flo = N.fits.le(32n, lo, Nat.add(lo, 1n+p), K.le.add(lo, 1n+p), hf)
      +hf2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; hf)
      edges.to.add(b, U.U(lo), Va.Edges.from(b, Range(p, 1n+lo), es), u32.ne.of.gt(lo, 120n, flo, {==}, hgt),
        edges.to.range(p, b, 1n+lo, es, hf2, K.lt.succ(120n, lo, hgt), he))

def OpenOk(open: List<&2, Va.Open>, cut: Nat) -> Data:
  K.P2({Va.Open.turned(open) == None{} : Maybe<&2, Va.Edge>}, AllLt(Va.Open.loop_exits(open), cut))

def open.ok.mono(+open: List<&2, Va.Open>, +c1: Nat, +c2: Nat, +hle: {Nat.is_le(c1, c2) == True{} : Bool}, ok: OpenOk(open, c1)) -> OpenOk(open, c2):
  match ok:
    case Tuple{ht, al}:
      (ht, all.lt.mono(Va.Open.loop_exits(open), c1, c2, hle, al))

def TailValid(t: Tt.Tail, open: List<&2, Va.Open>, next: Maybe<&2, U32>) -> Data:
  match t:
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.branch{tgt}}:
      K.P2({U32.is_eq(tgt, 120) == False{} : Bool},
           {Va.Term.end_plain(Sx.Term.branch{tgt}, open) == Some{Va.Ended{open, next}} : Maybe<&2, Va.Ended>})
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.leave{}}:
      {Va.Term.end_plain(Sx.Term.leave{}, open) == Some{Va.Ended{open, next}} : Maybe<&2, Va.Ended>}
    case _:
      Empty

def tail.valid.choice(+l: Nat, +arms: List<&2, U32>, +vs: Tr.Tree<Sx.Ty>, +open: List<&2, Va.Open>,
  +fl: {N.fits(32n, l) == True{} : Bool}, +hgt: {Nat.is_lt(120n, l) == True{} : Bool}) ->
  TailValid(Tt.Tail.goto(U.U(l)), Con{Va.Open.choice{U.U(l), arms, vs}, open}, None{}):
  +op1 : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), arms, vs}, open}
  (u32.ne.of.gt(l, 120n, fl, {==}, hgt),
   (%Equal.sym(List<&2, U32>, Va.Numbers.without(Con{U.U(l), Va.Open.loop_exits(open)}, [U.U(l)]), Nil{}, numbers.without.hd(U.U(l), Va.Open.loop_exits(open))) :
     {Bool.pick(Maybe<&2, Va.Ended>, Bool.and(Va.Numbers.is_one_at_most(_), True{}), Some{Va.Ended{op1, List.head(&2, U32, _)}}, None{}) == Some{Va.Ended{op1, None{}}} : Maybe<&2, Va.Ended>}; {==}))

def Walk.from_body(+blk: U32, body: Tt.Tail, blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +vs: Tr.Tree<Sx.Ty>,
  ends: Tr.Tree<Tr.Tree<Sx.Ty>>, es: List<&2, Va.Edge>, +f0: Sx.Fun) -> Maybe<&2, Va.Walk>:
  match body:
    case Tt.Tail{code, mg, tm}:
      Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Va.Block.types(code, True{}, False{}, vs, Known0(f0), 0), blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void())

def walk.done.walk_irrel(me: Maybe<&2, Va.Ended>, ok: Bool, +blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +next: Maybe<&2, U32>, +vs: Tr.Tree<Sx.Ty>,
  +open1: List<&2, Va.Open>, +vs1: Tr.Tree<Sx.Ty>, +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>,
  +b: U32, +ts: Tr.Tree<Sx.Ty>, +tos: List<&2, U32>, +f0: Sx.Fun) ->
  {Va.Walk.go(blocks, Bool.pick(Maybe<&2, Va.Walk>, ok, Va.Walk.done(me, Va.Walk{open, next, vs, ends, es}, b, ts, tos), None{}), False{}, Known0(f0), 0, Tt.Ty.void()) ==
   Va.Walk.go(blocks, Bool.pick(Maybe<&2, Va.Walk>, ok, Va.Walk.done(me, Va.Walk{open1, None{}, vs1, ends, es}, b, ts, tos), None{}), False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>}:
  match me ok:
    case _ False{}:
      {==}
    case None{} True{}:
      {==}
    case Some{Va.Ended{_, _}} True{}:
      {==}

def walk.end.walk_irrel(+blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +next: Maybe<&2, U32>, +vs: Tr.Tree<Sx.Ty>,
  +open1: List<&2, Va.Open>, +vs1: Tr.Tree<Sx.Ty>, +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>,
  mvs: Maybe<&2, Tr.Tree<Sx.Ty>>, +b: U32, +mg: Sx.Merge, +tm: Sx.Term, +f0: Sx.Fun) ->
  {Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, next, vs, ends, es}, open1, mvs, b, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) ==
   Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open1, None{}, vs1, ends, es}, open1, mvs, b, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>}:
  match mvs:
    case None{}:
      {==}
    case Some{+ts}:
      walk.done.walk_irrel(Va.Term.end(open1, tm, mg, b, ts), Va.Term.is_typed(tm, ts, Tt.Ty.void()), blocks, open, next, vs, open1, vs1, ends, es, b, ts, Va.Term.targets(tm), f0)

def walk.step.begin(+b: U32, body: Tt.Tail, +blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +next: Maybe<&2, U32>, +vs: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +open1: List<&2, Va.Open>, +vs1: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  hb: {Va.Walk.begin(Va.Walk{open, next, vs, ends, es}, b) == Some{Va.Begun{open1, vs1}} : Maybe<&2, Va.Begun>}) ->
  {Va.Walk.go(Con{Tt.Tail.block(b, body), blocks}, Some{Va.Walk{open, next, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void()) ==
   Walk.from_body(b, body, blocks, open1, vs1, ends, es, f0) : Maybe<&2, Va.Walk>}:
  match body:
    case Tt.Tail{+code, +mg, +tm}:
      +w : Va.Walk = Va.Walk{open, next, vs, ends, es}
      %Equal.sym(Maybe<&2, Va.Begun>, Va.Walk.begin(w, b), Some{Va.Begun{open1, vs1}}, hb) :
        {Va.Walk.go(blocks, Maybe.bind(&2, Va.Begun, Va.Walk, _, g => Va.Begun.block(g, w, b, Nil{}, code, mg, tm, False{}, Known0(f0), 0, Tt.Ty.void())), False{}, Known0(f0), 0, Tt.Ty.void()) ==
         Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open1, None{}, vs1, ends, es}, open1, Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0), b, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>}
      walk.end.walk_irrel(blocks, open, next, vs, open1, vs1, ends, es, Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0), b, mg, tm, f0)

def WalkRes(rest: List<&2, Sx.Block>, open: List<&2, Va.Open>, out_next: Maybe<&2, U32>, f0: Sx.Fun, res: Maybe<&2, Va.Walk>) -> Data:
  Sigma<&2, &2, Tr.Tree<Sx.Ty>, vs2 =>
  Sigma<&2, &2, Tr.Tree<Tr.Tree<Sx.Ty>>, ends2 =>
  Sigma<&2, &2, List<&2, Va.Edge>, es2 =>
    K.P2(BaseVs(vs2),
    K.P2({Va.Edges.to(es2, 120) == Nil{} : List<&2, U32>},
         {res == Va.Walk.go(rest, Some{Va.Walk{open, out_next, vs2, ends2, es2}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>}))>>>

def walk.res.bind(-rest: List<&2, Sx.Block>, -open: List<&2, Va.Open>, -out_next: Maybe<&2, U32>, -f0: Sx.Fun, -res: Maybe<&2, Va.Walk>, -G: Type,
  h: WalkRes(rest, open, out_next, f0, res),
  k: @+vs2: Tr.Tree<Sx.Ty> -> @+ends2: Tr.Tree<Tr.Tree<Sx.Ty>> -> @+es2: List<&2, Va.Edge> ->
     @+bv2: BaseVs(vs2) -> @+he2: {Va.Edges.to(es2, 120) == Nil{} : List<&2, U32>} ->
     @+eq: {res == Va.Walk.go(rest, Some{Va.Walk{open, out_next, vs2, ends2, es2}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>} -> G) -> G:
  (vs2, r1) = h
  (ends2, r2) = r1
  (es2, r3) = r2
  (bv2, r4) = r3
  (he2, eq) = r4
  k(vs2)(ends2)(es2)(bv2)(he2)(eq)

def walk.from_body.exp(+blk: U32, +e: Sh.Exp, +n: Nat, body: Tt.Tail, +blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +vs: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +f0: Sx.Fun,
  +he: {ExpOk(e) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(n, Exp.size(e))) == True{} : Bool}, +h120: {Nat.is_le(120n, n) == True{} : Bool}, +bv: BaseVs(vs)) ->
  {Walk.from_body(blk, Tt.Tail.exp(e, Ks.Ids0(), U.U(n), body), blocks, open, vs, ends, es, f0) ==
   Walk.from_body(blk, body, blocks, open, VsTree.exp(e, n, vs), ends, es, f0) : Maybe<&2, Va.Walk>}:
  match body:
    case Tt.Tail{+code, +mg, +tm}:
      +eq1 : {Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Va.Block.types(Tt.Exp.ins(e, Ks.Ids0(), U.U(n), code), True{}, False{}, vs, Known0(f0), 0), blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) ==
              Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Va.Block.types(code, True{}, False{}, VsTree.exp(e, n, vs), Known0(f0), 0), blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>} =
        Equal.cong(Maybe<&2, Tr.Tree<Sx.Ty>>, Maybe<&2, Va.Walk>,
          mvs => Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, mvs, blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
          Va.Block.types(Tt.Exp.ins(e, Ks.Ids0(), U.U(n), code), True{}, False{}, vs, Known0(f0), 0),
          Va.Block.types(code, True{}, False{}, VsTree.exp(e, n, vs), Known0(f0), 0),
          block.types.exp(e, n, code, vs, f0, he, fh, h120, bv))
      Equal.trans(Maybe<&2, Va.Walk>,
        Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Va.Block.types(Tt.Exp.ins(e, Ks.Ids0(), U.U(n), code), True{}, False{}, vs, Known0(f0), 0), blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Va.Block.types(code, True{}, False{}, VsTree.exp(e, n, vs), Known0(f0), 0), blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, VsTree.exp(e, n, vs), ends, es}, open, Va.Block.types(code, True{}, False{}, VsTree.exp(e, n, vs), Known0(f0), 0), blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        eq1, walk.end.walk_irrel(blocks, open, None{}, vs, open, VsTree.exp(e, n, vs), ends, es, Va.Block.types(code, True{}, False{}, VsTree.exp(e, n, vs), Known0(f0), 0), blk, mg, tm, f0))

def walk.from_body.store.var(+blk: U32, +p: U32, +x: U32, body: Tt.Tail, +blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +vs: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +f0: Sx.Fun,
  +hp: {Tr.Tree.get(Sx.Ty, vs, p) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>},
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Walk.from_body(blk, Tt.Tail.con(Sx.Ins.store{p, x, False{}}, body), blocks, open, vs, ends, es, f0) ==
   Walk.from_body(blk, body, blocks, open, vs, ends, es, f0) : Maybe<&2, Va.Walk>}:
  match body:
    case Tt.Tail{+code, +mg, +tm}:
      Equal.cong(Maybe<&2, Tr.Tree<Sx.Ty>>, Maybe<&2, Va.Walk>,
        mvs => Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, mvs, blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Va.Block.types(Con{Sx.Ins.store{p, x, False{}}, code}, True{}, False{}, vs, Known0(f0), 0),
        Va.Block.types(code, True{}, False{}, vs, Known0(f0), 0),
        block.types.store.var(p, x, False{}, code, vs, f0, hp, hx))

def walk.from_body.place(+blk: U32, +b: U32, +ix: U32, +p: U32, body: Tt.Tail, +blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +vs: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +f0: Sx.Fun,
  +hbuf: {Tr.Tree.get(Sx.Ty, vs, U32.add(14, b)) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>},
  +h0: {Tr.Tree.get(Sx.Ty, vs, 18) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>},
  +hi: {Tr.Tree.get(Sx.Ty, vs, ix) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Walk.from_body(blk, Tt.Tail.con(Tt.Place.ins(b, ix, Ks.Ids0(), p), body), blocks, open, vs, ends, es, f0) ==
   Walk.from_body(blk, body, blocks, open, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), ends, es, f0) : Maybe<&2, Va.Walk>}:
  match body:
    case Tt.Tail{+code, +mg, +tm}:
      +vs1 = Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word())
      Equal.trans(Maybe<&2, Va.Walk>,
        Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Va.Block.types(Con{Tt.Place.ins(b, ix, Ks.Ids0(), p), code}, True{}, False{}, vs, Known0(f0), 0), blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0), blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs1, ends, es}, open, Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0), blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Equal.cong(Maybe<&2, Tr.Tree<Sx.Ty>>, Maybe<&2, Va.Walk>,
          mvs => Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, mvs, blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
          Va.Block.types(Con{Tt.Place.ins(b, ix, Ks.Ids0(), p), code}, True{}, False{}, vs, Known0(f0), 0),
          Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0),
          block.types.place(b, ix, p, code, vs, f0, hbuf, h0, hi)),
        walk.end.walk_irrel(blocks, open, None{}, vs, open, vs1, ends, es, Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0), blk, mg, tm, f0))

def walk.from_body.store.buf(+blk: U32, +p: U32, +x: U32, body: Tt.Tail, +blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +vs: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +f0: Sx.Fun,
  +hp: {Tr.Tree.get(Sx.Ty, vs, p) == Some{Tt.Ty.to_word()} : Maybe<&2, Sx.Ty>},
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Walk.from_body(blk, Tt.Tail.con(Sx.Ins.store{p, x, True{}}, body), blocks, open, vs, ends, es, f0) ==
   Walk.from_body(blk, body, blocks, open, vs, ends, es, f0) : Maybe<&2, Va.Walk>}:
  match body:
    case Tt.Tail{+code, +mg, +tm}:
      Equal.cong(Maybe<&2, Tr.Tree<Sx.Ty>>, Maybe<&2, Va.Walk>,
        mvs => Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, mvs, blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Va.Block.types(Con{Sx.Ins.store{p, x, True{}}, code}, True{}, False{}, vs, Known0(f0), 0),
        Va.Block.types(code, True{}, False{}, vs, Known0(f0), 0),
        block.types.store.buf(p, x, code, vs, f0, hp, hx))

def walk.from_body.tail(+blk: U32, tail: Tt.Tail, +rest: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +out_next: Maybe<&2, U32>,
  +vs: Tr.Tree<Sx.Ty>, +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +f0: Sx.Fun,
  +hturned: {Va.Open.turned(open) == None{} : Maybe<&2, Va.Edge>}, +tv: TailValid(tail, open, out_next),
  +bv: BaseVs(vs), +he: {Va.Edges.to(es, 120) == Nil{} : List<&2, U32>}) ->
  WalkRes(rest, open, out_next, f0, Walk.from_body(blk, tail, rest, open, vs, ends, es, f0)):
  match tail tv:
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.branch{+tgt}} Tuple{+hne, +hep}:
      +ends1 = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends, blk, vs)
      +es1 : List<&2, Va.Edge> = Con{Va.Edge{blk, tgt}, es}
      +eq : {Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.branch{tgt}}, rest, open, vs, ends, es, f0) ==
             Va.Walk.go(rest, Some{Va.Walk{open, out_next, vs, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>} =
        (%Equal.sym(Maybe<&2, Va.Edge>, Va.Open.turned(open), None{}, hturned) :
          {Va.Walk.go(rest, Va.Walk.done(Va.Term.end.if(_, open, Sx.Term.branch{tgt}, Sx.Merge.none{}, blk, vs), Va.Walk{open, None{}, vs, ends, es}, blk, vs, [tgt]), False{}, Known0(f0), 0, Tt.Ty.void()) ==
           Va.Walk.go(rest, Some{Va.Walk{open, out_next, vs, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>};
         %Equal.sym(Maybe<&2, Va.Ended>, Va.Term.end_plain(Sx.Term.branch{tgt}, open), Some{Va.Ended{open, out_next}}, hep) :
          {Va.Walk.go(rest, Va.Walk.done(_, Va.Walk{open, None{}, vs, ends, es}, blk, vs, [tgt]), False{}, Known0(f0), 0, Tt.Ty.void()) ==
           Va.Walk.go(rest, Some{Va.Walk{open, out_next, vs, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>}; {==})
      (vs, (ends1, (es1, (bv, (edges.to.add(blk, tgt, es, hne, he), eq)))))
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.leave{}} +hep:
      +ends1 = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends, blk, vs)
      +eq : {Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.leave{}}, rest, open, vs, ends, es, f0) ==
             Va.Walk.go(rest, Some{Va.Walk{open, out_next, vs, ends1, es}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>} =
        (%Equal.sym(Maybe<&2, Va.Edge>, Va.Open.turned(open), None{}, hturned) :
          {Va.Walk.go(rest, Va.Walk.done(Va.Term.end.if(_, open, Sx.Term.leave{}, Sx.Merge.none{}, blk, vs), Va.Walk{open, None{}, vs, ends, es}, blk, vs, Nil{}), False{}, Known0(f0), 0, Tt.Ty.void()) ==
           Va.Walk.go(rest, Some{Va.Walk{open, out_next, vs, ends1, es}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>};
         %Equal.sym(Maybe<&2, Va.Ended>, Va.Term.end_plain(Sx.Term.leave{}, open), Some{Va.Ended{open, out_next}}, hep) :
          {Va.Walk.go(rest, Va.Walk.done(_, Va.Walk{open, None{}, vs, ends, es}, blk, vs, Nil{}), False{}, Known0(f0), 0, Tt.Ty.void()) ==
           Va.Walk.go(rest, Some{Va.Walk{open, out_next, vs, ends1, es}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>}; {==})
      (vs, (ends1, (es, (bv, (he, eq)))))
    case Tt.Tail{Con{i1, is1}, m1, t1} emp:
      Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Con{i1, is1}, m1, t1}, rest, open, vs, ends, es, f0)), emp)
    case Tt.Tail{Nil{}, Sx.Merge.selection{m1}, t1} emp:
      Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.selection{m1}, t1}, rest, open, vs, ends, es, f0)), emp)
    case Tt.Tail{Nil{}, Sx.Merge.loop{m1, c1}, t1} emp:
      Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.loop{m1, c1}, t1}, rest, open, vs, ends, es, f0)), emp)
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.cond{c1, a1, b1}} emp:
      Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.cond{c1, a1, b1}}, rest, open, vs, ends, es, f0)), emp)
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.switch{v1, d1, cs1}} emp:
      Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.switch{v1, d1, cs1}}, rest, open, vs, ends, es, f0)), emp)
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.return_value{v1}} emp:
      Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.return_value{v1}}, rest, open, vs, ends, es, f0)), emp)
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.unreachable{}} emp:
      Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.unreachable{}}, rest, open, vs, ends, es, f0)), emp)

def WalkGoal(is_case: Bool, +c: Sh.Code, +n: Nat, +m: U32, +j: Nat, +tail: Tt.Tail, +rest: List<&2, Sx.Block>,
  +blk: Nat, +open: List<&2, Va.Open>, +out_next: Maybe<&2, U32>, +vs: Tr.Tree<Sx.Ty>, +vs_sw: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +f0: Sx.Fun) -> Data:
  match is_case:
    case False{}:
      WalkRes(rest, open, out_next, f0, Walk.from_body(U.U(blk), Tt.Code.body(c, Ks.Ids0(), U.U(n), tail),
        Tt.Code.blocks(c, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0))
    case True{}:
      WalkRes(rest, Con{Va.Open.choice{m, Nil{}, vs_sw}, open}, None{}, f0,
        Va.Walk.go(Tt.Code.blocks(c, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest),
          Some{Va.Walk{Con{Va.Open.choice{m, Range(Cases.len(c), 1n+j), vs_sw}, open}, None{}, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void()))

def walk.if.head(+blk: Nat, +l: Nat, +open: List<&2, Va.Open>, +vs: Tr.Tree<Sx.Ty>, +v3: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +blks_a: List<&2, Sx.Block>, +f0: Sx.Fun,
  +fl: {N.fits(32n, l) == True{} : Bool}, +fl1: {N.fits(32n, 1n+l) == True{} : Bool}, +fl2: {N.fits(32n, 2n+l) == True{} : Bool}, +fblk: {N.fits(32n, blk) == True{} : Bool},
  +hblk: {Nat.is_lt(blk, l) == True{} : Bool}, +ook: OpenOk(open, l),
  +hv3: {Tr.Tree.get(Sx.Ty, v3, U.U(3n+l)) == Some{Tt.Ty.bool()} : Maybe<&2, Sx.Ty>}, +body_a: Tt.Tail) ->
  {Va.Walk.go(Con{Tt.Tail.block(U.U(1n+l), body_a), blks_a}, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{v3}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) ==
   Walk.from_body(U.U(1n+l), body_a, blks_a, Con{Va.Open.choice{U.U(l), [U.U(2n+l)], v3}, open}, v3, Tr.Tree.set(Tr.Tree<Sx.Ty>, ends, U.U(blk), v3), Con{Va.Edge{U.U(blk), U.U(1n+l)}, Con{Va.Edge{U.U(blk), U.U(2n+l)}, es}}, f0) : Maybe<&2, Va.Walk>}:
  match ook:
    case Tuple{hturned, al}:
      +op_2 : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), [U.U(1n+l), U.U(2n+l)], v3}, open}
      +op_1 : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), [U.U(2n+l)], v3}, open}
      +ends1 = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends, U.U(blk), v3)
      +es1 : List<&2, Va.Edge> = Con{Va.Edge{U.U(blk), U.U(1n+l)}, Con{Va.Edge{U.U(blk), U.U(2n+l)}, es}}
      +hne12 = u32.ne.of.gt(2n+l, 1n+l, fl2, fl1, Rw.nat.lt.succ(1n+l))
      +hnelb = u32.ne.of.gt(l, blk, fl, fblk, hblk)
      +hwout : {Va.Numbers.without(Con{U.U(l), Va.Open.loop_exits(open)}, [U.U(1n+l), U.U(2n+l)]) == [U.U(1n+l), U.U(2n+l)] : List<&2, U32>} =
        Equal.trans(List<&2, U32>, Va.Numbers.without(Va.Open.loop_exits(open), Va.Numbers.less([U.U(1n+l), U.U(2n+l)], U.U(l))),
          Va.Numbers.without(Va.Open.loop_exits(open), [U.U(1n+l), U.U(2n+l)]), [U.U(1n+l), U.U(2n+l)],
          Equal.cong(List<&2, U32>, List<&2, U32>, ys => Va.Numbers.without(Va.Open.loop_exits(open), ys),
            Va.Numbers.less([U.U(1n+l), U.U(2n+l)], U.U(l)), [U.U(1n+l), U.U(2n+l)],
            numbers.less.pair.gt(1n+l, 2n+l, l, fl1, fl2, fl, Rw.nat.lt.succ(l), K.lt.succ(l, 1n+l, Rw.nat.lt.succ(l)))),
          numbers.without.pair.gt(Va.Open.loop_exits(open), l, 1n+l, 2n+l, fl1, fl2, al, K.le.succ(l, l, K.le.refl(l)), K.le.succ(l, 1n+l, K.le.succ(l, l, K.le.refl(l)))))
      +hend : {Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{v3}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Tt.Ty.void()) ==
               Some{Va.Walk{op_2, None{}, v3, ends1, es1}} : Maybe<&2, Va.Walk>} =
        (%Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, v3, U.U(3n+l)), Some{Tt.Ty.bool()}, hv3) :
          {Bool.pick(Maybe<&2, Va.Walk>, Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, c => Va.Form.is_eq(Va.Ty.form(c), Va.Form{0, 1}), _)),
             Va.Walk.done(Va.Term.end(open, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Sx.Merge.selection{U.U(l)}, U.U(blk), v3), Va.Walk{open, None{}, vs, ends, es}, U.U(blk), v3, [U.U(1n+l), U.U(2n+l)]), None{}) ==
           Some{Va.Walk{op_2, None{}, v3, ends1, es1}} : Maybe<&2, Va.Walk>};
         %Equal.sym(Maybe<&2, Va.Edge>, Va.Open.turned(open), None{}, hturned) :
          {Va.Walk.done(Va.Term.end.if(_, open, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Sx.Merge.selection{U.U(l)}, U.U(blk), v3), Va.Walk{open, None{}, vs, ends, es}, U.U(blk), v3, [U.U(1n+l), U.U(2n+l)]) ==
           Some{Va.Walk{op_2, None{}, v3, ends1, es1}} : Maybe<&2, Va.Walk>};
         %Equal.sym(Bool, U32.is_eq(U.U(2n+l), U.U(1n+l)), False{}, hne12) :
          {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>, Bool.and(Bool.and(Nat.is_eq(2n, List.length(&2, U32, Con{U.U(1n+l), Va.Numbers.con(_, U.U(2n+l), Nil{})})), True{}), Bool.not(U32.is_eq(U.U(l), U.U(blk)))),
             Some{Va.Ended{Con{Va.Open.choice{U.U(l), Va.Numbers.without(Con{U.U(l), Va.Open.loop_exits(open)}, [U.U(1n+l), U.U(2n+l)]), v3}, open}, None{}}}, None{}),
             Va.Walk{open, None{}, vs, ends, es}, U.U(blk), v3, [U.U(1n+l), U.U(2n+l)]) == Some{Va.Walk{op_2, None{}, v3, ends1, es1}} : Maybe<&2, Va.Walk>};
         %Equal.sym(Bool, U32.is_eq(U.U(l), U.U(blk)), False{}, hnelb) :
          {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>, Bool.not(_),
             Some{Va.Ended{Con{Va.Open.choice{U.U(l), Va.Numbers.without(Con{U.U(l), Va.Open.loop_exits(open)}, [U.U(1n+l), U.U(2n+l)]), v3}, open}, None{}}}, None{}),
             Va.Walk{open, None{}, vs, ends, es}, U.U(blk), v3, [U.U(1n+l), U.U(2n+l)]) == Some{Va.Walk{op_2, None{}, v3, ends1, es1}} : Maybe<&2, Va.Walk>};
         %Equal.sym(List<&2, U32>, Va.Numbers.without(Con{U.U(l), Va.Open.loop_exits(open)}, [U.U(1n+l), U.U(2n+l)]), [U.U(1n+l), U.U(2n+l)], hwout) :
          {Some{Va.Walk{Con{Va.Open.choice{U.U(l), _, v3}, open}, None{}, v3, ends1, es1}} == Some{Va.Walk{op_2, None{}, v3, ends1, es1}} : Maybe<&2, Va.Walk>}; {==})
      +hbeg : {Va.Walk.begin(Va.Walk{op_2, None{}, v3, ends1, es1}, U.U(1n+l)) == Some{Va.Begun{op_1, v3}} : Maybe<&2, Va.Begun>} =
        (%Equal.sym(Bool, U32.is_eq(U.U(1n+l), U.U(1n+l)), True{}, u32.eq.refl(U.U(1n+l))) :
          {Bool.pick(Maybe<&2, Va.Begun>, Bool.or(_, Bool.or(U32.is_eq(U.U(2n+l), U.U(1n+l)), False{})),
             Some{Va.Begun{Con{Va.Open.choice{U.U(l), Va.Numbers.con(_, U.U(1n+l), Va.Numbers.con(U32.is_eq(U.U(2n+l), U.U(1n+l)), U.U(2n+l), Nil{})), v3}, open}, v3}},
             Bool.pick(Maybe<&2, Va.Begun>, False{}, Some{Va.Begun{open, v3}}, None{})) == Some{Va.Begun{op_1, v3}} : Maybe<&2, Va.Begun>};
         %Equal.sym(Bool, U32.is_eq(U.U(2n+l), U.U(1n+l)), False{}, hne12) :
          {Some{Va.Begun{Con{Va.Open.choice{U.U(l), Va.Numbers.con(_, U.U(2n+l), Nil{}), v3}, open}, v3}} == Some{Va.Begun{op_1, v3}} : Maybe<&2, Va.Begun>}; {==})
      Equal.trans(Maybe<&2, Va.Walk>,
        Va.Walk.go(Con{Tt.Tail.block(U.U(1n+l), body_a), blks_a}, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{v3}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Va.Walk.go(Con{Tt.Tail.block(U.U(1n+l), body_a), blks_a}, Some{Va.Walk{op_2, None{}, v3, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()),
        Walk.from_body(U.U(1n+l), body_a, blks_a, op_1, v3, ends1, es1, f0),
        Equal.cong(Maybe<&2, Va.Walk>, Maybe<&2, Va.Walk>, mw => Va.Walk.go(Con{Tt.Tail.block(U.U(1n+l), body_a), blks_a}, mw, False{}, Known0(f0), 0, Tt.Ty.void()),
          Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{v3}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Tt.Ty.void()),
          Some{Va.Walk{op_2, None{}, v3, ends1, es1}}, hend),
        walk.step.begin(U.U(1n+l), body_a, blks_a, op_2, None{}, v3, ends1, es1, op_1, v3, f0, hbeg))

def walk.switch.head(+blk: Nat, +l: Nat, +xid: U32, +cs: Sh.Code, +open: List<&2, Va.Open>, +vs: Tr.Tree<Sx.Ty>, +ve: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +r_cs: List<&2, Sx.Block>, +f0: Sx.Fun,
  +hcs: {CodeOk(cs, True{}) == True{} : Bool}, +hne: {Bool.not(Nat.is_eq(Cases.len(cs), 0n)) == True{} : Bool},
  +fl: {N.fits(32n, l) == True{} : Bool}, +fna: {N.fits(32n, Nat.add(1n+l, Cases.len(cs))) == True{} : Bool},
  +fr_l: {N.fits(32n, Nat.add(l, 1n+Cases.len(cs))) == True{} : Bool}, +fblk: {N.fits(32n, blk) == True{} : Bool},
  +hblk: {Nat.is_lt(blk, l) == True{} : Bool}, +hturned: {Va.Open.turned(open) == None{} : Maybe<&2, Va.Edge>},
  +hve: {Tr.Tree.get(Sx.Ty, ve, xid) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Walk.go(r_cs, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{ve}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.switch{xid, U.U(l), Tt.Cases.list(cs, 0, U.U(l))}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) ==
   Va.Walk.go(r_cs, Some{Va.Walk{Con{Va.Open.choice{U.U(l), Range(Cases.len(cs), 1n+l), ve}, open}, None{}, ve, Tr.Tree.set(Tr.Tree<Sx.Ty>, ends, U.U(blk), ve), Va.Edges.from(U.U(blk), Range(1n+Cases.len(cs), l), es)}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>}:
  +tm : Sx.Term = Sx.Term.switch{xid, U.U(l), Tt.Cases.list(cs, 0, U.U(l))}
  +f0c : {N.fits(32n, Nat.add(0n, Cases.len(cs))) == True{} : Bool} = N.fits.le(32n, Cases.len(cs), Nat.add(1n+l, Cases.len(cs)), nat.add.le.r(1n+l, Cases.len(cs)), fna)
  +hdist_n : {Va.Numbers.are_distinct(Va.Case.numbers(Tt.Cases.list(cs, 0, U.U(l)))) == True{} : Bool} =
    Equal.trans(Bool, Va.Numbers.are_distinct(Va.Case.numbers(Tt.Cases.list(cs, 0, U.U(l)))), Va.Numbers.are_distinct(Range(Cases.len(cs), 0n)), True{},
      Equal.cong(List<&2, U32>, Bool, xs => Va.Numbers.are_distinct(xs), Va.Case.numbers(Tt.Cases.list(cs, 0, U.U(l))), Range(Cases.len(cs), 0n), cases.numbers.range(cs, 0n, U.U(l), hcs)),
      numbers.distinct.range(Cases.len(cs), 0n, f0c))
  +htgts : {Va.Term.targets(tm) == Range(1n+Cases.len(cs), l) : List<&2, U32>} =
    Equal.trans(List<&2, U32>, Va.Numbers.once(Con{U.U(l), Va.Case.targets(Tt.Cases.list(cs, 0, U.U(l)))}),
      Va.Numbers.once(Range(1n+Cases.len(cs), l)), Range(1n+Cases.len(cs), l),
      Equal.cong(List<&2, U32>, List<&2, U32>, xs => Va.Numbers.once(Con{U.U(l), xs}), Va.Case.targets(Tt.Cases.list(cs, 0, U.U(l))), Range(Cases.len(cs), 1n+l), cases.targets.range(cs, 0, l, hcs)),
      numbers.once.range(1n+Cases.len(cs), l, fr_l))
  +hdist_t = numbers.distinct.range(1n+Cases.len(cs), l, fr_l)
  +hn1 = range.not.one(Cases.len(cs), l, hne)
  +hnelb = u32.ne.of.gt(l, blk, fl, fblk, hblk)
  +hwout : {Va.Numbers.without([U.U(l)], Range(1n+Cases.len(cs), l)) == Range(Cases.len(cs), 1n+l) : List<&2, U32>} =
    (%Equal.sym(Bool, U32.is_eq(U.U(l), U.U(l)), True{}, u32.eq.refl(U.U(l))) :
      {Va.Numbers.con(_, U.U(l), Va.Numbers.less(Range(Cases.len(cs), 1n+l), U.U(l))) == Range(Cases.len(cs), 1n+l) : List<&2, U32>};
     numbers.less.range(Cases.len(cs), 1n+l, l, Rw.nat.lt.succ(l), fna))
  +op_cs : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), Range(Cases.len(cs), 1n+l), ve}, open}
  +ends1 = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends, U.U(blk), ve)
  +es1 = Va.Edges.from(U.U(blk), Range(1n+Cases.len(cs), l), es)
  +hend : {Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{ve}, U.U(blk), Sx.Merge.selection{U.U(l)}, tm, Tt.Ty.void()) == Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>} =
    (%Equal.sym(Bool, Va.Numbers.are_distinct(Va.Case.numbers(Tt.Cases.list(cs, 0, U.U(l)))), True{}, hdist_n) :
      {Bool.pick(Maybe<&2, Va.Walk>, Bool.and(_, Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, c => Va.Ty.is_word(c), Tr.Tree.get(Sx.Ty, ve, xid)))),
         Va.Walk.done(Va.Term.end(open, tm, Sx.Merge.selection{U.U(l)}, U.U(blk), ve), Va.Walk{open, None{}, vs, ends, es}, U.U(blk), ve, Va.Term.targets(tm)), None{}) ==
       Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, ve, xid), Some{Tt.Ty.word()}, hve) :
      {Bool.pick(Maybe<&2, Va.Walk>, Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, c => Va.Ty.is_word(c), _)),
         Va.Walk.done(Va.Term.end(open, tm, Sx.Merge.selection{U.U(l)}, U.U(blk), ve), Va.Walk{open, None{}, vs, ends, es}, U.U(blk), ve, Va.Term.targets(tm)), None{}) ==
       Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Maybe<&2, Va.Edge>, Va.Open.turned(open), None{}, hturned) :
      {Va.Walk.done(Va.Term.end.if(_, open, tm, Sx.Merge.selection{U.U(l)}, U.U(blk), ve), Va.Walk{open, None{}, vs, ends, es}, U.U(blk), ve, Va.Term.targets(tm)) ==
       Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(List<&2, U32>, Va.Term.targets(tm), Range(1n+Cases.len(cs), l), htgts) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>, Bool.and(Bool.and(Va.Numbers.are_distinct(_), Bool.not(Va.Numbers.is_one_at_most(_))), Bool.not(U32.is_eq(U.U(l), U.U(blk)))),
         Some{Va.Ended{Con{Va.Open.choice{U.U(l), Va.Numbers.without([U.U(l)], _), ve}, open}, None{}}}, None{}),
         Va.Walk{open, None{}, vs, ends, es}, U.U(blk), ve, _) == Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, Va.Numbers.are_distinct(Range(1n+Cases.len(cs), l)), True{}, hdist_t) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>, Bool.and(Bool.and(_, Bool.not(Va.Numbers.is_one_at_most(Range(1n+Cases.len(cs), l)))), Bool.not(U32.is_eq(U.U(l), U.U(blk)))),
         Some{Va.Ended{Con{Va.Open.choice{U.U(l), Va.Numbers.without([U.U(l)], Range(1n+Cases.len(cs), l)), ve}, open}, None{}}}, None{}),
         Va.Walk{open, None{}, vs, ends, es}, U.U(blk), ve, Range(1n+Cases.len(cs), l)) == Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, Bool.not(Va.Numbers.is_one_at_most(Range(1n+Cases.len(cs), l))), True{}, hn1) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>, Bool.and(_, Bool.not(U32.is_eq(U.U(l), U.U(blk)))),
         Some{Va.Ended{Con{Va.Open.choice{U.U(l), Va.Numbers.without([U.U(l)], Range(1n+Cases.len(cs), l)), ve}, open}, None{}}}, None{}),
         Va.Walk{open, None{}, vs, ends, es}, U.U(blk), ve, Range(1n+Cases.len(cs), l)) == Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, U32.is_eq(U.U(l), U.U(blk)), False{}, hnelb) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>, Bool.not(_),
         Some{Va.Ended{Con{Va.Open.choice{U.U(l), Va.Numbers.without([U.U(l)], Range(1n+Cases.len(cs), l)), ve}, open}, None{}}}, None{}),
         Va.Walk{open, None{}, vs, ends, es}, U.U(blk), ve, Range(1n+Cases.len(cs), l)) == Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(List<&2, U32>, Va.Numbers.without([U.U(l)], Range(1n+Cases.len(cs), l)), Range(Cases.len(cs), 1n+l), hwout) :
      {Some{Va.Walk{Con{Va.Open.choice{U.U(l), _, ve}, open}, None{}, ve, ends1, es1}} == Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>}; {==})
  Equal.cong(Maybe<&2, Va.Walk>, Maybe<&2, Va.Walk>, mw => Va.Walk.go(r_cs, mw, False{}, Known0(f0), 0, Tt.Ty.void()),
    Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{ve}, U.U(blk), Sx.Merge.selection{U.U(l)}, tm, Tt.Ty.void()),
    Some{Va.Walk{op_cs, None{}, ve, ends1, es1}}, hend)

def WalkPre(is_case: Bool, c: Sh.Code, n: Nat, m: U32, j: Nat, tail: Tt.Tail, blk: Nat, open: List<&2, Va.Open>, out_next: Maybe<&2, U32>, vs_sw: Tr.Tree<Sx.Ty>) -> Data:
  match is_case:
    case False{}:
      K.P2({Nat.is_lt(blk, n) == True{} : Bool}, TailValid(tail, open, out_next))
    case True{}:
      K.P2({Nat.is_le(Nat.add(1n+j, Cases.len(c)), n) == True{} : Bool},
      K.P2({U32.is_eq(m, 120) == False{} : Bool}, BaseVs(vs_sw)))

def walk.code(c: Sh.Code, is_case: Bool, +n: Nat, +m: U32, +j: Nat, +tail: Tt.Tail, +rest: List<&2, Sx.Block>,
  +blk: Nat, +open: List<&2, Va.Open>, +out_next: Maybe<&2, U32>, +vs: Tr.Tree<Sx.Ty>, +vs_sw: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +f0: Sx.Fun,
  +hc: {CodeOk(c, is_case) == True{} : Bool}, +h121: {Nat.is_le(121n, n) == True{} : Bool},
  +fh: {N.fits(32n, Nat.add(n, Code.size(c))) == True{} : Bool}, +ook: OpenOk(open, n),
  +bv: BaseVs(vs), +he: {Va.Edges.to(es, 120) == Nil{} : List<&2, U32>},
  pre: WalkPre(is_case, c, n, m, j, tail, blk, open, out_next, vs_sw)) ->
  WalkGoal(is_case, c, n, m, j, tail, rest, blk, open, out_next, vs, vs_sw, ends, es, f0):
  match c is_case hc fh pre:
    case Sh.Code.end{} False{} _ _ Tuple{_, tv}:
      walk.from_body.tail(U.U(blk), tail, rest, open, out_next, vs, ends, es, f0,
        K.p2.fst({Va.Open.turned(open) == None{} : Maybe<&2, Va.Edge>}, AllLt(Va.Open.loop_exits(open), n), ook), tv, bv, he)
    case Sh.Code.end{} True{} _ _ _:
      (vs, (ends, (es, (bv, (he, {==})))))
    case Sh.Code.set{+v, +e, +d} False{} +hs +fh0 Tuple{+hblk, +tv}:
      +hv = K.and.l(U32.is_lt(v, 28), Bool.and(ExpOk(e), CodeOk(d, False{})), hs)
      +hed = K.and.r(U32.is_lt(v, 28), Bool.and(ExpOk(e), CodeOk(d, False{})), hs)
      +he_ok = K.and.l(ExpOk(e), CodeOk(d, False{}), hed)
      +hd = K.and.r(ExpOk(e), CodeOk(d, False{}), hed)
      +ne = Nat.add(n, Exp.size(e))
      +fhd : {N.fits(32n, Nat.add(ne, Code.size(d))) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(ne, Code.size(d)), Nat.add(n, Nat.add(Exp.size(e), Code.size(d))), K.add.assoc(n, Exp.size(e), Code.size(d))) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fne = N.fits.le(32n, ne, Nat.add(ne, Code.size(d)), K.le.add(ne, Code.size(d)), fhd)
      +h120_n = K.le.trans(120n, 121n, n, {==}, h121)
      +ve = VsTree.exp(e, n, vs)
      +bve = base.vs.exp(e, n, vs, fne, h120_n, bv)
      +body_d = Tt.Code.body(d, Ks.Ids0(), U.U(ne), tail)
      +blks_d = Tt.Code.blocks(d, Ks.Ids0(), U.U(ne), m, U.U(j), tail, rest)
      +eq1 : {Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.set{v, e, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.set{v, e, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0) ==
              Walk.from_body(U.U(blk), body_d, blks_d, open, ve, ends, es, f0) : Maybe<&2, Va.Walk>} =
        (%Equal.sym(U32, Tt.Exp.next(e, U.U(n)), U.U(ne), exp.next.size(e, n)) :
          {Walk.from_body(U.U(blk), Tt.Tail.exp(e, Ks.Ids0(), U.U(n), Tt.Tail.con(Sx.Ins.store{Sh.Ids.var(Ks.Ids0(), v), Tt.Exp.id(e, Ks.Ids0(), U.U(n)), False{}}, Tt.Code.body(d, Ks.Ids0(), _, tail))),
             Tt.Code.blocks(d, Ks.Ids0(), _, m, U.U(j), tail, rest), open, vs, ends, es, f0) ==
           Walk.from_body(U.U(blk), body_d, blks_d, open, ve, ends, es, f0) : Maybe<&2, Va.Walk>};
         Equal.trans(Maybe<&2, Va.Walk>,
           Walk.from_body(U.U(blk), Tt.Tail.exp(e, Ks.Ids0(), U.U(n), Tt.Tail.con(Sx.Ins.store{Sh.Ids.var(Ks.Ids0(), v), Tt.Exp.id(e, Ks.Ids0(), U.U(n)), False{}}, body_d)), blks_d, open, vs, ends, es, f0),
           Walk.from_body(U.U(blk), Tt.Tail.con(Sx.Ins.store{Sh.Ids.var(Ks.Ids0(), v), Tt.Exp.id(e, Ks.Ids0(), U.U(n)), False{}}, body_d), blks_d, open, ve, ends, es, f0),
           Walk.from_body(U.U(blk), body_d, blks_d, open, ve, ends, es, f0),
           walk.from_body.exp(U.U(blk), e, n, Tt.Tail.con(Sx.Ins.store{Sh.Ids.var(Ks.Ids0(), v), Tt.Exp.id(e, Ks.Ids0(), U.U(n)), False{}}, body_d), blks_d, open, vs, ends, es, f0, he_ok, fne, h120_n, bv),
           walk.from_body.store.var(U.U(blk), Sh.Ids.var(Ks.Ids0(), v), Tt.Exp.id(e, Ks.Ids0(), U.U(n)), body_d, blks_d, open, ve, ends, es, f0, base.vs.var(ve, v, hv, bve), vs.exp.id(e, n, vs, he_ok, bv))))
      %Equal.sym(Maybe<&2, Va.Walk>,
        Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.set{v, e, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.set{v, e, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
        Walk.from_body(U.U(blk), body_d, blks_d, open, ve, ends, es, f0), eq1) : WalkRes(rest, open, out_next, f0, _)
      walk.code(d, False{}, ne, m, j, tail, rest, blk, open, out_next, ve, vs_sw, ends, es, f0,
        hd, K.le.trans(121n, n, ne, h121, K.le.add(n, Exp.size(e))), fhd, open.ok.mono(open, n, ne, K.le.add(n, Exp.size(e)), ook),
        bve, he, (K.lt.le.lt(blk, n, ne, hblk, K.le.add(n, Exp.size(e))), tv))
    case Sh.Code.put{+b, +i, +e, +d} False{} +hp +fh0 Tuple{+hblk, +tv}:
      +hb = K.and.l(U32.is_lt(b, 4), Bool.and(ExpOk(i), Bool.and(ExpOk(e), CodeOk(d, False{}))), hp)
      +hied = K.and.r(U32.is_lt(b, 4), Bool.and(ExpOk(i), Bool.and(ExpOk(e), CodeOk(d, False{}))), hp)
      +hi = K.and.l(ExpOk(i), Bool.and(ExpOk(e), CodeOk(d, False{})), hied)
      +hed = K.and.r(ExpOk(i), Bool.and(ExpOk(e), CodeOk(d, False{})), hied)
      +he_ok = K.and.l(ExpOk(e), CodeOk(d, False{}), hed)
      +hd = K.and.r(ExpOk(e), CodeOk(d, False{}), hed)
      +ni = Nat.add(n, Exp.size(i))
      +p = Nat.add(ni, Exp.size(e))
      +eq_d : {Nat.add(1n+p, Code.size(d)) == Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))) : Nat} =
        Equal.trans(Nat, 1n+Nat.add(p, Code.size(d)), Nat.add(p, 1n+Code.size(d)), Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))),
          Equal.sym(Nat, Nat.add(p, 1n+Code.size(d)), 1n+Nat.add(p, Code.size(d)), K.add.succ(p, Code.size(d))),
          Equal.trans(Nat, Nat.add(Nat.add(ni, Exp.size(e)), 1n+Code.size(d)), Nat.add(ni, Nat.add(Exp.size(e), 1n+Code.size(d))),
            Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))),
            K.add.assoc(ni, Exp.size(e), 1n+Code.size(d)), K.add.assoc(n, Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))))
      +fhd : {N.fits(32n, Nat.add(1n+p, Code.size(d))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(1n+p, Code.size(d)), Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))), eq_d) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fp1 = N.fits.le(32n, 1n+p, Nat.add(1n+p, Code.size(d)), K.le.add(1n+p, Code.size(d)), fhd)
      +fp = N.fits.le(32n, p, 1n+p, K.le.succ(p, p, K.le.refl(p)), fp1)
      +fni = N.fits.le(32n, ni, p, K.le.add(ni, Exp.size(e)), fp)
      +h120_n = K.le.trans(120n, 121n, n, {==}, h121)
      +h120_ni = K.le.trans(120n, n, ni, h120_n, K.le.add(n, Exp.size(i)))
      +h120_p = K.le.trans(120n, ni, p, h120_ni, K.le.add(ni, Exp.size(e)))
      +vi = VsTree.exp(i, n, vs)
      +bvi = base.vs.exp(i, n, vs, fni, h120_n, bv)
      +ve = VsTree.exp(e, ni, vi)
      +bve = base.vs.exp(e, ni, vi, fp, h120_ni, bvi)
      +vp = Tr.Tree.set(Sx.Ty, ve, U.U(p), Tt.Ty.to_word())
      +bvp = base.vs.set(ve, p, Tt.Ty.to_word(), fp, h120_p, bve)
      +ki = Exp.id_nat(i, n)
      +hki = exp.id.lt(i, n, hi, h120_n)
      +fki = N.fits.le(32n, ki, ni, K.lt.weak(ki, ni, hki), fni)
      +hi_ve : {Tr.Tree.get(Sx.Ty, ve, Tt.Exp.id(i, Ks.Ids0(), U.U(n))) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>} =
        (%Equal.sym(U32, Tt.Exp.id(i, Ks.Ids0(), U.U(n)), U.U(ki), exp.id.nat(i, n)) : {Tr.Tree.get(Sx.Ty, ve, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>};
         Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, ve, U.U(ki)), Tr.Tree.get(Sx.Ty, vi, U.U(ki)), Some{Tt.Ty.word()},
           vs.exp.below(e, ni, vi, ki, fp, fki, hki),
           (%exp.id.nat(i, n) : {Tr.Tree.get(Sx.Ty, vi, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}; vs.exp.id(i, n, vs, hi, bv))))
      +ke = Exp.id_nat(e, ni)
      +hke = exp.id.lt(e, ni, he_ok, h120_ni)
      +fke = N.fits.le(32n, ke, p, K.lt.weak(ke, p, hke), fp)
      +he_vp : {Tr.Tree.get(Sx.Ty, vp, Tt.Exp.id(e, Ks.Ids0(), U.U(ni))) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>} =
        (%Equal.sym(U32, Tt.Exp.id(e, Ks.Ids0(), U.U(ni)), U.U(ke), exp.id.nat(e, ni)) : {Tr.Tree.get(Sx.Ty, vp, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>};
         Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vp, U.U(ke)), Tr.Tree.get(Sx.Ty, ve, U.U(ke)), Some{Tt.Ty.word()},
           T.other(Sx.Ty, U.U(ke), U.U(p), Tt.Ty.to_word(), ve, u32.ne.of.lt(ke, p, fke, fp, hke)),
           (%exp.id.nat(e, ni) : {Tr.Tree.get(Sx.Ty, ve, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}; vs.exp.id(e, ni, vi, he_ok, bvi))))
      +body_d = Tt.Code.body(d, Ks.Ids0(), U.U(1n+p), tail)
      +blks_d = Tt.Code.blocks(d, Ks.Ids0(), U.U(1n+p), m, U.U(j), tail, rest)
      +b_st = Tt.Tail.con(Sx.Ins.store{U.U(p), Tt.Exp.id(e, Ks.Ids0(), U.U(ni)), True{}}, body_d)
      +b_pl = Tt.Tail.con(Tt.Place.ins(b, Tt.Exp.id(i, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(p)), b_st)
      +b_e = Tt.Tail.exp(e, Ks.Ids0(), U.U(ni), b_pl)
      +eq1 : {Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.put{b, i, e, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.put{b, i, e, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0) ==
              Walk.from_body(U.U(blk), body_d, blks_d, open, vp, ends, es, f0) : Maybe<&2, Va.Walk>} =
        (%Equal.sym(U32, Tt.Exp.next(i, U.U(n)), U.U(ni), exp.next.size(i, n)) :
          {Walk.from_body(U.U(blk), Tt.Tail.exp(i, Ks.Ids0(), U.U(n), Tt.Tail.exp(e, Ks.Ids0(), _,
             Tt.Tail.con(Tt.Place.ins(b, Tt.Exp.id(i, Ks.Ids0(), U.U(n)), Ks.Ids0(), Tt.Exp.next(e, _)),
               Tt.Tail.con(Sx.Ins.store{Tt.Exp.next(e, _), Tt.Exp.id(e, Ks.Ids0(), _), True{}}, Tt.Code.body(d, Ks.Ids0(), U32.inc(Tt.Exp.next(e, _)), tail))))),
             Tt.Code.blocks(d, Ks.Ids0(), U32.inc(Tt.Exp.next(e, _)), m, U.U(j), tail, rest), open, vs, ends, es, f0) ==
           Walk.from_body(U.U(blk), body_d, blks_d, open, vp, ends, es, f0) : Maybe<&2, Va.Walk>};
         %Equal.sym(U32, Tt.Exp.next(e, U.U(ni)), U.U(p), exp.next.size(e, ni)) :
          {Walk.from_body(U.U(blk), Tt.Tail.exp(i, Ks.Ids0(), U.U(n), Tt.Tail.exp(e, Ks.Ids0(), U.U(ni),
             Tt.Tail.con(Tt.Place.ins(b, Tt.Exp.id(i, Ks.Ids0(), U.U(n)), Ks.Ids0(), _),
               Tt.Tail.con(Sx.Ins.store{_, Tt.Exp.id(e, Ks.Ids0(), U.U(ni)), True{}}, Tt.Code.body(d, Ks.Ids0(), U32.inc(_), tail))))),
             Tt.Code.blocks(d, Ks.Ids0(), U32.inc(_), m, U.U(j), tail, rest), open, vs, ends, es, f0) ==
           Walk.from_body(U.U(blk), body_d, blks_d, open, vp, ends, es, f0) : Maybe<&2, Va.Walk>};
         Equal.trans(Maybe<&2, Va.Walk>, Walk.from_body(U.U(blk), Tt.Tail.exp(i, Ks.Ids0(), U.U(n), b_e), blks_d, open, vs, ends, es, f0),
           Walk.from_body(U.U(blk), b_e, blks_d, open, vi, ends, es, f0), Walk.from_body(U.U(blk), body_d, blks_d, open, vp, ends, es, f0),
           walk.from_body.exp(U.U(blk), i, n, b_e, blks_d, open, vs, ends, es, f0, hi, fni, h120_n, bv),
           Equal.trans(Maybe<&2, Va.Walk>, Walk.from_body(U.U(blk), b_e, blks_d, open, vi, ends, es, f0),
             Walk.from_body(U.U(blk), b_pl, blks_d, open, ve, ends, es, f0), Walk.from_body(U.U(blk), body_d, blks_d, open, vp, ends, es, f0),
             walk.from_body.exp(U.U(blk), e, ni, b_pl, blks_d, open, vi, ends, es, f0, he_ok, fp, h120_ni, bvi),
             Equal.trans(Maybe<&2, Va.Walk>, Walk.from_body(U.U(blk), b_pl, blks_d, open, ve, ends, es, f0),
               Walk.from_body(U.U(blk), b_st, blks_d, open, vp, ends, es, f0), Walk.from_body(U.U(blk), body_d, blks_d, open, vp, ends, es, f0),
               walk.from_body.place(U.U(blk), b, Tt.Exp.id(i, Ks.Ids0(), U.U(n)), U.U(p), b_st, blks_d, open, ve, ends, es, f0, base.vs.buf(ve, b, hb, bve), base.vs.zero(ve, bve), hi_ve),
               walk.from_body.store.buf(U.U(blk), U.U(p), Tt.Exp.id(e, Ks.Ids0(), U.U(ni)), body_d, blks_d, open, vp, ends, es, f0, T.set(Sx.Ty, U.U(p), Tt.Ty.to_word(), ve), he_vp)))))
      +hn_p1 = K.le.trans(n, ni, 1n+p, K.le.add(n, Exp.size(i)), K.le.succ(ni, p, K.le.add(ni, Exp.size(e))))
      %Equal.sym(Maybe<&2, Va.Walk>,
        Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.put{b, i, e, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.put{b, i, e, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
        Walk.from_body(U.U(blk), body_d, blks_d, open, vp, ends, es, f0), eq1) : WalkRes(rest, open, out_next, f0, _)
      walk.code(d, False{}, 1n+p, m, j, tail, rest, blk, open, out_next, vp, vs_sw, ends, es, f0,
        hd, K.le.trans(121n, n, 1n+p, h121, hn_p1), fhd, open.ok.mono(open, n, 1n+p, hn_p1, ook), bvp, he, (K.lt.le.lt(blk, n, 1n+p, hblk, hn_p1), tv))
    case Sh.Code.if{+e, +a, +b, +d} False{} +hi +fh0 Tuple{+hblk, +tv}:
      +he_ok = K.and.l(ExpOk(e), Bool.and(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(d, False{}))), hi)
      +habd = K.and.r(ExpOk(e), Bool.and(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(d, False{}))), hi)
      +ha = K.and.l(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(d, False{})), habd)
      +hbd = K.and.r(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(d, False{})), habd)
      +hb = K.and.l(CodeOk(b, False{}), CodeOk(d, False{}), hbd)
      +hd = K.and.r(CodeOk(b, False{}), CodeOk(d, False{}), hbd)
      +l = Nat.add(n, Exp.size(e))
      +na : Nat = 4n+l
      +nb = Nat.add(na, Code.size(a))
      +nd = Nat.add(nb, Code.size(b))
      +s_abd = Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d)))
      +eq_d : {Nat.add(nd, Code.size(d)) == Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(nb, Code.size(b)), Code.size(d)), Nat.add(nb, Nat.add(Code.size(b), Code.size(d))), Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)),
          K.add.assoc(nb, Code.size(b), Code.size(d)),
          Equal.trans(Nat, Nat.add(Nat.add(4n+l, Code.size(a)), Nat.add(Code.size(b), Code.size(d))), 4n+Nat.add(l, s_abd), Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)),
            K.add.assoc(4n+l, Code.size(a), Nat.add(Code.size(b), Code.size(d))),
            Equal.trans(Nat, 4n+Nat.add(l, s_abd), Nat.add(l, 4n+s_abd), Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)),
              Equal.sym(Nat, Nat.add(l, 4n+s_abd), 4n+Nat.add(l, s_abd), nat.add4.l(l, s_abd)), K.add.assoc(n, Exp.size(e), 4n+s_abd))))
      +fhd : {N.fits(32n, Nat.add(nd, Code.size(d))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(nd, Code.size(d)), Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)), eq_d) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fnd = N.fits.le(32n, nd, Nat.add(nd, Code.size(d)), K.le.add(nd, Code.size(d)), fhd)
      +fnb = N.fits.le(32n, nb, nd, K.le.add(nb, Code.size(b)), fnd)
      +fna = N.fits.le(32n, na, nb, K.le.add(na, Code.size(a)), fnb)
      +fl3 = N.fits.le(32n, 3n+l, na, K.le.succ(3n+l, 3n+l, K.le.refl(3n+l)), fna)
      +fl2 = N.fits.le(32n, 2n+l, 3n+l, K.le.succ(2n+l, 2n+l, K.le.refl(2n+l)), fl3)
      +fl1 = N.fits.le(32n, 1n+l, 2n+l, K.le.succ(1n+l, 1n+l, K.le.refl(1n+l)), fl2)
      +fl = N.fits.le(32n, l, 1n+l, K.le.succ(l, l, K.le.refl(l)), fl1)
      +fblk = N.fits.le(32n, blk, l, K.lt.weak(blk, l, K.lt.le.lt(blk, n, l, hblk, K.le.add(n, Exp.size(e)))), fl)
      +h120_n = K.le.trans(120n, 121n, n, {==}, h121)
      +h121_l = K.le.trans(121n, n, l, h121, K.le.add(n, Exp.size(e)))
      +h120_l = K.le.trans(120n, 121n, l, {==}, h121_l)
      +h120_l3 = K.le.succ(120n, 2n+l, K.le.succ(120n, 1n+l, K.le.succ(120n, l, h120_l)))
      +h121_na = K.le.succ(121n, 3n+l, K.le.succ(121n, 2n+l, K.le.succ(121n, 1n+l, K.le.succ(121n, l, h121_l))))
      +h121_nb = K.le.trans(121n, na, nb, h121_na, K.le.add(na, Code.size(a)))
      +h121_nd = K.le.trans(121n, nb, nd, h121_nb, K.le.add(nb, Code.size(b)))
      +ve = VsTree.exp(e, n, vs)
      +bve = base.vs.exp(e, n, vs, fl, h120_n, bv)
      +v3 = Tr.Tree.set(Sx.Ty, ve, U.U(3n+l), Tt.Ty.bool())
      +bv3 = base.vs.set(ve, 3n+l, Tt.Ty.bool(), fl3, h120_l3, bve)
      +bd_blk = Tt.Tail.block(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail))
      +blks_d = Tt.Code.blocks(d, Ks.Ids0(), U.U(nd), m, U.U(j), tail, rest)
      +r_d : List<&2, Sx.Block> = Con{bd_blk, blks_d}
      +bb_blk = Tt.Tail.block(U.U(2n+l), Tt.Code.body(b, Ks.Ids0(), U.U(nb), Tt.Tail.goto(U.U(l))))
      +blks_b = Tt.Code.blocks(b, Ks.Ids0(), U.U(nb), m, U.U(j), Tt.Tail.goto(U.U(l)), r_d)
      +r_b : List<&2, Sx.Block> = Con{bb_blk, blks_b}
      +ba_blk = Tt.Tail.block(U.U(1n+l), Tt.Code.body(a, Ks.Ids0(), U.U(na), Tt.Tail.goto(U.U(l))))
      +blks_a = Tt.Code.blocks(a, Ks.Ids0(), U.U(na), m, U.U(j), Tt.Tail.goto(U.U(l)), r_b)
      +r_a : List<&2, Sx.Block> = Con{ba_blk, blks_a}
      +op_2 : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), [U.U(1n+l), U.U(2n+l)], v3}, open}
      +op_1 : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), [U.U(2n+l)], v3}, open}
      +op_0 : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), Nil{}, v3}, open}
      +ends1 = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends, U.U(blk), v3)
      +es1 : List<&2, Va.Edge> = Con{Va.Edge{U.U(blk), U.U(1n+l)}, Con{Va.Edge{U.U(blk), U.U(2n+l)}, es}}
      +he1 = edges.to.add(U.U(blk), U.U(1n+l), Con{Va.Edge{U.U(blk), U.U(2n+l)}, es}, u32.ne.of.gt(1n+l, 120n, fl1, {==}, K.lt.le.lt(120n, l, 1n+l, K.le.lt(120n, l, h121_l), K.le.succ(l, l, K.le.refl(l)))),
        edges.to.add(U.U(blk), U.U(2n+l), es, u32.ne.of.gt(2n+l, 120n, fl2, {==}, K.lt.le.lt(120n, l, 2n+l, K.le.lt(120n, l, h121_l), K.le.succ(l, 1n+l, K.le.succ(l, l, K.le.refl(l))))), he))
      +el = exp.next.size(e, n)
      +enb : {Tt.Code.next(a, U32.add(U.U(l), 4)) == U.U(nb) : U32} =
        Equal.trans(U32, Tt.Code.next(a, U32.add(U.U(l), 4)), Tt.Code.next(a, U.U(na)), U.U(nb),
          Equal.cong(U32, U32, z => Tt.Code.next(a, z), U32.add(U.U(l), 4), U.U(na), u32.add4(l)), code.next.size(a, na))
      +end_e : {Tt.Code.next(b, Tt.Code.next(a, U32.add(U.U(l), 4))) == U.U(nd) : U32} =
        Equal.trans(U32, Tt.Code.next(b, Tt.Code.next(a, U32.add(U.U(l), 4))), Tt.Code.next(b, U.U(nb)), U.U(nd),
          Equal.cong(U32, U32, z => Tt.Code.next(b, z), Tt.Code.next(a, U32.add(U.U(l), 4)), U.U(nb), enb), code.next.size(b, nb))
      +eq_blks : {Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest) == r_a : List<&2, Sx.Block>} =
        (%Equal.sym(U32, Tt.Exp.next(e, U.U(n)), U.U(l), el) :
          {Con{Tt.Tail.block(U32.add(_, 1), Tt.Code.body(a, Ks.Ids0(), U32.add(_, 4), Tt.Tail.goto(_))),
             Tt.Code.blocks(a, Ks.Ids0(), U32.add(_, 4), m, U.U(j), Tt.Tail.goto(_),
               Con{Tt.Tail.block(U32.add(_, 2), Tt.Code.body(b, Ks.Ids0(), Tt.Code.next(a, U32.add(_, 4)), Tt.Tail.goto(_))),
                 Tt.Code.blocks(b, Ks.Ids0(), Tt.Code.next(a, U32.add(_, 4)), m, U.U(j), Tt.Tail.goto(_),
                   Con{Tt.Tail.block(_, Tt.Code.body(d, Ks.Ids0(), Tt.Code.next(b, Tt.Code.next(a, U32.add(_, 4))), tail)),
                     Tt.Code.blocks(d, Ks.Ids0(), Tt.Code.next(b, Tt.Code.next(a, U32.add(_, 4))), m, U.U(j), tail, rest)})})} == r_a : List<&2, Sx.Block>};
         %Equal.sym(U32, Tt.Code.next(b, Tt.Code.next(a, U32.add(U.U(l), 4))), U.U(nd), end_e) :
          {Con{Tt.Tail.block(U32.add(U.U(l), 1), Tt.Code.body(a, Ks.Ids0(), U32.add(U.U(l), 4), Tt.Tail.goto(U.U(l)))),
             Tt.Code.blocks(a, Ks.Ids0(), U32.add(U.U(l), 4), m, U.U(j), Tt.Tail.goto(U.U(l)),
               Con{Tt.Tail.block(U32.add(U.U(l), 2), Tt.Code.body(b, Ks.Ids0(), Tt.Code.next(a, U32.add(U.U(l), 4)), Tt.Tail.goto(U.U(l)))),
                 Tt.Code.blocks(b, Ks.Ids0(), Tt.Code.next(a, U32.add(U.U(l), 4)), m, U.U(j), Tt.Tail.goto(U.U(l)),
                   Con{Tt.Tail.block(U.U(l), Tt.Code.body(d, Ks.Ids0(), _, tail)), Tt.Code.blocks(d, Ks.Ids0(), _, m, U.U(j), tail, rest)})})} == r_a : List<&2, Sx.Block>};
         %Equal.sym(U32, Tt.Code.next(a, U32.add(U.U(l), 4)), U.U(nb), enb) :
          {Con{Tt.Tail.block(U32.add(U.U(l), 1), Tt.Code.body(a, Ks.Ids0(), U32.add(U.U(l), 4), Tt.Tail.goto(U.U(l)))),
             Tt.Code.blocks(a, Ks.Ids0(), U32.add(U.U(l), 4), m, U.U(j), Tt.Tail.goto(U.U(l)),
               Con{Tt.Tail.block(U32.add(U.U(l), 2), Tt.Code.body(b, Ks.Ids0(), _, Tt.Tail.goto(U.U(l)))),
                 Tt.Code.blocks(b, Ks.Ids0(), _, m, U.U(j), Tt.Tail.goto(U.U(l)), r_d)})} == r_a : List<&2, Sx.Block>};
         %Equal.sym(U32, U32.add(U.U(l), 4), U.U(na), u32.add4(l)) :
          {Con{Tt.Tail.block(U32.add(U.U(l), 1), Tt.Code.body(a, Ks.Ids0(), _, Tt.Tail.goto(U.U(l)))),
             Tt.Code.blocks(a, Ks.Ids0(), _, m, U.U(j), Tt.Tail.goto(U.U(l)),
               Con{Tt.Tail.block(U32.add(U.U(l), 2), Tt.Code.body(b, Ks.Ids0(), U.U(nb), Tt.Tail.goto(U.U(l)))), blks_b})} == r_a : List<&2, Sx.Block>};
         %Equal.sym(U32, U32.add(U.U(l), 2), U.U(2n+l), u32.add2(l)) :
          {Con{Tt.Tail.block(U32.add(U.U(l), 1), Tt.Code.body(a, Ks.Ids0(), U.U(na), Tt.Tail.goto(U.U(l)))),
             Tt.Code.blocks(a, Ks.Ids0(), U.U(na), m, U.U(j), Tt.Tail.goto(U.U(l)), Con{Tt.Tail.block(_, Tt.Code.body(b, Ks.Ids0(), U.U(nb), Tt.Tail.goto(U.U(l)))), blks_b})} == r_a : List<&2, Sx.Block>};
         %Equal.sym(U32, U32.add(U.U(l), 1), U.U(1n+l), u32.add1(l)) :
          {Con{Tt.Tail.block(_, Tt.Code.body(a, Ks.Ids0(), U.U(na), Tt.Tail.goto(U.U(l)))), blks_a} == r_a : List<&2, Sx.Block>}; {==})
      +eq_body : {Tt.Code.body(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), tail) ==
                  Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))]),
                          Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}} : Tt.Tail} =
        (%Equal.sym(U32, Tt.Exp.next(e, U.U(n)), U.U(l), el) :
          {Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U32.add(_, 3))]), Sx.Merge.selection{_}, Sx.Term.cond{U32.add(_, 3), U32.add(_, 1), U32.add(_, 2)}} ==
           Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}} : Tt.Tail};
         %Equal.sym(U32, U32.add(U.U(l), 3), U.U(3n+l), u32.add3(l)) :
          {Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), _)]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{_, U32.add(U.U(l), 1), U32.add(U.U(l), 2)}} ==
           Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}} : Tt.Tail};
         %Equal.sym(U32, U32.add(U.U(l), 2), U.U(2n+l), u32.add2(l)) :
          {Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U32.add(U.U(l), 1), _}} ==
           Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}} : Tt.Tail};
         %Equal.sym(U32, U32.add(U.U(l), 1), U.U(1n+l), u32.add1(l)) :
          {Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), _, U.U(2n+l)}} ==
           Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}} : Tt.Tail}; {==})
      +hbt : {Va.Block.types(Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))]), True{}, False{}, vs, Known0(f0), 0) == Some{v3} : Maybe<&2, Tr.Tree<Sx.Ty>>} =
        Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>,
          Va.Block.types(Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))]), True{}, False{}, vs, Known0(f0), 0),
          Va.Block.types([Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))], True{}, False{}, ve, Known0(f0), 0), Some{v3},
          block.types.exp(e, n, [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))], vs, f0, he_ok, fl, h120_n, bv),
          block.types.test(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), U.U(3n+l), Nil{}, ve, f0, vs.exp.id(e, n, vs, he_ok, bv), base.vs.zero(ve, bve)))
      +eq_step0 : {Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0) ==
                   Walk.from_body(U.U(1n+l), Tt.Code.body(a, Ks.Ids0(), U.U(na), Tt.Tail.goto(U.U(l))), blks_a, op_1, v3, ends1, es1, f0) : Maybe<&2, Va.Walk>} =
        Equal.trans(Maybe<&2, Va.Walk>,
          Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
          Va.Walk.go(r_a, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{v3}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
          Walk.from_body(U.U(1n+l), Tt.Code.body(a, Ks.Ids0(), U.U(na), Tt.Tail.goto(U.U(l))), blks_a, op_1, v3, ends1, es1, f0),
          Equal.trans(Maybe<&2, Va.Walk>,
            Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
            Walk.from_body(U.U(blk), Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}}, r_a, open, vs, ends, es, f0),
            Va.Walk.go(r_a, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{v3}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
            Equal.trans(Maybe<&2, Va.Walk>,
              Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
              Walk.from_body(U.U(blk), Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}},
                Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
              Walk.from_body(U.U(blk), Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}}, r_a, open, vs, ends, es, f0),
              Equal.cong(Tt.Tail, Maybe<&2, Va.Walk>, bd => Walk.from_body(U.U(blk), bd, Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
                Tt.Code.body(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), tail), Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}}, eq_body),
              Equal.cong(List<&2, Sx.Block>, Maybe<&2, Va.Walk>, bs => Walk.from_body(U.U(blk), Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}}, bs, open, vs, ends, es, f0),
                Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), r_a, eq_blks)),
            Equal.cong(Maybe<&2, Tr.Tree<Sx.Ty>>, Maybe<&2, Va.Walk>,
              mvs => Va.Walk.go(r_a, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, mvs, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
              Va.Block.types(Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))]), True{}, False{}, vs, Known0(f0), 0), Some{v3}, hbt)),
          walk.if.head(blk, l, open, vs, v3, ends, es, blks_a, f0, fl, fl1, fl2, fblk, K.lt.le.lt(blk, n, l, hblk, K.le.add(n, Exp.size(e))),
            open.ok.mono(open, n, l, K.le.add(n, Exp.size(e)), ook), T.set(Sx.Ty, U.U(3n+l), Tt.Ty.bool(), ve), Tt.Code.body(a, Ks.Ids0(), U.U(na), Tt.Tail.goto(U.U(l)))))
      +ra_res = walk.code(a, False{}, na, m, j, Tt.Tail.goto(U.U(l)), r_b, 1n+l, op_1, None{}, v3, vs_sw, ends1, es1, f0,
        ha, h121_na, fnb, ({==}, all.lt.mono(Va.Open.loop_exits(open), n, na, K.le.trans(n, l, na, K.le.add(n, Exp.size(e)), K.le.succ(l, 3n+l, K.le.succ(l, 2n+l, K.le.succ(l, 1n+l, K.le.succ(l, l, K.le.refl(l)))))), K.p2.snd({Va.Open.turned(open) == None{} : Maybe<&2, Va.Edge>}, AllLt(Va.Open.loop_exits(open), n), ook))),
        bv3, he1, (K.lt.succ(1n+l, 3n+l, K.lt.succ(1n+l, 2n+l, Rw.nat.lt.succ(1n+l))), tail.valid.choice(l, [U.U(2n+l)], v3, open, fl, K.le.lt(120n, l, h121_l))))
      walk.res.bind(r_b, op_1, None{}, f0, Walk.from_body(U.U(1n+l), Tt.Code.body(a, Ks.Ids0(), U.U(na), Tt.Tail.goto(U.U(l))), blks_a, op_1, v3, ends1, es1, f0),
        WalkRes(rest, open, out_next, f0, Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0)),
        ra_res,
        +vs_a => +ends_a => +es_a => +bv_a => +he_a => +eq_a =>
          +eq_b_in : {Va.Walk.go(r_b, Some{Va.Walk{op_1, None{}, vs_a, ends_a, es_a}}, False{}, Known0(f0), 0, Tt.Ty.void()) ==
                      Walk.from_body(U.U(2n+l), Tt.Code.body(b, Ks.Ids0(), U.U(nb), Tt.Tail.goto(U.U(l))), blks_b, op_0, v3, ends_a, es_a, f0) : Maybe<&2, Va.Walk>} =
            walk.step.begin(U.U(2n+l), Tt.Code.body(b, Ks.Ids0(), U.U(nb), Tt.Tail.goto(U.U(l))), blks_b, op_1, None{}, vs_a, ends_a, es_a, op_0, v3, f0,
              (%Equal.sym(Bool, U32.is_eq(U.U(2n+l), U.U(2n+l)), True{}, u32.eq.refl(U.U(2n+l))) :
                {Bool.pick(Maybe<&2, Va.Begun>, Bool.or(_, False{}), Some{Va.Begun{Con{Va.Open.choice{U.U(l), Va.Numbers.con(_, U.U(2n+l), Nil{}), v3}, open}, v3}},
                   Bool.pick(Maybe<&2, Va.Begun>, False{}, Some{Va.Begun{open, v3}}, None{})) == Some{Va.Begun{op_0, v3}} : Maybe<&2, Va.Begun>}; {==}))
          +rb_res = walk.code(b, False{}, nb, m, j, Tt.Tail.goto(U.U(l)), r_d, 2n+l, op_0, None{}, v3, vs_sw, ends_a, es_a, f0,
            hb, h121_nb, fnd, ({==}, all.lt.mono(Va.Open.loop_exits(open), n, nb, K.le.trans(n, na, nb, K.le.trans(n, l, na, K.le.add(n, Exp.size(e)), K.le.succ(l, 3n+l, K.le.succ(l, 2n+l, K.le.succ(l, 1n+l, K.le.succ(l, l, K.le.refl(l)))))), K.le.add(na, Code.size(a))), K.p2.snd({Va.Open.turned(open) == None{} : Maybe<&2, Va.Edge>}, AllLt(Va.Open.loop_exits(open), n), ook))),
            bv3, he_a, (K.lt.le.lt(2n+l, na, nb, K.lt.succ(2n+l, 3n+l, Rw.nat.lt.succ(2n+l)), K.le.add(na, Code.size(a))), tail.valid.choice(l, Nil{}, v3, open, fl, K.le.lt(120n, l, h121_l))))
          walk.res.bind(r_d, op_0, None{}, f0, Walk.from_body(U.U(2n+l), Tt.Code.body(b, Ks.Ids0(), U.U(nb), Tt.Tail.goto(U.U(l))), blks_b, op_0, v3, ends_a, es_a, f0),
            WalkRes(rest, open, out_next, f0, Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0)),
            rb_res,
            +vs_b => +ends_b => +es_b => +bv_b => +he_b => +eq_b =>
              +eq_d_in : {Va.Walk.go(r_d, Some{Va.Walk{op_0, None{}, vs_b, ends_b, es_b}}, False{}, Known0(f0), 0, Tt.Ty.void()) ==
                          Walk.from_body(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail), blks_d, open, v3, ends_b, es_b, f0) : Maybe<&2, Va.Walk>} =
                walk.step.begin(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail), blks_d, op_0, None{}, vs_b, ends_b, es_b, open, v3, f0,
                  (%Equal.sym(Bool, U32.is_eq(U.U(l), U.U(l)), True{}, u32.eq.refl(U.U(l))) :
                    {Bool.pick(Maybe<&2, Va.Begun>, _, Some{Va.Begun{open, v3}}, None{}) == Some{Va.Begun{open, v3}} : Maybe<&2, Va.Begun>}; {==}))
              +eq_all : {Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0) ==
                         Walk.from_body(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail), blks_d, open, v3, ends_b, es_b, f0) : Maybe<&2, Va.Walk>} =
                Equal.trans(Maybe<&2, Va.Walk>,
                  Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
                  Walk.from_body(U.U(1n+l), Tt.Code.body(a, Ks.Ids0(), U.U(na), Tt.Tail.goto(U.U(l))), blks_a, op_1, v3, ends1, es1, f0),
                  Walk.from_body(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail), blks_d, open, v3, ends_b, es_b, f0),
                  eq_step0,
                  Equal.trans(Maybe<&2, Va.Walk>,
                    Walk.from_body(U.U(1n+l), Tt.Code.body(a, Ks.Ids0(), U.U(na), Tt.Tail.goto(U.U(l))), blks_a, op_1, v3, ends1, es1, f0),
                    Walk.from_body(U.U(2n+l), Tt.Code.body(b, Ks.Ids0(), U.U(nb), Tt.Tail.goto(U.U(l))), blks_b, op_0, v3, ends_a, es_a, f0),
                    Walk.from_body(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail), blks_d, open, v3, ends_b, es_b, f0),
                    Equal.trans(Maybe<&2, Va.Walk>,
                      Walk.from_body(U.U(1n+l), Tt.Code.body(a, Ks.Ids0(), U.U(na), Tt.Tail.goto(U.U(l))), blks_a, op_1, v3, ends1, es1, f0),
                      Va.Walk.go(r_b, Some{Va.Walk{op_1, None{}, vs_a, ends_a, es_a}}, False{}, Known0(f0), 0, Tt.Ty.void()),
                      Walk.from_body(U.U(2n+l), Tt.Code.body(b, Ks.Ids0(), U.U(nb), Tt.Tail.goto(U.U(l))), blks_b, op_0, v3, ends_a, es_a, f0),
                      eq_a, eq_b_in),
                    Equal.trans(Maybe<&2, Va.Walk>,
                      Walk.from_body(U.U(2n+l), Tt.Code.body(b, Ks.Ids0(), U.U(nb), Tt.Tail.goto(U.U(l))), blks_b, op_0, v3, ends_a, es_a, f0),
                      Va.Walk.go(r_d, Some{Va.Walk{op_0, None{}, vs_b, ends_b, es_b}}, False{}, Known0(f0), 0, Tt.Ty.void()),
                      Walk.from_body(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail), blks_d, open, v3, ends_b, es_b, f0),
                      eq_b, eq_d_in)))
              +hl_nd = K.lt.le.lt(l, na, nd, K.lt.succ(l, 3n+l, K.lt.succ(l, 2n+l, K.lt.succ(l, 1n+l, Rw.nat.lt.succ(l)))), K.le.trans(na, nb, nd, K.le.add(na, Code.size(a)), K.le.add(nb, Code.size(b))))
              %Equal.sym(Maybe<&2, Va.Walk>,
                Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
                Walk.from_body(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail), blks_d, open, v3, ends_b, es_b, f0), eq_all) : WalkRes(rest, open, out_next, f0, _)
              walk.code(d, False{}, nd, m, j, tail, rest, l, open, out_next, v3, vs_sw, ends_b, es_b, f0,
                hd, h121_nd, fhd, open.ok.mono(open, n, nd, K.le.trans(n, l, nd, K.le.add(n, Exp.size(e)), K.lt.weak(l, nd, hl_nd)), ook), bv3, he_b, (hl_nd, tv))))
    case Sh.Code.switch{+e, +cs, +d} False{} +hsw +fh0 Tuple{+hblk, +tv}:
      +he_ok = K.and.l(ExpOk(e), Bool.and(Bool.not(Nat.is_eq(Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(d, False{}))), hsw)
      +h1 = K.and.r(ExpOk(e), Bool.and(Bool.not(Nat.is_eq(Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(d, False{}))), hsw)
      +hne = K.and.l(Bool.not(Nat.is_eq(Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(d, False{})), h1)
      +hcd = K.and.r(Bool.not(Nat.is_eq(Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(d, False{})), h1)
      +hcs = K.and.l(CodeOk(cs, True{}), CodeOk(d, False{}), hcd)
      +hd = K.and.r(CodeOk(cs, True{}), CodeOk(d, False{}), hcd)
      +l = Nat.add(n, Exp.size(e))
      +na = Nat.add(1n+l, Cases.len(cs))
      +nd = Nat.add(na, Code.size(cs))
      +s_cd = Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)))
      +eq_d : {Nat.add(nd, Code.size(d)) == Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(na, Code.size(cs)), Code.size(d)), Nat.add(na, Nat.add(Code.size(cs), Code.size(d))), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)),
          K.add.assoc(na, Code.size(cs), Code.size(d)),
          Equal.trans(Nat, Nat.add(Nat.add(1n+l, Cases.len(cs)), Nat.add(Code.size(cs), Code.size(d))), 1n+Nat.add(l, s_cd), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)),
            K.add.assoc(1n+l, Cases.len(cs), Nat.add(Code.size(cs), Code.size(d))),
            Equal.trans(Nat, 1n+Nat.add(l, s_cd), Nat.add(l, 1n+s_cd), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)),
              Equal.sym(Nat, Nat.add(l, 1n+s_cd), 1n+Nat.add(l, s_cd), K.add.succ(l, s_cd)), K.add.assoc(n, Exp.size(e), 1n+s_cd))))
      +fhd : {N.fits(32n, Nat.add(nd, Code.size(d))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(nd, Code.size(d)), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)), eq_d) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fnd = N.fits.le(32n, nd, Nat.add(nd, Code.size(d)), K.le.add(nd, Code.size(d)), fhd)
      +fna = N.fits.le(32n, na, nd, K.le.add(na, Code.size(cs)), fnd)
      +fl1 = N.fits.le(32n, 1n+l, na, K.le.add(1n+l, Cases.len(cs)), fna)
      +fl = N.fits.le(32n, l, 1n+l, K.le.succ(l, l, K.le.refl(l)), fl1)
      +fblk = N.fits.le(32n, blk, l, K.lt.weak(blk, l, K.lt.le.lt(blk, n, l, hblk, K.le.add(n, Exp.size(e)))), fl)
      +h120_n = K.le.trans(120n, 121n, n, {==}, h121)
      +h121_l = K.le.trans(121n, n, l, h121, K.le.add(n, Exp.size(e)))
      +h121_na = K.le.trans(121n, l, na, h121_l, K.le.succ(l, Nat.add(l, Cases.len(cs)), K.le.add(l, Cases.len(cs))))
      +h121_nd = K.le.trans(121n, na, nd, h121_na, K.le.add(na, Code.size(cs)))
      +ve = VsTree.exp(e, n, vs)
      +bve = base.vs.exp(e, n, vs, fl, h120_n, bv)
      +bd_blk = Tt.Tail.block(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail))
      +blks_d = Tt.Code.blocks(d, Ks.Ids0(), U.U(nd), m, U.U(j), tail, rest)
      +r_d : List<&2, Sx.Block> = Con{bd_blk, blks_d}
      +r_cs = Tt.Code.blocks(cs, Ks.Ids0(), U.U(na), U.U(l), U.U(l), tail, r_d)
      +op_cs : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), Range(Cases.len(cs), 1n+l), ve}, open}
      +op_0 : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), Nil{}, ve}, open}
      +ends1 = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends, U.U(blk), ve)
      +es1 = Va.Edges.from(U.U(blk), Range(1n+Cases.len(cs), l), es)
      +fr_l : {N.fits(32n, Nat.add(l, 1n+Cases.len(cs))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(l, 1n+Cases.len(cs)), na, K.add.succ(l, Cases.len(cs))) : {N.fits(32n, _) == True{} : Bool}; fna)
      +he1 = edges.to.range(1n+Cases.len(cs), U.U(blk), l, es, fr_l, K.le.lt(120n, l, h121_l), he)
      +el = exp.next.size(e, n)
      +ena : {Tt.Cases.count(cs, U32.inc(U.U(l))) == U.U(na) : U32} = cases.count.len(cs, 1n+l)
      +end_e : {Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(U.U(l)))) == U.U(nd) : U32} =
        Equal.trans(U32, Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(U.U(l)))), Tt.Code.next(cs, U.U(na)), U.U(nd),
          Equal.cong(U32, U32, z => Tt.Code.next(cs, z), Tt.Cases.count(cs, U32.inc(U.U(l))), U.U(na), ena), code.next.size(cs, na))
      +eq_blks : {Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest) == r_cs : List<&2, Sx.Block>} =
        (%Equal.sym(U32, Tt.Exp.next(e, U.U(n)), U.U(l), el) :
          {Tt.Code.blocks(cs, Ks.Ids0(), Tt.Cases.count(cs, U32.inc(_)), _, _, tail,
             Con{Tt.Tail.block(_, Tt.Code.body(d, Ks.Ids0(), Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(_))), tail)),
                 Tt.Code.blocks(d, Ks.Ids0(), Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(_))), m, U.U(j), tail, rest)}) == r_cs : List<&2, Sx.Block>};
         %Equal.sym(U32, Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(U.U(l)))), U.U(nd), end_e) :
          {Tt.Code.blocks(cs, Ks.Ids0(), Tt.Cases.count(cs, U32.inc(U.U(l))), U.U(l), U.U(l), tail,
             Con{Tt.Tail.block(U.U(l), Tt.Code.body(d, Ks.Ids0(), _, tail)), Tt.Code.blocks(d, Ks.Ids0(), _, m, U.U(j), tail, rest)}) == r_cs : List<&2, Sx.Block>};
         %Equal.sym(U32, Tt.Cases.count(cs, U32.inc(U.U(l))), U.U(na), ena) :
          {Tt.Code.blocks(cs, Ks.Ids0(), _, U.U(l), U.U(l), tail, r_d) == r_cs : List<&2, Sx.Block>}; {==})
      +eq_step0 : {Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0) ==
                   Va.Walk.go(r_cs, Some{Va.Walk{op_cs, None{}, ve, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>} =
        Equal.trans(Maybe<&2, Va.Walk>,
          Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
          Va.Walk.go(r_cs, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{ve}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.switch{Tt.Exp.id(e, Ks.Ids0(), U.U(n)), U.U(l), Tt.Cases.list(cs, 0, U.U(l))}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
          Va.Walk.go(r_cs, Some{Va.Walk{op_cs, None{}, ve, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()),
          Equal.trans(Maybe<&2, Va.Walk>,
            Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
            Walk.from_body(U.U(blk), Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), Nil{}), Sx.Merge.selection{U.U(l)}, Sx.Term.switch{Tt.Exp.id(e, Ks.Ids0(), U.U(n)), U.U(l), Tt.Cases.list(cs, 0, U.U(l))}}, r_cs, open, vs, ends, es, f0),
            Va.Walk.go(r_cs, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{ve}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.switch{Tt.Exp.id(e, Ks.Ids0(), U.U(n)), U.U(l), Tt.Cases.list(cs, 0, U.U(l))}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
            Equal.trans(Maybe<&2, Va.Walk>,
              Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
              Walk.from_body(U.U(blk), Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), Nil{}), Sx.Merge.selection{U.U(l)}, Sx.Term.switch{Tt.Exp.id(e, Ks.Ids0(), U.U(n)), U.U(l), Tt.Cases.list(cs, 0, U.U(l))}},
                Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
              Walk.from_body(U.U(blk), Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), Nil{}), Sx.Merge.selection{U.U(l)}, Sx.Term.switch{Tt.Exp.id(e, Ks.Ids0(), U.U(n)), U.U(l), Tt.Cases.list(cs, 0, U.U(l))}}, r_cs, open, vs, ends, es, f0),
              Equal.cong(U32, Maybe<&2, Va.Walk>, z => Walk.from_body(U.U(blk), Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), Nil{}), Sx.Merge.selection{z}, Sx.Term.switch{Tt.Exp.id(e, Ks.Ids0(), U.U(n)), z, Tt.Cases.list(cs, 0, z)}},
                Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0), Tt.Exp.next(e, U.U(n)), U.U(l), el),
              Equal.cong(List<&2, Sx.Block>, Maybe<&2, Va.Walk>, bs => Walk.from_body(U.U(blk), Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), Nil{}), Sx.Merge.selection{U.U(l)}, Sx.Term.switch{Tt.Exp.id(e, Ks.Ids0(), U.U(n)), U.U(l), Tt.Cases.list(cs, 0, U.U(l))}}, bs, open, vs, ends, es, f0),
                Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), r_cs, eq_blks)),
            Equal.cong(Maybe<&2, Tr.Tree<Sx.Ty>>, Maybe<&2, Va.Walk>,
              mvs => Va.Walk.go(r_cs, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, mvs, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.switch{Tt.Exp.id(e, Ks.Ids0(), U.U(n)), U.U(l), Tt.Cases.list(cs, 0, U.U(l))}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
              Va.Block.types(Tt.Exp.ins(e, Ks.Ids0(), U.U(n), Nil{}), True{}, False{}, vs, Known0(f0), 0), Some{ve},
              block.types.exp(e, n, Nil{}, vs, f0, he_ok, fl, h120_n, bv))),
          walk.switch.head(blk, l, Tt.Exp.id(e, Ks.Ids0(), U.U(n)), cs, open, vs, ve, ends, es, r_cs, f0, hcs, hne, fl, fna, fr_l, fblk,
            K.lt.le.lt(blk, n, l, hblk, K.le.add(n, Exp.size(e))), K.p2.fst({Va.Open.turned(open) == None{} : Maybe<&2, Va.Edge>}, AllLt(Va.Open.loop_exits(open), n), ook),
            vs.exp.id(e, n, vs, he_ok, bv)))
      +rcs_res = walk.code(cs, True{}, na, U.U(l), l, tail, r_d, blk, open, None{}, ve, ve, ends1, es1, f0,
        hcs, h121_na, fnd, open.ok.mono(open, n, na, K.le.trans(n, l, na, K.le.add(n, Exp.size(e)), K.le.succ(l, Nat.add(l, Cases.len(cs)), K.le.add(l, Cases.len(cs)))), ook),
        bve, he1, (K.le.refl(na), (u32.ne.of.gt(l, 120n, fl, {==}, K.le.lt(120n, l, h121_l)), bve)))
      walk.res.bind(r_d, op_0, None{}, f0, Va.Walk.go(r_cs, Some{Va.Walk{op_cs, None{}, ve, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()),
        WalkRes(rest, open, out_next, f0, Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0)),
        rcs_res,
        +vs_cs => +ends_cs => +es_cs => +bv_cs => +he_cs => +eq_cs =>
          +eq_d_in : {Va.Walk.go(r_d, Some{Va.Walk{op_0, None{}, vs_cs, ends_cs, es_cs}}, False{}, Known0(f0), 0, Tt.Ty.void()) ==
                      Walk.from_body(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail), blks_d, open, ve, ends_cs, es_cs, f0) : Maybe<&2, Va.Walk>} =
            walk.step.begin(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail), blks_d, op_0, None{}, vs_cs, ends_cs, es_cs, open, ve, f0,
              (%Equal.sym(Bool, U32.is_eq(U.U(l), U.U(l)), True{}, u32.eq.refl(U.U(l))) :
                {Bool.pick(Maybe<&2, Va.Begun>, _, Some{Va.Begun{open, ve}}, None{}) == Some{Va.Begun{open, ve}} : Maybe<&2, Va.Begun>}; {==}))
          +eq_all : {Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0) ==
                     Walk.from_body(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail), blks_d, open, ve, ends_cs, es_cs, f0) : Maybe<&2, Va.Walk>} =
            Equal.trans(Maybe<&2, Va.Walk>,
              Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
              Va.Walk.go(r_cs, Some{Va.Walk{op_cs, None{}, ve, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()),
              Walk.from_body(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail), blks_d, open, ve, ends_cs, es_cs, f0),
              eq_step0,
              Equal.trans(Maybe<&2, Va.Walk>,
                Va.Walk.go(r_cs, Some{Va.Walk{op_cs, None{}, ve, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()),
                Va.Walk.go(r_d, Some{Va.Walk{op_0, None{}, vs_cs, ends_cs, es_cs}}, False{}, Known0(f0), 0, Tt.Ty.void()),
                Walk.from_body(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail), blks_d, open, ve, ends_cs, es_cs, f0),
                eq_cs, eq_d_in))
          +hl_nd = K.lt.le.lt(l, na, nd, K.le.lt(l, na, K.le.add(1n+l, Cases.len(cs))), K.le.add(na, Code.size(cs)))
          %Equal.sym(Maybe<&2, Va.Walk>,
            Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), tail), Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
            Walk.from_body(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail), blks_d, open, ve, ends_cs, es_cs, f0), eq_all) : WalkRes(rest, open, out_next, f0, _)
          walk.code(d, False{}, nd, m, j, tail, rest, l, open, out_next, ve, vs_sw, ends_cs, es_cs, f0,
            hd, h121_nd, fhd, open.ok.mono(open, n, nd, K.le.trans(n, l, nd, K.le.add(n, Exp.size(e)), K.lt.weak(l, nd, hl_nd)), ook), bve, he_cs, (hl_nd, tv)))
    case Sh.Code.case{+a, +cs} True{} +hca +fh0 Tuple{+hj0, +p_rest}:
      +hm_ne = K.p2.fst({U32.is_eq(m, 120) == False{} : Bool}, BaseVs(vs_sw), p_rest)
      +bv_sw = K.p2.snd({U32.is_eq(m, 120) == False{} : Bool}, BaseVs(vs_sw), p_rest)
      +ha = K.and.l(CodeOk(a, False{}), CodeOk(cs, True{}), hca)
      +hcs = K.and.r(CodeOk(a, False{}), CodeOk(cs, True{}), hca)
      +na = Nat.add(n, Code.size(a))
      +fh_cs : {N.fits(32n, Nat.add(na, Code.size(cs))) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(na, Code.size(cs)), Nat.add(n, Nat.add(Code.size(a), Code.size(cs))), K.add.assoc(n, Code.size(a), Code.size(cs))) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fna = N.fits.le(32n, na, Nat.add(na, Code.size(cs)), K.le.add(na, Code.size(cs)), fh_cs)
      +fn = N.fits.le(32n, n, na, K.le.add(n, Code.size(a)), fna)
      +hj1 : {Nat.is_le(Nat.add(2n+j, Cases.len(cs)), n) == True{} : Bool} = (%K.add.succ(1n+j, Cases.len(cs)) : {Nat.is_le(_, n) == True{} : Bool}; hj0)
      +hj1_lt : {Nat.is_lt(1n+j, n) == True{} : Bool} = K.le.lt(1n+j, n, K.le.trans(2n+j, Nat.add(2n+j, Cases.len(cs)), n, K.le.add(2n+j, Cases.len(cs)), hj1))
      +fj_end = N.fits.le(32n, Nat.add(2n+j, Cases.len(cs)), n, hj1, fn)
      +op_in : List<&2, Va.Open> = Con{Va.Open.choice{m, Con{U.U(1n+j), Range(Cases.len(cs), 2n+j)}, vs_sw}, open}
      +op_a : List<&2, Va.Open> = Con{Va.Open.choice{m, Range(Cases.len(cs), 2n+j), vs_sw}, open}
      +op_0 : List<&2, Va.Open> = Con{Va.Open.choice{m, Nil{}, vs_sw}, open}
      +r_cs = Tt.Code.blocks(cs, Ks.Ids0(), U.U(na), m, U.U(1n+j), tail, rest)
      +blks_a = Tt.Code.blocks(a, Ks.Ids0(), U.U(n), m, U.U(j), Tt.Tail.goto(m), r_cs)
      +eq_blks : {Tt.Code.blocks(Sh.Code.case{a, cs}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest) ==
                  Con{Tt.Tail.block(U.U(1n+j), Tt.Code.body(a, Ks.Ids0(), U.U(n), Tt.Tail.goto(m))), blks_a} : List<&2, Sx.Block>} =
        Equal.cong(U32, List<&2, Sx.Block>, z => Con{Tt.Tail.block(U.U(1n+j), Tt.Code.body(a, Ks.Ids0(), U.U(n), Tt.Tail.goto(m))),
          Tt.Code.blocks(a, Ks.Ids0(), U.U(n), m, U.U(j), Tt.Tail.goto(m), Tt.Code.blocks(cs, Ks.Ids0(), z, m, U.U(1n+j), tail, rest))},
          Tt.Code.next(a, U.U(n)), U.U(na), code.next.size(a, n))
      +eq_beg : {Va.Walk.begin(Va.Walk{op_in, None{}, vs, ends, es}, U.U(1n+j)) == Some{Va.Begun{op_a, vs_sw}} : Maybe<&2, Va.Begun>} =
        (%Equal.sym(Bool, U32.is_eq(U.U(1n+j), U.U(1n+j)), True{}, u32.eq.refl(U.U(1n+j))) :
          {Bool.pick(Maybe<&2, Va.Begun>, Bool.or(_, Va.Numbers.has(Range(Cases.len(cs), 2n+j), U.U(1n+j))),
             Some{Va.Begun{Con{Va.Open.choice{m, Va.Numbers.con(_, U.U(1n+j), Va.Numbers.less(Range(Cases.len(cs), 2n+j), U.U(1n+j))), vs_sw}, open}, vs_sw}},
             Bool.pick(Maybe<&2, Va.Begun>, False{}, Some{Va.Begun{open, vs_sw}}, None{})) == Some{Va.Begun{op_a, vs_sw}} : Maybe<&2, Va.Begun>};
         %Equal.sym(List<&2, U32>, Va.Numbers.less(Range(Cases.len(cs), 2n+j), U.U(1n+j)), Range(Cases.len(cs), 2n+j),
            numbers.less.range(Cases.len(cs), 2n+j, 1n+j, Rw.nat.lt.succ(1n+j), fj_end)) :
          {Some{Va.Begun{Con{Va.Open.choice{m, _, vs_sw}, open}, vs_sw}} == Some{Va.Begun{op_a, vs_sw}} : Maybe<&2, Va.Begun>}; {==})
      +eq_a_in : {Va.Walk.go(Tt.Code.blocks(Sh.Code.case{a, cs}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), Some{Va.Walk{op_in, None{}, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void()) ==
                  Walk.from_body(U.U(1n+j), Tt.Code.body(a, Ks.Ids0(), U.U(n), Tt.Tail.goto(m)), blks_a, op_a, vs_sw, ends, es, f0) : Maybe<&2, Va.Walk>} =
        Equal.trans(Maybe<&2, Va.Walk>,
          Va.Walk.go(Tt.Code.blocks(Sh.Code.case{a, cs}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), Some{Va.Walk{op_in, None{}, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void()),
          Va.Walk.go(Con{Tt.Tail.block(U.U(1n+j), Tt.Code.body(a, Ks.Ids0(), U.U(n), Tt.Tail.goto(m))), blks_a}, Some{Va.Walk{op_in, None{}, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void()),
          Walk.from_body(U.U(1n+j), Tt.Code.body(a, Ks.Ids0(), U.U(n), Tt.Tail.goto(m)), blks_a, op_a, vs_sw, ends, es, f0),
          Equal.cong(List<&2, Sx.Block>, Maybe<&2, Va.Walk>, bs => Va.Walk.go(bs, Some{Va.Walk{op_in, None{}, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void()),
            Tt.Code.blocks(Sh.Code.case{a, cs}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), Con{Tt.Tail.block(U.U(1n+j), Tt.Code.body(a, Ks.Ids0(), U.U(n), Tt.Tail.goto(m))), blks_a}, eq_blks),
          walk.step.begin(U.U(1n+j), Tt.Code.body(a, Ks.Ids0(), U.U(n), Tt.Tail.goto(m)), blks_a, op_in, None{}, vs, ends, es, op_a, vs_sw, f0, eq_beg))
      +tv_a : TailValid(Tt.Tail.goto(m), op_a, None{}) =
        (hm_ne,
         (%Equal.sym(List<&2, U32>, Va.Numbers.without(Con{m, Va.Open.loop_exits(open)}, [m]), Nil{}, numbers.without.hd(m, Va.Open.loop_exits(open))) :
           {Bool.pick(Maybe<&2, Va.Ended>, Bool.and(Va.Numbers.is_one_at_most(_), True{}), Some{Va.Ended{op_a, List.head(&2, U32, _)}}, None{}) == Some{Va.Ended{op_a, None{}}} : Maybe<&2, Va.Ended>}; {==}))
      +ra_res = walk.code(a, False{}, n, m, j, Tt.Tail.goto(m), r_cs, 1n+j, op_a, None{}, vs_sw, vs_sw, ends, es, f0,
        ha, h121, fna, ({==}, K.p2.snd({Va.Open.turned(open) == None{} : Maybe<&2, Va.Edge>}, AllLt(Va.Open.loop_exits(open), n), ook)),
        bv_sw, he, (hj1_lt, tv_a))
      walk.res.bind(r_cs, op_a, None{}, f0, Walk.from_body(U.U(1n+j), Tt.Code.body(a, Ks.Ids0(), U.U(n), Tt.Tail.goto(m)), blks_a, op_a, vs_sw, ends, es, f0),
        WalkRes(rest, op_0, None{}, f0, Va.Walk.go(Tt.Code.blocks(Sh.Code.case{a, cs}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), Some{Va.Walk{op_in, None{}, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void())),
        ra_res,
        +vs_a => +ends_a => +es_a => +bv_a => +he_a => +eq_a =>
          %Equal.sym(Maybe<&2, Va.Walk>,
            Va.Walk.go(Tt.Code.blocks(Sh.Code.case{a, cs}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), Some{Va.Walk{op_in, None{}, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void()),
            Va.Walk.go(r_cs, Some{Va.Walk{op_a, None{}, vs_a, ends_a, es_a}}, False{}, Known0(f0), 0, Tt.Ty.void()),
            Equal.trans(Maybe<&2, Va.Walk>,
              Va.Walk.go(Tt.Code.blocks(Sh.Code.case{a, cs}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), Some{Va.Walk{op_in, None{}, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void()),
              Walk.from_body(U.U(1n+j), Tt.Code.body(a, Ks.Ids0(), U.U(n), Tt.Tail.goto(m)), blks_a, op_a, vs_sw, ends, es, f0),
              Va.Walk.go(r_cs, Some{Va.Walk{op_a, None{}, vs_a, ends_a, es_a}}, False{}, Known0(f0), 0, Tt.Ty.void()), eq_a_in, eq_a)) :
            WalkRes(rest, op_0, None{}, f0, _)
          walk.code(cs, True{}, na, m, 1n+j, tail, rest, blk, open, None{}, vs_a, vs_sw, ends_a, es_a, f0,
            hcs, K.le.trans(121n, n, na, h121, K.le.add(n, Code.size(a))), fh_cs, open.ok.mono(open, n, na, K.le.add(n, Code.size(a)), ook),
            bv_a, he_a, (K.le.trans(Nat.add(2n+j, Cases.len(cs)), n, na, hj1, K.le.add(n, Code.size(a))), (hm_ne, bv_sw))))
    case Sh.Code.set{v, e, d} True{} h _ _:
      K.ff(WalkGoal(True{}, Sh.Code.set{v, e, d}, n, m, j, tail, rest, blk, open, out_next, vs, vs_sw, ends, es, f0), h)
    case Sh.Code.put{b, i, e, d} True{} h _ _:
      K.ff(WalkGoal(True{}, Sh.Code.put{b, i, e, d}, n, m, j, tail, rest, blk, open, out_next, vs, vs_sw, ends, es, f0), h)
    case Sh.Code.if{t, a, b, d} True{} h _ _:
      K.ff(WalkGoal(True{}, Sh.Code.if{t, a, b, d}, n, m, j, tail, rest, blk, open, out_next, vs, vs_sw, ends, es, f0), h)
    case Sh.Code.switch{e, cs, d} True{} h _ _:
      K.ff(WalkGoal(True{}, Sh.Code.switch{e, cs, d}, n, m, j, tail, rest, blk, open, out_next, vs, vs_sw, ends, es, f0), h)
    case Sh.Code.case{a, cs} False{} h _ _:
      K.ff(WalkGoal(False{}, Sh.Code.case{a, cs}, n, m, j, tail, rest, blk, open, out_next, vs, vs_sw, ends, es, f0), h)

def block.label.tail(l: U32, body: Tt.Tail) -> {Va.Block.label(Tt.Tail.block(l, body)) == l : U32}:
  match body:
    case Tt.Tail{_, _, _}:
      {==}

def blocks.have_phis.tail(b: U32, body: Tt.Tail, +rest: List<&2, Sx.Block>, +es: List<&2, Va.Edge>, +ends: Tr.Tree<Tr.Tree<Sx.Ty>>) ->
  {Va.Blocks.have_phis(Con{Tt.Tail.block(b, body), rest}, es, ends) == Va.Blocks.have_phis(rest, es, ends) : Bool}:
  match body:
    case Tt.Tail{_, _, _}:
      {==}

def blocks.have_phis.code(c: Sh.Code, +ids: Sh.Ids, +n: U32, +m: U32, +j: U32, +tail: Tt.Tail, +rest: List<&2, Sx.Block>,
  +es: List<&2, Va.Edge>, +ends: Tr.Tree<Tr.Tree<Sx.Ty>>) ->
  {Va.Blocks.have_phis(Tt.Code.blocks(c, ids, n, m, j, tail, rest), es, ends) == Va.Blocks.have_phis(rest, es, ends) : Bool}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{_, e, d}:
      blocks.have_phis.code(d, ids, Tt.Exp.next(e, n), m, j, tail, rest, es, ends)
    case Sh.Code.put{_, i, e, d}:
      blocks.have_phis.code(d, ids, U32.inc(Tt.Exp.next(e, Tt.Exp.next(i, n))), m, j, tail, rest, es, ends)
    case Sh.Code.if{+e, +a, +b, +d}:
      +l = Tt.Exp.next(e, n)
      +na = U32.add(l, 4)
      +nb = Tt.Code.next(a, na)
      +nd = Tt.Code.next(b, nb)
      +bd = Tt.Code.body(d, ids, nd, tail)
      +kd = Tt.Code.blocks(d, ids, nd, m, j, tail, rest)
      +rd : List<&2, Sx.Block> = Con{Tt.Tail.block(l, bd), kd}
      +bb = Tt.Code.body(b, ids, nb, Tt.Tail.goto(l))
      +kb = Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), rd)
      +rb : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(l, 2), bb), kb}
      +ba = Tt.Code.body(a, ids, na, Tt.Tail.goto(l))
      +ka = Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), rb)
      Equal.trans(Bool, Va.Blocks.have_phis(Con{Tt.Tail.block(U32.add(l, 1), ba), ka}, es, ends), Va.Blocks.have_phis(ka, es, ends), Va.Blocks.have_phis(rest, es, ends),
        blocks.have_phis.tail(U32.add(l, 1), ba, ka, es, ends),
        Equal.trans(Bool, Va.Blocks.have_phis(ka, es, ends), Va.Blocks.have_phis(rb, es, ends), Va.Blocks.have_phis(rest, es, ends),
          blocks.have_phis.code(a, ids, na, m, j, Tt.Tail.goto(l), rb, es, ends),
          Equal.trans(Bool, Va.Blocks.have_phis(rb, es, ends), Va.Blocks.have_phis(kb, es, ends), Va.Blocks.have_phis(rest, es, ends),
            blocks.have_phis.tail(U32.add(l, 2), bb, kb, es, ends),
            Equal.trans(Bool, Va.Blocks.have_phis(kb, es, ends), Va.Blocks.have_phis(rd, es, ends), Va.Blocks.have_phis(rest, es, ends),
              blocks.have_phis.code(b, ids, nb, m, j, Tt.Tail.goto(l), rd, es, ends),
              Equal.trans(Bool, Va.Blocks.have_phis(rd, es, ends), Va.Blocks.have_phis(kd, es, ends), Va.Blocks.have_phis(rest, es, ends),
                blocks.have_phis.tail(l, bd, kd, es, ends),
                blocks.have_phis.code(d, ids, nd, m, j, tail, rest, es, ends))))))
    case Sh.Code.switch{+e, +cs, +d}:
      +l = Tt.Exp.next(e, n)
      +na = Tt.Cases.count(cs, U32.inc(l))
      +nd = Tt.Code.next(cs, na)
      +bd = Tt.Code.body(d, ids, nd, tail)
      +kd = Tt.Code.blocks(d, ids, nd, m, j, tail, rest)
      +rd : List<&2, Sx.Block> = Con{Tt.Tail.block(l, bd), kd}
      Equal.trans(Bool, Va.Blocks.have_phis(Tt.Code.blocks(cs, ids, na, l, l, tail, rd), es, ends), Va.Blocks.have_phis(rd, es, ends), Va.Blocks.have_phis(rest, es, ends),
        blocks.have_phis.code(cs, ids, na, l, l, tail, rd, es, ends),
        Equal.trans(Bool, Va.Blocks.have_phis(rd, es, ends), Va.Blocks.have_phis(kd, es, ends), Va.Blocks.have_phis(rest, es, ends),
          blocks.have_phis.tail(l, bd, kd, es, ends),
          blocks.have_phis.code(d, ids, nd, m, j, tail, rest, es, ends)))
    case Sh.Code.case{+a, +cs}:
      +rcs = Tt.Code.blocks(cs, ids, Tt.Code.next(a, n), m, U32.inc(j), tail, rest)
      +ba = Tt.Code.body(a, ids, n, Tt.Tail.goto(m))
      +ka = Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), rcs)
      Equal.trans(Bool, Va.Blocks.have_phis(Con{Tt.Tail.block(U32.inc(j), ba), ka}, es, ends), Va.Blocks.have_phis(ka, es, ends), Va.Blocks.have_phis(rest, es, ends),
        blocks.have_phis.tail(U32.inc(j), ba, ka, es, ends),
        Equal.trans(Bool, Va.Blocks.have_phis(ka, es, ends), Va.Blocks.have_phis(rcs, es, ends), Va.Blocks.have_phis(rest, es, ends),
          blocks.have_phis.code(a, ids, n, m, j, Tt.Tail.goto(m), rcs, es, ends),
          blocks.have_phis.code(cs, ids, Tt.Code.next(a, n), m, U32.inc(j), tail, rest, es, ends)))

def blocks.have_phis.shader(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +es: List<&2, Va.Edge>, +ends: Tr.Tree<Tr.Tree<Sx.Ty>>) ->
  {Va.Blocks.have_phis(Tt.Shader.blocks(Sh.Shader{Ma.Vars.count(), a, t, b, c}, Ks.Ids0(), 120), es, ends) == True{} : Bool}:
  +h = Tt.Code.next(a, 121)
  +nb = U32.inc(Tt.Exp.next(t, U32.add(h, 4)))
  +nc = Tt.Code.next(b, nb)
  +bc = Tt.Code.body(c, Ks.Ids0(), nc, Tt.Tail.leave())
  +kc = Tt.Code.blocks(c, Ks.Ids0(), nc, 0, 0, Tt.Tail.leave(), Nil{})
  +rc : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h, 2), Tt.Tail.goto(h)), Con{Tt.Tail.block(U32.add(h, 3), bc), kc}}
  +bb = Tt.Code.body(b, Ks.Ids0(), nb, Tt.Tail.goto(U32.add(h, 2)))
  +kb = Tt.Code.blocks(b, Ks.Ids0(), nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), rc)
  +rb : List<&2, Sx.Block> = Con{Tt.Loop.head(t, Ks.Ids0(), h), Con{Tt.Tail.block(U32.add(h, 1), bb), kb}}
  +ba = Tt.Tail.start(Ma.Vars.count(), Ks.Ids0(), Tt.Code.body(a, Ks.Ids0(), 121, Tt.Tail.goto(h)))
  +ka = Tt.Code.blocks(a, Ks.Ids0(), 121, 0, 0, Tt.Tail.goto(h), rb)
  Equal.trans(Bool, Va.Blocks.have_phis(Con{Tt.Tail.block(120, ba), ka}, es, ends), Va.Blocks.have_phis(ka, es, ends), True{},
    blocks.have_phis.tail(120, ba, ka, es, ends),
    Equal.trans(Bool, Va.Blocks.have_phis(ka, es, ends), Va.Blocks.have_phis(rb, es, ends), True{},
      blocks.have_phis.code(a, Ks.Ids0(), 121, 0, 0, Tt.Tail.goto(h), rb, es, ends),
      Equal.trans(Bool, Va.Blocks.have_phis(Con{Tt.Tail.block(U32.add(h, 1), bb), kb}, es, ends), Va.Blocks.have_phis(kb, es, ends), True{},
        blocks.have_phis.tail(U32.add(h, 1), bb, kb, es, ends),
        Equal.trans(Bool, Va.Blocks.have_phis(kb, es, ends), Va.Blocks.have_phis(rc, es, ends), True{},
          blocks.have_phis.code(b, Ks.Ids0(), nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), rc, es, ends),
          Equal.trans(Bool, Va.Blocks.have_phis(Con{Tt.Tail.block(U32.add(h, 3), bc), kc}, es, ends), Va.Blocks.have_phis(kc, es, ends), True{},
            blocks.have_phis.tail(U32.add(h, 3), bc, kc, es, ends),
            blocks.have_phis.code(c, Ks.Ids0(), nc, 0, 0, Tt.Tail.leave(), Nil{}, es, ends))))))

def walk.block0.start(body_a: Tt.Tail, +blks: List<&2, Sx.Block>, +vs0: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +bv1: BaseVs(VsTree.vars(28n, 92n, vs0))) ->
  {Va.Walk.go(Con{Tt.Tail.block(120, Tt.Tail.start(Ma.Vars.count(), Ks.Ids0(), body_a)), blks},
     Some{Va.Walk{Nil{}, Some{120}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Known0(f0), 0, Tt.Ty.void()) ==
   Walk.from_body(120, body_a, blks, Nil{}, VsTree.vars(28n, 92n, vs0), Tr.Tree.none{}, Nil{}, f0) : Maybe<&2, Va.Walk>}:
  match body_a:
    case Tt.Tail{+code, +mg, +tm}:
      +vs1 = VsTree.vars(28n, 92n, vs0)
      +hclear1 : {Va.Block.types(Tt.Vars.clear(28n, 92, 18, code), True{}, True{}, vs1, Known0(f0), 0) ==
                  Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>} =
        Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>,
          Va.Block.types(Con{Sx.Ins.store{92, 18, False{}}, Tt.Vars.clear(27n, 93, 18, code)}, True{}, True{}, vs1, Known0(f0), 0),
          Va.Block.types(Tt.Vars.clear(27n, 93, 18, code), True{}, False{}, vs1, Known0(f0), 0),
          Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0),
          block.types.store.var(92, 18, True{}, Tt.Vars.clear(27n, 93, 18, code), vs1, f0, base.vs.var.nat(vs1, 92n, {==}, {==}, bv1), base.vs.zero(vs1, bv1)),
          block.types.clear.false(27n, 93n, code, vs1, f0, {==}, {==}, bv1))
      +hbt : {Va.Block.types(Tt.Vars.make(28n, 92, Tt.Vars.clear(28n, 92, 18, code)), True{}, True{}, vs0, Known0(f0), 0) ==
              Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>} =
        Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>,
          Va.Block.types(Tt.Vars.make(28n, 92, Tt.Vars.clear(28n, 92, 18, code)), True{}, True{}, vs0, Known0(f0), 0),
          Va.Block.types(Tt.Vars.clear(28n, 92, 18, code), True{}, True{}, vs1, Known0(f0), 0),
          Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0),
          (%u32.c92() : {Va.Block.types(Tt.Vars.make(28n, _, Tt.Vars.clear(28n, 92, 18, code)), True{}, True{}, vs0, Known0(f0), 0) == Va.Block.types(Tt.Vars.clear(28n, 92, 18, code), True{}, True{}, vs1, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>};
           block.types.vars(28n, 92n, Tt.Vars.clear(28n, 92, 18, code), vs0, f0)),
          hclear1)
      Equal.trans(Maybe<&2, Va.Walk>,
        Va.Walk.go(blks, Va.Walk.end(Va.Walk{Nil{}, Some{120}, vs0, Tr.Tree.none{}, Nil{}}, Nil{},
          Va.Block.types(Tt.Vars.make(28n, 92, Tt.Vars.clear(28n, 92, 18, code)), True{}, True{}, vs0, Known0(f0), 0), 120, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Va.Walk.go(blks, Va.Walk.end(Va.Walk{Nil{}, Some{120}, vs0, Tr.Tree.none{}, Nil{}}, Nil{},
          Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0), 120, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Va.Walk.go(blks, Va.Walk.end(Va.Walk{Nil{}, None{}, vs1, Tr.Tree.none{}, Nil{}}, Nil{},
          Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0), 120, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Equal.cong(Maybe<&2, Tr.Tree<Sx.Ty>>, Maybe<&2, Va.Walk>,
          mvs => Va.Walk.go(blks, Va.Walk.end(Va.Walk{Nil{}, Some{120}, vs0, Tr.Tree.none{}, Nil{}}, Nil{}, mvs, 120, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
          Va.Block.types(Tt.Vars.make(28n, 92, Tt.Vars.clear(28n, 92, 18, code)), True{}, True{}, vs0, Known0(f0), 0),
          Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0), hbt),
        walk.end.walk_irrel(blks, Nil{}, Some{120}, vs0, Nil{}, vs1, Tr.Tree.none{}, Nil{}, Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0), 120, mg, tm, f0))

def walk.loop.head.step(+h: Nat, +t: Sh.Exp, +vs_a: Tr.Tree<Sx.Ty>, +ends_a: Tr.Tree<Tr.Tree<Sx.Ty>>, +es_a: List<&2, Va.Edge>,
  +body_b: Tt.Tail, +blks_b: List<&2, Sx.Block>, +f0: Sx.Fun,
  +ht: {ExpOk(t) == True{} : Bool}, +h121: {Nat.is_le(121n, h) == True{} : Bool},
  +fh0: {N.fits(32n, h) == True{} : Bool}, +fh1: {N.fits(32n, 1n+h) == True{} : Bool}, +fh2: {N.fits(32n, 2n+h) == True{} : Bool}, +fh3: {N.fits(32n, 3n+h) == True{} : Bool},
  +fy: {N.fits(32n, Nat.add(4n+h, Exp.size(t))) == True{} : Bool}, +bv_a: BaseVs(vs_a)) ->
  {Va.Walk.go(Con{Tt.Loop.head(t, Ks.Ids0(), U.U(h)), Con{Tt.Tail.block(U.U(1n+h), body_b), blks_b}},
     Some{Va.Walk{Nil{}, Some{U.U(h)}, vs_a, ends_a, es_a}}, False{}, Known0(f0), 0, Tt.Ty.void()) ==
   Walk.from_body(U.U(1n+h), body_b, blks_b,
     [Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Nil{}, Tr.Tree.set(Sx.Ty, VsTree.exp(t, 4n+h, vs_a), U.U(Nat.add(4n+h, Exp.size(t))), Tt.Ty.bool()), False{}}],
     Tr.Tree.set(Sx.Ty, VsTree.exp(t, 4n+h, vs_a), U.U(Nat.add(4n+h, Exp.size(t))), Tt.Ty.bool()),
     Tr.Tree.set(Tr.Tree<Sx.Ty>, ends_a, U.U(h), Tr.Tree.set(Sx.Ty, VsTree.exp(t, 4n+h, vs_a), U.U(Nat.add(4n+h, Exp.size(t))), Tt.Ty.bool())),
     Con{Va.Edge{U.U(h), U.U(1n+h)}, Con{Va.Edge{U.U(h), U.U(3n+h)}, es_a}}, f0) : Maybe<&2, Va.Walk>}:
  +nt : Nat = 4n+h
  +y = Nat.add(nt, Exp.size(t))
  +vt = VsTree.exp(t, nt, vs_a)
  +h120_nt = K.le.trans(120n, h, nt, K.le.trans(120n, 121n, h, {==}, h121), K.le.succ(h, 3n+h, K.le.succ(h, 2n+h, K.le.succ(h, 1n+h, K.le.succ(h, h, K.le.refl(h))))))
  +bvt = base.vs.exp(t, nt, vs_a, fy, h120_nt, bv_a)
  +vy = Tr.Tree.set(Sx.Ty, vt, U.U(y), Tt.Ty.bool())
  +ends1 = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends_a, U.U(h), vy)
  +es1 : List<&2, Va.Edge> = Con{Va.Edge{U.U(h), U.U(1n+h)}, Con{Va.Edge{U.U(h), U.U(3n+h)}, es_a}}
  +op_in : List<&2, Va.Open> = [Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), [U.U(1n+h)], vy, False{}}]
  +op_b : List<&2, Va.Open> = [Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Nil{}, vy, False{}}]
  +r_b : List<&2, Sx.Block> = Con{Tt.Tail.block(U.U(1n+h), body_b), blks_b}
  +ey : {Tt.Exp.next(t, U32.add(U.U(h), 4)) == U.U(y) : U32} =
    Equal.trans(U32, Tt.Exp.next(t, U32.add(U.U(h), 4)), Tt.Exp.next(t, U.U(nt)), U.U(y),
      Equal.cong(U32, U32, z => Tt.Exp.next(t, z), U32.add(U.U(h), 4), U.U(nt), u32.add4(h)), exp.next.size(t, nt))
  +eq_lh : {Tt.Loop.head(t, Ks.Ids0(), U.U(h)) ==
            Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]),
              Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}} : Sx.Block} =
    (%Equal.sym(U32, Tt.Exp.next(t, U32.add(U.U(h), 4)), U.U(y), ey) :
      {Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Ks.Ids0(), U32.add(U.U(h), 4), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U32.add(U.U(h), 4)), Ks.Ids0(), _)]),
        Sx.Merge.loop{U32.add(U.U(h), 3), U32.add(U.U(h), 2)}, Sx.Term.cond{_, U32.add(U.U(h), 1), U32.add(U.U(h), 3)}} ==
       Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]),
        Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}} : Sx.Block};
     %Equal.sym(U32, U32.add(U.U(h), 4), U.U(nt), u32.add4(h)) :
      {Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Ks.Ids0(), _, [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), _), Ks.Ids0(), U.U(y))]),
        Sx.Merge.loop{U32.add(U.U(h), 3), U32.add(U.U(h), 2)}, Sx.Term.cond{U.U(y), U32.add(U.U(h), 1), U32.add(U.U(h), 3)}} ==
       Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]),
        Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}} : Sx.Block};
     %Equal.sym(U32, U32.add(U.U(h), 3), U.U(3n+h), u32.add3(h)) :
      {Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]),
        Sx.Merge.loop{_, U32.add(U.U(h), 2)}, Sx.Term.cond{U.U(y), U32.add(U.U(h), 1), _}} ==
       Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]),
        Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}} : Sx.Block};
     %Equal.sym(U32, U32.add(U.U(h), 2), U.U(2n+h), u32.add2(h)) :
      {Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]),
        Sx.Merge.loop{U.U(3n+h), _}, Sx.Term.cond{U.U(y), U32.add(U.U(h), 1), U.U(3n+h)}} ==
       Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]),
        Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}} : Sx.Block};
     %Equal.sym(U32, U32.add(U.U(h), 1), U.U(1n+h), u32.add1(h)) :
      {Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]),
        Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), _, U.U(3n+h)}} ==
       Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]),
        Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}} : Sx.Block}; {==})
  +hbt : {Va.Block.types(Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]), True{}, False{}, vs_a, Known0(f0), 0) == Some{vy} : Maybe<&2, Tr.Tree<Sx.Ty>>} =
    Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>,
      Va.Block.types(Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]), True{}, False{}, vs_a, Known0(f0), 0),
      Va.Block.types([Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))], True{}, False{}, vt, Known0(f0), 0), Some{vy},
      block.types.exp(t, nt, [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))], vs_a, f0, ht, fy, h120_nt, bv_a),
      block.types.test(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), U.U(y), Nil{}, vt, f0, vs.exp.id(t, nt, vs_a, ht, bv_a), base.vs.zero(vt, bvt)))
  +hne02 = u32.ne.of.lt(h, 2n+h, fh0, fh2, K.lt.succ(h, 1n+h, Rw.nat.lt.succ(h)))
  +hne03 = u32.ne.of.lt(h, 3n+h, fh0, fh3, K.lt.succ(h, 2n+h, K.lt.succ(h, 1n+h, Rw.nat.lt.succ(h))))
  +hne23 = u32.ne.of.lt(2n+h, 3n+h, fh2, fh3, Rw.nat.lt.succ(2n+h))
  +hne13 = u32.ne.of.lt(1n+h, 3n+h, fh1, fh3, K.lt.succ(1n+h, 2n+h, Rw.nat.lt.succ(1n+h)))
  +hne12 = u32.ne.of.lt(1n+h, 2n+h, fh1, fh2, Rw.nat.lt.succ(1n+h))
  +hne31 = u32.ne.of.gt(3n+h, 1n+h, fh3, fh1, K.lt.succ(1n+h, 2n+h, Rw.nat.lt.succ(1n+h)))
  +hw0 : Va.Walk = Va.Walk{Nil{}, Some{U.U(h)}, vs_a, ends_a, es_a}
  +hstep : {Va.Walk.block(hw0, Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]),
              Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}}, False{}, Known0(f0), 0, Tt.Ty.void()) ==
            Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>} =
    (%Equal.sym(Bool, U32.is_eq(U.U(h), U.U(h)), True{}, u32.eq.refl(U.U(h))) :
      {Maybe.bind(&2, Va.Begun, Va.Walk, Bool.pick(Maybe<&2, Va.Begun>, _, Some{Va.Begun{Nil{}, vs_a}}, None{}),
         g => Va.Begun.block(g, hw0, U.U(h), Nil{}, Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]),
           Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}, False{}, Known0(f0), 0, Tt.Ty.void())) ==
       Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]), True{}, False{}, vs_a, Known0(f0), 0), Some{vy}, hbt) :
      {Va.Walk.end(hw0, Nil{}, _, U.U(h), Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}, Tt.Ty.void()) ==
       Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vy, U.U(y)), Some{Tt.Ty.bool()}, T.set(Sx.Ty, U.U(y), Tt.Ty.bool(), vt)) :
      {Bool.pick(Maybe<&2, Va.Walk>, Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, c => Va.Form.is_eq(Va.Ty.form(c), Va.Form{0, 1}), _)),
         Va.Walk.done(Va.Term.end(Nil{}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}, Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, U.U(h), vy), hw0, U.U(h), vy, [U.U(1n+h), U.U(3n+h)]), None{}) ==
       Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, U32.is_eq(U.U(h), U.U(2n+h)), False{}, hne02) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>,
         Bool.and(Bool.and(Bool.and(Bool.and(Nat.is_eq(3n, List.length(&2, U32, Con{U.U(3n+h), Va.Numbers.less(Con{U.U(2n+h), Va.Numbers.con(_, U.U(h), Nil{})}, U.U(3n+h))})), True{}), True{}),
                  Nat.is_eq(2n, List.length(&2, U32, Con{U.U(1n+h), Va.Numbers.con(U32.is_eq(U.U(3n+h), U.U(1n+h)), U.U(3n+h), Nil{})}))),
                  Va.Numbers.is_one_at_most(Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(1n+h), U.U(3n+h)]))),
         Some{Va.Ended{[Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(1n+h), U.U(3n+h)]), vy, False{}}], None{}}}, None{}),
         hw0, U.U(h), vy, [U.U(1n+h), U.U(3n+h)]) == Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, U32.is_eq(U.U(2n+h), U.U(3n+h)), False{}, hne23) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>,
         Bool.and(Bool.and(Bool.and(Bool.and(Nat.is_eq(3n, List.length(&2, U32, Con{U.U(3n+h), Va.Numbers.con(_, U.U(2n+h), Va.Numbers.con(U32.is_eq(U.U(h), U.U(3n+h)), U.U(h), Nil{}))})), True{}), True{}),
                  Nat.is_eq(2n, List.length(&2, U32, Con{U.U(1n+h), Va.Numbers.con(U32.is_eq(U.U(3n+h), U.U(1n+h)), U.U(3n+h), Nil{})}))),
                  Va.Numbers.is_one_at_most(Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(1n+h), U.U(3n+h)]))),
         Some{Va.Ended{[Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(1n+h), U.U(3n+h)]), vy, False{}}], None{}}}, None{}),
         hw0, U.U(h), vy, [U.U(1n+h), U.U(3n+h)]) == Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, U32.is_eq(U.U(h), U.U(3n+h)), False{}, hne03) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>,
         Bool.and(Bool.and(Bool.and(Bool.and(Nat.is_eq(3n, List.length(&2, U32, Con{U.U(3n+h), Con{U.U(2n+h), Va.Numbers.con(_, U.U(h), Nil{})}})), True{}), True{}),
                  Nat.is_eq(2n, List.length(&2, U32, Con{U.U(1n+h), Va.Numbers.con(U32.is_eq(U.U(3n+h), U.U(1n+h)), U.U(3n+h), Nil{})}))),
                  Va.Numbers.is_one_at_most(Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(1n+h), U.U(3n+h)]))),
         Some{Va.Ended{[Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(1n+h), U.U(3n+h)]), vy, False{}}], None{}}}, None{}),
         hw0, U.U(h), vy, [U.U(1n+h), U.U(3n+h)]) == Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, U32.is_eq(U.U(3n+h), U.U(1n+h)), False{}, hne31) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>,
         Bool.and(Nat.is_eq(2n, List.length(&2, U32, Con{U.U(1n+h), Va.Numbers.con(_, U.U(3n+h), Nil{})})),
                  Va.Numbers.is_one_at_most(Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(1n+h), U.U(3n+h)]))),
         Some{Va.Ended{[Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(1n+h), U.U(3n+h)]), vy, False{}}], None{}}}, None{}),
         hw0, U.U(h), vy, [U.U(1n+h), U.U(3n+h)]) == Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, U32.is_eq(U.U(1n+h), U.U(3n+h)), False{}, hne13) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>,
         Va.Numbers.is_one_at_most(Va.Numbers.less(Va.Numbers.con(_, U.U(1n+h), Va.Numbers.con(U32.is_eq(U.U(3n+h), U.U(3n+h)), U.U(3n+h), Nil{})), U.U(2n+h))),
         Some{Va.Ended{[Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Va.Numbers.less(Va.Numbers.con(_, U.U(1n+h), Va.Numbers.con(U32.is_eq(U.U(3n+h), U.U(3n+h)), U.U(3n+h), Nil{})), U.U(2n+h)), vy, False{}}], None{}}}, None{}),
         hw0, U.U(h), vy, [U.U(1n+h), U.U(3n+h)]) == Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, U32.is_eq(U.U(3n+h), U.U(3n+h)), True{}, u32.eq.refl(U.U(3n+h))) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>,
         Va.Numbers.is_one_at_most(Va.Numbers.less(Con{U.U(1n+h), Va.Numbers.con(_, U.U(3n+h), Nil{})}, U.U(2n+h))),
         Some{Va.Ended{[Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Va.Numbers.less(Con{U.U(1n+h), Va.Numbers.con(_, U.U(3n+h), Nil{})}, U.U(2n+h)), vy, False{}}], None{}}}, None{}),
         hw0, U.U(h), vy, [U.U(1n+h), U.U(3n+h)]) == Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, U32.is_eq(U.U(1n+h), U.U(2n+h)), False{}, hne12) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>,
         Va.Numbers.is_one_at_most(Va.Numbers.con(_, U.U(1n+h), Nil{})),
         Some{Va.Ended{[Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Va.Numbers.con(_, U.U(1n+h), Nil{}), vy, False{}}], None{}}}, None{}),
         hw0, U.U(h), vy, [U.U(1n+h), U.U(3n+h)]) == Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>}; {==})
  +hbeg : {Va.Walk.begin(Va.Walk{op_in, None{}, vy, ends1, es1}, U.U(1n+h)) == Some{Va.Begun{op_b, vy}} : Maybe<&2, Va.Begun>} =
    (%Equal.sym(Bool, U32.is_eq(U.U(1n+h), U.U(1n+h)), True{}, u32.eq.refl(U.U(1n+h))) :
      {Bool.pick(Maybe<&2, Va.Begun>, Bool.or(_, False{}), Some{Va.Begun{[Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Va.Numbers.con(_, U.U(1n+h), Nil{}), vy, False{}}], vy}}, None{}) == Some{Va.Begun{op_b, vy}} : Maybe<&2, Va.Begun>}; {==})
  Equal.trans(Maybe<&2, Va.Walk>,
    Va.Walk.go(Con{Tt.Loop.head(t, Ks.Ids0(), U.U(h)), r_b}, Some{hw0}, False{}, Known0(f0), 0, Tt.Ty.void()),
    Va.Walk.go(r_b, Some{Va.Walk{op_in, None{}, vy, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()),
    Walk.from_body(U.U(1n+h), body_b, blks_b, op_b, vy, ends1, es1, f0),
    Equal.trans(Maybe<&2, Va.Walk>,
      Va.Walk.go(Con{Tt.Loop.head(t, Ks.Ids0(), U.U(h)), r_b}, Some{hw0}, False{}, Known0(f0), 0, Tt.Ty.void()),
      Va.Walk.go(Con{Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]),
        Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}}, r_b}, Some{hw0}, False{}, Known0(f0), 0, Tt.Ty.void()),
      Va.Walk.go(r_b, Some{Va.Walk{op_in, None{}, vy, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()),
      Equal.cong(Sx.Block, Maybe<&2, Va.Walk>, blk => Va.Walk.go(Con{blk, r_b}, Some{hw0}, False{}, Known0(f0), 0, Tt.Ty.void()),
        Tt.Loop.head(t, Ks.Ids0(), U.U(h)),
        Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]),
          Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}}, eq_lh),
      Equal.cong(Maybe<&2, Va.Walk>, Maybe<&2, Va.Walk>, mw => Va.Walk.go(r_b, mw, False{}, Known0(f0), 0, Tt.Ty.void()),
        Va.Walk.block(hw0, Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]),
          Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}}, False{}, Known0(f0), 0, Tt.Ty.void()),
        Some{Va.Walk{op_in, None{}, vy, ends1, es1}}, hstep)),
    walk.step.begin(U.U(1n+h), body_b, blks_b, op_in, None{}, vy, ends1, es1, op_b, vy, f0, hbeg))

def walk.loop.cont.step(+h: Nat, +vy: Tr.Tree<Sx.Ty>, +vs_b: Tr.Tree<Sx.Ty>, +ends_b: Tr.Tree<Tr.Tree<Sx.Ty>>, +es_b: List<&2, Va.Edge>,
  +body_c: Tt.Tail, +blks_c: List<&2, Sx.Block>, +f0: Sx.Fun) ->
  {Va.Walk.go(Con{Tt.Tail.block(U.U(2n+h), Tt.Tail.goto(U.U(h))), Con{Tt.Tail.block(U.U(3n+h), body_c), blks_c}},
     Some{Va.Walk{[Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Nil{}, vy, False{}}], None{}, vs_b, ends_b, es_b}}, False{}, Known0(f0), 0, Tt.Ty.void()) ==
   Walk.from_body(U.U(3n+h), body_c, blks_c, Nil{}, vy, Tr.Tree.set(Tr.Tree<Sx.Ty>, ends_b, U.U(2n+h), vy), Con{Va.Edge{U.U(2n+h), U.U(h)}, es_b}, f0) : Maybe<&2, Va.Walk>}:
  +op_b : List<&2, Va.Open> = [Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Nil{}, vy, False{}}]
  +op_t : List<&2, Va.Open> = [Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Nil{}, vy, True{}}]
  +ends1 = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends_b, U.U(2n+h), vy)
  +es1 : List<&2, Va.Edge> = Con{Va.Edge{U.U(2n+h), U.U(h)}, es_b}
  +rc : List<&2, Sx.Block> = Con{Tt.Tail.block(U.U(3n+h), body_c), blks_c}
  +hstep : {Va.Walk.block(Va.Walk{op_b, None{}, vs_b, ends_b, es_b}, Tt.Tail.block(U.U(2n+h), Tt.Tail.goto(U.U(h))), False{}, Known0(f0), 0, Tt.Ty.void()) ==
            Some{Va.Walk{op_t, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>} =
    (%Equal.sym(Bool, U32.is_eq(U.U(2n+h), U.U(2n+h)), True{}, u32.eq.refl(U.U(2n+h))) :
      {Maybe.bind(&2, Va.Begun, Va.Walk, Bool.pick(Maybe<&2, Va.Begun>, _, Some{Va.Begun{op_t, vy}}, None{}),
         g => Va.Begun.block(g, Va.Walk{op_b, None{}, vs_b, ends_b, es_b}, U.U(2n+h), Nil{}, Nil{}, Sx.Merge.none{}, Sx.Term.branch{U.U(h)}, False{}, Known0(f0), 0, Tt.Ty.void())) ==
       Some{Va.Walk{op_t, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, U32.is_eq(U.U(h), U.U(h)), True{}, u32.eq.refl(U.U(h))) :
      {Some{Va.Walk{op_t, Bool.pick(Maybe<&2, U32>, _, None{}, Some{U.U(h)}), vy, ends1, es1}} == Some{Va.Walk{op_t, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>}; {==})
  +hbeg : {Va.Walk.begin(Va.Walk{op_t, None{}, vy, ends1, es1}, U.U(3n+h)) == Some{Va.Begun{Nil{}, vy}} : Maybe<&2, Va.Begun>} =
    (%Equal.sym(Bool, U32.is_eq(U.U(3n+h), U.U(3n+h)), True{}, u32.eq.refl(U.U(3n+h))) :
      {Bool.pick(Maybe<&2, Va.Begun>, _, Some{Va.Begun{Nil{}, vy}}, None{}) == Some{Va.Begun{Nil{}, vy}} : Maybe<&2, Va.Begun>}; {==})
  Equal.trans(Maybe<&2, Va.Walk>,
    Va.Walk.go(Con{Tt.Tail.block(U.U(2n+h), Tt.Tail.goto(U.U(h))), rc}, Some{Va.Walk{op_b, None{}, vs_b, ends_b, es_b}}, False{}, Known0(f0), 0, Tt.Ty.void()),
    Va.Walk.go(rc, Some{Va.Walk{op_t, None{}, vy, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()),
    Walk.from_body(U.U(3n+h), body_c, blks_c, Nil{}, vy, ends1, es1, f0),
    Equal.cong(Maybe<&2, Va.Walk>, Maybe<&2, Va.Walk>, mw => Va.Walk.go(rc, mw, False{}, Known0(f0), 0, Tt.Ty.void()),
      Va.Walk.block(Va.Walk{op_b, None{}, vs_b, ends_b, es_b}, Tt.Tail.block(U.U(2n+h), Tt.Tail.goto(U.U(h))), False{}, Known0(f0), 0, Tt.Ty.void()),
      Some{Va.Walk{op_t, None{}, vy, ends1, es1}}, hstep),
    walk.step.begin(U.U(3n+h), body_c, blks_c, op_t, None{}, vy, ends1, es1, Nil{}, vy, f0, hbeg))

def walk.shader(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code,
  +ha: {CodeOk(a, False{}) == True{} : Bool}, +ht: {ExpOk(t) == True{} : Bool},
  +hb: {CodeOk(b, False{}) == True{} : Bool}, +hc: {CodeOk(c, False{}) == True{} : Bool},
  +esz: {Shader.size(a, t, b, c) == BoundNat() : Nat}) ->
  {Va.Fun.is_valid(Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(Sh.Shader{Ma.Vars.count(), a, t, b, c}, Ks.Ids0(), 120)},
     Va.Globals.types(Tt.Globals(), Va.Consts.types(Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))),
     Known0(Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(Sh.Shader{Ma.Vars.count(), a, t, b, c}, Ks.Ids0(), 120)}), 0) == True{} : Bool}:
  +fb = bound.fits()
  +s_bc = Nat.add(Code.size(b), Code.size(c))
  +s_tbc = Nat.add(Exp.size(t), s_bc)
  +h = Nat.add(121n, Code.size(a))
  +nt : Nat = 4n+h
  +y = Nat.add(nt, Exp.size(t))
  +nb : Nat = 1n+y
  +nc = Nat.add(nb, Code.size(b))
  +hle_all : {Nat.is_le(Nat.add(121n, Nat.add(Code.size(a), 5n+s_tbc)), BoundNat()) == True{} : Bool} =
    (%Equal.sym(Nat, Shader.size(a, t, b, c), BoundNat(), esz) : {Nat.is_le(_, BoundNat()) == True{} : Bool}; K.le.refl(BoundNat()))
  +eq_end : {Nat.add(nc, Code.size(c)) == Nat.add(121n, Nat.add(Code.size(a), 5n+s_tbc)) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(nb, Code.size(b)), Code.size(c)), Nat.add(h, 5n+s_tbc), Nat.add(121n, Nat.add(Code.size(a), 5n+s_tbc)),
      Equal.trans(Nat, Nat.add(Nat.add(nb, Code.size(b)), Code.size(c)), Nat.add(nb, s_bc), Nat.add(h, 5n+s_tbc),
        K.add.assoc(nb, Code.size(b), Code.size(c)),
        Equal.trans(Nat, 1n+Nat.add(Nat.add(4n+h, Exp.size(t)), s_bc), 5n+Nat.add(h, s_tbc), Nat.add(h, 5n+s_tbc),
          Equal.cong(Nat, Nat, k => 1n+k, Nat.add(Nat.add(4n+h, Exp.size(t)), s_bc), 4n+Nat.add(h, s_tbc), K.add.assoc(4n+h, Exp.size(t), s_bc)),
          Equal.sym(Nat, Nat.add(h, 5n+s_tbc), 5n+Nat.add(h, s_tbc),
            Equal.trans(Nat, Nat.add(h, 5n+s_tbc), 1n+Nat.add(h, 4n+s_tbc), 5n+Nat.add(h, s_tbc), K.add.succ(h, 4n+s_tbc),
              Equal.cong(Nat, Nat, k => 1n+k, Nat.add(h, 4n+s_tbc), 4n+Nat.add(h, s_tbc), nat.add4.l(h, s_tbc)))))),
      K.add.assoc(121n, Code.size(a), 5n+s_tbc))
  +hle_c : {Nat.is_le(Nat.add(nc, Code.size(c)), BoundNat()) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(nc, Code.size(c)), Nat.add(121n, Nat.add(Code.size(a), 5n+s_tbc)), eq_end) : {Nat.is_le(_, BoundNat()) == True{} : Bool}; hle_all)
  +fc = N.fits.le(32n, Nat.add(nc, Code.size(c)), BoundNat(), hle_c, fb)
  +fnc = N.fits.le(32n, nc, Nat.add(nc, Code.size(c)), K.le.add(nc, Code.size(c)), fc)
  +fnb = N.fits.le(32n, nb, nc, K.le.add(nb, Code.size(b)), fnc)
  +fy = N.fits.le(32n, y, nb, K.le.succ(y, y, K.le.refl(y)), fnb)
  +fnt = N.fits.le(32n, nt, y, K.le.add(nt, Exp.size(t)), fy)
  +fh3 = N.fits.le(32n, 3n+h, nt, K.le.succ(3n+h, 3n+h, K.le.refl(3n+h)), fnt)
  +fh2 = N.fits.le(32n, 2n+h, 3n+h, K.le.succ(2n+h, 2n+h, K.le.refl(2n+h)), fh3)
  +fh1 = N.fits.le(32n, 1n+h, 2n+h, K.le.succ(1n+h, 1n+h, K.le.refl(1n+h)), fh2)
  +fh0 = N.fits.le(32n, h, 1n+h, K.le.succ(h, h, K.le.refl(h)), fh1)
  +h121_h = K.le.add(121n, Code.size(a))
  +h121_nt = K.le.trans(121n, h, nt, h121_h, K.le.succ(h, 3n+h, K.le.succ(h, 2n+h, K.le.succ(h, 1n+h, K.le.succ(h, h, K.le.refl(h))))))
  +h121_y = K.le.trans(121n, nt, y, h121_nt, K.le.add(nt, Exp.size(t)))
  +h121_nb = K.le.succ(121n, y, h121_y)
  +h121_nc = K.le.trans(121n, nb, nc, h121_nb, K.le.add(nb, Code.size(b)))
  +all_bs = Tt.Shader.blocks(Sh.Shader{Ma.Vars.count(), a, t, b, c}, Ks.Ids0(), 120)
  +f0 : Sx.Fun = Sx.Fun{13, Tt.Ty.main(), Nil{}, all_bs}
  +vs0 = Va.Globals.types(Tt.Globals(), Va.Consts.types(Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})))
  +vs1 = VsTree.vars(28n, 92n, vs0)
  +bv1 = base.vs.init()
  +body_c = Tt.Code.body(c, Ks.Ids0(), U.U(nc), Tt.Tail.leave())
  +blks_c = Tt.Code.blocks(c, Ks.Ids0(), U.U(nc), 0, 0, Tt.Tail.leave(), Nil{})
  +r_c : List<&2, Sx.Block> = Con{Tt.Tail.block(U.U(3n+h), body_c), blks_c}
  +r_cont : List<&2, Sx.Block> = Con{Tt.Tail.block(U.U(2n+h), Tt.Tail.goto(U.U(h))), r_c}
  +body_b = Tt.Code.body(b, Ks.Ids0(), U.U(nb), Tt.Tail.goto(U.U(2n+h)))
  +blks_b = Tt.Code.blocks(b, Ks.Ids0(), U.U(nb), 0, 0, Tt.Tail.goto(U.U(2n+h)), r_cont)
  +r_b : List<&2, Sx.Block> = Con{Tt.Tail.block(U.U(1n+h), body_b), blks_b}
  +r_lh : List<&2, Sx.Block> = Con{Tt.Loop.head(t, Ks.Ids0(), U.U(h)), r_b}
  +body_a = Tt.Code.body(a, Ks.Ids0(), 121, Tt.Tail.goto(U.U(h)))
  +blks_a = Tt.Code.blocks(a, Ks.Ids0(), 121, 0, 0, Tt.Tail.goto(U.U(h)), r_lh)
  +bs_norm : List<&2, Sx.Block> = Con{Tt.Tail.block(120, Tt.Tail.start(Ma.Vars.count(), Ks.Ids0(), body_a)), blks_a}
  +eh : {Tt.Code.next(a, 121) == U.U(h) : U32} = (%u32.c121() : {Tt.Code.next(a, _) == U.U(h) : U32}; code.next.size(a, 121n))
  +enb : {U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4))) == U.U(nb) : U32} =
    Equal.cong(U32, U32, z => U32.inc(z), Tt.Exp.next(t, U32.add(U.U(h), 4)), U.U(y),
      Equal.trans(U32, Tt.Exp.next(t, U32.add(U.U(h), 4)), Tt.Exp.next(t, U.U(nt)), U.U(y),
        Equal.cong(U32, U32, z => Tt.Exp.next(t, z), U32.add(U.U(h), 4), U.U(nt), u32.add4(h)), exp.next.size(t, nt)))
  +enc : {Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4)))) == U.U(nc) : U32} =
    Equal.trans(U32, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4)))), Tt.Code.next(b, U.U(nb)), U.U(nc),
      Equal.cong(U32, U32, z => Tt.Code.next(b, z), U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4))), U.U(nb), enb), code.next.size(b, nb))
  +eq_bs : {all_bs == bs_norm : List<&2, Sx.Block>} =
    (%Equal.sym(U32, Tt.Code.next(a, 121), U.U(h), eh) :
      {Con{Tt.Tail.block(120, Tt.Tail.start(Ma.Vars.count(), Ks.Ids0(), Tt.Code.body(a, Ks.Ids0(), 121, Tt.Tail.goto(_)))),
         Tt.Code.blocks(a, Ks.Ids0(), 121, 0, 0, Tt.Tail.goto(_),
           Con{Tt.Loop.head(t, Ks.Ids0(), _), Con{Tt.Tail.block(U32.add(_, 1), Tt.Code.body(b, Ks.Ids0(), U32.inc(Tt.Exp.next(t, U32.add(_, 4))), Tt.Tail.goto(U32.add(_, 2)))),
             Tt.Code.blocks(b, Ks.Ids0(), U32.inc(Tt.Exp.next(t, U32.add(_, 4))), 0, 0, Tt.Tail.goto(U32.add(_, 2)),
               Con{Tt.Tail.block(U32.add(_, 2), Tt.Tail.goto(_)), Con{Tt.Tail.block(U32.add(_, 3), Tt.Code.body(c, Ks.Ids0(), Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(_, 4)))), Tt.Tail.leave())),
                 Tt.Code.blocks(c, Ks.Ids0(), Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(_, 4)))), 0, 0, Tt.Tail.leave(), Nil{})}})}})} == bs_norm : List<&2, Sx.Block>};
     %Equal.sym(U32, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4)))), U.U(nc), enc) :
      {Con{Tt.Tail.block(120, Tt.Tail.start(Ma.Vars.count(), Ks.Ids0(), body_a)),
         Tt.Code.blocks(a, Ks.Ids0(), 121, 0, 0, Tt.Tail.goto(U.U(h)),
           Con{Tt.Loop.head(t, Ks.Ids0(), U.U(h)), Con{Tt.Tail.block(U32.add(U.U(h), 1), Tt.Code.body(b, Ks.Ids0(), U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4))), Tt.Tail.goto(U32.add(U.U(h), 2)))),
             Tt.Code.blocks(b, Ks.Ids0(), U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4))), 0, 0, Tt.Tail.goto(U32.add(U.U(h), 2)),
               Con{Tt.Tail.block(U32.add(U.U(h), 2), Tt.Tail.goto(U.U(h))), Con{Tt.Tail.block(U32.add(U.U(h), 3), Tt.Code.body(c, Ks.Ids0(), _, Tt.Tail.leave())),
                 Tt.Code.blocks(c, Ks.Ids0(), _, 0, 0, Tt.Tail.leave(), Nil{})}})}})} == bs_norm : List<&2, Sx.Block>};
     %Equal.sym(U32, U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4))), U.U(nb), enb) :
      {Con{Tt.Tail.block(120, Tt.Tail.start(Ma.Vars.count(), Ks.Ids0(), body_a)),
         Tt.Code.blocks(a, Ks.Ids0(), 121, 0, 0, Tt.Tail.goto(U.U(h)),
           Con{Tt.Loop.head(t, Ks.Ids0(), U.U(h)), Con{Tt.Tail.block(U32.add(U.U(h), 1), Tt.Code.body(b, Ks.Ids0(), _, Tt.Tail.goto(U32.add(U.U(h), 2)))),
             Tt.Code.blocks(b, Ks.Ids0(), _, 0, 0, Tt.Tail.goto(U32.add(U.U(h), 2)),
               Con{Tt.Tail.block(U32.add(U.U(h), 2), Tt.Tail.goto(U.U(h))), Con{Tt.Tail.block(U32.add(U.U(h), 3), body_c), blks_c}})}})} == bs_norm : List<&2, Sx.Block>};
     %Equal.sym(U32, U32.add(U.U(h), 3), U.U(3n+h), u32.add3(h)) :
      {Con{Tt.Tail.block(120, Tt.Tail.start(Ma.Vars.count(), Ks.Ids0(), body_a)),
         Tt.Code.blocks(a, Ks.Ids0(), 121, 0, 0, Tt.Tail.goto(U.U(h)),
           Con{Tt.Loop.head(t, Ks.Ids0(), U.U(h)), Con{Tt.Tail.block(U32.add(U.U(h), 1), Tt.Code.body(b, Ks.Ids0(), U.U(nb), Tt.Tail.goto(U32.add(U.U(h), 2)))),
             Tt.Code.blocks(b, Ks.Ids0(), U.U(nb), 0, 0, Tt.Tail.goto(U32.add(U.U(h), 2)),
               Con{Tt.Tail.block(U32.add(U.U(h), 2), Tt.Tail.goto(U.U(h))), Con{Tt.Tail.block(_, body_c), blks_c}})}})} == bs_norm : List<&2, Sx.Block>};
     %Equal.sym(U32, U32.add(U.U(h), 2), U.U(2n+h), u32.add2(h)) :
      {Con{Tt.Tail.block(120, Tt.Tail.start(Ma.Vars.count(), Ks.Ids0(), body_a)),
         Tt.Code.blocks(a, Ks.Ids0(), 121, 0, 0, Tt.Tail.goto(U.U(h)),
           Con{Tt.Loop.head(t, Ks.Ids0(), U.U(h)), Con{Tt.Tail.block(U32.add(U.U(h), 1), Tt.Code.body(b, Ks.Ids0(), U.U(nb), Tt.Tail.goto(_))),
             Tt.Code.blocks(b, Ks.Ids0(), U.U(nb), 0, 0, Tt.Tail.goto(_), Con{Tt.Tail.block(_, Tt.Tail.goto(U.U(h))), r_c})}})} == bs_norm : List<&2, Sx.Block>};
     %Equal.sym(U32, U32.add(U.U(h), 1), U.U(1n+h), u32.add1(h)) :
      {Con{Tt.Tail.block(120, Tt.Tail.start(Ma.Vars.count(), Ks.Ids0(), body_a)),
         Tt.Code.blocks(a, Ks.Ids0(), 121, 0, 0, Tt.Tail.goto(U.U(h)), Con{Tt.Loop.head(t, Ks.Ids0(), U.U(h)), Con{Tt.Tail.block(_, body_b), blks_b}})} == bs_norm : List<&2, Sx.Block>}; {==})
  +eq_w0 : {Va.Walk.go(all_bs, Some{Va.Walk{Nil{}, Some{120}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Known0(f0), 0, Tt.Ty.void()) ==
            Walk.from_body(120, body_a, blks_a, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0) : Maybe<&2, Va.Walk>} =
    Equal.trans(Maybe<&2, Va.Walk>,
      Va.Walk.go(all_bs, Some{Va.Walk{Nil{}, Some{120}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Known0(f0), 0, Tt.Ty.void()),
      Va.Walk.go(bs_norm, Some{Va.Walk{Nil{}, Some{120}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Known0(f0), 0, Tt.Ty.void()),
      Walk.from_body(120, body_a, blks_a, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0),
      Equal.cong(List<&2, Sx.Block>, Maybe<&2, Va.Walk>, bs => Va.Walk.go(bs, Some{Va.Walk{Nil{}, Some{120}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Known0(f0), 0, Tt.Ty.void()), all_bs, bs_norm, eq_bs),
      walk.block0.start(body_a, blks_a, vs0, f0, bv1))
  +ra_res : WalkRes(r_lh, Nil{}, Some{U.U(h)}, f0, Walk.from_body(120, body_a, blks_a, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0)) =
    (%u32.c120() : WalkRes(r_lh, Nil{}, Some{U.U(h)}, f0, Walk.from_body(_, body_a, blks_a, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0));
     %u32.c121() : WalkRes(r_lh, Nil{}, Some{U.U(h)}, f0, Walk.from_body(U.U(120n), Tt.Code.body(a, Ks.Ids0(), _, Tt.Tail.goto(U.U(h))), Tt.Code.blocks(a, Ks.Ids0(), _, 0, 0, Tt.Tail.goto(U.U(h)), r_lh), Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0));
     walk.code(a, False{}, 121n, 0, 0n, Tt.Tail.goto(U.U(h)), r_lh, 120n, Nil{}, Some{U.U(h)}, vs1, vs1, Tr.Tree.none{}, Nil{}, f0,
       ha, {==}, fh0, ({==}, Unit{}), bv1, {==}, ({==}, (u32.ne.of.gt(h, 120n, fh0, {==}, K.le.lt(120n, h, h121_h)), {==}))))
  walk.res.bind(r_lh, Nil{}, Some{U.U(h)}, f0, Walk.from_body(120, body_a, blks_a, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0),
    {Va.Fun.is_valid(f0, vs0, Known0(f0), 0) == True{} : Bool}, ra_res,
    +vs_a => +ends_a => +es_a => +bv_a => +he_a => +eq_a =>
      +vt = VsTree.exp(t, nt, vs_a)
      +h120_nt = K.le.trans(120n, 121n, nt, {==}, h121_nt)
      +h120_y = K.le.trans(120n, 121n, y, {==}, h121_y)
      +bvt = base.vs.exp(t, nt, vs_a, fy, h120_nt, bv_a)
      +vy = Tr.Tree.set(Sx.Ty, vt, U.U(y), Tt.Ty.bool())
      +bvy = base.vs.set(vt, y, Tt.Ty.bool(), fy, h120_y, bvt)
      +ends_h = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends_a, U.U(h), vy)
      +es_h : List<&2, Va.Edge> = Con{Va.Edge{U.U(h), U.U(1n+h)}, Con{Va.Edge{U.U(h), U.U(3n+h)}, es_a}}
      +he_h = edges.to.add(U.U(h), U.U(1n+h), Con{Va.Edge{U.U(h), U.U(3n+h)}, es_a},
        u32.ne.of.gt(1n+h, 120n, fh1, {==}, K.lt.succ(120n, h, K.le.lt(120n, h, h121_h))),
        edges.to.add(U.U(h), U.U(3n+h), es_a, u32.ne.of.gt(3n+h, 120n, fh3, {==}, K.lt.succ(120n, 2n+h, K.lt.succ(120n, 1n+h, K.lt.succ(120n, h, K.le.lt(120n, h, h121_h))))), he_a))
      +op_b : List<&2, Va.Open> = [Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Nil{}, vy, False{}}]
      +eq_lh = walk.loop.head.step(h, t, vs_a, ends_a, es_a, body_b, blks_b, f0, ht, h121_h, fh0, fh1, fh2, fh3, fy, bv_a)
      +al_b : AllLt([U.U(3n+h), U.U(2n+h)], nb) =
        ((%Equal.sym(Nat, U32.to_nat(U.U(3n+h)), 3n+h, U321.to.from(3n+h, fh3)) : {Nat.is_lt(_, nb) == True{} : Bool};
          K.lt.le.lt(3n+h, nt, nb, Rw.nat.lt.succ(3n+h), K.le.succ(nt, y, K.le.add(nt, Exp.size(t))))),
         ((%Equal.sym(Nat, U32.to_nat(U.U(2n+h)), 2n+h, U321.to.from(2n+h, fh2)) : {Nat.is_lt(_, nb) == True{} : Bool};
           K.lt.le.lt(2n+h, nt, nb, K.lt.succ(2n+h, 3n+h, Rw.nat.lt.succ(2n+h)), K.le.succ(nt, y, K.le.add(nt, Exp.size(t))))), Unit{}))
      +tv_b : TailValid(Tt.Tail.goto(U.U(2n+h)), op_b, None{}) =
        (u32.ne.of.gt(2n+h, 120n, fh2, {==}, K.lt.succ(120n, 1n+h, K.lt.succ(120n, h, K.le.lt(120n, h, h121_h)))),
         (%Equal.sym(List<&2, U32>, Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(2n+h)]), Nil{}, numbers.without.snd(U.U(3n+h), U.U(2n+h))) :
           {Bool.pick(Maybe<&2, Va.Ended>, Bool.and(Va.Numbers.is_one_at_most(_), True{}), Some{Va.Ended{op_b, List.head(&2, U32, _)}}, None{}) == Some{Va.Ended{op_b, None{}}} : Maybe<&2, Va.Ended>}; {==}))
      +rb_res = walk.code(b, False{}, nb, 0, 0n, Tt.Tail.goto(U.U(2n+h)), r_cont, 1n+h, op_b, None{}, vy, vy, ends_h, es_h, f0,
        hb, h121_nb, fnc, ({==}, al_b), bvy, he_h, (K.lt.le.lt(1n+h, nt, nb, K.lt.succ(1n+h, 3n+h, K.lt.succ(1n+h, 2n+h, Rw.nat.lt.succ(1n+h))), K.le.succ(nt, y, K.le.add(nt, Exp.size(t)))), tv_b))
      walk.res.bind(r_cont, op_b, None{}, f0, Walk.from_body(U.U(1n+h), body_b, blks_b, op_b, vy, ends_h, es_h, f0),
        {Va.Fun.is_valid(f0, vs0, Known0(f0), 0) == True{} : Bool}, rb_res,
        +vs_b => +ends_b => +es_b => +bv_b => +he_b => +eq_b =>
          +ends_t = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends_b, U.U(2n+h), vy)
          +es_t : List<&2, Va.Edge> = Con{Va.Edge{U.U(2n+h), U.U(h)}, es_b}
          +he_t = edges.to.add(U.U(2n+h), U.U(h), es_b, u32.ne.of.gt(h, 120n, fh0, {==}, K.le.lt(120n, h, h121_h)), he_b)
          +eq_cont = walk.loop.cont.step(h, vy, vs_b, ends_b, es_b, body_c, blks_c, f0)
          +rc_res = walk.code(c, False{}, nc, 0, 0n, Tt.Tail.leave(), Nil{}, 3n+h, Nil{}, None{}, vy, vy, ends_t, es_t, f0,
            hc, h121_nc, fc, ({==}, Unit{}), bvy, he_t, (K.lt.le.lt(3n+h, nb, nc, K.lt.le.lt(3n+h, nt, nb, Rw.nat.lt.succ(3n+h), K.le.succ(nt, y, K.le.add(nt, Exp.size(t)))), K.le.add(nb, Code.size(b))), {==}))
          walk.res.bind(Nil{}, Nil{}, None{}, f0, Walk.from_body(U.U(3n+h), body_c, blks_c, Nil{}, vy, ends_t, es_t, f0),
            {Va.Fun.is_valid(f0, vs0, Known0(f0), 0) == True{} : Bool}, rc_res,
            +vs_c => +ends_c => +es_c => +bv_c => +he_c => +eq_c =>
              +w_fin : Va.Walk = Va.Walk{Nil{}, None{}, vs_c, ends_c, es_c}
              +eq_walk : {Va.Walk.go(all_bs, Some{Va.Walk{Nil{}, Some{120}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Known0(f0), 0, Tt.Ty.void()) == Some{w_fin} : Maybe<&2, Va.Walk>} =
                Equal.trans(Maybe<&2, Va.Walk>,
                  Va.Walk.go(all_bs, Some{Va.Walk{Nil{}, Some{120}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Known0(f0), 0, Tt.Ty.void()),
                  Va.Walk.go(r_lh, Some{Va.Walk{Nil{}, Some{U.U(h)}, vs_a, ends_a, es_a}}, False{}, Known0(f0), 0, Tt.Ty.void()), Some{w_fin},
                  Equal.trans(Maybe<&2, Va.Walk>,
                    Va.Walk.go(all_bs, Some{Va.Walk{Nil{}, Some{120}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Known0(f0), 0, Tt.Ty.void()),
                    Walk.from_body(120, body_a, blks_a, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0),
                    Va.Walk.go(r_lh, Some{Va.Walk{Nil{}, Some{U.U(h)}, vs_a, ends_a, es_a}}, False{}, Known0(f0), 0, Tt.Ty.void()), eq_w0, eq_a),
                  Equal.trans(Maybe<&2, Va.Walk>,
                    Va.Walk.go(r_lh, Some{Va.Walk{Nil{}, Some{U.U(h)}, vs_a, ends_a, es_a}}, False{}, Known0(f0), 0, Tt.Ty.void()),
                    Va.Walk.go(r_cont, Some{Va.Walk{op_b, None{}, vs_b, ends_b, es_b}}, False{}, Known0(f0), 0, Tt.Ty.void()), Some{w_fin},
                    Equal.trans(Maybe<&2, Va.Walk>,
                      Va.Walk.go(r_lh, Some{Va.Walk{Nil{}, Some{U.U(h)}, vs_a, ends_a, es_a}}, False{}, Known0(f0), 0, Tt.Ty.void()),
                      Walk.from_body(U.U(1n+h), body_b, blks_b, op_b, vy, ends_h, es_h, f0),
                      Va.Walk.go(r_cont, Some{Va.Walk{op_b, None{}, vs_b, ends_b, es_b}}, False{}, Known0(f0), 0, Tt.Ty.void()), eq_lh, eq_b),
                    Equal.trans(Maybe<&2, Va.Walk>,
                      Va.Walk.go(r_cont, Some{Va.Walk{op_b, None{}, vs_b, ends_b, es_b}}, False{}, Known0(f0), 0, Tt.Ty.void()),
                      Walk.from_body(U.U(3n+h), body_c, blks_c, Nil{}, vy, ends_t, es_t, f0), Some{w_fin}, eq_cont, eq_c)))
              %Equal.sym(U32, Va.Block.label(Tt.Tail.block(120, Tt.Tail.start(Ma.Vars.count(), Ks.Ids0(), Tt.Code.body(a, Ks.Ids0(), 121, Tt.Tail.goto(Tt.Code.next(a, 121)))))), 120,
                block.label.tail(120, Tt.Tail.start(Ma.Vars.count(), Ks.Ids0(), Tt.Code.body(a, Ks.Ids0(), 121, Tt.Tail.goto(Tt.Code.next(a, 121)))))) :
                {Va.Maybe.holds(Maybe.map(&2, Va.Walk, Bool, w => Va.Walk.is_whole(w, _, all_bs),
                   Va.Walk.go(all_bs, Some{Va.Walk{Nil{}, Some{_}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Known0(f0), 0, Tt.Ty.void()))) == True{} : Bool}
              %Equal.sym(Maybe<&2, Va.Walk>, Va.Walk.go(all_bs, Some{Va.Walk{Nil{}, Some{120}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Known0(f0), 0, Tt.Ty.void()), Some{w_fin}, eq_walk) :
                {Va.Maybe.holds(Maybe.map(&2, Va.Walk, Bool, w => Va.Walk.is_whole(w, 120, all_bs), _)) == True{} : Bool}
              %Equal.sym(List<&2, U32>, Va.Edges.to(es_c, 120), Nil{}, he_c) :
                {Bool.and(List.is_empty(&2, U32, _), Va.Blocks.have_phis(all_bs, es_c, ends_c)) == True{} : Bool}
              blocks.have_phis.shader(a, t, b, c, es_c, ends_c))))

def whole.has_funs(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +oids: Tr.Tree<Sx.Opc>,
  +ha: {CodeOk(a, False{}) == True{} : Bool}, +ht: {ExpOk(t) == True{} : Bool},
  +hb: {CodeOk(b, False{}) == True{} : Bool}, +hc: {CodeOk(c, False{}) == True{} : Bool},
  +esz: {Shader.size(a, t, b, c) == BoundNat() : Nat}) ->
  {Va.Whole.has_funs(Va.Whole{66816, Rw.Env0(), oids, 13}, 13,
     [Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(Sh.Shader{Ma.Vars.count(), a, t, b, c}, Ks.Ids0(), 120)}]) == True{} : Bool}:
  +f0 : Sx.Fun = Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(Sh.Shader{Ma.Vars.count(), a, t, b, c}, Ks.Ids0(), 120)}
  +vs0 = Va.Globals.types(Tt.Globals(), Va.Consts.types(Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})))
  +cs = Va.Funs.callees([f0], 0, Tr.Tree.none{})
  %Equal.sym(List<&2, Sx.Global>, De.Env.globals(Rw.Env0()), Tt.Globals(), Tf.env0.globals()) :
    {Bool.or(Va.Funs.are_valid([f0], Va.Globals.types(_, Va.Consts.types(De.Env.consts(Rw.Env0()))), Va.Known{De.Env.consts(Rw.Env0()), cs, 13, True{}}, 0),
             Va.Funs.are_valid([f0], Va.Globals.types(_, Va.Consts.types(De.Env.consts(Rw.Env0()))), Va.Known{De.Env.consts(Rw.Env0()), cs, 13, False{}}, 0)) == True{} : Bool}
  %Equal.sym(Tr.Tree<Sx.Const>, De.Env.consts(Rw.Env0()), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tf.env0.consts()) :
    {Bool.or(Va.Funs.are_valid([f0], Va.Globals.types(Tt.Globals(), Va.Consts.types(_)), Va.Known{_, cs, 13, True{}}, 0),
             Va.Funs.are_valid([f0], Va.Globals.types(Tt.Globals(), Va.Consts.types(_)), Va.Known{_, cs, 13, False{}}, 0)) == True{} : Bool}
  %Equal.sym(Bool, Va.Fun.is_valid(f0, vs0, Known0(f0), 0), True{}, walk.shader(a, t, b, c, ha, ht, hb, hc, esz)) :
    {Bool.or(Bool.and(_, True{}), Va.Funs.are_valid([f0], vs0, Va.Known{Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), cs, 13, False{}}, 0)) == True{} : Bool}
  {==}

# Part 5: Final assembly of Module.is_valid
# -----------------------------------------

def whole.is_valid.step(+words: Nat, +e: De.Env, +oids: Tr.Tree<Sx.Opc>, +rs: List<&2, De.Raw>, +f0: Sx.Fun,
  +caps: List<&2, U32>,
  ecaps: {Va.Raws.capabilities(rs) == caps : List<&2, U32>},
  h1: {Va.Raws.are_valid(rs, Va.Whole{66816, e, oids, 13}) == True{} : Bool},
  h2: {Va.Raws.models(rs, 0n) == 1n : Nat},
  h3: {Va.Whole.has_types(Va.Whole{66816, e, oids, 13}, caps, Va.Env.types_list(e)) == True{} : Bool},
  h4: {Va.Whole.has_globals(Va.Whole{66816, e, oids, 13}, Tt.Globals()) == True{} : Bool},
  h5: {Va.Whole.has_modes(Va.Whole{66816, e, oids, 13}, 13, caps, Sx.Three{1, 1, 1}) == True{} : Bool},
  h6: {Va.Whole.has_funs(Va.Whole{66816, e, oids, 13}, 13, [f0]) == True{} : Bool}) ->
  {Va.Whole.is_valid(Va.Whole{66816, e, oids, 13}, rs,
     Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), [f0]}) == True{} : Bool}:
  %Equal.sym(Bool, Va.Raws.are_valid(rs, Va.Whole{66816, e, oids, 13}), True{}, h1) :
    {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(_, Nat.is_eq(Va.Raws.models(rs, 0n), 1n)),
      Va.Whole.has_types(Va.Whole{66816, e, oids, 13}, Va.Raws.capabilities(rs), Va.Env.types_list(e))),
      Va.Whole.has_globals(Va.Whole{66816, e, oids, 13}, Tt.Globals())),
      Va.Whole.has_modes(Va.Whole{66816, e, oids, 13}, 13, Va.Raws.capabilities(rs), Sx.Three{1, 1, 1})),
      Va.Whole.has_funs(Va.Whole{66816, e, oids, 13}, 13, [f0])) == True{} : Bool}
  %Equal.sym(Nat, Va.Raws.models(rs, 0n), 1n, h2) :
    {Bool.and(Bool.and(Bool.and(Bool.and(Nat.is_eq(_, 1n),
      Va.Whole.has_types(Va.Whole{66816, e, oids, 13}, Va.Raws.capabilities(rs), Va.Env.types_list(e))),
      Va.Whole.has_globals(Va.Whole{66816, e, oids, 13}, Tt.Globals())),
      Va.Whole.has_modes(Va.Whole{66816, e, oids, 13}, 13, Va.Raws.capabilities(rs), Sx.Three{1, 1, 1})),
      Va.Whole.has_funs(Va.Whole{66816, e, oids, 13}, 13, [f0])) == True{} : Bool}
  %Equal.sym(List<&2, U32>, Va.Raws.capabilities(rs), caps, ecaps) :
    {Bool.and(Bool.and(Bool.and(Va.Whole.has_types(Va.Whole{66816, e, oids, 13}, _, Va.Env.types_list(e)),
      Va.Whole.has_globals(Va.Whole{66816, e, oids, 13}, Tt.Globals())),
      Va.Whole.has_modes(Va.Whole{66816, e, oids, 13}, 13, _, Sx.Three{1, 1, 1})),
      Va.Whole.has_funs(Va.Whole{66816, e, oids, 13}, 13, [f0])) == True{} : Bool}
  %Equal.sym(Bool, Va.Whole.has_types(Va.Whole{66816, e, oids, 13}, caps, Va.Env.types_list(e)), True{}, h3) :
    {Bool.and(Bool.and(Bool.and(_,
      Va.Whole.has_globals(Va.Whole{66816, e, oids, 13}, Tt.Globals())),
      Va.Whole.has_modes(Va.Whole{66816, e, oids, 13}, 13, caps, Sx.Three{1, 1, 1})),
      Va.Whole.has_funs(Va.Whole{66816, e, oids, 13}, 13, [f0])) == True{} : Bool}
  %Equal.sym(Bool, Va.Whole.has_globals(Va.Whole{66816, e, oids, 13}, Tt.Globals()), True{}, h4) :
    {Bool.and(Bool.and(_,
      Va.Whole.has_modes(Va.Whole{66816, e, oids, 13}, 13, caps, Sx.Three{1, 1, 1})),
      Va.Whole.has_funs(Va.Whole{66816, e, oids, 13}, 13, [f0])) == True{} : Bool}
  %Equal.sym(Bool, Va.Whole.has_modes(Va.Whole{66816, e, oids, 13}, 13, caps, Sx.Three{1, 1, 1}), True{}, h5) :
    {Bool.and(_,
      Va.Whole.has_funs(Va.Whole{66816, e, oids, 13}, 13, [f0])) == True{} : Bool}
  h6

def whole.is_valid.of(+words: Nat, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +oids: Tr.Tree<Sx.Opc>,
  +mk: MakersOk(oids),
  +ha: {CodeOk(a, False{}) == True{} : Bool}, +ht: {ExpOk(t) == True{} : Bool},
  +hb: {CodeOk(b, False{}) == True{} : Bool}, +hc: {CodeOk(c, False{}) == True{} : Bool},
  +esz: {Shader.size(a, t, b, c) == BoundNat() : Nat}) ->
  {Va.Whole.is_valid(Va.Whole{66816, Rw.Env0(), oids, 13}, Rw.Shader.raws(a, t, b, c),
     Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(),
       [Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(Sh.Shader{Ma.Vars.count(), a, t, b, c}, Ks.Ids0(), 120)}]}) == True{} : Bool}:
  whole.is_valid.step(words, Rw.Env0(), oids, Rw.Shader.raws(a, t, b, c),
    Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(Sh.Shader{Ma.Vars.count(), a, t, b, c}, Ks.Ids0(), 120)},
    [1, 5345],
    raws.caps(a, t, b, c),
    raws.valid.shader(a, t, b, c, oids, mk),
    models.shader(a, t, b, c),
    whole.has_types(oids),
    whole.has_globals(oids),
    whole.has_modes(oids),
    whole.has_funs(a, t, b, c, oids, ha, ht, hb, hc, esz))

def module.check.step(+rs: List<&2, De.Raw>, +v: U32, +bound: U32, +m: Sx.Module, +h: De.Head, +o: Va.Order,
  eh: {De.Head.go(rs, Some{De.Env.new()}, Nil{}) == Some{h} : Maybe<&2, De.Head>},
  eo: {Va.Order.go(rs, Some{Va.Order{0, Tr.Tree.none{}}}, bound) == Some{o} : Maybe<&2, Va.Order>},
  ew: {Va.Whole.is_valid(Va.Whole{v, Va.Head.env(h), Va.Order.ids(o), Va.Module.entry(m)}, rs, m) == True{} : Bool}) ->
  {Va.Module.check(rs, v, bound, m) == True{} : Bool}:
  %Equal.sym(Maybe<&2, De.Head>, De.Head.go(rs, Some{De.Env.new()}, Nil{}), Some{h}, eh) :
    {Va.Maybe.holds(Maybe.bind(&2, De.Head, Bool, _, h0 => Maybe.map(&2, Va.Order, Bool, o0 => Va.Whole.is_valid(Va.Whole{v, Va.Head.env(h0), Va.Order.ids(o0), Va.Module.entry(m)}, rs, m), Va.Order.go(rs, Some{Va.Order{0, Tr.Tree.none{}}}, bound)))) == True{} : Bool}
  %Equal.sym(Maybe<&2, Va.Order>, Va.Order.go(rs, Some{Va.Order{0, Tr.Tree.none{}}}, bound), Some{o}, eo) :
    {Va.Maybe.holds(Maybe.map(&2, Va.Order, Bool, o0 => Va.Whole.is_valid(Va.Whole{v, Va.Head.env(h), Va.Order.ids(o0), Va.Module.entry(m)}, rs, m), _)) == True{} : Bool}
  ew

def valid.header(+bound: U32, +rest: List<&2, U32>, +rs: List<&2, De.Raw>, +m: Sx.Module,
  hb: {U32.is_lt(bound, 4194304) == True{} : Bool},
  hr: {De.Module.raws(rest) == Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, rs}} : Maybe<&2, List<&2, De.Raw>>},
  hd: {De.Module.decode(Con{119734787, Con{66816, Con{0, Con{bound, Con{0, rest}}}}}, [1852399981, 0]) == Some{m} : Maybe<&2, Sx.Module>},
  hc: {Va.Module.check(rs, 66816, bound, m) == True{} : Bool}) ->
  {Va.Module.is_valid(Con{119734787, Con{66816, Con{0, Con{bound, Con{0, rest}}}}}, [1852399981, 0]) == True{} : Bool}:
  +ws : List<&2, U32> = Con{119734787, Con{66816, Con{0, Con{bound, Con{0, rest}}}}}
  %Equal.sym(Bool, U32.is_lt(bound, 4194304), True{}, hb) :
    {Bool.and(_, Va.Maybe.holds(Maybe.bind(&2, List<&2, De.Raw>, Bool, De.Module.raws(rest),
       rs0 => Maybe.map(&2, Sx.Module, Bool, x => Va.Module.check(Va.Raws.tail(rs0), 66816, bound, x), De.Module.decode(ws, [1852399981, 0]))))) == True{} : Bool}
  %Equal.sym(Maybe<&2, List<&2, De.Raw>>, De.Module.raws(rest), Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, rs}}, hr) :
    {Va.Maybe.holds(Maybe.bind(&2, List<&2, De.Raw>, Bool, _,
       rs0 => Maybe.map(&2, Sx.Module, Bool, x => Va.Module.check(Va.Raws.tail(rs0), 66816, bound, x), De.Module.decode(ws, [1852399981, 0])))) == True{} : Bool}
  %Equal.sym(Maybe<&2, Sx.Module>, De.Module.decode(ws, [1852399981, 0]), Some{m}, hd) :
    {Va.Maybe.holds(Maybe.map(&2, Sx.Module, Bool, x => Va.Module.check(rs, 66816, bound, x), _)) == True{} : Bool}
  hc

def valid.bound(+n0: U32, +end: U32, +sz: Nat,
  h1: {n0 == end : U32},
  h2: {end == U.U(sz) : U32},
  h3: {sz == BoundNat() : Nat}) -> {n0 == 2722 : U32}:
  %Equal.sym(U32, n0, end, h1) : {_ == 2722 : U32}
  %Equal.sym(U32, end, U.U(sz), h2) : {_ == 2722 : U32}
  %Equal.sym(Nat, sz, BoundNat(), h3) : {U.U(_) == 2722 : U32}
  bound.u32()

def valid.ws.eq(+ws: List<&2, U32>, +o: Sh.Out,
  ew: {ws == Sh.Out.words(o) : List<&2, U32>},
  ebound: {Rw.Out.n(o) == 2722 : U32}) ->
  {ws == Con{119734787, Con{66816, Con{0, Con{2722, Con{0, List.reverse(&2, U32, Rw.Out.ws(o))}}}}} : List<&2, U32>}:
  %Equal.sym(List<&2, U32>, ws, Sh.Out.words(o), ew) :
    {_ == Con{119734787, Con{66816, Con{0, Con{2722, Con{0, List.reverse(&2, U32, Rw.Out.ws(o))}}}}} : List<&2, U32>}
  %Equal.sym(List<&2, U32>, Sh.Out.words(o), Con{119734787, Con{66816, Con{0, Con{Rw.Out.n(o), Con{0, List.reverse(&2, U32, Rw.Out.ws(o))}}}}}, Tf.out.words.eq(o)) :
    {_ == Con{119734787, Con{66816, Con{0, Con{2722, Con{0, List.reverse(&2, U32, Rw.Out.ws(o))}}}}} : List<&2, U32>}
  %Equal.sym(U32, Rw.Out.n(o), 2722, ebound) :
    {Con{119734787, Con{66816, Con{0, Con{_, Con{0, List.reverse(&2, U32, Rw.Out.ws(o))}}}}} == Con{119734787, Con{66816, Con{0, Con{2722, Con{0, List.reverse(&2, U32, Rw.Out.ws(o))}}}}} : List<&2, U32>}
  {==}

def valid.head.go.step(+rs: List<&2, De.Raw>, +mr: List<&2, De.Raw>,
  eopen: {rs == Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr))) : List<&2, De.Raw>},
  hmain: {De.Head.go(mr, Some{Rw.Env0()}, Nil{}) == Some{De.Head{Rw.Env0(), Nil{}, mr}} : Maybe<&2, De.Head>}) ->
  {De.Head.go(rs, Some{De.Env.new()}, Nil{}) == Some{De.Head{Rw.Env0(), Nil{}, mr}} : Maybe<&2, De.Head>}:
  %Equal.sym(List<&2, De.Raw>, rs, Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr))), eopen) :
    {De.Head.go(_, Some{De.Env.new()}, Nil{}) == Some{De.Head{Rw.Env0(), Nil{}, mr}} : Maybe<&2, De.Head>}
  %Equal.sym(Maybe<&2, De.Head>, De.Head.go(Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr))), Some{De.Env.new()}, Nil{}), De.Head.go(mr, Some{Rw.Env0()}, Nil{}), Rw.head.go.plain(mr)) :
    {_ == Some{De.Head{Rw.Env0(), Nil{}, mr}} : Maybe<&2, De.Head>}
  hmain

def valid.decode.step(+ws: List<&2, U32>, +ws0: List<&2, U32>, +s: Sh.Shader, +m0: Sx.Module,
  ew0: {ws == ws0 : List<&2, U32>},
  hdec: {De.Module.decode(ws, [1852399981, 0]) == Some{Tt.Shader.module(List.length(&2, U32, ws), s)} : Maybe<&2, Sx.Module>},
  em: {m0 == Tt.Shader.module(List.length(&2, U32, ws0), s) : Sx.Module}) ->
  {De.Module.decode(ws0, [1852399981, 0]) == Some{m0} : Maybe<&2, Sx.Module>}:
  %Equal.sym(Sx.Module, m0, Tt.Shader.module(List.length(&2, U32, ws0), s), em) :
    {De.Module.decode(ws0, [1852399981, 0]) == Some{_} : Maybe<&2, Sx.Module>}
  %ew0 : {De.Module.decode(_, [1852399981, 0]) == Some{Tt.Shader.module(List.length(&2, U32, _), s)} : Maybe<&2, Sx.Module>}
  hdec

def valid.of.step(+ws: List<&2, U32>, +rest: List<&2, U32>, +s: Sh.Shader, +rs: List<&2, De.Raw>,
  +f0: Sx.Fun, +mr: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>,
  +ew0: {ws == Con{119734787, Con{66816, Con{0, Con{2722, Con{0, rest}}}}} : List<&2, U32>},
  hr: {De.Module.raws(rest) == Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, rs}} : Maybe<&2, List<&2, De.Raw>>},
  hdec: {De.Module.decode(ws, [1852399981, 0]) == Some{Tt.Shader.module(List.length(&2, U32, ws), s)} : Maybe<&2, Sx.Module>},
  em: {Sx.Module{List.length(&2, U32, Con{119734787, Con{66816, Con{0, Con{2722, Con{0, rest}}}}}), 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), [f0]} ==
       Tt.Shader.module(List.length(&2, U32, Con{119734787, Con{66816, Con{0, Con{2722, Con{0, rest}}}}}), s) : Sx.Module},
  hh: {De.Head.go(rs, Some{De.Env.new()}, Nil{}) == Some{De.Head{Rw.Env0(), Nil{}, mr}} : Maybe<&2, De.Head>},
  hord: {Va.Order.go(rs, Some{Va.Order{0, Tr.Tree.none{}}}, 2722) == Some{Va.Order{9, oids}} : Maybe<&2, Va.Order>},
  hw: {Va.Whole.is_valid(Va.Whole{66816, Rw.Env0(), oids, 13}, rs,
         Sx.Module{List.length(&2, U32, Con{119734787, Con{66816, Con{0, Con{2722, Con{0, rest}}}}}), 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), [f0]}) == True{} : Bool}) ->
  {Va.Module.is_valid(ws, [1852399981, 0]) == True{} : Bool}:
  %Equal.sym(List<&2, U32>, ws, Con{119734787, Con{66816, Con{0, Con{2722, Con{0, rest}}}}}, ew0) :
    {Va.Module.is_valid(_, [1852399981, 0]) == True{} : Bool}
  valid.header(2722, rest, rs,
    Sx.Module{List.length(&2, U32, Con{119734787, Con{66816, Con{0, Con{2722, Con{0, rest}}}}}), 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), [f0]},
    {==}, hr,
    valid.decode.step(ws, Con{119734787, Con{66816, Con{0, Con{2722, Con{0, rest}}}}}, s,
      Sx.Module{List.length(&2, U32, Con{119734787, Con{66816, Con{0, Con{2722, Con{0, rest}}}}}), 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), [f0]},
      ew0, hdec, em),
    module.check.step(rs, 66816, 2722,
      Sx.Module{List.length(&2, U32, Con{119734787, Con{66816, Con{0, Con{2722, Con{0, rest}}}}}), 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), [f0]},
      De.Head{Rw.Env0(), Nil{}, mr}, Va.Order{9, oids}, hh, hord, hw))

def valid.of(+ws: List<&2, U32>, +o: Sh.Out, +s: Sh.Shader, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code,
  +ew: {ws == Sh.Out.words(o) : List<&2, U32>},
  ho: Rw.Out.ok(o, Rw.Shader.end(a, t, b, c, 120),
        r => Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, r))))),
  +hr: {De.Module.raws(List.reverse(&2, U32, Rw.Out.ws(o))) == Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Rw.Shader.raws(a, t, b, c)}} : Maybe<&2, List<&2, De.Raw>>},
  +hdec: {De.Module.decode(ws, [1852399981, 0]) == Some{Tt.Shader.module(List.length(&2, U32, ws), s)} : Maybe<&2, Sx.Module>},
  +hs: {s == Sh.Shader{Ma.Vars.count(), a, t, b, c} : Sh.Shader},
  +hk: {Tt.Shader.ks(s) == Ks.KS() : List<&2, U32>},
  +hi: {Tt.Shader.ids(s) == Ks.Ids0() : Sh.Ids},
  +hl: {Sh.Ids.var(Tt.Shader.ids(s), Ma.Vars.count()) == 120 : U32},
  +sa: {Tf.StructOk(a, False{}) == True{} : Bool}, +sb: {Tf.StructOk(b, False{}) == True{} : Bool}, +sc: {Tf.StructOk(c, False{}) == True{} : Bool},
  +esz: {Shader.size(a, t, b, c) == BoundNat() : Nat},
  +ha: {CodeOk(a, False{}) == True{} : Bool}, +ht: {ExpOk(t) == True{} : Bool},
  +hb: {CodeOk(b, False{}) == True{} : Bool}, +hc: {CodeOk(c, False{}) == True{} : Bool}) ->
  {Va.Module.is_valid(ws, [1852399981, 0]) == True{} : Bool}:
  valid.of.step(
    ws,
    List.reverse(&2, U32, Rw.Out.ws(o)),
    s,
    Rw.Shader.raws(a, t, b, c),
    Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(Sh.Shader{Ma.Vars.count(), a, t, b, c}, Ks.Ids0(), 120)},
    Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{}),
    OpcTree.shader(a, t, b, c),
    valid.ws.eq(ws, o, ew,
      valid.bound(Rw.Out.n(o), Rw.Shader.end(a, t, b, c, 120), Shader.size(a, t, b, c),
        Rw.out.num(o, Rw.Shader.end(a, t, b, c, 120),
          r => Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, r)))), ho),
        shader.end.size(a, t, b, c), esz)),
    hr,
    hdec,
    Tf.shader.module.eq(List.length(&2, U32, Con{119734787, Con{66816, Con{0, Con{2722, Con{0, List.reverse(&2, U32, Rw.Out.ws(o))}}}}}), s, a, t, b, c, hs, hk, hi, hl),
    valid.head.go.step(Rw.Shader.raws(a, t, b, c), Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{}),
      Tf.shader.raws.open(a, t, b, c), Tf.head.go.main(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Rw.Env0())),
    order.shader(a, t, b, c, sa, sb, sc, esz),
    whole.is_valid.of(List.length(&2, U32, Con{119734787, Con{66816, Con{0, Con{2722, Con{0, List.reverse(&2, U32, Rw.Out.ws(o))}}}}}), a, t, b, c, OpcTree.shader(a, t, b, c),
      makers.shader(a, t, b, c, sa, sb, sc, esz), ha, ht, hb, hc, esz))

# The words of the machine are a valid SPIR-V module
def valid() -> {Va.Module.is_valid(Ma.Machine.words(), [1852399981, 0]) == True{} : Bool}:
  valid.of(Ma.Machine.words(),
    Rw.Shader.out(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader())),
    Ma.Machine.shader(), Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()),
    Rw.machine.words.eq(), Rw.machine.out.ok(), Rw.machine.raws(), Tf.tree(),
    Ks.shader.parts(), Ks.shader.ks(), Ks.shader.ids(), Ks.shader.label(),
    Tf.struct.ok.a(), Tf.struct.ok.b(), Tf.struct.ok.z(),
    shader.size.machine(), code.ok.a(), exp.ok.t(), code.ok.b(), code.ok.z())
