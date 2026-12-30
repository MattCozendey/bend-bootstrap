import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/sums.bend as U
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as T
import ../../Model/shared/decode.bend as De
import ../../Model/shared/valid.bend as Va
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

def le.s(+n: Nat) -> {Nat.is_le(n, 1n+n) == True{} : Bool}:
  K.le.succ(n, n, K.le.refl(n))

def le.k(k: Nat, +n: Nat) -> {Nat.is_le(n, Nat.add(k, n)) == True{} : Bool}:
  match k:
    case 0n: K.le.refl(n)
    case 1n++p: K.le.succ(n, Nat.add(p, n), le.k(p, n))

def nat.le.zero(n: Nat) -> {Nat.is_le(0n, n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def nat.lt.trans(+a: Nat, +b: Nat, +c: Nat, hab: {Nat.is_lt(a, b) == True{} : Bool}, hbc: {Nat.is_lt(b, c) == True{} : Bool}) ->
  {Nat.is_lt(a, c) == True{} : Bool}:
  K.lt.le.lt(a, b, c, hab, K.lt.weak(b, c, hbc))

def nat.le.lt.lt(+a: Nat, +b: Nat, +c: Nat, hab: {Nat.is_le(a, b) == True{} : Bool}, hbc: {Nat.is_lt(b, c) == True{} : Bool}) ->
  {Nat.is_lt(a, c) == True{} : Bool}:
  K.le.lt(a, c, K.le.trans(1n+a, 1n+b, c, hab, K.lt.le(b, c, hbc)))

def nat.add.le.r(+a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.add(a, b)) == True{} : Bool}:
  %K.add.comm(b, a) : {Nat.is_le(b, _) == True{} : Bool}
  K.le.add(b, a)

def nat.lt.mono.r(a: Nat, +b: Nat, +c: Nat, h: {Nat.is_lt(b, c) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(a, b), Nat.add(a, c)) == True{} : Bool}:
  match a:
    case 0n: h
    case 1n+p: nat.lt.mono.r(p, b, c, h)

def nat.lt.pred2(+a: Nat, +b: Nat, h: {Nat.is_le(2n+a, b) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  K.lt.pred(a, b, K.lt.le.lt(1n+a, 2n+a, b, Rw.nat.lt.succ(1n+a), h))

def fits.p(+n: Nat, +h: {N.fits(32n, 1n+n) == True{} : Bool}) -> {N.fits(32n, n) == True{} : Bool}:
  N.fits.le(32n, n, 1n+n, le.s(n), h)

def fits.a(+a: Nat, +b: Nat, +h: {N.fits(32n, Nat.add(a, b)) == True{} : Bool}) -> {N.fits(32n, a) == True{} : Bool}:
  N.fits.le(32n, a, Nat.add(a, b), K.le.add(a, b), h)

def add.k(k: Nat, +a: Nat, +b: Nat) -> {Nat.add(a, Nat.add(k, b)) == Nat.add(k, Nat.add(a, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %add.k(p, a, b) : {Nat.add(a, 1n+Nat.add(p, b)) == 1n+_ : Nat}
      K.add.succ(a, Nat.add(p, b))

def nat.add1(+n: Nat) -> {Nat.add(n, 1n) == 1n+n : Nat}:
  K.add.comm(n, 1n)

def nat.add2(+n: Nat) -> {Nat.add(n, 2n) == 2n+n : Nat}:
  K.add.comm(n, 2n)

def nat.add4.l(+a: Nat, +b: Nat) -> {Nat.add(a, 4n+b) == 4n+Nat.add(a, b) : Nat}:
  add.k(4n, a, b)

def eq.op(+n: Nat, +sx: Nat, +sy: Nat, +sb: Nat) ->
  {Nat.add(n, Nat.add(sx, Nat.add(sy, sb))) == Nat.add(Nat.add(Nat.add(n, sx), sy), sb) : Nat}:
  +nx = Nat.add(n, sx)
  %Equal.sym(Nat, Nat.add(Nat.add(nx, sy), sb), Nat.add(nx, Nat.add(sy, sb)), K.add.assoc(nx, sy, sb)) : {Nat.add(n, Nat.add(sx, Nat.add(sy, sb))) == _ : Nat}
  Equal.sym(Nat, Nat.add(nx, Nat.add(sy, sb)), Nat.add(n, Nat.add(sx, Nat.add(sy, sb))), K.add.assoc(n, sx, Nat.add(sy, sb)))

def eq.put(+n: Nat, +si: Nat, +se: Nat, +sd: Nat) ->
  {Nat.add(n, Nat.add(si, Nat.add(se, 1n+sd))) == Nat.add(1n+Nat.add(Nat.add(n, si), se), sd) : Nat}:
  +p = Nat.add(Nat.add(n, si), se)
  %K.add.succ(p, sd) : {Nat.add(n, Nat.add(si, Nat.add(se, 1n+sd))) == _ : Nat}
  eq.op(n, si, se, 1n+sd)

def eq.pick(+n: Nat, +sc: Nat, +sx: Nat, +sy: Nat) ->
  {Nat.add(n, Nat.add(sc, 1n+Nat.add(sx, 1n+sy))) == 1n+Nat.add(Nat.add(1n+Nat.add(n, sc), sx), sy) : Nat}:
  +tc = Nat.add(n, sc)
  +nx = Nat.add(1n+tc, sx)
  %K.add.succ(nx, sy) : {Nat.add(n, Nat.add(sc, 1n+Nat.add(sx, 1n+sy))) == _ : Nat}
  %Equal.sym(Nat, Nat.add(nx, 1n+sy), 1n+Nat.add(tc, Nat.add(sx, 1n+sy)), K.add.assoc(1n+tc, sx, 1n+sy)) : {Nat.add(n, Nat.add(sc, 1n+Nat.add(sx, 1n+sy))) == _ : Nat}
  %K.add.succ(tc, Nat.add(sx, 1n+sy)) : {Nat.add(n, Nat.add(sc, 1n+Nat.add(sx, 1n+sy))) == _ : Nat}
  Equal.sym(Nat, Nat.add(tc, 1n+Nat.add(sx, 1n+sy)), Nat.add(n, Nat.add(sc, 1n+Nat.add(sx, 1n+sy))), K.add.assoc(n, sc, 1n+Nat.add(sx, 1n+sy)))

def eq.k.op(+k: Nat, +n: Nat, +se: Nat, +sa: Nat, +sb: Nat, +sd: Nat) ->
  {Nat.add(n, Nat.add(se, Nat.add(k, Nat.add(sa, Nat.add(sb, sd))))) == Nat.add(Nat.add(Nat.add(Nat.add(k, Nat.add(n, se)), sa), sb), sd) : Nat}:
  +l = Nat.add(n, se)
  +s = Nat.add(sa, Nat.add(sb, sd))
  %eq.op(Nat.add(k, l), sa, sb, sd) : {Nat.add(n, Nat.add(se, Nat.add(k, s))) == _ : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(k, l), s), Nat.add(k, Nat.add(l, s)), K.add.assoc(k, l, s)) : {Nat.add(n, Nat.add(se, Nat.add(k, s))) == _ : Nat}
  %add.k(k, l, s) : {Nat.add(n, Nat.add(se, Nat.add(k, s))) == _ : Nat}
  Equal.sym(Nat, Nat.add(l, Nat.add(k, s)), Nat.add(n, Nat.add(se, Nat.add(k, s))), K.add.assoc(n, se, Nat.add(k, s)))

def add.eq(+a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat, ha: {a1 == a2 : Nat}, hb: {b1 == b2 : Nat}) -> {Nat.add(a1, b1) == Nat.add(a2, b2) : Nat}:
  %ha : {Nat.add(a1, b1) == Nat.add(_, b2) : Nat}
  %hb : {Nat.add(a1, b1) == Nat.add(a1, _) : Nat}
  {==}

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

def u32.add.k(+k: Nat, +n: Nat) -> {U32.add(U.U(n), U.U(k)) == U.U(Nat.add(k, n)) : U32}:
  %K.add.comm(n, k) : {U32.add(U.U(n), U.U(k)) == U.U(_) : U32}
  U.add(n, k)

def u32.add1(+n: Nat) -> {U32.add(U.U(n), 1) == U.U(1n+n) : U32}:
  u32.add.k(1n, n)

def u32.add2(+n: Nat) -> {U32.add(U.U(n), 2) == U.U(2n+n) : U32}:
  u32.add.k(2n, n)

def u32.add3(+n: Nat) -> {U32.add(U.U(n), 3) == U.U(3n+n) : U32}:
  u32.add.k(3n, n)

def u32.add4(+n: Nat) -> {U32.add(U.U(n), 4) == U.U(4n+n) : U32}:
  u32.add.k(4n, n)

def word.low.pad(d: Nat, +k: Nat, w: Word(d)) -> {Sd.Word.low(d, k, Sd.Word.pad(d, k, w)) == w : Word(d)}:
  match d w:
    case 0n WNil{}: {==}
    case 1n++p WCon{+b, +t}:
      %word.low.pad(p, k, t) : {WCon{b, Sd.Word.low(p, k, Sd.Word.pad(p, k, t))} == WCon{b, _} : Word(1n+p)}
      {==}

def Range(len: Nat, +lo: Nat) -> List<&2, U32>:
  match len:
    case 0n: Nil{}
    case 1n+p: Con{U.U(lo), Range(p, 1n+lo)}

def numbers.less.range(len: Nat, +lo: Nat, +x: Nat,
  +hx: {Nat.is_lt(x, lo) == True{} : Bool},
  +hf: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}) ->
  {Va.Numbers.less(Range(len, lo), U.U(x)) == Range(len, lo) : List<&2, U32>}:
  match len:
    case 0n:
      {==}
    case 1n++p:
      +flo = fits.a(lo, 1n+p, hf)
      +fx = N.fits.le(32n, x, lo, K.lt.weak(x, lo, hx), flo)
      +hf2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; hf)
      %Equal.sym(Bool, U32.is_eq(U.U(lo), U.U(x)), False{}, u32.ne.of.gt(lo, x, flo, fx, hx)) :
        {Va.Numbers.con(_, U.U(lo), Va.Numbers.less(Range(p, 1n+lo), U.U(x))) == Con{U.U(lo), Range(p, 1n+lo)} : List<&2, U32>}
      %numbers.less.range(p, 1n+lo, x, K.lt.succ(x, lo, hx), hf2) :
        {Con{U.U(lo), Va.Numbers.less(Range(p, 1n+lo), U.U(x))} == Con{U.U(lo), _} : List<&2, U32>}
      {==}

def numbers.once.range(len: Nat, +lo: Nat, +hf: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}) ->
  {Va.Numbers.once(Range(len, lo)) == Range(len, lo) : List<&2, U32>}:
  match len:
    case 0n:
      {==}
    case 1n++p:
      +hf2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; hf)
      %Equal.sym(List<&2, U32>, Va.Numbers.once(Range(p, 1n+lo)), Range(p, 1n+lo), numbers.once.range(p, 1n+lo, hf2)) :
        {Con{U.U(lo), Va.Numbers.less(_, U.U(lo))} == Con{U.U(lo), Range(p, 1n+lo)} : List<&2, U32>}
      %numbers.less.range(p, 1n+lo, lo, Rw.nat.lt.succ(lo), hf2) :
        {Con{U.U(lo), Va.Numbers.less(Range(p, 1n+lo), U.U(lo))} == Con{U.U(lo), _} : List<&2, U32>}
      {==}

def numbers.distinct.range(+len: Nat, +lo: Nat, +hf: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}) ->
  {Va.Numbers.are_distinct(Range(len, lo)) == True{} : Bool}:
  %Equal.sym(List<&2, U32>, Va.Numbers.once(Range(len, lo)), Range(len, lo), numbers.once.range(len, lo, hf)) :
    {Nat.is_eq(List.length(&2, U32, Range(len, lo)), List.length(&2, U32, _)) == True{} : Bool}
  K.eq.refl(List.length(&2, U32, Range(len, lo)))

# Exact id sizes of expressions and code
# --------------------------------------

def Bin.size(is_test: Bool) -> Nat:
  match is_test:
    case True{}: 2n
    case False{}: 1n

def Exp.size(e: Sh.Exp) -> Nat:
  match e:
    case Sh.Exp.k{_}: 0n
    case Sh.Exp.var{_}: 1n
    case Sh.Exp.at{_, i}: 2n+Exp.size(i)
    case Sh.Exp.op{o, x, y}: Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))
    case Sh.Exp.ones{x}: 1n+Exp.size(x)
    case Sh.Exp.pick{c, x, y}: Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))
    case Sh.Exp.lane{}: 2n

def Cases.len(cs: Sh.Code) -> Nat:
  match cs:
    case Sh.Code.case{_, rest}: 1n+Cases.len(rest)
    case _: 0n

def Code.size(c: Sh.Code) -> Nat:
  match c:
    case Sh.Code.end{}: 0n
    case Sh.Code.set{_, e, d}: Nat.add(Exp.size(e), Code.size(d))
    case Sh.Code.put{_, i, e, d}: Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))
    case Sh.Code.if{t, a, b, d}: Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d))))
    case Sh.Code.switch{e, +cs, d}: Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d))))
    case Sh.Code.case{a, cs}: Nat.add(Code.size(a), Code.size(cs))

def Shader.size(a: Sh.Code, t: Sh.Exp, b: Sh.Code, c: Sh.Code) -> Nat:
  Nat.add(121n, Nat.add(Code.size(a), 5n+Nat.add(Exp.size(t), Nat.add(Code.size(b), Code.size(c)))))

def bin.next.size(is_test: Bool, +ny: Nat) ->
  {Tt.Bin.next(is_test, U.U(ny)) == U.U(Nat.add(ny, Bin.size(is_test))) : U32}:
  match is_test:
    case True{}:
      %K.add.comm(2n, ny) : {U.U(2n+ny) == U.U(_) : U32}
      {==}
    case False{}:
      %K.add.comm(1n, ny) : {U.U(1n+ny) == U.U(_) : U32}
      {==}

def exp.next.size(e: Sh.Exp, +n: Nat) -> {Tt.Exp.next(e, U.U(n)) == U.U(Nat.add(n, Exp.size(e))) : U32}:
  match e:
    case Sh.Exp.k{_}:
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {U.U(n) == U.U(_) : U32}
      {==}
    case Sh.Exp.var{_}:
      %K.add.comm(1n, n) : {U.U(1n+n) == U.U(_) : U32}
      {==}
    case Sh.Exp.at{_, +i}:
      %Equal.sym(U32, Tt.Exp.next(i, U.U(n)), U.U(Nat.add(n, Exp.size(i))), exp.next.size(i, n)) :
        {U32.inc(U32.inc(_)) == U.U(Nat.add(n, 2n+Exp.size(i))) : U32}
      %Equal.sym(Nat, Nat.add(n, 2n+Exp.size(i)), 2n+Nat.add(n, Exp.size(i)), add.k(2n, n, Exp.size(i))) :
        {U.U(2n+Nat.add(n, Exp.size(i))) == U.U(_) : U32}
      {==}
    case Sh.Exp.op{+o, +x, +y}:
      +nx = Nat.add(n, Exp.size(x))
      +ny = Nat.add(nx, Exp.size(y))
      %Equal.sym(U32, Tt.Exp.next(x, U.U(n)), U.U(nx), exp.next.size(x, n)) :
        {Tt.Bin.next(Sh.Bin.is_test(o), Tt.Exp.next(y, _)) == U.U(Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o)))))) : U32}
      %Equal.sym(U32, Tt.Exp.next(y, U.U(nx)), U.U(ny), exp.next.size(y, nx)) :
        {Tt.Bin.next(Sh.Bin.is_test(o), _) == U.U(Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o)))))) : U32}
      %Equal.sym(Nat, Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))), Nat.add(ny, Bin.size(Sh.Bin.is_test(o))), eq.op(n, Exp.size(x), Exp.size(y), Bin.size(Sh.Bin.is_test(o)))) :
        {Tt.Bin.next(Sh.Bin.is_test(o), U.U(ny)) == U.U(_) : U32}
      bin.next.size(Sh.Bin.is_test(o), ny)
    case Sh.Exp.ones{+x}:
      %Equal.sym(U32, Tt.Exp.next(x, U.U(n)), U.U(Nat.add(n, Exp.size(x))), exp.next.size(x, n)) :
        {U32.inc(_) == U.U(Nat.add(n, 1n+Exp.size(x))) : U32}
      %Equal.sym(Nat, Nat.add(n, 1n+Exp.size(x)), 1n+Nat.add(n, Exp.size(x)), K.add.succ(n, Exp.size(x))) :
        {U.U(1n+Nat.add(n, Exp.size(x))) == U.U(_) : U32}
      {==}
    case Sh.Exp.pick{+c, +x, +y}:
      +nc = Nat.add(n, Exp.size(c))
      +nx = Nat.add(1n+nc, Exp.size(x))
      +ny = Nat.add(nx, Exp.size(y))
      %Equal.sym(U32, Tt.Exp.next(c, U.U(n)), U.U(nc), exp.next.size(c, n)) :
        {U32.inc(Tt.Exp.next(y, Tt.Exp.next(x, U32.inc(_)))) == U.U(Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))))) : U32}
      %Equal.sym(U32, Tt.Exp.next(x, U.U(1n+nc)), U.U(nx), exp.next.size(x, 1n+nc)) :
        {U32.inc(Tt.Exp.next(y, _)) == U.U(Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))))) : U32}
      %Equal.sym(U32, Tt.Exp.next(y, U.U(nx)), U.U(ny), exp.next.size(y, nx)) :
        {U32.inc(_) == U.U(Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))))) : U32}
      %Equal.sym(Nat, Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))), 1n+ny, eq.pick(n, Exp.size(c), Exp.size(x), Exp.size(y))) :
        {U.U(1n+ny) == U.U(_) : U32}
      {==}
    case Sh.Exp.lane{}:
      %K.add.comm(2n, n) : {U.U(2n+n) == U.U(_) : U32}
      {==}

def cases.count.len(cs: Sh.Code, +n: Nat) -> {Tt.Cases.count(cs, U.U(n)) == U.U(Nat.add(n, Cases.len(cs))) : U32}:
  match cs:
    case Sh.Code.case{_, +rest}:
      %Equal.sym(Nat, Nat.add(n, 1n+Cases.len(rest)), 1n+Nat.add(n, Cases.len(rest)), K.add.succ(n, Cases.len(rest))) :
        {Tt.Cases.count(rest, U.U(1n+n)) == U.U(_) : U32}
      cases.count.len(rest, 1n+n)
    case Sh.Code.end{}: (%Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {U.U(n) == U.U(_) : U32}; {==})
    case Sh.Code.set{_, _, _}: (%Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {U.U(n) == U.U(_) : U32}; {==})
    case Sh.Code.put{_, _, _, _}: (%Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {U.U(n) == U.U(_) : U32}; {==})
    case Sh.Code.if{_, _, _, _}: (%Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {U.U(n) == U.U(_) : U32}; {==})
    case Sh.Code.switch{_, _, _}: (%Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {U.U(n) == U.U(_) : U32}; {==})

def code.next.size(c: Sh.Code, +n: Nat) -> {Tt.Code.next(c, U.U(n)) == U.U(Nat.add(n, Code.size(c))) : U32}:
  match c:
    case Sh.Code.end{}:
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {U.U(n) == U.U(_) : U32}
      {==}
    case Sh.Code.set{_, +e, +d}:
      +ne = Nat.add(n, Exp.size(e))
      %Equal.sym(U32, Tt.Exp.next(e, U.U(n)), U.U(ne), exp.next.size(e, n)) :
        {Tt.Code.next(d, _) == U.U(Nat.add(n, Nat.add(Exp.size(e), Code.size(d)))) : U32}
      %K.add.assoc(n, Exp.size(e), Code.size(d)) : {Tt.Code.next(d, U.U(ne)) == U.U(_) : U32}
      code.next.size(d, ne)
    case Sh.Code.put{_, +i, +e, +d}:
      +ni = Nat.add(n, Exp.size(i))
      +ne = Nat.add(ni, Exp.size(e))
      %Equal.sym(U32, Tt.Exp.next(i, U.U(n)), U.U(ni), exp.next.size(i, n)) :
        {Tt.Code.next(d, U32.inc(Tt.Exp.next(e, _))) == U.U(Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d))))) : U32}
      %Equal.sym(U32, Tt.Exp.next(e, U.U(ni)), U.U(ne), exp.next.size(e, ni)) :
        {Tt.Code.next(d, U32.inc(_)) == U.U(Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d))))) : U32}
      %Equal.sym(Nat, Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))), Nat.add(1n+ne, Code.size(d)), eq.put(n, Exp.size(i), Exp.size(e), Code.size(d))) :
        {Tt.Code.next(d, U.U(1n+ne)) == U.U(_) : U32}
      code.next.size(d, 1n+ne)
    case Sh.Code.if{+t, +a, +b, +d}:
      +l = Nat.add(n, Exp.size(t))
      +na : Nat = 4n+l
      +nb = Nat.add(na, Code.size(a))
      +nd = Nat.add(nb, Code.size(b))
      %Equal.sym(U32, Tt.Exp.next(t, U.U(n)), U.U(l), exp.next.size(t, n)) :
        {Tt.Code.next(d, Tt.Code.next(b, Tt.Code.next(a, U32.add(_, 4)))) == U.U(Nat.add(n, Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d)))))) : U32}
      %Equal.sym(U32, U32.add(U.U(l), 4), U.U(na), u32.add4(l)) :
        {Tt.Code.next(d, Tt.Code.next(b, Tt.Code.next(a, _))) == U.U(Nat.add(n, Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d)))))) : U32}
      %Equal.sym(U32, Tt.Code.next(a, U.U(na)), U.U(nb), code.next.size(a, na)) :
        {Tt.Code.next(d, Tt.Code.next(b, _)) == U.U(Nat.add(n, Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d)))))) : U32}
      %Equal.sym(U32, Tt.Code.next(b, U.U(nb)), U.U(nd), code.next.size(b, nb)) :
        {Tt.Code.next(d, _) == U.U(Nat.add(n, Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d)))))) : U32}
      %Equal.sym(Nat, Nat.add(n, Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d))))), Nat.add(nd, Code.size(d)), eq.k.op(4n, n, Exp.size(t), Code.size(a), Code.size(b), Code.size(d))) :
        {Tt.Code.next(d, U.U(nd)) == U.U(_) : U32}
      code.next.size(d, nd)
    case Sh.Code.switch{+e, +cs, +d}:
      +l = Nat.add(n, Exp.size(e))
      +na = Nat.add(1n+l, Cases.len(cs))
      +nd = Nat.add(na, Code.size(cs))
      %Equal.sym(U32, Tt.Exp.next(e, U.U(n)), U.U(l), exp.next.size(e, n)) :
        {Tt.Code.next(d, Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(_)))) == U.U(Nat.add(n, Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)))))) : U32}
      %Equal.sym(U32, Tt.Cases.count(cs, U.U(1n+l)), U.U(na), cases.count.len(cs, 1n+l)) :
        {Tt.Code.next(d, Tt.Code.next(cs, _)) == U.U(Nat.add(n, Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)))))) : U32}
      %Equal.sym(U32, Tt.Code.next(cs, U.U(na)), U.U(nd), code.next.size(cs, na)) :
        {Tt.Code.next(d, _) == U.U(Nat.add(n, Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)))))) : U32}
      %Equal.sym(Nat, Nat.add(n, Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d))))), Nat.add(nd, Code.size(d)), eq.k.op(1n, n, Exp.size(e), Cases.len(cs), Code.size(cs), Code.size(d))) :
        {Tt.Code.next(d, U.U(nd)) == U.U(_) : U32}
      code.next.size(d, nd)
    case Sh.Code.case{+a, +cs}:
      +na = Nat.add(n, Code.size(a))
      %Equal.sym(U32, Tt.Code.next(a, U.U(n)), U.U(na), code.next.size(a, n)) :
        {Tt.Code.next(cs, _) == U.U(Nat.add(n, Nat.add(Code.size(a), Code.size(cs)))) : U32}
      %K.add.assoc(n, Code.size(a), Code.size(cs)) : {Tt.Code.next(cs, U.U(na)) == U.U(_) : U32}
      code.next.size(cs, na)

def u32.c120() -> {U.U(120n) == 120 : U32}:
  {==}

def shader.end.size(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) ->
  {Rw.Shader.end(a, t, b, c, 120) == U.U(Shader.size(a, t, b, c)) : U32}:
  +h = Nat.add(121n, Code.size(a))
  +y = Nat.add(4n+h, Exp.size(t))
  +nb : Nat = 1n+y
  +nc = Nat.add(nb, Code.size(b))
  %u32.c120() : {Tt.Code.next(c, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(Tt.Code.next(a, U32.inc(_)), 4))))) == U.U(Shader.size(a, t, b, c)) : U32}
  %Equal.sym(U32, Tt.Code.next(a, U.U(121n)), U.U(h), code.next.size(a, 121n)) :
    {Tt.Code.next(c, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(_, 4))))) == U.U(Shader.size(a, t, b, c)) : U32}
  %Equal.sym(U32, U32.add(U.U(h), 4), U.U(4n+h), u32.add4(h)) :
    {Tt.Code.next(c, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, _)))) == U.U(Shader.size(a, t, b, c)) : U32}
  %Equal.sym(U32, Tt.Exp.next(t, U.U(4n+h)), U.U(y), exp.next.size(t, 4n+h)) :
    {Tt.Code.next(c, Tt.Code.next(b, U32.inc(_))) == U.U(Shader.size(a, t, b, c)) : U32}
  %Equal.sym(U32, Tt.Code.next(b, U.U(nb)), U.U(nc), code.next.size(b, nb)) :
    {Tt.Code.next(c, _) == U.U(Shader.size(a, t, b, c)) : U32}
  %Equal.sym(Nat, Shader.size(a, t, b, c), Nat.add(nc, Code.size(c)), eq.k.op(5n, 121n, Code.size(a), Exp.size(t), Code.size(b), Code.size(c))) :
    {Tt.Code.next(c, U.U(nc)) == U.U(_) : U32}
  code.next.size(c, nc)

# Computing the exact bound of the machine shader in chunks
# ---------------------------------------------------------

def code.size.seq(c: Sh.Code, +k: Sh.Code) -> {Code.size(Ks.Seq(c, k)) == Nat.add(Code.size(c), Code.size(k)) : Nat}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{_, +e, +d}:
      %Equal.sym(Nat, Code.size(Ks.Seq(d, k)), Nat.add(Code.size(d), Code.size(k)), code.size.seq(d, k)) :
        {Nat.add(Exp.size(e), _) == Nat.add(Nat.add(Exp.size(e), Code.size(d)), Code.size(k)) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(Exp.size(e), Code.size(d)), Code.size(k)), Nat.add(Exp.size(e), Nat.add(Code.size(d), Code.size(k))), K.add.assoc(Exp.size(e), Code.size(d), Code.size(k)))
    case Sh.Code.put{_, +i, +e, +d}:
      %Equal.sym(Nat, Code.size(Ks.Seq(d, k)), Nat.add(Code.size(d), Code.size(k)), code.size.seq(d, k)) :
        {Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+_)) == Nat.add(Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d))), Code.size(k)) : Nat}
      %K.add.assoc(Exp.size(e), 1n+Code.size(d), Code.size(k)) :
        {Nat.add(Exp.size(i), _) == Nat.add(Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d))), Code.size(k)) : Nat}
      %K.add.assoc(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)), Code.size(k)) :
        {_ == Nat.add(Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d))), Code.size(k)) : Nat}
      {==}
    case Sh.Code.if{+t, +a, +b, +d}:
      %Equal.sym(Nat, Code.size(Ks.Seq(d, k)), Nat.add(Code.size(d), Code.size(k)), code.size.seq(d, k)) :
        {Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), _))) == Nat.add(Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d)))), Code.size(k)) : Nat}
      %K.add.assoc(Code.size(b), Code.size(d), Code.size(k)) :
        {Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), _)) == Nat.add(Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d)))), Code.size(k)) : Nat}
      %K.add.assoc(Code.size(a), Nat.add(Code.size(b), Code.size(d)), Code.size(k)) :
        {Nat.add(Exp.size(t), 4n+_) == Nat.add(Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d)))), Code.size(k)) : Nat}
      %K.add.assoc(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d))), Code.size(k)) :
        {_ == Nat.add(Nat.add(Exp.size(t), 4n+Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d)))), Code.size(k)) : Nat}
      {==}
    case Sh.Code.switch{+e, +cs, +d}:
      %Equal.sym(Nat, Code.size(Ks.Seq(d, k)), Nat.add(Code.size(d), Code.size(k)), code.size.seq(d, k)) :
        {Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), _))) == Nat.add(Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)))), Code.size(k)) : Nat}
      %K.add.assoc(Code.size(cs), Code.size(d), Code.size(k)) :
        {Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), _)) == Nat.add(Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)))), Code.size(k)) : Nat}
      %K.add.assoc(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)), Code.size(k)) :
        {Nat.add(Exp.size(e), 1n+_) == Nat.add(Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)))), Code.size(k)) : Nat}
      %K.add.assoc(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d))), Code.size(k)) :
        {_ == Nat.add(Nat.add(Exp.size(e), 1n+Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)))), Code.size(k)) : Nat}
      {==}
    case Sh.Code.case{+a, +cs}:
      %Equal.sym(Nat, Code.size(Ks.Seq(cs, k)), Nat.add(Code.size(cs), Code.size(k)), code.size.seq(cs, k)) :
        {Nat.add(Code.size(a), _) == Nat.add(Nat.add(Code.size(a), Code.size(cs)), Code.size(k)) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(Code.size(a), Code.size(cs)), Code.size(k)), Nat.add(Code.size(a), Nat.add(Code.size(cs), Code.size(k))), K.add.assoc(Code.size(a), Code.size(cs), Code.size(k)))

def code.size.cases.app(xs: List<&2, Ma.Op>, +ys: List<&2, Ma.Op>) ->
  {Code.size(Ma.Ops.cases(List.append(&2, Ma.Op, xs, ys))) == Nat.add(Code.size(Ma.Ops.cases(xs)), Code.size(Ma.Ops.cases(ys))) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}:
      %Equal.sym(Nat, Code.size(Ma.Ops.cases(List.append(&2, Ma.Op, rest, ys))), Nat.add(Code.size(Ma.Ops.cases(rest)), Code.size(Ma.Ops.cases(ys))), code.size.cases.app(rest, ys)) :
        {Nat.add(Code.size(Ma.Op.code(x)), _) == Nat.add(Nat.add(Code.size(Ma.Op.code(x)), Code.size(Ma.Ops.cases(rest))), Code.size(Ma.Ops.cases(ys))) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(Code.size(Ma.Op.code(x)), Code.size(Ma.Ops.cases(rest))), Code.size(Ma.Ops.cases(ys))),
        Nat.add(Code.size(Ma.Op.code(x)), Nat.add(Code.size(Ma.Ops.cases(rest)), Code.size(Ma.Ops.cases(ys)))),
        K.add.assoc(Code.size(Ma.Op.code(x)), Code.size(Ma.Ops.cases(rest)), Code.size(Ma.Ops.cases(ys))))

def cases.len.ops(xs: List<&2, Ma.Op>) -> {Cases.len(Ma.Ops.cases(xs)) == K.len(Ma.Op, xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{_, +rest}:
      %cases.len.ops(rest) : {1n+Cases.len(Ma.Ops.cases(rest)) == 1n+_ : Nat}
      {==}

def size.a() -> {Code.size(Ks.A(Ma.Machine.shader())) == 34n : Nat}: {==}
def size.t() -> {Exp.size(Ks.T(Ma.Machine.shader())) == 1n : Nat}: {==}
def size.z() -> {Code.size(Ks.Z(Ma.Machine.shader())) == 16n : Nat}: {==}
def size.turn.head() -> {Code.size(Ks.Turn.head()) == 140n : Nat}: {==}
def size.ops1() -> {Code.size(Ma.Ops.cases(Ks.Ops1())) == 116n : Nat}: {==}
def size.ops2() -> {Code.size(Ma.Ops.cases(Ks.Ops2())) == 201n : Nat}: {==}
def size.ops3() -> {Code.size(Ma.Ops.cases(Ks.Ops3())) == 117n : Nat}: {==}
def size.ops4() -> {Code.size(Ma.Ops.cases(Ks.Ops4())) == 238n : Nat}: {==}
def size.fadd() -> {Code.size(Ks.Fl.add()) == 300n : Nat}: {==}
def size.ftimes() -> {Code.size(Ks.Fl.times()) == 438n : Nat}: {==}
def size.froot() -> {Code.size(Ma.Float.root()) == 668n : Nat}: {==}
def size.frest() -> {Code.size(Ks.Fl.rest()) == 162n : Nat}: {==}
def size.fgive() -> {Code.size(Ma.Give()) == 0n : Nat}: {==}
def size.given() -> {Code.size(Ma.Given()) == 31n : Nat}: {==}
def size.tail() -> {Code.size(Ks.Turn.tail()) == 8n : Nat}: {==}

def size.ops.all() -> {Code.size(Ma.Ops.cases(Ma.Ops.all())) == 672n : Nat}:
  +o34 = List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4())
  +o234 = List.append(&2, Ma.Op, Ks.Ops2(), o34)
  +o1234 = List.append(&2, Ma.Op, Ks.Ops1(), o234)
  %Equal.sym(List<&2, Ma.Op>, Ma.Ops.all(), o1234, Ks.ops.split()) : {Code.size(Ma.Ops.cases(_)) == 672n : Nat}
  %Equal.sym(Nat, Code.size(Ma.Ops.cases(o1234)), Nat.add(Code.size(Ma.Ops.cases(Ks.Ops1())), Code.size(Ma.Ops.cases(o234))), code.size.cases.app(Ks.Ops1(), o234)) : {_ == 672n : Nat}
  %Equal.sym(Nat, Code.size(Ma.Ops.cases(o234)), Nat.add(Code.size(Ma.Ops.cases(Ks.Ops2())), Code.size(Ma.Ops.cases(o34))), code.size.cases.app(Ks.Ops2(), o34)) :
    {Nat.add(Code.size(Ma.Ops.cases(Ks.Ops1())), _) == 672n : Nat}
  %Equal.sym(Nat, Code.size(Ma.Ops.cases(o34)), Nat.add(Code.size(Ma.Ops.cases(Ks.Ops3())), Code.size(Ma.Ops.cases(Ks.Ops4()))), code.size.cases.app(Ks.Ops3(), Ks.Ops4())) :
    {Nat.add(Code.size(Ma.Ops.cases(Ks.Ops1())), Nat.add(Code.size(Ma.Ops.cases(Ks.Ops2())), _)) == 672n : Nat}
  add.eq(Code.size(Ma.Ops.cases(Ks.Ops1())), 116n, Nat.add(Code.size(Ma.Ops.cases(Ks.Ops2())), Nat.add(Code.size(Ma.Ops.cases(Ks.Ops3())), Code.size(Ma.Ops.cases(Ks.Ops4())))), 556n, size.ops1(),
    add.eq(Code.size(Ma.Ops.cases(Ks.Ops2())), 201n, Nat.add(Code.size(Ma.Ops.cases(Ks.Ops3())), Code.size(Ma.Ops.cases(Ks.Ops4()))), 355n, size.ops2(),
      add.eq(Code.size(Ma.Ops.cases(Ks.Ops3())), 117n, Code.size(Ma.Ops.cases(Ks.Ops4())), 238n, size.ops3(), size.ops4())))

def size.floats() -> {Code.size(Ma.Floats()) == 1592n : Nat}:
  +h3 : {Code.size(Ks.Fl.b3()) == 838n : Nat} =
    (%Equal.sym(Nat, Nat.add(Code.size(Ks.Fl.rest()), 0n), Code.size(Ks.Fl.rest()), K.add.zero(Code.size(Ks.Fl.rest()))) : {Nat.add(4n, 4n+Nat.add(Code.size(Ma.Float.root()), _)) == 838n : Nat};
     %Equal.sym(Nat, Code.size(Ma.Float.root()), 668n, size.froot()) : {Nat.add(4n, 4n+Nat.add(_, Code.size(Ks.Fl.rest()))) == 838n : Nat};
     %Equal.sym(Nat, Code.size(Ks.Fl.rest()), 162n, size.frest()) : {Nat.add(4n, 4n+Nat.add(668n, _)) == 838n : Nat}; {==})
  +h2 : {Code.size(Ks.Fl.b2()) == 1284n : Nat} =
    (%Equal.sym(Nat, Nat.add(Code.size(Ks.Fl.b3()), 0n), Code.size(Ks.Fl.b3()), K.add.zero(Code.size(Ks.Fl.b3()))) : {Nat.add(4n, 4n+Nat.add(Code.size(Ks.Fl.times()), _)) == 1284n : Nat};
     %Equal.sym(Nat, Code.size(Ks.Fl.times()), 438n, size.ftimes()) : {Nat.add(4n, 4n+Nat.add(_, Code.size(Ks.Fl.b3()))) == 1284n : Nat};
     %Equal.sym(Nat, Code.size(Ks.Fl.b3()), 838n, h3) : {Nat.add(4n, 4n+Nat.add(438n, _)) == 1284n : Nat}; {==})
  %Equal.sym(Sh.Code, Ma.Floats(), Sh.Code.if{Ma.Until(1), Ks.Fl.add(), Ks.Fl.b2(), Ma.Give()}, Ks.floats.eq()) : {Code.size(_) == 1592n : Nat}
  %Equal.sym(Nat, Code.size(Ks.Fl.add()), 300n, size.fadd()) : {Nat.add(4n, 4n+Nat.add(_, Nat.add(Code.size(Ks.Fl.b2()), Code.size(Ma.Give())))) == 1592n : Nat}
  %Equal.sym(Nat, Code.size(Ks.Fl.b2()), 1284n, h2) : {Nat.add(4n, 4n+Nat.add(300n, Nat.add(_, Code.size(Ma.Give())))) == 1592n : Nat}
  %Equal.sym(Nat, Code.size(Ma.Give()), 0n, size.fgive()) : {Nat.add(4n, 4n+Nat.add(300n, Nat.add(1284n, _))) == 1592n : Nat}
  {==}

def size.tested() -> {Code.size(Ma.Tested(Ks.Turn.tail())) == 1659n : Nat}:
  +b2 : Sh.Code = Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()}
  +hb2 : {Code.size(b2) == 1631n : Nat} =
    (%Equal.sym(Nat, Code.size(Ma.Floats()), 1592n, size.floats()) : {Nat.add(4n, 4n+Nat.add(0n, Nat.add(_, Code.size(Ma.Given())))) == 1631n : Nat};
     %Equal.sym(Nat, Code.size(Ma.Given()), 31n, size.given()) : {Nat.add(4n, 4n+Nat.add(0n, Nat.add(1592n, _))) == 1631n : Nat}; {==})
  %Equal.sym(Sh.Code, Ma.Tested(Ks.Turn.tail()), Sh.Code.if{Ks.Tested.e1(), Ks.Tested.b1(), b2, Ks.Turn.tail()}, Ks.tested.eq()) : {Code.size(_) == 1659n : Nat}
  %Equal.sym(Nat, Code.size(b2), 1631n, hb2) : {Nat.add(4n, 4n+Nat.add(12n, Nat.add(_, Code.size(Ks.Turn.tail())))) == 1659n : Nat}
  %Equal.sym(Nat, Code.size(Ks.Turn.tail()), 8n, size.tail()) : {Nat.add(4n, 4n+Nat.add(12n, Nat.add(1631n, _))) == 1659n : Nat}
  {==}

def size.turn() -> {Code.size(Ma.Turn()) == 2545n : Nat}:
  +hlen : {Cases.len(Ma.Ops.cases(Ma.Ops.all())) == 71n : Nat} =
    Equal.trans(Nat, Cases.len(Ma.Ops.cases(Ma.Ops.all())), K.len(Ma.Op, Ma.Ops.all()), 71n, cases.len.ops(Ma.Ops.all()), Rw.ops.all.len())
  +hsw : {Code.size(Ks.Turn.sw()) == 2405n : Nat} =
    (%Equal.sym(Sh.Code, Ks.Turn.sw(), Sh.Code.switch{Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(Ks.Turn.tail())}, Ks.turn.sw.eq()) : {Code.size(_) == 2405n : Nat};
     %Equal.sym(Nat, Cases.len(Ma.Ops.cases(Ma.Ops.all())), 71n, hlen) : {Nat.add(2n, 1n+Nat.add(_, Nat.add(Code.size(Ma.Ops.cases(Ma.Ops.all())), Code.size(Ma.Tested(Ks.Turn.tail()))))) == 2405n : Nat};
     %Equal.sym(Nat, Code.size(Ma.Ops.cases(Ma.Ops.all())), 672n, size.ops.all()) : {Nat.add(2n, 1n+Nat.add(71n, Nat.add(_, Code.size(Ma.Tested(Ks.Turn.tail()))))) == 2405n : Nat};
     %Equal.sym(Nat, Code.size(Ma.Tested(Ks.Turn.tail())), 1659n, size.tested()) : {Nat.add(2n, 1n+Nat.add(71n, Nat.add(672n, _))) == 2405n : Nat}; {==})
  %Equal.sym(Sh.Code, Ma.Turn(), Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), Ks.turn.split()) : {Code.size(_) == 2545n : Nat}
  %Equal.sym(Nat, Code.size(Ks.Seq(Ks.Turn.head(), Ks.Turn.sw())), Nat.add(Code.size(Ks.Turn.head()), Code.size(Ks.Turn.sw())), code.size.seq(Ks.Turn.head(), Ks.Turn.sw())) : {_ == 2545n : Nat}
  add.eq(Code.size(Ks.Turn.head()), 140n, Code.size(Ks.Turn.sw()), 2405n, size.turn.head(), hsw)

def BoundNat() -> Nat:
  Nat.add(121n, Nat.add(34n, 5n+Nat.add(1n, Nat.add(2545n, 16n))))

def bound.nat.eq() -> {BoundNat() == Nat.add(177n, 2545n) : Nat}:
  %K.add.assoc(161n, 16n, 2545n) : {Nat.add(161n, Nat.add(2545n, 16n)) == _ : Nat}
  %K.add.comm(2545n, 16n) : {Nat.add(161n, Nat.add(2545n, 16n)) == Nat.add(161n, _) : Nat}
  {==}

def shader.size.machine() -> {Shader.size(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader())) == BoundNat() : Nat}:
  %Equal.sym(Nat, Code.size(Ks.A(Ma.Machine.shader())), 34n, size.a()) : {Nat.add(121n, Nat.add(_, 5n+Nat.add(Exp.size(Ks.T(Ma.Machine.shader())), Nat.add(Code.size(Ma.Turn()), Code.size(Ks.Z(Ma.Machine.shader())))))) == BoundNat() : Nat}
  %Equal.sym(Nat, Exp.size(Ks.T(Ma.Machine.shader())), 1n, size.t()) : {Nat.add(121n, Nat.add(34n, 5n+Nat.add(_, Nat.add(Code.size(Ma.Turn()), Code.size(Ks.Z(Ma.Machine.shader())))))) == BoundNat() : Nat}
  %Equal.sym(Nat, Code.size(Ma.Turn()), 2545n, size.turn()) : {Nat.add(121n, Nat.add(34n, 5n+Nat.add(1n, Nat.add(_, Code.size(Ks.Z(Ma.Machine.shader())))))) == BoundNat() : Nat}
  %Equal.sym(Nat, Code.size(Ks.Z(Ma.Machine.shader())), 16n, size.z()) : {Nat.add(121n, Nat.add(34n, 5n+Nat.add(1n, Nat.add(2545n, _)))) == BoundNat() : Nat}
  {==}

def u32.sum(+a: Nat, +b: Nat, +va: U32, +vb: U32, ha: {U.U(a) == va : U32}, hb: {U.U(b) == vb : U32}) ->
  {U.U(Nat.add(a, b)) == U32.add(va, vb) : U32}:
  %ha : {U.U(Nat.add(a, b)) == U32.add(_, vb) : U32}
  %hb : {U.U(Nat.add(a, b)) == U32.add(U.U(a), _) : U32}
  Equal.sym(U32, U32.add(U.U(a), U.U(b)), U.U(Nat.add(a, b)), U.add(a, b))

def bound.u32() -> {U.U(BoundNat()) == 2722 : U32}:
  +u1000 = u32.sum(500n, 500n, 500, 500, {==}, {==})
  +u2000 = u32.sum(Nat.add(500n, 500n), Nat.add(500n, 500n), 1000, 1000, u1000, u1000)
  +u2545 : {U.U(2545n) == 2545 : U32} = u32.sum(Nat.add(Nat.add(500n, 500n), Nat.add(500n, 500n)), 545n, 2000, 545, u2000, {==})
  %Equal.sym(Nat, BoundNat(), Nat.add(177n, 2545n), bound.nat.eq()) : {U.U(_) == 2722 : U32}
  u32.sum(177n, 2545n, 177, 2545, {==}, u2545)

def bound.fits() -> {N.fits(32n, BoundNat()) == True{} : Bool}:
  +f1000 = U.fits.sum(500n, 500n, 10n, {==}, {==})
  +f2000 = U.fits.sum(Nat.add(500n, 500n), Nat.add(500n, 500n), 11n, f1000, f1000)
  +f2545 : {N.fits(13n, 2545n) == True{} : Bool} = U.fits.sum(Nat.add(Nat.add(500n, 500n), Nat.add(500n, 500n)), 545n, 12n, f2000, N.fits.more(10n, 2n, 545n, {==}))
  +f2722 = U.fits.sum(177n, 2545n, 13n, N.fits.more(10n, 3n, 177n, {==}), f2545)
  %Equal.sym(Nat, BoundNat(), Nat.add(177n, 2545n), bound.nat.eq()) : {N.fits(32n, _) == True{} : Bool}
  N.fits.more(14n, 18n, Nat.add(177n, 2545n), f2722)

def bound.lt.limit() -> {U32.is_lt(2722, 4194304) == True{} : Bool}:
  {==}

# Part 1: Order.go on Shader.raws (via deterministic OpcTree)
# -----------------------------------------------------------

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
  %Equal.sym(Bool, U32.is_lt(0, U.U(m)), True{}, u32.lt.true(0n, m, U321.zero.fits(), fm, hpos)) :
    {Bool.pick(Maybe<&2, Va.Order>, _ && U32.is_lt(U.U(m), U.U(bound)),
      Maybe.map(&2, Tr.Tree<Sx.Opc>, Va.Order, tr => Va.Order{part, tr}, Tr.Tree.add(Sx.Opc, t, U.U(m), o)), None{}) ==
     Some{Va.Order{part, Tr.Tree.set(Sx.Opc, t, U.U(m), o)}} : Maybe<&2, Va.Order>}
  %Equal.sym(Bool, U32.is_lt(U.U(m), U.U(bound)), True{}, u32.lt.true(m, bound, fm, fb, hlt)) :
    {Bool.pick(Maybe<&2, Va.Order>, _,
      Maybe.map(&2, Tr.Tree<Sx.Opc>, Va.Order, tr => Va.Order{part, tr}, Tr.Tree.add(Sx.Opc, t, U.U(m), o)), None{}) ==
     Some{Va.Order{part, Tr.Tree.set(Sx.Opc, t, U.U(m), o)}} : Maybe<&2, Va.Order>}
  %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t, U.U(m)), None{}, hfree) :
    {Maybe.map(&2, Tr.Tree<Sx.Opc>, Va.Order, tr => Va.Order{part, tr}, Tr.Tree.add.if(Sx.Opc, Maybe.is_some(&2, Sx.Opc, _), t, U.U(m), o)) ==
     Some{Va.Order{part, Tr.Tree.set(Sx.Opc, t, U.U(m), o)}} : Maybe<&2, Va.Order>}
  {==}

def le.a(+a: Nat, +b: Nat, +c: Nat, +h: {Nat.is_le(Nat.add(a, b), c) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  K.le.trans(a, Nat.add(a, b), c, K.le.add(a, b), h)

def pos.a(+a: Nat, +b: Nat, +h: {Nat.is_lt(0n, a) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.add(a, b)) == True{} : Bool}:
  K.lt.le.lt(0n, a, Nat.add(a, b), h, K.le.add(a, b))

def order.go.made(+rest: List<&2, De.Raw>, +t: Tr.Tree<Sx.Opc>, +m: Nat, +o: Sx.Opc, +bound: Nat, +part: U32, +goal: Maybe<&2, Va.Order>,
  +hpos: {Nat.is_lt(0n, m) == True{} : Bool}, +hlt: {Nat.is_lt(m, bound) == True{} : Bool},
  +fb: {N.fits(32n, bound) == True{} : Bool}, hfree: {Tr.Tree.get(Sx.Opc, t, U.U(m)) == None{} : Maybe<&2, Sx.Opc>},
  cont: {Va.Order.go(rest, Some{Va.Order{part, Tr.Tree.set(Sx.Opc, t, U.U(m), o)}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}) ->
  {Va.Order.go(rest, Va.Order.made(t, U.U(m), o, U.U(bound), part), U.U(bound)) == goal : Maybe<&2, Va.Order>}:
  %Equal.sym(Maybe<&2, Va.Order>, Va.Order.made(t, U.U(m), o, U.U(bound), part), Some{Va.Order{part, Tr.Tree.set(Sx.Opc, t, U.U(m), o)}},
    order.add.step(t, m, o, bound, part, hpos, hlt, fb, hfree)) : {Va.Order.go(rest, _, U.U(bound)) == goal : Maybe<&2, Va.Order>}
  cont

def order.go.res2(+o: Sx.Opc, +ty: U32, +m: Nat, +more: List<&2, U32>, +rest: List<&2, De.Raw>, +t: Tr.Tree<Sx.Opc>, +bound: Nat, +goal: Maybe<&2, Va.Order>,
  +hseat: {Va.Opc.seat(o) == Some{Va.Seat{9, 2}} : Maybe<&2, Va.Seat>},
  +hpos: {Nat.is_lt(0n, m) == True{} : Bool}, +hlt: {Nat.is_lt(m, bound) == True{} : Bool},
  +fb: {N.fits(32n, bound) == True{} : Bool}, hfree: {Tr.Tree.get(Sx.Opc, t, U.U(m)) == None{} : Maybe<&2, Sx.Opc>},
  cont: {Va.Order.go(rest, Some{Va.Order{9, Tr.Tree.set(Sx.Opc, t, U.U(m), o)}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}) ->
  {Va.Order.go(Con{De.Raw{o, Con{ty, Con{U.U(m), more}}}, rest}, Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}:
  %Equal.sym(Maybe<&2, Va.Seat>, Va.Opc.seat(o), Some{Va.Seat{9, 2}}, hseat) :
    {Va.Order.go(rest, Maybe.bind(&2, Va.Seat, Va.Order, _, e => Va.Order.step(Va.Order{9, t}, De.Raw{o, Con{ty, Con{U.U(m), more}}}, e, U.U(bound))), U.U(bound)) == goal : Maybe<&2, Va.Order>}
  order.go.made(rest, t, m, o, bound, 9, goal, hpos, hlt, fb, hfree, cont)

def Raw.if(+e: Sh.Exp, a: Sh.Code, b: Sh.Code, d: Sh.Code, +ids: Sh.Ids, +n: U32, +m: U32, +j: U32, rest: List<&2, De.Raw>,
  +l: U32, +l1: U32, +l2: U32, +l3: U32, na: U32, nb: U32, nd: U32) -> List<&2, De.Raw>:
  Rw.Exp.raws(e, ids, n, Con{Rw.Test.raw(Tt.Exp.id(e, ids, n), ids, l3),
    Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]}, Con{De.Raw{Sx.Opc.BranchConditional{}, [l3, l1, l2]},
    Con{De.Raw{Sx.Opc.Label{}, [l1]}, Rw.Code.raws(a, ids, na, m, j,
      Con{De.Raw{Sx.Opc.Branch{}, [l]}, Con{De.Raw{Sx.Opc.Label{}, [l2]}, Rw.Code.raws(b, ids, nb, m, j,
        Con{De.Raw{Sx.Opc.Branch{}, [l]}, Con{De.Raw{Sx.Opc.Label{}, [l]}, Rw.Code.raws(d, ids, nd, m, j, rest)}})}})}}}})

def Raw.switch(+e: Sh.Exp, +cs: Sh.Code, d: Sh.Code, +ids: Sh.Ids, +n: U32, m: U32, j: U32, rest: List<&2, De.Raw>,
  +l: U32, na: U32, nd: U32) -> List<&2, De.Raw>:
  Rw.Exp.raws(e, ids, n, Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]}, Con{De.Raw{Sx.Opc.Switch{}, Con{Tt.Exp.id(e, ids, n), Con{l, Sh.Cases.words(cs, 0, l)}}},
    Rw.Code.raws(cs, ids, na, l, l, Con{De.Raw{Sx.Opc.Label{}, [l]}, Rw.Code.raws(d, ids, nd, m, j, rest)})}})

def Raw.loop(+h: U32, +t: Sh.Exp, b: Sh.Code, c: Sh.Code, +ids: Sh.Ids, rest: List<&2, De.Raw>,
  +h1: U32, +h2: U32, +h3: U32, +nt: U32, +y: U32, nb: U32, nc: U32) -> List<&2, De.Raw>:
  Con{De.Raw{Sx.Opc.Branch{}, [h]}, Con{De.Raw{Sx.Opc.Label{}, [h]}, Rw.Exp.raws(t, ids, nt,
    Con{Rw.Test.raw(Tt.Exp.id(t, ids, nt), ids, y), Con{De.Raw{Sx.Opc.LoopMerge{}, [h3, h2, 0]},
    Con{De.Raw{Sx.Opc.BranchConditional{}, [y, h1, h3]}, Con{De.Raw{Sx.Opc.Label{}, [h1]}, Rw.Code.raws(b, ids, nb, 0, 0,
      Con{De.Raw{Sx.Opc.Branch{}, [h2]}, Con{De.Raw{Sx.Opc.Label{}, [h2]}, Con{De.Raw{Sx.Opc.Branch{}, [h]},
      Con{De.Raw{Sx.Opc.Label{}, [h3]}, Rw.Code.raws(c, ids, nc, 0, 0, Con{De.Raw{Sx.Opc.Return{}, Nil{}}, Con{De.Raw{Sx.Opc.FunctionEnd{}, Nil{}}, rest}})}}}})}}}})}}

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
    case Nil{}: t
    case Con{_, more}: OpcTree.consts(more, 1n+n, Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Constant{}))

def OpcTree.globals(t: Tr.Tree<Sx.Opc>) -> Tr.Tree<Sx.Opc>:
  t1 = Tr.Tree.set(Sx.Opc, t, 12, Sx.Opc.Variable{})
  t2 = Tr.Tree.set(Sx.Opc, t1, 14, Sx.Opc.Variable{})
  t3 = Tr.Tree.set(Sx.Opc, t2, 15, Sx.Opc.Variable{})
  t4 = Tr.Tree.set(Sx.Opc, t3, 16, Sx.Opc.Variable{})
  Tr.Tree.set(Sx.Opc, t4, 17, Sx.Opc.Variable{})

def OpcTree.vars(m: Nat, +n: Nat, t: Tr.Tree<Sx.Opc>) -> Tr.Tree<Sx.Opc>:
  match m:
    case 0n: t
    case 1n+p: OpcTree.vars(p, 1n+n, Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Variable{}))

def OpcTree.bin(is_test: Bool, opc: Sx.Opc, +u: Nat, t: Tr.Tree<Sx.Opc>) -> Tr.Tree<Sx.Opc>:
  match is_test:
    case True{}: Tr.Tree.set(Sx.Opc, Tr.Tree.set(Sx.Opc, t, U.U(u), opc), U.U(1n+u), Sx.Opc.Select{})
    case False{}: Tr.Tree.set(Sx.Opc, t, U.U(u), opc)

def OpcTree.exp(e: Sh.Exp, +n: Nat, t: Tr.Tree<Sx.Opc>) -> Tr.Tree<Sx.Opc>:
  match e:
    case Sh.Exp.k{_}: t
    case Sh.Exp.var{_}: Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Load{})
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
    case Sh.Code.end{}: t
    case Sh.Code.set{_, +e, d}: OpcTree.code(d, Nat.add(n, Exp.size(e)), j, OpcTree.exp(e, n, t))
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

# Outside-interval preservation for OpcTree (unified below/above via Out + CPS)
# -----------------------------------------------------------------------------

def Out(above: Bool, lo: Nat, hi: Nat, k: Nat) -> Bool:
  match above:
    case False{}: Nat.is_lt(k, lo)
    case True{}: Nat.is_le(hi, k)

def out.sub(above: Bool, +lo: Nat, +hi: Nat, +lo1: Nat, +hi1: Nat, +k: Nat,
  +hlo: {Nat.is_le(lo, lo1) == True{} : Bool}, +hhi: {Nat.is_le(hi1, hi) == True{} : Bool},
  +ho: {Out(above, lo, hi, k) == True{} : Bool}) -> {Out(above, lo1, hi1, k) == True{} : Bool}:
  match above ho:
    case False{} +h: K.lt.le.lt(k, lo, lo1, h, hlo)
    case True{} +h: K.le.trans(hi1, hi, k, hhi, h)

def out.l(+above: Bool, +lo: Nat, +hi: Nat, +lo1: Nat, +k: Nat,
  +hlo: {Nat.is_le(lo, lo1) == True{} : Bool}, +ho: {Out(above, lo, hi, k) == True{} : Bool}) ->
  {Out(above, lo1, hi, k) == True{} : Bool}:
  out.sub(above, lo, hi, lo1, hi, k, hlo, K.le.refl(hi), ho)

def out.r(+above: Bool, +lo: Nat, +hi: Nat, +hi1: Nat, +k: Nat,
  +hhi: {Nat.is_le(hi1, hi) == True{} : Bool}, +ho: {Out(above, lo, hi, k) == True{} : Bool}) ->
  {Out(above, lo, hi1, k) == True{} : Bool}:
  out.sub(above, lo, hi, lo, hi1, k, K.le.refl(lo), hhi, ho)

def opc.set.ne(+t: Tr.Tree<Sx.Opc>, +m: Nat, +o: Sx.Opc, +k: Nat, +fm: {N.fits(32n, m) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  hne: {Nat.is_eq(k, m) == False{} : Bool}) -> {Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, t, U.U(m), o), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  T.other(Sx.Opc, U.U(k), U.U(m), o, t, Equal.trans(Bool, U32.is_eq(U.U(k), U.U(m)), Nat.is_eq(k, m), False{}, u32.eq.nat(k, m, fk, fm), hne))

def opc.set.lt(+t: Tr.Tree<Sx.Opc>, +m: Nat, +o: Sx.Opc, +k: Nat, +fm: {N.fits(32n, m) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  hlt: {Nat.is_lt(k, m) == True{} : Bool}) -> {Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, t, U.U(m), o), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  T.other(Sx.Opc, U.U(k), U.U(m), o, t, u32.ne.of.lt(k, m, fk, fm, hlt))

def opc.set.gt(+t: Tr.Tree<Sx.Opc>, +m: Nat, +o: Sx.Opc, +k: Nat, +fm: {N.fits(32n, m) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  hle: {Nat.is_le(1n+m, k) == True{} : Bool}) -> {Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, t, U.U(m), o), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  T.other(Sx.Opc, U.U(k), U.U(m), o, t, u32.ne.of.gt(k, m, fk, fm, K.le.lt(m, k, hle)))

def opc.set.out(above: Bool, +t: Tr.Tree<Sx.Opc>, +m: Nat, +o: Sx.Opc, +k: Nat, +g: Maybe<&2, Sx.Opc>,
  +fm: {N.fits(32n, m) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +ho: {Out(above, m, 1n+m, k) == True{} : Bool},
  cont: {Tr.Tree.get(Sx.Opc, t, U.U(k)) == g : Maybe<&2, Sx.Opc>}) ->
  {Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, t, U.U(m), o), U.U(k)) == g : Maybe<&2, Sx.Opc>}:
  match above ho:
    case False{} +h:
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, t, U.U(m), o), U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)), g, opc.set.lt(t, m, o, k, fm, fk, h), cont)
    case True{} +h:
      Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, t, U.U(m), o), U.U(k)), Tr.Tree.get(Sx.Opc, t, U.U(k)), g, opc.set.gt(t, m, o, k, fm, fk, h), cont)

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
  opc.set.out(True{}, t10, 11n, Sx.Opc.TypeFunction{}, k, None{}, {==}, fk, h12,
    opc.set.out(True{}, t9, 10n, Sx.Opc.TypePointer{}, k, None{}, {==}, fk, K.le.trans(11n, 12n, k, {==}, h12),
      opc.set.out(True{}, t8, 9n, Sx.Opc.TypePointer{}, k, None{}, {==}, fk, K.le.trans(10n, 12n, k, {==}, h12),
        opc.set.out(True{}, t7, 8n, Sx.Opc.TypePointer{}, k, None{}, {==}, fk, K.le.trans(9n, 12n, k, {==}, h12),
          opc.set.out(True{}, t6, 7n, Sx.Opc.TypePointer{}, k, None{}, {==}, fk, K.le.trans(8n, 12n, k, {==}, h12),
            opc.set.out(True{}, t5, 6n, Sx.Opc.TypeStruct{}, k, None{}, {==}, fk, K.le.trans(7n, 12n, k, {==}, h12),
              opc.set.out(True{}, t4, 5n, Sx.Opc.TypeRuntimeArray{}, k, None{}, {==}, fk, K.le.trans(6n, 12n, k, {==}, h12),
                opc.set.out(True{}, t3, 4n, Sx.Opc.TypeVector{}, k, None{}, {==}, fk, K.le.trans(5n, 12n, k, {==}, h12),
                  opc.set.out(True{}, t2, 3n, Sx.Opc.TypeInt{}, k, None{}, {==}, fk, K.le.trans(4n, 12n, k, {==}, h12),
                    opc.set.out(True{}, t1, 2n, Sx.Opc.TypeBool{}, k, None{}, {==}, fk, K.le.trans(3n, 12n, k, {==}, h12),
                      opc.set.out(True{}, Tr.Tree.none{}, 1n, Sx.Opc.TypeVoid{}, k, None{}, {==}, fk, K.le.trans(2n, 12n, k, {==}, h12),
                        T.none(Sx.Opc, U.U(k)))))))))))))

def opc.consts.out(ks: List<&2, U32>, +above: Bool, +n: Nat, +t: Tr.Tree<Sx.Opc>, +k: Nat, +g: Maybe<&2, Sx.Opc>,
  +fh: {N.fits(32n, Nat.add(n, K.len(U32, ks))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +ho: {Out(above, n, Nat.add(n, K.len(U32, ks)), k) == True{} : Bool},
  cont: {Tr.Tree.get(Sx.Opc, t, U.U(k)) == g : Maybe<&2, Sx.Opc>}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.consts(ks, n, t), U.U(k)) == g : Maybe<&2, Sx.Opc>}:
  match ks fh ho:
    case Nil{} _ _: cont
    case Con{_, +more} +fh0 +ho0:
      +fn = fits.a(n, 1n+K.len(U32, more), fh0)
      +fh2 : {N.fits(32n, Nat.add(1n+n, K.len(U32, more))) == True{} : Bool} = (%K.add.succ(n, K.len(U32, more)) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +ho1 : {Out(above, n, Nat.add(1n+n, K.len(U32, more)), k) == True{} : Bool} = (%K.add.succ(n, K.len(U32, more)) : {Out(above, n, _, k) == True{} : Bool}; ho0)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Constant{})
      opc.consts.out(more, above, 1n+n, t1, k, g, fh2, fk, out.l(above, n, Nat.add(1n+n, K.len(U32, more)), 1n+n, k, le.s(n), ho1),
        opc.set.out(above, t, n, Sx.Opc.Constant{}, k, g, fn, fk, out.r(above, n, Nat.add(1n+n, K.len(U32, more)), 1n+n, k, K.le.add(1n+n, K.len(U32, more)), ho1), cont))

def opc.vars.out(m: Nat, +above: Bool, +n: Nat, +t: Tr.Tree<Sx.Opc>, +k: Nat, +g: Maybe<&2, Sx.Opc>,
  +fh: {N.fits(32n, Nat.add(n, m)) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +ho: {Out(above, n, Nat.add(n, m), k) == True{} : Bool},
  cont: {Tr.Tree.get(Sx.Opc, t, U.U(k)) == g : Maybe<&2, Sx.Opc>}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.vars(m, n, t), U.U(k)) == g : Maybe<&2, Sx.Opc>}:
  match m fh ho:
    case 0n _ _: cont
    case 1n++p +fh0 +ho0:
      +fn = fits.a(n, 1n+p, fh0)
      +fh2 : {N.fits(32n, Nat.add(1n+n, p)) == True{} : Bool} = (%K.add.succ(n, p) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +ho1 : {Out(above, n, Nat.add(1n+n, p), k) == True{} : Bool} = (%K.add.succ(n, p) : {Out(above, n, _, k) == True{} : Bool}; ho0)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Variable{})
      opc.vars.out(p, above, 1n+n, t1, k, g, fh2, fk, out.l(above, n, Nat.add(1n+n, p), 1n+n, k, le.s(n), ho1),
        opc.set.out(above, t, n, Sx.Opc.Variable{}, k, g, fn, fk, out.r(above, n, Nat.add(1n+n, p), 1n+n, k, K.le.add(1n+n, p), ho1), cont))

def opc.bin.out(is_test: Bool, +above: Bool, +opc: Sx.Opc, +u: Nat, +t: Tr.Tree<Sx.Opc>, +k: Nat, +g: Maybe<&2, Sx.Opc>,
  +fh: {N.fits(32n, Nat.add(u, Bin.size(is_test))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +ho: {Out(above, u, Nat.add(u, Bin.size(is_test)), k) == True{} : Bool},
  cont: {Tr.Tree.get(Sx.Opc, t, U.U(k)) == g : Maybe<&2, Sx.Opc>}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.bin(is_test, opc, u, t), U.U(k)) == g : Maybe<&2, Sx.Opc>}:
  match is_test fh ho:
    case True{} +fh0 +ho0:
      +fh2 : {N.fits(32n, 2n+u) == True{} : Bool} = (%nat.add2(u) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +ho2 : {Out(above, u, 2n+u, k) == True{} : Bool} = (%nat.add2(u) : {Out(above, u, _, k) == True{} : Bool}; ho0)
      +fu1 = fits.p(1n+u, fh2)
      +fu = fits.p(u, fu1)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(u), opc)
      opc.set.out(above, t1, 1n+u, Sx.Opc.Select{}, k, g, fu1, fk, out.l(above, u, 2n+u, 1n+u, k, le.s(u), ho2),
        opc.set.out(above, t, u, opc, k, g, fu, fk, out.r(above, u, 2n+u, 1n+u, k, le.s(1n+u), ho2), cont))
    case False{} +fh0 +ho0:
      +fu = fits.a(u, 1n, fh0)
      +ho1 : {Out(above, u, 1n+u, k) == True{} : Bool} = (%nat.add1(u) : {Out(above, u, _, k) == True{} : Bool}; ho0)
      opc.set.out(above, t, u, opc, k, g, fu, fk, ho1, cont)

def opc.exp.out(e: Sh.Exp, +above: Bool, +n: Nat, +t: Tr.Tree<Sx.Opc>, +k: Nat, +g: Maybe<&2, Sx.Opc>,
  +fh: {N.fits(32n, Nat.add(n, Exp.size(e))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +ho: {Out(above, n, Nat.add(n, Exp.size(e)), k) == True{} : Bool},
  cont: {Tr.Tree.get(Sx.Opc, t, U.U(k)) == g : Maybe<&2, Sx.Opc>}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.exp(e, n, t), U.U(k)) == g : Maybe<&2, Sx.Opc>}:
  match e fh ho:
    case Sh.Exp.k{_} _ _: cont
    case Sh.Exp.var{_} +fh0 +ho0:
      +ho1 : {Out(above, n, 1n+n, k) == True{} : Bool} = (%nat.add1(n) : {Out(above, n, _, k) == True{} : Bool}; ho0)
      opc.set.out(above, t, n, Sx.Opc.Load{}, k, g, fits.a(n, 1n, fh0), fk, ho1, cont)
    case Sh.Exp.at{_, +i} +fh0 +ho0:
      +j = Nat.add(n, Exp.size(i))
      +eq2 = add.k(2n, n, Exp.size(i))
      +fh2 : {N.fits(32n, 2n+j) == True{} : Bool} = (%eq2 : {N.fits(32n, _) == True{} : Bool}; fh0)
      +ho2 : {Out(above, n, 2n+j, k) == True{} : Bool} = (%eq2 : {Out(above, n, _, k) == True{} : Bool}; ho0)
      +fj1 = fits.p(1n+j, fh2)
      +fj = fits.p(j, fj1)
      +ho1 = out.r(above, n, 2n+j, 1n+j, k, le.s(1n+j), ho2)
      +ti = OpcTree.exp(i, n, t)
      +ta = Tr.Tree.set(Sx.Opc, ti, U.U(j), Sx.Opc.AccessChain{})
      opc.set.out(above, ta, 1n+j, Sx.Opc.Load{}, k, g, fj1, fk, out.l(above, n, 2n+j, 1n+j, k, K.le.succ(n, j, K.le.add(n, Exp.size(i))), ho2),
        opc.set.out(above, ti, j, Sx.Opc.AccessChain{}, k, g, fj, fk, out.l(above, n, 1n+j, j, k, K.le.add(n, Exp.size(i)), ho1),
          opc.exp.out(i, above, n, t, k, g, fj, fk, out.r(above, n, 1n+j, j, k, le.s(j), ho1), cont)))
    case Sh.Exp.op{+o, +x, +y} +fh0 +ho0:
      +jx = Nat.add(n, Exp.size(x))
      +u = Nat.add(jx, Exp.size(y))
      +end = Nat.add(u, Bin.size(Sh.Bin.is_test(o)))
      +eq = eq.op(n, Exp.size(x), Exp.size(y), Bin.size(Sh.Bin.is_test(o)))
      +fe : {N.fits(32n, end) == True{} : Bool} = (%eq : {N.fits(32n, _) == True{} : Bool}; fh0)
      +hoe : {Out(above, n, end, k) == True{} : Bool} = (%eq : {Out(above, n, _, k) == True{} : Bool}; ho0)
      +fu = fits.a(u, Bin.size(Sh.Bin.is_test(o)), fe)
      +fjx = fits.a(jx, Exp.size(y), fu)
      +hou = out.r(above, n, end, u, k, K.le.add(u, Bin.size(Sh.Bin.is_test(o))), hoe)
      +tx = OpcTree.exp(x, n, t)
      +ty = OpcTree.exp(y, jx, tx)
      opc.bin.out(Sh.Bin.is_test(o), above, Tt.Bin.opc(o), u, ty, k, g, fe, fk,
        out.l(above, n, end, u, k, K.le.trans(n, jx, u, K.le.add(n, Exp.size(x)), K.le.add(jx, Exp.size(y))), hoe),
        opc.exp.out(y, above, jx, tx, k, g, fu, fk, out.l(above, n, u, jx, k, K.le.add(n, Exp.size(x)), hou),
          opc.exp.out(x, above, n, t, k, g, fjx, fk, out.r(above, n, u, jx, k, K.le.add(jx, Exp.size(y)), hou), cont)))
    case Sh.Exp.ones{+x} +fh0 +ho0:
      +jx = Nat.add(n, Exp.size(x))
      +fh1 : {N.fits(32n, 1n+jx) == True{} : Bool} = (%K.add.succ(n, Exp.size(x)) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +ho1 : {Out(above, n, 1n+jx, k) == True{} : Bool} = (%K.add.succ(n, Exp.size(x)) : {Out(above, n, _, k) == True{} : Bool}; ho0)
      +fjx = fits.p(jx, fh1)
      +tx = OpcTree.exp(x, n, t)
      opc.set.out(above, tx, jx, Sx.Opc.BitCount{}, k, g, fjx, fk, out.l(above, n, 1n+jx, jx, k, K.le.add(n, Exp.size(x)), ho1),
        opc.exp.out(x, above, n, t, k, g, fjx, fk, out.r(above, n, 1n+jx, jx, k, le.s(jx), ho1), cont))
    case Sh.Exp.pick{+c, +x, +y} +fh0 +ho0:
      +tc = Nat.add(n, Exp.size(c))
      +nx = Nat.add(1n+tc, Exp.size(x))
      +ny = Nat.add(nx, Exp.size(y))
      +eq = eq.pick(n, Exp.size(c), Exp.size(x), Exp.size(y))
      +fe : {N.fits(32n, 1n+ny) == True{} : Bool} = (%eq : {N.fits(32n, _) == True{} : Bool}; fh0)
      +ho1 : {Out(above, n, 1n+ny, k) == True{} : Bool} = (%eq : {Out(above, n, _, k) == True{} : Bool}; ho0)
      +fny = fits.p(ny, fe)
      +fnx = fits.a(nx, Exp.size(y), fny)
      +ftc1 = fits.a(1n+tc, Exp.size(x), fnx)
      +ftc = fits.p(tc, ftc1)
      +hnt = K.le.add(n, Exp.size(c))
      +hnt1 = K.le.succ(n, tc, hnt)
      +hnx = K.le.trans(n, 1n+tc, nx, hnt1, K.le.add(1n+tc, Exp.size(x)))
      +hny = K.le.trans(n, nx, ny, hnx, K.le.add(nx, Exp.size(y)))
      +ho_ny = out.r(above, n, 1n+ny, ny, k, le.s(ny), ho1)
      +ho_nx = out.r(above, n, ny, nx, k, K.le.add(nx, Exp.size(y)), ho_ny)
      +ho_tc1 = out.r(above, n, nx, 1n+tc, k, K.le.add(1n+tc, Exp.size(x)), ho_nx)
      +tc0 = OpcTree.exp(c, n, t)
      +t1 = Tr.Tree.set(Sx.Opc, tc0, U.U(tc), Sx.Opc.INotEqual{})
      +t2 = OpcTree.exp(x, 1n+tc, t1)
      +t3 = OpcTree.exp(y, nx, t2)
      opc.set.out(above, t3, ny, Sx.Opc.Select{}, k, g, fny, fk, out.l(above, n, 1n+ny, ny, k, hny, ho1),
        opc.exp.out(y, above, nx, t2, k, g, fny, fk, out.l(above, n, ny, nx, k, hnx, ho_ny),
          opc.exp.out(x, above, 1n+tc, t1, k, g, fnx, fk, out.l(above, n, nx, 1n+tc, k, hnt1, ho_nx),
            opc.set.out(above, tc0, tc, Sx.Opc.INotEqual{}, k, g, ftc, fk, out.l(above, n, 1n+tc, tc, k, hnt, ho_tc1),
              opc.exp.out(c, above, n, t, k, g, ftc, fk, out.r(above, n, 1n+tc, tc, k, le.s(tc), ho_tc1), cont)))))
    case Sh.Exp.lane{} +fh0 +ho0:
      +fh2 : {N.fits(32n, 2n+n) == True{} : Bool} = (%nat.add2(n) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +ho2 : {Out(above, n, 2n+n, k) == True{} : Bool} = (%nat.add2(n) : {Out(above, n, _, k) == True{} : Bool}; ho0)
      +fn1 = fits.p(1n+n, fh2)
      +fn = fits.p(n, fn1)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Load{})
      opc.set.out(above, t1, 1n+n, Sx.Opc.CompositeExtract{}, k, g, fn1, fk, out.l(above, n, 2n+n, 1n+n, k, le.s(n), ho2),
        opc.set.out(above, t, n, Sx.Opc.Load{}, k, g, fn, fk, out.r(above, n, 2n+n, 1n+n, k, le.s(1n+n), ho2), cont))

def opc.code.out(c: Sh.Code, is_case: Bool, +above: Bool, +n: Nat, +j: Nat, +t: Tr.Tree<Sx.Opc>, +k: Nat, +g: Maybe<&2, Sx.Opc>,
  +hs: {Tf.StructOk(c, is_case) == True{} : Bool},
  +hj: {Nat.is_le(Bool.pick(Nat, is_case, Nat.add(1n+j, Cases.len(c)), 0n), n) == True{} : Bool},
  +fh: {N.fits(32n, Nat.add(n, Code.size(c))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +ho: {Out(above, Bool.pick(Nat, is_case, 1n+j, n), Nat.add(n, Code.size(c)), k) == True{} : Bool},
  cont: {Tr.Tree.get(Sx.Opc, t, U.U(k)) == g : Maybe<&2, Sx.Opc>}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.code(c, n, j, t), U.U(k)) == g : Maybe<&2, Sx.Opc>}:
  match c is_case hs hj fh ho:
    case Sh.Code.end{} _ _ _ _ _: cont
    case Sh.Code.set{_, +e, +d} False{} +hd _ +fh0 +ho0:
      +ne = Nat.add(n, Exp.size(e))
      +eq = Equal.sym(Nat, Nat.add(ne, Code.size(d)), Nat.add(n, Nat.add(Exp.size(e), Code.size(d))), K.add.assoc(n, Exp.size(e), Code.size(d)))
      +fh_d : {N.fits(32n, Nat.add(ne, Code.size(d))) == True{} : Bool} = (%eq : {N.fits(32n, _) == True{} : Bool}; fh0)
      +ho1 : {Out(above, n, Nat.add(ne, Code.size(d)), k) == True{} : Bool} = (%eq : {Out(above, n, _, k) == True{} : Bool}; ho0)
      +fe = fits.a(ne, Code.size(d), fh_d)
      +te = OpcTree.exp(e, n, t)
      opc.code.out(d, False{}, above, ne, j, te, k, g, hd, nat.le.zero(ne), fh_d, fk, out.l(above, n, Nat.add(ne, Code.size(d)), ne, k, K.le.add(n, Exp.size(e)), ho1),
        opc.exp.out(e, above, n, t, k, g, fe, fk, out.r(above, n, Nat.add(ne, Code.size(d)), ne, k, K.le.add(ne, Code.size(d)), ho1), cont))
    case Sh.Code.put{_, +i, +e, +d} False{} +hd _ +fh0 +ho0:
      +ni = Nat.add(n, Exp.size(i))
      +p = Nat.add(ni, Exp.size(e))
      +eq = eq.put(n, Exp.size(i), Exp.size(e), Code.size(d))
      +fh_d : {N.fits(32n, Nat.add(1n+p, Code.size(d))) == True{} : Bool} = (%eq : {N.fits(32n, _) == True{} : Bool}; fh0)
      +ho1 : {Out(above, n, Nat.add(1n+p, Code.size(d)), k) == True{} : Bool} = (%eq : {Out(above, n, _, k) == True{} : Bool}; ho0)
      +fp1 = fits.a(1n+p, Code.size(d), fh_d)
      +fp = fits.p(p, fp1)
      +fni = fits.a(ni, Exp.size(e), fp)
      +hni = K.le.add(n, Exp.size(i))
      +hp = K.le.trans(n, ni, p, hni, K.le.add(ni, Exp.size(e)))
      +ho_p1 = out.r(above, n, Nat.add(1n+p, Code.size(d)), 1n+p, k, K.le.add(1n+p, Code.size(d)), ho1)
      +ho_p = out.r(above, n, 1n+p, p, k, le.s(p), ho_p1)
      +ti = OpcTree.exp(i, n, t)
      +te = OpcTree.exp(e, ni, ti)
      +tp = Tr.Tree.set(Sx.Opc, te, U.U(p), Sx.Opc.AccessChain{})
      opc.code.out(d, False{}, above, 1n+p, j, tp, k, g, hd, nat.le.zero(1n+p), fh_d, fk, out.l(above, n, Nat.add(1n+p, Code.size(d)), 1n+p, k, K.le.succ(n, p, hp), ho1),
        opc.set.out(above, te, p, Sx.Opc.AccessChain{}, k, g, fp, fk, out.l(above, n, 1n+p, p, k, hp, ho_p1),
          opc.exp.out(e, above, ni, ti, k, g, fp, fk, out.l(above, n, p, ni, k, hni, ho_p),
            opc.exp.out(i, above, n, t, k, g, fni, fk, out.r(above, n, p, ni, k, K.le.add(ni, Exp.size(e)), ho_p), cont))))
    case Sh.Code.if{+e, +a, +b, +d} False{} +hi _ +fh0 +ho0:
      +ha = K.and.l(Tf.StructOk(a, False{}), Tf.StructOk(b, False{}) && Tf.StructOk(d, False{}), hi)
      +hbd = K.and.r(Tf.StructOk(a, False{}), Tf.StructOk(b, False{}) && Tf.StructOk(d, False{}), hi)
      +hb = K.and.l(Tf.StructOk(b, False{}), Tf.StructOk(d, False{}), hbd)
      +hd = K.and.r(Tf.StructOk(b, False{}), Tf.StructOk(d, False{}), hbd)
      +l = Nat.add(n, Exp.size(e))
      +na : Nat = 4n+l
      +nb = Nat.add(na, Code.size(a))
      +nd = Nat.add(nb, Code.size(b))
      +eq = eq.k.op(4n, n, Exp.size(e), Code.size(a), Code.size(b), Code.size(d))
      +fh_d : {N.fits(32n, Nat.add(nd, Code.size(d))) == True{} : Bool} = (%eq : {N.fits(32n, _) == True{} : Bool}; fh0)
      +ho1 : {Out(above, n, Nat.add(nd, Code.size(d)), k) == True{} : Bool} = (%eq : {Out(above, n, _, k) == True{} : Bool}; ho0)
      +fnd = fits.a(nd, Code.size(d), fh_d)
      +fnb = fits.a(nb, Code.size(b), fnd)
      +fna = fits.a(na, Code.size(a), fnb)
      +fl3 = fits.p(3n+l, fna)
      +fl2 = fits.p(2n+l, fl3)
      +fl1 = fits.p(1n+l, fl2)
      +fl = fits.p(l, fl1)
      +hnl = K.le.add(n, Exp.size(e))
      +hnl1 = K.le.succ(n, l, hnl)
      +hnl2 = K.le.succ(n, 1n+l, hnl1)
      +hnl3 = K.le.succ(n, 2n+l, hnl2)
      +hnna = K.le.succ(n, 3n+l, hnl3)
      +hnnb = K.le.trans(n, na, nb, hnna, K.le.add(na, Code.size(a)))
      +hnnd = K.le.trans(n, nb, nd, hnnb, K.le.add(nb, Code.size(b)))
      +ho_nd = out.r(above, n, Nat.add(nd, Code.size(d)), nd, k, K.le.add(nd, Code.size(d)), ho1)
      +ho_nb = out.r(above, n, nd, nb, k, K.le.add(nb, Code.size(b)), ho_nd)
      +ho_na = out.r(above, n, nb, na, k, K.le.add(na, Code.size(a)), ho_nb)
      +ho_l3 = out.r(above, n, na, 3n+l, k, le.s(3n+l), ho_na)
      +ho_l2 = out.r(above, n, 3n+l, 2n+l, k, le.s(2n+l), ho_l3)
      +ho_l1 = out.r(above, n, 2n+l, 1n+l, k, le.s(1n+l), ho_l2)
      +te = OpcTree.exp(e, n, t)
      +t0a = Tr.Tree.set(Sx.Opc, te, U.U(3n+l), Sx.Opc.INotEqual{})
      +t1 = Tr.Tree.set(Sx.Opc, t0a, U.U(1n+l), Sx.Opc.Label{})
      +ta = OpcTree.code(a, na, j, t1)
      +t2 = Tr.Tree.set(Sx.Opc, ta, U.U(2n+l), Sx.Opc.Label{})
      +tb = OpcTree.code(b, nb, j, t2)
      +t3 = Tr.Tree.set(Sx.Opc, tb, U.U(l), Sx.Opc.Label{})
      opc.code.out(d, False{}, above, nd, j, t3, k, g, hd, nat.le.zero(nd), fh_d, fk, out.l(above, n, Nat.add(nd, Code.size(d)), nd, k, hnnd, ho1),
        opc.set.out(above, tb, l, Sx.Opc.Label{}, k, g, fl, fk, out.l(above, n, 1n+l, l, k, hnl, ho_l1),
          opc.code.out(b, False{}, above, nb, j, t2, k, g, hb, nat.le.zero(nb), fnd, fk, out.l(above, n, nd, nb, k, hnnb, ho_nd),
            opc.set.out(above, ta, 2n+l, Sx.Opc.Label{}, k, g, fl2, fk, out.l(above, n, 3n+l, 2n+l, k, hnl2, ho_l3),
              opc.code.out(a, False{}, above, na, j, t1, k, g, ha, nat.le.zero(na), fnb, fk, out.l(above, n, nb, na, k, hnna, ho_nb),
                opc.set.out(above, t0a, 1n+l, Sx.Opc.Label{}, k, g, fl1, fk, out.l(above, n, 2n+l, 1n+l, k, hnl1, ho_l2),
                  opc.set.out(above, te, 3n+l, Sx.Opc.INotEqual{}, k, g, fl3, fk, out.l(above, n, na, 3n+l, k, hnl3, ho_na),
                    opc.exp.out(e, above, n, t, k, g, fl, fk, out.r(above, n, 1n+l, l, k, le.s(l), ho_l1), cont))))))))
    case Sh.Code.switch{+e, +cs, +d} False{} +hsw _ +fh0 +ho0:
      +hcs = K.and.l(Tf.StructOk(cs, True{}), Tf.StructOk(d, False{}), hsw)
      +hd = K.and.r(Tf.StructOk(cs, True{}), Tf.StructOk(d, False{}), hsw)
      +l = Nat.add(n, Exp.size(e))
      +na = Nat.add(1n+l, Cases.len(cs))
      +nd = Nat.add(na, Code.size(cs))
      +eq = eq.k.op(1n, n, Exp.size(e), Cases.len(cs), Code.size(cs), Code.size(d))
      +fh_d : {N.fits(32n, Nat.add(nd, Code.size(d))) == True{} : Bool} = (%eq : {N.fits(32n, _) == True{} : Bool}; fh0)
      +ho1 : {Out(above, n, Nat.add(nd, Code.size(d)), k) == True{} : Bool} = (%eq : {Out(above, n, _, k) == True{} : Bool}; ho0)
      +fnd = fits.a(nd, Code.size(d), fh_d)
      +fna = fits.a(na, Code.size(cs), fnd)
      +fl1 = fits.a(1n+l, Cases.len(cs), fna)
      +fl = fits.p(l, fl1)
      +hnl = K.le.add(n, Exp.size(e))
      +hnl1 = K.le.succ(n, l, hnl)
      +hnna = K.le.trans(n, 1n+l, na, hnl1, K.le.add(1n+l, Cases.len(cs)))
      +hnnd = K.le.trans(n, na, nd, hnna, K.le.add(na, Code.size(cs)))
      +ho_nd = out.r(above, n, Nat.add(nd, Code.size(d)), nd, k, K.le.add(nd, Code.size(d)), ho1)
      +ho_na = out.r(above, n, nd, na, k, K.le.add(na, Code.size(cs)), ho_nd)
      +ho_l1 = out.r(above, n, na, 1n+l, k, K.le.add(1n+l, Cases.len(cs)), ho_na)
      +te = OpcTree.exp(e, n, t)
      +tcs = OpcTree.code(cs, na, l, te)
      +t1 = Tr.Tree.set(Sx.Opc, tcs, U.U(l), Sx.Opc.Label{})
      opc.code.out(d, False{}, above, nd, j, t1, k, g, hd, nat.le.zero(nd), fh_d, fk, out.l(above, n, Nat.add(nd, Code.size(d)), nd, k, hnnd, ho1),
        opc.set.out(above, tcs, l, Sx.Opc.Label{}, k, g, fl, fk, out.l(above, n, 1n+l, l, k, hnl, ho_l1),
          opc.code.out(cs, True{}, above, na, l, te, k, g, hcs, K.le.refl(na), fnd, fk, out.l(above, n, nd, 1n+l, k, hnl1, ho_nd),
            opc.exp.out(e, above, n, t, k, g, fl, fk, out.r(above, n, 1n+l, l, k, le.s(l), ho_l1), cont))))
    case Sh.Code.case{+a, +cs} True{} +hc +hj0 +fh0 +ho0:
      +ha = K.and.l(Tf.StructOk(a, False{}), Tf.StructOk(cs, True{}), hc)
      +hcs = K.and.r(Tf.StructOk(a, False{}), Tf.StructOk(cs, True{}), hc)
      +na = Nat.add(n, Code.size(a))
      +eq = Equal.sym(Nat, Nat.add(na, Code.size(cs)), Nat.add(n, Nat.add(Code.size(a), Code.size(cs))), K.add.assoc(n, Code.size(a), Code.size(cs)))
      +fh_cs : {N.fits(32n, Nat.add(na, Code.size(cs))) == True{} : Bool} = (%eq : {N.fits(32n, _) == True{} : Bool}; fh0)
      +ho1 : {Out(above, 1n+j, Nat.add(na, Code.size(cs)), k) == True{} : Bool} = (%eq : {Out(above, 1n+j, _, k) == True{} : Bool}; ho0)
      +fna = fits.a(na, Code.size(cs), fh_cs)
      +fn = fits.a(n, Code.size(a), fna)
      +hj1 : {Nat.is_le(Nat.add(2n+j, Cases.len(cs)), n) == True{} : Bool} = (%K.add.succ(1n+j, Cases.len(cs)) : {Nat.is_le(_, n) == True{} : Bool}; hj0)
      +hj2 = K.le.trans(2n+j, Nat.add(2n+j, Cases.len(cs)), n, K.le.add(2n+j, Cases.len(cs)), hj1)
      +hj1_n = K.le.trans(1n+j, 2n+j, n, le.s(1n+j), hj2)
      +fj1 = N.fits.le(32n, 1n+j, n, hj1_n, fn)
      +ho_na = out.r(above, 1n+j, Nat.add(na, Code.size(cs)), na, k, K.le.add(na, Code.size(cs)), ho1)
      +ho_n = out.r(above, 1n+j, na, n, k, K.le.add(n, Code.size(a)), ho_na)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(1n+j), Sx.Opc.Label{})
      +ta = OpcTree.code(a, n, j, t1)
      opc.code.out(cs, True{}, above, na, 1n+j, ta, k, g, hcs, K.le.trans(Nat.add(2n+j, Cases.len(cs)), n, na, hj1, K.le.add(n, Code.size(a))), fh_cs, fk,
        out.l(above, 1n+j, Nat.add(na, Code.size(cs)), 2n+j, k, le.s(1n+j), ho1),
        opc.code.out(a, False{}, above, n, j, t1, k, g, ha, nat.le.zero(n), fna, fk, out.l(above, 1n+j, na, n, k, hj1_n, ho_na),
          opc.set.out(above, t, 1n+j, Sx.Opc.Label{}, k, g, fj1, fk, out.r(above, 1n+j, n, 2n+j, k, hj2, ho_n), cont)))
    case Sh.Code.set{v, e, d} True{} h _ _ _:
      K.ft({Tr.Tree.get(Sx.Opc, OpcTree.code(Sh.Code.set{v, e, d}, n, j, t), U.U(k)) == g : Maybe<&2, Sx.Opc>}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Code.put{b, i, e, d} True{} h _ _ _:
      K.ft({Tr.Tree.get(Sx.Opc, OpcTree.code(Sh.Code.put{b, i, e, d}, n, j, t), U.U(k)) == g : Maybe<&2, Sx.Opc>}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Code.if{e, a, b, d} True{} h _ _ _:
      K.ft({Tr.Tree.get(Sx.Opc, OpcTree.code(Sh.Code.if{e, a, b, d}, n, j, t), U.U(k)) == g : Maybe<&2, Sx.Opc>}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Code.switch{e, cs, d} True{} h _ _ _:
      K.ft({Tr.Tree.get(Sx.Opc, OpcTree.code(Sh.Code.switch{e, cs, d}, n, j, t), U.U(k)) == g : Maybe<&2, Sx.Opc>}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Code.case{a, cs} False{} h _ _ _:
      K.ft({Tr.Tree.get(Sx.Opc, OpcTree.code(Sh.Code.case{a, cs}, n, j, t), U.U(k)) == g : Maybe<&2, Sx.Opc>}, Equal.sym(Bool, False{}, True{}, h))

def opc.consts.below(+ks: List<&2, U32>, +n: Nat, +t: Tr.Tree<Sx.Opc>, +k: Nat,
  +fh: {N.fits(32n, Nat.add(n, K.len(U32, ks))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +hlt: {Nat.is_lt(k, n) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.consts(ks, n, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  opc.consts.out(ks, False{}, n, t, k, Tr.Tree.get(Sx.Opc, t, U.U(k)), fh, fk, hlt, {==})

def opc.vars.below(+m: Nat, +n: Nat, +t: Tr.Tree<Sx.Opc>, +k: Nat,
  +fh: {N.fits(32n, Nat.add(n, m)) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +hlt: {Nat.is_lt(k, n) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.vars(m, n, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  opc.vars.out(m, False{}, n, t, k, Tr.Tree.get(Sx.Opc, t, U.U(k)), fh, fk, hlt, {==})

def opc.exp.below(+e: Sh.Exp, +n: Nat, +t: Tr.Tree<Sx.Opc>, +k: Nat,
  +fh: {N.fits(32n, Nat.add(n, Exp.size(e))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +hlt: {Nat.is_lt(k, n) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.exp(e, n, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  opc.exp.out(e, False{}, n, t, k, Tr.Tree.get(Sx.Opc, t, U.U(k)), fh, fk, hlt, {==})

def opc.code.below(+c: Sh.Code, +is_case: Bool, +n: Nat, +j: Nat, +t: Tr.Tree<Sx.Opc>, +k: Nat,
  +hs: {Tf.StructOk(c, is_case) == True{} : Bool},
  +hj: {Nat.is_le(Bool.pick(Nat, is_case, Nat.add(1n+j, Cases.len(c)), 0n), n) == True{} : Bool},
  +fh: {N.fits(32n, Nat.add(n, Code.size(c))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +hlt: {Nat.is_lt(k, Bool.pick(Nat, is_case, 1n+j, n)) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.code(c, n, j, t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  opc.code.out(c, is_case, False{}, n, j, t, k, Tr.Tree.get(Sx.Opc, t, U.U(k)), hs, hj, fh, fk, hlt, {==})

def opc.loop.below(+h: Nat, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +t0: Tr.Tree<Sx.Opc>, +k: Nat,
  +sb: {Tf.StructOk(b, False{}) == True{} : Bool}, +sc: {Tf.StructOk(c, False{}) == True{} : Bool},
  +fh: {N.fits(32n, Nat.add(Nat.add(1n+Nat.add(4n+h, Exp.size(t)), Code.size(b)), Code.size(c))) == True{} : Bool},
  +fk: {N.fits(32n, k) == True{} : Bool}, +hlt: {Nat.is_lt(k, h) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.loop(h, t, b, c, t0), U.U(k)) == Tr.Tree.get(Sx.Opc, t0, U.U(k)) : Maybe<&2, Sx.Opc>}:
  +nt : Nat = 4n+h
  +y = Nat.add(nt, Exp.size(t))
  +nb : Nat = 1n+y
  +nc = Nat.add(nb, Code.size(b))
  +fnc = fits.a(nc, Code.size(c), fh)
  +fnb = fits.a(nb, Code.size(b), fnc)
  +fy = fits.p(y, fnb)
  +fnt = fits.a(nt, Exp.size(t), fy)
  +fh3 = fits.p(3n+h, fnt)
  +fh2 = fits.p(2n+h, fh3)
  +fh1 = fits.p(1n+h, fh2)
  +fh0 = fits.p(h, fh1)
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
  +g = Tr.Tree.get(Sx.Opc, t0, U.U(k))
  opc.code.out(c, False{}, False{}, nc, 0n, t5, k, g, sc, nat.le.zero(nc), fh, fk, hknc,
    opc.set.out(False{}, t4, 3n+h, Sx.Opc.Label{}, k, g, fh3, fk, hk3,
      opc.set.out(False{}, tb, 2n+h, Sx.Opc.Label{}, k, g, fh2, fk, hk2,
        opc.code.out(b, False{}, False{}, nb, 0n, t3, k, g, sb, nat.le.zero(nb), fnc, fk, hknb,
          opc.set.out(False{}, t2, 1n+h, Sx.Opc.Label{}, k, g, fh1, fk, hk1,
            opc.set.out(False{}, te, y, Sx.Opc.INotEqual{}, k, g, fy, fk, hky,
              opc.exp.out(t, False{}, nt, t1, k, g, fy, fk, hknt,
                opc.set.out(False{}, t0, h, Sx.Opc.Label{}, k, g, fh0, fk, hlt, {==}))))))))

# FreeOpc (Data-level interval freedom) and Order.go proofs
# ---------------------------------------------------------

def FreeOpc(t: Tr.Tree<Sx.Opc>, lo: Nat, len: Nat) -> Data:
  match len:
    case 0n: Unit
    case 1n+p: K.P2({Tr.Tree.get(Sx.Opc, t, U.U(lo)) == None{} : Maybe<&2, Sx.Opc>}, FreeOpc(t, 1n+lo, p))

def free.opc.take(a: Nat, +b: Nat, +t: Tr.Tree<Sx.Opc>, +lo: Nat, fr: FreeOpc(t, lo, Nat.add(a, b))) -> FreeOpc(t, lo, a):
  match a fr:
    case 0n _: Unit{}
    case 1n++p Tuple{h0, fr1}: (h0, free.opc.take(p, b, t, 1n+lo, fr1))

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

type OpcMod is Data:
  OpcMod.set{m: Nat, o: Sx.Opc}
  OpcMod.exp{e: Sh.Exp, n: Nat}
  OpcMod.code{c: Sh.Code, ic: Bool, n: Nat, j: Nat}
  OpcMod.consts{ks: List<&2, U32>, n: Nat}
  OpcMod.vars{m: Nat, n: Nat}
  OpcMod.globals{}

def OpcMod.apply(md: OpcMod, t: Tr.Tree<Sx.Opc>) -> Tr.Tree<Sx.Opc>:
  match md:
    case OpcMod.set{m, o}: Tr.Tree.set(Sx.Opc, t, U.U(m), o)
    case OpcMod.exp{e, n}: OpcTree.exp(e, n, t)
    case OpcMod.code{c, _, n, j}: OpcTree.code(c, n, j, t)
    case OpcMod.consts{ks, n}: OpcTree.consts(ks, n, t)
    case OpcMod.vars{m, n}: OpcTree.vars(m, n, t)
    case OpcMod.globals{}: OpcTree.globals(t)

def OpcMod.lo(md: OpcMod) -> Nat:
  match md:
    case OpcMod.set{m, _}: m
    case OpcMod.exp{_, n}: n
    case OpcMod.code{_, ic, n, j}: Bool.pick(Nat, ic, 1n+j, n)
    case OpcMod.consts{_, n}: n
    case OpcMod.vars{_, n}: n
    case OpcMod.globals{}: 12n

def OpcMod.hi(md: OpcMod) -> Nat:
  match md:
    case OpcMod.set{m, _}: 1n+m
    case OpcMod.exp{e, n}: Nat.add(n, Exp.size(e))
    case OpcMod.code{c, _, n, _}: Nat.add(n, Code.size(c))
    case OpcMod.consts{ks, n}: Nat.add(n, K.len(U32, ks))
    case OpcMod.vars{m, n}: Nat.add(n, m)
    case OpcMod.globals{}: 18n

def OpcMod.ok(md: OpcMod) -> Data:
  match md:
    case OpcMod.set{m, _}: {N.fits(32n, m) == True{} : Bool}
    case OpcMod.exp{e, n}: {N.fits(32n, Nat.add(n, Exp.size(e))) == True{} : Bool}
    case OpcMod.code{c, ic, n, j}: K.P2({Tf.StructOk(c, ic) == True{} : Bool}, K.P2({Nat.is_le(Bool.pick(Nat, ic, Nat.add(1n+j, Cases.len(c)), 0n), n) == True{} : Bool}, {N.fits(32n, Nat.add(n, Code.size(c))) == True{} : Bool}))
    case OpcMod.consts{ks, n}: {N.fits(32n, Nat.add(n, K.len(U32, ks))) == True{} : Bool}
    case OpcMod.vars{m, n}: {N.fits(32n, Nat.add(n, m)) == True{} : Bool}
    case OpcMod.globals{}: Unit

def opc.globals.out(+t: Tr.Tree<Sx.Opc>, +k: Nat, +v: Maybe<&2, Sx.Opc>, +fk: {N.fits(32n, k) == True{} : Bool}, +h18: {Nat.is_le(18n, k) == True{} : Bool},
  cont: {Tr.Tree.get(Sx.Opc, t, U.U(k)) == v : Maybe<&2, Sx.Opc>}) -> {Tr.Tree.get(Sx.Opc, OpcTree.globals(t), U.U(k)) == v : Maybe<&2, Sx.Opc>}:
  +t1 = Tr.Tree.set(Sx.Opc, t, 12, Sx.Opc.Variable{})
  +t2 = Tr.Tree.set(Sx.Opc, t1, 14, Sx.Opc.Variable{})
  +t3 = Tr.Tree.set(Sx.Opc, t2, 15, Sx.Opc.Variable{})
  +t4 = Tr.Tree.set(Sx.Opc, t3, 16, Sx.Opc.Variable{})
  opc.set.out(True{}, t4, 17n, Sx.Opc.Variable{}, k, v, {==}, fk, h18,
    opc.set.out(True{}, t3, 16n, Sx.Opc.Variable{}, k, v, {==}, fk, K.le.trans(17n, 18n, k, {==}, h18),
      opc.set.out(True{}, t2, 15n, Sx.Opc.Variable{}, k, v, {==}, fk, K.le.trans(16n, 18n, k, {==}, h18),
        opc.set.out(True{}, t1, 14n, Sx.Opc.Variable{}, k, v, {==}, fk, K.le.trans(15n, 18n, k, {==}, h18),
          opc.set.out(True{}, t, 12n, Sx.Opc.Variable{}, k, v, {==}, fk, K.le.trans(13n, 18n, k, {==}, h18), cont)))))

def opc.mod.out(md: OpcMod, above: Bool, +t: Tr.Tree<Sx.Opc>, +k: Nat, +v: Maybe<&2, Sx.Opc>,
  +ok: OpcMod.ok(md), +fk: {N.fits(32n, k) == True{} : Bool},
  +ho: {Out(above, OpcMod.lo(md), OpcMod.hi(md), k) == True{} : Bool},
  cont: {Tr.Tree.get(Sx.Opc, t, U.U(k)) == v : Maybe<&2, Sx.Opc>}) -> {Tr.Tree.get(Sx.Opc, OpcMod.apply(md, t), U.U(k)) == v : Maybe<&2, Sx.Opc>}:
  match md above ok ho:
    case OpcMod.set{+m, +o} +ab +fm +h0: opc.set.out(ab, t, m, o, k, v, fm, fk, h0, cont)
    case OpcMod.exp{+e, +n} +ab +fe +h0: opc.exp.out(e, ab, n, t, k, v, fe, fk, h0, cont)
    case OpcMod.code{+c, +ic, +n, +j} +ab Tuple{+hs, Tuple{+hj, +fc}} +h0: opc.code.out(c, ic, ab, n, j, t, k, v, hs, hj, fc, fk, h0, cont)
    case OpcMod.consts{+ks, +n} +ab +fc +h0: opc.consts.out(ks, ab, n, t, k, v, fc, fk, h0, cont)
    case OpcMod.vars{+m, +n} +ab +fv +h0: opc.vars.out(m, ab, n, t, k, v, fv, fk, h0, cont)
    case OpcMod.globals{} True{} _ +h0: opc.globals.out(t, k, v, fk, h0, cont)
    case OpcMod.globals{} False{} _ +h0:
      +t1 = Tr.Tree.set(Sx.Opc, t, 12, Sx.Opc.Variable{})
      +t2 = Tr.Tree.set(Sx.Opc, t1, 14, Sx.Opc.Variable{})
      +t3 = Tr.Tree.set(Sx.Opc, t2, 15, Sx.Opc.Variable{})
      +t4 = Tr.Tree.set(Sx.Opc, t3, 16, Sx.Opc.Variable{})
      opc.set.out(False{}, t4, 17n, Sx.Opc.Variable{}, k, v, {==}, fk, K.lt.le.lt(k, 12n, 17n, h0, {==}),
        opc.set.out(False{}, t3, 16n, Sx.Opc.Variable{}, k, v, {==}, fk, K.lt.le.lt(k, 12n, 16n, h0, {==}),
          opc.set.out(False{}, t2, 15n, Sx.Opc.Variable{}, k, v, {==}, fk, K.lt.le.lt(k, 12n, 15n, h0, {==}),
            opc.set.out(False{}, t1, 14n, Sx.Opc.Variable{}, k, v, {==}, fk, K.lt.le.lt(k, 12n, 14n, h0, {==}),
              opc.set.out(False{}, t, 12n, Sx.Opc.Variable{}, k, v, {==}, fk, h0, cont)))))

def free.opc.after(len: Nat, +md: OpcMod, above: Bool, +t: Tr.Tree<Sx.Opc>, +lo: Nat,
  +ok: OpcMod.ok(md), +fh: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool},
  +hle: {Bool.pick(Bool, above, Nat.is_le(OpcMod.hi(md), lo), Nat.is_le(Nat.add(lo, len), OpcMod.lo(md))) == True{} : Bool},
  fr: FreeOpc(t, lo, len)) -> FreeOpc(OpcMod.apply(md, t), lo, len):
  match len above hle fr:
    case 0n _ _ _: Unit{}
    case 1n++p True{} +h Tuple{h0, fr1}:
      +fh2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; fh)
      (opc.mod.out(md, True{}, t, lo, None{}, ok, fits.a(lo, 1n+p, fh), h, h0),
       free.opc.after(p, md, True{}, t, 1n+lo, ok, fh2, K.le.succ(OpcMod.hi(md), lo, h), fr1))
    case 1n++p False{} +h Tuple{h0, fr1}:
      +fh2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; fh)
      +h2 : {Nat.is_le(Nat.add(1n+lo, p), OpcMod.lo(md)) == True{} : Bool} = (%K.add.succ(lo, p) : {Nat.is_le(_, OpcMod.lo(md)) == True{} : Bool}; h)
      (opc.mod.out(md, False{}, t, lo, None{}, ok, fits.a(lo, 1n+p, fh), K.le.lt(lo, OpcMod.lo(md), le.a(1n+lo, p, OpcMod.lo(md), h2)), h0),
       free.opc.after(p, md, False{}, t, 1n+lo, ok, fh2, h2, fr1))

def free.opc.after.set.gt(+len: Nat, +t: Tr.Tree<Sx.Opc>, +m: Nat, +o: Sx.Opc, +lo: Nat, +fm: {N.fits(32n, m) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}, +hle: {Nat.is_le(1n+m, lo) == True{} : Bool}, fr: FreeOpc(t, lo, len)) -> FreeOpc(Tr.Tree.set(Sx.Opc, t, U.U(m), o), lo, len):
  free.opc.after(len, OpcMod.set{m, o}, True{}, t, lo, fm, fh, hle, fr)

def free.opc.after.set.lt(+len: Nat, +t: Tr.Tree<Sx.Opc>, +m: Nat, +o: Sx.Opc, +lo: Nat, +fm: {N.fits(32n, m) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}, +hle: {Nat.is_le(Nat.add(lo, len), m) == True{} : Bool}, fr: FreeOpc(t, lo, len)) -> FreeOpc(Tr.Tree.set(Sx.Opc, t, U.U(m), o), lo, len):
  free.opc.after(len, OpcMod.set{m, o}, False{}, t, lo, fm, fh, hle, fr)

def free.opc.after.exp(+len: Nat, +e: Sh.Exp, +n: Nat, +t: Tr.Tree<Sx.Opc>, +lo: Nat, +fe: {N.fits(32n, Nat.add(n, Exp.size(e))) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}, +hle: {Nat.is_le(Nat.add(n, Exp.size(e)), lo) == True{} : Bool}, fr: FreeOpc(t, lo, len)) -> FreeOpc(OpcTree.exp(e, n, t), lo, len):
  free.opc.after(len, OpcMod.exp{e, n}, True{}, t, lo, fe, fh, hle, fr)

def free.opc.after.code.above(+len: Nat, +c: Sh.Code, +is_case: Bool, +n: Nat, +j: Nat, +t: Tr.Tree<Sx.Opc>, +lo: Nat, +hs: {Tf.StructOk(c, is_case) == True{} : Bool}, +hj: {Nat.is_le(Bool.pick(Nat, is_case, Nat.add(1n+j, Cases.len(c)), 0n), n) == True{} : Bool}, +fc: {N.fits(32n, Nat.add(n, Code.size(c))) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}, +hle: {Nat.is_le(Nat.add(n, Code.size(c)), lo) == True{} : Bool}, fr: FreeOpc(t, lo, len)) -> FreeOpc(OpcTree.code(c, n, j, t), lo, len):
  free.opc.after(len, OpcMod.code{c, is_case, n, j}, True{}, t, lo, (hs, (hj, fc)), fh, hle, fr)

def free.opc.after.code.below(+len: Nat, +c: Sh.Code, +is_case: Bool, +n: Nat, +j: Nat, +t: Tr.Tree<Sx.Opc>, +lo: Nat, +hs: {Tf.StructOk(c, is_case) == True{} : Bool}, +hj: {Nat.is_le(Bool.pick(Nat, is_case, Nat.add(1n+j, Cases.len(c)), 0n), n) == True{} : Bool}, +fc: {N.fits(32n, Nat.add(n, Code.size(c))) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}, +hle: {Nat.is_le(Nat.add(lo, len), Bool.pick(Nat, is_case, 1n+j, n)) == True{} : Bool}, fr: FreeOpc(t, lo, len)) -> FreeOpc(OpcTree.code(c, n, j, t), lo, len):
  free.opc.after(len, OpcMod.code{c, is_case, n, j}, False{}, t, lo, (hs, (hj, fc)), fh, hle, fr)

def free.opc.head(len: Nat, +lo: Nat, +h12: {Nat.is_le(12n, lo) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}) -> FreeOpc(OpcTree.head(), lo, len):
  match len:
    case 0n: Unit{}
    case 1n++p:
      +fh2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; fh)
      (opc.head.free(lo, fits.a(lo, 1n+p, fh), h12), free.opc.head(p, 1n+lo, K.le.succ(12n, lo, h12), fh2))

def free.opc.after.consts(+len: Nat, +ks: List<&2, U32>, +n: Nat, +t: Tr.Tree<Sx.Opc>, +lo: Nat, +fc: {N.fits(32n, Nat.add(n, K.len(U32, ks))) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}, +hle: {Nat.is_le(Nat.add(n, K.len(U32, ks)), lo) == True{} : Bool}, fr: FreeOpc(t, lo, len)) -> FreeOpc(OpcTree.consts(ks, n, t), lo, len):
  free.opc.after(len, OpcMod.consts{ks, n}, True{}, t, lo, fc, fh, hle, fr)

def free.opc.after.vars(+len: Nat, +m: Nat, +n: Nat, +t: Tr.Tree<Sx.Opc>, +lo: Nat, +fv: {N.fits(32n, Nat.add(n, m)) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}, +hle: {Nat.is_le(Nat.add(n, m), lo) == True{} : Bool}, fr: FreeOpc(t, lo, len)) -> FreeOpc(OpcTree.vars(m, n, t), lo, len):
  free.opc.after(len, OpcMod.vars{m, n}, True{}, t, lo, fv, fh, hle, fr)

def free.opc.after.globals(+len: Nat, +t: Tr.Tree<Sx.Opc>, +lo: Nat, +fh: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}, +h18: {Nat.is_le(18n, lo) == True{} : Bool}, fr: FreeOpc(t, lo, len)) -> FreeOpc(OpcTree.globals(t), lo, len):
  free.opc.after(len, OpcMod.globals{}, True{}, t, lo, Unit{}, fh, h18, fr)

def order.bin(is_test: Bool, +opc: Sx.Opc, +hseat: {Va.Opc.seat(opc) == Some{Va.Seat{9, 2}} : Maybe<&2, Va.Seat>},
  +vx: U32, +vy: U32, +ids: Sh.Ids, +u: Nat, +rest: List<&2, De.Raw>, +t: Tr.Tree<Sx.Opc>, +bound: Nat, +goal: Maybe<&2, Va.Order>,
  +hpos: {Nat.is_lt(0n, u) == True{} : Bool}, +hle: {Nat.is_le(Nat.add(u, Bin.size(is_test)), bound) == True{} : Bool},
  +fb: {N.fits(32n, bound) == True{} : Bool}, fr: FreeOpc(t, u, Bin.size(is_test)),
  cont: {Va.Order.go(rest, Some{Va.Order{9, OpcTree.bin(is_test, opc, u, t)}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}) ->
  {Va.Order.go(Rw.Bin.raws(is_test, opc, vx, vy, ids, U.U(u), rest), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}:
  match is_test hle fr cont:
    case True{} +hle0 Tuple{hu0, Tuple{hu1, _}} k:
      +hle2 : {Nat.is_le(2n+u, bound) == True{} : Bool} = (%nat.add2(u) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hu_lt = nat.lt.pred2(u, bound, hle2)
      +hu1_lt = K.le.lt(1n+u, bound, hle2)
      +fu1 = N.fits.le(32n, 1n+u, bound, K.lt.weak(1n+u, bound, hu1_lt), fb)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(u), opc)
      +r_sel : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Select{}, [3, U.U(1n+u), U.U(u), Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)]}, rest}
      +hu1_t1 = opc.set.out(True{}, t, u, opc, 1n+u, None{}, fits.p(u, fu1), fu1, K.le.refl(1n+u), hu1)
      order.go.res2(opc, 2, u, [vx, vy], r_sel, t, bound, goal, hseat, hpos, hu_lt, fb, hu0,
        order.go.made(rest, t1, 1n+u, Sx.Opc.Select{}, bound, 9, goal, K.lt.succ(0n, u, hpos), hu1_lt, fb, hu1_t1, k))
    case False{} +hle0 Tuple{hu0, _} k:
      +hle1 : {Nat.is_le(1n+u, bound) == True{} : Bool} = (%nat.add1(u) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      order.go.res2(opc, 3, u, [vx, vy], rest, t, bound, goal, hseat, hpos, K.le.lt(u, bound, hle1), fb, hu0, k)

def order.exp(e: Sh.Exp, +ids: Sh.Ids, +n: Nat, +rest: List<&2, De.Raw>, +t: Tr.Tree<Sx.Opc>, +bound: Nat, +goal: Maybe<&2, Va.Order>,
  +hpos: {Nat.is_lt(0n, n) == True{} : Bool}, +hle: {Nat.is_le(Nat.add(n, Exp.size(e)), bound) == True{} : Bool},
  +fb: {N.fits(32n, bound) == True{} : Bool}, fr: FreeOpc(t, n, Exp.size(e)),
  cont: {Va.Order.go(rest, Some{Va.Order{9, OpcTree.exp(e, n, t)}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}) ->
  {Va.Order.go(Rw.Exp.raws(e, ids, U.U(n), rest), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}:
  match e hle fr cont:
    case Sh.Exp.k{_} _ _ k:
      k
    case Sh.Exp.var{+v} +hle0 Tuple{hn0, _} k:
      +hle1 : {Nat.is_le(1n+n, bound) == True{} : Bool} = (%nat.add1(n) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      order.go.made(rest, t, n, Sx.Opc.Load{}, bound, 9, goal, hpos, K.le.lt(n, bound, hle1), fb, hn0, k)
    case Sh.Exp.at{+b, +i} +hle0 +fr0 k:
      +j = Nat.add(n, Exp.size(i))
      +hle2 : {Nat.is_le(2n+j, bound) == True{} : Bool} = (%add.k(2n, n, Exp.size(i)) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hj_lt = nat.lt.pred2(j, bound, hle2)
      +hj1_lt = K.le.lt(1n+j, bound, hle2)
      +f2 = N.fits.le(32n, 2n+j, bound, hle2, fb)
      +fj1 = fits.p(1n+j, f2)
      +fj = fits.p(j, fj1)
      +hj_pos = pos.a(n, Exp.size(i), hpos)
      +fr_sz : FreeOpc(t, n, Nat.add(Exp.size(i), 2n)) = (%Equal.sym(Nat, Nat.add(Exp.size(i), 2n), 2n+Exp.size(i), nat.add2(Exp.size(i))) : FreeOpc(t, n, _); fr0)
      +fr2a = free.opc.after.exp(2n, i, n, t, j, fj, (%Equal.sym(Nat, Nat.add(j, 2n), 2n+j, nat.add2(j)) : {N.fits(32n, _) == True{} : Bool}; f2), K.le.refl(j), free.opc.drop(Exp.size(i), 2n, t, n, fr_sz))
      +ti = OpcTree.exp(i, n, t)
      +ta = Tr.Tree.set(Sx.Opc, ti, U.U(j), Sx.Opc.AccessChain{})
      +hj1_ta = opc.set.out(True{}, ti, j, Sx.Opc.AccessChain{}, 1n+j, None{}, fj, fj1, K.le.refl(1n+j), free.opc.hd(ti, 1n+j, 0n, free.opc.tl(ti, j, 1n, fr2a)))
      +r2 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Load{}, [3, U.U(1n+j), U.U(j), 32]}, rest}
      +r1 : List<&2, De.Raw> = Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, U.U(n)), ids, U.U(j)), r2}
      %Equal.sym(U32, Tt.Exp.next(i, U.U(n)), U.U(j), exp.next.size(i, n)) :
        {Va.Order.go(Rw.Exp.raws(i, ids, U.U(n), Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, U.U(n)), ids, _), Con{De.Raw{Sx.Opc.Load{}, [3, U32.inc(_), _, 32]}, rest}}), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      order.exp(i, ids, n, r1, t, bound, goal, hpos, K.lt.weak(j, bound, hj_lt), fb, free.opc.take(Exp.size(i), 2n, t, n, fr_sz),
        order.go.made(r2, ti, j, Sx.Opc.AccessChain{}, bound, 9, goal, hj_pos, hj_lt, fb, free.opc.hd(ti, j, 1n, fr2a),
          order.go.made(rest, ta, 1n+j, Sx.Opc.Load{}, bound, 9, goal, K.lt.succ(0n, j, hj_pos), hj1_lt, fb, hj1_ta, k)))
    case Sh.Exp.op{+o, +x, +y} +hle0 +fr0 k:
      +jx = Nat.add(n, Exp.size(x))
      +u = Nat.add(jx, Exp.size(y))
      +db = Bin.size(Sh.Bin.is_test(o))
      +end = Nat.add(u, db)
      +hle_e : {Nat.is_le(end, bound) == True{} : Bool} = (%eq.op(n, Exp.size(x), Exp.size(y), db) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +h_le_u = le.a(u, db, bound, hle_e)
      +h_le_jx = le.a(jx, Exp.size(y), bound, h_le_u)
      +fe = N.fits.le(32n, end, bound, hle_e, fb)
      +fu = fits.a(u, db, fe)
      +fjx = fits.a(jx, Exp.size(y), fu)
      +fyb : {N.fits(32n, Nat.add(jx, Nat.add(Exp.size(y), db))) == True{} : Bool} = (%K.add.assoc(jx, Exp.size(y), db) : {N.fits(32n, _) == True{} : Bool}; fe)
      +tx = OpcTree.exp(x, n, t)
      +fryb1 = free.opc.after.exp(Nat.add(Exp.size(y), db), x, n, t, jx, fjx, fyb, K.le.refl(jx), free.opc.drop(Exp.size(x), Nat.add(Exp.size(y), db), t, n, fr0))
      +ty = OpcTree.exp(y, jx, tx)
      frb2 = free.opc.after.exp(db, y, jx, tx, u, fu, fe, K.le.refl(u), free.opc.drop(Exp.size(y), db, tx, jx, fryb1))
      +r_bin = Rw.Bin.raws(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, U.U(n)), Tt.Exp.id(y, ids, U.U(jx)), ids, U.U(u), rest)
      +r_y = Rw.Exp.raws(y, ids, U.U(jx), r_bin)
      %Equal.sym(U32, Tt.Exp.next(x, U.U(n)), U.U(jx), exp.next.size(x, n)) :
        {Va.Order.go(Rw.Exp.raws(x, ids, U.U(n), Rw.Exp.raws(y, ids, _, Rw.Bin.raws(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, U.U(n)), Tt.Exp.id(y, ids, _), ids, Tt.Exp.next(y, _), rest))), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      %Equal.sym(U32, Tt.Exp.next(y, U.U(jx)), U.U(u), exp.next.size(y, jx)) :
        {Va.Order.go(Rw.Exp.raws(x, ids, U.U(n), Rw.Exp.raws(y, ids, U.U(jx), Rw.Bin.raws(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, U.U(n)), Tt.Exp.id(y, ids, U.U(jx)), ids, _, rest))), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      +hjx_pos = pos.a(n, Exp.size(x), hpos)
      order.exp(x, ids, n, r_y, t, bound, goal, hpos, h_le_jx, fb, free.opc.take(Exp.size(x), Nat.add(Exp.size(y), db), t, n, fr0),
        order.exp(y, ids, jx, r_bin, tx, bound, goal, hjx_pos, h_le_u, fb, free.opc.take(Exp.size(y), db, tx, jx, fryb1),
          order.bin(Sh.Bin.is_test(o), Tt.Bin.opc(o), bin.seat(o), Tt.Exp.id(x, ids, U.U(n)), Tt.Exp.id(y, ids, U.U(jx)), ids, u, rest, ty, bound, goal,
            pos.a(jx, Exp.size(y), hjx_pos), hle_e, fb, frb2, k)))
    case Sh.Exp.ones{+x} +hle0 +fr0 k:
      +jx = Nat.add(n, Exp.size(x))
      +hle1 : {Nat.is_le(1n+jx, bound) == True{} : Bool} = (%K.add.succ(n, Exp.size(x)) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hj_lt = K.le.lt(jx, bound, hle1)
      +f1 = N.fits.le(32n, 1n+jx, bound, hle1, fb)
      +fr_sz : FreeOpc(t, n, Nat.add(Exp.size(x), 1n)) = (%Equal.sym(Nat, Nat.add(Exp.size(x), 1n), 1n+Exp.size(x), nat.add1(Exp.size(x))) : FreeOpc(t, n, _); fr0)
      +tx = OpcTree.exp(x, n, t)
      +hj_f = free.opc.hd(tx, jx, 0n, free.opc.after.exp(1n, x, n, t, jx, fits.p(jx, f1), (%Equal.sym(Nat, Nat.add(jx, 1n), 1n+jx, nat.add1(jx)) : {N.fits(32n, _) == True{} : Bool}; f1), K.le.refl(jx), free.opc.drop(Exp.size(x), 1n, t, n, fr_sz)))
      +r1 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.BitCount{}, [3, U.U(jx), Tt.Exp.id(x, ids, U.U(n))]}, rest}
      %Equal.sym(U32, Tt.Exp.next(x, U.U(n)), U.U(jx), exp.next.size(x, n)) :
        {Va.Order.go(Rw.Exp.raws(x, ids, U.U(n), Con{De.Raw{Sx.Opc.BitCount{}, [3, _, Tt.Exp.id(x, ids, U.U(n))]}, rest}), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      order.exp(x, ids, n, r1, t, bound, goal, hpos, K.lt.weak(jx, bound, hj_lt), fb, free.opc.take(Exp.size(x), 1n, t, n, fr_sz),
        order.go.made(rest, tx, jx, Sx.Opc.BitCount{}, bound, 9, goal, pos.a(n, Exp.size(x), hpos), hj_lt, fb, hj_f, k))
    case Sh.Exp.pick{+c, +x, +y} +hle0 +fr0 k:
      +tc = Nat.add(n, Exp.size(c))
      +nx = Nat.add(1n+tc, Exp.size(x))
      +ny = Nat.add(nx, Exp.size(y))
      +hle_e : {Nat.is_le(1n+ny, bound) == True{} : Bool} = (%eq.pick(n, Exp.size(c), Exp.size(x), Exp.size(y)) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hny_lt = K.le.lt(ny, bound, hle_e)
      +hnx_le = le.a(nx, Exp.size(y), bound, K.lt.weak(ny, bound, hny_lt))
      +htc_lt = K.le.lt(tc, bound, le.a(1n+tc, Exp.size(x), bound, hnx_le))
      +fe = N.fits.le(32n, 1n+ny, bound, hle_e, fb)
      +fny = fits.p(ny, fe)
      +fnx = fits.a(nx, Exp.size(y), fny)
      +ftc = fits.p(tc, fits.a(1n+tc, Exp.size(x), fnx))
      +f_rest : {N.fits(32n, Nat.add(tc, 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(tc, 1n+Nat.add(Exp.size(x), 1n+Exp.size(y))), Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))),
           K.add.assoc(n, Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))) : {N.fits(32n, _) == True{} : Bool};
         N.fits.le(32n, Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))), bound, hle0, fb))
      +tc0 = OpcTree.exp(c, n, t)
      +fr_rest1 = free.opc.after.exp(1n+Nat.add(Exp.size(x), 1n+Exp.size(y)), c, n, t, tc, ftc, f_rest, K.le.refl(tc), free.opc.drop(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)), t, n, fr0))
      +t1 = Tr.Tree.set(Sx.Opc, tc0, U.U(tc), Sx.Opc.INotEqual{})
      +f_xy : {N.fits(32n, Nat.add(1n+tc, Nat.add(Exp.size(x), 1n+Exp.size(y)))) == True{} : Bool} = (%K.add.succ(tc, Nat.add(Exp.size(x), 1n+Exp.size(y))) : {N.fits(32n, _) == True{} : Bool}; f_rest)
      +fr_xy1 = free.opc.after.set.gt(Nat.add(Exp.size(x), 1n+Exp.size(y)), tc0, tc, Sx.Opc.INotEqual{}, 1n+tc, ftc, f_xy, K.le.refl(1n+tc), free.opc.tl(tc0, tc, Nat.add(Exp.size(x), 1n+Exp.size(y)), fr_rest1))
      +t2 = OpcTree.exp(x, 1n+tc, t1)
      +f_y1 : {N.fits(32n, Nat.add(nx, 1n+Exp.size(y))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(nx, 1n+Exp.size(y)), 1n+ny, K.add.succ(nx, Exp.size(y))) : {N.fits(32n, _) == True{} : Bool}; fe)
      +fr_y1 : FreeOpc(t2, nx, Nat.add(Exp.size(y), 1n)) =
        (%Equal.sym(Nat, Nat.add(Exp.size(y), 1n), 1n+Exp.size(y), nat.add1(Exp.size(y))) : FreeOpc(t2, nx, _);
         free.opc.after.exp(1n+Exp.size(y), x, 1n+tc, t1, nx, fnx, f_y1, K.le.refl(nx), free.opc.drop(Exp.size(x), 1n+Exp.size(y), t1, 1n+tc, fr_xy1)))
      +t3 = OpcTree.exp(y, nx, t2)
      +hny_f = free.opc.hd(t3, ny, 0n, free.opc.after.exp(1n, y, nx, t2, ny, fny, (%Equal.sym(Nat, Nat.add(ny, 1n), 1n+ny, nat.add1(ny)) : {N.fits(32n, _) == True{} : Bool}; fe), K.le.refl(ny), free.opc.drop(Exp.size(y), 1n, t2, nx, fr_y1)))
      +r_sel : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Select{}, [3, U.U(ny), U.U(tc), Tt.Exp.id(x, ids, U.U(1n+tc)), Tt.Exp.id(y, ids, U.U(nx))]}, rest}
      +r_y = Rw.Exp.raws(y, ids, U.U(nx), r_sel)
      +r_x = Rw.Exp.raws(x, ids, U.U(1n+tc), r_y)
      +r_t : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(c, ids, U.U(n)), ids, U.U(tc)), r_x}
      %Equal.sym(U32, Tt.Exp.next(c, U.U(n)), U.U(tc), exp.next.size(c, n)) :
        {Va.Order.go(Rw.Exp.raws(c, ids, U.U(n), Con{Rw.Test.raw(Tt.Exp.id(c, ids, U.U(n)), ids, _), Rw.Exp.raws(x, ids, U32.inc(_), Rw.Exp.raws(y, ids, Tt.Exp.next(x, U32.inc(_)), Con{De.Raw{Sx.Opc.Select{}, [3, Tt.Exp.next(y, Tt.Exp.next(x, U32.inc(_))), _, Tt.Exp.id(x, ids, U32.inc(_)), Tt.Exp.id(y, ids, Tt.Exp.next(x, U32.inc(_)))]}, rest}))}), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      %Equal.sym(U32, Tt.Exp.next(x, U.U(1n+tc)), U.U(nx), exp.next.size(x, 1n+tc)) :
        {Va.Order.go(Rw.Exp.raws(c, ids, U.U(n), Con{Rw.Test.raw(Tt.Exp.id(c, ids, U.U(n)), ids, U.U(tc)), Rw.Exp.raws(x, ids, U.U(1n+tc), Rw.Exp.raws(y, ids, _, Con{De.Raw{Sx.Opc.Select{}, [3, Tt.Exp.next(y, _), U.U(tc), Tt.Exp.id(x, ids, U.U(1n+tc)), Tt.Exp.id(y, ids, _)]}, rest}))}), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      %Equal.sym(U32, Tt.Exp.next(y, U.U(nx)), U.U(ny), exp.next.size(y, nx)) :
        {Va.Order.go(Rw.Exp.raws(c, ids, U.U(n), Con{Rw.Test.raw(Tt.Exp.id(c, ids, U.U(n)), ids, U.U(tc)), Rw.Exp.raws(x, ids, U.U(1n+tc), Rw.Exp.raws(y, ids, U.U(nx), Con{De.Raw{Sx.Opc.Select{}, [3, _, U.U(tc), Tt.Exp.id(x, ids, U.U(1n+tc)), Tt.Exp.id(y, ids, U.U(nx))]}, rest}))}), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      +htc_pos = pos.a(n, Exp.size(c), hpos)
      +hnx_pos = pos.a(1n+tc, Exp.size(x), K.lt.succ(0n, tc, htc_pos))
      order.exp(c, ids, n, r_t, t, bound, goal, hpos, K.lt.weak(tc, bound, htc_lt), fb, free.opc.take(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)), t, n, fr0),
        order.go.made(r_x, tc0, tc, Sx.Opc.INotEqual{}, bound, 9, goal, htc_pos, htc_lt, fb, free.opc.hd(tc0, tc, Nat.add(Exp.size(x), 1n+Exp.size(y)), fr_rest1),
          order.exp(x, ids, 1n+tc, r_y, t1, bound, goal, K.lt.succ(0n, tc, htc_pos), hnx_le, fb, free.opc.take(Exp.size(x), 1n+Exp.size(y), t1, 1n+tc, fr_xy1),
            order.exp(y, ids, nx, r_sel, t2, bound, goal, hnx_pos, K.lt.weak(ny, bound, hny_lt), fb, free.opc.take(Exp.size(y), 1n, t2, nx, fr_y1),
              order.go.made(rest, t3, ny, Sx.Opc.Select{}, bound, 9, goal, pos.a(nx, Exp.size(y), hnx_pos), hny_lt, fb, hny_f, k)))))
    case Sh.Exp.lane{} +hle0 Tuple{hn0, Tuple{hn1, _}} k:
      +hle2 : {Nat.is_le(2n+n, bound) == True{} : Bool} = (%nat.add2(n) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hn_lt = nat.lt.pred2(n, bound, hle2)
      +hn1_lt = K.le.lt(1n+n, bound, hle2)
      +fn1 = N.fits.le(32n, 1n+n, bound, K.lt.weak(1n+n, bound, hn1_lt), fb)
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Load{})
      +r2 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.CompositeExtract{}, [3, U.U(1n+n), U.U(n), 0]}, rest}
      +hn1_t1 = opc.set.out(True{}, t, n, Sx.Opc.Load{}, 1n+n, None{}, fits.p(n, fn1), fn1, K.le.refl(1n+n), hn1)
      order.go.made(r2, t, n, Sx.Opc.Load{}, bound, 9, goal, hpos, hn_lt, fb, hn0,
        order.go.made(rest, t1, 1n+n, Sx.Opc.CompositeExtract{}, bound, 9, goal, K.lt.succ(0n, n, hpos), hn1_lt, fb, hn1_t1, k))

def CaseFree(is_case: Bool, t: Tr.Tree<Sx.Opc>, j: Nat, c: Sh.Code) -> Data:
  match is_case:
    case True{}: FreeOpc(t, 1n+j, Cases.len(c))
    case False{}: Unit

def order.code(c: Sh.Code, is_case: Bool, +ids: Sh.Ids, +n: Nat, +m: U32, +j: Nat, +rest: List<&2, De.Raw>, +t: Tr.Tree<Sx.Opc>, +bound: Nat, +goal: Maybe<&2, Va.Order>,
  +hs: {Tf.StructOk(c, is_case) == True{} : Bool},
  +hj: {Nat.is_le(Bool.pick(Nat, is_case, Nat.add(1n+j, Cases.len(c)), 0n), n) == True{} : Bool},
  +hpos: {Nat.is_lt(0n, n) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(n, Code.size(c)), bound) == True{} : Bool},
  +fb: {N.fits(32n, bound) == True{} : Bool},
  fr: FreeOpc(t, n, Code.size(c)), cf: CaseFree(is_case, t, j, c),
  cont: {Va.Order.go(rest, Some{Va.Order{9, OpcTree.code(c, n, j, t)}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}) ->
  {Va.Order.go(Rw.Code.raws(c, ids, U.U(n), m, U.U(j), rest), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}:
  match c is_case hs hj hle fr cf cont:
    case Sh.Code.end{} _ _ _ _ _ _ k:
      k
    case Sh.Code.set{+v, +e, +d} False{} +hd _ +hle0 +fr0 _ k:
      +ne = Nat.add(n, Exp.size(e))
      +hle_d : {Nat.is_le(Nat.add(ne, Code.size(d)), bound) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(ne, Code.size(d)), Nat.add(n, Nat.add(Exp.size(e), Code.size(d))), K.add.assoc(n, Exp.size(e), Code.size(d))) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +h_le_ne = le.a(ne, Code.size(d), bound, hle_d)
      +fnd = N.fits.le(32n, Nat.add(ne, Code.size(d)), bound, hle_d, fb)
      +frd = free.opc.after.exp(Code.size(d), e, n, t, ne, fits.a(ne, Code.size(d), fnd), fnd, K.le.refl(ne), free.opc.drop(Exp.size(e), Code.size(d), t, n, fr0))
      +r1 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, v), Tt.Exp.id(e, ids, U.U(n))]}, Rw.Code.raws(d, ids, U.U(ne), m, U.U(j), rest)}
      %Equal.sym(U32, Tt.Exp.next(e, U.U(n)), U.U(ne), exp.next.size(e, n)) :
        {Va.Order.go(Rw.Exp.raws(e, ids, U.U(n), Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, v), Tt.Exp.id(e, ids, U.U(n))]}, Rw.Code.raws(d, ids, _, m, U.U(j), rest)}), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      order.exp(e, ids, n, r1, t, bound, goal, hpos, h_le_ne, fb, free.opc.take(Exp.size(e), Code.size(d), t, n, fr0),
        order.code(d, False{}, ids, ne, m, j, rest, OpcTree.exp(e, n, t), bound, goal, hd, nat.le.zero(ne), pos.a(n, Exp.size(e), hpos), hle_d, fb, frd, Unit{}, k))
    case Sh.Code.put{+b, +i, +e, +d} False{} +hd _ +hle0 +fr0 _ k:
      +ni = Nat.add(n, Exp.size(i))
      +p = Nat.add(ni, Exp.size(e))
      +hle_d : {Nat.is_le(Nat.add(1n+p, Code.size(d)), bound) == True{} : Bool} = (%eq.put(n, Exp.size(i), Exp.size(e), Code.size(d)) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hp_lt = K.le.lt(p, bound, le.a(1n+p, Code.size(d), bound, hle_d))
      +h_le_ni = le.a(ni, Exp.size(e), bound, K.lt.weak(p, bound, hp_lt))
      +fd = N.fits.le(32n, Nat.add(1n+p, Code.size(d)), bound, hle_d, fb)
      +fp = fits.p(p, fits.a(1n+p, Code.size(d), fd))
      +fni = fits.a(ni, Exp.size(e), fp)
      +f_ed : {N.fits(32n, Nat.add(ni, Nat.add(Exp.size(e), 1n+Code.size(d)))) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(ni, Nat.add(Exp.size(e), 1n+Code.size(d))), Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))), K.add.assoc(n, Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))) : {N.fits(32n, _) == True{} : Bool};
         N.fits.le(32n, Nat.add(n, Nat.add(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)))), bound, hle0, fb))
      +ti = OpcTree.exp(i, n, t)
      +fr_ed1 = free.opc.after.exp(Nat.add(Exp.size(e), 1n+Code.size(d)), i, n, t, ni, fni, f_ed, K.le.refl(ni), free.opc.drop(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)), t, n, fr0))
      +f_pd : {N.fits(32n, Nat.add(p, 1n+Code.size(d))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(p, 1n+Code.size(d)), 1n+Nat.add(p, Code.size(d)), K.add.succ(p, Code.size(d))) : {N.fits(32n, _) == True{} : Bool}; fd)
      +te = OpcTree.exp(e, ni, ti)
      +fr_pd1 = free.opc.after.exp(1n+Code.size(d), e, ni, ti, p, fp, f_pd, K.le.refl(p), free.opc.drop(Exp.size(e), 1n+Code.size(d), ti, ni, fr_ed1))
      +tp = Tr.Tree.set(Sx.Opc, te, U.U(p), Sx.Opc.AccessChain{})
      +frd = free.opc.after.set.gt(Code.size(d), te, p, Sx.Opc.AccessChain{}, 1n+p, fp, fd, K.le.refl(1n+p), free.opc.tl(te, p, Code.size(d), fr_pd1))
      +r_st : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Store{}, [U.U(p), Tt.Exp.id(e, ids, U.U(ni)), 32]}, Rw.Code.raws(d, ids, U.U(1n+p), m, U.U(j), rest)}
      +r_pl : List<&2, De.Raw> = Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, U.U(n)), ids, U.U(p)), r_st}
      +r_e = Rw.Exp.raws(e, ids, U.U(ni), r_pl)
      %Equal.sym(U32, Tt.Exp.next(i, U.U(n)), U.U(ni), exp.next.size(i, n)) :
        {Va.Order.go(Rw.Exp.raws(i, ids, U.U(n), Rw.Exp.raws(e, ids, _, Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, U.U(n)), ids, Tt.Exp.next(e, _)), Con{De.Raw{Sx.Opc.Store{}, [Tt.Exp.next(e, _), Tt.Exp.id(e, ids, _), 32]}, Rw.Code.raws(d, ids, U32.inc(Tt.Exp.next(e, _)), m, U.U(j), rest)}})), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      %Equal.sym(U32, Tt.Exp.next(e, U.U(ni)), U.U(p), exp.next.size(e, ni)) :
        {Va.Order.go(Rw.Exp.raws(i, ids, U.U(n), Rw.Exp.raws(e, ids, U.U(ni), Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, U.U(n)), ids, _), Con{De.Raw{Sx.Opc.Store{}, [_, Tt.Exp.id(e, ids, U.U(ni)), 32]}, Rw.Code.raws(d, ids, U32.inc(_), m, U.U(j), rest)}})), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      +hni_pos = pos.a(n, Exp.size(i), hpos)
      +hp_pos = pos.a(ni, Exp.size(e), hni_pos)
      order.exp(i, ids, n, r_e, t, bound, goal, hpos, h_le_ni, fb, free.opc.take(Exp.size(i), Nat.add(Exp.size(e), 1n+Code.size(d)), t, n, fr0),
        order.exp(e, ids, ni, r_pl, ti, bound, goal, hni_pos, K.lt.weak(p, bound, hp_lt), fb, free.opc.take(Exp.size(e), 1n+Code.size(d), ti, ni, fr_ed1),
          order.go.made(r_st, te, p, Sx.Opc.AccessChain{}, bound, 9, goal, hp_pos, hp_lt, fb, free.opc.hd(te, p, Code.size(d), fr_pd1),
            order.code(d, False{}, ids, 1n+p, m, j, rest, tp, bound, goal, hd, nat.le.zero(1n+p), K.lt.succ(0n, p, hp_pos), hle_d, fb, frd, Unit{}, k))))
    case Sh.Code.if{+e, +a, +b, +d} False{} +hi _ +hle0 +fr0 _ k:
      +ha = K.and.l(Tf.StructOk(a, False{}), Tf.StructOk(b, False{}) && Tf.StructOk(d, False{}), hi)
      +hbd = K.and.r(Tf.StructOk(a, False{}), Tf.StructOk(b, False{}) && Tf.StructOk(d, False{}), hi)
      +hb = K.and.l(Tf.StructOk(b, False{}), Tf.StructOk(d, False{}), hbd)
      +hd = K.and.r(Tf.StructOk(b, False{}), Tf.StructOk(d, False{}), hbd)
      +l = Nat.add(n, Exp.size(e))
      +na : Nat = 4n+l
      +nb = Nat.add(na, Code.size(a))
      +nd = Nat.add(nb, Code.size(b))
      +s_abd = Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(d)))
      +hle_d : {Nat.is_le(Nat.add(nd, Code.size(d)), bound) == True{} : Bool} = (%eq.k.op(4n, n, Exp.size(e), Code.size(a), Code.size(b), Code.size(d)) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hnd_le = le.a(nd, Code.size(d), bound, hle_d)
      +hnb_le = le.a(nb, Code.size(b), bound, hnd_le)
      +hl3_lt = K.le.lt(3n+l, bound, le.a(na, Code.size(a), bound, hnb_le))
      +hl2_lt = K.lt.pred(2n+l, bound, hl3_lt)
      +hl1_lt = K.lt.pred(1n+l, bound, hl2_lt)
      +hl_lt = K.lt.pred(l, bound, hl1_lt)
      +fd = N.fits.le(32n, Nat.add(nd, Code.size(d)), bound, hle_d, fb)
      +fnd = fits.a(nd, Code.size(d), fd)
      +fnb = fits.a(nb, Code.size(b), fnd)
      +fl3 = fits.p(3n+l, fits.a(na, Code.size(a), fnb))
      +fl2 = fits.p(2n+l, fl3)
      +fl1 = fits.p(1n+l, fl2)
      +fl = fits.p(l, fl1)
      +f_4 : {N.fits(32n, Nat.add(l, 4n+s_abd)) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(l, 4n+s_abd), Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)), K.add.assoc(n, Exp.size(e), 4n+s_abd)) : {N.fits(32n, _) == True{} : Bool};
         N.fits.le(32n, Nat.add(n, Nat.add(Exp.size(e), 4n+s_abd)), bound, hle0, fb))
      +te = OpcTree.exp(e, n, t)
      +fr_4 = free.opc.after.exp(4n+s_abd, e, n, t, l, fl, f_4, K.le.refl(l), free.opc.drop(Exp.size(e), 4n+s_abd, t, n, fr0))
      +fr_3 = free.opc.tl(te, l, 3n+s_abd, fr_4)
      +fr_2 = free.opc.tl(te, 1n+l, 2n+s_abd, fr_3)
      +fr_1 = free.opc.tl(te, 2n+l, 1n+s_abd, fr_2)
      +f_abd : {N.fits(32n, Nat.add(na, s_abd)) == True{} : Bool} = (%nat.add4.l(l, s_abd) : {N.fits(32n, _) == True{} : Bool}; f_4)
      +t0a = Tr.Tree.set(Sx.Opc, te, U.U(3n+l), Sx.Opc.INotEqual{})
      +t1 = Tr.Tree.set(Sx.Opc, t0a, U.U(1n+l), Sx.Opc.Label{})
      +hl1_t0a = opc.set.out(False{}, te, 3n+l, Sx.Opc.INotEqual{}, 1n+l, None{}, fl3, fl1, K.lt.succ(1n+l, 2n+l, Rw.nat.lt.succ(1n+l)), free.opc.hd(te, 1n+l, 2n+s_abd, fr_3))
      +fr_abd1 = free.opc.after.set.gt(s_abd, t0a, 1n+l, Sx.Opc.Label{}, na, fl1, f_abd, le.k(2n, 2n+l),
        free.opc.after.set.gt(s_abd, te, 3n+l, Sx.Opc.INotEqual{}, na, fl3, f_abd, K.le.refl(na), free.opc.tl(te, 3n+l, s_abd, fr_1)))
      +ta = OpcTree.code(a, na, j, t1)
      +hl2_ta = opc.code.out(a, False{}, False{}, na, j, t1, 2n+l, None{}, ha, nat.le.zero(na), fnb, fl2, K.lt.succ(2n+l, 3n+l, Rw.nat.lt.succ(2n+l)),
        opc.set.out(True{}, t0a, 1n+l, Sx.Opc.Label{}, 2n+l, None{}, fl1, fl2, K.le.refl(2n+l),
          opc.set.out(False{}, te, 3n+l, Sx.Opc.INotEqual{}, 2n+l, None{}, fl3, fl2, Rw.nat.lt.succ(2n+l), free.opc.hd(te, 2n+l, 1n+s_abd, fr_2))))
      +t2 = Tr.Tree.set(Sx.Opc, ta, U.U(2n+l), Sx.Opc.Label{})
      +f_bd : {N.fits(32n, Nat.add(nb, Nat.add(Code.size(b), Code.size(d)))) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(nb, Nat.add(Code.size(b), Code.size(d))), Nat.add(na, s_abd), K.add.assoc(na, Code.size(a), Nat.add(Code.size(b), Code.size(d)))) : {N.fits(32n, _) == True{} : Bool}; f_abd)
      +fr_bd1 = free.opc.after.set.gt(Nat.add(Code.size(b), Code.size(d)), ta, 2n+l, Sx.Opc.Label{}, nb, fl2, f_bd,
        K.le.trans(3n+l, na, nb, le.k(1n, 3n+l), K.le.add(na, Code.size(a))),
        free.opc.after.code.above(Nat.add(Code.size(b), Code.size(d)), a, False{}, na, j, t1, nb, ha, nat.le.zero(na), fnb, f_bd, K.le.refl(nb), free.opc.drop(Code.size(a), Nat.add(Code.size(b), Code.size(d)), t1, na, fr_abd1)))
      +tb = OpcTree.code(b, nb, j, t2)
      +hl_lt_na = K.lt.succ(l, 3n+l, K.lt.succ(l, 2n+l, K.lt.succ(l, 1n+l, Rw.nat.lt.succ(l))))
      +hl0_tb = opc.code.out(b, False{}, False{}, nb, j, t2, l, None{}, hb, nat.le.zero(nb), fnd, fl, K.lt.le.lt(l, na, nb, hl_lt_na, K.le.add(na, Code.size(a))),
        opc.set.out(False{}, ta, 2n+l, Sx.Opc.Label{}, l, None{}, fl2, fl, K.lt.succ(l, 1n+l, Rw.nat.lt.succ(l)),
          opc.code.out(a, False{}, False{}, na, j, t1, l, None{}, ha, nat.le.zero(na), fnb, fl, hl_lt_na,
            opc.set.out(False{}, t0a, 1n+l, Sx.Opc.Label{}, l, None{}, fl1, fl, Rw.nat.lt.succ(l),
              opc.set.out(False{}, te, 3n+l, Sx.Opc.INotEqual{}, l, None{}, fl3, fl, K.lt.succ(l, 2n+l, K.lt.succ(l, 1n+l, Rw.nat.lt.succ(l))), free.opc.hd(te, l, 3n+s_abd, fr_4))))))
      +t3 = Tr.Tree.set(Sx.Opc, tb, U.U(l), Sx.Opc.Label{})
      +frd = free.opc.after.set.gt(Code.size(d), tb, l, Sx.Opc.Label{}, nd, fl, fd,
        K.le.trans(1n+l, na, nd, le.k(3n, 1n+l), K.le.trans(na, nb, nd, K.le.add(na, Code.size(a)), K.le.add(nb, Code.size(b)))),
        free.opc.after.code.above(Code.size(d), b, False{}, nb, j, t2, nd, hb, nat.le.zero(nb), fnd, fd, K.le.refl(nd), free.opc.drop(Code.size(b), Code.size(d), t2, nb, fr_bd1)))
      +rd = Rw.Code.raws(d, ids, U.U(nd), m, U.U(j), rest)
      +rbl : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [U.U(l)]}, Con{De.Raw{Sx.Opc.Label{}, [U.U(l)]}, rd}}
      +rb = Rw.Code.raws(b, ids, U.U(nb), m, U.U(j), rbl)
      +rab : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [U.U(l)]}, Con{De.Raw{Sx.Opc.Label{}, [U.U(2n+l)]}, rb}}
      +ra = Rw.Code.raws(a, ids, U.U(na), m, U.U(j), rab)
      +rsm : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.SelectionMerge{}, [U.U(l), 0]}, Con{De.Raw{Sx.Opc.BranchConditional{}, [U.U(3n+l), U.U(1n+l), U.U(2n+l)]}, Con{De.Raw{Sx.Opc.Label{}, [U.U(1n+l)]}, ra}}}
      +rt : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(e, ids, U.U(n)), ids, U.U(3n+l)), rsm}
      +el4 = u32.add4(l)
      +enb : {Tt.Code.next(a, U32.add(U.U(l), 4)) == U.U(nb) : U32} = (%Equal.sym(U32, U32.add(U.U(l), 4), U.U(na), el4) : {Tt.Code.next(a, _) == U.U(nb) : U32}; code.next.size(a, na))
      +end_e : {Tt.Code.next(b, Tt.Code.next(a, U32.add(U.U(l), 4))) == U.U(nd) : U32} = (%Equal.sym(U32, Tt.Code.next(a, U32.add(U.U(l), 4)), U.U(nb), enb) : {Tt.Code.next(b, _) == U.U(nd) : U32}; code.next.size(b, nb))
      %Equal.sym(U32, Tt.Exp.next(e, U.U(n)), U.U(l), exp.next.size(e, n)) :
        {Va.Order.go(Raw.if(e, a, b, d, ids, U.U(n), m, U.U(j), rest, _, U32.add(_, 1), U32.add(_, 2), U32.add(_, 3), U32.add(_, 4), Tt.Code.next(a, U32.add(_, 4)), Tt.Code.next(b, Tt.Code.next(a, U32.add(_, 4)))), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      %Equal.sym(U32, Tt.Code.next(b, Tt.Code.next(a, U32.add(U.U(l), 4))), U.U(nd), end_e) :
        {Va.Order.go(Raw.if(e, a, b, d, ids, U.U(n), m, U.U(j), rest, U.U(l), U32.add(U.U(l), 1), U32.add(U.U(l), 2), U32.add(U.U(l), 3), U32.add(U.U(l), 4), Tt.Code.next(a, U32.add(U.U(l), 4)), _), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      %Equal.sym(U32, Tt.Code.next(a, U32.add(U.U(l), 4)), U.U(nb), enb) :
        {Va.Order.go(Raw.if(e, a, b, d, ids, U.U(n), m, U.U(j), rest, U.U(l), U32.add(U.U(l), 1), U32.add(U.U(l), 2), U32.add(U.U(l), 3), U32.add(U.U(l), 4), _, U.U(nd)), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      %Equal.sym(U32, U32.add(U.U(l), 4), U.U(na), el4) :
        {Va.Order.go(Raw.if(e, a, b, d, ids, U.U(n), m, U.U(j), rest, U.U(l), U32.add(U.U(l), 1), U32.add(U.U(l), 2), U32.add(U.U(l), 3), _, U.U(nb), U.U(nd)), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      %Equal.sym(U32, U32.add(U.U(l), 3), U.U(3n+l), u32.add3(l)) :
        {Va.Order.go(Raw.if(e, a, b, d, ids, U.U(n), m, U.U(j), rest, U.U(l), U32.add(U.U(l), 1), U32.add(U.U(l), 2), _, U.U(na), U.U(nb), U.U(nd)), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      %Equal.sym(U32, U32.add(U.U(l), 2), U.U(2n+l), u32.add2(l)) :
        {Va.Order.go(Raw.if(e, a, b, d, ids, U.U(n), m, U.U(j), rest, U.U(l), U32.add(U.U(l), 1), _, U.U(3n+l), U.U(na), U.U(nb), U.U(nd)), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      %Equal.sym(U32, U32.add(U.U(l), 1), U.U(1n+l), u32.add1(l)) :
        {Va.Order.go(Raw.if(e, a, b, d, ids, U.U(n), m, U.U(j), rest, U.U(l), _, U.U(2n+l), U.U(3n+l), U.U(na), U.U(nb), U.U(nd)), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      +hl_pos = pos.a(n, Exp.size(e), hpos)
      +hl1_pos = K.lt.succ(0n, l, hl_pos)
      +hl2_pos = K.lt.succ(0n, 1n+l, hl1_pos)
      +hl3_pos = K.lt.succ(0n, 2n+l, hl2_pos)
      +hna_pos = K.lt.succ(0n, 3n+l, hl3_pos)
      +hnb_pos = pos.a(na, Code.size(a), hna_pos)
      order.exp(e, ids, n, rt, t, bound, goal, hpos, K.lt.weak(l, bound, hl_lt), fb, free.opc.take(Exp.size(e), 4n+s_abd, t, n, fr0),
        order.go.made(rsm, te, 3n+l, Sx.Opc.INotEqual{}, bound, 9, goal, hl3_pos, hl3_lt, fb, free.opc.hd(te, 3n+l, s_abd, fr_1),
          order.go.made(ra, t0a, 1n+l, Sx.Opc.Label{}, bound, 9, goal, hl1_pos, hl1_lt, fb, hl1_t0a,
            order.code(a, False{}, ids, na, m, j, rab, t1, bound, goal, ha, nat.le.zero(na), hna_pos, hnb_le, fb, free.opc.take(Code.size(a), Nat.add(Code.size(b), Code.size(d)), t1, na, fr_abd1), Unit{},
              order.go.made(rb, ta, 2n+l, Sx.Opc.Label{}, bound, 9, goal, hl2_pos, hl2_lt, fb, hl2_ta,
                order.code(b, False{}, ids, nb, m, j, rbl, t2, bound, goal, hb, nat.le.zero(nb), hnb_pos, hnd_le, fb, free.opc.take(Code.size(b), Code.size(d), t2, nb, fr_bd1), Unit{},
                  order.go.made(rd, tb, l, Sx.Opc.Label{}, bound, 9, goal, hl_pos, hl_lt, fb, hl0_tb,
                    order.code(d, False{}, ids, nd, m, j, rest, t3, bound, goal, hd, nat.le.zero(nd), pos.a(nb, Code.size(b), hnb_pos), hle_d, fb, frd, Unit{}, k))))))))
    case Sh.Code.switch{+e, +cs, +d} False{} +hsw _ +hle0 +fr0 _ k:
      +hcs = K.and.l(Tf.StructOk(cs, True{}), Tf.StructOk(d, False{}), hsw)
      +hd = K.and.r(Tf.StructOk(cs, True{}), Tf.StructOk(d, False{}), hsw)
      +l = Nat.add(n, Exp.size(e))
      +na = Nat.add(1n+l, Cases.len(cs))
      +nd = Nat.add(na, Code.size(cs))
      +s_cd = Nat.add(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)))
      +hle_d : {Nat.is_le(Nat.add(nd, Code.size(d)), bound) == True{} : Bool} = (%eq.k.op(1n, n, Exp.size(e), Cases.len(cs), Code.size(cs), Code.size(d)) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hnd_le = le.a(nd, Code.size(d), bound, hle_d)
      +hl_lt = K.le.lt(l, bound, le.a(1n+l, Cases.len(cs), bound, le.a(na, Code.size(cs), bound, hnd_le)))
      +fd = N.fits.le(32n, Nat.add(nd, Code.size(d)), bound, hle_d, fb)
      +fnd = fits.a(nd, Code.size(d), fd)
      +fl = fits.p(l, fits.a(1n+l, Cases.len(cs), fits.a(na, Code.size(cs), fnd)))
      +f_1 : {N.fits(32n, Nat.add(l, 1n+s_cd)) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(l, 1n+s_cd), Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)), K.add.assoc(n, Exp.size(e), 1n+s_cd)) : {N.fits(32n, _) == True{} : Bool};
         N.fits.le(32n, Nat.add(n, Nat.add(Exp.size(e), 1n+s_cd)), bound, hle0, fb))
      +te = OpcTree.exp(e, n, t)
      +fr_1 = free.opc.after.exp(1n+s_cd, e, n, t, l, fl, f_1, K.le.refl(l), free.opc.drop(Exp.size(e), 1n+s_cd, t, n, fr0))
      +fr_scd = free.opc.tl(te, l, s_cd, fr_1)
      +fr_cd = free.opc.drop(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)), te, 1n+l, fr_scd)
      +tcs = OpcTree.code(cs, na, l, te)
      +hl0_tcs = opc.code.out(cs, True{}, False{}, na, l, te, l, None{}, hcs, K.le.refl(na), fnd, fl, Rw.nat.lt.succ(l), free.opc.hd(te, l, s_cd, fr_1))
      +t1 = Tr.Tree.set(Sx.Opc, tcs, U.U(l), Sx.Opc.Label{})
      +frd = free.opc.after.set.gt(Code.size(d), tcs, l, Sx.Opc.Label{}, nd, fl, fd,
        K.le.trans(1n+l, na, nd, K.le.add(1n+l, Cases.len(cs)), K.le.add(na, Code.size(cs))),
        free.opc.after.code.above(Code.size(d), cs, True{}, na, l, te, nd, hcs, K.le.refl(na), fnd, fd, K.le.refl(nd), free.opc.drop(Code.size(cs), Code.size(d), te, na, fr_cd)))
      +rd = Rw.Code.raws(d, ids, U.U(nd), m, U.U(j), rest)
      +rl0 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [U.U(l)]}, rd}
      +rcs = Rw.Code.raws(cs, ids, U.U(na), U.U(l), U.U(l), rl0)
      +rsm : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.SelectionMerge{}, [U.U(l), 0]}, Con{De.Raw{Sx.Opc.Switch{}, Con{Tt.Exp.id(e, ids, U.U(n)), Con{U.U(l), Sh.Cases.words(cs, 0, U.U(l))}}}, rcs}}
      +ena = cases.count.len(cs, 1n+l)
      +end_e : {Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(U.U(l)))) == U.U(nd) : U32} = (%Equal.sym(U32, Tt.Cases.count(cs, U32.inc(U.U(l))), U.U(na), ena) : {Tt.Code.next(cs, _) == U.U(nd) : U32}; code.next.size(cs, na))
      %Equal.sym(U32, Tt.Exp.next(e, U.U(n)), U.U(l), exp.next.size(e, n)) :
        {Va.Order.go(Raw.switch(e, cs, d, ids, U.U(n), m, U.U(j), rest, _, Tt.Cases.count(cs, U32.inc(_)), Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(_)))), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      %Equal.sym(U32, Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(U.U(l)))), U.U(nd), end_e) :
        {Va.Order.go(Raw.switch(e, cs, d, ids, U.U(n), m, U.U(j), rest, U.U(l), Tt.Cases.count(cs, U32.inc(U.U(l))), _), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      %Equal.sym(U32, Tt.Cases.count(cs, U32.inc(U.U(l))), U.U(na), ena) :
        {Va.Order.go(Raw.switch(e, cs, d, ids, U.U(n), m, U.U(j), rest, U.U(l), _, U.U(nd)), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      +hl_pos = pos.a(n, Exp.size(e), hpos)
      +hna_pos = pos.a(1n+l, Cases.len(cs), K.lt.succ(0n, l, hl_pos))
      order.exp(e, ids, n, rsm, t, bound, goal, hpos, K.lt.weak(l, bound, hl_lt), fb, free.opc.take(Exp.size(e), 1n+s_cd, t, n, fr0),
        order.code(cs, True{}, ids, na, U.U(l), l, rl0, te, bound, goal, hcs, K.le.refl(na), hna_pos, hnd_le, fb,
          free.opc.take(Code.size(cs), Code.size(d), te, na, fr_cd), free.opc.take(Cases.len(cs), Nat.add(Code.size(cs), Code.size(d)), te, 1n+l, fr_scd),
          order.go.made(rd, tcs, l, Sx.Opc.Label{}, bound, 9, goal, hl_pos, hl_lt, fb, hl0_tcs,
            order.code(d, False{}, ids, nd, m, j, rest, t1, bound, goal, hd, nat.le.zero(nd), pos.a(na, Code.size(cs), hna_pos), hle_d, fb, frd, Unit{}, k))))
    case Sh.Code.case{+a, +cs} True{} +hc +hj0 +hle0 +fr0 Tuple{hj1_f, cf_rest} k:
      +ha = K.and.l(Tf.StructOk(a, False{}), Tf.StructOk(cs, True{}), hc)
      +hcs = K.and.r(Tf.StructOk(a, False{}), Tf.StructOk(cs, True{}), hc)
      +na = Nat.add(n, Code.size(a))
      +hle_cs : {Nat.is_le(Nat.add(na, Code.size(cs)), bound) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(na, Code.size(cs)), Nat.add(n, Nat.add(Code.size(a), Code.size(cs))), K.add.assoc(n, Code.size(a), Code.size(cs))) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hna_le = le.a(na, Code.size(cs), bound, hle_cs)
      +hn_le = le.a(n, Code.size(a), bound, hna_le)
      +hj1 : {Nat.is_le(Nat.add(2n+j, Cases.len(cs)), n) == True{} : Bool} = (%K.add.succ(1n+j, Cases.len(cs)) : {Nat.is_le(_, n) == True{} : Bool}; hj0)
      +hj2_le_n = le.a(2n+j, Cases.len(cs), n, hj1)
      +hj1_lt = K.lt.le.lt(1n+j, n, bound, K.le.lt(1n+j, n, hj2_le_n), hn_le)
      +f_cs = N.fits.le(32n, Nat.add(na, Code.size(cs)), bound, hle_cs, fb)
      +fna = fits.a(na, Code.size(cs), f_cs)
      +f_lbl = N.fits.le(32n, Nat.add(2n+j, Cases.len(cs)), bound, K.le.trans(Nat.add(2n+j, Cases.len(cs)), n, bound, hj1, hn_le), fb)
      +fj1 = fits.p(1n+j, fits.a(2n+j, Cases.len(cs), f_lbl))
      +t1 = Tr.Tree.set(Sx.Opc, t, U.U(1n+j), Sx.Opc.Label{})
      +fr1 = free.opc.after.set.gt(Code.size(Sh.Code.case{a, cs}), t, 1n+j, Sx.Opc.Label{}, n, fj1, N.fits.le(32n, Nat.add(n, Code.size(Sh.Code.case{a, cs})), bound, hle0, fb), hj2_le_n, fr0)
      +ta = OpcTree.code(a, n, j, t1)
      +fr_cs = free.opc.after.code.above(Code.size(cs), a, False{}, n, j, t1, na, ha, nat.le.zero(n), fna, f_cs, K.le.refl(na), free.opc.drop(Code.size(a), Code.size(cs), t1, n, fr1))
      +cf_cs = free.opc.after.code.below(Cases.len(cs), a, False{}, n, j, t1, 2n+j, ha, nat.le.zero(n), fna, f_lbl, hj1, free.opc.after.set.gt(Cases.len(cs), t, 1n+j, Sx.Opc.Label{}, 2n+j, fj1, f_lbl, K.le.refl(2n+j), cf_rest))
      +rbr : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [m]}, Rw.Code.raws(cs, ids, U.U(na), m, U.U(1n+j), rest)}
      +ra = Rw.Code.raws(a, ids, U.U(n), m, U.U(j), rbr)
      %Equal.sym(U32, Tt.Code.next(a, U.U(n)), U.U(na), code.next.size(a, n)) :
        {Va.Order.go(Con{De.Raw{Sx.Opc.Label{}, [U.U(1n+j)]}, Rw.Code.raws(a, ids, U.U(n), m, U.U(j), Con{De.Raw{Sx.Opc.Branch{}, [m]}, Rw.Code.raws(cs, ids, _, m, U.U(1n+j), rest)})}, Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
      order.go.made(ra, t, 1n+j, Sx.Opc.Label{}, bound, 9, goal, {==}, hj1_lt, fb, hj1_f,
        order.code(a, False{}, ids, n, m, j, rbr, t1, bound, goal, ha, nat.le.zero(n), hpos, hna_le, fb, free.opc.take(Code.size(a), Code.size(cs), t1, n, fr1), Unit{},
          order.code(cs, True{}, ids, na, m, 1n+j, rest, ta, bound, goal, hcs, K.le.trans(Nat.add(2n+j, Cases.len(cs)), n, na, hj1, K.le.add(n, Code.size(a))),
            pos.a(n, Code.size(a), hpos), hle_cs, fb, fr_cs, cf_cs, k)))
    case Sh.Code.set{v, e, d} True{} h _ _ _ _ _: K.ff({Va.Order.go(Rw.Code.raws(Sh.Code.set{v, e, d}, ids, U.U(n), m, U.U(j), rest), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}, h)
    case Sh.Code.put{b, i, e, d} True{} h _ _ _ _ _: K.ff({Va.Order.go(Rw.Code.raws(Sh.Code.put{b, i, e, d}, ids, U.U(n), m, U.U(j), rest), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}, h)
    case Sh.Code.if{e, a, b, d} True{} h _ _ _ _ _: K.ff({Va.Order.go(Rw.Code.raws(Sh.Code.if{e, a, b, d}, ids, U.U(n), m, U.U(j), rest), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}, h)
    case Sh.Code.switch{e, cs, d} True{} h _ _ _ _ _: K.ff({Va.Order.go(Rw.Code.raws(Sh.Code.switch{e, cs, d}, ids, U.U(n), m, U.U(j), rest), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}, h)
    case Sh.Code.case{a, cs} False{} h _ _ _ _ _: K.ff({Va.Order.go(Rw.Code.raws(Sh.Code.case{a, cs}, ids, U.U(n), m, U.U(j), rest), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}, h)

def order.loop(+h: Nat, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +rest: List<&2, De.Raw>, +t0: Tr.Tree<Sx.Opc>, +bound: Nat, +goal: Maybe<&2, Va.Order>,
  +sb: {Tf.StructOk(b, False{}) == True{} : Bool}, +sc: {Tf.StructOk(c, False{}) == True{} : Bool},
  +hpos: {Nat.is_lt(0n, h) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(h, 5n+Nat.add(Exp.size(t), Nat.add(Code.size(b), Code.size(c)))), bound) == True{} : Bool},
  +fb: {N.fits(32n, bound) == True{} : Bool},
  +fr0: FreeOpc(t0, h, 5n+Nat.add(Exp.size(t), Nat.add(Code.size(b), Code.size(c)))),
  cont: {Va.Order.go(rest, Some{Va.Order{9, OpcTree.loop(h, t, b, c, t0)}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}) ->
  {Va.Order.go(Rw.Loop.raws(U.U(h), t, b, c, ids, rest), Some{Va.Order{9, t0}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}:
  +nt : Nat = 4n+h
  +y = Nat.add(nt, Exp.size(t))
  +nb : Nat = 1n+y
  +nc = Nat.add(nb, Code.size(b))
  +s_bc = Nat.add(Code.size(b), Code.size(c))
  +s_tbc = Nat.add(Exp.size(t), s_bc)
  +eq_5 : {Nat.add(h, 5n+s_tbc) == 5n+Nat.add(h, s_tbc) : Nat} = add.k(5n, h, s_tbc)
  +eq_end : {Nat.add(h, 5n+s_tbc) == Nat.add(nc, Code.size(c)) : Nat} =
    (%Equal.sym(Nat, Nat.add(nc, Code.size(c)), Nat.add(nb, s_bc), K.add.assoc(nb, Code.size(b), Code.size(c))) : {Nat.add(h, 5n+s_tbc) == _ : Nat};
     %Equal.sym(Nat, Nat.add(nb, s_bc), 5n+Nat.add(h, s_tbc), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(y, s_bc), 4n+Nat.add(h, s_tbc), K.add.assoc(nt, Exp.size(t), s_bc))) : {Nat.add(h, 5n+s_tbc) == _ : Nat};
     eq_5)
  +hle_c : {Nat.is_le(Nat.add(nc, Code.size(c)), bound) == True{} : Bool} = (%eq_end : {Nat.is_le(_, bound) == True{} : Bool}; hle)
  +hnc_le = le.a(nc, Code.size(c), bound, hle_c)
  +hy_lt = K.le.lt(y, bound, le.a(nb, Code.size(b), bound, hnc_le))
  +hh3_lt = K.le.lt(3n+h, bound, le.a(nt, Exp.size(t), bound, K.lt.weak(y, bound, hy_lt)))
  +hh2_lt = K.lt.pred(2n+h, bound, hh3_lt)
  +hh1_lt = K.lt.pred(1n+h, bound, hh2_lt)
  +hh_lt = K.lt.pred(h, bound, hh1_lt)
  +fc = N.fits.le(32n, Nat.add(nc, Code.size(c)), bound, hle_c, fb)
  +fnc = fits.a(nc, Code.size(c), fc)
  +fy = fits.p(y, fits.a(nb, Code.size(b), fnc))
  +fh3 = fits.p(3n+h, fits.a(nt, Exp.size(t), fy))
  +fh2 = fits.p(2n+h, fh3)
  +fh1 = fits.p(1n+h, fh2)
  +fh0 = fits.p(h, fh1)
  +fr1 = free.opc.tl(t0, h, 4n+s_tbc, fr0)
  +fr2 = free.opc.tl(t0, 1n+h, 3n+s_tbc, fr1)
  +fr3 = free.opc.tl(t0, 2n+h, 2n+s_tbc, fr2)
  +t1 = Tr.Tree.set(Sx.Opc, t0, U.U(h), Sx.Opc.Label{})
  +f_1tbc : {N.fits(32n, Nat.add(nt, 1n+s_tbc)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(nt, 1n+s_tbc), 5n+Nat.add(h, s_tbc), K.add.succ(nt, s_tbc)) : {N.fits(32n, _) == True{} : Bool};
     %eq_5 : {N.fits(32n, _) == True{} : Bool}; N.fits.le(32n, Nat.add(h, 5n+s_tbc), bound, hle, fb))
  +fr_tb1 : FreeOpc(t1, nt, Nat.add(Exp.size(t), 1n+s_bc)) =
    (%Equal.sym(Nat, Nat.add(Exp.size(t), 1n+s_bc), 1n+s_tbc, K.add.succ(Exp.size(t), s_bc)) : FreeOpc(t1, nt, _);
     free.opc.after.set.gt(1n+s_tbc, t0, h, Sx.Opc.Label{}, nt, fh0, f_1tbc, le.k(3n, 1n+h), free.opc.tl(t0, 3n+h, 1n+s_tbc, fr3)))
  +te = OpcTree.exp(t, nt, t1)
  +f_ybc : {N.fits(32n, Nat.add(y, 1n+s_bc)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(y, 1n+s_bc), 1n+Nat.add(y, s_bc), K.add.succ(y, s_bc)) : {N.fits(32n, _) == True{} : Bool};
     %K.add.assoc(nb, Code.size(b), Code.size(c)) : {N.fits(32n, _) == True{} : Bool}; fc)
  +fr_ybc = free.opc.after.exp(1n+s_bc, t, nt, t1, y, fy, f_ybc, K.le.refl(y), free.opc.drop(Exp.size(t), 1n+s_bc, t1, nt, fr_tb1))
  +t2 = Tr.Tree.set(Sx.Opc, te, U.U(y), Sx.Opc.INotEqual{})
  +h1_nt = K.lt.succ(1n+h, 3n+h, K.lt.succ(1n+h, 2n+h, Rw.nat.lt.succ(1n+h)))
  +h2_nt = K.lt.succ(2n+h, 3n+h, Rw.nat.lt.succ(2n+h))
  +h3_nt = Rw.nat.lt.succ(3n+h)
  +hnt_nb = K.le.succ(nt, y, K.le.add(nt, Exp.size(t)))
  +hh1_t2 = opc.set.out(False{}, te, y, Sx.Opc.INotEqual{}, 1n+h, None{}, fy, fh1, K.lt.le.lt(1n+h, nt, y, h1_nt, K.le.add(nt, Exp.size(t))),
    opc.exp.out(t, False{}, nt, t1, 1n+h, None{}, fy, fh1, h1_nt,
      opc.set.out(True{}, t0, h, Sx.Opc.Label{}, 1n+h, None{}, fh0, fh1, K.le.refl(1n+h), free.opc.hd(t0, 1n+h, 3n+s_tbc, fr1))))
  +t3 = Tr.Tree.set(Sx.Opc, t2, U.U(1n+h), Sx.Opc.Label{})
  +f_bc : {N.fits(32n, Nat.add(nb, s_bc)) == True{} : Bool} = (%K.add.succ(y, s_bc) : {N.fits(32n, _) == True{} : Bool}; f_ybc)
  +fr_bc1 = free.opc.after.set.gt(s_bc, t2, 1n+h, Sx.Opc.Label{}, nb, fh1, f_bc,
    K.le.trans(2n+h, nt, nb, le.k(2n, 2n+h), hnt_nb),
    free.opc.after.set.gt(s_bc, te, y, Sx.Opc.INotEqual{}, nb, fy, f_bc, K.le.refl(nb), free.opc.tl(te, y, s_bc, fr_ybc)))
  +tb = OpcTree.code(b, nb, 0n, t3)
  +hh2_tb = opc.code.out(b, False{}, False{}, nb, 0n, t3, 2n+h, None{}, sb, nat.le.zero(nb), fnc, fh2, K.lt.le.lt(2n+h, nt, nb, h2_nt, hnt_nb),
    opc.set.out(True{}, t2, 1n+h, Sx.Opc.Label{}, 2n+h, None{}, fh1, fh2, K.le.refl(2n+h),
      opc.set.out(False{}, te, y, Sx.Opc.INotEqual{}, 2n+h, None{}, fy, fh2, K.lt.le.lt(2n+h, nt, y, h2_nt, K.le.add(nt, Exp.size(t))),
        opc.exp.out(t, False{}, nt, t1, 2n+h, None{}, fy, fh2, h2_nt,
          opc.set.out(True{}, t0, h, Sx.Opc.Label{}, 2n+h, None{}, fh0, fh2, le.k(1n, 1n+h), free.opc.hd(t0, 2n+h, 2n+s_tbc, fr2))))))
  +t4 = Tr.Tree.set(Sx.Opc, tb, U.U(2n+h), Sx.Opc.Label{})
  +hh3_t4 = opc.set.out(True{}, tb, 2n+h, Sx.Opc.Label{}, 3n+h, None{}, fh2, fh3, K.le.refl(3n+h),
    opc.code.out(b, False{}, False{}, nb, 0n, t3, 3n+h, None{}, sb, nat.le.zero(nb), fnc, fh3, K.lt.le.lt(3n+h, nt, nb, h3_nt, hnt_nb),
      opc.set.out(True{}, t2, 1n+h, Sx.Opc.Label{}, 3n+h, None{}, fh1, fh3, le.k(1n, 2n+h),
        opc.set.out(False{}, te, y, Sx.Opc.INotEqual{}, 3n+h, None{}, fy, fh3, K.lt.le.lt(3n+h, nt, y, h3_nt, K.le.add(nt, Exp.size(t))),
          opc.exp.out(t, False{}, nt, t1, 3n+h, None{}, fy, fh3, h3_nt,
            opc.set.out(True{}, t0, h, Sx.Opc.Label{}, 3n+h, None{}, fh0, fh3, le.k(2n, 1n+h), free.opc.hd(t0, 3n+h, 1n+s_tbc, fr3)))))))
  +t5 = Tr.Tree.set(Sx.Opc, t4, U.U(3n+h), Sx.Opc.Label{})
  +frc = free.opc.after.set.gt(Code.size(c), t4, 3n+h, Sx.Opc.Label{}, nc, fh3, fc, K.le.trans(nt, nb, nc, hnt_nb, K.le.add(nb, Code.size(b))),
    free.opc.after.set.gt(Code.size(c), tb, 2n+h, Sx.Opc.Label{}, nc, fh2, fc,
      K.le.trans(3n+h, nb, nc, K.le.trans(3n+h, nt, nb, le.k(1n, 3n+h), hnt_nb), K.le.add(nb, Code.size(b))),
      free.opc.after.code.above(Code.size(c), b, False{}, nb, 0n, t3, nc, sb, nat.le.zero(nb), fnc, fc, K.le.refl(nc), free.opc.drop(Code.size(b), Code.size(c), t3, nb, fr_bc1))))
  +r_end : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Return{}, Nil{}}, Con{De.Raw{Sx.Opc.FunctionEnd{}, Nil{}}, rest}}
  +rc = Rw.Code.raws(c, ids, U.U(nc), 0, 0, r_end)
  +rbh : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [U.U(h)]}, Con{De.Raw{Sx.Opc.Label{}, [U.U(3n+h)]}, rc}}
  +rb2 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [U.U(2n+h)]}, Con{De.Raw{Sx.Opc.Label{}, [U.U(2n+h)]}, rbh}}
  +rb = Rw.Code.raws(b, ids, U.U(nb), 0, 0, rb2)
  +rlm : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.LoopMerge{}, [U.U(3n+h), U.U(2n+h), 0]}, Con{De.Raw{Sx.Opc.BranchConditional{}, [U.U(y), U.U(1n+h), U.U(3n+h)]}, Con{De.Raw{Sx.Opc.Label{}, [U.U(1n+h)]}, rb}}}
  +rt0 : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(t, ids, U.U(nt)), ids, U.U(y)), rlm}
  +re = Rw.Exp.raws(t, ids, U.U(nt), rt0)
  +eh4 = u32.add4(h)
  +ey : {Tt.Exp.next(t, U32.add(U.U(h), 4)) == U.U(y) : U32} = (%Equal.sym(U32, U32.add(U.U(h), 4), U.U(nt), eh4) : {Tt.Exp.next(t, _) == U.U(y) : U32}; exp.next.size(t, nt))
  +enc : {Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4)))) == U.U(nc) : U32} = (%Equal.sym(U32, Tt.Exp.next(t, U32.add(U.U(h), 4)), U.U(y), ey) : {Tt.Code.next(b, U32.inc(_)) == U.U(nc) : U32}; code.next.size(b, nb))
  %Equal.sym(U32, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4)))), U.U(nc), enc) :
    {Va.Order.go(Raw.loop(U.U(h), t, b, c, ids, rest, U32.add(U.U(h), 1), U32.add(U.U(h), 2), U32.add(U.U(h), 3), U32.add(U.U(h), 4), Tt.Exp.next(t, U32.add(U.U(h), 4)), U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4))), _), Some{Va.Order{9, t0}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
  %Equal.sym(U32, Tt.Exp.next(t, U32.add(U.U(h), 4)), U.U(y), ey) :
    {Va.Order.go(Raw.loop(U.U(h), t, b, c, ids, rest, U32.add(U.U(h), 1), U32.add(U.U(h), 2), U32.add(U.U(h), 3), U32.add(U.U(h), 4), _, U32.inc(_), U.U(nc)), Some{Va.Order{9, t0}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
  %Equal.sym(U32, U32.add(U.U(h), 4), U.U(nt), eh4) :
    {Va.Order.go(Raw.loop(U.U(h), t, b, c, ids, rest, U32.add(U.U(h), 1), U32.add(U.U(h), 2), U32.add(U.U(h), 3), _, U.U(y), U.U(nb), U.U(nc)), Some{Va.Order{9, t0}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
  %Equal.sym(U32, U32.add(U.U(h), 3), U.U(3n+h), u32.add3(h)) :
    {Va.Order.go(Raw.loop(U.U(h), t, b, c, ids, rest, U32.add(U.U(h), 1), U32.add(U.U(h), 2), _, U.U(nt), U.U(y), U.U(nb), U.U(nc)), Some{Va.Order{9, t0}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
  %Equal.sym(U32, U32.add(U.U(h), 2), U.U(2n+h), u32.add2(h)) :
    {Va.Order.go(Raw.loop(U.U(h), t, b, c, ids, rest, U32.add(U.U(h), 1), _, U.U(3n+h), U.U(nt), U.U(y), U.U(nb), U.U(nc)), Some{Va.Order{9, t0}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
  %Equal.sym(U32, U32.add(U.U(h), 1), U.U(1n+h), u32.add1(h)) :
    {Va.Order.go(Raw.loop(U.U(h), t, b, c, ids, rest, _, U.U(2n+h), U.U(3n+h), U.U(nt), U.U(y), U.U(nb), U.U(nc)), Some{Va.Order{9, t0}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}
  +hh1_pos = K.lt.succ(0n, h, hpos)
  +hh2_pos = K.lt.succ(0n, 1n+h, hh1_pos)
  +hh3_pos = K.lt.succ(0n, 2n+h, hh2_pos)
  +hnt_pos = K.lt.succ(0n, 3n+h, hh3_pos)
  +hy_pos = pos.a(nt, Exp.size(t), hnt_pos)
  +hnb_pos = K.lt.succ(0n, y, hy_pos)
  order.go.made(re, t0, h, Sx.Opc.Label{}, bound, 9, goal, hpos, hh_lt, fb, free.opc.hd(t0, h, 4n+s_tbc, fr0),
    order.exp(t, ids, nt, rt0, t1, bound, goal, hnt_pos, K.lt.weak(y, bound, hy_lt), fb, free.opc.take(Exp.size(t), 1n+s_bc, t1, nt, fr_tb1),
      order.go.made(rlm, te, y, Sx.Opc.INotEqual{}, bound, 9, goal, hy_pos, hy_lt, fb, free.opc.hd(te, y, s_bc, fr_ybc),
        order.go.made(rb, t2, 1n+h, Sx.Opc.Label{}, bound, 9, goal, hh1_pos, hh1_lt, fb, hh1_t2,
          order.code(b, False{}, ids, nb, 0, 0n, rb2, t3, bound, goal, sb, nat.le.zero(nb), hnb_pos, hnc_le, fb, free.opc.take(Code.size(b), Code.size(c), t3, nb, fr_bc1), Unit{},
            order.go.made(rbh, tb, 2n+h, Sx.Opc.Label{}, bound, 9, goal, hh2_pos, hh2_lt, fb, hh2_tb,
              order.go.made(rc, t4, 3n+h, Sx.Opc.Label{}, bound, 9, goal, hh3_pos, hh3_lt, fb, hh3_t4,
                order.code(c, False{}, ids, nc, 0, 0n, r_end, t5, bound, goal, sc, nat.le.zero(nc), pos.a(nb, Code.size(b), hnb_pos), hle_c, fb, frc, Unit{}, cont))))))))

def order.consts(ks: List<&2, U32>, +n: Nat, +rest: List<&2, De.Raw>, +t: Tr.Tree<Sx.Opc>, +bound: Nat, +goal: Maybe<&2, Va.Order>,
  +hpos: {Nat.is_lt(0n, n) == True{} : Bool}, +hle: {Nat.is_le(Nat.add(n, K.len(U32, ks)), bound) == True{} : Bool},
  +fb: {N.fits(32n, bound) == True{} : Bool}, fr: FreeOpc(t, n, K.len(U32, ks)),
  cont: {Va.Order.go(rest, Some{Va.Order{5, OpcTree.consts(ks, n, t)}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}) ->
  {Va.Order.go(Rw.Consts.raws(ks, U.U(n), rest), Some{Va.Order{5, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}:
  match ks hle fr cont:
    case Nil{} _ _ k:
      k
    case Con{w, +more} +hle0 Tuple{hn0, fr1} k:
      +hle2 : {Nat.is_le(Nat.add(1n+n, K.len(U32, more)), bound) == True{} : Bool} = (%K.add.succ(n, K.len(U32, more)) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hn_lt = K.le.lt(n, bound, le.a(1n+n, K.len(U32, more), bound, hle2))
      +f_rest = N.fits.le(32n, Nat.add(1n+n, K.len(U32, more)), bound, hle2, fb)
      order.go.made(Rw.Consts.raws(more, U.U(1n+n), rest), t, n, Sx.Opc.Constant{}, bound, 5, goal, hpos, hn_lt, fb, hn0,
        order.consts(more, 1n+n, rest, Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Constant{}), bound, goal, K.lt.succ(0n, n, hpos), hle2, fb,
          free.opc.after.set.gt(K.len(U32, more), t, n, Sx.Opc.Constant{}, 1n+n, fits.p(n, fits.a(1n+n, K.len(U32, more), f_rest)), f_rest, K.le.refl(1n+n), fr1), k))

def order.set.c(+rest: List<&2, De.Raw>, +t: Tr.Tree<Sx.Opc>, +id: U32, +o: Sx.Opc, +part: U32, +goal: Maybe<&2, Va.Order>,
  hfree: {Tr.Tree.get(Sx.Opc, t, id) == None{} : Maybe<&2, Sx.Opc>},
  cont: {Va.Order.go(rest, Some{Va.Order{part, Tr.Tree.set(Sx.Opc, t, id, o)}}, 2722) == goal : Maybe<&2, Va.Order>}) ->
  {Va.Order.go(rest, Maybe.map(&2, Tr.Tree<Sx.Opc>, Va.Order, tr => Va.Order{part, tr}, Tr.Tree.add(Sx.Opc, t, id, o)), 2722) == goal : Maybe<&2, Va.Order>}:
  %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t, id), None{}, hfree) :
    {Va.Order.go(rest, Maybe.map(&2, Tr.Tree<Sx.Opc>, Va.Order, tr => Va.Order{part, tr}, Tr.Tree.add.if(Sx.Opc, Maybe.is_some(&2, Sx.Opc, _), t, id, o)), 2722) == goal : Maybe<&2, Va.Order>}
  cont

def order.vars(m: Nat, +n: Nat, +rest: List<&2, De.Raw>, +t: Tr.Tree<Sx.Opc>, +bound: Nat, +goal: Maybe<&2, Va.Order>,
  +hpos: {Nat.is_lt(0n, n) == True{} : Bool}, +hle: {Nat.is_le(Nat.add(n, m), bound) == True{} : Bool},
  +fb: {N.fits(32n, bound) == True{} : Bool}, fr: FreeOpc(t, n, m),
  cont: {Va.Order.go(rest, Some{Va.Order{9, OpcTree.vars(m, n, t)}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}) ->
  {Va.Order.go(Rw.Vars.raws(m, U.U(n), rest), Some{Va.Order{9, t}}, U.U(bound)) == goal : Maybe<&2, Va.Order>}:
  match m hle fr cont:
    case 0n _ _ k:
      k
    case 1n++p +hle0 Tuple{hn0, fr1} k:
      +hle2 : {Nat.is_le(Nat.add(1n+n, p), bound) == True{} : Bool} = (%K.add.succ(n, p) : {Nat.is_le(_, bound) == True{} : Bool}; hle0)
      +hn_lt = K.le.lt(n, bound, le.a(1n+n, p, bound, hle2))
      +f_rest = N.fits.le(32n, Nat.add(1n+n, p), bound, hle2, fb)
      order.go.made(Rw.Vars.raws(p, U.U(1n+n), rest), t, n, Sx.Opc.Variable{}, bound, 9, goal, hpos, hn_lt, fb, hn0,
        order.vars(p, 1n+n, rest, Tr.Tree.set(Sx.Opc, t, U.U(n), Sx.Opc.Variable{}), bound, goal, K.lt.succ(0n, n, hpos), hle2, fb,
          free.opc.after.set.gt(p, t, n, Sx.Opc.Variable{}, 1n+n, fits.p(n, fits.a(1n+n, p, f_rest)), f_rest, K.le.refl(1n+n), fr1), k))

def order.clear(m: Nat, +id: U32, +z: U32, +rest: List<&2, De.Raw>, +t: Tr.Tree<Sx.Opc>, +bound: U32, +goal: Maybe<&2, Va.Order>,
  cont: {Va.Order.go(rest, Some{Va.Order{9, t}}, bound) == goal : Maybe<&2, Va.Order>}) ->
  {Va.Order.go(Rw.Clear.raws(m, id, z, rest), Some{Va.Order{9, t}}, bound) == goal : Maybe<&2, Va.Order>}:
  match m:
    case 0n: cont
    case 1n+p: order.clear(p, U32.inc(id), z, rest, t, bound, goal, cont)

def ks.len74() -> {K.len(U32, Ks.KS()) == 74n : Nat}:
  {==}

def u32.c92() -> {U.U(92n) == 92 : U32}:
  {==}

def u32.c121() -> {U.U(121n) == 121 : U32}:
  {==}

def opc.globals.above(+t: Tr.Tree<Sx.Opc>, +k: Nat, +fk: {N.fits(32n, k) == True{} : Bool}, +h18: {Nat.is_le(18n, k) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.globals(t), U.U(k)) == Tr.Tree.get(Sx.Opc, t, U.U(k)) : Maybe<&2, Sx.Opc>}:
  opc.globals.out(t, k, Tr.Tree.get(Sx.Opc, t, U.U(k)), fk, h18, {==})

def opc.g0(+t: Tr.Tree<Sx.Opc>, +k: U32, +i: U32, +o: Sx.Opc, +v: Maybe<&2, Sx.Opc>, +hne: {U32.is_eq(k, i) == False{} : Bool},
  cont: {Tr.Tree.get(Sx.Opc, t, k) == v : Maybe<&2, Sx.Opc>}) -> {Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, t, i, o), k) == v : Maybe<&2, Sx.Opc>}:
  %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, Tr.Tree.set(Sx.Opc, t, i, o), k), Tr.Tree.get(Sx.Opc, t, k), T.other(Sx.Opc, k, i, o, t, hne)) : {_ == v : Maybe<&2, Sx.Opc>}
  cont

def order.shader(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code,
  +sa: {Tf.StructOk(a, False{}) == True{} : Bool}, +sb: {Tf.StructOk(b, False{}) == True{} : Bool}, +sc: {Tf.StructOk(c, False{}) == True{} : Bool},
  +esz: {Shader.size(a, t, b, c) == BoundNat() : Nat}) ->
  {Va.Order.go(Rw.Shader.raws(a, t, b, c), Some{Va.Order{0, Tr.Tree.none{}}}, 2722) == Some{Va.Order{9, OpcTree.shader(a, t, b, c)}} : Maybe<&2, Va.Order>}:
  +fb = bound.fits()
  +s_tbc = Nat.add(Exp.size(t), Nat.add(Code.size(b), Code.size(c)))
  +h_loop_len = Nat.add(Code.size(a), 5n+s_tbc)
  +h = Nat.add(121n, Code.size(a))
  +hle_all : {Nat.is_le(Nat.add(121n, h_loop_len), BoundNat()) == True{} : Bool} = (%Equal.sym(Nat, Shader.size(a, t, b, c), BoundNat(), esz) : {Nat.is_le(_, BoundNat()) == True{} : Bool}; K.le.refl(BoundNat()))
  +hle_a = K.le.trans(h, Nat.add(121n, h_loop_len), BoundNat(), K.le.mono(121n, Code.size(a), h_loop_len, K.le.add(Code.size(a), 5n+s_tbc)), hle_all)
  +hle_loop : {Nat.is_le(Nat.add(h, 5n+s_tbc), BoundNat()) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(h, 5n+s_tbc), Nat.add(121n, h_loop_len), K.add.assoc(121n, Code.size(a), 5n+s_tbc)) : {Nat.is_le(_, BoundNat()) == True{} : Bool}; hle_all)
  +f_all = N.fits.le(32n, Nat.add(121n, h_loop_len), BoundNat(), hle_all, fb)
  +fh = N.fits.le(32n, h, BoundNat(), hle_a, fb)
  +f_loop = N.fits.le(32n, Nat.add(h, 5n+s_tbc), BoundNat(), hle_loop, fb)
  +th = OpcTree.head()
  +tc = OpcTree.consts(Ks.KS(), 18n, th)
  +tg1 = Tr.Tree.set(Sx.Opc, tc, 12, Sx.Opc.Variable{})
  +tg2 = Tr.Tree.set(Sx.Opc, tg1, 14, Sx.Opc.Variable{})
  +tg3 = Tr.Tree.set(Sx.Opc, tg2, 15, Sx.Opc.Variable{})
  +tg4 = Tr.Tree.set(Sx.Opc, tg3, 16, Sx.Opc.Variable{})
  +tg = OpcTree.globals(tc)
  +tf13 = Tr.Tree.set(Sx.Opc, tg, 13, Sx.Opc.Function{})
  +tl120 = Tr.Tree.set(Sx.Opc, tf13, 120, Sx.Opc.Label{})
  +tv = OpcTree.vars(28n, 92n, tl120)
  +ta = OpcTree.code(a, 121n, 0n, tv)
  +goal : Maybe<&2, Va.Order> = Some{Va.Order{9, OpcTree.loop(h, t, b, c, ta)}}
  +fc74 : {N.fits(32n, Nat.add(18n, K.len(U32, Ks.KS()))) == True{} : Bool} = (%Equal.sym(Nat, K.len(U32, Ks.KS()), 74n, ks.len74()) : {N.fits(32n, Nat.add(18n, _)) == True{} : Bool}; {==})
  +hle74 : {Nat.is_le(Nat.add(18n, K.len(U32, Ks.KS())), BoundNat()) == True{} : Bool} =
    (%Equal.sym(Nat, K.len(U32, Ks.KS()), 74n, ks.len74()) : {Nat.is_le(Nat.add(18n, _), BoundNat()) == True{} : Bool}; K.le.trans(92n, 121n, BoundNat(), {==}, le.a(121n, Code.size(a), BoundNat(), hle_a)))
  +h92_eq : {Nat.is_le(Nat.add(18n, K.len(U32, Ks.KS())), 92n) == True{} : Bool} = (%Equal.sym(Nat, K.len(U32, Ks.KS()), 74n, ks.len74()) : {Nat.is_le(Nat.add(18n, _), 92n) == True{} : Bool}; {==})
  +h120_le : {Nat.is_le(Nat.add(18n, K.len(U32, Ks.KS())), 120n) == True{} : Bool} = (%Equal.sym(Nat, K.len(U32, Ks.KS()), 74n, ks.len74()) : {Nat.is_le(Nat.add(18n, _), 120n) == True{} : Bool}; {==})
  +h121_le : {Nat.is_le(Nat.add(18n, K.len(U32, Ks.KS())), 121n) == True{} : Bool} = (%Equal.sym(Nat, K.len(U32, Ks.KS()), 74n, ks.len74()) : {Nat.is_le(Nat.add(18n, _), 121n) == True{} : Bool}; {==})
  +g12 = opc.consts.out(Ks.KS(), False{}, 18n, th, 12n, None{}, fc74, {==}, {==}, opc.head.free(12n, {==}, {==}))
  +g13 = opc.g0(tg4, 13, 17, Sx.Opc.Variable{}, None{}, {==}, opc.g0(tg3, 13, 16, Sx.Opc.Variable{}, None{}, {==}, opc.g0(tg2, 13, 15, Sx.Opc.Variable{}, None{}, {==}, opc.g0(tg1, 13, 14, Sx.Opc.Variable{}, None{}, {==}, opc.g0(tc, 13, 12, Sx.Opc.Variable{}, None{}, {==}, opc.consts.out(Ks.KS(), False{}, 18n, th, 13n, None{}, fc74, {==}, {==}, opc.head.free(13n, {==}, {==})))))))
  +g14 = opc.g0(tc, 14, 12, Sx.Opc.Variable{}, None{}, {==}, opc.consts.out(Ks.KS(), False{}, 18n, th, 14n, None{}, fc74, {==}, {==}, opc.head.free(14n, {==}, {==})))
  +g15 = opc.g0(tg1, 15, 14, Sx.Opc.Variable{}, None{}, {==}, opc.g0(tc, 15, 12, Sx.Opc.Variable{}, None{}, {==}, opc.consts.out(Ks.KS(), False{}, 18n, th, 15n, None{}, fc74, {==}, {==}, opc.head.free(15n, {==}, {==}))))
  +g16 = opc.g0(tg2, 16, 15, Sx.Opc.Variable{}, None{}, {==}, opc.g0(tg1, 16, 14, Sx.Opc.Variable{}, None{}, {==}, opc.g0(tc, 16, 12, Sx.Opc.Variable{}, None{}, {==}, opc.consts.out(Ks.KS(), False{}, 18n, th, 16n, None{}, fc74, {==}, {==}, opc.head.free(16n, {==}, {==})))))
  +g17 = opc.g0(tg3, 17, 16, Sx.Opc.Variable{}, None{}, {==}, opc.g0(tg2, 17, 15, Sx.Opc.Variable{}, None{}, {==}, opc.g0(tg1, 17, 14, Sx.Opc.Variable{}, None{}, {==}, opc.g0(tc, 17, 12, Sx.Opc.Variable{}, None{}, {==}, opc.consts.out(Ks.KS(), False{}, 18n, th, 17n, None{}, fc74, {==}, {==}, opc.head.free(17n, {==}, {==}))))))
  +g120_f = opc.g0(tg, 120, 13, Sx.Opc.Function{}, None{}, {==},
    (%Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, tg, 120), Tr.Tree.get(Sx.Opc, tc, 120), opc.globals.above(tc, 120n, {==}, {==})) : {_ == None{} : Maybe<&2, Sx.Opc>};
     opc.consts.out(Ks.KS(), True{}, 18n, th, 120n, None{}, fc74, {==}, h120_le, opc.head.free(120n, {==}, {==}))))
  +fr_v0 = free.opc.after.set.lt(28n, tf13, 120n, Sx.Opc.Label{}, 92n, {==}, {==}, {==},
    free.opc.after.set.gt(28n, tg, 13n, Sx.Opc.Function{}, 92n, {==}, {==}, {==},
      free.opc.after.globals(28n, tc, 92n, {==}, {==},
        free.opc.after.consts(28n, Ks.KS(), 18n, th, 92n, fc74, {==}, h92_eq, free.opc.head(28n, 92n, {==}, {==})))))
  +fr_al0 = free.opc.after.vars(h_loop_len, 28n, 92n, tl120, 121n, {==}, f_all, {==},
    free.opc.after.set.gt(h_loop_len, tf13, 120n, Sx.Opc.Label{}, 121n, {==}, f_all, {==},
      free.opc.after.set.gt(h_loop_len, tg, 13n, Sx.Opc.Function{}, 121n, {==}, f_all, {==},
        free.opc.after.globals(h_loop_len, tc, 121n, f_all, {==},
          free.opc.after.consts(h_loop_len, Ks.KS(), 18n, th, 121n, fc74, f_all, h121_le, free.opc.head(h_loop_len, 121n, {==}, f_all))))))
  +r_loop = Rw.Loop.raws(U.U(h), t, b, c, Ks.Ids0(), Nil{})
  +r_a = Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0, r_loop)
  +r_cl = Rw.Clear.raws(28n, 92, 18, r_a)
  +r_v = Rw.Vars.raws(28n, 92, r_cl)
  +r_l120 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [120]}, r_v}
  +mr0 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, r_l120}
  %Equal.sym(List<&2, De.Raw>, Rw.Shader.raws(a, t, b, c), Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{})))), Tf.shader.raws.open(a, t, b, c)) :
    {Va.Order.go(_, Some{Va.Order{0, Tr.Tree.none{}}}, 2722) == goal : Maybe<&2, Va.Order>}
  %Equal.sym(U32, Tt.Code.next(a, 121), U.U(h), code.next.size(a, 121n)) :
    {Va.Order.go(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, Con{De.Raw{Sx.Opc.Label{}, [120]}, Rw.Vars.raws(28n, 92, Rw.Clear.raws(28n, 92, 18, Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0, Rw.Loop.raws(_, t, b, c, Ks.Ids0(), Nil{}))))}})), Some{Va.Order{5, th}}, 2722) == goal : Maybe<&2, Va.Order>}
  %bound.u32() : {Va.Order.go(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr0)), Some{Va.Order{5, th}}, _) == goal : Maybe<&2, Va.Order>}
  order.consts(Ks.KS(), 18n, Rw.Globals.raws(mr0), th, BoundNat(), goal, {==}, hle74, fb, free.opc.head(K.len(U32, Ks.KS()), 18n, {==}, fc74),
    (%Equal.sym(U32, U.U(BoundNat()), 2722, bound.u32()) : {Va.Order.go(Rw.Globals.raws(mr0), Some{Va.Order{5, tc}}, _) == goal : Maybe<&2, Va.Order>};
     order.set.c(Con{De.Raw{Sx.Opc.Variable{}, [8, 14, 12]}, Con{De.Raw{Sx.Opc.Variable{}, [8, 15, 12]}, Con{De.Raw{Sx.Opc.Variable{}, [8, 16, 12]}, Con{De.Raw{Sx.Opc.Variable{}, [8, 17, 12]}, mr0}}}}, tc, 12, Sx.Opc.Variable{}, 5, goal, g12,
       order.set.c(Con{De.Raw{Sx.Opc.Variable{}, [8, 15, 12]}, Con{De.Raw{Sx.Opc.Variable{}, [8, 16, 12]}, Con{De.Raw{Sx.Opc.Variable{}, [8, 17, 12]}, mr0}}}, tg1, 14, Sx.Opc.Variable{}, 5, goal, g14,
         order.set.c(Con{De.Raw{Sx.Opc.Variable{}, [8, 16, 12]}, Con{De.Raw{Sx.Opc.Variable{}, [8, 17, 12]}, mr0}}, tg2, 15, Sx.Opc.Variable{}, 5, goal, g15,
           order.set.c(Con{De.Raw{Sx.Opc.Variable{}, [8, 17, 12]}, mr0}, tg3, 16, Sx.Opc.Variable{}, 5, goal, g16,
             order.set.c(mr0, tg4, 17, Sx.Opc.Variable{}, 5, goal, g17,
               order.set.c(r_l120, tg, 13, Sx.Opc.Function{}, 9, goal, g13,
                 (%bound.u32() : {Va.Order.go(r_l120, Some{Va.Order{9, tf13}}, _) == goal : Maybe<&2, Va.Order>};
                  order.go.made(r_v, tf13, 120n, Sx.Opc.Label{}, BoundNat(), 9, goal, {==}, K.lt.le.lt(120n, h, BoundNat(), K.le.lt(120n, h, K.le.add(121n, Code.size(a))), hle_a), fb, g120_f,
                    order.vars(28n, 92n, r_cl, tl120, BoundNat(), goal, {==}, K.le.trans(120n, h, BoundNat(), K.le.trans(120n, 121n, h, {==}, K.le.add(121n, Code.size(a))), hle_a), fb, fr_v0,
                      order.clear(28n, 92, 18, r_a, tv, U.U(BoundNat()), goal,
                        order.code(a, False{}, Ks.Ids0(), 121n, 0, 0n, r_loop, tv, BoundNat(), goal, sa, {==}, {==}, hle_a, fb, free.opc.take(Code.size(a), 5n+s_tbc, tv, 121n, fr_al0), Unit{},
                          order.loop(h, t, b, c, Ks.Ids0(), Nil{}, ta, BoundNat(), goal, sb, sc, pos.a(121n, Code.size(a), {==}), hle_loop, fb,
                            free.opc.after.code.above(5n+s_tbc, a, False{}, 121n, 0n, tv, h, sa, {==}, fh, f_loop, K.le.refl(h), free.opc.drop(Code.size(a), 5n+s_tbc, tv, 121n, fr_al0)), {==}))))))))))))))

def MakersOk(ids: Tr.Tree<Sx.Opc>) -> Data:
  K.P2({Tr.Tree.get(Sx.Opc, ids, 5) == Some{Sx.Opc.TypeRuntimeArray{}} : Maybe<&2, Sx.Opc>},
  K.P2({Tr.Tree.get(Sx.Opc, ids, 6) == Some{Sx.Opc.TypeStruct{}} : Maybe<&2, Sx.Opc>},
  K.P2({Tr.Tree.get(Sx.Opc, ids, 12) == Some{Sx.Opc.Variable{}} : Maybe<&2, Sx.Opc>},
  K.P2({Tr.Tree.get(Sx.Opc, ids, 14) == Some{Sx.Opc.Variable{}} : Maybe<&2, Sx.Opc>},
  K.P2({Tr.Tree.get(Sx.Opc, ids, 15) == Some{Sx.Opc.Variable{}} : Maybe<&2, Sx.Opc>},
  K.P2({Tr.Tree.get(Sx.Opc, ids, 16) == Some{Sx.Opc.Variable{}} : Maybe<&2, Sx.Opc>},
       {Tr.Tree.get(Sx.Opc, ids, 17) == Some{Sx.Opc.Variable{}} : Maybe<&2, Sx.Opc>}))))))

def opc.main.below(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +t0: Tr.Tree<Sx.Opc>, +k: Nat, +v: Maybe<&2, Sx.Opc>,
  +sa: {Tf.StructOk(a, False{}) == True{} : Bool}, +sb: {Tf.StructOk(b, False{}) == True{} : Bool}, +sc: {Tf.StructOk(c, False{}) == True{} : Bool},
  +esz: {Shader.size(a, t, b, c) == BoundNat() : Nat}, +fk: {N.fits(32n, k) == True{} : Bool},
  +hlt: {Nat.is_lt(k, 18n) == True{} : Bool}, +hne13: {Nat.is_eq(k, 13n) == False{} : Bool},
  cont: {Tr.Tree.get(Sx.Opc, t0, U.U(k)) == v : Maybe<&2, Sx.Opc>}) ->
  {Tr.Tree.get(Sx.Opc, OpcTree.main(a, t, b, c, t0), U.U(k)) == v : Maybe<&2, Sx.Opc>}:
  +fb = bound.fits()
  +s_tbc = Nat.add(Exp.size(t), Nat.add(Code.size(b), Code.size(c)))
  +h = Nat.add(121n, Code.size(a))
  +hle_all : {Nat.is_le(Nat.add(121n, Nat.add(Code.size(a), 5n+s_tbc)), BoundNat()) == True{} : Bool} =
    (%Equal.sym(Nat, Shader.size(a, t, b, c), BoundNat(), esz) : {Nat.is_le(_, BoundNat()) == True{} : Bool}; K.le.refl(BoundNat()))
  +fh = N.fits.le(32n, h, BoundNat(), K.le.trans(h, Nat.add(121n, Nat.add(Code.size(a), 5n+s_tbc)), BoundNat(), K.le.mono(121n, Code.size(a), Nat.add(Code.size(a), 5n+s_tbc), K.le.add(Code.size(a), 5n+s_tbc)), hle_all), fb)
  +eq_end : {Nat.add(121n, Nat.add(Code.size(a), 5n+s_tbc)) == Nat.add(Nat.add(1n+Nat.add(4n+h, Exp.size(t)), Code.size(b)), Code.size(c)) : Nat} =
    (%Equal.sym(Nat, Nat.add(Nat.add(1n+Nat.add(4n+h, Exp.size(t)), Code.size(b)), Code.size(c)), 1n+Nat.add(Nat.add(4n+h, Exp.size(t)), Nat.add(Code.size(b), Code.size(c))), K.add.assoc(1n+Nat.add(4n+h, Exp.size(t)), Code.size(b), Code.size(c))) : {Nat.add(121n, Nat.add(Code.size(a), 5n+s_tbc)) == _ : Nat};
     %Equal.sym(Nat, 1n+Nat.add(Nat.add(4n+h, Exp.size(t)), Nat.add(Code.size(b), Code.size(c))), 5n+Nat.add(h, s_tbc), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(4n+h, Exp.size(t)), Nat.add(Code.size(b), Code.size(c))), 4n+Nat.add(h, s_tbc), K.add.assoc(4n+h, Exp.size(t), Nat.add(Code.size(b), Code.size(c))))) : {Nat.add(121n, Nat.add(Code.size(a), 5n+s_tbc)) == _ : Nat};
     %add.k(5n, h, s_tbc) : {Nat.add(121n, Nat.add(Code.size(a), 5n+s_tbc)) == _ : Nat};
     Equal.sym(Nat, Nat.add(h, 5n+s_tbc), Nat.add(121n, Nat.add(Code.size(a), 5n+s_tbc)), K.add.assoc(121n, Code.size(a), 5n+s_tbc)))
  +f_end : {N.fits(32n, Nat.add(Nat.add(1n+Nat.add(4n+h, Exp.size(t)), Code.size(b)), Code.size(c))) == True{} : Bool} =
    (%eq_end : {N.fits(32n, _) == True{} : Bool}; N.fits.le(32n, Nat.add(121n, Nat.add(Code.size(a), 5n+s_tbc)), BoundNat(), hle_all, fb))
  +t1 = Tr.Tree.set(Sx.Opc, t0, 13, Sx.Opc.Function{})
  +t2 = Tr.Tree.set(Sx.Opc, t1, 120, Sx.Opc.Label{})
  +t3 = OpcTree.vars(28n, 92n, t2)
  +t4 = OpcTree.code(a, 121n, 0n, t3)
  +hk121 = K.lt.le.lt(k, 18n, 121n, hlt, {==})
  %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, OpcTree.loop(h, t, b, c, t4), U.U(k)), Tr.Tree.get(Sx.Opc, t4, U.U(k)),
    opc.loop.below(h, t, b, c, t4, k, sb, sc, f_end, fk, K.lt.le.lt(k, 121n, h, hk121, K.le.add(121n, Code.size(a))))) : {_ == v : Maybe<&2, Sx.Opc>}
  opc.code.out(a, False{}, False{}, 121n, 0n, t3, k, v, sa, {==}, fh, fk, hk121,
    opc.vars.out(28n, False{}, 92n, t2, k, v, {==}, fk, K.lt.le.lt(k, 18n, 92n, hlt, {==}),
      opc.set.out(False{}, t1, 120n, Sx.Opc.Label{}, k, v, {==}, fk, K.lt.le.lt(k, 18n, 120n, hlt, {==}),
        (%Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, t1, U.U(k)), Tr.Tree.get(Sx.Opc, t0, U.U(k)), opc.set.ne(t0, 13n, Sx.Opc.Function{}, k, {==}, fk, hne13)) : {_ == v : Maybe<&2, Sx.Opc>}; cont))))

def makers.shader(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code,
  +sa: {Tf.StructOk(a, False{}) == True{} : Bool}, +sb: {Tf.StructOk(b, False{}) == True{} : Bool}, +sc: {Tf.StructOk(c, False{}) == True{} : Bool},
  +esz: {Shader.size(a, t, b, c) == BoundNat() : Nat}) -> MakersOk(OpcTree.shader(a, t, b, c)):
  +th = OpcTree.head()
  +tc = OpcTree.consts(Ks.KS(), 18n, th)
  +tg1 = Tr.Tree.set(Sx.Opc, tc, 12, Sx.Opc.Variable{})
  +tg2 = Tr.Tree.set(Sx.Opc, tg1, 14, Sx.Opc.Variable{})
  +tg3 = Tr.Tree.set(Sx.Opc, tg2, 15, Sx.Opc.Variable{})
  +tg4 = Tr.Tree.set(Sx.Opc, tg3, 16, Sx.Opc.Variable{})
  +tg = OpcTree.globals(tc)
  +fc74 : {N.fits(32n, Nat.add(18n, K.len(U32, Ks.KS()))) == True{} : Bool} = (%Equal.sym(Nat, K.len(U32, Ks.KS()), 74n, ks.len74()) : {N.fits(32n, Nat.add(18n, _)) == True{} : Bool}; {==})
  (opc.main.below(a, t, b, c, tg, 5n, Some{Sx.Opc.TypeRuntimeArray{}}, sa, sb, sc, esz, {==}, {==}, {==},
     opc.g0(tg4, 5, 17, Sx.Opc.Variable{}, Some{Sx.Opc.TypeRuntimeArray{}}, {==}, opc.g0(tg3, 5, 16, Sx.Opc.Variable{}, Some{Sx.Opc.TypeRuntimeArray{}}, {==}, opc.g0(tg2, 5, 15, Sx.Opc.Variable{}, Some{Sx.Opc.TypeRuntimeArray{}}, {==}, opc.g0(tg1, 5, 14, Sx.Opc.Variable{}, Some{Sx.Opc.TypeRuntimeArray{}}, {==}, opc.g0(tc, 5, 12, Sx.Opc.Variable{}, Some{Sx.Opc.TypeRuntimeArray{}}, {==}, opc.consts.out(Ks.KS(), False{}, 18n, th, 5n, Some{Sx.Opc.TypeRuntimeArray{}}, fc74, {==}, {==}, {==}))))))),
  (opc.main.below(a, t, b, c, tg, 6n, Some{Sx.Opc.TypeStruct{}}, sa, sb, sc, esz, {==}, {==}, {==},
     opc.g0(tg4, 6, 17, Sx.Opc.Variable{}, Some{Sx.Opc.TypeStruct{}}, {==}, opc.g0(tg3, 6, 16, Sx.Opc.Variable{}, Some{Sx.Opc.TypeStruct{}}, {==}, opc.g0(tg2, 6, 15, Sx.Opc.Variable{}, Some{Sx.Opc.TypeStruct{}}, {==}, opc.g0(tg1, 6, 14, Sx.Opc.Variable{}, Some{Sx.Opc.TypeStruct{}}, {==}, opc.g0(tc, 6, 12, Sx.Opc.Variable{}, Some{Sx.Opc.TypeStruct{}}, {==}, opc.consts.out(Ks.KS(), False{}, 18n, th, 6n, Some{Sx.Opc.TypeStruct{}}, fc74, {==}, {==}, {==}))))))),
  (opc.main.below(a, t, b, c, tg, 12n, Some{Sx.Opc.Variable{}}, sa, sb, sc, esz, {==}, {==}, {==},
     opc.g0(tg4, 12, 17, Sx.Opc.Variable{}, Some{Sx.Opc.Variable{}}, {==}, opc.g0(tg3, 12, 16, Sx.Opc.Variable{}, Some{Sx.Opc.Variable{}}, {==}, opc.g0(tg2, 12, 15, Sx.Opc.Variable{}, Some{Sx.Opc.Variable{}}, {==}, opc.g0(tg1, 12, 14, Sx.Opc.Variable{}, Some{Sx.Opc.Variable{}}, {==}, T.set(Sx.Opc, 12, Sx.Opc.Variable{}, tc)))))),
  (opc.main.below(a, t, b, c, tg, 14n, Some{Sx.Opc.Variable{}}, sa, sb, sc, esz, {==}, {==}, {==},
     opc.g0(tg4, 14, 17, Sx.Opc.Variable{}, Some{Sx.Opc.Variable{}}, {==}, opc.g0(tg3, 14, 16, Sx.Opc.Variable{}, Some{Sx.Opc.Variable{}}, {==}, opc.g0(tg2, 14, 15, Sx.Opc.Variable{}, Some{Sx.Opc.Variable{}}, {==}, T.set(Sx.Opc, 14, Sx.Opc.Variable{}, tg1))))),
  (opc.main.below(a, t, b, c, tg, 15n, Some{Sx.Opc.Variable{}}, sa, sb, sc, esz, {==}, {==}, {==},
     opc.g0(tg4, 15, 17, Sx.Opc.Variable{}, Some{Sx.Opc.Variable{}}, {==}, opc.g0(tg3, 15, 16, Sx.Opc.Variable{}, Some{Sx.Opc.Variable{}}, {==}, T.set(Sx.Opc, 15, Sx.Opc.Variable{}, tg2)))),
  (opc.main.below(a, t, b, c, tg, 16n, Some{Sx.Opc.Variable{}}, sa, sb, sc, esz, {==}, {==}, {==},
     opc.g0(tg4, 16, 17, Sx.Opc.Variable{}, Some{Sx.Opc.Variable{}}, {==}, T.set(Sx.Opc, 16, Sx.Opc.Variable{}, tg3))),
   opc.main.below(a, t, b, c, tg, 17n, Some{Sx.Opc.Variable{}}, sa, sb, sc, esz, {==}, {==}, {==}, T.set(Sx.Opc, 17, Sx.Opc.Variable{}, tg4))))))))

# Env0 projections without unfolding Rw.Env0
# ------------------------------------------

def env.with_gc(e: De.Env, -B: Data, f: De.Env -> B, +gs: List<&2, Sx.Global>, +cs: Tr.Tree<Sx.Const>,
  hg: @+a: De.Env -> {f(Rw.Env.with_globals(a, gs)) == f(a) : B},
  hc: {f(Rw.Env.with_consts(e, cs)) == f(e) : B}) -> {f(Rw.Env.with_globals(Rw.Env.with_consts(e, cs), gs)) == f(e) : B}:
  %Equal.sym(B, f(Rw.Env.with_globals(Rw.Env.with_consts(e, cs), gs)), f(Rw.Env.with_consts(e, cs)), hg(Rw.Env.with_consts(e, cs))) : {_ == f(e) : B}
  hc

def env.wg.v(e: De.Env, +gs: List<&2, Sx.Global>) -> {De.Env.vulkan(Rw.Env.with_globals(e, gs)) == De.Env.vulkan(e) : Bool}:
  match e:
    case De.Env{_, _, _, _, _, _, _}: {==}

def env.wc.v(e: De.Env, +cs: Tr.Tree<Sx.Const>) -> {De.Env.vulkan(Rw.Env.with_consts(e, cs)) == De.Env.vulkan(e) : Bool}:
  match e:
    case De.Env{_, _, _, _, _, _, _}: {==}

def env.wg.d(e: De.Env, +gs: List<&2, Sx.Global>) -> {Va.Env.decorations(Rw.Env.with_globals(e, gs)) == Va.Env.decorations(e) : Tr.Tree<List<&2, De.Deco>>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}: {==}

def env.wc.d(e: De.Env, +cs: Tr.Tree<Sx.Const>) -> {Va.Env.decorations(Rw.Env.with_consts(e, cs)) == Va.Env.decorations(e) : Tr.Tree<List<&2, De.Deco>>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}: {==}

def env.wg.tl(e: De.Env, +gs: List<&2, Sx.Global>) -> {Va.Env.types_list(Rw.Env.with_globals(e, gs)) == Va.Env.types_list(e) : List<&2, Sx.Ty>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}: {==}

def env.wc.tl(e: De.Env, +cs: Tr.Tree<Sx.Const>) -> {Va.Env.types_list(Rw.Env.with_consts(e, cs)) == Va.Env.types_list(e) : List<&2, Sx.Ty>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}: {==}

def env.wg.t(e: De.Env, +gs: List<&2, Sx.Global>, +t: U32) -> {De.Env.type(Rw.Env.with_globals(e, gs), t) == De.Env.type(e, t) : Maybe<&2, Sx.Ty>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}: {==}

def env.wg.h(e: De.Env, +gs: List<&2, Sx.Global>, +x: U32, +k: U32) -> {De.Env.has(Rw.Env.with_globals(e, gs), x, k) == De.Env.has(e, x, k) : Bool}:
  match e:
    case De.Env{_, _, _, _, _, _, _}: {==}

def env.wc.h(e: De.Env, +cs: Tr.Tree<Sx.Const>, +x: U32, +k: U32) -> {De.Env.has(Rw.Env.with_consts(e, cs), x, k) == De.Env.has(e, x, k) : Bool}:
  match e:
    case De.Env{_, _, _, _, _, _, _}: {==}

def env.wg.n(e: De.Env, +gs: List<&2, Sx.Global>, +x: U32, +m: Maybe<&2, U32>, +k: U32) -> {De.Env.number(Rw.Env.with_globals(e, gs), x, m, k) == De.Env.number(e, x, m, k) : Maybe<&2, U32>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}: {==}

def env.wc.n(e: De.Env, +cs: Tr.Tree<Sx.Const>, +x: U32, +m: Maybe<&2, U32>, +k: U32) -> {De.Env.number(Rw.Env.with_consts(e, cs), x, m, k) == De.Env.number(e, x, m, k) : Maybe<&2, U32>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}: {==}

def env0.vulkan.head() -> {De.Env.vulkan(Rw.head.env0()) == True{} : Bool}:
  {==}

def env0.vulkan() -> {De.Env.vulkan(Rw.Env0()) == True{} : Bool}:
  %Equal.sym(Bool, De.Env.vulkan(Rw.Env0()), De.Env.vulkan(Rw.head.env0()), env.with_gc(Rw.head.env0(), Bool, e => De.Env.vulkan(e), Tt.Globals(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), a => env.wg.v(a, Tt.Globals()), env.wc.v(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})))) : {_ == True{} : Bool}
  env0.vulkan.head()

def env0.decos() -> {Va.Env.decorations(Rw.Env0()) == Va.Env.decorations(Rw.head.env0()) : Tr.Tree<List<&2, De.Deco>>}:
  env.with_gc(Rw.head.env0(), Tr.Tree<List<&2, De.Deco>>, e => Va.Env.decorations(e), Tt.Globals(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), a => env.wg.d(a, Tt.Globals()), env.wc.d(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})))

def env0.tlist() -> {Va.Env.types_list(Rw.Env0()) == Va.Env.types_list(Rw.head.env0()) : List<&2, Sx.Ty>}:
  env.with_gc(Rw.head.env0(), List<&2, Sx.Ty>, e => Va.Env.types_list(e), Tt.Globals(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), a => env.wg.tl(a, Tt.Globals()), env.wc.tl(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})))

def env0.type(+t: U32) -> {De.Env.type(Rw.Env0(), t) == De.Env.type(Rw.head.env0(), t) : Maybe<&2, Sx.Ty>}:
  env.with_gc(Rw.head.env0(), Maybe<&2, Sx.Ty>, e => De.Env.type(e, t), Tt.Globals(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), a => env.wg.t(a, Tt.Globals(), t), Rw.env.with_consts.type(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), t))

def env0.has(+x: U32, +k: U32) -> {De.Env.has(Rw.Env0(), x, k) == De.Env.has(Rw.head.env0(), x, k) : Bool}:
  env.with_gc(Rw.head.env0(), Bool, e => De.Env.has(e, x, k), Tt.Globals(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), a => env.wg.h(a, Tt.Globals(), x, k), env.wc.h(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), x, k))

def env0.num(+x: U32, +m: Maybe<&2, U32>, +k: U32) -> {De.Env.number(Rw.Env0(), x, m, k) == De.Env.number(Rw.head.env0(), x, m, k) : Maybe<&2, U32>}:
  env.with_gc(Rw.head.env0(), Maybe<&2, U32>, e => De.Env.number(e, x, m, k), Tt.Globals(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), a => env.wg.n(a, Tt.Globals(), x, m, k), env.wc.n(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), x, m, k))

# Part 2: Raws.models == 1n and Raws.are_valid
# --------------------------------------------

def models.bin(o: Sh.Bin, +x: U32, +y: U32, +ids: Sh.Ids, +n: U32, +rest: List<&2, De.Raw>, +k: Nat, +goal: Nat,
  cont: {Va.Raws.models(rest, k) == goal : Nat}) -> {Va.Raws.models(Rw.Bin.raws(Sh.Bin.is_test(o), Tt.Bin.opc(o), x, y, ids, n, rest), k) == goal : Nat}:
  match o:
    case Sh.Bin.add{}: cont
    case Sh.Bin.sub{}: cont
    case Sh.Bin.mul{}: cont
    case Sh.Bin.div{}: cont
    case Sh.Bin.mod{}: cont
    case Sh.Bin.and{}: cont
    case Sh.Bin.or{}: cont
    case Sh.Bin.xor{}: cont
    case Sh.Bin.shl{}: cont
    case Sh.Bin.shr{}: cont
    case Sh.Bin.eq{}: cont
    case Sh.Bin.ne{}: cont
    case Sh.Bin.lt{}: cont
    case Sh.Bin.ge{}: cont

def models.exp(e: Sh.Exp, +ids: Sh.Ids, +n: U32, +rest: List<&2, De.Raw>, +k: Nat, +goal: Nat,
  cont: {Va.Raws.models(rest, k) == goal : Nat}) -> {Va.Raws.models(Rw.Exp.raws(e, ids, n, rest), k) == goal : Nat}:
  match e:
    case Sh.Exp.k{_}: cont
    case Sh.Exp.var{_}: cont
    case Sh.Exp.at{+b, +i}:
      +j = Tt.Exp.next(i, n)
      models.exp(i, ids, n, Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, n), ids, j), Con{De.Raw{Sx.Opc.Load{}, [3, U32.inc(j), j, 32]}, rest}}, k, goal, cont)
    case Sh.Exp.op{+o, +x, +y}:
      +j = Tt.Exp.next(x, n)
      +rb = Rw.Bin.raws(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, Tt.Exp.next(y, j), rest)
      models.exp(x, ids, n, Rw.Exp.raws(y, ids, j, rb), k, goal,
        models.exp(y, ids, j, rb, k, goal, models.bin(o, Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, Tt.Exp.next(y, j), rest, k, goal, cont)))
    case Sh.Exp.ones{+x}:
      models.exp(x, ids, n, Con{De.Raw{Sx.Opc.BitCount{}, [3, Tt.Exp.next(x, n), Tt.Exp.id(x, ids, n)]}, rest}, k, goal, cont)
    case Sh.Exp.pick{+c, +x, +y}:
      +t = Tt.Exp.next(c, n)
      +j = Tt.Exp.next(x, U32.inc(t))
      +rsel : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Select{}, [3, Tt.Exp.next(y, j), t, Tt.Exp.id(x, ids, U32.inc(t)), Tt.Exp.id(y, ids, j)]}, rest}
      +ry = Rw.Exp.raws(y, ids, j, rsel)
      +rx = Rw.Exp.raws(x, ids, U32.inc(t), ry)
      models.exp(c, ids, n, Con{Rw.Test.raw(Tt.Exp.id(c, ids, n), ids, t), rx}, k, goal,
        models.exp(x, ids, U32.inc(t), ry, k, goal, models.exp(y, ids, j, rsel, k, goal, cont)))
    case Sh.Exp.lane{}: cont

def models.code(c: Sh.Code, +ids: Sh.Ids, +n: U32, +m: U32, +j: U32, +rest: List<&2, De.Raw>, +k: Nat, +goal: Nat,
  cont: {Va.Raws.models(rest, k) == goal : Nat}) -> {Va.Raws.models(Rw.Code.raws(c, ids, n, m, j, rest), k) == goal : Nat}:
  match c:
    case Sh.Code.end{}: cont
    case Sh.Code.set{+v, +e, +d}:
      +rd = Rw.Code.raws(d, ids, Tt.Exp.next(e, n), m, j, rest)
      models.exp(e, ids, n, Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, v), Tt.Exp.id(e, ids, n)]}, rd}, k, goal,
        models.code(d, ids, Tt.Exp.next(e, n), m, j, rest, k, goal, cont))
    case Sh.Code.put{+b, +i, +e, +d}:
      +ni = Tt.Exp.next(i, n)
      +p = Tt.Exp.next(e, ni)
      +rp : List<&2, De.Raw> = Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, n), ids, p), Con{De.Raw{Sx.Opc.Store{}, [p, Tt.Exp.id(e, ids, ni), 32]}, Rw.Code.raws(d, ids, U32.inc(p), m, j, rest)}}
      models.exp(i, ids, n, Rw.Exp.raws(e, ids, ni, rp), k, goal,
        models.exp(e, ids, ni, rp, k, goal, models.code(d, ids, U32.inc(p), m, j, rest, k, goal, cont)))
    case Sh.Code.if{+e, +a, +b, +d}:
      +l = Tt.Exp.next(e, n)
      +na = U32.add(l, 4)
      +nb = Tt.Code.next(a, na)
      +nd = Tt.Code.next(b, nb)
      +rbl : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [l]}, Con{De.Raw{Sx.Opc.Label{}, [l]}, Rw.Code.raws(d, ids, nd, m, j, rest)}}
      +rab : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [l]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 2)]}, Rw.Code.raws(b, ids, nb, m, j, rbl)}}
      +rt : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(e, ids, n), ids, U32.add(l, 3)), Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]},
        Con{De.Raw{Sx.Opc.BranchConditional{}, [U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 1)]}, Rw.Code.raws(a, ids, na, m, j, rab)}}}}
      models.exp(e, ids, n, rt, k, goal,
        models.code(a, ids, na, m, j, rab, k, goal,
          models.code(b, ids, nb, m, j, rbl, k, goal, models.code(d, ids, nd, m, j, rest, k, goal, cont))))
    case Sh.Code.switch{+e, +cs, +d}:
      +l = Tt.Exp.next(e, n)
      +na = Tt.Cases.count(cs, U32.inc(l))
      +nd = Tt.Code.next(cs, na)
      +rl : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [l]}, Rw.Code.raws(d, ids, nd, m, j, rest)}
      +rsm : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]}, Con{De.Raw{Sx.Opc.Switch{}, Con{Tt.Exp.id(e, ids, n), Con{l, Sh.Cases.words(cs, 0, l)}}}, Rw.Code.raws(cs, ids, na, l, l, rl)}}
      models.exp(e, ids, n, rsm, k, goal,
        models.code(cs, ids, na, l, l, rl, k, goal, models.code(d, ids, nd, m, j, rest, k, goal, cont)))
    case Sh.Code.case{+a, +cs}:
      +rbr : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [m]}, Rw.Code.raws(cs, ids, Tt.Code.next(a, n), m, U32.inc(j), rest)}
      models.code(a, ids, n, m, j, rbr, k, goal, models.code(cs, ids, Tt.Code.next(a, n), m, U32.inc(j), rest, k, goal, cont))

def models.loop(+h: U32, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +rest: List<&2, De.Raw>, +k: Nat, +goal: Nat,
  cont: {Va.Raws.models(rest, k) == goal : Nat}) -> {Va.Raws.models(Rw.Loop.raws(h, t, b, c, ids, rest), k) == goal : Nat}:
  +nt = U32.add(h, 4)
  +y = Tt.Exp.next(t, nt)
  +nb = U32.inc(y)
  +nc = Tt.Code.next(b, nb)
  +r_end : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Return{}, Nil{}}, Con{De.Raw{Sx.Opc.FunctionEnd{}, Nil{}}, rest}}
  +rb2 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [U32.add(h, 2)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 2)]}, Con{De.Raw{Sx.Opc.Branch{}, [h]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 3)]}, Rw.Code.raws(c, ids, nc, 0, 0, r_end)}}}}
  +rt : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(t, ids, nt), ids, y), Con{De.Raw{Sx.Opc.LoopMerge{}, [U32.add(h, 3), U32.add(h, 2), 0]},
    Con{De.Raw{Sx.Opc.BranchConditional{}, [y, U32.add(h, 1), U32.add(h, 3)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 1)]}, Rw.Code.raws(b, ids, nb, 0, 0, rb2)}}}}
  models.exp(t, ids, nt, rt, k, goal,
    models.code(b, ids, nb, 0, 0, rb2, k, goal, models.code(c, ids, nc, 0, 0, r_end, k, goal, cont)))

def models.consts(ks: List<&2, U32>, +n: U32, +rest: List<&2, De.Raw>, +k: Nat, +goal: Nat, cont: {Va.Raws.models(rest, k) == goal : Nat}) -> {Va.Raws.models(Rw.Consts.raws(ks, n, rest), k) == goal : Nat}:
  match ks:
    case Nil{}: cont
    case Con{_, more}: models.consts(more, U32.inc(n), rest, k, goal, cont)

def models.vars(m: Nat, +n: U32, +rest: List<&2, De.Raw>, +k: Nat, +goal: Nat, cont: {Va.Raws.models(rest, k) == goal : Nat}) -> {Va.Raws.models(Rw.Vars.raws(m, n, rest), k) == goal : Nat}:
  match m:
    case 0n: cont
    case 1n+p: models.vars(p, U32.inc(n), rest, k, goal, cont)

def models.clear(m: Nat, +n: U32, +z: U32, +rest: List<&2, De.Raw>, +k: Nat, +goal: Nat, cont: {Va.Raws.models(rest, k) == goal : Nat}) -> {Va.Raws.models(Rw.Clear.raws(m, n, z, rest), k) == goal : Nat}:
  match m:
    case 0n: cont
    case 1n+p: models.clear(p, U32.inc(n), z, rest, k, goal, cont)

def models.shader(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) ->
  {Va.Raws.models(Rw.Shader.raws(a, t, b, c), 0n) == 1n : Nat}:
  +r_loop = Rw.Loop.raws(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{})
  +r_a = Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0, r_loop)
  +r_cl = Rw.Clear.raws(28n, 92, 18, r_a)
  +mr = Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{})
  %Equal.sym(List<&2, De.Raw>, Rw.Shader.raws(a, t, b, c), Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr))), Tf.shader.raws.open(a, t, b, c)) : {Va.Raws.models(_, 0n) == 1n : Nat}
  models.consts(Ks.KS(), 18, Rw.Globals.raws(mr), 1n, 1n,
    models.vars(28n, 92, r_cl, 1n, 1n,
      models.clear(28n, 92, 18, r_a, 1n, 1n,
        models.code(a, Ks.Ids0(), 121, 0, 0, r_loop, 1n, 1n,
          models.loop(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{}, 1n, 1n, {==})))))

def raws.valid.step(+o: Sx.Opc, +xs: List<&2, U32>, +rest: List<&2, De.Raw>, +w: Va.Whole, +goal: Bool,
  h: {Va.Raw.is_valid(o, xs, w) == True{} : Bool}, cont: {Va.Raws.are_valid(rest, w) == goal : Bool}) ->
  {Va.Raws.are_valid(Con{De.Raw{o, xs}, rest}, w) == goal : Bool}:
  %Equal.sym(Bool, Va.Raw.is_valid(o, xs, w), True{}, h) : {Bool.and(_, Va.Raws.are_valid(rest, w)) == goal : Bool}
  cont

def raws.valid.bin(o: Sh.Bin, +x: U32, +y: U32, +ids: Sh.Ids, +n: U32, +rest: List<&2, De.Raw>, +w: Va.Whole, +goal: Bool,
  cont: {Va.Raws.are_valid(rest, w) == goal : Bool}) -> {Va.Raws.are_valid(Rw.Bin.raws(Sh.Bin.is_test(o), Tt.Bin.opc(o), x, y, ids, n, rest), w) == goal : Bool}:
  match o:
    case Sh.Bin.add{}: cont
    case Sh.Bin.sub{}: cont
    case Sh.Bin.mul{}: cont
    case Sh.Bin.div{}: cont
    case Sh.Bin.mod{}: cont
    case Sh.Bin.and{}: cont
    case Sh.Bin.or{}: cont
    case Sh.Bin.xor{}: cont
    case Sh.Bin.shl{}: cont
    case Sh.Bin.shr{}: cont
    case Sh.Bin.eq{}: cont
    case Sh.Bin.ne{}: cont
    case Sh.Bin.lt{}: cont
    case Sh.Bin.ge{}: cont

def raws.valid.exp(e: Sh.Exp, +ids: Sh.Ids, +n: U32, +rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>, +goal: Bool,
  cont: {Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) == goal : Bool}) ->
  {Va.Raws.are_valid(Rw.Exp.raws(e, ids, n, rest), Va.Whole{66816, Rw.Env0(), oids, 13}) == goal : Bool}:
  match e:
    case Sh.Exp.k{_}: cont
    case Sh.Exp.var{_}: cont
    case Sh.Exp.at{+b, +i}:
      +j = Tt.Exp.next(i, n)
      +rp : List<&2, De.Raw> = Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, n), ids, j), Con{De.Raw{Sx.Opc.Load{}, [3, U32.inc(j), j, 32]}, rest}}
      raws.valid.exp(i, ids, n, rp, oids, goal,
        raws.valid.step(Sx.Opc.Load{}, [3, U32.inc(j), j, 32], rest, Va.Whole{66816, Rw.Env0(), oids, 13}, goal, env0.vulkan(), cont))
    case Sh.Exp.op{+o, +x, +y}:
      +j = Tt.Exp.next(x, n)
      +rb = Rw.Bin.raws(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, Tt.Exp.next(y, j), rest)
      raws.valid.exp(x, ids, n, Rw.Exp.raws(y, ids, j, rb), oids, goal,
        raws.valid.exp(y, ids, j, rb, oids, goal, raws.valid.bin(o, Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, Tt.Exp.next(y, j), rest, Va.Whole{66816, Rw.Env0(), oids, 13}, goal, cont)))
    case Sh.Exp.ones{+x}:
      raws.valid.exp(x, ids, n, Con{De.Raw{Sx.Opc.BitCount{}, [3, Tt.Exp.next(x, n), Tt.Exp.id(x, ids, n)]}, rest}, oids, goal, cont)
    case Sh.Exp.pick{+c, +x, +y}:
      +t = Tt.Exp.next(c, n)
      +j = Tt.Exp.next(x, U32.inc(t))
      +rsel : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Select{}, [3, Tt.Exp.next(y, j), t, Tt.Exp.id(x, ids, U32.inc(t)), Tt.Exp.id(y, ids, j)]}, rest}
      +ry = Rw.Exp.raws(y, ids, j, rsel)
      +rx = Rw.Exp.raws(x, ids, U32.inc(t), ry)
      raws.valid.exp(c, ids, n, Con{Rw.Test.raw(Tt.Exp.id(c, ids, n), ids, t), rx}, oids, goal,
        raws.valid.exp(x, ids, U32.inc(t), ry, oids, goal, raws.valid.exp(y, ids, j, rsel, oids, goal, cont)))
    case Sh.Exp.lane{}: cont

def raws.valid.code(c: Sh.Code, +ids: Sh.Ids, +n: U32, +m: U32, +j: U32, +rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>, +goal: Bool,
  cont: {Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) == goal : Bool}) ->
  {Va.Raws.are_valid(Rw.Code.raws(c, ids, n, m, j, rest), Va.Whole{66816, Rw.Env0(), oids, 13}) == goal : Bool}:
  match c:
    case Sh.Code.end{}: cont
    case Sh.Code.set{+v, +e, +d}:
      +rd = Rw.Code.raws(d, ids, Tt.Exp.next(e, n), m, j, rest)
      raws.valid.exp(e, ids, n, Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, v), Tt.Exp.id(e, ids, n)]}, rd}, oids, goal,
        raws.valid.code(d, ids, Tt.Exp.next(e, n), m, j, rest, oids, goal, cont))
    case Sh.Code.put{+b, +i, +e, +d}:
      +ni = Tt.Exp.next(i, n)
      +p = Tt.Exp.next(e, ni)
      +rd = Rw.Code.raws(d, ids, U32.inc(p), m, j, rest)
      +rp : List<&2, De.Raw> = Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, n), ids, p), Con{De.Raw{Sx.Opc.Store{}, [p, Tt.Exp.id(e, ids, ni), 32]}, rd}}
      raws.valid.exp(i, ids, n, Rw.Exp.raws(e, ids, ni, rp), oids, goal,
        raws.valid.exp(e, ids, ni, rp, oids, goal,
          raws.valid.step(Sx.Opc.Store{}, [p, Tt.Exp.id(e, ids, ni), 32], rd, Va.Whole{66816, Rw.Env0(), oids, 13}, goal, env0.vulkan(),
            raws.valid.code(d, ids, U32.inc(p), m, j, rest, oids, goal, cont))))
    case Sh.Code.if{+e, +a, +b, +d}:
      +l = Tt.Exp.next(e, n)
      +na = U32.add(l, 4)
      +nb = Tt.Code.next(a, na)
      +nd = Tt.Code.next(b, nb)
      +rbl : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [l]}, Con{De.Raw{Sx.Opc.Label{}, [l]}, Rw.Code.raws(d, ids, nd, m, j, rest)}}
      +rab : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [l]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 2)]}, Rw.Code.raws(b, ids, nb, m, j, rbl)}}
      +rt : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(e, ids, n), ids, U32.add(l, 3)), Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]},
        Con{De.Raw{Sx.Opc.BranchConditional{}, [U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 1)]}, Rw.Code.raws(a, ids, na, m, j, rab)}}}}
      raws.valid.exp(e, ids, n, rt, oids, goal,
        raws.valid.code(a, ids, na, m, j, rab, oids, goal,
          raws.valid.code(b, ids, nb, m, j, rbl, oids, goal, raws.valid.code(d, ids, nd, m, j, rest, oids, goal, cont))))
    case Sh.Code.switch{+e, +cs, +d}:
      +l = Tt.Exp.next(e, n)
      +na = Tt.Cases.count(cs, U32.inc(l))
      +nd = Tt.Code.next(cs, na)
      +rl : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [l]}, Rw.Code.raws(d, ids, nd, m, j, rest)}
      +rsm : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]}, Con{De.Raw{Sx.Opc.Switch{}, Con{Tt.Exp.id(e, ids, n), Con{l, Sh.Cases.words(cs, 0, l)}}}, Rw.Code.raws(cs, ids, na, l, l, rl)}}
      raws.valid.exp(e, ids, n, rsm, oids, goal,
        raws.valid.code(cs, ids, na, l, l, rl, oids, goal, raws.valid.code(d, ids, nd, m, j, rest, oids, goal, cont)))
    case Sh.Code.case{+a, +cs}:
      +rbr : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [m]}, Rw.Code.raws(cs, ids, Tt.Code.next(a, n), m, U32.inc(j), rest)}
      raws.valid.code(a, ids, n, m, j, rbr, oids, goal, raws.valid.code(cs, ids, Tt.Code.next(a, n), m, U32.inc(j), rest, oids, goal, cont))

def raws.valid.loop(+h: U32, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>, +goal: Bool,
  cont: {Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) == goal : Bool}) ->
  {Va.Raws.are_valid(Rw.Loop.raws(h, t, b, c, ids, rest), Va.Whole{66816, Rw.Env0(), oids, 13}) == goal : Bool}:
  +nt = U32.add(h, 4)
  +y = Tt.Exp.next(t, nt)
  +nb = U32.inc(y)
  +nc = Tt.Code.next(b, nb)
  +r_end : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Return{}, Nil{}}, Con{De.Raw{Sx.Opc.FunctionEnd{}, Nil{}}, rest}}
  +rb2 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [U32.add(h, 2)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 2)]}, Con{De.Raw{Sx.Opc.Branch{}, [h]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 3)]}, Rw.Code.raws(c, ids, nc, 0, 0, r_end)}}}}
  +rt : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(t, ids, nt), ids, y), Con{De.Raw{Sx.Opc.LoopMerge{}, [U32.add(h, 3), U32.add(h, 2), 0]},
    Con{De.Raw{Sx.Opc.BranchConditional{}, [y, U32.add(h, 1), U32.add(h, 3)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 1)]}, Rw.Code.raws(b, ids, nb, 0, 0, rb2)}}}}
  raws.valid.exp(t, ids, nt, rt, oids, goal,
    raws.valid.code(b, ids, nb, 0, 0, rb2, oids, goal, raws.valid.code(c, ids, nc, 0, 0, r_end, oids, goal, cont)))

def raws.valid.consts(ks: List<&2, U32>, +n: U32, +rest: List<&2, De.Raw>, +w: Va.Whole, +goal: Bool, cont: {Va.Raws.are_valid(rest, w) == goal : Bool}) -> {Va.Raws.are_valid(Rw.Consts.raws(ks, n, rest), w) == goal : Bool}:
  match ks:
    case Nil{}: cont
    case Con{_, more}: raws.valid.consts(more, U32.inc(n), rest, w, goal, cont)

def raws.valid.clear(m: Nat, +n: U32, +z: U32, +rest: List<&2, De.Raw>, +w: Va.Whole, +goal: Bool, cont: {Va.Raws.are_valid(rest, w) == goal : Bool}) -> {Va.Raws.are_valid(Rw.Clear.raws(m, n, z, rest), w) == goal : Bool}:
  match m:
    case 0n: cont
    case 1n+p: raws.valid.clear(p, U32.inc(n), z, rest, w, goal, cont)

def env0.ty(+k: U32, +ty: Sx.Ty, h: {De.Env.type(Rw.head.env0(), k) == Some{ty} : Maybe<&2, Sx.Ty>}) -> {De.Env.type(Rw.Env0(), k) == Some{ty} : Maybe<&2, Sx.Ty>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), k), De.Env.type(Rw.head.env0(), k), env0.type(k)) : {_ == Some{ty} : Maybe<&2, Sx.Ty>}
  h

def raws.valid.var(+ty: U32, +id: U32, +cls: U32, +val: Sx.Ty, +rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>, +goal: Bool,
  hs: {Va.Whole.is_class(Va.Whole{66816, Rw.Env0(), oids, 13}, cls) == True{} : Bool},
  ht: {De.Env.type(Rw.head.env0(), ty) == Some{val} : Maybe<&2, Sx.Ty>},
  hc: {U32.is_eq(Va.Shape.pointer_class(Sx.Ty.shape(val)), Bool.pick(U32, U32.is_eq(cls, 12), 2, cls)) == True{} : Bool},
  cont: {Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) == goal : Bool}) ->
  {Va.Raws.are_valid(Con{De.Raw{Sx.Opc.Variable{}, [ty, id, cls]}, rest}, Va.Whole{66816, Rw.Env0(), oids, 13}) == goal : Bool}:
  raws.valid.step(Sx.Opc.Variable{}, [ty, id, cls], rest, Va.Whole{66816, Rw.Env0(), oids, 13}, goal,
    (%Equal.sym(Bool, Va.Whole.is_class(Va.Whole{66816, Rw.Env0(), oids, 13}, cls), True{}, hs) :
      {Bool.and(_, Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, x => U32.is_eq(Va.Shape.pointer_class(Sx.Ty.shape(x)), Bool.pick(U32, U32.is_eq(cls, 12), 2, cls)), De.Env.type(Rw.Env0(), ty)))) == True{} : Bool};
     %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), ty), Some{val}, env0.ty(ty, val, ht)) :
      {Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, x => U32.is_eq(Va.Shape.pointer_class(Sx.Ty.shape(x)), Bool.pick(U32, U32.is_eq(cls, 12), 2, cls)), _)) == True{} : Bool}; hc), cont)

def raws.valid.vars(m: Nat, +n: U32, +rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>, +goal: Bool,
  cont: {Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) == goal : Bool}) ->
  {Va.Raws.are_valid(Rw.Vars.raws(m, n, rest), Va.Whole{66816, Rw.Env0(), oids, 13}) == goal : Bool}:
  match m:
    case 0n: cont
    case 1n++p: raws.valid.var(10, n, 7, Tt.Ty.to_var(), Rw.Vars.raws(p, U32.inc(n), rest), oids, goal, {==}, {==}, {==}, raws.valid.vars(p, U32.inc(n), rest, oids, goal, cont))

def raw.valid.inner1(+x: U32, +oids: Tr.Tree<Sx.Opc>, h2: {De.Env.has(Rw.head.env0(), x, 2) == False{} : Bool}, h3: {De.Env.has(Rw.head.env0(), x, 3) == False{} : Bool}) ->
  {Va.Whole.are_inner([x], Va.Whole{66816, Rw.Env0(), oids, 13}) == True{} : Bool}:
  %Equal.sym(Bool, De.Env.has(Rw.Env0(), x, 2), De.Env.has(Rw.head.env0(), x, 2), env0.has(x, 2)) : {Bool.and(Bool.and(Bool.not(_), Bool.not(De.Env.has(Rw.Env0(), x, 3))), True{}) == True{} : Bool}
  %Equal.sym(Bool, De.Env.has(Rw.Env0(), x, 3), De.Env.has(Rw.head.env0(), x, 3), env0.has(x, 3)) : {Bool.and(Bool.and(Bool.not(De.Env.has(Rw.head.env0(), x, 2)), Bool.not(_)), True{}) == True{} : Bool}
  %Equal.sym(Bool, De.Env.has(Rw.head.env0(), x, 2), False{}, h2) : {Bool.and(Bool.and(Bool.not(_), Bool.not(De.Env.has(Rw.head.env0(), x, 3))), True{}) == True{} : Bool}
  %Equal.sym(Bool, De.Env.has(Rw.head.env0(), x, 3), False{}, h3) : {Bool.and(Bool.not(_), True{}) == True{} : Bool}
  {==}

def raw.valid.deco(+id: U32, +k: U32, +xs: List<&2, U32>, +p: Sx.Opc, +rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>, +goal: Bool,
  hk: {U32.is_eq(k, 3) == False{} : Bool}, hg: {Tr.Tree.get(Sx.Opc, oids, id) == Some{p} : Maybe<&2, Sx.Opc>}, hf: {Va.Deco.fits(xs, p, k) == True{} : Bool},
  cont: {Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) == goal : Bool}) ->
  {Va.Raws.are_valid(Con{De.Raw{Sx.Opc.Decorate{}, Con{id, Con{k, xs}}}, rest}, Va.Whole{66816, Rw.Env0(), oids, 13}) == goal : Bool}:
  raws.valid.step(Sx.Opc.Decorate{}, Con{id, Con{k, xs}}, rest, Va.Whole{66816, Rw.Env0(), oids, 13}, goal,
    (%Equal.sym(Bool, U32.is_eq(k, 3), False{}, hk) : {Bool.and(Bool.or(Bool.not(_), False{}), Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, q => Va.Deco.fits(xs, q, k), Tr.Tree.get(Sx.Opc, oids, id)))) == True{} : Bool};
     %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, oids, id), Some{p}, hg) : {Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, q => Va.Deco.fits(xs, q, k), _)) == True{} : Bool}; hf), cont)

def raw.valid.deco2(+id: U32, +b: U32, +rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>, +goal: Bool,
  +hg: {Tr.Tree.get(Sx.Opc, oids, id) == Some{Sx.Opc.Variable{}} : Maybe<&2, Sx.Opc>},
  cont: {Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) == goal : Bool}) ->
  {Va.Raws.are_valid(Con{De.Raw{Sx.Opc.Decorate{}, [id, 34, 0]}, Con{De.Raw{Sx.Opc.Decorate{}, [id, 33, b]}, rest}}, Va.Whole{66816, Rw.Env0(), oids, 13}) == goal : Bool}:
  raw.valid.deco(id, 34, [0], Sx.Opc.Variable{}, Con{De.Raw{Sx.Opc.Decorate{}, [id, 33, b]}, rest}, oids, goal, {==}, hg, {==},
    raw.valid.deco(id, 33, [b], Sx.Opc.Variable{}, rest, oids, goal, {==}, hg, {==}, cont))

def raws.valid.head(+rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>, +goal: Bool, mk: MakersOk(oids),
  cont: {Va.Raws.are_valid(rest, Va.Whole{66816, Rw.Env0(), oids, 13}) == goal : Bool}) ->
  {Va.Raws.are_valid(Rw.Head.raws(rest), Va.Whole{66816, Rw.Env0(), oids, 13}) == goal : Bool}:
  match mk:
    case Tuple{g5, Tuple{g6, Tuple{g12, Tuple{g14, Tuple{g15, Tuple{g16, g17}}}}}}:
      +w : Va.Whole = Va.Whole{66816, Rw.Env0(), oids, 13}
      +r11 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}
      +r10 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, r11}
      +r7 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]}, Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]}, Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]}, r10}}}
      +r6 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.TypeStruct{}, [6, 5]}, r7}
      +r5 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.TypeRuntimeArray{}, [5, 3]}, r6}
      +r_t : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.TypeVoid{}, [1]}, Con{De.Raw{Sx.Opc.TypeBool{}, [2]}, Con{De.Raw{Sx.Opc.TypeInt{}, [3, 32, 0]}, Con{De.Raw{Sx.Opc.TypeVector{}, [4, 3, 3]}, r5}}}}
      +r_d17 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Decorate{}, [17, 34, 0]}, Con{De.Raw{Sx.Opc.Decorate{}, [17, 33, 3]}, r_t}}
      +r_d16 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Decorate{}, [16, 34, 0]}, Con{De.Raw{Sx.Opc.Decorate{}, [16, 33, 2]}, r_d17}}
      +r_d15 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Decorate{}, [15, 34, 0]}, Con{De.Raw{Sx.Opc.Decorate{}, [15, 33, 1]}, r_d16}}
      +r_d14 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Decorate{}, [14, 34, 0]}, Con{De.Raw{Sx.Opc.Decorate{}, [14, 33, 0]}, r_d15}}
      +r_md : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.MemberDecorate{}, [6, 0, 35, 0]}, r_d14}
      +r_d6 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Decorate{}, [6, 2]}, r_md}
      +r_d5 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Decorate{}, [5, 6, 4]}, r_d6}
      raw.valid.deco(12, 11, [28], Sx.Opc.Variable{}, r_d5, oids, goal, {==}, g12, {==},
        raw.valid.deco(5, 6, [4], Sx.Opc.TypeRuntimeArray{}, r_d6, oids, goal, {==}, g5, {==},
          raw.valid.deco(6, 2, Nil{}, Sx.Opc.TypeStruct{}, r_md, oids, goal, {==}, g6, {==},
            raws.valid.step(Sx.Opc.MemberDecorate{}, [6, 0, 35, 0], r_d14, w, goal,
              (%Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), 6), Some{Tt.Ty.buffer()}, env0.ty(6, Tt.Ty.buffer(), {==})) :
                {Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, t => Nat.is_lt(0n, Va.Ty.members(t)), _)) == True{} : Bool}; {==}),
              raw.valid.deco2(14, 0, r_d15, oids, goal, g14,
                raw.valid.deco2(15, 1, r_d16, oids, goal, g15,
                  raw.valid.deco2(16, 2, r_d17, oids, goal, g16,
                    raw.valid.deco2(17, 3, r_t, oids, goal, g17,
                      raws.valid.step(Sx.Opc.TypeRuntimeArray{}, [5, 3], r6, w, goal, raw.valid.inner1(3, oids, {==}, {==}),
                        raws.valid.step(Sx.Opc.TypeStruct{}, [6, 5], r7, w, goal, raw.valid.inner1(5, oids, {==}, {==}),
                          raws.valid.step(Sx.Opc.TypePointer{}, [7, 1, 4], r10, w, goal, raw.valid.inner1(4, oids, {==}, {==}),
                            raws.valid.step(Sx.Opc.TypePointer{}, [10, 7, 3], r11, w, goal, raw.valid.inner1(3, oids, {==}, {==}),
                              raws.valid.step(Sx.Opc.TypeFunction{}, [11, 1], rest, w, goal, raw.valid.inner1(1, oids, {==}, {==}), cont)))))))))))))

def raws.valid.shader(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +oids: Tr.Tree<Sx.Opc>, mk: MakersOk(oids)) ->
  {Va.Raws.are_valid(Rw.Shader.raws(a, t, b, c), Va.Whole{66816, Rw.Env0(), oids, 13}) == True{} : Bool}:
  +w : Va.Whole = Va.Whole{66816, Rw.Env0(), oids, 13}
  +t7 : Sx.Ty = Sx.Ty{7, Sx.Shape.pointer{Sx.Storage.input{}, Tt.Ty.three()}}
  +t8 : Sx.Ty = Sx.Ty{8, Sx.Shape.pointer{Sx.Storage.buffer{}, Tt.Ty.buffer()}}
  +r_loop = Rw.Loop.raws(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{})
  +r_a = Rw.Code.raws(a, Ks.Ids0(), 121, 0, 0, r_loop)
  +r_cl = Rw.Clear.raws(28n, 92, 18, r_a)
  +r_v = Rw.Vars.raws(28n, 92, r_cl)
  +r_l120 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [120]}, r_v}
  +mr : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Function{}, [1, 13, 0, 11]}, r_l120}
  +rg17 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Variable{}, [8, 17, 12]}, mr}
  +rg16 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Variable{}, [8, 16, 12]}, rg17}
  +rg15 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Variable{}, [8, 15, 12]}, rg16}
  +rg14 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Variable{}, [8, 14, 12]}, rg15}
  %Equal.sym(List<&2, De.Raw>, Rw.Shader.raws(a, t, b, c), Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr))), Tf.shader.raws.open(a, t, b, c)) : {Va.Raws.are_valid(_, w) == True{} : Bool}
  raws.valid.head(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr)), oids, True{}, mk,
    raws.valid.consts(Ks.KS(), 18, Rw.Globals.raws(mr), w, True{},
      raws.valid.var(7, 12, 1, t7, rg14, oids, True{}, {==}, {==}, {==},
        raws.valid.var(8, 14, 12, t8, rg15, oids, True{}, {==}, {==}, {==},
          raws.valid.var(8, 15, 12, t8, rg16, oids, True{}, {==}, {==}, {==},
            raws.valid.var(8, 16, 12, t8, rg17, oids, True{}, {==}, {==}, {==},
              raws.valid.var(8, 17, 12, t8, mr, oids, True{}, {==}, {==}, {==},
                raws.valid.step(Sx.Opc.Function{}, [1, 13, 0, 11], r_l120, w, True{},
                  (%Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), 11), Some{Tt.Ty.main()}, env0.ty(11, Tt.Ty.main(), {==})) :
                    {Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, x => Va.Ty.gives(x, 1), _)) == True{} : Bool}; {==}),
                  raws.valid.vars(28n, 92, r_cl, oids, True{},
                    raws.valid.clear(28n, 92, 18, r_a, w, True{},
                      raws.valid.code(a, Ks.Ids0(), 121, 0, 0, r_loop, oids, True{},
                        raws.valid.loop(Tt.Code.next(a, 121), t, b, c, Ks.Ids0(), Nil{}, oids, True{}, {==}))))))))))))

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
    {Bool.and(Bool.not(Bool.xor(True{}, _)), Bool.and(Nat.is_eq(List.length(&2, De.Entry, De.Env.entries(Rw.Env0())), 1n), Bool.and(Va.Modes.are_valid(De.Env.modes(Rw.Env0()), 13, [1, 5345]), Va.Numbers.are_distinct(Va.Modes.kinds(De.Env.modes(Rw.Env0())))))) == True{} : Bool}
  %Equal.sym(List<&2, De.Entry>, De.Env.entries(Rw.Env0()), De.Env.entries(Rw.head.env0()), Tf.env0.entries()) :
    {Bool.and(Nat.is_eq(List.length(&2, De.Entry, _), 1n), Bool.and(Va.Modes.are_valid(De.Env.modes(Rw.Env0()), 13, [1, 5345]), Va.Numbers.are_distinct(Va.Modes.kinds(De.Env.modes(Rw.Env0()))))) == True{} : Bool}
  %Equal.sym(List<&2, De.Mode>, De.Env.modes(Rw.Env0()), De.Env.modes(Rw.head.env0()), Tf.env0.modes()) :
    {Bool.and(Nat.is_eq(List.length(&2, De.Entry, De.Env.entries(Rw.head.env0())), 1n), Bool.and(Va.Modes.are_valid(_, 13, [1, 5345]), Va.Numbers.are_distinct(Va.Modes.kinds(_)))) == True{} : Bool}
  head.env0.modes.ok()

def head.env0.globals.ok() ->
  {Va.Whole.has_globals(Va.Whole{66816, Rw.head.env0(), Tr.Tree.none{}, 13}, Tt.Globals()) == True{} : Bool}:
  {==}

def whole.globals.body(n17: Maybe<&2, U32>, n16: Maybe<&2, U32>, n15: Maybe<&2, U32>, n14: Maybe<&2, U32>, +h6: Bool, h12: Bool, es: List<&2, De.Entry>) -> Bool:
  Bool.and(Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), n17)), Bool.and(h6,
   Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), n16)), Bool.and(h6,
   Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), n15)), Bool.and(h6,
   Bool.and(Va.Maybe.holds(Maybe.map(&2, U32, Bool, n => U32.is_eq(n, 0), n14)), Bool.and(h6, Bool.not(h12))))))))),
   Va.Numbers.are_all([17, 16, 15, 14, 12], Va.Entries.ids(es)))

def whole.has_globals(+oids: Tr.Tree<Sx.Opc>) ->
  {Va.Whole.has_globals(Va.Whole{66816, Rw.Env0(), oids, 13}, Tt.Globals()) == True{} : Bool}:
  +e0 = Rw.Env0()
  +eh = Rw.head.env0()
  %Equal.sym(Maybe<&2, U32>, De.Env.number(e0, 17, None{}, 34), De.Env.number(eh, 17, None{}, 34), env0.num(17, None{}, 34)) :
    {whole.globals.body(_, De.Env.number(e0, 16, None{}, 34), De.Env.number(e0, 15, None{}, 34), De.Env.number(e0, 14, None{}, 34), De.Env.has(e0, 6, 2), De.Env.has(e0, 12, 34), De.Env.entries(e0)) == True{} : Bool}
  %Equal.sym(Maybe<&2, U32>, De.Env.number(e0, 16, None{}, 34), De.Env.number(eh, 16, None{}, 34), env0.num(16, None{}, 34)) :
    {whole.globals.body(De.Env.number(eh, 17, None{}, 34), _, De.Env.number(e0, 15, None{}, 34), De.Env.number(e0, 14, None{}, 34), De.Env.has(e0, 6, 2), De.Env.has(e0, 12, 34), De.Env.entries(e0)) == True{} : Bool}
  %Equal.sym(Maybe<&2, U32>, De.Env.number(e0, 15, None{}, 34), De.Env.number(eh, 15, None{}, 34), env0.num(15, None{}, 34)) :
    {whole.globals.body(De.Env.number(eh, 17, None{}, 34), De.Env.number(eh, 16, None{}, 34), _, De.Env.number(e0, 14, None{}, 34), De.Env.has(e0, 6, 2), De.Env.has(e0, 12, 34), De.Env.entries(e0)) == True{} : Bool}
  %Equal.sym(Maybe<&2, U32>, De.Env.number(e0, 14, None{}, 34), De.Env.number(eh, 14, None{}, 34), env0.num(14, None{}, 34)) :
    {whole.globals.body(De.Env.number(eh, 17, None{}, 34), De.Env.number(eh, 16, None{}, 34), De.Env.number(eh, 15, None{}, 34), _, De.Env.has(e0, 6, 2), De.Env.has(e0, 12, 34), De.Env.entries(e0)) == True{} : Bool}
  %Equal.sym(Bool, De.Env.has(e0, 6, 2), De.Env.has(eh, 6, 2), env0.has(6, 2)) :
    {whole.globals.body(De.Env.number(eh, 17, None{}, 34), De.Env.number(eh, 16, None{}, 34), De.Env.number(eh, 15, None{}, 34), De.Env.number(eh, 14, None{}, 34), _, De.Env.has(e0, 12, 34), De.Env.entries(e0)) == True{} : Bool}
  %Equal.sym(Bool, De.Env.has(e0, 12, 34), De.Env.has(eh, 12, 34), env0.has(12, 34)) :
    {whole.globals.body(De.Env.number(eh, 17, None{}, 34), De.Env.number(eh, 16, None{}, 34), De.Env.number(eh, 15, None{}, 34), De.Env.number(eh, 14, None{}, 34), De.Env.has(eh, 6, 2), _, De.Env.entries(e0)) == True{} : Bool}
  %Equal.sym(List<&2, De.Entry>, De.Env.entries(e0), De.Env.entries(eh), Tf.env0.entries()) :
    {whole.globals.body(De.Env.number(eh, 17, None{}, 34), De.Env.number(eh, 16, None{}, 34), De.Env.number(eh, 15, None{}, 34), De.Env.number(eh, 14, None{}, 34), De.Env.has(eh, 6, 2), De.Env.has(eh, 12, 34), _) == True{} : Bool}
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
      +hed = K.and.r(U32.is_lt(i, 28), Bool.and(ExpOk(e), CodeOk(d, False{})), h0)
      %Equal.sym(Bool, U32.is_lt(i, 28), True{}, K.and.l(U32.is_lt(i, 28), Bool.and(ExpOk(e), CodeOk(d, False{})), h0)) : {Bool.and(_, Bool.and(ExpOk(e), CodeOk(Ks.Seq(d, k), False{}))) == True{} : Bool}
      %Equal.sym(Bool, ExpOk(e), True{}, K.and.l(ExpOk(e), CodeOk(d, False{}), hed)) : {Bool.and(_, CodeOk(Ks.Seq(d, k), False{})) == True{} : Bool}
      code.ok.seq(d, k, K.and.r(ExpOk(e), CodeOk(d, False{}), hed), hk)
    case Sh.Code.put{+b, +i, +e, +d} +h0:
      +h1 = K.and.r(U32.is_lt(b, 4), Bool.and(ExpOk(i), Bool.and(ExpOk(e), CodeOk(d, False{}))), h0)
      +h2 = K.and.r(ExpOk(i), Bool.and(ExpOk(e), CodeOk(d, False{})), h1)
      %Equal.sym(Bool, U32.is_lt(b, 4), True{}, K.and.l(U32.is_lt(b, 4), Bool.and(ExpOk(i), Bool.and(ExpOk(e), CodeOk(d, False{}))), h0)) : {Bool.and(_, Bool.and(ExpOk(i), Bool.and(ExpOk(e), CodeOk(Ks.Seq(d, k), False{})))) == True{} : Bool}
      %Equal.sym(Bool, ExpOk(i), True{}, K.and.l(ExpOk(i), Bool.and(ExpOk(e), CodeOk(d, False{})), h1)) : {Bool.and(_, Bool.and(ExpOk(e), CodeOk(Ks.Seq(d, k), False{}))) == True{} : Bool}
      %Equal.sym(Bool, ExpOk(e), True{}, K.and.l(ExpOk(e), CodeOk(d, False{}), h2)) : {Bool.and(_, CodeOk(Ks.Seq(d, k), False{})) == True{} : Bool}
      code.ok.seq(d, k, K.and.r(ExpOk(e), CodeOk(d, False{}), h2), hk)
    case Sh.Code.if{+t, +a, +b, +d} +h0:
      +h1 = K.and.r(ExpOk(t), Bool.and(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(d, False{}))), h0)
      +h2 = K.and.r(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(d, False{})), h1)
      %Equal.sym(Bool, ExpOk(t), True{}, K.and.l(ExpOk(t), Bool.and(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(d, False{}))), h0)) : {Bool.and(_, Bool.and(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(Ks.Seq(d, k), False{})))) == True{} : Bool}
      %Equal.sym(Bool, CodeOk(a, False{}), True{}, K.and.l(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(d, False{})), h1)) : {Bool.and(_, Bool.and(CodeOk(b, False{}), CodeOk(Ks.Seq(d, k), False{}))) == True{} : Bool}
      %Equal.sym(Bool, CodeOk(b, False{}), True{}, K.and.l(CodeOk(b, False{}), CodeOk(d, False{}), h2)) : {Bool.and(_, CodeOk(Ks.Seq(d, k), False{})) == True{} : Bool}
      code.ok.seq(d, k, K.and.r(CodeOk(b, False{}), CodeOk(d, False{}), h2), hk)
    case Sh.Code.switch{+e, +cs, +d} +h0:
      +h1 = K.and.r(ExpOk(e), Bool.and(Bool.not(Nat.is_eq(Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(d, False{}))), h0)
      +h2 = K.and.r(Bool.not(Nat.is_eq(Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(d, False{})), h1)
      %Equal.sym(Bool, ExpOk(e), True{}, K.and.l(ExpOk(e), Bool.and(Bool.not(Nat.is_eq(Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(d, False{}))), h0)) : {Bool.and(_, Bool.and(Bool.not(Nat.is_eq(Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(Ks.Seq(d, k), False{})))) == True{} : Bool}
      %Equal.sym(Bool, Bool.not(Nat.is_eq(Cases.len(cs), 0n)), True{}, K.and.l(Bool.not(Nat.is_eq(Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(d, False{})), h1)) : {Bool.and(_, Bool.and(CodeOk(cs, True{}), CodeOk(Ks.Seq(d, k), False{}))) == True{} : Bool}
      %Equal.sym(Bool, CodeOk(cs, True{}), True{}, K.and.l(CodeOk(cs, True{}), CodeOk(d, False{}), h2)) : {Bool.and(_, CodeOk(Ks.Seq(d, k), False{})) == True{} : Bool}
      code.ok.seq(d, k, K.and.r(CodeOk(cs, True{}), CodeOk(d, False{}), h2), hk)
    case Sh.Code.case{a, cs} h:
      K.ff({CodeOk(Ks.Seq(Sh.Code.case{a, cs}, k), False{}) == True{} : Bool}, h)

def code.ok.cases.app(xs: List<&2, Ma.Op>, +ys: List<&2, Ma.Op>,
  +hx: {CodeOk(Ma.Ops.cases(xs), True{}) == True{} : Bool}, +hy: {CodeOk(Ma.Ops.cases(ys), True{}) == True{} : Bool}) ->
  {CodeOk(Ma.Ops.cases(List.append(&2, Ma.Op, xs, ys)), True{}) == True{} : Bool}:
  match xs hx:
    case Nil{} _:
      hy
    case Con{+x, +rest} +h0:
      %Equal.sym(Bool, CodeOk(Ma.Op.code(x), False{}), True{}, K.and.l(CodeOk(Ma.Op.code(x), False{}), CodeOk(Ma.Ops.cases(rest), True{}), h0)) :
        {Bool.and(_, CodeOk(Ma.Ops.cases(List.append(&2, Ma.Op, rest, ys)), True{})) == True{} : Bool}
      code.ok.cases.app(rest, ys, K.and.r(CodeOk(Ma.Op.code(x), False{}), CodeOk(Ma.Ops.cases(rest), True{}), h0), hy)

def code.ok.a() -> {CodeOk(Ks.A(Ma.Machine.shader()), False{}) == True{} : Bool}: {==}
def exp.ok.t() -> {ExpOk(Ks.T(Ma.Machine.shader())) == True{} : Bool}: {==}
def code.ok.z() -> {CodeOk(Ks.Z(Ma.Machine.shader()), False{}) == True{} : Bool}: {==}
def code.ok.turn.head() -> {CodeOk(Ks.Turn.head(), False{}) == True{} : Bool}: {==}
def code.ok.o1() -> {CodeOk(Ma.Ops.cases(Ks.Ops1()), True{}) == True{} : Bool}: {==}
def code.ok.o2() -> {CodeOk(Ma.Ops.cases(Ks.Ops2()), True{}) == True{} : Bool}: {==}
def code.ok.o3() -> {CodeOk(Ma.Ops.cases(Ks.Ops3()), True{}) == True{} : Bool}: {==}
def code.ok.o4() -> {CodeOk(Ma.Ops.cases(Ks.Ops4()), True{}) == True{} : Bool}: {==}
def code.ok.fadd() -> {CodeOk(Ks.Fl.add(), False{}) == True{} : Bool}: {==}
def code.ok.ftimes() -> {CodeOk(Ks.Fl.times(), False{}) == True{} : Bool}: {==}
def code.ok.froot() -> {CodeOk(Ma.Float.root(), False{}) == True{} : Bool}: {==}
def code.ok.frest() -> {CodeOk(Ks.Fl.rest(), False{}) == True{} : Bool}: {==}
def code.ok.fgive() -> {CodeOk(Ma.Give(), False{}) == True{} : Bool}: {==}
def code.ok.given() -> {CodeOk(Ma.Given(), False{}) == True{} : Bool}: {==}
def code.ok.tail() -> {CodeOk(Ks.Turn.tail(), False{}) == True{} : Bool}: {==}

def code.ok.floats() -> {CodeOk(Ma.Floats(), False{}) == True{} : Bool}:
  %Equal.sym(Sh.Code, Ma.Floats(), Sh.Code.if{Ma.Until(1), Ks.Fl.add(), Ks.Fl.b2(), Ma.Give()}, Ks.floats.eq()) : {CodeOk(_, False{}) == True{} : Bool}
  %Equal.sym(Bool, CodeOk(Ks.Fl.add(), False{}), True{}, code.ok.fadd()) : {Bool.and(_, Bool.and(CodeOk(Ks.Fl.b2(), False{}), CodeOk(Ma.Give(), False{}))) == True{} : Bool}
  %Equal.sym(Bool, CodeOk(Ks.Fl.times(), False{}), True{}, code.ok.ftimes()) : {Bool.and(Bool.and(_, Bool.and(CodeOk(Ks.Fl.b3(), False{}), True{})), CodeOk(Ma.Give(), False{})) == True{} : Bool}
  %Equal.sym(Bool, CodeOk(Ma.Float.root(), False{}), True{}, code.ok.froot()) : {Bool.and(Bool.and(Bool.and(_, Bool.and(CodeOk(Ks.Fl.rest(), False{}), True{})), True{}), CodeOk(Ma.Give(), False{})) == True{} : Bool}
  %Equal.sym(Bool, CodeOk(Ks.Fl.rest(), False{}), True{}, code.ok.frest()) : {Bool.and(Bool.and(Bool.and(_, True{}), True{}), CodeOk(Ma.Give(), False{})) == True{} : Bool}
  code.ok.fgive()

def code.ok.tested() -> {CodeOk(Ma.Tested(Ks.Turn.tail()), False{}) == True{} : Bool}:
  %Equal.sym(Sh.Code, Ma.Tested(Ks.Turn.tail()), Sh.Code.if{Ks.Tested.e1(), Ks.Tested.b1(), Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()}, Ks.Turn.tail()}, Ks.tested.eq()) :
    {CodeOk(_, False{}) == True{} : Bool}
  %Equal.sym(Bool, CodeOk(Ma.Floats(), False{}), True{}, code.ok.floats()) : {Bool.and(Bool.and(_, CodeOk(Ma.Given(), False{})), CodeOk(Ks.Turn.tail(), False{})) == True{} : Bool}
  %Equal.sym(Bool, CodeOk(Ma.Given(), False{}), True{}, code.ok.given()) : {Bool.and(_, CodeOk(Ks.Turn.tail(), False{})) == True{} : Bool}
  code.ok.tail()

def code.ok.ops.all() -> {CodeOk(Ma.Ops.cases(Ma.Ops.all()), True{}) == True{} : Bool}:
  %Equal.sym(List<&2, Ma.Op>, Ma.Ops.all(), List.append(&2, Ma.Op, Ks.Ops1(), List.append(&2, Ma.Op, Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4()))), Ks.ops.split()) :
    {CodeOk(Ma.Ops.cases(_), True{}) == True{} : Bool}
  code.ok.cases.app(Ks.Ops1(), List.append(&2, Ma.Op, Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4())), code.ok.o1(),
    code.ok.cases.app(Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4()), code.ok.o2(),
      code.ok.cases.app(Ks.Ops3(), Ks.Ops4(), code.ok.o3(), code.ok.o4())))

def ops.cases.nonempty() -> {Bool.not(Nat.is_eq(Cases.len(Ma.Ops.cases(Ma.Ops.all())), 0n)) == True{} : Bool}:
  %Equal.sym(Nat, Cases.len(Ma.Ops.cases(Ma.Ops.all())), K.len(Ma.Op, Ma.Ops.all()), cases.len.ops(Ma.Ops.all())) : {Bool.not(Nat.is_eq(_, 0n)) == True{} : Bool}
  %Equal.sym(Nat, K.len(Ma.Op, Ma.Ops.all()), 71n, Rw.ops.all.len()) : {Bool.not(Nat.is_eq(_, 0n)) == True{} : Bool}
  {==}

def code.ok.b() -> {CodeOk(Ma.Turn(), False{}) == True{} : Bool}:
  %Equal.sym(Sh.Code, Ma.Turn(), Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), Ks.turn.split()) : {CodeOk(_, False{}) == True{} : Bool}
  code.ok.seq(Ks.Turn.head(), Ks.Turn.sw(), code.ok.turn.head(),
    (%Equal.sym(Bool, Bool.not(Nat.is_eq(Cases.len(Ma.Ops.cases(Ma.Ops.all())), 0n)), True{}, ops.cases.nonempty()) :
       {Bool.and(_, Bool.and(CodeOk(Ma.Ops.cases(Ma.Ops.all()), True{}), CodeOk(Ma.Tested(Ks.Turn.tail()), False{}))) == True{} : Bool};
     %Equal.sym(Bool, CodeOk(Ma.Ops.cases(Ma.Ops.all()), True{}), True{}, code.ok.ops.all()) :
       {Bool.and(_, CodeOk(Ma.Tested(Ks.Turn.tail()), False{})) == True{} : Bool};
     code.ok.tested()))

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
    (%N.u32.from(U32.to_nat(u)) : {U32.to_nat(_) == U32.to_nat(u) : Nat};
     %U321.back(u) : {U32.to_nat(U32.from_nat(U32.to_nat(u))) == U32.to_nat(_) : Nat}; {==}))

def u32.lt.to_nat(+u: U32, +k: Nat, +fk: {N.fits(32n, k) == True{} : Bool}, h: {U32.is_lt(u, U.U(k)) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(u), k) == True{} : Bool}:
  %U321.lt.nat(U32.to_nat(u), k, u32.fits(u), fk) : {_ == True{} : Bool}
  %Equal.sym(U32, U.U(U32.to_nat(u)), u, U321.back(u)) : {U32.is_lt(_, U.U(k)) == True{} : Bool}
  h

def u32.eq.refl(+u: U32) -> {U32.is_eq(u, u) == True{} : Bool}:
  %U321.back(u) : {U32.is_eq(_, _) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(U.U(U32.to_nat(u)), U.U(U32.to_nat(u))), Nat.is_eq(U32.to_nat(u), U32.to_nat(u)), u32.eq.nat(U32.to_nat(u), U32.to_nat(u), u32.fits(u), u32.fits(u))) :
    {_ == True{} : Bool}
  K.eq.refl(U32.to_nat(u))

def consts.of.below(ks: List<&2, U32>, +lo: Nat, +acc: Tr.Tree<Sx.Const>, +k: Nat,
  +hf: {N.fits(32n, Nat.add(lo, K.len(U32, ks))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +hlt: {Nat.is_lt(k, lo) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Const, Tt.Consts.of(ks, U.U(lo), acc), U.U(k)) == Tr.Tree.get(Sx.Const, acc, U.U(k)) : Maybe<&2, Sx.Const>}:
  match ks:
    case Nil{}:
      {==}
    case Con{U32{+w}, +more}:
      +flo = fits.a(lo, 1n+K.len(U32, more), hf)
      +hf2 : {N.fits(32n, Nat.add(1n+lo, K.len(U32, more))) == True{} : Bool} = (%K.add.succ(lo, K.len(U32, more)) : {N.fits(32n, _) == True{} : Bool}; hf)
      +acc1 = Tr.Tree.set(Sx.Const, acc, U.U(lo), Sx.Const{Tt.Ty.word(), Sx.Val.w32{w}})
      %Equal.sym(Maybe<&2, Sx.Const>, Tr.Tree.get(Sx.Const, Tt.Consts.of(more, U.U(1n+lo), acc1), U.U(k)), Tr.Tree.get(Sx.Const, acc1, U.U(k)),
        consts.of.below(more, 1n+lo, acc1, k, hf2, fk, K.lt.succ(k, lo, hlt))) : {_ == Tr.Tree.get(Sx.Const, acc, U.U(k)) : Maybe<&2, Sx.Const>}
      T.other(Sx.Const, U.U(k), U.U(lo), Sx.Const{Tt.Ty.word(), Sx.Val.w32{w}}, acc, u32.ne.of.lt(k, lo, fk, flo, hlt))

def list.tail(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Con{_, rest}: rest
    case Nil{}: Nil{}

def KS.tail() -> List<&2, U32>: list.tail(Ks.KS())
def ks.tail.len() -> {K.len(U32, KS.tail()) == 73n : Nat}: {==}

def known0.num18(+f0: Sx.Fun) -> {Va.Known.number(Known0(f0), 18) == Some{0} : Maybe<&2, U32>}:
  +acc1 = Tr.Tree.set(Sx.Const, Tr.Tree.none{}, 18, Sx.Const{Tt.Ty.word(), Sx.Val.w32{Sd.Word.from_nat(32n, 0n)}})
  +fc : {N.fits(32n, Nat.add(19n, K.len(U32, KS.tail()))) == True{} : Bool} =
    (%Equal.sym(Nat, K.len(U32, KS.tail()), 73n, ks.tail.len()) : {N.fits(32n, Nat.add(19n, _)) == True{} : Bool}; {==})
  %Equal.sym(Maybe<&2, Sx.Const>, Tr.Tree.get(Sx.Const, Tt.Consts.of(KS.tail(), 19, acc1), 18), Tr.Tree.get(Sx.Const, acc1, 18),
    consts.of.below(KS.tail(), 19n, acc1, 18n, fc, {==}, {==})) :
    {Maybe.bind(&2, Sx.Const, U32, _, c => De.Const.number(c)) == Some{0} : Maybe<&2, U32>}
  {==}

def consts.types.get.go(d: Nat, k: Word(d), t: Tr.Tree<Sx.Const>) ->
  {Tr.Tree.get.go(Sx.Ty, d, k, Va.Consts.types(t)) == Maybe.map(&2, Sx.Const, Sx.Ty, c => Va.Const.type(c), Tr.Tree.get.go(Sx.Const, d, k, t)) : Maybe<&2, Sx.Ty>}:
  match d k t:
    case 0n WNil{} Tr.Tree.none{}: {==}
    case 0n WNil{} Tr.Tree.leaf{_}: {==}
    case 0n WNil{} Tr.Tree.node{_, _}: {==}
    case 1n+_ WCon{False{}, _} Tr.Tree.none{}: {==}
    case 1n+_ WCon{True{}, _} Tr.Tree.none{}: {==}
    case 1n+_ WCon{False{}, _} Tr.Tree.leaf{_}: {==}
    case 1n+_ WCon{True{}, _} Tr.Tree.leaf{_}: {==}
    case 1n+p WCon{False{}, r} Tr.Tree.node{a, _}: consts.types.get.go(p, r, a)
    case 1n+p WCon{True{}, r} Tr.Tree.node{_, b}: consts.types.get.go(p, r, b)

def consts.types.get(k: U32, t: Tr.Tree<Sx.Const>) ->
  {Tr.Tree.get(Sx.Ty, Va.Consts.types(t), k) == Maybe.map(&2, Sx.Const, Sx.Ty, c => Va.Const.type(c), Tr.Tree.get(Sx.Const, t, k)) : Maybe<&2, Sx.Ty>}:
  match k:
    case U32{w}: consts.types.get.go(32n, w, t)

def AllTy(vs: Tr.Tree<Sx.Ty>, ty: Sx.Ty, lo: Nat, len: Nat) -> Data:
  match len:
    case 0n: Unit
    case 1n+p: K.P2({Tr.Tree.get(Sx.Ty, vs, U.U(lo)) == Some{ty} : Maybe<&2, Sx.Ty>}, AllTy(vs, ty, 1n+lo, p))

def nat.le.branch(-G: Type, a: Nat, b: Nat, hle: {Nat.is_le(a, b) == True{} : Bool},
  keq: {a == b : Nat} -> G, klt: {Nat.is_le(1n+a, b) == True{} : Bool} -> G) -> G:
  match a b hle:
    case 0n 0n _: keq({==})
    case 0n 1n+q _: klt(nat.le.zero(q))
    case 1n+_ 0n h: K.ff(G, h)
    case 1n++p 1n++q h1: nat.le.branch(G, p, q, h1, e => keq(Equal.cong(Nat, Nat, z => 1n+z, p, q, e)), h => klt(h))

def all.ty.get(len: Nat, +vs: Tr.Tree<Sx.Ty>, +ty: Sx.Ty, +lo: Nat, +k: Nat,
  +hlo: {Nat.is_le(lo, k) == True{} : Bool}, +hlt: {Nat.is_lt(k, Nat.add(lo, len)) == True{} : Bool}, all: AllTy(vs, ty, lo, len)) ->
  {Tr.Tree.get(Sx.Ty, vs, U.U(k)) == Some{ty} : Maybe<&2, Sx.Ty>}:
  match len hlt all:
    case 0n h0 _:
      K.ff({Tr.Tree.get(Sx.Ty, vs, U.U(k)) == Some{ty} : Maybe<&2, Sx.Ty>},
        (%U321.lt.no(k, lo, hlo) : {_ == True{} : Bool}; %K.add.zero(lo) : {Nat.is_lt(k, _) == True{} : Bool}; h0))
    case 1n++p +h1 Tuple{hhead, htail}:
      nat.le.branch({Tr.Tree.get(Sx.Ty, vs, U.U(k)) == Some{ty} : Maybe<&2, Sx.Ty>}, lo, k, hlo,
        et => (%et : {Tr.Tree.get(Sx.Ty, vs, U.U(_)) == Some{ty} : Maybe<&2, Sx.Ty>}; hhead),
        hgt => all.ty.get(p, vs, ty, 1n+lo, k, hgt, (%K.add.succ(lo, p) : {Nat.is_lt(k, _) == True{} : Bool}; h1), htail))

def all.ty.set(above: Bool, len: Nat, +vs: Tr.Tree<Sx.Ty>, +ty: Sx.Ty, +lo: Nat, +key: Nat, +val: Sx.Ty,
  +f_end: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}, +f_key: {N.fits(32n, key) == True{} : Bool},
  +hout: {Out(above, lo, Nat.add(lo, len), key) == True{} : Bool}, all: AllTy(vs, ty, lo, len)) ->
  AllTy(Tr.Tree.set(Sx.Ty, vs, U.U(key), val), ty, lo, len):
  match above len hout all:
    case _ 0n _ _:
      Unit{}
    case True{} 1n++p +hle Tuple{hhead, htail}:
      +flo = fits.a(lo, 1n+p, f_end)
      +h1 : {Nat.is_le(1n+lo, key) == True{} : Bool} = K.le.trans(1n+lo, Nat.add(lo, 1n+p), key,
        (%Equal.sym(Nat, Nat.add(lo, 1n+p), 1n+Nat.add(lo, p), K.add.succ(lo, p)) : {Nat.is_le(1n+lo, _) == True{} : Bool}; K.le.add(lo, p)), hle)
      +f2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; f_end)
      +hle2 : {Nat.is_le(Nat.add(1n+lo, p), key) == True{} : Bool} = (%K.add.succ(lo, p) : {Nat.is_le(_, key) == True{} : Bool}; hle)
      ((%Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, vs, U.U(key), val), U.U(lo)), Tr.Tree.get(Sx.Ty, vs, U.U(lo)),
          T.other(Sx.Ty, U.U(lo), U.U(key), val, vs, u32.ne.of.lt(lo, key, flo, f_key, K.le.lt(lo, key, h1)))) : {_ == Some{ty} : Maybe<&2, Sx.Ty>}; hhead),
       all.ty.set(True{}, p, vs, ty, 1n+lo, key, val, f2, f_key, hle2, htail))
    case False{} 1n++p +hlt Tuple{hhead, htail}:
      +flo = fits.a(lo, 1n+p, f_end)
      +f2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; f_end)
      ((%Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, vs, U.U(key), val), U.U(lo)), Tr.Tree.get(Sx.Ty, vs, U.U(lo)),
          T.other(Sx.Ty, U.U(lo), U.U(key), val, vs, u32.ne.of.gt(lo, key, flo, f_key, hlt))) : {_ == Some{ty} : Maybe<&2, Sx.Ty>}; hhead),
       all.ty.set(False{}, p, vs, ty, 1n+lo, key, val, f2, f_key, K.lt.succ(key, lo, hlt), htail))

def all.ty.consts.of(ks: List<&2, U32>, +lo: Nat, +acc: Tr.Tree<Sx.Const>,
  +f_end: {N.fits(32n, Nat.add(lo, K.len(U32, ks))) == True{} : Bool}) ->
  AllTy(Va.Consts.types(Tt.Consts.of(ks, U.U(lo), acc)), Tt.Ty.word(), lo, K.len(U32, ks)):
  match ks:
    case Nil{}:
      Unit{}
    case Con{U32{+w}, +more}:
      +flo = fits.a(lo, 1n+K.len(U32, more), f_end)
      +f2 : {N.fits(32n, Nat.add(1n+lo, K.len(U32, more))) == True{} : Bool} = (%K.add.succ(lo, K.len(U32, more)) : {N.fits(32n, _) == True{} : Bool}; f_end)
      +acc1 = Tr.Tree.set(Sx.Const, acc, U.U(lo), Sx.Const{Tt.Ty.word(), Sx.Val.w32{w}})
      +h0 : {Tr.Tree.get(Sx.Ty, Va.Consts.types(Tt.Consts.of(more, U.U(1n+lo), acc1)), U.U(lo)) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>} =
        (%Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, Va.Consts.types(Tt.Consts.of(more, U.U(1n+lo), acc1)), U.U(lo)),
           Maybe.map(&2, Sx.Const, Sx.Ty, c => Va.Const.type(c), Tr.Tree.get(Sx.Const, Tt.Consts.of(more, U.U(1n+lo), acc1), U.U(lo))),
           consts.types.get(U.U(lo), Tt.Consts.of(more, U.U(1n+lo), acc1))) : {_ == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>};
         %Equal.sym(Maybe<&2, Sx.Const>, Tr.Tree.get(Sx.Const, Tt.Consts.of(more, U.U(1n+lo), acc1), U.U(lo)), Tr.Tree.get(Sx.Const, acc1, U.U(lo)),
           consts.of.below(more, 1n+lo, acc1, lo, f2, flo, Rw.nat.lt.succ(lo))) :
           {Maybe.map(&2, Sx.Const, Sx.Ty, c => Va.Const.type(c), _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>};
         %Equal.sym(Maybe<&2, Sx.Const>, Tr.Tree.get(Sx.Const, acc1, U.U(lo)), Some{Sx.Const{Tt.Ty.word(), Sx.Val.w32{w}}},
           T.set(Sx.Const, U.U(lo), Sx.Const{Tt.Ty.word(), Sx.Val.w32{w}}, acc)) :
           {Maybe.map(&2, Sx.Const, Sx.Ty, c => Va.Const.type(c), _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}; {==})
      (h0, all.ty.consts.of(more, 1n+lo, acc1, f2))

def VsTree.vars(m: Nat, +lo: Nat, vs: Tr.Tree<Sx.Ty>) -> Tr.Tree<Sx.Ty>:
  match m:
    case 0n: vs
    case 1n+p: VsTree.vars(p, 1n+lo, Tr.Tree.set(Sx.Ty, vs, U.U(lo), Tt.Ty.to_var()))

def vs.vars.below(m: Nat, +lo: Nat, +vs: Tr.Tree<Sx.Ty>, +k: Nat,
  +f_end: {N.fits(32n, Nat.add(lo, m)) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool}, +hlt: {Nat.is_lt(k, lo) == True{} : Bool}) ->
  {Tr.Tree.get(Sx.Ty, VsTree.vars(m, lo, vs), U.U(k)) == Tr.Tree.get(Sx.Ty, vs, U.U(k)) : Maybe<&2, Sx.Ty>}:
  match m:
    case 0n:
      {==}
    case 1n++p:
      +flo = fits.a(lo, 1n+p, f_end)
      +f2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; f_end)
      +vs1 = Tr.Tree.set(Sx.Ty, vs, U.U(lo), Tt.Ty.to_var())
      %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, VsTree.vars(p, 1n+lo, vs1), U.U(k)), Tr.Tree.get(Sx.Ty, vs1, U.U(k)),
        vs.vars.below(p, 1n+lo, vs1, k, f2, fk, K.lt.succ(k, lo, hlt))) : {_ == Tr.Tree.get(Sx.Ty, vs, U.U(k)) : Maybe<&2, Sx.Ty>}
      T.other(Sx.Ty, U.U(k), U.U(lo), Tt.Ty.to_var(), vs, u32.ne.of.lt(k, lo, fk, flo, hlt))

def all.ty.vars.init(m: Nat, +lo: Nat, +vs: Tr.Tree<Sx.Ty>, +f_end: {N.fits(32n, Nat.add(lo, m)) == True{} : Bool}) ->
  AllTy(VsTree.vars(m, lo, vs), Tt.Ty.to_var(), lo, m):
  match m:
    case 0n:
      Unit{}
    case 1n++p:
      +flo = fits.a(lo, 1n+p, f_end)
      +f2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; f_end)
      +vs1 = Tr.Tree.set(Sx.Ty, vs, U.U(lo), Tt.Ty.to_var())
      ((%Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, VsTree.vars(p, 1n+lo, vs1), U.U(lo)), Tr.Tree.get(Sx.Ty, vs1, U.U(lo)),
          vs.vars.below(p, 1n+lo, vs1, lo, f2, flo, Rw.nat.lt.succ(lo))) : {_ == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>};
        T.set(Sx.Ty, U.U(lo), Tt.Ty.to_var(), vs)),
       all.ty.vars.init(p, 1n+lo, vs1, f2))

def all.ty.after.vars(len: Nat, +m: Nat, +v_lo: Nat, +vs: Tr.Tree<Sx.Ty>, +ty: Sx.Ty, +lo: Nat,
  +f_end: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}, +f_v: {N.fits(32n, Nat.add(v_lo, m)) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(lo, len), v_lo) == True{} : Bool}, all: AllTy(vs, ty, lo, len)) ->
  AllTy(VsTree.vars(m, v_lo, vs), ty, lo, len):
  match len all:
    case 0n _:
      Unit{}
    case 1n++p Tuple{hhead, htail}:
      +flo = fits.a(lo, 1n+p, f_end)
      +h1 : {Nat.is_le(1n+lo, v_lo) == True{} : Bool} = K.le.trans(1n+lo, Nat.add(lo, 1n+p), v_lo,
        (%Equal.sym(Nat, Nat.add(lo, 1n+p), 1n+Nat.add(lo, p), K.add.succ(lo, p)) : {Nat.is_le(1n+lo, _) == True{} : Bool}; K.le.add(lo, p)), hle)
      +f2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; f_end)
      +hle2 : {Nat.is_le(Nat.add(1n+lo, p), v_lo) == True{} : Bool} = (%K.add.succ(lo, p) : {Nat.is_le(_, v_lo) == True{} : Bool}; hle)
      ((%Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, VsTree.vars(m, v_lo, vs), U.U(lo)), Tr.Tree.get(Sx.Ty, vs, U.U(lo)),
          vs.vars.below(m, v_lo, vs, lo, f_v, flo, K.le.lt(lo, v_lo, h1))) : {_ == Some{ty} : Maybe<&2, Sx.Ty>}; hhead),
       all.ty.after.vars(p, m, v_lo, vs, ty, 1n+lo, f2, f_v, hle2, htail))

def BaseVs(vs: Tr.Tree<Sx.Ty>) -> Data:
  K.P2({Tr.Tree.get(Sx.Ty, vs, 12) == Some{Ty.to_three()} : Maybe<&2, Sx.Ty>},
  K.P2({Tr.Tree.get(Sx.Ty, vs, 14) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>},
  K.P2({Tr.Tree.get(Sx.Ty, vs, 15) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>},
  K.P2({Tr.Tree.get(Sx.Ty, vs, 16) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>},
  K.P2({Tr.Tree.get(Sx.Ty, vs, 17) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>},
  K.P2(AllTy(vs, Tt.Ty.word(), 18n, 74n),
       AllTy(vs, Tt.Ty.to_var(), 92n, 28n)))))))

def vs.get.set(+vs: Tr.Tree<Sx.Ty>, +k: U32, +p: U32, +v: Sx.Ty, +ty: Sx.Ty,
  hne: {U32.is_eq(k, p) == False{} : Bool}, h: {Tr.Tree.get(Sx.Ty, vs, k) == Some{ty} : Maybe<&2, Sx.Ty>}) ->
  {Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, vs, p, v), k) == Some{ty} : Maybe<&2, Sx.Ty>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, vs, p, v), k), Tr.Tree.get(Sx.Ty, vs, k), T.other(Sx.Ty, k, p, v, vs, hne)) :
    {_ == Some{ty} : Maybe<&2, Sx.Ty>}
  h

def vs.get.vars(+vg: Tr.Tree<Sx.Ty>, +k: Nat, +ty: Sx.Ty, +fk: {N.fits(32n, k) == True{} : Bool},
  +hlt: {Nat.is_lt(k, 92n) == True{} : Bool}, h: {Tr.Tree.get(Sx.Ty, vg, U.U(k)) == Some{ty} : Maybe<&2, Sx.Ty>}) ->
  {Tr.Tree.get(Sx.Ty, VsTree.vars(28n, 92n, vg), U.U(k)) == Some{ty} : Maybe<&2, Sx.Ty>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, VsTree.vars(28n, 92n, vg), U.U(k)), Tr.Tree.get(Sx.Ty, vg, U.U(k)),
    vs.vars.below(28n, 92n, vg, k, {==}, fk, hlt)) : {_ == Some{ty} : Maybe<&2, Sx.Ty>}
  h

def base.vs.init() ->
  BaseVs(VsTree.vars(28n, 92n, Va.Globals.types(Tt.Globals(), Va.Consts.types(Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))))):
  +vc = Va.Consts.types(Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))
  +vg1 = Tr.Tree.set(Sx.Ty, vc, 17, Ty.to_buf())
  +vg2 = Tr.Tree.set(Sx.Ty, vg1, 16, Ty.to_buf())
  +vg3 = Tr.Tree.set(Sx.Ty, vg2, 15, Ty.to_buf())
  +vg4 = Tr.Tree.set(Sx.Ty, vg3, 14, Ty.to_buf())
  +vg = Tr.Tree.set(Sx.Ty, vg4, 12, Ty.to_three())
  +fc74 : {N.fits(32n, Nat.add(18n, K.len(U32, Ks.KS()))) == True{} : Bool} = (%Equal.sym(Nat, K.len(U32, Ks.KS()), 74n, ks.len74()) : {N.fits(32n, Nat.add(18n, _)) == True{} : Bool}; {==})
  +ak0 : AllTy(vc, Tt.Ty.word(), 18n, 74n) = (%ks.len74() : AllTy(vc, Tt.Ty.word(), 18n, _); all.ty.consts.of(Ks.KS(), 18n, Tr.Tree.none{}, fc74))
  +ak_g = all.ty.set(False{}, 74n, vg4, Tt.Ty.word(), 18n, 12n, Ty.to_three(), {==}, {==}, {==},
    all.ty.set(False{}, 74n, vg3, Tt.Ty.word(), 18n, 14n, Ty.to_buf(), {==}, {==}, {==},
      all.ty.set(False{}, 74n, vg2, Tt.Ty.word(), 18n, 15n, Ty.to_buf(), {==}, {==}, {==},
        all.ty.set(False{}, 74n, vg1, Tt.Ty.word(), 18n, 16n, Ty.to_buf(), {==}, {==}, {==},
          all.ty.set(False{}, 74n, vc, Tt.Ty.word(), 18n, 17n, Ty.to_buf(), {==}, {==}, {==}, ak0)))))
  (vs.get.vars(vg, 12n, Ty.to_three(), {==}, {==}, T.set(Sx.Ty, 12, Ty.to_three(), vg4)),
  (vs.get.vars(vg, 14n, Ty.to_buf(), {==}, {==}, vs.get.set(vg4, 14, 12, Ty.to_three(), Ty.to_buf(), {==}, T.set(Sx.Ty, 14, Ty.to_buf(), vg3))),
  (vs.get.vars(vg, 15n, Ty.to_buf(), {==}, {==}, vs.get.set(vg4, 15, 12, Ty.to_three(), Ty.to_buf(), {==}, vs.get.set(vg3, 15, 14, Ty.to_buf(), Ty.to_buf(), {==}, T.set(Sx.Ty, 15, Ty.to_buf(), vg2)))),
  (vs.get.vars(vg, 16n, Ty.to_buf(), {==}, {==}, vs.get.set(vg4, 16, 12, Ty.to_three(), Ty.to_buf(), {==}, vs.get.set(vg3, 16, 14, Ty.to_buf(), Ty.to_buf(), {==}, vs.get.set(vg2, 16, 15, Ty.to_buf(), Ty.to_buf(), {==}, T.set(Sx.Ty, 16, Ty.to_buf(), vg1))))),
  (vs.get.vars(vg, 17n, Ty.to_buf(), {==}, {==}, vs.get.set(vg4, 17, 12, Ty.to_three(), Ty.to_buf(), {==}, vs.get.set(vg3, 17, 14, Ty.to_buf(), Ty.to_buf(), {==}, vs.get.set(vg2, 17, 15, Ty.to_buf(), Ty.to_buf(), {==}, vs.get.set(vg1, 17, 16, Ty.to_buf(), Ty.to_buf(), {==}, T.set(Sx.Ty, 17, Ty.to_buf(), vc)))))),
  (all.ty.after.vars(74n, 28n, 92n, vg, Tt.Ty.word(), 18n, {==}, {==}, {==}, ak_g),
   all.ty.vars.init(28n, 92n, vg, {==})))))))

def base.vs.set(+vs: Tr.Tree<Sx.Ty>, +key: Nat, +val: Sx.Ty, +fkey: {N.fits(32n, key) == True{} : Bool},
  +h120: {Nat.is_le(120n, key) == True{} : Bool}, bv: BaseVs(vs)) -> BaseVs(Tr.Tree.set(Sx.Ty, vs, U.U(key), val)):
  match bv:
    case Tuple{g12, Tuple{g14, Tuple{g15, Tuple{g16, Tuple{g17, Tuple{ak, av}}}}}}:
      (vs.get.set(vs, 12, U.U(key), val, Ty.to_three(), u32.ne.of.lt(12n, key, {==}, fkey, K.lt.le.lt(12n, 120n, key, {==}, h120)), g12),
      (vs.get.set(vs, 14, U.U(key), val, Ty.to_buf(), u32.ne.of.lt(14n, key, {==}, fkey, K.lt.le.lt(14n, 120n, key, {==}, h120)), g14),
      (vs.get.set(vs, 15, U.U(key), val, Ty.to_buf(), u32.ne.of.lt(15n, key, {==}, fkey, K.lt.le.lt(15n, 120n, key, {==}, h120)), g15),
      (vs.get.set(vs, 16, U.U(key), val, Ty.to_buf(), u32.ne.of.lt(16n, key, {==}, fkey, K.lt.le.lt(16n, 120n, key, {==}, h120)), g16),
      (vs.get.set(vs, 17, U.U(key), val, Ty.to_buf(), u32.ne.of.lt(17n, key, {==}, fkey, K.lt.le.lt(17n, 120n, key, {==}, h120)), g17),
      (all.ty.set(True{}, 74n, vs, Tt.Ty.word(), 18n, key, val, {==}, fkey, K.le.trans(92n, 120n, key, {==}, h120), ak),
       all.ty.set(True{}, 28n, vs, Tt.Ty.to_var(), 92n, key, val, {==}, fkey, h120, av)))))))

def base.vs.lane(+vs: Tr.Tree<Sx.Ty>, bv: BaseVs(vs)) -> {Tr.Tree.get(Sx.Ty, vs, 12) == Some{Ty.to_three()} : Maybe<&2, Sx.Ty>}:
  match bv:
    case Tuple{g12, _}: g12

def base.vs.buf.nat(k: Nat, +vs: Tr.Tree<Sx.Ty>, h: {Nat.is_lt(k, 4n) == True{} : Bool}, bv: BaseVs(vs)) ->
  {Tr.Tree.get(Sx.Ty, vs, U.U(Nat.add(14n, k))) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>}:
  match k h bv:
    case 0n _ Tuple{_, Tuple{g14, _}}: g14
    case 1n _ Tuple{_, Tuple{_, Tuple{g15, _}}}: g15
    case 2n _ Tuple{_, Tuple{_, Tuple{_, Tuple{g16, _}}}}: g16
    case 3n _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{g17, _}}}}}: g17
    case 4n++p hf _:
      K.ff({Tr.Tree.get(Sx.Ty, vs, U.U(Nat.add(14n, 4n+p))) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>},
        (%U321.lt.no(4n+p, 4n, nat.le.zero(p)) : {_ == True{} : Bool}; hf))

def base.vs.buf(+vs: Tr.Tree<Sx.Ty>, +b: U32, +hb: {U32.is_lt(b, 4) == True{} : Bool}, bv: BaseVs(vs)) ->
  {Tr.Tree.get(Sx.Ty, vs, U32.add(14, b)) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>}:
  %U321.back(b) : {Tr.Tree.get(Sx.Ty, vs, U32.add(14, _)) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>}
  %Equal.sym(U32, U32.add(14, U.U(U32.to_nat(b))), U.U(Nat.add(14n, U32.to_nat(b))), U.add(14n, U32.to_nat(b))) :
    {Tr.Tree.get(Sx.Ty, vs, _) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>}
  base.vs.buf.nat(U32.to_nat(b), vs, u32.lt.to_nat(b, 4n, {==}, hb), bv)

def base.vs.var(+vs: Tr.Tree<Sx.Ty>, +i: U32, +hi: {U32.is_lt(i, 28) == True{} : Bool}, bv: BaseVs(vs)) ->
  {Tr.Tree.get(Sx.Ty, vs, Sh.Ids.var(Ks.Ids0(), i)) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>}:
  match bv:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, av}}}}}}:
      %U321.back(i) : {Tr.Tree.get(Sx.Ty, vs, U32.add(92, _)) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>}
      %Equal.sym(U32, U32.add(92, U.U(U32.to_nat(i))), U.U(Nat.add(92n, U32.to_nat(i))), U.add(92n, U32.to_nat(i))) :
        {Tr.Tree.get(Sx.Ty, vs, _) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>}
      all.ty.get(28n, vs, Tt.Ty.to_var(), 92n, Nat.add(92n, U32.to_nat(i)), K.le.add(92n, U32.to_nat(i)), nat.lt.mono.r(92n, U32.to_nat(i), 28n, u32.lt.to_nat(i, 28n, {==}, hi)), av)

def ConstPos(ks: List<&2, U32>, +x: U32, +lo: Nat) -> Nat:
  match ks:
    case Nil{}: lo
    case Con{k, rest}: Bool.pick(Nat, U32.is_eq(k, x), lo, ConstPos(rest, x, 1n+lo))

def ks.id.pos.pick(b: Bool, +lo: Nat, +u1: U32, +k2: Nat, h: {u1 == U.U(k2) : U32}) ->
  {Bool.pick(U32, b, U.U(lo), u1) == U.U(Bool.pick(Nat, b, lo, k2)) : U32}:
  match b:
    case True{}: {==}
    case False{}: h

def ks.id.pos(ks: List<&2, U32>, +x: U32, +lo: Nat) -> {Sh.Ks.id(ks, x, U.U(lo)) == U.U(ConstPos(ks, x, lo)) : U32}:
  match ks:
    case Nil{}: {==}
    case Con{+k, +rest}: ks.id.pos.pick(U32.is_eq(k, x), lo, Sh.Ks.id(rest, x, U.U(1n+lo)), ConstPos(rest, x, 1n+lo), ks.id.pos(rest, x, 1n+lo))

def ks.pos.ge.pick(b: Bool, +lo: Nat, +k2: Nat, h: {Nat.is_le(1n+lo, k2) == True{} : Bool}) ->
  {Nat.is_le(lo, Bool.pick(Nat, b, lo, k2)) == True{} : Bool}:
  match b:
    case True{}: K.le.refl(lo)
    case False{}: K.le.trans(lo, 1n+lo, k2, le.s(lo), h)

def ks.pos.ge(ks: List<&2, U32>, +x: U32, +lo: Nat) -> {Nat.is_le(lo, ConstPos(ks, x, lo)) == True{} : Bool}:
  match ks:
    case Nil{}: K.le.refl(lo)
    case Con{+k, +rest}: ks.pos.ge.pick(U32.is_eq(k, x), lo, ConstPos(rest, x, 1n+lo), ks.pos.ge(rest, x, 1n+lo))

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
    case Nil{} h0: K.ff({Nat.is_lt(lo, Nat.add(lo, 0n)) == True{} : Bool}, h0)
    case Con{+k, +rest} +h1: ks.pos.lt.pick(U32.is_eq(k, x), lo, K.len(U32, rest), ConstPos(rest, x, 1n+lo), Va.Numbers.has(rest, x), h1, hr => ks.pos.lt(rest, x, 1n+lo, hr))

def base.vs.const(+vs: Tr.Tree<Sx.Ty>, +x: U32, +hhas: {Va.Numbers.has(Ks.KS(), x) == True{} : Bool}, bv: BaseVs(vs)) ->
  {Tr.Tree.get(Sx.Ty, vs, Sh.Ids.const(Ks.Ids0(), x)) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}:
  match bv:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{ak, _}}}}}}:
      +k = ConstPos(Ks.KS(), x, 18n)
      +hlt : {Nat.is_lt(k, 92n) == True{} : Bool} = (%ks.len74() : {Nat.is_lt(k, Nat.add(18n, _)) == True{} : Bool}; ks.pos.lt(Ks.KS(), x, 18n, hhas))
      %Equal.sym(U32, Sh.Ks.id(Ks.KS(), x, 18), U.U(k), ks.id.pos(Ks.KS(), x, 18n)) : {Tr.Tree.get(Sx.Ty, vs, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}
      all.ty.get(74n, vs, Tt.Ty.word(), 18n, k, ks.pos.ge(Ks.KS(), x, 18n), hlt, ak)

def base.vs.zero(+vs: Tr.Tree<Sx.Ty>, bv: BaseVs(vs)) -> {Tr.Tree.get(Sx.Ty, vs, 18) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}:
  match bv:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{h18, _}, _}}}}}}: h18

def base.vs.one(+vs: Tr.Tree<Sx.Ty>, bv: BaseVs(vs)) -> {Tr.Tree.get(Sx.Ty, vs, 19) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}:
  match bv:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{h19, _}}, _}}}}}}: h19

# Part 4C: Deterministic VsTree.exp and Block.types
# -------------------------------------------------

def VsTree.bin(is_test: Bool, +n: Nat, vs: Tr.Tree<Sx.Ty>) -> Tr.Tree<Sx.Ty>:
  match is_test:
    case True{}: Tr.Tree.set(Sx.Ty, Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.bool()), U.U(1n+n), Tt.Ty.word())
    case False{}: Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.word())

def VsTree.exp(e: Sh.Exp, +n: Nat, vs: Tr.Tree<Sx.Ty>) -> Tr.Tree<Sx.Ty>:
  match e:
    case Sh.Exp.k{_}: vs
    case Sh.Exp.var{_}: Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.word())
    case Sh.Exp.at{_, +i}:
      +j = Nat.add(n, Exp.size(i))
      Tr.Tree.set(Sx.Ty, Tr.Tree.set(Sx.Ty, VsTree.exp(i, n, vs), U.U(j), Tt.Ty.to_word()), U.U(1n+j), Tt.Ty.word())
    case Sh.Exp.op{+o, +x, +y}:
      +j = Nat.add(n, Exp.size(x))
      VsTree.bin(Sh.Bin.is_test(o), Nat.add(j, Exp.size(y)), VsTree.exp(y, j, VsTree.exp(x, n, vs)))
    case Sh.Exp.ones{+x}:
      Tr.Tree.set(Sx.Ty, VsTree.exp(x, n, vs), U.U(Nat.add(n, Exp.size(x))), Tt.Ty.word())
    case Sh.Exp.pick{+c, +x, +y}:
      +t = Nat.add(n, Exp.size(c))
      +j = Nat.add(1n+t, Exp.size(x))
      +vc = Tr.Tree.set(Sx.Ty, VsTree.exp(c, n, vs), U.U(t), Tt.Ty.bool())
      Tr.Tree.set(Sx.Ty, VsTree.exp(y, j, VsTree.exp(x, 1n+t, vc)), U.U(Nat.add(j, Exp.size(y))), Tt.Ty.word())
    case Sh.Exp.lane{}:
      Tr.Tree.set(Sx.Ty, Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.three()), U.U(1n+n), Tt.Ty.word())

def Exp.id_nat(e: Sh.Exp, +n: Nat) -> Nat:
  match e:
    case Sh.Exp.k{x}: ConstPos(Ks.KS(), x, 18n)
    case Sh.Exp.var{_}: n
    case Sh.Exp.at{_, i}: 1n+Nat.add(n, Exp.size(i))
    case Sh.Exp.op{o, +x, +y}: Bool.pick(Nat, Sh.Bin.is_test(o), 1n+Nat.add(Nat.add(n, Exp.size(x)), Exp.size(y)), Nat.add(Nat.add(n, Exp.size(x)), Exp.size(y)))
    case Sh.Exp.ones{x}: Nat.add(n, Exp.size(x))
    case Sh.Exp.pick{+c, +x, y}: Nat.add(Nat.add(1n+Nat.add(n, Exp.size(c)), Exp.size(x)), Exp.size(y))
    case Sh.Exp.lane{}: 1n+n

def bin.id.nat(is_test: Bool, +u: Nat) -> {Tt.Bin.id(is_test, U.U(u)) == U.U(Bool.pick(Nat, is_test, 1n+u, u)) : U32}:
  match is_test:
    case True{}: {==}
    case False{}: {==}

def exp.id.nat(e: Sh.Exp, +n: Nat) -> {Tt.Exp.id(e, Ks.Ids0(), U.U(n)) == U.U(Exp.id_nat(e, n)) : U32}:
  match e:
    case Sh.Exp.k{x}: ks.id.pos(Ks.KS(), x, 18n)
    case Sh.Exp.var{_}: {==}
    case Sh.Exp.at{_, i}: Equal.cong(U32, U32, z => U32.inc(z), Tt.Exp.next(i, U.U(n)), U.U(Nat.add(n, Exp.size(i))), exp.next.size(i, n))
    case Sh.Exp.op{+o, +x, +y}:
      +j = Nat.add(n, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      %Equal.sym(U32, Tt.Exp.next(x, U.U(n)), U.U(j), exp.next.size(x, n)) : {Tt.Bin.id(Sh.Bin.is_test(o), Tt.Exp.next(y, _)) == U.U(Bool.pick(Nat, Sh.Bin.is_test(o), 1n+u, u)) : U32}
      %Equal.sym(U32, Tt.Exp.next(y, U.U(j)), U.U(u), exp.next.size(y, j)) : {Tt.Bin.id(Sh.Bin.is_test(o), _) == U.U(Bool.pick(Nat, Sh.Bin.is_test(o), 1n+u, u)) : U32}
      bin.id.nat(Sh.Bin.is_test(o), u)
    case Sh.Exp.ones{x}: exp.next.size(x, n)
    case Sh.Exp.pick{+c, +x, +y}:
      +t = Nat.add(n, Exp.size(c))
      +j = Nat.add(1n+t, Exp.size(x))
      %Equal.sym(U32, Tt.Exp.next(c, U.U(n)), U.U(t), exp.next.size(c, n)) : {Tt.Exp.next(y, Tt.Exp.next(x, U32.inc(_))) == U.U(Nat.add(j, Exp.size(y))) : U32}
      %Equal.sym(U32, Tt.Exp.next(x, U.U(1n+t)), U.U(j), exp.next.size(x, 1n+t)) : {Tt.Exp.next(y, _) == U.U(Nat.add(j, Exp.size(y))) : U32}
      exp.next.size(y, j)
    case Sh.Exp.lane{}: {==}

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
      %Equal.sym(Nat, Nat.add(n, 2n+Exp.size(i)), 2n+Nat.add(n, Exp.size(i)), add.k(2n, n, Exp.size(i))) :
        {Nat.is_lt(1n+Nat.add(n, Exp.size(i)), _) == True{} : Bool}
      Rw.nat.lt.succ(1n+Nat.add(n, Exp.size(i)))
    case Sh.Exp.op{+o, +x, +y} _:
      +u = Nat.add(Nat.add(n, Exp.size(x)), Exp.size(y))
      %Equal.sym(Nat, Nat.add(n, Nat.add(Exp.size(x), Nat.add(Exp.size(y), Bin.size(Sh.Bin.is_test(o))))), Nat.add(u, Bin.size(Sh.Bin.is_test(o))),
        eq.op(n, Exp.size(x), Exp.size(y), Bin.size(Sh.Bin.is_test(o)))) : {Nat.is_lt(Bool.pick(Nat, Sh.Bin.is_test(o), 1n+u, u), _) == True{} : Bool}
      bin.id.lt(Sh.Bin.is_test(o), u)
    case Sh.Exp.ones{+x} _:
      %Equal.sym(Nat, Nat.add(n, 1n+Exp.size(x)), 1n+Nat.add(n, Exp.size(x)), K.add.succ(n, Exp.size(x))) : {Nat.is_lt(Nat.add(n, Exp.size(x)), _) == True{} : Bool}
      Rw.nat.lt.succ(Nat.add(n, Exp.size(x)))
    case Sh.Exp.pick{+c, +x, +y} _:
      +u = Nat.add(Nat.add(1n+Nat.add(n, Exp.size(c)), Exp.size(x)), Exp.size(y))
      %Equal.sym(Nat, Nat.add(n, Nat.add(Exp.size(c), 1n+Nat.add(Exp.size(x), 1n+Exp.size(y)))), 1n+u, eq.pick(n, Exp.size(c), Exp.size(x), Exp.size(y))) :
        {Nat.is_lt(u, _) == True{} : Bool}
      Rw.nat.lt.succ(u)
    case Sh.Exp.lane{} _:
      %Equal.sym(Nat, Nat.add(n, 2n), 2n+n, nat.add2(n)) : {Nat.is_lt(1n+n, _) == True{} : Bool}
      Rw.nat.lt.succ(1n+n)

def vs.set.below(+vs: Tr.Tree<Sx.Ty>, +p: Nat, +v: Sx.Ty, +k: Nat, +r: Maybe<&2, Sx.Ty>,
  +fp: {N.fits(32n, p) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool}, hlt: {Nat.is_lt(k, p) == True{} : Bool},
  h: {Tr.Tree.get(Sx.Ty, vs, U.U(k)) == r : Maybe<&2, Sx.Ty>}) ->
  {Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, vs, U.U(p), v), U.U(k)) == r : Maybe<&2, Sx.Ty>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, vs, U.U(p), v), U.U(k)), Tr.Tree.get(Sx.Ty, vs, U.U(k)),
    T.other(Sx.Ty, U.U(k), U.U(p), v, vs, u32.ne.of.lt(k, p, fk, fp, hlt))) : {_ == r : Maybe<&2, Sx.Ty>}
  h

def vs.bin.below(is_test: Bool, +n: Nat, +vs: Tr.Tree<Sx.Ty>, +k: Nat, +r: Maybe<&2, Sx.Ty>,
  +fh: {N.fits(32n, Nat.add(n, Bin.size(is_test))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +hlt: {Nat.is_lt(k, n) == True{} : Bool}, h: {Tr.Tree.get(Sx.Ty, vs, U.U(k)) == r : Maybe<&2, Sx.Ty>}) ->
  {Tr.Tree.get(Sx.Ty, VsTree.bin(is_test, n, vs), U.U(k)) == r : Maybe<&2, Sx.Ty>}:
  match is_test fh:
    case True{} +fh2:
      +fn2 : {N.fits(32n, 2n+n) == True{} : Bool} = (%nat.add2(n) : {N.fits(32n, _) == True{} : Bool}; fh2)
      +fn1 = fits.p(1n+n, fn2)
      vs.set.below(Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.bool()), 1n+n, Tt.Ty.word(), k, r, fn1, fk, K.lt.succ(k, n, hlt),
        vs.set.below(vs, n, Tt.Ty.bool(), k, r, fits.p(n, fn1), fk, hlt, h))
    case False{} +fh1:
      vs.set.below(vs, n, Tt.Ty.word(), k, r, fits.a(n, 1n, fh1), fk, hlt, h)

def vs.exp.below(e: Sh.Exp, +n: Nat, +vs: Tr.Tree<Sx.Ty>, +k: Nat, +r: Maybe<&2, Sx.Ty>,
  +fh: {N.fits(32n, Nat.add(n, Exp.size(e))) == True{} : Bool}, +fk: {N.fits(32n, k) == True{} : Bool},
  +hlt: {Nat.is_lt(k, n) == True{} : Bool}, h: {Tr.Tree.get(Sx.Ty, vs, U.U(k)) == r : Maybe<&2, Sx.Ty>}) ->
  {Tr.Tree.get(Sx.Ty, VsTree.exp(e, n, vs), U.U(k)) == r : Maybe<&2, Sx.Ty>}:
  match e fh:
    case Sh.Exp.k{_} _: h
    case Sh.Exp.var{_} +fh1: vs.set.below(vs, n, Tt.Ty.word(), k, r, fits.a(n, 1n, fh1), fk, hlt, h)
    case Sh.Exp.at{_, +i} +fh0:
      +j = Nat.add(n, Exp.size(i))
      +fj2 : {N.fits(32n, 2n+j) == True{} : Bool} = (%add.k(2n, n, Exp.size(i)) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fj1 = fits.p(1n+j, fj2)
      +fj = fits.p(j, fj1)
      +hkj = K.lt.le.lt(k, n, j, hlt, K.le.add(n, Exp.size(i)))
      vs.set.below(Tr.Tree.set(Sx.Ty, VsTree.exp(i, n, vs), U.U(j), Tt.Ty.to_word()), 1n+j, Tt.Ty.word(), k, r, fj1, fk, K.lt.succ(k, j, hkj),
        vs.set.below(VsTree.exp(i, n, vs), j, Tt.Ty.to_word(), k, r, fj, fk, hkj, vs.exp.below(i, n, vs, k, r, fj, fk, hlt, h)))
    case Sh.Exp.op{+o, +x, +y} +fh0:
      +j = Nat.add(n, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      +fb : {N.fits(32n, Nat.add(u, Bin.size(Sh.Bin.is_test(o)))) == True{} : Bool} =
        (%eq.op(n, Exp.size(x), Exp.size(y), Bin.size(Sh.Bin.is_test(o))) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fu = fits.a(u, Bin.size(Sh.Bin.is_test(o)), fb)
      +fj = fits.a(j, Exp.size(y), fu)
      +hkj = K.lt.le.lt(k, n, j, hlt, K.le.add(n, Exp.size(x)))
      vs.bin.below(Sh.Bin.is_test(o), u, VsTree.exp(y, j, VsTree.exp(x, n, vs)), k, r, fb, fk, K.lt.le.lt(k, j, u, hkj, K.le.add(j, Exp.size(y))),
        vs.exp.below(y, j, VsTree.exp(x, n, vs), k, r, fu, fk, hkj, vs.exp.below(x, n, vs, k, r, fj, fk, hlt, h)))
    case Sh.Exp.ones{+x} +fh0:
      +j = Nat.add(n, Exp.size(x))
      +fj = fits.p(j, (%K.add.succ(n, Exp.size(x)) : {N.fits(32n, _) == True{} : Bool}; fh0))
      vs.set.below(VsTree.exp(x, n, vs), j, Tt.Ty.word(), k, r, fj, fk, K.lt.le.lt(k, n, j, hlt, K.le.add(n, Exp.size(x))),
        vs.exp.below(x, n, vs, k, r, fj, fk, hlt, h))
    case Sh.Exp.pick{+c, +x, +y} +fh0:
      +t = Nat.add(n, Exp.size(c))
      +j = Nat.add(1n+t, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      +fu = fits.p(u, (%eq.pick(n, Exp.size(c), Exp.size(x), Exp.size(y)) : {N.fits(32n, _) == True{} : Bool}; fh0))
      +fj = fits.a(j, Exp.size(y), fu)
      +ft = fits.p(t, fits.a(1n+t, Exp.size(x), fj))
      +hkt = K.lt.le.lt(k, n, t, hlt, K.le.add(n, Exp.size(c)))
      +hkt1 = K.lt.succ(k, t, hkt)
      +hkj = K.lt.le.lt(k, 1n+t, j, hkt1, K.le.add(1n+t, Exp.size(x)))
      +vc0 = VsTree.exp(c, n, vs)
      +vc = Tr.Tree.set(Sx.Ty, vc0, U.U(t), Tt.Ty.bool())
      vs.set.below(VsTree.exp(y, j, VsTree.exp(x, 1n+t, vc)), u, Tt.Ty.word(), k, r, fu, fk, K.lt.le.lt(k, j, u, hkj, K.le.add(j, Exp.size(y))),
        vs.exp.below(y, j, VsTree.exp(x, 1n+t, vc), k, r, fu, fk, hkj,
          vs.exp.below(x, 1n+t, vc, k, r, fj, fk, hkt1,
            vs.set.below(vc0, t, Tt.Ty.bool(), k, r, ft, fk, hkt, vs.exp.below(c, n, vs, k, r, ft, fk, hlt, h)))))
    case Sh.Exp.lane{} +fh2:
      +fn1 = fits.p(1n+n, (%nat.add2(n) : {N.fits(32n, _) == True{} : Bool}; fh2))
      vs.set.below(Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.three()), 1n+n, Tt.Ty.word(), k, r, fn1, fk, K.lt.succ(k, n, hlt),
        vs.set.below(vs, n, Tt.Ty.three(), k, r, fits.p(n, fn1), fk, hlt, h))

def base.vs.bin(is_test: Bool, +n: Nat, +vs: Tr.Tree<Sx.Ty>, +fh: {N.fits(32n, Nat.add(n, Bin.size(is_test))) == True{} : Bool},
  +h120: {Nat.is_le(120n, n) == True{} : Bool}, bv: BaseVs(vs)) -> BaseVs(VsTree.bin(is_test, n, vs)):
  match is_test fh:
    case True{} +fh2:
      +fn1 = fits.p(1n+n, (%nat.add2(n) : {N.fits(32n, _) == True{} : Bool}; fh2))
      base.vs.set(Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.bool()), 1n+n, Tt.Ty.word(), fn1, K.le.succ(120n, n, h120),
        base.vs.set(vs, n, Tt.Ty.bool(), fits.p(n, fn1), h120, bv))
    case False{} +fh1:
      base.vs.set(vs, n, Tt.Ty.word(), fits.a(n, 1n, fh1), h120, bv)

def base.vs.exp(e: Sh.Exp, +n: Nat, +vs: Tr.Tree<Sx.Ty>, +fh: {N.fits(32n, Nat.add(n, Exp.size(e))) == True{} : Bool},
  +h120: {Nat.is_le(120n, n) == True{} : Bool}, bv: BaseVs(vs)) -> BaseVs(VsTree.exp(e, n, vs)):
  match e fh:
    case Sh.Exp.k{_} _: bv
    case Sh.Exp.var{_} +fh1: base.vs.set(vs, n, Tt.Ty.word(), fits.a(n, 1n, fh1), h120, bv)
    case Sh.Exp.at{_, +i} +fh0:
      +j = Nat.add(n, Exp.size(i))
      +fj1 = fits.p(1n+j, (%add.k(2n, n, Exp.size(i)) : {N.fits(32n, _) == True{} : Bool}; fh0))
      +fj = fits.p(j, fj1)
      +hj = K.le.trans(120n, n, j, h120, K.le.add(n, Exp.size(i)))
      +vi = VsTree.exp(i, n, vs)
      base.vs.set(Tr.Tree.set(Sx.Ty, vi, U.U(j), Tt.Ty.to_word()), 1n+j, Tt.Ty.word(), fj1, K.le.succ(120n, j, hj),
        base.vs.set(vi, j, Tt.Ty.to_word(), fj, hj, base.vs.exp(i, n, vs, fj, h120, bv)))
    case Sh.Exp.op{+o, +x, +y} +fh0:
      +j = Nat.add(n, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      +fb : {N.fits(32n, Nat.add(u, Bin.size(Sh.Bin.is_test(o)))) == True{} : Bool} =
        (%eq.op(n, Exp.size(x), Exp.size(y), Bin.size(Sh.Bin.is_test(o))) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fu = fits.a(u, Bin.size(Sh.Bin.is_test(o)), fb)
      +hj = K.le.trans(120n, n, j, h120, K.le.add(n, Exp.size(x)))
      base.vs.bin(Sh.Bin.is_test(o), u, VsTree.exp(y, j, VsTree.exp(x, n, vs)), fb, K.le.trans(120n, j, u, hj, K.le.add(j, Exp.size(y))),
        base.vs.exp(y, j, VsTree.exp(x, n, vs), fu, hj, base.vs.exp(x, n, vs, fits.a(j, Exp.size(y), fu), h120, bv)))
    case Sh.Exp.ones{+x} +fh0:
      +j = Nat.add(n, Exp.size(x))
      +fj = fits.p(j, (%K.add.succ(n, Exp.size(x)) : {N.fits(32n, _) == True{} : Bool}; fh0))
      base.vs.set(VsTree.exp(x, n, vs), j, Tt.Ty.word(), fj, K.le.trans(120n, n, j, h120, K.le.add(n, Exp.size(x))), base.vs.exp(x, n, vs, fj, h120, bv))
    case Sh.Exp.pick{+c, +x, +y} +fh0:
      +t = Nat.add(n, Exp.size(c))
      +j = Nat.add(1n+t, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      +fu = fits.p(u, (%eq.pick(n, Exp.size(c), Exp.size(x), Exp.size(y)) : {N.fits(32n, _) == True{} : Bool}; fh0))
      +fj = fits.a(j, Exp.size(y), fu)
      +ft = fits.p(t, fits.a(1n+t, Exp.size(x), fj))
      +ht = K.le.trans(120n, n, t, h120, K.le.add(n, Exp.size(c)))
      +ht1 = K.le.succ(120n, t, ht)
      +hj = K.le.trans(120n, 1n+t, j, ht1, K.le.add(1n+t, Exp.size(x)))
      +vc = Tr.Tree.set(Sx.Ty, VsTree.exp(c, n, vs), U.U(t), Tt.Ty.bool())
      base.vs.set(VsTree.exp(y, j, VsTree.exp(x, 1n+t, vc)), u, Tt.Ty.word(), fu, K.le.trans(120n, j, u, hj, K.le.add(j, Exp.size(y))),
        base.vs.exp(y, j, VsTree.exp(x, 1n+t, vc), fu, hj,
          base.vs.exp(x, 1n+t, vc, fj, ht1, base.vs.set(VsTree.exp(c, n, vs), t, Tt.Ty.bool(), ft, ht, base.vs.exp(c, n, vs, ft, h120, bv)))))
    case Sh.Exp.lane{} +fh2:
      +fn1 = fits.p(1n+n, (%nat.add2(n) : {N.fits(32n, _) == True{} : Bool}; fh2))
      base.vs.set(Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.three()), 1n+n, Tt.Ty.word(), fn1, K.le.succ(120n, n, h120),
        base.vs.set(vs, n, Tt.Ty.three(), fits.p(n, fn1), h120, bv))

def vs.bin.id(is_test: Bool, +u: Nat, +vs: Tr.Tree<Sx.Ty>) ->
  {Tr.Tree.get(Sx.Ty, VsTree.bin(is_test, u, vs), Tt.Bin.id(is_test, U.U(u))) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}:
  match is_test:
    case True{}: T.set(Sx.Ty, U.U(1n+u), Tt.Ty.word(), Tr.Tree.set(Sx.Ty, vs, U.U(u), Tt.Ty.bool()))
    case False{}: T.set(Sx.Ty, U.U(u), Tt.Ty.word(), vs)

def vs.exp.id(e: Sh.Exp, +n: Nat, +vs: Tr.Tree<Sx.Ty>, +he: {ExpOk(e) == True{} : Bool}, bv: BaseVs(vs)) ->
  {Tr.Tree.get(Sx.Ty, VsTree.exp(e, n, vs), Tt.Exp.id(e, Ks.Ids0(), U.U(n))) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}:
  match e he:
    case Sh.Exp.k{+x} +hhas: base.vs.const(vs, x, hhas, bv)
    case Sh.Exp.var{_} _: T.set(Sx.Ty, U.U(n), Tt.Ty.word(), vs)
    case Sh.Exp.at{_, +i} _:
      +j = Nat.add(n, Exp.size(i))
      %Equal.sym(U32, Tt.Exp.next(i, U.U(n)), U.U(j), exp.next.size(i, n)) :
        {Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, Tr.Tree.set(Sx.Ty, VsTree.exp(i, n, vs), U.U(j), Tt.Ty.to_word()), U.U(1n+j), Tt.Ty.word()), U32.inc(_)) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}
      T.set(Sx.Ty, U.U(1n+j), Tt.Ty.word(), Tr.Tree.set(Sx.Ty, VsTree.exp(i, n, vs), U.U(j), Tt.Ty.to_word()))
    case Sh.Exp.op{+o, +x, +y} _:
      +j = Nat.add(n, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      %Equal.sym(U32, Tt.Exp.next(x, U.U(n)), U.U(j), exp.next.size(x, n)) :
        {Tr.Tree.get(Sx.Ty, VsTree.bin(Sh.Bin.is_test(o), u, VsTree.exp(y, j, VsTree.exp(x, n, vs))), Tt.Bin.id(Sh.Bin.is_test(o), Tt.Exp.next(y, _))) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}
      %Equal.sym(U32, Tt.Exp.next(y, U.U(j)), U.U(u), exp.next.size(y, j)) :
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
      +vc = Tr.Tree.set(Sx.Ty, VsTree.exp(c, n, vs), U.U(t), Tt.Ty.bool())
      %Equal.sym(U32, Tt.Exp.next(c, U.U(n)), U.U(t), exp.next.size(c, n)) :
        {Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, VsTree.exp(y, j, VsTree.exp(x, 1n+t, vc)), U.U(u), Tt.Ty.word()), Tt.Exp.next(y, Tt.Exp.next(x, U32.inc(_)))) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}
      %Equal.sym(U32, Tt.Exp.next(x, U.U(1n+t)), U.U(j), exp.next.size(x, 1n+t)) :
        {Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, VsTree.exp(y, j, VsTree.exp(x, 1n+t, vc)), U.U(u), Tt.Ty.word()), Tt.Exp.next(y, _)) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}
      %Equal.sym(U32, Tt.Exp.next(y, U.U(j)), U.U(u), exp.next.size(y, j)) :
        {Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, VsTree.exp(y, j, VsTree.exp(x, 1n+t, vc)), U.U(u), Tt.Ty.word()), _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}
      T.set(Sx.Ty, U.U(u), Tt.Ty.word(), VsTree.exp(y, j, VsTree.exp(x, 1n+t, vc)))
    case Sh.Exp.lane{} _:
      T.set(Sx.Ty, U.U(1n+n), Tt.Ty.word(), Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.three()))

def vs.exp.id.after(+x: Sh.Exp, +n: Nat, +vs: Tr.Tree<Sx.Ty>, +y: Sh.Exp,
  +hx: {ExpOk(x) == True{} : Bool}, +h120: {Nat.is_le(120n, n) == True{} : Bool},
  +fj: {N.fits(32n, Nat.add(n, Exp.size(x))) == True{} : Bool}, +fu: {N.fits(32n, Nat.add(Nat.add(n, Exp.size(x)), Exp.size(y))) == True{} : Bool}, bv: BaseVs(vs)) ->
  {Tr.Tree.get(Sx.Ty, VsTree.exp(y, Nat.add(n, Exp.size(x)), VsTree.exp(x, n, vs)), Tt.Exp.id(x, Ks.Ids0(), U.U(n))) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}:
  +j = Nat.add(n, Exp.size(x))
  +kx = Exp.id_nat(x, n)
  +hkx = exp.id.lt(x, n, hx, h120)
  %Equal.sym(U32, Tt.Exp.id(x, Ks.Ids0(), U.U(n)), U.U(kx), exp.id.nat(x, n)) : {Tr.Tree.get(Sx.Ty, VsTree.exp(y, j, VsTree.exp(x, n, vs)), _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}
  vs.exp.below(y, j, VsTree.exp(x, n, vs), kx, Some{Tt.Ty.word()}, fu, N.fits.le(32n, kx, j, K.lt.weak(kx, j, hkx), fj), hkx,
    (%exp.id.nat(x, n) : {Tr.Tree.get(Sx.Ty, VsTree.exp(x, n, vs), _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}; vs.exp.id(x, n, vs, hx, bv)))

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
      +rs : List<&2, Sx.Ins> = Con{Tt.Pure(U.U(1n+u), Tt.Ty.word(), Sx.Opc.Select{}, [U.U(u), 19, 18]), rest}
      %Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Con{Tt.Pure(U.U(u), Tt.Ty.bool(), o, [x, y]), rs}, True{}, False{}, vs, Known0(f0), 0),
        Va.Block.types(rs, True{}, False{}, vs1, Known0(f0), 0), block.types.pure2(o, Tt.Ty.bool(), U.U(u), x, y, rs, vs, f0, hv1, hx, hy)) :
        {_ == Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs1, U.U(1n+u), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      block.types.select(U.U(u), 19, 18, U.U(1n+u), rest, vs1, f0, T.set(Sx.Ty, U.U(u), Tt.Ty.bool(), vs), base.vs.one(vs1, bv1), base.vs.zero(vs1, bv1))
    case False{} +hv0:
      block.types.pure2(o, Tt.Ty.word(), U.U(u), x, y, rest, vs, f0, hv0, hx, hy)

def block.types.load(is_buf: Bool, +r: U32, +p: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hp: {Tr.Tree.get(Sx.Ty, vs, p) == Some{Bool.pick(Sx.Ty, is_buf, Tt.Ty.to_word(), Tt.Ty.to_var())} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Sx.Ins.load{r, Tt.Ty.word(), p, is_buf}, rest}, True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  match is_buf hp:
    case False{} +hp0:
      %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, p), Some{Tt.Ty.to_var()}, hp0) :
        {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, Va.Points, Bool, q => Va.Points.loads(q, Tt.Ty.word(), False{}),
           Maybe.bind(&2, Sx.Ty, Va.Points, _, t => Va.Ty.points(t)))), True{}), False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      {==}
    case True{} +hp1:
      %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, p), Some{Tt.Ty.to_word()}, hp1) :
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
    case Sh.Exp.k{_} _ _: {==}
    case Sh.Exp.var{+i} +hi _:
      block.types.load(False{}, U.U(n), Sh.Ids.var(Ks.Ids0(), i), rest, vs, f0, base.vs.var(vs, i, hi, bv))
    case Sh.Exp.at{+b, +i} +hat +fh0:
      +hb = K.and.l(U32.is_lt(b, 4), ExpOk(i), hat)
      +hi = K.and.r(U32.is_lt(b, 4), ExpOk(i), hat)
      +j = Nat.add(n, Exp.size(i))
      +fj = fits.p(j, fits.p(1n+j, (%add.k(2n, n, Exp.size(i)) : {N.fits(32n, _) == True{} : Bool}; fh0)))
      +vi = VsTree.exp(i, n, vs)
      +bvi = base.vs.exp(i, n, vs, fj, h120, bv)
      +v1 = Tr.Tree.set(Sx.Ty, vi, U.U(j), Tt.Ty.to_word())
      +r2 : List<&2, Sx.Ins> = Con{Sx.Ins.load{U.U(1n+j), Tt.Ty.word(), U.U(j), True{}}, rest}
      +r1 : List<&2, Sx.Ins> = Con{Tt.Place.ins(b, Tt.Exp.id(i, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(j)), r2}
      %Equal.sym(U32, Tt.Exp.next(i, U.U(n)), U.U(j), exp.next.size(i, n)) :
        {Va.Block.types(Tt.Exp.ins(i, Ks.Ids0(), U.U(n), Con{Tt.Place.ins(b, Tt.Exp.id(i, Ks.Ids0(), U.U(n)), Ks.Ids0(), _), Con{Sx.Ins.load{U32.inc(_), Tt.Ty.word(), _, True{}}, rest}}), True{}, False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, v1, U.U(1n+j), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Exp.ins(i, Ks.Ids0(), U.U(n), r1), True{}, False{}, vs, Known0(f0), 0), Va.Block.types(r1, True{}, False{}, vi, Known0(f0), 0),
        block.types.exp(i, n, r1, vs, f0, hi, fj, h120, bv)) : {_ == Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, v1, U.U(1n+j), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(r1, True{}, False{}, vi, Known0(f0), 0), Va.Block.types(r2, True{}, False{}, v1, Known0(f0), 0),
        block.types.place(b, Tt.Exp.id(i, Ks.Ids0(), U.U(n)), U.U(j), r2, vi, f0, base.vs.buf(vi, b, hb, bvi), base.vs.zero(vi, bvi), vs.exp.id(i, n, vs, hi, bv))) :
        {_ == Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, v1, U.U(1n+j), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      block.types.load(True{}, U.U(1n+j), U.U(j), rest, v1, f0, T.set(Sx.Ty, U.U(j), Tt.Ty.to_word(), vi))
    case Sh.Exp.op{+o, +x, +y} +hop +fh0:
      +hx = K.and.l(ExpOk(x), ExpOk(y), hop)
      +hy = K.and.r(ExpOk(x), ExpOk(y), hop)
      +j = Nat.add(n, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      +fb : {N.fits(32n, Nat.add(u, Bin.size(Sh.Bin.is_test(o)))) == True{} : Bool} =
        (%eq.op(n, Exp.size(x), Exp.size(y), Bin.size(Sh.Bin.is_test(o))) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fu = fits.a(u, Bin.size(Sh.Bin.is_test(o)), fb)
      +fj = fits.a(j, Exp.size(y), fu)
      +hj = K.le.trans(120n, n, j, h120, K.le.add(n, Exp.size(x)))
      +vx = VsTree.exp(x, n, vs)
      +bvx = base.vs.exp(x, n, vs, fj, h120, bv)
      +vy = VsTree.exp(y, j, vx)
      +rb = Tt.Bin.ins(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, Ks.Ids0(), U.U(n)), Tt.Exp.id(y, Ks.Ids0(), U.U(j)), Ks.Ids0(), U.U(u), rest)
      +ry = Tt.Exp.ins(y, Ks.Ids0(), U.U(j), rb)
      %Equal.sym(U32, Tt.Exp.next(x, U.U(n)), U.U(j), exp.next.size(x, n)) :
        {Va.Block.types(Tt.Exp.ins(x, Ks.Ids0(), U.U(n), Tt.Exp.ins(y, Ks.Ids0(), _, Tt.Bin.ins(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, Ks.Ids0(), U.U(n)), Tt.Exp.id(y, Ks.Ids0(), _), Ks.Ids0(), Tt.Exp.next(y, _), rest))), True{}, False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, VsTree.bin(Sh.Bin.is_test(o), u, vy), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(U32, Tt.Exp.next(y, U.U(j)), U.U(u), exp.next.size(y, j)) :
        {Va.Block.types(Tt.Exp.ins(x, Ks.Ids0(), U.U(n), Tt.Exp.ins(y, Ks.Ids0(), U.U(j), Tt.Bin.ins(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, Ks.Ids0(), U.U(n)), Tt.Exp.id(y, Ks.Ids0(), U.U(j)), Ks.Ids0(), _, rest))), True{}, False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, VsTree.bin(Sh.Bin.is_test(o), u, vy), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Exp.ins(x, Ks.Ids0(), U.U(n), ry), True{}, False{}, vs, Known0(f0), 0), Va.Block.types(ry, True{}, False{}, vx, Known0(f0), 0),
        block.types.exp(x, n, ry, vs, f0, hx, fj, h120, bv)) : {_ == Va.Block.types(rest, True{}, False{}, VsTree.bin(Sh.Bin.is_test(o), u, vy), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(ry, True{}, False{}, vx, Known0(f0), 0), Va.Block.types(rb, True{}, False{}, vy, Known0(f0), 0),
        block.types.exp(y, j, rb, vx, f0, hy, fu, hj, bvx)) : {_ == Va.Block.types(rest, True{}, False{}, VsTree.bin(Sh.Bin.is_test(o), u, vy), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      block.types.bin.go(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, Ks.Ids0(), U.U(n)), Tt.Exp.id(y, Ks.Ids0(), U.U(j)), u, rest, vy, f0,
        pure.bin.valid(o), vs.exp.id.after(x, n, vs, y, hx, h120, fj, fu, bv), vs.exp.id(y, j, vx, hy, bvx), fu, K.le.trans(120n, j, u, hj, K.le.add(j, Exp.size(y))), base.vs.exp(y, j, vx, fu, hj, bvx))
    case Sh.Exp.ones{+x} +hx +fh0:
      +j = Nat.add(n, Exp.size(x))
      +fj = fits.p(j, (%K.add.succ(n, Exp.size(x)) : {N.fits(32n, _) == True{} : Bool}; fh0))
      +vx = VsTree.exp(x, n, vs)
      +r1 : List<&2, Sx.Ins> = Con{Tt.Pure(U.U(j), Tt.Ty.word(), Sx.Opc.BitCount{}, [Tt.Exp.id(x, Ks.Ids0(), U.U(n))]), rest}
      %Equal.sym(U32, Tt.Exp.next(x, U.U(n)), U.U(j), exp.next.size(x, n)) :
        {Va.Block.types(Tt.Exp.ins(x, Ks.Ids0(), U.U(n), Con{Tt.Pure(_, Tt.Ty.word(), Sx.Opc.BitCount{}, [Tt.Exp.id(x, Ks.Ids0(), U.U(n))]), rest}), True{}, False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vx, U.U(j), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Exp.ins(x, Ks.Ids0(), U.U(n), r1), True{}, False{}, vs, Known0(f0), 0), Va.Block.types(r1, True{}, False{}, vx, Known0(f0), 0),
        block.types.exp(x, n, r1, vs, f0, hx, fj, h120, bv)) : {_ == Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vx, U.U(j), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      block.types.bitcount(U.U(j), Tt.Exp.id(x, Ks.Ids0(), U.U(n)), rest, vx, f0, vs.exp.id(x, n, vs, hx, bv))
    case Sh.Exp.pick{+c, +x, +y} +hp +fh0:
      +hc = K.and.l(ExpOk(c), Bool.and(ExpOk(x), ExpOk(y)), hp)
      +hxy = K.and.r(ExpOk(c), Bool.and(ExpOk(x), ExpOk(y)), hp)
      +hx = K.and.l(ExpOk(x), ExpOk(y), hxy)
      +hy = K.and.r(ExpOk(x), ExpOk(y), hxy)
      +t = Nat.add(n, Exp.size(c))
      +j = Nat.add(1n+t, Exp.size(x))
      +u = Nat.add(j, Exp.size(y))
      +fu = fits.p(u, (%eq.pick(n, Exp.size(c), Exp.size(x), Exp.size(y)) : {N.fits(32n, _) == True{} : Bool}; fh0))
      +fj = fits.a(j, Exp.size(y), fu)
      +ft = fits.p(t, fits.a(1n+t, Exp.size(x), fj))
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
      +ht_vy = vs.exp.below(y, j, vx, t, Some{Tt.Ty.bool()}, fu, ft, K.lt.le.lt(t, 1n+t, j, Rw.nat.lt.succ(t), K.le.add(1n+t, Exp.size(x))),
        vs.exp.below(x, 1n+t, vc, t, Some{Tt.Ty.bool()}, fj, ft, Rw.nat.lt.succ(t), T.set(Sx.Ty, U.U(t), Tt.Ty.bool(), vc0)))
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
      %Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Exp.ins(c, Ks.Ids0(), U.U(n), rt), True{}, False{}, vs, Known0(f0), 0), Va.Block.types(rt, True{}, False{}, vc0, Known0(f0), 0),
        block.types.exp(c, n, rt, vs, f0, hc, ft, h120, bv)) : {_ == Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vy, U.U(u), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(rt, True{}, False{}, vc0, Known0(f0), 0), Va.Block.types(rx, True{}, False{}, vc, Known0(f0), 0),
        block.types.test(Tt.Exp.id(c, Ks.Ids0(), U.U(n)), U.U(t), rx, vc0, f0, vs.exp.id(c, n, vs, hc, bv), base.vs.zero(vc0, bvc0))) :
        {_ == Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vy, U.U(u), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(rx, True{}, False{}, vc, Known0(f0), 0), Va.Block.types(ry, True{}, False{}, vx, Known0(f0), 0),
        block.types.exp(x, 1n+t, ry, vc, f0, hx, fj, ht1, bvc)) : {_ == Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vy, U.U(u), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(ry, True{}, False{}, vx, Known0(f0), 0), Va.Block.types(rsel, True{}, False{}, vy, Known0(f0), 0),
        block.types.exp(y, j, rsel, vx, f0, hy, fu, hj, bvx)) : {_ == Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vy, U.U(u), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      block.types.select(U.U(t), Tt.Exp.id(x, Ks.Ids0(), U.U(1n+t)), Tt.Exp.id(y, Ks.Ids0(), U.U(j)), U.U(u), rest, vy, f0, ht_vy, vs.exp.id.after(x, 1n+t, vc, y, hx, ht1, fj, fu, bvc), vs.exp.id(y, j, vx, hy, bvx))
    case Sh.Exp.lane{} _ _:
      block.types.lane(U.U(n), rest, vs, f0, base.vs.lane(vs, bv))

def block.types.vars(m: Nat, +lo: Nat, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun) ->
  {Va.Block.types(Tt.Vars.make(m, U.U(lo), rest), True{}, True{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, True{}, VsTree.vars(m, lo, vs), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  match m:
    case 0n: {==}
    case 1n+p: block.types.vars(p, 1n+lo, rest, Tr.Tree.set(Sx.Ty, vs, U.U(lo), Tt.Ty.to_var()), f0)

def block.types.store.go(is_buf: Bool, +p: U32, +x: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hp: {Tr.Tree.get(Sx.Ty, vs, p) == Some{Bool.pick(Sx.Ty, is_buf, Tt.Ty.to_word(), Tt.Ty.to_var())} : Maybe<&2, Sx.Ty>},
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.bind(&2, Va.Points, Bool, Maybe.bind(&2, Sx.Ty, Va.Points, Tr.Tree.get(Sx.Ty, vs, p), t => Va.Ty.points(t)),
     q => Maybe.map(&2, Sx.Ty, Bool, t => Va.Points.stores(q, t, is_buf), Tr.Tree.get(Sx.Ty, vs, x)))), True{}), False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  match is_buf hp:
    case False{} +hp0:
      %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, p), Some{Tt.Ty.to_var()}, hp0) :
        {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.bind(&2, Va.Points, Bool, Maybe.bind(&2, Sx.Ty, Va.Points, _, t => Va.Ty.points(t)),
           q => Maybe.map(&2, Sx.Ty, Bool, t => Va.Points.stores(q, t, False{}), Tr.Tree.get(Sx.Ty, vs, x)))), True{}), False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, x), Some{Tt.Ty.word()}, hx) :
        {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, t => Va.Points.stores(Va.Points{7, Tt.Ty.word()}, t, False{}), _)), True{}), False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      {==}
    case True{} +hp1:
      %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, p), Some{Tt.Ty.to_word()}, hp1) :
        {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.bind(&2, Va.Points, Bool, Maybe.bind(&2, Sx.Ty, Va.Points, _, t => Va.Ty.points(t)),
           q => Maybe.map(&2, Sx.Ty, Bool, t => Va.Points.stores(q, t, True{}), Tr.Tree.get(Sx.Ty, vs, x)))), True{}), False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, x), Some{Tt.Ty.word()}, hx) :
        {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, t => Va.Points.stores(Va.Points{2, Tt.Ty.word()}, t, True{}), _)), True{}), False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      {==}

def block.types.store.var(+p: U32, +x: U32, free: Bool, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hp: {Tr.Tree.get(Sx.Ty, vs, p) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>},
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Sx.Ins.store{p, x, False{}}, rest}, True{}, free, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  match free:
    case True{}: block.types.store.go(False{}, p, x, rest, vs, f0, hp, hx)
    case False{}: block.types.store.go(False{}, p, x, rest, vs, f0, hp, hx)

def block.types.store.buf(+p: U32, +x: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hp: {Tr.Tree.get(Sx.Ty, vs, p) == Some{Tt.Ty.to_word()} : Maybe<&2, Sx.Ty>},
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Sx.Ins.store{p, x, True{}}, rest}, True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  block.types.store.go(True{}, p, x, rest, vs, f0, hp, hx)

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
      %Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Con{Sx.Ins.store{U.U(lo), 18, False{}}, Tt.Vars.clear(p, U.U(1n+lo), 18, rest)}, True{}, False{}, vs, Known0(f0), 0),
        Va.Block.types(Tt.Vars.clear(p, U.U(1n+lo), 18, rest), True{}, False{}, vs, Known0(f0), 0),
        block.types.store.var(U.U(lo), 18, False{}, Tt.Vars.clear(p, U.U(1n+lo), 18, rest), vs, f0, base.vs.var.nat(vs, lo, hlo, K.le.lt(lo, 120n, h1), bv), base.vs.zero(vs, bv))) :
        {_ == Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      block.types.clear.false(p, 1n+lo, rest, vs, f0, K.le.succ(92n, lo, hlo), hle2, bv)

# Part 4D: Walk.go on Code.blocks, Shader.blocks, and Whole.has_funs
# ------------------------------------------------------------------

def AllLt(xs: List<&2, U32>, cut: Nat) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{x, rest}: K.P2({Nat.is_lt(U32.to_nat(x), cut) == True{} : Bool}, AllLt(rest, cut))

def all.lt.mono(xs: List<&2, U32>, +c1: Nat, +c2: Nat, +hle: {Nat.is_le(c1, c2) == True{} : Bool}, al: AllLt(xs, c1)) -> AllLt(xs, c2):
  match xs al:
    case Nil{} _: Unit{}
    case Con{x, rest} Tuple{h0, al1}: (K.lt.le.lt(U32.to_nat(x), c1, c2, h0, hle), all.lt.mono(rest, c1, c2, hle, al1))

def numbers.without.nil(ms: List<&2, U32>) -> {Va.Numbers.without(ms, Nil{}) == Nil{} : List<&2, U32>}:
  match ms:
    case Nil{}: {==}
    case Con{_, rest}: numbers.without.nil(rest)

def numbers.without.hd(+x: U32, +xs: List<&2, U32>) -> {Va.Numbers.without(Con{x, xs}, [x]) == Nil{} : List<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(x, x), True{}, u32.eq.refl(x)) : {Va.Numbers.without(xs, Va.Numbers.con(_, x, Nil{})) == Nil{} : List<&2, U32>}
  numbers.without.nil(xs)

def numbers.without.snd.pick(b: Bool, +a: U32, +y: U32) ->
  {Va.Numbers.without([y], Va.Numbers.con(b, y, Nil{})) == Nil{} : List<&2, U32>}:
  match b:
    case True{}: {==}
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
    case Nil{} _: {==}
    case Con{+x, +rest} Tuple{+hx, al1}:
      +ex : {Va.Numbers.less([U.U(a), U.U(b)], x) == [U.U(a), U.U(b)] : List<&2, U32>} =
        (%U321.back(x) : {Va.Numbers.less([U.U(a), U.U(b)], _) == [U.U(a), U.U(b)] : List<&2, U32>};
         numbers.less.pair.gt(a, b, U32.to_nat(x), fa, fb, u32.fits(x), K.lt.le.lt(U32.to_nat(x), cut, a, hx, ha), K.lt.le.lt(U32.to_nat(x), cut, b, hx, hb)))
      %Equal.sym(List<&2, U32>, Va.Numbers.less([U.U(a), U.U(b)], x), [U.U(a), U.U(b)], ex) : {Va.Numbers.without(rest, _) == [U.U(a), U.U(b)] : List<&2, U32>}
      numbers.without.pair.gt(rest, cut, a, b, fa, fb, al1, ha, hb)

def cases.list.head(a: Sh.Code, cs: Sh.Code, i: U32, j: U32) ->
  {Va.Case.numbers(Tt.Cases.list(Sh.Code.case{a, cs}, i, j)) == Con{i, Va.Case.numbers(Tt.Cases.list(cs, U32.inc(i), U32.inc(j)))} : List<&2, U32>}:
  match i:
    case U32{+w}:
      %word.low.pad(32n, 32n, w) : {Con{U32{Sd.Word.low(32n, 32n, Sd.Word.pad(32n, 32n, w))}, Va.Case.numbers(Tt.Cases.list(cs, U32.inc(U32{w}), U32.inc(j)))} == Con{U32{_}, Va.Case.numbers(Tt.Cases.list(cs, U32.inc(U32{w}), U32.inc(j)))} : List<&2, U32>}
      {==}

def cases.list.targets.head(a: Sh.Code, cs: Sh.Code, i: U32, j: U32) ->
  {Va.Case.targets(Tt.Cases.list(Sh.Code.case{a, cs}, i, j)) == Con{U32.inc(j), Va.Case.targets(Tt.Cases.list(cs, U32.inc(i), U32.inc(j)))} : List<&2, U32>}:
  match i:
    case U32{_}: {==}

def cases.numbers.range(cs: Sh.Code, +i: Nat, +j: U32, hcs: {CodeOk(cs, True{}) == True{} : Bool}) ->
  {Va.Case.numbers(Tt.Cases.list(cs, U.U(i), j)) == Range(Cases.len(cs), i) : List<&2, U32>}:
  match cs hcs:
    case Sh.Code.end{} _: {==}
    case Sh.Code.case{+a, +rest} +h0:
      %Equal.sym(List<&2, U32>, Va.Case.numbers(Tt.Cases.list(Sh.Code.case{a, rest}, U.U(i), j)),
        Con{U.U(i), Va.Case.numbers(Tt.Cases.list(rest, U.U(1n+i), U32.inc(j)))}, cases.list.head(a, rest, U.U(i), j)) :
        {_ == Con{U.U(i), Range(Cases.len(rest), 1n+i)} : List<&2, U32>}
      %cases.numbers.range(rest, 1n+i, U32.inc(j), K.and.r(CodeOk(a, False{}), CodeOk(rest, True{}), h0)) :
        {Con{U.U(i), Va.Case.numbers(Tt.Cases.list(rest, U.U(1n+i), U32.inc(j)))} == Con{U.U(i), _} : List<&2, U32>}
      {==}
    case Sh.Code.set{v, e, d} h: K.ff({Va.Case.numbers(Tt.Cases.list(Sh.Code.set{v, e, d}, U.U(i), j)) == Range(Cases.len(Sh.Code.set{v, e, d}), i) : List<&2, U32>}, h)
    case Sh.Code.put{b, ix, e, d} h: K.ff({Va.Case.numbers(Tt.Cases.list(Sh.Code.put{b, ix, e, d}, U.U(i), j)) == Range(Cases.len(Sh.Code.put{b, ix, e, d}), i) : List<&2, U32>}, h)
    case Sh.Code.if{t, a, b, d} h: K.ff({Va.Case.numbers(Tt.Cases.list(Sh.Code.if{t, a, b, d}, U.U(i), j)) == Range(Cases.len(Sh.Code.if{t, a, b, d}), i) : List<&2, U32>}, h)
    case Sh.Code.switch{e, c2, d} h: K.ff({Va.Case.numbers(Tt.Cases.list(Sh.Code.switch{e, c2, d}, U.U(i), j)) == Range(Cases.len(Sh.Code.switch{e, c2, d}), i) : List<&2, U32>}, h)

def cases.targets.range(cs: Sh.Code, +i: U32, +j: Nat, hcs: {CodeOk(cs, True{}) == True{} : Bool}) ->
  {Va.Case.targets(Tt.Cases.list(cs, i, U.U(j))) == Range(Cases.len(cs), 1n+j) : List<&2, U32>}:
  match cs hcs:
    case Sh.Code.end{} _: {==}
    case Sh.Code.case{+a, +rest} +h0:
      %Equal.sym(List<&2, U32>, Va.Case.targets(Tt.Cases.list(Sh.Code.case{a, rest}, i, U.U(j))),
        Con{U.U(1n+j), Va.Case.targets(Tt.Cases.list(rest, U32.inc(i), U.U(1n+j)))}, cases.list.targets.head(a, rest, i, U.U(j))) :
        {_ == Con{U.U(1n+j), Range(Cases.len(rest), 2n+j)} : List<&2, U32>}
      %cases.targets.range(rest, U32.inc(i), 1n+j, K.and.r(CodeOk(a, False{}), CodeOk(rest, True{}), h0)) :
        {Con{U.U(1n+j), Va.Case.targets(Tt.Cases.list(rest, U32.inc(i), U.U(1n+j)))} == Con{U.U(1n+j), _} : List<&2, U32>}
      {==}
    case Sh.Code.set{v, e, d} h: K.ff({Va.Case.targets(Tt.Cases.list(Sh.Code.set{v, e, d}, i, U.U(j))) == Range(Cases.len(Sh.Code.set{v, e, d}), 1n+j) : List<&2, U32>}, h)
    case Sh.Code.put{b, ix, e, d} h: K.ff({Va.Case.targets(Tt.Cases.list(Sh.Code.put{b, ix, e, d}, i, U.U(j))) == Range(Cases.len(Sh.Code.put{b, ix, e, d}), 1n+j) : List<&2, U32>}, h)
    case Sh.Code.if{t, a, b, d} h: K.ff({Va.Case.targets(Tt.Cases.list(Sh.Code.if{t, a, b, d}, i, U.U(j))) == Range(Cases.len(Sh.Code.if{t, a, b, d}), 1n+j) : List<&2, U32>}, h)
    case Sh.Code.switch{e, c2, d} h: K.ff({Va.Case.targets(Tt.Cases.list(Sh.Code.switch{e, c2, d}, i, U.U(j))) == Range(Cases.len(Sh.Code.switch{e, c2, d}), 1n+j) : List<&2, U32>}, h)

def range.not.one(len: Nat, +lo: Nat, hne: {Bool.not(Nat.is_eq(len, 0n)) == True{} : Bool}) ->
  {Bool.not(Va.Numbers.is_one_at_most(Range(1n+len, lo))) == True{} : Bool}:
  match len hne:
    case 0n h: K.ff({False{} == True{} : Bool}, h)
    case 1n+_ _: {==}

def edges.to.add(+b: U32, +to: U32, +es: List<&2, Va.Edge>, hne: {U32.is_eq(to, 120) == False{} : Bool}, he: {Va.Edges.to(es, 120) == Nil{} : List<&2, U32>}) ->
  {Va.Edges.to(Con{Va.Edge{b, to}, es}, 120) == Nil{} : List<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(to, 120), False{}, hne) : {Va.Numbers.con(Bool.not(_), b, Va.Edges.to(es, 120)) == Nil{} : List<&2, U32>}
  he

def edges.to.range(len: Nat, +b: U32, +lo: Nat, +es: List<&2, Va.Edge>,
  +hf: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}, +hgt: {Nat.is_lt(120n, lo) == True{} : Bool},
  +he: {Va.Edges.to(es, 120) == Nil{} : List<&2, U32>}) ->
  {Va.Edges.to(Va.Edges.from(b, Range(len, lo), es), 120) == Nil{} : List<&2, U32>}:
  match len:
    case 0n: he
    case 1n++p:
      +hf2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; hf)
      edges.to.add(b, U.U(lo), Va.Edges.from(b, Range(p, 1n+lo), es), u32.ne.of.gt(lo, 120n, fits.a(lo, 1n+p, hf), {==}, hgt),
        edges.to.range(p, b, 1n+lo, es, hf2, K.lt.succ(120n, lo, hgt), he))

def OpenOk(open: List<&2, Va.Open>, cut: Nat) -> Data:
  K.P2({Va.Open.turned(open) == None{} : Maybe<&2, Va.Edge>}, AllLt(Va.Open.loop_exits(open), cut))

def open.ok.mono(+open: List<&2, Va.Open>, +c1: Nat, +c2: Nat, +hle: {Nat.is_le(c1, c2) == True{} : Bool}, ok: OpenOk(open, c1)) -> OpenOk(open, c2):
  match ok:
    case Tuple{ht, al}: (ht, all.lt.mono(Va.Open.loop_exits(open), c1, c2, hle, al))

def TailValid(t: Tt.Tail, open: List<&2, Va.Open>, next: Maybe<&2, U32>) -> Data:
  match t:
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.branch{tgt}}:
      K.P2({U32.is_eq(tgt, 120) == False{} : Bool},
           {Va.Term.end_plain(Sx.Term.branch{tgt}, open) == Some{Va.Ended{open, next}} : Maybe<&2, Va.Ended>})
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.leave{}}:
      {Va.Term.end_plain(Sx.Term.leave{}, open) == Some{Va.Ended{open, next}} : Maybe<&2, Va.Ended>}
    case _: Empty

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
    case _ False{}: {==}
    case None{} True{}: {==}
    case Some{Va.Ended{_, _}} True{}: {==}

def walk.end.walk_irrel(+blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +next: Maybe<&2, U32>, +vs: Tr.Tree<Sx.Ty>,
  +open1: List<&2, Va.Open>, +vs1: Tr.Tree<Sx.Ty>, +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>,
  mvs: Maybe<&2, Tr.Tree<Sx.Ty>>, +b: U32, +mg: Sx.Merge, +tm: Sx.Term, +f0: Sx.Fun) ->
  {Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, next, vs, ends, es}, open1, mvs, b, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) ==
   Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open1, None{}, vs1, ends, es}, open1, mvs, b, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>}:
  match mvs:
    case None{}: {==}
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
  (vs2, (ends2, (es2, (bv2, (he2, eq))))) = h
  k(vs2)(ends2)(es2)(bv2)(he2)(eq)

def walk.from_body.step(+blk: U32, +c1: List<&2, Sx.Ins>, +c2: List<&2, Sx.Ins>, +mg: Sx.Merge, +tm: Sx.Term,
  +blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +vs1: Tr.Tree<Sx.Ty>, +vs2: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +f0: Sx.Fun,
  h: {Va.Block.types(c1, True{}, False{}, vs1, Known0(f0), 0) == Va.Block.types(c2, True{}, False{}, vs2, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}) ->
  {Walk.from_body(blk, Tt.Tail{c1, mg, tm}, blocks, open, vs1, ends, es, f0) ==
   Walk.from_body(blk, Tt.Tail{c2, mg, tm}, blocks, open, vs2, ends, es, f0) : Maybe<&2, Va.Walk>}:
  %Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(c1, True{}, False{}, vs1, Known0(f0), 0), Va.Block.types(c2, True{}, False{}, vs2, Known0(f0), 0), h) :
    {Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs1, ends, es}, open, _, blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) ==
     Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs2, ends, es}, open, Va.Block.types(c2, True{}, False{}, vs2, Known0(f0), 0), blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>}
  walk.end.walk_irrel(blocks, open, None{}, vs1, open, vs2, ends, es, Va.Block.types(c2, True{}, False{}, vs2, Known0(f0), 0), blk, mg, tm, f0)

def walk.from_body.exp(+blk: U32, +e: Sh.Exp, +n: Nat, body: Tt.Tail, +blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +vs: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +f0: Sx.Fun,
  +he: {ExpOk(e) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(n, Exp.size(e))) == True{} : Bool}, +h120: {Nat.is_le(120n, n) == True{} : Bool}, +bv: BaseVs(vs)) ->
  {Walk.from_body(blk, Tt.Tail.exp(e, Ks.Ids0(), U.U(n), body), blocks, open, vs, ends, es, f0) ==
   Walk.from_body(blk, body, blocks, open, VsTree.exp(e, n, vs), ends, es, f0) : Maybe<&2, Va.Walk>}:
  match body:
    case Tt.Tail{+code, +mg, +tm}:
      walk.from_body.step(blk, Tt.Exp.ins(e, Ks.Ids0(), U.U(n), code), code, mg, tm, blocks, open, vs, VsTree.exp(e, n, vs), ends, es, f0,
        block.types.exp(e, n, code, vs, f0, he, fh, h120, bv))

def walk.from_body.store(is_buf: Bool, +blk: U32, +p: U32, +x: U32, body: Tt.Tail, +blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +vs: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +f0: Sx.Fun,
  +hp: {Tr.Tree.get(Sx.Ty, vs, p) == Some{Bool.pick(Sx.Ty, is_buf, Tt.Ty.to_word(), Tt.Ty.to_var())} : Maybe<&2, Sx.Ty>},
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Walk.from_body(blk, Tt.Tail.con(Sx.Ins.store{p, x, is_buf}, body), blocks, open, vs, ends, es, f0) ==
   Walk.from_body(blk, body, blocks, open, vs, ends, es, f0) : Maybe<&2, Va.Walk>}:
  match is_buf body hp:
    case False{} Tt.Tail{+code, +mg, +tm} +hp0:
      walk.from_body.step(blk, Con{Sx.Ins.store{p, x, False{}}, code}, code, mg, tm, blocks, open, vs, vs, ends, es, f0,
        block.types.store.var(p, x, False{}, code, vs, f0, hp0, hx))
    case True{} Tt.Tail{+code, +mg, +tm} +hp1:
      walk.from_body.step(blk, Con{Sx.Ins.store{p, x, True{}}, code}, code, mg, tm, blocks, open, vs, vs, ends, es, f0,
        block.types.store.buf(p, x, code, vs, f0, hp1, hx))

def walk.from_body.place(+blk: U32, +b: U32, +ix: U32, +p: U32, body: Tt.Tail, +blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +vs: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +f0: Sx.Fun,
  +hbuf: {Tr.Tree.get(Sx.Ty, vs, U32.add(14, b)) == Some{Ty.to_buf()} : Maybe<&2, Sx.Ty>},
  +h0: {Tr.Tree.get(Sx.Ty, vs, 18) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>},
  +hi: {Tr.Tree.get(Sx.Ty, vs, ix) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Walk.from_body(blk, Tt.Tail.con(Tt.Place.ins(b, ix, Ks.Ids0(), p), body), blocks, open, vs, ends, es, f0) ==
   Walk.from_body(blk, body, blocks, open, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), ends, es, f0) : Maybe<&2, Va.Walk>}:
  match body:
    case Tt.Tail{+code, +mg, +tm}:
      walk.from_body.step(blk, Con{Tt.Place.ins(b, ix, Ks.Ids0(), p), code}, code, mg, tm, blocks, open, vs, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), ends, es, f0,
        block.types.place(b, ix, p, code, vs, f0, hbuf, h0, hi))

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
    case Tt.Tail{Con{i1, is1}, m1, t1} emp: Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Con{i1, is1}, m1, t1}, rest, open, vs, ends, es, f0)), emp)
    case Tt.Tail{Nil{}, Sx.Merge.selection{m1}, t1} emp: Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.selection{m1}, t1}, rest, open, vs, ends, es, f0)), emp)
    case Tt.Tail{Nil{}, Sx.Merge.loop{m1, c1}, t1} emp: Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.loop{m1, c1}, t1}, rest, open, vs, ends, es, f0)), emp)
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.cond{c1, a1, b1}} emp: Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.cond{c1, a1, b1}}, rest, open, vs, ends, es, f0)), emp)
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.switch{v1, d1, cs1}} emp: Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.switch{v1, d1, cs1}}, rest, open, vs, ends, es, f0)), emp)
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.return_value{v1}} emp: Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.return_value{v1}}, rest, open, vs, ends, es, f0)), emp)
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.unreachable{}} emp: Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.unreachable{}}, rest, open, vs, ends, es, f0)), emp)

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
      +hwout : {Va.Numbers.without(Con{U.U(l), Va.Open.loop_exits(open)}, [U.U(1n+l), U.U(2n+l)]) == [U.U(1n+l), U.U(2n+l)] : List<&2, U32>} =
        (%Equal.sym(List<&2, U32>, Va.Numbers.less([U.U(1n+l), U.U(2n+l)], U.U(l)), [U.U(1n+l), U.U(2n+l)],
           numbers.less.pair.gt(1n+l, 2n+l, l, fl1, fl2, fl, Rw.nat.lt.succ(l), K.lt.succ(l, 1n+l, Rw.nat.lt.succ(l)))) :
           {Va.Numbers.without(Va.Open.loop_exits(open), _) == [U.U(1n+l), U.U(2n+l)] : List<&2, U32>};
         numbers.without.pair.gt(Va.Open.loop_exits(open), l, 1n+l, 2n+l, fl1, fl2, al, le.s(l), le.k(2n, l)))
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
         %Equal.sym(Bool, U32.is_eq(U.U(l), U.U(blk)), False{}, u32.ne.of.gt(l, blk, fl, fblk, hblk)) :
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
      %Equal.sym(Maybe<&2, Va.Walk>, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{v3}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Tt.Ty.void()),
        Some{Va.Walk{op_2, None{}, v3, ends1, es1}}, hend) :
        {Va.Walk.go(Con{Tt.Tail.block(U.U(1n+l), body_a), blks_a}, _, False{}, Known0(f0), 0, Tt.Ty.void()) ==
         Walk.from_body(U.U(1n+l), body_a, blks_a, op_1, v3, ends1, es1, f0) : Maybe<&2, Va.Walk>}
      walk.step.begin(U.U(1n+l), body_a, blks_a, op_2, None{}, v3, ends1, es1, op_1, v3, f0, hbeg)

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
  +hdist_n : {Va.Numbers.are_distinct(Va.Case.numbers(Tt.Cases.list(cs, 0, U.U(l)))) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, Va.Case.numbers(Tt.Cases.list(cs, 0, U.U(l))), Range(Cases.len(cs), 0n), cases.numbers.range(cs, 0n, U.U(l), hcs)) :
       {Va.Numbers.are_distinct(_) == True{} : Bool};
     numbers.distinct.range(Cases.len(cs), 0n, N.fits.le(32n, Cases.len(cs), Nat.add(1n+l, Cases.len(cs)), nat.add.le.r(1n+l, Cases.len(cs)), fna)))
  +htgts : {Va.Term.targets(tm) == Range(1n+Cases.len(cs), l) : List<&2, U32>} =
    (%Equal.sym(List<&2, U32>, Va.Case.targets(Tt.Cases.list(cs, 0, U.U(l))), Range(Cases.len(cs), 1n+l), cases.targets.range(cs, 0, l, hcs)) :
       {Va.Numbers.once(Con{U.U(l), _}) == Range(1n+Cases.len(cs), l) : List<&2, U32>};
     numbers.once.range(1n+Cases.len(cs), l, fr_l))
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
     %Equal.sym(Bool, Va.Numbers.are_distinct(Range(1n+Cases.len(cs), l)), True{}, numbers.distinct.range(1n+Cases.len(cs), l, fr_l)) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>, Bool.and(Bool.and(_, Bool.not(Va.Numbers.is_one_at_most(Range(1n+Cases.len(cs), l)))), Bool.not(U32.is_eq(U.U(l), U.U(blk)))),
         Some{Va.Ended{Con{Va.Open.choice{U.U(l), Va.Numbers.without([U.U(l)], Range(1n+Cases.len(cs), l)), ve}, open}, None{}}}, None{}),
         Va.Walk{open, None{}, vs, ends, es}, U.U(blk), ve, Range(1n+Cases.len(cs), l)) == Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, Bool.not(Va.Numbers.is_one_at_most(Range(1n+Cases.len(cs), l))), True{}, range.not.one(Cases.len(cs), l, hne)) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>, Bool.and(_, Bool.not(U32.is_eq(U.U(l), U.U(blk)))),
         Some{Va.Ended{Con{Va.Open.choice{U.U(l), Va.Numbers.without([U.U(l)], Range(1n+Cases.len(cs), l)), ve}, open}, None{}}}, None{}),
         Va.Walk{open, None{}, vs, ends, es}, U.U(blk), ve, Range(1n+Cases.len(cs), l)) == Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, U32.is_eq(U.U(l), U.U(blk)), False{}, u32.ne.of.gt(l, blk, fl, fblk, hblk)) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>, Bool.not(_),
         Some{Va.Ended{Con{Va.Open.choice{U.U(l), Va.Numbers.without([U.U(l)], Range(1n+Cases.len(cs), l)), ve}, open}, None{}}}, None{}),
         Va.Walk{open, None{}, vs, ends, es}, U.U(blk), ve, Range(1n+Cases.len(cs), l)) == Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(List<&2, U32>, Va.Numbers.without([U.U(l)], Range(1n+Cases.len(cs), l)), Range(Cases.len(cs), 1n+l), hwout) :
      {Some{Va.Walk{Con{Va.Open.choice{U.U(l), _, ve}, open}, None{}, ve, ends1, es1}} == Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>}; {==})
  %Equal.sym(Maybe<&2, Va.Walk>, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{ve}, U.U(blk), Sx.Merge.selection{U.U(l)}, tm, Tt.Ty.void()),
    Some{Va.Walk{op_cs, None{}, ve, ends1, es1}}, hend) :
    {Va.Walk.go(r_cs, _, False{}, Known0(f0), 0, Tt.Ty.void()) == Va.Walk.go(r_cs, Some{Va.Walk{op_cs, None{}, ve, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>}
  {==}

def WalkPre(is_case: Bool, c: Sh.Code, n: Nat, m: U32, j: Nat, tail: Tt.Tail, blk: Nat, open: List<&2, Va.Open>, out_next: Maybe<&2, U32>, vs_sw: Tr.Tree<Sx.Ty>) -> Data:
  match is_case:
    case False{}: K.P2({Nat.is_lt(blk, n) == True{} : Bool}, TailValid(tail, open, out_next))
    case True{}: K.P2({Nat.is_le(Nat.add(1n+j, Cases.len(c)), n) == True{} : Bool}, K.P2({U32.is_eq(m, 120) == False{} : Bool}, BaseVs(vs_sw)))

def Blks.if(+a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +m: U32, +j: U32, +tail: Tt.Tail, +rest: List<&2, Sx.Block>,
  +l: U32, +l1: U32, +l2: U32, +na: U32, +nb: U32, +nd: U32) -> List<&2, Sx.Block>:
  Con{Tt.Tail.block(l1, Tt.Code.body(a, Ks.Ids0(), na, Tt.Tail.goto(l))),
    Tt.Code.blocks(a, Ks.Ids0(), na, m, j, Tt.Tail.goto(l),
      Con{Tt.Tail.block(l2, Tt.Code.body(b, Ks.Ids0(), nb, Tt.Tail.goto(l))),
        Tt.Code.blocks(b, Ks.Ids0(), nb, m, j, Tt.Tail.goto(l),
          Con{Tt.Tail.block(l, Tt.Code.body(d, Ks.Ids0(), nd, tail)),
              Tt.Code.blocks(d, Ks.Ids0(), nd, m, j, tail, rest)})})}

def Body.if(+e: Sh.Exp, +n: Nat, +l: U32, +l1: U32, +l2: U32, +l3: U32) -> Tt.Tail:
  Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), l3)]),
    Sx.Merge.selection{l}, Sx.Term.cond{l3, l1, l2}}

def Blks.sw(+cs: Sh.Code, +d: Sh.Code, +m: U32, +j: U32, +tail: Tt.Tail, +rest: List<&2, Sx.Block>, +l: U32, +na: U32, +nd: U32) -> List<&2, Sx.Block>:
  Tt.Code.blocks(cs, Ks.Ids0(), na, l, l, tail,
    Con{Tt.Tail.block(l, Tt.Code.body(d, Ks.Ids0(), nd, tail)),
        Tt.Code.blocks(d, Ks.Ids0(), nd, m, j, tail, rest)})

def walk.step.choice.done(+l: U32, +body_d: Tt.Tail, +blks_d: List<&2, Sx.Block>, +open: List<&2, Va.Open>,
  +v: Tr.Tree<Sx.Ty>, +vs: Tr.Tree<Sx.Ty>, +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +f0: Sx.Fun) ->
  {Va.Walk.go(Con{Tt.Tail.block(l, body_d), blks_d}, Some{Va.Walk{Con{Va.Open.choice{l, Nil{}, v}, open}, None{}, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void()) ==
   Walk.from_body(l, body_d, blks_d, open, v, ends, es, f0) : Maybe<&2, Va.Walk>}:
  walk.step.begin(l, body_d, blks_d, Con{Va.Open.choice{l, Nil{}, v}, open}, None{}, vs, ends, es, open, v, f0,
    (%Equal.sym(Bool, U32.is_eq(l, l), True{}, u32.eq.refl(l)) :
      {Bool.pick(Maybe<&2, Va.Begun>, _, Some{Va.Begun{open, v}}, None{}) == Some{Va.Begun{open, v}} : Maybe<&2, Va.Begun>}; {==}))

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
      +fne = fits.a(ne, Code.size(d), fhd)
      +h120_n = K.le.trans(120n, 121n, n, {==}, h121)
      +ve = VsTree.exp(e, n, vs)
      +bve = base.vs.exp(e, n, vs, fne, h120_n, bv)
      +body_d = Tt.Code.body(d, Ks.Ids0(), U.U(ne), tail)
      +blks_d = Tt.Code.blocks(d, Ks.Ids0(), U.U(ne), m, U.U(j), tail, rest)
      +b_st = Tt.Tail.con(Sx.Ins.store{Sh.Ids.var(Ks.Ids0(), v), Tt.Exp.id(e, Ks.Ids0(), U.U(n)), False{}}, body_d)
      %Equal.sym(U32, Tt.Exp.next(e, U.U(n)), U.U(ne), exp.next.size(e, n)) :
        WalkRes(rest, open, out_next, f0, Walk.from_body(U.U(blk), Tt.Tail.exp(e, Ks.Ids0(), U.U(n), Tt.Tail.con(Sx.Ins.store{Sh.Ids.var(Ks.Ids0(), v), Tt.Exp.id(e, Ks.Ids0(), U.U(n)), False{}}, Tt.Code.body(d, Ks.Ids0(), _, tail))), Tt.Code.blocks(d, Ks.Ids0(), _, m, U.U(j), tail, rest), open, vs, ends, es, f0))
      %Equal.sym(Maybe<&2, Va.Walk>, Walk.from_body(U.U(blk), Tt.Tail.exp(e, Ks.Ids0(), U.U(n), b_st), blks_d, open, vs, ends, es, f0),
        Walk.from_body(U.U(blk), b_st, blks_d, open, ve, ends, es, f0), walk.from_body.exp(U.U(blk), e, n, b_st, blks_d, open, vs, ends, es, f0, he_ok, fne, h120_n, bv)) : WalkRes(rest, open, out_next, f0, _)
      %Equal.sym(Maybe<&2, Va.Walk>, Walk.from_body(U.U(blk), b_st, blks_d, open, ve, ends, es, f0),
        Walk.from_body(U.U(blk), body_d, blks_d, open, ve, ends, es, f0), walk.from_body.store(False{}, U.U(blk), Sh.Ids.var(Ks.Ids0(), v), Tt.Exp.id(e, Ks.Ids0(), U.U(n)), body_d, blks_d, open, ve, ends, es, f0, base.vs.var(ve, v, hv, bve), vs.exp.id(e, n, vs, he_ok, bv))) : WalkRes(rest, open, out_next, f0, _)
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
      +fhd : {N.fits(32n, Nat.add(1n+p, Code.size(d))) == True{} : Bool} = (%eq.put(n, Exp.size(i), Exp.size(e), Code.size(d)) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fp = fits.p(p, fits.a(1n+p, Code.size(d), fhd))
      +fni = fits.a(ni, Exp.size(e), fp)
      +h120_n = K.le.trans(120n, 121n, n, {==}, h121)
      +h120_ni = K.le.trans(120n, n, ni, h120_n, K.le.add(n, Exp.size(i)))
      +vi = VsTree.exp(i, n, vs)
      +bvi = base.vs.exp(i, n, vs, fni, h120_n, bv)
      +ve = VsTree.exp(e, ni, vi)
      +bve = base.vs.exp(e, ni, vi, fp, h120_ni, bvi)
      +vp = Tr.Tree.set(Sx.Ty, ve, U.U(p), Tt.Ty.to_word())
      +bvp = base.vs.set(ve, p, Tt.Ty.to_word(), fp, K.le.trans(120n, ni, p, h120_ni, K.le.add(ni, Exp.size(e))), bve)
      +ke = Exp.id_nat(e, ni)
      +hke = exp.id.lt(e, ni, he_ok, h120_ni)
      +he_vp : {Tr.Tree.get(Sx.Ty, vp, Tt.Exp.id(e, Ks.Ids0(), U.U(ni))) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>} =
        (%Equal.sym(U32, Tt.Exp.id(e, Ks.Ids0(), U.U(ni)), U.U(ke), exp.id.nat(e, ni)) : {Tr.Tree.get(Sx.Ty, vp, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>};
         vs.set.below(ve, p, Tt.Ty.to_word(), ke, Some{Tt.Ty.word()}, fp, N.fits.le(32n, ke, p, K.lt.weak(ke, p, hke), fp), hke,
           (%exp.id.nat(e, ni) : {Tr.Tree.get(Sx.Ty, ve, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}; vs.exp.id(e, ni, vi, he_ok, bvi))))
      +body_d = Tt.Code.body(d, Ks.Ids0(), U.U(1n+p), tail)
      +blks_d = Tt.Code.blocks(d, Ks.Ids0(), U.U(1n+p), m, U.U(j), tail, rest)
      +b_st = Tt.Tail.con(Sx.Ins.store{U.U(p), Tt.Exp.id(e, Ks.Ids0(), U.U(ni)), True{}}, body_d)
      +b_pl = Tt.Tail.con(Tt.Place.ins(b, Tt.Exp.id(i, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(p)), b_st)
      +b_e = Tt.Tail.exp(e, Ks.Ids0(), U.U(ni), b_pl)
      +hn_p1 = K.le.trans(n, ni, 1n+p, K.le.add(n, Exp.size(i)), K.le.succ(ni, p, K.le.add(ni, Exp.size(e))))
      %Equal.sym(U32, Tt.Exp.next(i, U.U(n)), U.U(ni), exp.next.size(i, n)) :
        WalkRes(rest, open, out_next, f0, Walk.from_body(U.U(blk), Tt.Tail.exp(i, Ks.Ids0(), U.U(n), Tt.Tail.exp(e, Ks.Ids0(), _,
          Tt.Tail.con(Tt.Place.ins(b, Tt.Exp.id(i, Ks.Ids0(), U.U(n)), Ks.Ids0(), Tt.Exp.next(e, _)),
            Tt.Tail.con(Sx.Ins.store{Tt.Exp.next(e, _), Tt.Exp.id(e, Ks.Ids0(), _), True{}}, Tt.Code.body(d, Ks.Ids0(), U32.inc(Tt.Exp.next(e, _)), tail))))),
          Tt.Code.blocks(d, Ks.Ids0(), U32.inc(Tt.Exp.next(e, _)), m, U.U(j), tail, rest), open, vs, ends, es, f0))
      %Equal.sym(U32, Tt.Exp.next(e, U.U(ni)), U.U(p), exp.next.size(e, ni)) :
        WalkRes(rest, open, out_next, f0, Walk.from_body(U.U(blk), Tt.Tail.exp(i, Ks.Ids0(), U.U(n), Tt.Tail.exp(e, Ks.Ids0(), U.U(ni),
          Tt.Tail.con(Tt.Place.ins(b, Tt.Exp.id(i, Ks.Ids0(), U.U(n)), Ks.Ids0(), _),
            Tt.Tail.con(Sx.Ins.store{_, Tt.Exp.id(e, Ks.Ids0(), U.U(ni)), True{}}, Tt.Code.body(d, Ks.Ids0(), U32.inc(_), tail))))),
          Tt.Code.blocks(d, Ks.Ids0(), U32.inc(_), m, U.U(j), tail, rest), open, vs, ends, es, f0))
      %Equal.sym(Maybe<&2, Va.Walk>, Walk.from_body(U.U(blk), Tt.Tail.exp(i, Ks.Ids0(), U.U(n), b_e), blks_d, open, vs, ends, es, f0),
        Walk.from_body(U.U(blk), b_e, blks_d, open, vi, ends, es, f0), walk.from_body.exp(U.U(blk), i, n, b_e, blks_d, open, vs, ends, es, f0, hi, fni, h120_n, bv)) : WalkRes(rest, open, out_next, f0, _)
      %Equal.sym(Maybe<&2, Va.Walk>, Walk.from_body(U.U(blk), b_e, blks_d, open, vi, ends, es, f0),
        Walk.from_body(U.U(blk), b_pl, blks_d, open, ve, ends, es, f0), walk.from_body.exp(U.U(blk), e, ni, b_pl, blks_d, open, vi, ends, es, f0, he_ok, fp, h120_ni, bvi)) : WalkRes(rest, open, out_next, f0, _)
      %Equal.sym(Maybe<&2, Va.Walk>, Walk.from_body(U.U(blk), b_pl, blks_d, open, ve, ends, es, f0),
        Walk.from_body(U.U(blk), b_st, blks_d, open, vp, ends, es, f0), walk.from_body.place(U.U(blk), b, Tt.Exp.id(i, Ks.Ids0(), U.U(n)), U.U(p), b_st, blks_d, open, ve, ends, es, f0, base.vs.buf(ve, b, hb, bve), base.vs.zero(ve, bve), vs.exp.id.after(i, n, vs, e, hi, h120_n, fni, fp, bv))) : WalkRes(rest, open, out_next, f0, _)
      %Equal.sym(Maybe<&2, Va.Walk>, Walk.from_body(U.U(blk), b_st, blks_d, open, vp, ends, es, f0),
        Walk.from_body(U.U(blk), body_d, blks_d, open, vp, ends, es, f0), walk.from_body.store(True{}, U.U(blk), U.U(p), Tt.Exp.id(e, Ks.Ids0(), U.U(ni)), body_d, blks_d, open, vp, ends, es, f0, T.set(Sx.Ty, U.U(p), Tt.Ty.to_word(), ve), he_vp)) : WalkRes(rest, open, out_next, f0, _)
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
      +fhd : {N.fits(32n, Nat.add(nd, Code.size(d))) == True{} : Bool} = (%eq.k.op(4n, n, Exp.size(e), Code.size(a), Code.size(b), Code.size(d)) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fnd = fits.a(nd, Code.size(d), fhd)
      +fnb = fits.a(nb, Code.size(b), fnd)
      +fna = fits.a(na, Code.size(a), fnb)
      +fl3 = fits.p(3n+l, fna)
      +fl2 = fits.p(2n+l, fl3)
      +fl1 = fits.p(1n+l, fl2)
      +fl = fits.p(l, fl1)
      +fblk = N.fits.le(32n, blk, l, K.lt.weak(blk, l, K.lt.le.lt(blk, n, l, hblk, K.le.add(n, Exp.size(e)))), fl)
      +h120_n = K.le.trans(120n, 121n, n, {==}, h121)
      +h121_l = K.le.trans(121n, n, l, h121, K.le.add(n, Exp.size(e)))
      +h120_l = K.le.trans(120n, 121n, l, {==}, h121_l)
      +h121_na = K.le.trans(121n, l, na, h121_l, le.k(4n, l))
      +h121_nb = K.le.trans(121n, na, nb, h121_na, K.le.add(na, Code.size(a)))
      +h121_nd = K.le.trans(121n, nb, nd, h121_nb, K.le.add(nb, Code.size(b)))
      +ve = VsTree.exp(e, n, vs)
      +bve = base.vs.exp(e, n, vs, fl, h120_n, bv)
      +v3 = Tr.Tree.set(Sx.Ty, ve, U.U(3n+l), Tt.Ty.bool())
      +bv3 = base.vs.set(ve, 3n+l, Tt.Ty.bool(), fl3, K.le.trans(120n, l, 3n+l, h120_l, le.k(3n, l)), bve)
      +blks_d = Tt.Code.blocks(d, Ks.Ids0(), U.U(nd), m, U.U(j), tail, rest)
      +r_d : List<&2, Sx.Block> = Con{Tt.Tail.block(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail)), blks_d}
      +blks_b = Tt.Code.blocks(b, Ks.Ids0(), U.U(nb), m, U.U(j), Tt.Tail.goto(U.U(l)), r_d)
      +r_b : List<&2, Sx.Block> = Con{Tt.Tail.block(U.U(2n+l), Tt.Code.body(b, Ks.Ids0(), U.U(nb), Tt.Tail.goto(U.U(l)))), blks_b}
      +blks_a = Tt.Code.blocks(a, Ks.Ids0(), U.U(na), m, U.U(j), Tt.Tail.goto(U.U(l)), r_b)
      +r_a : List<&2, Sx.Block> = Con{Tt.Tail.block(U.U(1n+l), Tt.Code.body(a, Ks.Ids0(), U.U(na), Tt.Tail.goto(U.U(l)))), blks_a}
      +op_1 : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), [U.U(2n+l)], v3}, open}
      +op_0 : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), Nil{}, v3}, open}
      +ends1 = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends, U.U(blk), v3)
      +es1 : List<&2, Va.Edge> = Con{Va.Edge{U.U(blk), U.U(1n+l)}, Con{Va.Edge{U.U(blk), U.U(2n+l)}, es}}
      +he1 = edges.to.add(U.U(blk), U.U(1n+l), Con{Va.Edge{U.U(blk), U.U(2n+l)}, es}, u32.ne.of.gt(1n+l, 120n, fl1, {==}, K.lt.le.lt(120n, l, 1n+l, K.le.lt(120n, l, h121_l), le.s(l))),
        edges.to.add(U.U(blk), U.U(2n+l), es, u32.ne.of.gt(2n+l, 120n, fl2, {==}, K.lt.le.lt(120n, l, 2n+l, K.le.lt(120n, l, h121_l), le.k(2n, l))), he))
      +el = exp.next.size(e, n)
      +enb : {Tt.Code.next(a, U32.add(U.U(l), 4)) == U.U(nb) : U32} =
        (%Equal.sym(U32, U32.add(U.U(l), 4), U.U(na), u32.add4(l)) : {Tt.Code.next(a, _) == U.U(nb) : U32}; code.next.size(a, na))
      +end_e : {Tt.Code.next(b, Tt.Code.next(a, U32.add(U.U(l), 4))) == U.U(nd) : U32} =
        (%Equal.sym(U32, Tt.Code.next(a, U32.add(U.U(l), 4)), U.U(nb), enb) : {Tt.Code.next(b, _) == U.U(nd) : U32}; code.next.size(b, nb))
      +eq_blks : {Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest) == r_a : List<&2, Sx.Block>} =
        (%Equal.sym(U32, Tt.Exp.next(e, U.U(n)), U.U(l), el) : {Blks.if(a, b, d, m, U.U(j), tail, rest, _, U32.add(_, 1), U32.add(_, 2), U32.add(_, 4), Tt.Code.next(a, U32.add(_, 4)), Tt.Code.next(b, Tt.Code.next(a, U32.add(_, 4)))) == r_a : List<&2, Sx.Block>};
         %Equal.sym(U32, Tt.Code.next(b, Tt.Code.next(a, U32.add(U.U(l), 4))), U.U(nd), end_e) : {Blks.if(a, b, d, m, U.U(j), tail, rest, U.U(l), U32.add(U.U(l), 1), U32.add(U.U(l), 2), U32.add(U.U(l), 4), Tt.Code.next(a, U32.add(U.U(l), 4)), _) == r_a : List<&2, Sx.Block>};
         %Equal.sym(U32, Tt.Code.next(a, U32.add(U.U(l), 4)), U.U(nb), enb) : {Blks.if(a, b, d, m, U.U(j), tail, rest, U.U(l), U32.add(U.U(l), 1), U32.add(U.U(l), 2), U32.add(U.U(l), 4), _, U.U(nd)) == r_a : List<&2, Sx.Block>};
         %Equal.sym(U32, U32.add(U.U(l), 4), U.U(na), u32.add4(l)) : {Blks.if(a, b, d, m, U.U(j), tail, rest, U.U(l), U32.add(U.U(l), 1), U32.add(U.U(l), 2), _, U.U(nb), U.U(nd)) == r_a : List<&2, Sx.Block>};
         %Equal.sym(U32, U32.add(U.U(l), 2), U.U(2n+l), u32.add2(l)) : {Blks.if(a, b, d, m, U.U(j), tail, rest, U.U(l), U32.add(U.U(l), 1), _, U.U(na), U.U(nb), U.U(nd)) == r_a : List<&2, Sx.Block>};
         %Equal.sym(U32, U32.add(U.U(l), 1), U.U(1n+l), u32.add1(l)) : {Blks.if(a, b, d, m, U.U(j), tail, rest, U.U(l), _, U.U(2n+l), U.U(na), U.U(nb), U.U(nd)) == r_a : List<&2, Sx.Block>}; {==})
      +eq_body : {Tt.Code.body(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), tail) == Body.if(e, n, U.U(l), U.U(1n+l), U.U(2n+l), U.U(3n+l)) : Tt.Tail} =
        (%Equal.sym(U32, Tt.Exp.next(e, U.U(n)), U.U(l), el) : {Body.if(e, n, _, U32.add(_, 1), U32.add(_, 2), U32.add(_, 3)) == Body.if(e, n, U.U(l), U.U(1n+l), U.U(2n+l), U.U(3n+l)) : Tt.Tail};
         %Equal.sym(U32, U32.add(U.U(l), 3), U.U(3n+l), u32.add3(l)) : {Body.if(e, n, U.U(l), U32.add(U.U(l), 1), U32.add(U.U(l), 2), _) == Body.if(e, n, U.U(l), U.U(1n+l), U.U(2n+l), U.U(3n+l)) : Tt.Tail};
         %Equal.sym(U32, U32.add(U.U(l), 2), U.U(2n+l), u32.add2(l)) : {Body.if(e, n, U.U(l), U32.add(U.U(l), 1), _, U.U(3n+l)) == Body.if(e, n, U.U(l), U.U(1n+l), U.U(2n+l), U.U(3n+l)) : Tt.Tail};
         %Equal.sym(U32, U32.add(U.U(l), 1), U.U(1n+l), u32.add1(l)) : {Body.if(e, n, U.U(l), _, U.U(2n+l), U.U(3n+l)) == Body.if(e, n, U.U(l), U.U(1n+l), U.U(2n+l), U.U(3n+l)) : Tt.Tail}; {==})
      +hbt : {Va.Block.types(Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))]), True{}, False{}, vs, Known0(f0), 0) == Some{v3} : Maybe<&2, Tr.Tree<Sx.Ty>>} =
        (%Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))]), True{}, False{}, vs, Known0(f0), 0),
           Va.Block.types([Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))], True{}, False{}, ve, Known0(f0), 0),
           block.types.exp(e, n, [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))], vs, f0, he_ok, fl, h120_n, bv)) : {_ == Some{v3} : Maybe<&2, Tr.Tree<Sx.Ty>>};
         block.types.test(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), U.U(3n+l), Nil{}, ve, f0, vs.exp.id(e, n, vs, he_ok, bv), base.vs.zero(ve, bve)))
      %Equal.sym(Tt.Tail, Tt.Code.body(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), tail), Body.if(e, n, U.U(l), U.U(1n+l), U.U(2n+l), U.U(3n+l)), eq_body) :
        WalkRes(rest, open, out_next, f0, Walk.from_body(U.U(blk), _, Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0))
      %Equal.sym(List<&2, Sx.Block>, Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), r_a, eq_blks) :
        WalkRes(rest, open, out_next, f0, Walk.from_body(U.U(blk), Body.if(e, n, U.U(l), U.U(1n+l), U.U(2n+l), U.U(3n+l)), _, open, vs, ends, es, f0))
      %Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Exp.ins(e, Ks.Ids0(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Ks.Ids0(), U.U(n)), Ks.Ids0(), U.U(3n+l))]), True{}, False{}, vs, Known0(f0), 0), Some{v3}, hbt) :
        WalkRes(rest, open, out_next, f0, Va.Walk.go(r_a, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, _, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()))
      %Equal.sym(Maybe<&2, Va.Walk>, Va.Walk.go(r_a, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{v3}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Walk.from_body(U.U(1n+l), Tt.Code.body(a, Ks.Ids0(), U.U(na), Tt.Tail.goto(U.U(l))), blks_a, op_1, v3, ends1, es1, f0),
        walk.if.head(blk, l, open, vs, v3, ends, es, blks_a, f0, fl, fl1, fl2, fblk, K.lt.le.lt(blk, n, l, hblk, K.le.add(n, Exp.size(e))),
          open.ok.mono(open, n, l, K.le.add(n, Exp.size(e)), ook), T.set(Sx.Ty, U.U(3n+l), Tt.Ty.bool(), ve), Tt.Code.body(a, Ks.Ids0(), U.U(na), Tt.Tail.goto(U.U(l))))) : WalkRes(rest, open, out_next, f0, _)
      +al0 = K.p2.snd({Va.Open.turned(open) == None{} : Maybe<&2, Va.Edge>}, AllLt(Va.Open.loop_exits(open), n), ook)
      +hn_na = K.le.trans(n, l, na, K.le.add(n, Exp.size(e)), le.k(4n, l))
      +ra_res = walk.code(a, False{}, na, m, j, Tt.Tail.goto(U.U(l)), r_b, 1n+l, op_1, None{}, v3, vs_sw, ends1, es1, f0,
        ha, h121_na, fnb, ({==}, all.lt.mono(Va.Open.loop_exits(open), n, na, hn_na, al0)),
        bv3, he1, (K.lt.le.lt(1n+l, 2n+l, na, Rw.nat.lt.succ(1n+l), le.k(2n, 2n+l)), tail.valid.choice(l, [U.U(2n+l)], v3, open, fl, K.le.lt(120n, l, h121_l))))
      walk.res.bind(r_b, op_1, None{}, f0, Walk.from_body(U.U(1n+l), Tt.Code.body(a, Ks.Ids0(), U.U(na), Tt.Tail.goto(U.U(l))), blks_a, op_1, v3, ends1, es1, f0),
        WalkRes(rest, open, out_next, f0, Walk.from_body(U.U(1n+l), Tt.Code.body(a, Ks.Ids0(), U.U(na), Tt.Tail.goto(U.U(l))), blks_a, op_1, v3, ends1, es1, f0)),
        ra_res,
        +vs_a => +ends_a => +es_a => +bv_a => +he_a => +eq_a =>
          %Equal.sym(Maybe<&2, Va.Walk>, Walk.from_body(U.U(1n+l), Tt.Code.body(a, Ks.Ids0(), U.U(na), Tt.Tail.goto(U.U(l))), blks_a, op_1, v3, ends1, es1, f0),
            Va.Walk.go(r_b, Some{Va.Walk{op_1, None{}, vs_a, ends_a, es_a}}, False{}, Known0(f0), 0, Tt.Ty.void()), eq_a) : WalkRes(rest, open, out_next, f0, _)
          %Equal.sym(Maybe<&2, Va.Walk>, Va.Walk.go(r_b, Some{Va.Walk{op_1, None{}, vs_a, ends_a, es_a}}, False{}, Known0(f0), 0, Tt.Ty.void()),
            Walk.from_body(U.U(2n+l), Tt.Code.body(b, Ks.Ids0(), U.U(nb), Tt.Tail.goto(U.U(l))), blks_b, op_0, v3, ends_a, es_a, f0),
            walk.step.begin(U.U(2n+l), Tt.Code.body(b, Ks.Ids0(), U.U(nb), Tt.Tail.goto(U.U(l))), blks_b, op_1, None{}, vs_a, ends_a, es_a, op_0, v3, f0,
              (%Equal.sym(Bool, U32.is_eq(U.U(2n+l), U.U(2n+l)), True{}, u32.eq.refl(U.U(2n+l))) :
                {Bool.pick(Maybe<&2, Va.Begun>, Bool.or(_, False{}), Some{Va.Begun{Con{Va.Open.choice{U.U(l), Va.Numbers.con(_, U.U(2n+l), Nil{}), v3}, open}, v3}},
                   Bool.pick(Maybe<&2, Va.Begun>, False{}, Some{Va.Begun{open, v3}}, None{})) == Some{Va.Begun{op_0, v3}} : Maybe<&2, Va.Begun>}; {==}))) : WalkRes(rest, open, out_next, f0, _)
          +rb_res = walk.code(b, False{}, nb, m, j, Tt.Tail.goto(U.U(l)), r_d, 2n+l, op_0, None{}, v3, vs_sw, ends_a, es_a, f0,
            hb, h121_nb, fnd, ({==}, all.lt.mono(Va.Open.loop_exits(open), n, nb, K.le.trans(n, na, nb, hn_na, K.le.add(na, Code.size(a))), al0)),
            bv3, he_a, (K.lt.le.lt(2n+l, na, nb, K.lt.le.lt(2n+l, 3n+l, na, Rw.nat.lt.succ(2n+l), le.s(3n+l)), K.le.add(na, Code.size(a))), tail.valid.choice(l, Nil{}, v3, open, fl, K.le.lt(120n, l, h121_l))))
          walk.res.bind(r_d, op_0, None{}, f0, Walk.from_body(U.U(2n+l), Tt.Code.body(b, Ks.Ids0(), U.U(nb), Tt.Tail.goto(U.U(l))), blks_b, op_0, v3, ends_a, es_a, f0),
            WalkRes(rest, open, out_next, f0, Walk.from_body(U.U(2n+l), Tt.Code.body(b, Ks.Ids0(), U.U(nb), Tt.Tail.goto(U.U(l))), blks_b, op_0, v3, ends_a, es_a, f0)),
            rb_res,
            +vs_b => +ends_b => +es_b => +bv_b => +he_b => +eq_b =>
              %Equal.sym(Maybe<&2, Va.Walk>, Walk.from_body(U.U(2n+l), Tt.Code.body(b, Ks.Ids0(), U.U(nb), Tt.Tail.goto(U.U(l))), blks_b, op_0, v3, ends_a, es_a, f0),
                Va.Walk.go(r_d, Some{Va.Walk{op_0, None{}, vs_b, ends_b, es_b}}, False{}, Known0(f0), 0, Tt.Ty.void()), eq_b) : WalkRes(rest, open, out_next, f0, _)
              %Equal.sym(Maybe<&2, Va.Walk>, Va.Walk.go(r_d, Some{Va.Walk{op_0, None{}, vs_b, ends_b, es_b}}, False{}, Known0(f0), 0, Tt.Ty.void()),
                Walk.from_body(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail), blks_d, open, v3, ends_b, es_b, f0),
                walk.step.choice.done(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail), blks_d, open, v3, vs_b, ends_b, es_b, f0)) : WalkRes(rest, open, out_next, f0, _)
              +hl_nd = K.lt.le.lt(l, na, nd, K.lt.le.lt(l, 1n+l, na, Rw.nat.lt.succ(l), le.k(3n, 1n+l)), K.le.trans(na, nb, nd, K.le.add(na, Code.size(a)), K.le.add(nb, Code.size(b))))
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
      +fhd : {N.fits(32n, Nat.add(nd, Code.size(d))) == True{} : Bool} = (%eq.k.op(1n, n, Exp.size(e), Cases.len(cs), Code.size(cs), Code.size(d)) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fnd = fits.a(nd, Code.size(d), fhd)
      +fna = fits.a(na, Code.size(cs), fnd)
      +fl = fits.p(l, fits.a(1n+l, Cases.len(cs), fna))
      +fblk = N.fits.le(32n, blk, l, K.lt.weak(blk, l, K.lt.le.lt(blk, n, l, hblk, K.le.add(n, Exp.size(e)))), fl)
      +h120_n = K.le.trans(120n, 121n, n, {==}, h121)
      +h121_l = K.le.trans(121n, n, l, h121, K.le.add(n, Exp.size(e)))
      +h121_na = K.le.trans(121n, l, na, h121_l, K.le.succ(l, Nat.add(l, Cases.len(cs)), K.le.add(l, Cases.len(cs))))
      +h121_nd = K.le.trans(121n, na, nd, h121_na, K.le.add(na, Code.size(cs)))
      +ve = VsTree.exp(e, n, vs)
      +bve = base.vs.exp(e, n, vs, fl, h120_n, bv)
      +blks_d = Tt.Code.blocks(d, Ks.Ids0(), U.U(nd), m, U.U(j), tail, rest)
      +r_d : List<&2, Sx.Block> = Con{Tt.Tail.block(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail)), blks_d}
      +r_cs = Tt.Code.blocks(cs, Ks.Ids0(), U.U(na), U.U(l), U.U(l), tail, r_d)
      +op_cs : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), Range(Cases.len(cs), 1n+l), ve}, open}
      +op_0 : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), Nil{}, ve}, open}
      +ends1 = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends, U.U(blk), ve)
      +es1 = Va.Edges.from(U.U(blk), Range(1n+Cases.len(cs), l), es)
      +fr_l : {N.fits(32n, Nat.add(l, 1n+Cases.len(cs))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(l, 1n+Cases.len(cs)), na, K.add.succ(l, Cases.len(cs))) : {N.fits(32n, _) == True{} : Bool}; fna)
      +he1 = edges.to.range(1n+Cases.len(cs), U.U(blk), l, es, fr_l, K.le.lt(120n, l, h121_l), he)
      +el = exp.next.size(e, n)
      +ena = cases.count.len(cs, 1n+l)
      +end_e : {Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(U.U(l)))) == U.U(nd) : U32} =
        (%Equal.sym(U32, Tt.Cases.count(cs, U32.inc(U.U(l))), U.U(na), ena) : {Tt.Code.next(cs, _) == U.U(nd) : U32}; code.next.size(cs, na))
      +eq_blks : {Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest) == r_cs : List<&2, Sx.Block>} =
        (%Equal.sym(U32, Tt.Exp.next(e, U.U(n)), U.U(l), el) : {Blks.sw(cs, d, m, U.U(j), tail, rest, _, Tt.Cases.count(cs, U32.inc(_)), Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(_)))) == r_cs : List<&2, Sx.Block>};
         %Equal.sym(U32, Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(U.U(l)))), U.U(nd), end_e) : {Blks.sw(cs, d, m, U.U(j), tail, rest, U.U(l), Tt.Cases.count(cs, U32.inc(U.U(l))), _) == r_cs : List<&2, Sx.Block>};
         %Equal.sym(U32, Tt.Cases.count(cs, U32.inc(U.U(l))), U.U(na), ena) : {Blks.sw(cs, d, m, U.U(j), tail, rest, U.U(l), _, U.U(nd)) == r_cs : List<&2, Sx.Block>}; {==})
      %Equal.sym(List<&2, Sx.Block>, Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), m, U.U(j), tail, rest), r_cs, eq_blks) :
        WalkRes(rest, open, out_next, f0, Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.switch{e, cs, d}, Ks.Ids0(), U.U(n), tail), _, open, vs, ends, es, f0))
      %Equal.sym(U32, Tt.Exp.next(e, U.U(n)), U.U(l), el) :
        WalkRes(rest, open, out_next, f0, Walk.from_body(U.U(blk), Tt.Tail{Tt.Exp.ins(e, Ks.Ids0(), U.U(n), Nil{}), Sx.Merge.selection{_}, Sx.Term.switch{Tt.Exp.id(e, Ks.Ids0(), U.U(n)), _, Tt.Cases.list(cs, 0, _)}}, r_cs, open, vs, ends, es, f0))
      %Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Exp.ins(e, Ks.Ids0(), U.U(n), Nil{}), True{}, False{}, vs, Known0(f0), 0), Some{ve}, block.types.exp(e, n, Nil{}, vs, f0, he_ok, fl, h120_n, bv)) :
        WalkRes(rest, open, out_next, f0, Va.Walk.go(r_cs, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, _, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.switch{Tt.Exp.id(e, Ks.Ids0(), U.U(n)), U.U(l), Tt.Cases.list(cs, 0, U.U(l))}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()))
      %Equal.sym(Maybe<&2, Va.Walk>, Va.Walk.go(r_cs, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{ve}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.switch{Tt.Exp.id(e, Ks.Ids0(), U.U(n)), U.U(l), Tt.Cases.list(cs, 0, U.U(l))}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Va.Walk.go(r_cs, Some{Va.Walk{op_cs, None{}, ve, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()),
        walk.switch.head(blk, l, Tt.Exp.id(e, Ks.Ids0(), U.U(n)), cs, open, vs, ve, ends, es, r_cs, f0, hcs, hne, fl, fna, fr_l, fblk,
          K.lt.le.lt(blk, n, l, hblk, K.le.add(n, Exp.size(e))), K.p2.fst({Va.Open.turned(open) == None{} : Maybe<&2, Va.Edge>}, AllLt(Va.Open.loop_exits(open), n), ook),
          vs.exp.id(e, n, vs, he_ok, bv))) : WalkRes(rest, open, out_next, f0, _)
      +rcs_res = walk.code(cs, True{}, na, U.U(l), l, tail, r_d, blk, open, None{}, ve, ve, ends1, es1, f0,
        hcs, h121_na, fnd, open.ok.mono(open, n, na, K.le.trans(n, l, na, K.le.add(n, Exp.size(e)), K.le.succ(l, Nat.add(l, Cases.len(cs)), K.le.add(l, Cases.len(cs)))), ook),
        bve, he1, (K.le.refl(na), (u32.ne.of.gt(l, 120n, fl, {==}, K.le.lt(120n, l, h121_l)), bve)))
      walk.res.bind(r_d, op_0, None{}, f0, Va.Walk.go(r_cs, Some{Va.Walk{op_cs, None{}, ve, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()),
        WalkRes(rest, open, out_next, f0, Va.Walk.go(r_cs, Some{Va.Walk{op_cs, None{}, ve, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void())),
        rcs_res,
        +vs_cs => +ends_cs => +es_cs => +bv_cs => +he_cs => +eq_cs =>
          %Equal.sym(Maybe<&2, Va.Walk>, Va.Walk.go(r_cs, Some{Va.Walk{op_cs, None{}, ve, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()),
            Va.Walk.go(r_d, Some{Va.Walk{op_0, None{}, vs_cs, ends_cs, es_cs}}, False{}, Known0(f0), 0, Tt.Ty.void()), eq_cs) : WalkRes(rest, open, out_next, f0, _)
          %Equal.sym(Maybe<&2, Va.Walk>, Va.Walk.go(r_d, Some{Va.Walk{op_0, None{}, vs_cs, ends_cs, es_cs}}, False{}, Known0(f0), 0, Tt.Ty.void()),
            Walk.from_body(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail), blks_d, open, ve, ends_cs, es_cs, f0),
            walk.step.choice.done(U.U(l), Tt.Code.body(d, Ks.Ids0(), U.U(nd), tail), blks_d, open, ve, vs_cs, ends_cs, es_cs, f0)) : WalkRes(rest, open, out_next, f0, _)
          +hl_nd = K.lt.le.lt(l, na, nd, K.le.lt(l, na, K.le.add(1n+l, Cases.len(cs))), K.le.add(na, Code.size(cs)))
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
      +fna = fits.a(na, Code.size(cs), fh_cs)
      +hj1 : {Nat.is_le(Nat.add(2n+j, Cases.len(cs)), n) == True{} : Bool} = (%K.add.succ(1n+j, Cases.len(cs)) : {Nat.is_le(_, n) == True{} : Bool}; hj0)
      +hj1_lt : {Nat.is_lt(1n+j, n) == True{} : Bool} = K.le.lt(1n+j, n, K.le.trans(2n+j, Nat.add(2n+j, Cases.len(cs)), n, K.le.add(2n+j, Cases.len(cs)), hj1))
      +fj_end = N.fits.le(32n, Nat.add(2n+j, Cases.len(cs)), n, hj1, fits.a(n, Code.size(a), fna))
      +op_in : List<&2, Va.Open> = Con{Va.Open.choice{m, Con{U.U(1n+j), Range(Cases.len(cs), 2n+j)}, vs_sw}, open}
      +op_a : List<&2, Va.Open> = Con{Va.Open.choice{m, Range(Cases.len(cs), 2n+j), vs_sw}, open}
      +op_0 : List<&2, Va.Open> = Con{Va.Open.choice{m, Nil{}, vs_sw}, open}
      +r_cs = Tt.Code.blocks(cs, Ks.Ids0(), U.U(na), m, U.U(1n+j), tail, rest)
      +blks_a = Tt.Code.blocks(a, Ks.Ids0(), U.U(n), m, U.U(j), Tt.Tail.goto(m), r_cs)
      +eq_beg : {Va.Walk.begin(Va.Walk{op_in, None{}, vs, ends, es}, U.U(1n+j)) == Some{Va.Begun{op_a, vs_sw}} : Maybe<&2, Va.Begun>} =
        (%Equal.sym(Bool, U32.is_eq(U.U(1n+j), U.U(1n+j)), True{}, u32.eq.refl(U.U(1n+j))) :
          {Bool.pick(Maybe<&2, Va.Begun>, Bool.or(_, Va.Numbers.has(Range(Cases.len(cs), 2n+j), U.U(1n+j))),
             Some{Va.Begun{Con{Va.Open.choice{m, Va.Numbers.con(_, U.U(1n+j), Va.Numbers.less(Range(Cases.len(cs), 2n+j), U.U(1n+j))), vs_sw}, open}, vs_sw}},
             Bool.pick(Maybe<&2, Va.Begun>, False{}, Some{Va.Begun{open, vs_sw}}, None{})) == Some{Va.Begun{op_a, vs_sw}} : Maybe<&2, Va.Begun>};
         %Equal.sym(List<&2, U32>, Va.Numbers.less(Range(Cases.len(cs), 2n+j), U.U(1n+j)), Range(Cases.len(cs), 2n+j),
            numbers.less.range(Cases.len(cs), 2n+j, 1n+j, Rw.nat.lt.succ(1n+j), fj_end)) :
          {Some{Va.Begun{Con{Va.Open.choice{m, _, vs_sw}, open}, vs_sw}} == Some{Va.Begun{op_a, vs_sw}} : Maybe<&2, Va.Begun>}; {==})
      %Equal.sym(U32, Tt.Code.next(a, U.U(n)), U.U(na), code.next.size(a, n)) :
        WalkRes(rest, op_0, None{}, f0, Va.Walk.go(Con{Tt.Tail.block(U.U(1n+j), Tt.Code.body(a, Ks.Ids0(), U.U(n), Tt.Tail.goto(m))),
          Tt.Code.blocks(a, Ks.Ids0(), U.U(n), m, U.U(j), Tt.Tail.goto(m), Tt.Code.blocks(cs, Ks.Ids0(), _, m, U.U(1n+j), tail, rest))}, Some{Va.Walk{op_in, None{}, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void()))
      %Equal.sym(Maybe<&2, Va.Walk>, Va.Walk.go(Con{Tt.Tail.block(U.U(1n+j), Tt.Code.body(a, Ks.Ids0(), U.U(n), Tt.Tail.goto(m))), blks_a}, Some{Va.Walk{op_in, None{}, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void()),
        Walk.from_body(U.U(1n+j), Tt.Code.body(a, Ks.Ids0(), U.U(n), Tt.Tail.goto(m)), blks_a, op_a, vs_sw, ends, es, f0),
        walk.step.begin(U.U(1n+j), Tt.Code.body(a, Ks.Ids0(), U.U(n), Tt.Tail.goto(m)), blks_a, op_in, None{}, vs, ends, es, op_a, vs_sw, f0, eq_beg)) : WalkRes(rest, op_0, None{}, f0, _)
      +tv_a : TailValid(Tt.Tail.goto(m), op_a, None{}) =
        (hm_ne, (%Equal.sym(List<&2, U32>, Va.Numbers.without(Con{m, Va.Open.loop_exits(open)}, [m]), Nil{}, numbers.without.hd(m, Va.Open.loop_exits(open))) :
          {Bool.pick(Maybe<&2, Va.Ended>, Bool.and(Va.Numbers.is_one_at_most(_), True{}), Some{Va.Ended{op_a, List.head(&2, U32, _)}}, None{}) == Some{Va.Ended{op_a, None{}}} : Maybe<&2, Va.Ended>}; {==}))
      +ra_res = walk.code(a, False{}, n, m, j, Tt.Tail.goto(m), r_cs, 1n+j, op_a, None{}, vs_sw, vs_sw, ends, es, f0,
        ha, h121, fna, ({==}, K.p2.snd({Va.Open.turned(open) == None{} : Maybe<&2, Va.Edge>}, AllLt(Va.Open.loop_exits(open), n), ook)),
        bv_sw, he, (hj1_lt, tv_a))
      walk.res.bind(r_cs, op_a, None{}, f0, Walk.from_body(U.U(1n+j), Tt.Code.body(a, Ks.Ids0(), U.U(n), Tt.Tail.goto(m)), blks_a, op_a, vs_sw, ends, es, f0),
        WalkRes(rest, op_0, None{}, f0, Walk.from_body(U.U(1n+j), Tt.Code.body(a, Ks.Ids0(), U.U(n), Tt.Tail.goto(m)), blks_a, op_a, vs_sw, ends, es, f0)),
        ra_res,
        +vs_a => +ends_a => +es_a => +bv_a => +he_a => +eq_a =>
          %Equal.sym(Maybe<&2, Va.Walk>, Walk.from_body(U.U(1n+j), Tt.Code.body(a, Ks.Ids0(), U.U(n), Tt.Tail.goto(m)), blks_a, op_a, vs_sw, ends, es, f0),
            Va.Walk.go(r_cs, Some{Va.Walk{op_a, None{}, vs_a, ends_a, es_a}}, False{}, Known0(f0), 0, Tt.Ty.void()), eq_a) : WalkRes(rest, op_0, None{}, f0, _)
          walk.code(cs, True{}, na, m, 1n+j, tail, rest, blk, open, None{}, vs_a, vs_sw, ends_a, es_a, f0,
            hcs, K.le.trans(121n, n, na, h121, K.le.add(n, Code.size(a))), fh_cs, open.ok.mono(open, n, na, K.le.add(n, Code.size(a)), ook),
            bv_a, he_a, (K.le.trans(Nat.add(2n+j, Cases.len(cs)), n, na, hj1, K.le.add(n, Code.size(a))), (hm_ne, bv_sw))))
    case Sh.Code.set{v, e, d} True{} h _ _: K.ff(WalkGoal(True{}, Sh.Code.set{v, e, d}, n, m, j, tail, rest, blk, open, out_next, vs, vs_sw, ends, es, f0), h)
    case Sh.Code.put{b, i, e, d} True{} h _ _: K.ff(WalkGoal(True{}, Sh.Code.put{b, i, e, d}, n, m, j, tail, rest, blk, open, out_next, vs, vs_sw, ends, es, f0), h)
    case Sh.Code.if{t, a, b, d} True{} h _ _: K.ff(WalkGoal(True{}, Sh.Code.if{t, a, b, d}, n, m, j, tail, rest, blk, open, out_next, vs, vs_sw, ends, es, f0), h)
    case Sh.Code.switch{e, cs, d} True{} h _ _: K.ff(WalkGoal(True{}, Sh.Code.switch{e, cs, d}, n, m, j, tail, rest, blk, open, out_next, vs, vs_sw, ends, es, f0), h)
    case Sh.Code.case{a, cs} False{} h _ _: K.ff(WalkGoal(False{}, Sh.Code.case{a, cs}, n, m, j, tail, rest, blk, open, out_next, vs, vs_sw, ends, es, f0), h)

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
    case Sh.Code.end{}: {==}
    case Sh.Code.set{_, e, d}: blocks.have_phis.code(d, ids, Tt.Exp.next(e, n), m, j, tail, rest, es, ends)
    case Sh.Code.put{_, i, e, d}: blocks.have_phis.code(d, ids, U32.inc(Tt.Exp.next(e, Tt.Exp.next(i, n))), m, j, tail, rest, es, ends)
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
      %Equal.sym(Bool, Va.Blocks.have_phis(Con{Tt.Tail.block(U32.add(l, 1), ba), ka}, es, ends), Va.Blocks.have_phis(ka, es, ends), blocks.have_phis.tail(U32.add(l, 1), ba, ka, es, ends)) : {_ == Va.Blocks.have_phis(rest, es, ends) : Bool}
      %Equal.sym(Bool, Va.Blocks.have_phis(ka, es, ends), Va.Blocks.have_phis(rb, es, ends), blocks.have_phis.code(a, ids, na, m, j, Tt.Tail.goto(l), rb, es, ends)) : {_ == Va.Blocks.have_phis(rest, es, ends) : Bool}
      %Equal.sym(Bool, Va.Blocks.have_phis(rb, es, ends), Va.Blocks.have_phis(kb, es, ends), blocks.have_phis.tail(U32.add(l, 2), bb, kb, es, ends)) : {_ == Va.Blocks.have_phis(rest, es, ends) : Bool}
      %Equal.sym(Bool, Va.Blocks.have_phis(kb, es, ends), Va.Blocks.have_phis(rd, es, ends), blocks.have_phis.code(b, ids, nb, m, j, Tt.Tail.goto(l), rd, es, ends)) : {_ == Va.Blocks.have_phis(rest, es, ends) : Bool}
      %Equal.sym(Bool, Va.Blocks.have_phis(rd, es, ends), Va.Blocks.have_phis(kd, es, ends), blocks.have_phis.tail(l, bd, kd, es, ends)) : {_ == Va.Blocks.have_phis(rest, es, ends) : Bool}
      blocks.have_phis.code(d, ids, nd, m, j, tail, rest, es, ends)
    case Sh.Code.switch{+e, +cs, +d}:
      +l = Tt.Exp.next(e, n)
      +na = Tt.Cases.count(cs, U32.inc(l))
      +nd = Tt.Code.next(cs, na)
      +bd = Tt.Code.body(d, ids, nd, tail)
      +kd = Tt.Code.blocks(d, ids, nd, m, j, tail, rest)
      +rd : List<&2, Sx.Block> = Con{Tt.Tail.block(l, bd), kd}
      %Equal.sym(Bool, Va.Blocks.have_phis(Tt.Code.blocks(cs, ids, na, l, l, tail, rd), es, ends), Va.Blocks.have_phis(rd, es, ends), blocks.have_phis.code(cs, ids, na, l, l, tail, rd, es, ends)) : {_ == Va.Blocks.have_phis(rest, es, ends) : Bool}
      %Equal.sym(Bool, Va.Blocks.have_phis(rd, es, ends), Va.Blocks.have_phis(kd, es, ends), blocks.have_phis.tail(l, bd, kd, es, ends)) : {_ == Va.Blocks.have_phis(rest, es, ends) : Bool}
      blocks.have_phis.code(d, ids, nd, m, j, tail, rest, es, ends)
    case Sh.Code.case{+a, +cs}:
      +rcs = Tt.Code.blocks(cs, ids, Tt.Code.next(a, n), m, U32.inc(j), tail, rest)
      +ba = Tt.Code.body(a, ids, n, Tt.Tail.goto(m))
      +ka = Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), rcs)
      %Equal.sym(Bool, Va.Blocks.have_phis(Con{Tt.Tail.block(U32.inc(j), ba), ka}, es, ends), Va.Blocks.have_phis(ka, es, ends), blocks.have_phis.tail(U32.inc(j), ba, ka, es, ends)) : {_ == Va.Blocks.have_phis(rest, es, ends) : Bool}
      %Equal.sym(Bool, Va.Blocks.have_phis(ka, es, ends), Va.Blocks.have_phis(rcs, es, ends), blocks.have_phis.code(a, ids, n, m, j, Tt.Tail.goto(m), rcs, es, ends)) : {_ == Va.Blocks.have_phis(rest, es, ends) : Bool}
      blocks.have_phis.code(cs, ids, Tt.Code.next(a, n), m, U32.inc(j), tail, rest, es, ends)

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
  %Equal.sym(Bool, Va.Blocks.have_phis(Con{Tt.Tail.block(120, ba), ka}, es, ends), Va.Blocks.have_phis(ka, es, ends), blocks.have_phis.tail(120, ba, ka, es, ends)) : {_ == True{} : Bool}
  %Equal.sym(Bool, Va.Blocks.have_phis(ka, es, ends), Va.Blocks.have_phis(rb, es, ends), blocks.have_phis.code(a, Ks.Ids0(), 121, 0, 0, Tt.Tail.goto(h), rb, es, ends)) : {_ == True{} : Bool}
  %Equal.sym(Bool, Va.Blocks.have_phis(Con{Tt.Tail.block(U32.add(h, 1), bb), kb}, es, ends), Va.Blocks.have_phis(kb, es, ends), blocks.have_phis.tail(U32.add(h, 1), bb, kb, es, ends)) : {_ == True{} : Bool}
  %Equal.sym(Bool, Va.Blocks.have_phis(kb, es, ends), Va.Blocks.have_phis(rc, es, ends), blocks.have_phis.code(b, Ks.Ids0(), nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), rc, es, ends)) : {_ == True{} : Bool}
  %Equal.sym(Bool, Va.Blocks.have_phis(Con{Tt.Tail.block(U32.add(h, 3), bc), kc}, es, ends), Va.Blocks.have_phis(kc, es, ends), blocks.have_phis.tail(U32.add(h, 3), bc, kc, es, ends)) : {_ == True{} : Bool}
  blocks.have_phis.code(c, Ks.Ids0(), nc, 0, 0, Tt.Tail.leave(), Nil{}, es, ends)

def walk.block0.start(body_a: Tt.Tail, +blks: List<&2, Sx.Block>, +vs0: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +bv1: BaseVs(VsTree.vars(28n, 92n, vs0))) ->
  {Va.Walk.go(Con{Tt.Tail.block(120, Tt.Tail.start(Ma.Vars.count(), Ks.Ids0(), body_a)), blks},
     Some{Va.Walk{Nil{}, Some{120}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Known0(f0), 0, Tt.Ty.void()) ==
   Walk.from_body(120, body_a, blks, Nil{}, VsTree.vars(28n, 92n, vs0), Tr.Tree.none{}, Nil{}, f0) : Maybe<&2, Va.Walk>}:
  match body_a:
    case Tt.Tail{+code, +mg, +tm}:
      +vs1 = VsTree.vars(28n, 92n, vs0)
      +hvars : {Va.Block.types(Tt.Vars.make(28n, 92, Tt.Vars.clear(28n, 92, 18, code)), True{}, True{}, vs0, Known0(f0), 0) ==
                Va.Block.types(Tt.Vars.clear(28n, 92, 18, code), True{}, True{}, vs1, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>} =
        (%u32.c92() : {Va.Block.types(Tt.Vars.make(28n, _, Tt.Vars.clear(28n, 92, 18, code)), True{}, True{}, vs0, Known0(f0), 0) == Va.Block.types(Tt.Vars.clear(28n, 92, 18, code), True{}, True{}, vs1, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>};
         block.types.vars(28n, 92n, Tt.Vars.clear(28n, 92, 18, code), vs0, f0))
      %Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Vars.make(28n, 92, Tt.Vars.clear(28n, 92, 18, code)), True{}, True{}, vs0, Known0(f0), 0), Va.Block.types(Tt.Vars.clear(28n, 92, 18, code), True{}, True{}, vs1, Known0(f0), 0), hvars) :
        {Va.Walk.go(blks, Va.Walk.end(Va.Walk{Nil{}, Some{120}, vs0, Tr.Tree.none{}, Nil{}}, Nil{}, _, 120, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) == Walk.from_body(120, Tt.Tail{code, mg, tm}, blks, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0) : Maybe<&2, Va.Walk>}
      %Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Con{Sx.Ins.store{92, 18, False{}}, Tt.Vars.clear(27n, 93, 18, code)}, True{}, True{}, vs1, Known0(f0), 0), Va.Block.types(Tt.Vars.clear(27n, 93, 18, code), True{}, False{}, vs1, Known0(f0), 0),
        block.types.store.var(92, 18, True{}, Tt.Vars.clear(27n, 93, 18, code), vs1, f0, base.vs.var.nat(vs1, 92n, {==}, {==}, bv1), base.vs.zero(vs1, bv1))) :
        {Va.Walk.go(blks, Va.Walk.end(Va.Walk{Nil{}, Some{120}, vs0, Tr.Tree.none{}, Nil{}}, Nil{}, _, 120, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) == Walk.from_body(120, Tt.Tail{code, mg, tm}, blks, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0) : Maybe<&2, Va.Walk>}
      %Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Vars.clear(27n, 93, 18, code), True{}, False{}, vs1, Known0(f0), 0), Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0),
        block.types.clear.false(27n, 93n, code, vs1, f0, {==}, {==}, bv1)) :
        {Va.Walk.go(blks, Va.Walk.end(Va.Walk{Nil{}, Some{120}, vs0, Tr.Tree.none{}, Nil{}}, Nil{}, _, 120, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) == Walk.from_body(120, Tt.Tail{code, mg, tm}, blks, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0) : Maybe<&2, Va.Walk>}
      walk.end.walk_irrel(blks, Nil{}, Some{120}, vs0, Nil{}, vs1, Tr.Tree.none{}, Nil{}, Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0), 120, mg, tm, f0)

def Loop.head.blk(+t: Sh.Exp, +h: U32, +h1: U32, +h2: U32, +h3: U32, +nt: U32, +y: U32) -> Sx.Block:
  Sx.Block{h, Nil{}, Tt.Exp.ins(t, Ks.Ids0(), nt, [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), nt), Ks.Ids0(), y)]),
    Sx.Merge.loop{h3, h2}, Sx.Term.cond{y, h1, h3}}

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
  +h120_nt = K.le.trans(120n, h, nt, K.le.trans(120n, 121n, h, {==}, h121), le.k(4n, h))
  +bvt = base.vs.exp(t, nt, vs_a, fy, h120_nt, bv_a)
  +vy = Tr.Tree.set(Sx.Ty, vt, U.U(y), Tt.Ty.bool())
  +ends1 = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends_a, U.U(h), vy)
  +es1 : List<&2, Va.Edge> = Con{Va.Edge{U.U(h), U.U(1n+h)}, Con{Va.Edge{U.U(h), U.U(3n+h)}, es_a}}
  +op_in : List<&2, Va.Open> = [Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), [U.U(1n+h)], vy, False{}}]
  +op_b : List<&2, Va.Open> = [Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Nil{}, vy, False{}}]
  +r_b : List<&2, Sx.Block> = Con{Tt.Tail.block(U.U(1n+h), body_b), blks_b}
  +hw0 : Va.Walk = Va.Walk{Nil{}, Some{U.U(h)}, vs_a, ends_a, es_a}
  +rhs = Walk.from_body(U.U(1n+h), body_b, blks_b, op_b, vy, ends1, es1, f0)
  +ey : {Tt.Exp.next(t, U32.add(U.U(h), 4)) == U.U(y) : U32} =
    (%Equal.sym(U32, U32.add(U.U(h), 4), U.U(nt), u32.add4(h)) : {Tt.Exp.next(t, _) == U.U(y) : U32}; exp.next.size(t, nt))
  %Equal.sym(U32, Tt.Exp.next(t, U32.add(U.U(h), 4)), U.U(y), ey) : {Va.Walk.go(Con{Loop.head.blk(t, U.U(h), U32.add(U.U(h), 1), U32.add(U.U(h), 2), U32.add(U.U(h), 3), U32.add(U.U(h), 4), _), r_b}, Some{hw0}, False{}, Known0(f0), 0, Tt.Ty.void()) == rhs : Maybe<&2, Va.Walk>}
  %Equal.sym(U32, U32.add(U.U(h), 4), U.U(nt), u32.add4(h)) : {Va.Walk.go(Con{Loop.head.blk(t, U.U(h), U32.add(U.U(h), 1), U32.add(U.U(h), 2), U32.add(U.U(h), 3), _, U.U(y)), r_b}, Some{hw0}, False{}, Known0(f0), 0, Tt.Ty.void()) == rhs : Maybe<&2, Va.Walk>}
  %Equal.sym(U32, U32.add(U.U(h), 3), U.U(3n+h), u32.add3(h)) : {Va.Walk.go(Con{Loop.head.blk(t, U.U(h), U32.add(U.U(h), 1), U32.add(U.U(h), 2), _, U.U(nt), U.U(y)), r_b}, Some{hw0}, False{}, Known0(f0), 0, Tt.Ty.void()) == rhs : Maybe<&2, Va.Walk>}
  %Equal.sym(U32, U32.add(U.U(h), 2), U.U(2n+h), u32.add2(h)) : {Va.Walk.go(Con{Loop.head.blk(t, U.U(h), U32.add(U.U(h), 1), _, U.U(3n+h), U.U(nt), U.U(y)), r_b}, Some{hw0}, False{}, Known0(f0), 0, Tt.Ty.void()) == rhs : Maybe<&2, Va.Walk>}
  %Equal.sym(U32, U32.add(U.U(h), 1), U.U(1n+h), u32.add1(h)) : {Va.Walk.go(Con{Loop.head.blk(t, U.U(h), _, U.U(2n+h), U.U(3n+h), U.U(nt), U.U(y)), r_b}, Some{hw0}, False{}, Known0(f0), 0, Tt.Ty.void()) == rhs : Maybe<&2, Va.Walk>}
  +hbt : {Va.Block.types(Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]), True{}, False{}, vs_a, Known0(f0), 0) == Some{vy} : Maybe<&2, Tr.Tree<Sx.Ty>>} =
    (%Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]), True{}, False{}, vs_a, Known0(f0), 0), Va.Block.types([Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))], True{}, False{}, vt, Known0(f0), 0), block.types.exp(t, nt, [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))], vs_a, f0, ht, fy, h120_nt, bv_a)) : {_ == Some{vy} : Maybe<&2, Tr.Tree<Sx.Ty>>};
     block.types.test(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), U.U(y), Nil{}, vt, f0, vs.exp.id(t, nt, vs_a, ht, bv_a), base.vs.zero(vt, bvt)))
  +hwout : {Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(1n+h), U.U(3n+h)]) == [U.U(1n+h)] : List<&2, U32>} =
    (%Equal.sym(Bool, U32.is_eq(U.U(1n+h), U.U(3n+h)), False{}, u32.ne.of.lt(1n+h, 3n+h, fh1, fh3, K.lt.succ(1n+h, 2n+h, Rw.nat.lt.succ(1n+h)))) : {Va.Numbers.less(Va.Numbers.con(_, U.U(1n+h), Va.Numbers.con(U32.is_eq(U.U(3n+h), U.U(3n+h)), U.U(3n+h), Nil{})), U.U(2n+h)) == [U.U(1n+h)] : List<&2, U32>};
     %Equal.sym(Bool, U32.is_eq(U.U(3n+h), U.U(3n+h)), True{}, u32.eq.refl(U.U(3n+h))) : {Va.Numbers.less(Con{U.U(1n+h), Va.Numbers.con(_, U.U(3n+h), Nil{})}, U.U(2n+h)) == [U.U(1n+h)] : List<&2, U32>};
     %Equal.sym(Bool, U32.is_eq(U.U(1n+h), U.U(2n+h)), False{}, u32.ne.of.lt(1n+h, 2n+h, fh1, fh2, Rw.nat.lt.succ(1n+h))) : {Va.Numbers.con(_, U.U(1n+h), Nil{}) == [U.U(1n+h)] : List<&2, U32>}; {==})
  +hterm : {Va.Term.end(Nil{}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}, Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, U.U(h), vy) == Some{Va.Ended{op_in, None{}}} : Maybe<&2, Va.Ended>} =
    (%Equal.sym(List<&2, U32>, Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(1n+h), U.U(3n+h)]), [U.U(1n+h)], hwout) :
      {Bool.pick(Maybe<&2, Va.Ended>, Bool.and(Bool.and(Bool.and(Bool.and(Nat.is_eq(3n, List.length(&2, U32, Con{U.U(3n+h), Va.Numbers.less(Con{U.U(2n+h), Va.Numbers.con(U32.is_eq(U.U(h), U.U(2n+h)), U.U(h), Nil{})}, U.U(3n+h))})), True{}), True{}),
       Nat.is_eq(2n, List.length(&2, U32, Con{U.U(1n+h), Va.Numbers.con(U32.is_eq(U.U(3n+h), U.U(1n+h)), U.U(3n+h), Nil{})}))), Va.Numbers.is_one_at_most(_)),
       Some{Va.Ended{[Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), _, vy, False{}}], None{}}}, None{}) == Some{Va.Ended{op_in, None{}}} : Maybe<&2, Va.Ended>};
     %Equal.sym(Bool, U32.is_eq(U.U(h), U.U(2n+h)), False{}, u32.ne.of.lt(h, 2n+h, fh0, fh2, K.lt.succ(h, 1n+h, Rw.nat.lt.succ(h)))) :
      {Bool.pick(Maybe<&2, Va.Ended>, Bool.and(Bool.and(Bool.and(Bool.and(Nat.is_eq(3n, List.length(&2, U32, Con{U.U(3n+h), Va.Numbers.less(Con{U.U(2n+h), Va.Numbers.con(_, U.U(h), Nil{})}, U.U(3n+h))})), True{}), True{}),
       Nat.is_eq(2n, List.length(&2, U32, Con{U.U(1n+h), Va.Numbers.con(U32.is_eq(U.U(3n+h), U.U(1n+h)), U.U(3n+h), Nil{})}))), True{}), Some{Va.Ended{op_in, None{}}}, None{}) == Some{Va.Ended{op_in, None{}}} : Maybe<&2, Va.Ended>};
     %Equal.sym(Bool, U32.is_eq(U.U(2n+h), U.U(3n+h)), False{}, u32.ne.of.lt(2n+h, 3n+h, fh2, fh3, Rw.nat.lt.succ(2n+h))) :
      {Bool.pick(Maybe<&2, Va.Ended>, Bool.and(Bool.and(Bool.and(Bool.and(Nat.is_eq(3n, List.length(&2, U32, Con{U.U(3n+h), Va.Numbers.con(_, U.U(2n+h), Va.Numbers.con(U32.is_eq(U.U(h), U.U(3n+h)), U.U(h), Nil{}))})), True{}), True{}),
       Nat.is_eq(2n, List.length(&2, U32, Con{U.U(1n+h), Va.Numbers.con(U32.is_eq(U.U(3n+h), U.U(1n+h)), U.U(3n+h), Nil{})}))), True{}), Some{Va.Ended{op_in, None{}}}, None{}) == Some{Va.Ended{op_in, None{}}} : Maybe<&2, Va.Ended>};
     %Equal.sym(Bool, U32.is_eq(U.U(h), U.U(3n+h)), False{}, u32.ne.of.lt(h, 3n+h, fh0, fh3, K.lt.succ(h, 2n+h, K.lt.succ(h, 1n+h, Rw.nat.lt.succ(h))))) :
      {Bool.pick(Maybe<&2, Va.Ended>, Bool.and(Bool.and(Bool.and(Bool.and(Nat.is_eq(3n, List.length(&2, U32, Con{U.U(3n+h), Con{U.U(2n+h), Va.Numbers.con(_, U.U(h), Nil{})}})), True{}), True{}),
       Nat.is_eq(2n, List.length(&2, U32, Con{U.U(1n+h), Va.Numbers.con(U32.is_eq(U.U(3n+h), U.U(1n+h)), U.U(3n+h), Nil{})}))), True{}), Some{Va.Ended{op_in, None{}}}, None{}) == Some{Va.Ended{op_in, None{}}} : Maybe<&2, Va.Ended>};
     %Equal.sym(Bool, U32.is_eq(U.U(3n+h), U.U(1n+h)), False{}, u32.ne.of.gt(3n+h, 1n+h, fh3, fh1, K.lt.succ(1n+h, 2n+h, Rw.nat.lt.succ(1n+h)))) :
      {Bool.pick(Maybe<&2, Va.Ended>, Bool.and(Nat.is_eq(2n, List.length(&2, U32, Con{U.U(1n+h), Va.Numbers.con(_, U.U(3n+h), Nil{})})), True{}), Some{Va.Ended{op_in, None{}}}, None{}) == Some{Va.Ended{op_in, None{}}} : Maybe<&2, Va.Ended>}; {==})
  +hstep : {Va.Walk.block(hw0, Loop.head.blk(t, U.U(h), U.U(1n+h), U.U(2n+h), U.U(3n+h), U.U(nt), U.U(y)), False{}, Known0(f0), 0, Tt.Ty.void()) == Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>} =
    (%Equal.sym(Bool, U32.is_eq(U.U(h), U.U(h)), True{}, u32.eq.refl(U.U(h))) :
      {Maybe.bind(&2, Va.Begun, Va.Walk, Bool.pick(Maybe<&2, Va.Begun>, _, Some{Va.Begun{Nil{}, vs_a}}, None{}), g => Va.Begun.block(g, hw0, U.U(h), Nil{}, Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]), Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}, False{}, Known0(f0), 0, Tt.Ty.void())) == Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Exp.ins(t, Ks.Ids0(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Ks.Ids0(), U.U(nt)), Ks.Ids0(), U.U(y))]), True{}, False{}, vs_a, Known0(f0), 0), Some{vy}, hbt) :
      {Va.Walk.end(hw0, Nil{}, _, U.U(h), Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}, Tt.Ty.void()) == Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vy, U.U(y)), Some{Tt.Ty.bool()}, T.set(Sx.Ty, U.U(y), Tt.Ty.bool(), vt)) :
      {Bool.pick(Maybe<&2, Va.Walk>, Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, c => Va.Form.is_eq(Va.Ty.form(c), Va.Form{0, 1}), _)), Va.Walk.done(Va.Term.end(Nil{}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}, Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, U.U(h), vy), hw0, U.U(h), vy, [U.U(1n+h), U.U(3n+h)]), None{}) == Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Maybe<&2, Va.Ended>, Va.Term.end(Nil{}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}, Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, U.U(h), vy), Some{Va.Ended{op_in, None{}}}, hterm) :
      {Va.Walk.done(_, hw0, U.U(h), vy, [U.U(1n+h), U.U(3n+h)]) == Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>}; {==})
  +hbeg : {Va.Walk.begin(Va.Walk{op_in, None{}, vy, ends1, es1}, U.U(1n+h)) == Some{Va.Begun{op_b, vy}} : Maybe<&2, Va.Begun>} =
    (%Equal.sym(Bool, U32.is_eq(U.U(1n+h), U.U(1n+h)), True{}, u32.eq.refl(U.U(1n+h))) :
      {Bool.pick(Maybe<&2, Va.Begun>, Bool.or(_, False{}), Some{Va.Begun{[Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Va.Numbers.con(_, U.U(1n+h), Nil{}), vy, False{}}], vy}}, None{}) == Some{Va.Begun{op_b, vy}} : Maybe<&2, Va.Begun>}; {==})
  %Equal.sym(Maybe<&2, Va.Walk>, Va.Walk.block(hw0, Loop.head.blk(t, U.U(h), U.U(1n+h), U.U(2n+h), U.U(3n+h), U.U(nt), U.U(y)), False{}, Known0(f0), 0, Tt.Ty.void()), Some{Va.Walk{op_in, None{}, vy, ends1, es1}}, hstep) :
    {Va.Walk.go(r_b, _, False{}, Known0(f0), 0, Tt.Ty.void()) == rhs : Maybe<&2, Va.Walk>}
  walk.step.begin(U.U(1n+h), body_b, blks_b, op_in, None{}, vy, ends1, es1, op_b, vy, f0, hbeg)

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
  +hstep : {Va.Walk.block(Va.Walk{op_b, None{}, vs_b, ends_b, es_b}, Tt.Tail.block(U.U(2n+h), Tt.Tail.goto(U.U(h))), False{}, Known0(f0), 0, Tt.Ty.void()) == Some{Va.Walk{op_t, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>} =
    (%Equal.sym(Bool, U32.is_eq(U.U(2n+h), U.U(2n+h)), True{}, u32.eq.refl(U.U(2n+h))) :
      {Maybe.bind(&2, Va.Begun, Va.Walk, Bool.pick(Maybe<&2, Va.Begun>, _, Some{Va.Begun{op_t, vy}}, None{}), g => Va.Begun.block(g, Va.Walk{op_b, None{}, vs_b, ends_b, es_b}, U.U(2n+h), Nil{}, Nil{}, Sx.Merge.none{}, Sx.Term.branch{U.U(h)}, False{}, Known0(f0), 0, Tt.Ty.void())) == Some{Va.Walk{op_t, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, U32.is_eq(U.U(h), U.U(h)), True{}, u32.eq.refl(U.U(h))) :
      {Some{Va.Walk{op_t, Bool.pick(Maybe<&2, U32>, _, None{}, Some{U.U(h)}), vy, ends1, es1}} == Some{Va.Walk{op_t, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>}; {==})
  +hbeg : {Va.Walk.begin(Va.Walk{op_t, None{}, vy, ends1, es1}, U.U(3n+h)) == Some{Va.Begun{Nil{}, vy}} : Maybe<&2, Va.Begun>} =
    (%Equal.sym(Bool, U32.is_eq(U.U(3n+h), U.U(3n+h)), True{}, u32.eq.refl(U.U(3n+h))) :
      {Bool.pick(Maybe<&2, Va.Begun>, _, Some{Va.Begun{Nil{}, vy}}, None{}) == Some{Va.Begun{Nil{}, vy}} : Maybe<&2, Va.Begun>}; {==})
  %Equal.sym(Maybe<&2, Va.Walk>, Va.Walk.block(Va.Walk{op_b, None{}, vs_b, ends_b, es_b}, Tt.Tail.block(U.U(2n+h), Tt.Tail.goto(U.U(h))), False{}, Known0(f0), 0, Tt.Ty.void()), Some{Va.Walk{op_t, None{}, vy, ends1, es1}}, hstep) :
    {Va.Walk.go(rc, _, False{}, Known0(f0), 0, Tt.Ty.void()) == Walk.from_body(U.U(3n+h), body_c, blks_c, Nil{}, vy, ends1, es1, f0) : Maybe<&2, Va.Walk>}
  walk.step.begin(U.U(3n+h), body_c, blks_c, op_t, None{}, vy, ends1, es1, Nil{}, vy, f0, hbeg)

def Blks.shader(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +h: U32, +h1: U32, +h2: U32, +h3: U32, +nb: U32, +nc: U32) -> List<&2, Sx.Block>:
  Con{Tt.Tail.block(120, Tt.Tail.start(Ma.Vars.count(), Ks.Ids0(), Tt.Code.body(a, Ks.Ids0(), 121, Tt.Tail.goto(h)))),
    Tt.Code.blocks(a, Ks.Ids0(), 121, 0, 0, Tt.Tail.goto(h),
      Con{Tt.Loop.head(t, Ks.Ids0(), h), Con{Tt.Tail.block(h1, Tt.Code.body(b, Ks.Ids0(), nb, Tt.Tail.goto(h2))),
        Tt.Code.blocks(b, Ks.Ids0(), nb, 0, 0, Tt.Tail.goto(h2),
          Con{Tt.Tail.block(h2, Tt.Tail.goto(h)), Con{Tt.Tail.block(h3, Tt.Code.body(c, Ks.Ids0(), nc, Tt.Tail.leave())),
            Tt.Code.blocks(c, Ks.Ids0(), nc, 0, 0, Tt.Tail.leave(), Nil{})}})}})}

def walk.shader(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code,
  +ha: {CodeOk(a, False{}) == True{} : Bool}, +ht: {ExpOk(t) == True{} : Bool},
  +hb: {CodeOk(b, False{}) == True{} : Bool}, +hc: {CodeOk(c, False{}) == True{} : Bool},
  +esz: {Shader.size(a, t, b, c) == BoundNat() : Nat}) ->
  {Va.Fun.is_valid(Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(Sh.Shader{Ma.Vars.count(), a, t, b, c}, Ks.Ids0(), 120)},
     Va.Globals.types(Tt.Globals(), Va.Consts.types(Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))),
     Known0(Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(Sh.Shader{Ma.Vars.count(), a, t, b, c}, Ks.Ids0(), 120)}), 0) == True{} : Bool}:
  +h = Nat.add(121n, Code.size(a))
  +nt : Nat = 4n+h
  +y = Nat.add(nt, Exp.size(t))
  +nb : Nat = 1n+y
  +nc = Nat.add(nb, Code.size(b))
  +eq_end = eq.k.op(5n, 121n, Code.size(a), Exp.size(t), Code.size(b), Code.size(c))
  +fc : {N.fits(32n, Nat.add(nc, Code.size(c))) == True{} : Bool} =
    (%eq_end : {N.fits(32n, _) == True{} : Bool};
     %Equal.sym(Nat, Shader.size(a, t, b, c), BoundNat(), esz) : {N.fits(32n, _) == True{} : Bool}; bound.fits())
  +fnc = fits.a(nc, Code.size(c), fc)
  +fnb = fits.a(nb, Code.size(b), fnc)
  +fy = fits.p(y, fnb)
  +fnt = fits.a(nt, Exp.size(t), fy)
  +fh3 = fits.p(3n+h, fnt)
  +fh2 = fits.p(2n+h, fh3)
  +fh1 = fits.p(1n+h, fh2)
  +fh0 = fits.p(h, fh1)
  +h121_h = K.le.add(121n, Code.size(a))
  +h121_nt = K.le.trans(121n, h, nt, h121_h, le.k(4n, h))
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
  +bs_norm = Blks.shader(a, t, b, c, U.U(h), U.U(1n+h), U.U(2n+h), U.U(3n+h), U.U(nb), U.U(nc))
  +eh : {Tt.Code.next(a, 121) == U.U(h) : U32} = (%u32.c121() : {Tt.Code.next(a, _) == U.U(h) : U32}; code.next.size(a, 121n))
  +enb : {U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4))) == U.U(nb) : U32} =
    (%Equal.sym(U32, U32.add(U.U(h), 4), U.U(nt), u32.add4(h)) : {U32.inc(Tt.Exp.next(t, _)) == U.U(nb) : U32};
     %Equal.sym(U32, Tt.Exp.next(t, U.U(nt)), U.U(y), exp.next.size(t, nt)) : {U32.inc(_) == U.U(nb) : U32}; {==})
  +enc : {Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4)))) == U.U(nc) : U32} =
    (%Equal.sym(U32, U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4))), U.U(nb), enb) : {Tt.Code.next(b, _) == U.U(nc) : U32}; code.next.size(b, nb))
  +eq_bs : {all_bs == bs_norm : List<&2, Sx.Block>} =
    (%Equal.sym(U32, Tt.Code.next(a, 121), U.U(h), eh) : {Blks.shader(a, t, b, c, _, U32.add(_, 1), U32.add(_, 2), U32.add(_, 3), U32.inc(Tt.Exp.next(t, U32.add(_, 4))), Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(_, 4))))) == bs_norm : List<&2, Sx.Block>};
     %Equal.sym(U32, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4)))), U.U(nc), enc) : {Blks.shader(a, t, b, c, U.U(h), U32.add(U.U(h), 1), U32.add(U.U(h), 2), U32.add(U.U(h), 3), U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4))), _) == bs_norm : List<&2, Sx.Block>};
     %Equal.sym(U32, U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4))), U.U(nb), enb) : {Blks.shader(a, t, b, c, U.U(h), U32.add(U.U(h), 1), U32.add(U.U(h), 2), U32.add(U.U(h), 3), _, U.U(nc)) == bs_norm : List<&2, Sx.Block>};
     %Equal.sym(U32, U32.add(U.U(h), 3), U.U(3n+h), u32.add3(h)) : {Blks.shader(a, t, b, c, U.U(h), U32.add(U.U(h), 1), U32.add(U.U(h), 2), _, U.U(nb), U.U(nc)) == bs_norm : List<&2, Sx.Block>};
     %Equal.sym(U32, U32.add(U.U(h), 2), U.U(2n+h), u32.add2(h)) : {Blks.shader(a, t, b, c, U.U(h), U32.add(U.U(h), 1), _, U.U(3n+h), U.U(nb), U.U(nc)) == bs_norm : List<&2, Sx.Block>};
     %Equal.sym(U32, U32.add(U.U(h), 1), U.U(1n+h), u32.add1(h)) : {Blks.shader(a, t, b, c, U.U(h), _, U.U(2n+h), U.U(3n+h), U.U(nb), U.U(nc)) == bs_norm : List<&2, Sx.Block>}; {==})
  %Equal.sym(U32, Va.Block.label(Tt.Tail.block(120, Tt.Tail.start(Ma.Vars.count(), Ks.Ids0(), Tt.Code.body(a, Ks.Ids0(), 121, Tt.Tail.goto(Tt.Code.next(a, 121)))))), 120,
    block.label.tail(120, Tt.Tail.start(Ma.Vars.count(), Ks.Ids0(), Tt.Code.body(a, Ks.Ids0(), 121, Tt.Tail.goto(Tt.Code.next(a, 121)))))) :
    {Va.Maybe.holds(Maybe.map(&2, Va.Walk, Bool, w => Va.Walk.is_whole(w, _, all_bs), Va.Walk.go(all_bs, Some{Va.Walk{Nil{}, Some{_}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Known0(f0), 0, Tt.Ty.void()))) == True{} : Bool}
  %Equal.sym(List<&2, Sx.Block>, all_bs, bs_norm, eq_bs) :
    {Va.Maybe.holds(Maybe.map(&2, Va.Walk, Bool, w => Va.Walk.is_whole(w, 120, all_bs), Va.Walk.go(_, Some{Va.Walk{Nil{}, Some{120}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Known0(f0), 0, Tt.Ty.void()))) == True{} : Bool}
  %Equal.sym(Maybe<&2, Va.Walk>, Va.Walk.go(bs_norm, Some{Va.Walk{Nil{}, Some{120}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Known0(f0), 0, Tt.Ty.void()), Walk.from_body(120, body_a, blks_a, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0), walk.block0.start(body_a, blks_a, vs0, f0, bv1)) :
    {Va.Maybe.holds(Maybe.map(&2, Va.Walk, Bool, w => Va.Walk.is_whole(w, 120, all_bs), _)) == True{} : Bool}
  +ra_res : WalkRes(r_lh, Nil{}, Some{U.U(h)}, f0, Walk.from_body(120, body_a, blks_a, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0)) =
    (%u32.c120() : WalkRes(r_lh, Nil{}, Some{U.U(h)}, f0, Walk.from_body(_, body_a, blks_a, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0));
     %u32.c121() : WalkRes(r_lh, Nil{}, Some{U.U(h)}, f0, Walk.from_body(U.U(120n), Tt.Code.body(a, Ks.Ids0(), _, Tt.Tail.goto(U.U(h))), Tt.Code.blocks(a, Ks.Ids0(), _, 0, 0, Tt.Tail.goto(U.U(h)), r_lh), Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0));
     walk.code(a, False{}, 121n, 0, 0n, Tt.Tail.goto(U.U(h)), r_lh, 120n, Nil{}, Some{U.U(h)}, vs1, vs1, Tr.Tree.none{}, Nil{}, f0,
       ha, {==}, fh0, ({==}, Unit{}), bv1, {==}, ({==}, (u32.ne.of.gt(h, 120n, fh0, {==}, K.le.lt(120n, h, h121_h)), {==}))))
  walk.res.bind(r_lh, Nil{}, Some{U.U(h)}, f0, Walk.from_body(120, body_a, blks_a, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0),
    {Va.Maybe.holds(Maybe.map(&2, Va.Walk, Bool, w => Va.Walk.is_whole(w, 120, all_bs), Walk.from_body(120, body_a, blks_a, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0))) == True{} : Bool}, ra_res,
    +vs_a => +ends_a => +es_a => +bv_a => +he_a => +eq_a =>
      %Equal.sym(Maybe<&2, Va.Walk>, Walk.from_body(120, body_a, blks_a, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0), Va.Walk.go(r_lh, Some{Va.Walk{Nil{}, Some{U.U(h)}, vs_a, ends_a, es_a}}, False{}, Known0(f0), 0, Tt.Ty.void()), eq_a) :
        {Va.Maybe.holds(Maybe.map(&2, Va.Walk, Bool, w => Va.Walk.is_whole(w, 120, all_bs), _)) == True{} : Bool}
      +vt = VsTree.exp(t, nt, vs_a)
      +bvt = base.vs.exp(t, nt, vs_a, fy, K.le.trans(120n, 121n, nt, {==}, h121_nt), bv_a)
      +vy = Tr.Tree.set(Sx.Ty, vt, U.U(y), Tt.Ty.bool())
      +bvy = base.vs.set(vt, y, Tt.Ty.bool(), fy, K.le.trans(120n, 121n, y, {==}, h121_y), bvt)
      +ends_h = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends_a, U.U(h), vy)
      +es_h : List<&2, Va.Edge> = Con{Va.Edge{U.U(h), U.U(1n+h)}, Con{Va.Edge{U.U(h), U.U(3n+h)}, es_a}}
      +he_h = edges.to.add(U.U(h), U.U(1n+h), Con{Va.Edge{U.U(h), U.U(3n+h)}, es_a},
        u32.ne.of.gt(1n+h, 120n, fh1, {==}, K.lt.succ(120n, h, K.le.lt(120n, h, h121_h))),
        edges.to.add(U.U(h), U.U(3n+h), es_a, u32.ne.of.gt(3n+h, 120n, fh3, {==}, K.lt.succ(120n, 2n+h, K.lt.succ(120n, 1n+h, K.lt.succ(120n, h, K.le.lt(120n, h, h121_h))))), he_a))
      +op_b : List<&2, Va.Open> = [Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Nil{}, vy, False{}}]
      %Equal.sym(Maybe<&2, Va.Walk>, Va.Walk.go(r_lh, Some{Va.Walk{Nil{}, Some{U.U(h)}, vs_a, ends_a, es_a}}, False{}, Known0(f0), 0, Tt.Ty.void()), Walk.from_body(U.U(1n+h), body_b, blks_b, op_b, vy, ends_h, es_h, f0),
        walk.loop.head.step(h, t, vs_a, ends_a, es_a, body_b, blks_b, f0, ht, h121_h, fh0, fh1, fh2, fh3, fy, bv_a)) :
        {Va.Maybe.holds(Maybe.map(&2, Va.Walk, Bool, w => Va.Walk.is_whole(w, 120, all_bs), _)) == True{} : Bool}
      +hnt_nb = K.le.succ(nt, y, K.le.add(nt, Exp.size(t)))
      +al_b : AllLt([U.U(3n+h), U.U(2n+h)], nb) =
        ((%Equal.sym(Nat, U32.to_nat(U.U(3n+h)), 3n+h, U321.to.from(3n+h, fh3)) : {Nat.is_lt(_, nb) == True{} : Bool}; K.lt.le.lt(3n+h, nt, nb, Rw.nat.lt.succ(3n+h), hnt_nb)),
         ((%Equal.sym(Nat, U32.to_nat(U.U(2n+h)), 2n+h, U321.to.from(2n+h, fh2)) : {Nat.is_lt(_, nb) == True{} : Bool}; K.lt.le.lt(2n+h, nt, nb, K.lt.succ(2n+h, 3n+h, Rw.nat.lt.succ(2n+h)), hnt_nb)), Unit{}))
      +tv_b : TailValid(Tt.Tail.goto(U.U(2n+h)), op_b, None{}) =
        (u32.ne.of.gt(2n+h, 120n, fh2, {==}, K.lt.succ(120n, 1n+h, K.lt.succ(120n, h, K.le.lt(120n, h, h121_h)))),
         (%Equal.sym(List<&2, U32>, Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(2n+h)]), Nil{}, numbers.without.snd(U.U(3n+h), U.U(2n+h))) :
           {Bool.pick(Maybe<&2, Va.Ended>, Bool.and(Va.Numbers.is_one_at_most(_), True{}), Some{Va.Ended{op_b, List.head(&2, U32, _)}}, None{}) == Some{Va.Ended{op_b, None{}}} : Maybe<&2, Va.Ended>}; {==}))
      +rb_res = walk.code(b, False{}, nb, 0, 0n, Tt.Tail.goto(U.U(2n+h)), r_cont, 1n+h, op_b, None{}, vy, vy, ends_h, es_h, f0,
        hb, h121_nb, fnc, ({==}, al_b), bvy, he_h, (K.lt.le.lt(1n+h, nt, nb, K.lt.succ(1n+h, 3n+h, K.lt.succ(1n+h, 2n+h, Rw.nat.lt.succ(1n+h))), hnt_nb), tv_b))
      walk.res.bind(r_cont, op_b, None{}, f0, Walk.from_body(U.U(1n+h), body_b, blks_b, op_b, vy, ends_h, es_h, f0),
        {Va.Maybe.holds(Maybe.map(&2, Va.Walk, Bool, w => Va.Walk.is_whole(w, 120, all_bs), Walk.from_body(U.U(1n+h), body_b, blks_b, op_b, vy, ends_h, es_h, f0))) == True{} : Bool}, rb_res,
        +vs_b => +ends_b => +es_b => +bv_b => +he_b => +eq_b =>
          %Equal.sym(Maybe<&2, Va.Walk>, Walk.from_body(U.U(1n+h), body_b, blks_b, op_b, vy, ends_h, es_h, f0), Va.Walk.go(r_cont, Some{Va.Walk{op_b, None{}, vs_b, ends_b, es_b}}, False{}, Known0(f0), 0, Tt.Ty.void()), eq_b) :
            {Va.Maybe.holds(Maybe.map(&2, Va.Walk, Bool, w => Va.Walk.is_whole(w, 120, all_bs), _)) == True{} : Bool}
          +ends_t = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends_b, U.U(2n+h), vy)
          +es_t : List<&2, Va.Edge> = Con{Va.Edge{U.U(2n+h), U.U(h)}, es_b}
          +he_t = edges.to.add(U.U(2n+h), U.U(h), es_b, u32.ne.of.gt(h, 120n, fh0, {==}, K.le.lt(120n, h, h121_h)), he_b)
          %Equal.sym(Maybe<&2, Va.Walk>, Va.Walk.go(r_cont, Some{Va.Walk{op_b, None{}, vs_b, ends_b, es_b}}, False{}, Known0(f0), 0, Tt.Ty.void()), Walk.from_body(U.U(3n+h), body_c, blks_c, Nil{}, vy, ends_t, es_t, f0),
            walk.loop.cont.step(h, vy, vs_b, ends_b, es_b, body_c, blks_c, f0)) :
            {Va.Maybe.holds(Maybe.map(&2, Va.Walk, Bool, w => Va.Walk.is_whole(w, 120, all_bs), _)) == True{} : Bool}
          +rc_res = walk.code(c, False{}, nc, 0, 0n, Tt.Tail.leave(), Nil{}, 3n+h, Nil{}, None{}, vy, vy, ends_t, es_t, f0,
            hc, h121_nc, fc, ({==}, Unit{}), bvy, he_t, (K.lt.le.lt(3n+h, nb, nc, K.lt.le.lt(3n+h, nt, nb, Rw.nat.lt.succ(3n+h), hnt_nb), K.le.add(nb, Code.size(b))), {==}))
          walk.res.bind(Nil{}, Nil{}, None{}, f0, Walk.from_body(U.U(3n+h), body_c, blks_c, Nil{}, vy, ends_t, es_t, f0),
            {Va.Maybe.holds(Maybe.map(&2, Va.Walk, Bool, w => Va.Walk.is_whole(w, 120, all_bs), Walk.from_body(U.U(3n+h), body_c, blks_c, Nil{}, vy, ends_t, es_t, f0))) == True{} : Bool}, rc_res,
            +vs_c => +ends_c => +es_c => +bv_c => +he_c => +eq_c =>
              %Equal.sym(Maybe<&2, Va.Walk>, Walk.from_body(U.U(3n+h), body_c, blks_c, Nil{}, vy, ends_t, es_t, f0), Some{Va.Walk{Nil{}, None{}, vs_c, ends_c, es_c}}, eq_c) :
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

def whole.is_valid.step(+words: Nat, +e: De.Env, +oids: Tr.Tree<Sx.Opc>, +rs: List<&2, De.Raw>, +f0: Sx.Fun, +caps: List<&2, U32>,
  ecaps: {Va.Raws.capabilities(rs) == caps : List<&2, U32>},
  h1: {Va.Raws.are_valid(rs, Va.Whole{66816, e, oids, 13}) == True{} : Bool},
  h2: {Va.Raws.models(rs, 0n) == 1n : Nat},
  h3: {Va.Whole.has_types(Va.Whole{66816, e, oids, 13}, caps, Va.Env.types_list(e)) == True{} : Bool},
  h4: {Va.Whole.has_globals(Va.Whole{66816, e, oids, 13}, Tt.Globals()) == True{} : Bool},
  h5: {Va.Whole.has_modes(Va.Whole{66816, e, oids, 13}, 13, caps, Sx.Three{1, 1, 1}) == True{} : Bool},
  h6: {Va.Whole.has_funs(Va.Whole{66816, e, oids, 13}, 13, [f0]) == True{} : Bool}) ->
  {Va.Whole.is_valid(Va.Whole{66816, e, oids, 13}, rs, Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), [f0]}) == True{} : Bool}:
  +w : Va.Whole = Va.Whole{66816, e, oids, 13}
  %Equal.sym(Bool, Va.Raws.are_valid(rs, w), True{}, h1) :
    {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(_, Nat.is_eq(Va.Raws.models(rs, 0n), 1n)), Va.Whole.has_types(w, Va.Raws.capabilities(rs), Va.Env.types_list(e))), Va.Whole.has_globals(w, Tt.Globals())), Va.Whole.has_modes(w, 13, Va.Raws.capabilities(rs), Sx.Three{1, 1, 1})), Va.Whole.has_funs(w, 13, [f0])) == True{} : Bool}
  %Equal.sym(Nat, Va.Raws.models(rs, 0n), 1n, h2) :
    {Bool.and(Bool.and(Bool.and(Bool.and(Nat.is_eq(_, 1n), Va.Whole.has_types(w, Va.Raws.capabilities(rs), Va.Env.types_list(e))), Va.Whole.has_globals(w, Tt.Globals())), Va.Whole.has_modes(w, 13, Va.Raws.capabilities(rs), Sx.Three{1, 1, 1})), Va.Whole.has_funs(w, 13, [f0])) == True{} : Bool}
  %Equal.sym(List<&2, U32>, Va.Raws.capabilities(rs), caps, ecaps) :
    {Bool.and(Bool.and(Bool.and(Va.Whole.has_types(w, _, Va.Env.types_list(e)), Va.Whole.has_globals(w, Tt.Globals())), Va.Whole.has_modes(w, 13, _, Sx.Three{1, 1, 1})), Va.Whole.has_funs(w, 13, [f0])) == True{} : Bool}
  %Equal.sym(Bool, Va.Whole.has_types(w, caps, Va.Env.types_list(e)), True{}, h3) :
    {Bool.and(Bool.and(Bool.and(_, Va.Whole.has_globals(w, Tt.Globals())), Va.Whole.has_modes(w, 13, caps, Sx.Three{1, 1, 1})), Va.Whole.has_funs(w, 13, [f0])) == True{} : Bool}
  %Equal.sym(Bool, Va.Whole.has_globals(w, Tt.Globals()), True{}, h4) :
    {Bool.and(Bool.and(_, Va.Whole.has_modes(w, 13, caps, Sx.Three{1, 1, 1})), Va.Whole.has_funs(w, 13, [f0])) == True{} : Bool}
  %Equal.sym(Bool, Va.Whole.has_modes(w, 13, caps, Sx.Three{1, 1, 1}), True{}, h5) :
    {Bool.and(_, Va.Whole.has_funs(w, 13, [f0])) == True{} : Bool}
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
    [1, 5345], raws.caps(a, t, b, c), raws.valid.shader(a, t, b, c, oids, mk), models.shader(a, t, b, c),
    whole.has_types(oids), whole.has_globals(oids), whole.has_modes(oids), whole.has_funs(a, t, b, c, oids, ha, ht, hb, hc, esz))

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
    {Bool.and(_, Va.Maybe.holds(Maybe.bind(&2, List<&2, De.Raw>, Bool, De.Module.raws(rest), rs0 => Maybe.map(&2, Sx.Module, Bool, x => Va.Module.check(Va.Raws.tail(rs0), 66816, bound, x), De.Module.decode(ws, [1852399981, 0]))))) == True{} : Bool}
  %Equal.sym(Maybe<&2, List<&2, De.Raw>>, De.Module.raws(rest), Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, rs}}, hr) :
    {Va.Maybe.holds(Maybe.bind(&2, List<&2, De.Raw>, Bool, _, rs0 => Maybe.map(&2, Sx.Module, Bool, x => Va.Module.check(Va.Raws.tail(rs0), 66816, bound, x), De.Module.decode(ws, [1852399981, 0])))) == True{} : Bool}
  %Equal.sym(Maybe<&2, Sx.Module>, De.Module.decode(ws, [1852399981, 0]), Some{m}, hd) :
    {Va.Maybe.holds(Maybe.map(&2, Sx.Module, Bool, x => Va.Module.check(rs, 66816, bound, x), _)) == True{} : Bool}
  hc

def valid.bound(+n0: U32, +end: U32, +sz: Nat, h1: {n0 == end : U32}, h2: {end == U.U(sz) : U32}, h3: {sz == BoundNat() : Nat}) -> {n0 == 2722 : U32}:
  %Equal.sym(U32, n0, end, h1) : {_ == 2722 : U32}
  %Equal.sym(U32, end, U.U(sz), h2) : {_ == 2722 : U32}
  %Equal.sym(Nat, sz, BoundNat(), h3) : {U.U(_) == 2722 : U32}
  bound.u32()

def valid.ws.eq(+ws: List<&2, U32>, +o: Sh.Out, ew: {ws == Sh.Out.words(o) : List<&2, U32>}, ebound: {Rw.Out.n(o) == 2722 : U32}) ->
  {ws == Con{119734787, Con{66816, Con{0, Con{2722, Con{0, List.reverse(&2, U32, Rw.Out.ws(o))}}}}} : List<&2, U32>}:
  +rhs : List<&2, U32> = Con{119734787, Con{66816, Con{0, Con{2722, Con{0, List.reverse(&2, U32, Rw.Out.ws(o))}}}}}
  %Equal.sym(List<&2, U32>, ws, Sh.Out.words(o), ew) : {_ == rhs : List<&2, U32>}
  %Equal.sym(List<&2, U32>, Sh.Out.words(o), Con{119734787, Con{66816, Con{0, Con{Rw.Out.n(o), Con{0, List.reverse(&2, U32, Rw.Out.ws(o))}}}}}, Tf.out.words.eq(o)) : {_ == rhs : List<&2, U32>}
  %Equal.sym(U32, Rw.Out.n(o), 2722, ebound) : {Con{119734787, Con{66816, Con{0, Con{_, Con{0, List.reverse(&2, U32, Rw.Out.ws(o))}}}}} == rhs : List<&2, U32>}
  {==}

def valid.head.go.step(+rs: List<&2, De.Raw>, +mr: List<&2, De.Raw>,
  eopen: {rs == Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr))) : List<&2, De.Raw>},
  hmain: {De.Head.go(mr, Some{Rw.Env0()}, Nil{}) == Some{De.Head{Rw.Env0(), Nil{}, mr}} : Maybe<&2, De.Head>}) ->
  {De.Head.go(rs, Some{De.Env.new()}, Nil{}) == Some{De.Head{Rw.Env0(), Nil{}, mr}} : Maybe<&2, De.Head>}:
  %Equal.sym(List<&2, De.Raw>, rs, Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr))), eopen) : {De.Head.go(_, Some{De.Env.new()}, Nil{}) == Some{De.Head{Rw.Env0(), Nil{}, mr}} : Maybe<&2, De.Head>}
  %Equal.sym(Maybe<&2, De.Head>, De.Head.go(Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr))), Some{De.Env.new()}, Nil{}), De.Head.go(mr, Some{Rw.Env0()}, Nil{}), Rw.head.go.plain(mr)) : {_ == Some{De.Head{Rw.Env0(), Nil{}, mr}} : Maybe<&2, De.Head>}
  hmain

def valid.decode.step(+ws: List<&2, U32>, +ws0: List<&2, U32>, +s: Sh.Shader, +m0: Sx.Module,
  ew0: {ws == ws0 : List<&2, U32>},
  hdec: {De.Module.decode(ws, [1852399981, 0]) == Some{Tt.Shader.module(List.length(&2, U32, ws), s)} : Maybe<&2, Sx.Module>},
  em: {m0 == Tt.Shader.module(List.length(&2, U32, ws0), s) : Sx.Module}) ->
  {De.Module.decode(ws0, [1852399981, 0]) == Some{m0} : Maybe<&2, Sx.Module>}:
  %Equal.sym(Sx.Module, m0, Tt.Shader.module(List.length(&2, U32, ws0), s), em) : {De.Module.decode(ws0, [1852399981, 0]) == Some{_} : Maybe<&2, Sx.Module>}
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
  +ws0 : List<&2, U32> = Con{119734787, Con{66816, Con{0, Con{2722, Con{0, rest}}}}}
  +m0 : Sx.Module = Sx.Module{List.length(&2, U32, ws0), 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), [f0]}
  %Equal.sym(List<&2, U32>, ws, ws0, ew0) : {Va.Module.is_valid(_, [1852399981, 0]) == True{} : Bool}
  valid.header(2722, rest, rs, m0, {==}, hr, valid.decode.step(ws, ws0, s, m0, ew0, hdec, em),
    module.check.step(rs, 66816, 2722, m0, De.Head{Rw.Env0(), Nil{}, mr}, Va.Order{9, oids}, hh, hord, hw))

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
