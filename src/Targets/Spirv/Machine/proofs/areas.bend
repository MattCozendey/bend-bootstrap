import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./floats/numbers.bend as Fn
import ./operand.bend as O
import ./slot_view.bend as Sw
import ./cells.bend as C

# Areas of the buffers, and values that are addresses in them
# =========================================================
#
# An area is n words of 32 bits from the word 2 * a on: of the slice of the lane, or of the cells of the memory. The machine is one, and so are the links, a frame, and each
# record. A code goes from a value to a place in few ways (Machine/group.bend): it shifts the address of a cell, in bytes, by 2, or the number of a frame by 1, and adds a number.

# c: of the slice, else of the cells
type Area is Data:
  Area{c: Bool, a: Nat, n: U32}

def Areas() -> Data:
  List<&2, Area>

def Nth(rs: Areas(), r: Nat) -> Area:
  match rs r:
    case Nil{} _:
      Area{True{}, 0n, 0}
    case Con{x, _} 0n:
      x
    case Con{_, rest} 1n+p:
      Nth(rest, p)

def Area.c(x: Area) -> Bool:
  match x:
    case Area{c, _, _}:
      c

def Area.a(x: Area) -> Nat:
  match x:
    case Area{_, a, _}:
      a

def Area.n(x: Area) -> U32:
  match x:
    case Area{_, _, n}:
      n

# the first word of the area r
def First(+rs: Areas(), +r: Nat) -> U32:
  Gr.U(Nat.double(Area.a(Nth(rs, r))))

def Quad(+q: U32) -> U32:
  U32.add(U32.add(q, q), U32.add(q, q))

# Num: a number. Ptr: the address in bytes of the word q of the area r. Wrd: its number among the words. Hlf: the number of the area among those of 64 bits
type Val is Data:
  Num{x: U32}
  Ptr{r: Nat, q: U32}
  Wrd{r: Nat, q: U32}
  Hlf{r: Nat}

def Real(v: Val, +rs: Areas()) -> U32:
  match v:
    case Num{x}:
      x
    case Ptr{r, q}:
      U32.add(Gr.U(Nat.mul(8n, Area.a(Nth(rs, r)))), Quad(q))
    case Wrd{+r, q}:
      U32.add(First(rs, r), q)
    case Hlf{r}:
      Gr.U(Area.a(Nth(rs, r)))

# What an operation gives
# -----------------------

type Way is Data:
  Way.add{}
  Way.sub{}
  Way.shl{}
  Way.shr{}
  Way.eq{}
  Way.ne{}
  Way.any{}

def Way.of(o: Sh.Bin) -> Way:
  match o:
    case Sh.Bin.add{}:
      Way.add{}
    case Sh.Bin.sub{}:
      Way.sub{}
    case Sh.Bin.shl{}:
      Way.shl{}
    case Sh.Bin.shr{}:
      Way.shr{}
    case Sh.Bin.eq{}:
      Way.eq{}
    case Sh.Bin.ne{}:
      Way.ne{}
    case _:
      Way.any{}

# as numbers. low: whether y is below 32
def Plain(low: Bool, +o: Sh.Bin, +x: U32, +y: U32) -> Maybe<&2, U32>:
  Bool.pick(Maybe<&2, U32>, low, C.Shifted(o, x, y), Me.Bin.eval(o, x, y))

def Nums(m: Maybe<&2, U32>) -> Maybe<&2, Val>:
  Maybe.map(&2, U32, Val, x => Num{x}, m)

# y has 4 as a factor
def Is.quad(+y: U32) -> Bool:
  U32.is_eq(Quad(O.Right(y, 2n)), y)

def Has(+rs: Areas(), +r: Nat, +q: U32) -> Bool:
  Nat.is_lt(r, List.length(&2, Area, rs)) && U32.is_lt(q, Area.n(Nth(rs, r)))

# a word of the area, or its end
def Up.to(+rs: Areas(), +r: Nat, +q: U32) -> Bool:
  Nat.is_lt(r, List.length(&2, Area, rs)) && U32.is_le(q, Area.n(Nth(rs, r)))

# a cell of the memory, whose address is not 0
def Is.cell(+rs: Areas(), +r: Nat, +q: U32) -> Bool:
  Has(rs, r, q) && Bool.not(Area.c(Nth(rs, r)))

def Op.ptr(k: Way, +r: Nat, +q: U32, +y: U32, +rs: Areas(), +rest0: Maybe<&2, Val>) -> Maybe<&2, Val>:
  match k:
    case Way.add{}:
      Bool.pick(Maybe<&2, Val>, Is.quad(y), Some{Ptr{r, U32.add(q, O.Right(y, 2n))}}, rest0)
    case Way.shr{}:
      Bool.pick(Maybe<&2, Val>, U32.is_eq(y, 2) && Up.to(rs, r, q), Some{Wrd{r, q}}, rest0)
    case Way.eq{}:
      Bool.pick(Maybe<&2, Val>, U32.is_eq(y, 0) && Is.cell(rs, r, q), Some{Num{0}}, rest0)
    case Way.ne{}:
      Bool.pick(Maybe<&2, Val>, U32.is_eq(y, 0) && Is.cell(rs, r, q), Some{Num{1}}, rest0)
    case _:
      rest0

def Op.wrd(k: Way, +r: Nat, +q: U32, +y: U32, +rest0: Maybe<&2, Val>) -> Maybe<&2, Val>:
  match k:
    case Way.add{}:
      Some{Wrd{r, U32.add(q, y)}}
    case Way.sub{}:
      Some{Wrd{r, U32.sub(q, y)}}
    case _:
      rest0

def Op.hlf(k: Way, +r: Nat, +y: U32, +rest0: Maybe<&2, Val>) -> Maybe<&2, Val>:
  match k:
    case Way.shl{}:
      Bool.pick(Maybe<&2, Val>, U32.is_eq(y, 1), Some{Wrd{r, 0}}, rest0)
    case _:
      rest0

def Op(+low: Bool, +o: Sh.Bin, +a: Val, +b: Val, +rs: Areas()) -> Maybe<&2, Val>:
  match a b:
    case Num{+x} Num{+y}:
      Nums(Plain(low, o, x, y))
    case Ptr{+r, +q} Num{+y}:
      Op.ptr(Way.of(o), r, q, y, rs, Nums(Plain(low, o, Real(Ptr{r, q}, rs), y)))
    case Wrd{+r, +q} Num{+y}:
      Op.wrd(Way.of(o), r, q, y, Nums(Plain(low, o, Real(Wrd{r, q}, rs), y)))
    case Hlf{+r} Num{+y}:
      Op.hlf(Way.of(o), r, y, Nums(Plain(low, o, Real(Hlf{r}, rs), y)))
    case +a +b:
      Nums(Plain(low, o, Real(a, rs), Real(b, rs)))

# What is asked of the areas
# --------------------------

def End(+a: Nat, +n: U32) -> Nat:
  Nat.add(Nat.double(a), U32.to_nat(n))

# 32 bits hold each address in it, and that of a cell is not 0
def Area.fits(x: Area) -> Data:
  match x:
    case Area{c, +a, +n}:
      K.P2({N.fits(Nu.n32(), Nat.double(Nat.double(End(a, n)))) == True{} : Bool}, {c || Nat.is_le(1n, a) == True{} : Bool})

# no word is in both
def Area.apart(x: Area, y: Area) -> Bool:
  match x y:
    case Area{c, +a, +n} Area{d, +b, +m}:
      Bool.not(C.Both(c, d)) || (Nat.is_le(End(a, n), Nat.double(b)) || Nat.is_le(End(b, m), Nat.double(a)))

def Areas.apart(+x: Area, rs: Areas()) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{y, rest}:
      K.P2({Area.apart(x, y) == True{} : Bool}, Areas.apart(x, rest))

def Areas.fine(rs: Areas()) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      K.P2(Area.fits(x), K.P2(Areas.apart(x, rest), Areas.fine(rest)))

# Their numbers
# -------------

def fits.at(rs: Areas(), r: Nat, f: Areas.fine(rs), h: {Nat.is_lt(r, List.length(&2, Area, rs)) == True{} : Bool}) -> Area.fits(Nth(rs, r)):
  match rs r f:
    case Nil{} +r _:
      K.lt.zero(Area.fits(Nth(Nil{}, r)), r, h)
    case Con{+x, +rest} 0n Tuple{a, _}:
      a
    case Con{+x, +rest} 1n+(+p) Tuple{_, (_, more)}:
      fits.at(rest, p, more, h)

# the number of the word q
def up.fits(+a: Nat, +n: U32, +q: U32, +f: {N.fits(Nu.n32(), Nat.double(Nat.double(End(a, n)))) == True{} : Bool}, +h: Li.Le(U32.to_nat(q), U32.to_nat(n))) -> {N.fits(Nu.n32(), Nat.double(Nat.double(Nat.add(Nat.double(a), U32.to_nat(q))))) == True{} : Bool}:
  +x = Nat.add(Nat.double(a), U32.to_nat(q))
  +y = End(a, n)
  N.fits.le(Nu.n32(), Nat.double(Nat.double(x)), Nat.double(Nat.double(y)), K.double.le(Nat.double(x), Nat.double(y), K.double.le(x, y, K.le.mono(Nat.double(a), U32.to_nat(q), U32.to_nat(n), h))), f)

def end.fits(+a: Nat, +n: U32, +q: U32, +f: {N.fits(Nu.n32(), Nat.double(Nat.double(End(a, n)))) == True{} : Bool}, +h: {U32.is_lt(q, n) == True{} : Bool}) -> {N.fits(Nu.n32(), Nat.double(Nat.double(Nat.add(Nat.double(a), U32.to_nat(q))))) == True{} : Bool}:
  up.fits(a, n, q, f, K.lt.weak(U32.to_nat(q), U32.to_nat(n), No.lt.nat(q, n, h)))

def as.nat(+q: U32) -> {Gr.U(U32.to_nat(q)) == q : U32}:
  Equal.trans(U32, Gr.U(U32.to_nat(q)), U32.from_nat(U32.to_nat(q)), q, Equal.sym(U32, U32.from_nat(U32.to_nat(q)), Gr.U(U32.to_nat(q)), N.u32.from(U32.to_nat(q))), Nt.from.to(q))

def word.nat(+a: Nat, +q: U32) -> {U32.add(Gr.U(Nat.double(a)), q) == Gr.U(Nat.add(Nat.double(a), U32.to_nat(q))) : U32}:
  %as.nat(q) : {U32.add(Gr.U(Nat.double(a)), _) == Gr.U(Nat.add(Nat.double(a), U32.to_nat(q))) : U32}
  Equal.sym(U32, Gr.U(Nat.add(Nat.double(a), U32.to_nat(q))), U32.add(Gr.U(Nat.double(a)), Gr.U(U32.to_nat(q))), Gr.nat(Nat.double(a), U32.to_nat(q)))

def quad.nat(+m: Nat) -> {Quad(Gr.U(m)) == Gr.U(Nat.double(Nat.double(m))) : U32}:
  +e = {Li.E.d{Li.E.d{Li.E.v{0n}}} : Li.E}
  +g = {Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}} : Li.Ex}
  %Equal.sym(Nat, Nat.double(Nat.double(m)), Nat.add(Nat.add(m, m), Nat.add(m, m)), Equal.trans(Nat, Nat.double(Nat.double(m)), Li.ev(Li.E.ex(e), [m]), Nat.add(Nat.add(m, m), Nat.add(m, m)), Equal.sym(Nat, Li.ev(Li.E.ex(e), [m]), Nat.double(Nat.double(m)), Li.ev.ex(e, [m])), Li.lineq([m], Li.E.ex(e), g, {==}))) : {Quad(Gr.U(m)) == Gr.U(_) : U32}
  %Equal.sym(U32, Gr.U(Nat.add(Nat.add(m, m), Nat.add(m, m))), U32.add(Gr.U(Nat.add(m, m)), Gr.U(Nat.add(m, m))), Gr.nat(Nat.add(m, m), Nat.add(m, m))) : {Quad(Gr.U(m)) == _ : U32}
  %Equal.sym(U32, Gr.U(Nat.add(m, m)), U32.add(Gr.U(m), Gr.U(m)), Gr.nat(m, m)) : {Quad(Gr.U(m)) == U32.add(_, _) : U32}
  {==}

def eight(+a: Nat) -> {Nat.mul(8n, a) == Nat.double(Nat.double(Nat.double(a))) : Nat}:
  +e = {Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}} : Li.E}
  Equal.trans(Nat, Nat.mul(8n, a), Li.ev(Li.E.ex(e), [a]), Nat.double(Nat.double(Nat.double(a))), Li.lineq([a], Li.Ex.mul{8n, Li.Ex.v{0n}}, Li.E.ex(e), {==}), Li.ev.ex(e, [a]))

def double.add(+x: Nat, +y: Nat) -> {Nat.add(Nat.double(Nat.double(x)), Nat.double(Nat.double(y))) == Nat.double(Nat.double(Nat.add(x, y))) : Nat}:
  +e = {Li.E.d{Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}} : Li.E}
  +g = {Li.E.a{Li.E.d{Li.E.d{Li.E.v{0n}}}, Li.E.d{Li.E.d{Li.E.v{1n}}}} : Li.E}
  Equal.trans(Nat, Li.Ev(g, [x, y]), Li.ev(Li.E.ex(g), [x, y]), Li.Ev(e, [x, y]), Equal.sym(Nat, Li.ev(Li.E.ex(g), [x, y]), Li.Ev(g, [x, y]), Li.ev.ex(g, [x, y])),
    Equal.trans(Nat, Li.ev(Li.E.ex(g), [x, y]), Li.ev(Li.E.ex(e), [x, y]), Li.Ev(e, [x, y]), Li.lineq([x, y], Li.E.ex(g), Li.E.ex(e), {==}), Li.ev.ex(e, [x, y])))

# the address of the word q in bytes is 4 times its number
def bytes.nat(+a: Nat, +q: U32) -> {U32.add(Gr.U(Nat.mul(8n, a)), Quad(q)) == Gr.U(Nat.double(Nat.double(Nat.add(Nat.double(a), U32.to_nat(q))))) : U32}:
  +m = U32.to_nat(q)
  +d = Nat.double(a)
  %as.nat(q) : {U32.add(Gr.U(Nat.mul(8n, a)), Quad(_)) == Gr.U(Nat.double(Nat.double(Nat.add(d, m)))) : U32}
  %Equal.sym(U32, Quad(Gr.U(m)), Gr.U(Nat.double(Nat.double(m))), quad.nat(m)) : {U32.add(Gr.U(Nat.mul(8n, a)), _) == Gr.U(Nat.double(Nat.double(Nat.add(d, m)))) : U32}
  %Equal.sym(Nat, Nat.mul(8n, a), Nat.double(Nat.double(d)), eight(a)) : {U32.add(Gr.U(_), Gr.U(Nat.double(Nat.double(m)))) == Gr.U(Nat.double(Nat.double(Nat.add(d, m)))) : U32}
  %double.add(d, m) : {U32.add(Gr.U(Nat.double(Nat.double(d))), Gr.U(Nat.double(Nat.double(m)))) == Gr.U(_) : U32}
  Equal.sym(U32, Gr.U(Nat.add(Nat.double(Nat.double(d)), Nat.double(Nat.double(m)))), U32.add(Gr.U(Nat.double(Nat.double(d))), Gr.U(Nat.double(Nat.double(m)))), Gr.nat(Nat.double(Nat.double(d)), Nat.double(Nat.double(m))))

def Zero(+x: U32) -> Bool:
  U32.is_eq(x, 0)

def half.twice(+m: Nat) -> {No.halved(2n, Nat.double(Nat.double(m))) == m : Nat}:
  %Equal.sym(Nat, No.half(Nat.double(Nat.double(m))), Nat.double(m), Sw.half.double(Nat.double(m))) : {No.half(_) == m : Nat}
  Sw.half.double(m)

def le.double(+m: Nat) -> Li.Le(m, Nat.double(m)):
  +e = {Li.E.d{Li.E.v{0n}} : Li.E}
  %Li.ev.ex(e, [m]) : Li.Le(m, _)
  Li.lin([m], [], Li.Ex.v{0n}, Li.E.ex(e), {==}, {==})

def quad.fits(+m: Nat, h: {N.fits(Nu.n32(), Nat.double(Nat.double(m))) == True{} : Bool}) -> {N.fits(Nu.n32(), m) == True{} : Bool}:
  N.fits.le(Nu.n32(), m, Nat.double(Nat.double(m)), K.le.trans(m, Nat.double(m), Nat.double(Nat.double(m)), le.double(m), le.double(Nat.double(m))), h)

def ne.is(+x: U32) -> {Bool.not(Zero(x)) == U32.is_ne(x, 0) : Bool}:
  {==}

def quarter(+m: Nat, +f: {N.fits(Nu.n32(), Nat.double(Nat.double(m))) == True{} : Bool}) -> {O.Right(Gr.U(Nat.double(Nat.double(m))), 2n) == Gr.U(m) : U32}:
  %half.twice(m) : {O.Right(Gr.U(Nat.double(Nat.double(m))), 2n) == Gr.U(_) : U32}
  Fn.right(2n, Nat.double(Nat.double(m)), f)

def shifted.of(x: Area, +q: U32, f: Area.fits(x), +h: {U32.is_le(q, Area.n(x)) == True{} : Bool}) -> {O.Right(U32.add(Gr.U(Nat.mul(8n, Area.a(x))), Quad(q)), 2n) == U32.add(Gr.U(Nat.double(Area.a(x))), q) : U32}:
  match x f:
    case Area{_, +a, +n} Tuple{+f, _}:
      +m = Nat.add(Nat.double(a), U32.to_nat(q))
      %Equal.sym(U32, U32.add(Gr.U(Nat.mul(8n, a)), Quad(q)), Gr.U(Nat.double(Nat.double(m))), bytes.nat(a, q)) : {O.Right(_, 2n) == U32.add(Gr.U(Nat.double(a)), q) : U32}
      %Equal.sym(U32, U32.add(Gr.U(Nat.double(a)), q), Gr.U(m), word.nat(a, q)) : {O.Right(Gr.U(Nat.double(Nat.double(m))), 2n) == _ : U32}
      quarter(m, up.fits(a, n, q, f, No.le.nat(q, n, h)))

# the address of a word, by 2 bits, is its number
def shifted(+rs: Areas(), +r: Nat, +q: U32, +fi: Areas.fine(rs), +h: {Up.to(rs, r, q) == True{} : Bool}) -> {O.Right(Real(Ptr{r, q}, rs), 2n) == Real(Wrd{r, q}, rs) : U32}:
  shifted.of(Nth(rs, r), q, fits.at(rs, r, fi, K.and.l(Nat.is_lt(r, List.length(&2, Area, rs)), U32.is_le(q, Area.n(Nth(rs, r))), h)), K.and.r(Nat.is_lt(r, List.length(&2, Area, rs)), U32.is_le(q, Area.n(Nth(rs, r))), h))

# the address of a cell is not 0
def big.not(m: Nat, +f: {N.fits(Nu.n32(), Nat.double(Nat.double(m))) == True{} : Bool}, +h: Li.Le(1n, m)) -> {Zero(Gr.U(Nat.double(Nat.double(m)))) == False{} : Bool}:
  match m:
    case 0n:
      K.ff(({Zero(Gr.U(0n)) == False{} : Bool}), h)
    case 1n+(+p):
      +x : Nat = 4n+Nat.double(Nat.double(p))
      %Equal.sym(Bool, Zero(Gr.U(x)), Nat.is_eq(U32.to_nat(Gr.U(x)), 0n), Nt.eq.to(Gr.U(x), 0)) : {_ == False{} : Bool}
      %Equal.sym(Nat, U32.to_nat(Gr.U(x)), x, N.fits.eq(Nu.n32(), x, f)) : {Nat.is_eq(_, 0n) == False{} : Bool}
      {==}

def twice.one(a: Nat, h: Li.Le(1n, a)) -> Li.Le(1n, Nat.double(a)):
  match a:
    case 0n:
      K.ff(Li.Le(1n, 0n), h)
    case 1n+_:
      {==}

def cell.of(x: Area, +q: U32, f: Area.fits(x), +h: {U32.is_lt(q, Area.n(x)) == True{} : Bool}, +c: {Bool.not(Area.c(x)) == True{} : Bool}) -> {Zero(U32.add(Gr.U(Nat.mul(8n, Area.a(x))), Quad(q))) == False{} : Bool}:
  match x f:
    case Area{True{}, +a, +n} _:
      K.ff(({Zero(U32.add(Gr.U(Nat.mul(8n, a)), Quad(q))) == False{} : Bool}), c)
    case Area{False{}, +a, +n} Tuple{+f, +g}:
      +m = Nat.add(Nat.double(a), U32.to_nat(q))
      %Equal.sym(U32, U32.add(Gr.U(Nat.mul(8n, a)), Quad(q)), Gr.U(Nat.double(Nat.double(m))), bytes.nat(a, q)) : {Zero(_) == False{} : Bool}
      big.not(m, end.fits(a, n, q, f, h), K.le.trans(1n, Nat.double(a), m, twice.one(a, g), K.le.add(Nat.double(a), U32.to_nat(q))))

def cell(+rs: Areas(), +r: Nat, +q: U32, +fi: Areas.fine(rs), +h: {Is.cell(rs, r, q) == True{} : Bool}) -> {Zero(Real(Ptr{r, q}, rs)) == False{} : Bool}:
  +a = Nat.is_lt(r, List.length(&2, Area, rs))
  +b = U32.is_lt(q, Area.n(Nth(rs, r)))
  +c = Bool.not(Area.c(Nth(rs, r)))
  +g = {K.and.l(a && b, c, h) : {a && b == True{} : Bool}}
  cell.of(Nth(rs, r), q, fits.at(rs, r, fi, K.and.l(a, b, g)), K.and.r(a, b, g), K.and.r(a && b, c, h))

# Operations
# ----------

def Gives(+m: Maybe<&2, U32>, +v: Val, +rs: Areas()) -> Data:
  {m == Some{Real(v, rs)} : Maybe<&2, U32>}

def nums(m: Maybe<&2, U32>, +v: Val, +rs: Areas(), h: {Nums(m) == Some{v} : Maybe<&2, Val>}) -> Gives(m, v, rs):
  match m:
    case None{}:
      K.none.some(Val, Gives(None{}, v, rs), v, h)
    case Some{+x}:
      %K.some.inj(Val, Num{x}, v, h) : Gives(Some{x}, _, rs)
      {==}

def plain(low: Bool, +o: Sh.Bin, +x: U32, +y: U32, +v: Val, +rs: Areas(), l: {low == True{} : Bool} -> C.Low(y), h: {Nums(Plain(low, o, x, y)) == Some{v} : Maybe<&2, Val>}) -> Gives(Me.Bin.eval(o, x, y), v, rs):
  match low:
    case True{}:
      Equal.trans(Maybe<&2, U32>, Me.Bin.eval(o, x, y), C.Shifted(o, x, y), Some{Real(v, rs)}, Equal.sym(Maybe<&2, U32>, C.Shifted(o, x, y), Me.Bin.eval(o, x, y), C.shifted(o, x, y, l({==}))), nums(C.Shifted(o, x, y), v, rs, h))
    case False{}:
      nums(Me.Bin.eval(o, x, y), v, rs, h)

# a special value when q, else the plain one
def special(q: Bool, +low: Bool, +o: Sh.Bin, +x: U32, +y: U32, +w: Val, +v: Val, +rs: Areas(), l: {low == True{} : Bool} -> C.Low(y), yes: {q == True{} : Bool} -> Gives(Me.Bin.eval(o, x, y), w, rs), h: {Bool.pick(Maybe<&2, Val>, q, Some{w}, Nums(Plain(low, o, x, y))) == Some{v} : Maybe<&2, Val>}) -> Gives(Me.Bin.eval(o, x, y), v, rs):
  match q:
    case True{}:
      %K.some.inj(Val, w, v, h) : Gives(Me.Bin.eval(o, x, y), _, rs)
      yes({==})
    case False{}:
      plain(low, o, x, y, v, rs, l, h)

def ptr.add(+rs: Areas(), +r: Nat, +q: U32, +y: U32, h: {Is.quad(y) == True{} : Bool}) -> Gives(Some{U32.add(Real(Ptr{r, q}, rs), y)}, Ptr{r, U32.add(q, O.Right(y, 2n))}, rs):
  +b = Gr.U(Nat.mul(8n, Area.a(Nth(rs, r))))
  +z = O.Right(y, 2n)
  +d = {Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.a{Gr.G.v{1n}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{1n}, Gr.G.v{1n}}}}, Gr.G.a{Gr.G.a{Gr.G.v{2n}, Gr.G.v{2n}}, Gr.G.a{Gr.G.v{2n}, Gr.G.v{2n}}}} : Gr.G}
  +s = {Gr.G.a{Gr.G.v{1n}, Gr.G.v{2n}} : Gr.G}
  %No.eq.of(Quad(z), y, h) : {Some{U32.add(U32.add(b, Quad(q)), _)} == Some{U32.add(b, Quad(U32.add(q, z)))} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.add(U32.add(b, Quad(q)), Quad(z)), U32.add(b, Quad(U32.add(q, z))), Gr.eq(Nil{}, [b, q, z], d, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.a{s, s}, Gr.G.a{s, s}}}, {==}))

def ptr.shr(+rs: Areas(), +r: Nat, +q: U32, +y: U32, +fi: Areas.fine(rs), +h: {U32.is_eq(y, 2) && Up.to(rs, r, q) == True{} : Bool}) -> Gives(Me.Bin.eval(Sh.Bin.shr{}, Real(Ptr{r, q}, rs), y), Wrd{r, q}, rs):
  %Equal.sym(U32, y, 2, No.eq.of(y, 2, K.and.l(U32.is_eq(y, 2), Up.to(rs, r, q), h))) : Gives(Me.Bin.eval(Sh.Bin.shr{}, Real(Ptr{r, q}, rs), _), Wrd{r, q}, rs)
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, O.Right(Real(Ptr{r, q}, rs), 2n), Real(Wrd{r, q}, rs), shifted(rs, r, q, fi, K.and.r(U32.is_eq(y, 2), Up.to(rs, r, q), h)))

def ptr.eq(+rs: Areas(), +r: Nat, +q: U32, +y: U32, +fi: Areas.fine(rs), +h: {U32.is_eq(y, 0) && Is.cell(rs, r, q) == True{} : Bool}) -> K.P2(Gives(Me.Bin.eval(Sh.Bin.eq{}, Real(Ptr{r, q}, rs), y), Num{0}, rs), Gives(Me.Bin.eval(Sh.Bin.ne{}, Real(Ptr{r, q}, rs), y), Num{1}, rs)):
  +x = Real(Ptr{r, q}, rs)
  %Equal.sym(U32, y, 0, No.eq.of(y, 0, K.and.l(U32.is_eq(y, 0), Is.cell(rs, r, q), h))) : K.P2(Gives(Me.Bin.eval(Sh.Bin.eq{}, x, _), Num{0}, rs), Gives(Me.Bin.eval(Sh.Bin.ne{}, x, _), Num{1}, rs))
  +e = {cell(rs, r, q, fi, K.and.r(U32.is_eq(y, 0), Is.cell(rs, r, q), h)) : {Zero(x) == False{} : Bool}}
  ((%Equal.sym(Bool, Zero(x), False{}, e) : {Some{Me.Bit(_)} == Some{0} : Maybe<&2, U32>}; {==}), (%ne.is(x) : {Some{Me.Bit(_)} == Some{1} : Maybe<&2, U32>}; %Equal.sym(Bool, Zero(x), False{}, e) : {Some{Me.Bit(Bool.not(_))} == Some{1} : Maybe<&2, U32>}; {==}))

def hlf.shl(+rs: Areas(), +r: Nat, +y: U32, +h: {U32.is_eq(y, 1) == True{} : Bool}) -> Gives(Me.Bin.eval(Sh.Bin.shl{}, Real(Hlf{r}, rs), y), Wrd{r, 0}, rs):
  +a = Area.a(Nth(rs, r))
  %Equal.sym(U32, y, 1, No.eq.of(y, 1, h)) : Gives(Me.Bin.eval(Sh.Bin.shl{}, Gr.U(a), _), Wrd{r, 0}, rs)
  %Equal.sym(U32, U32.add(Gr.U(Nat.double(a)), 0), Gr.U(Nat.double(a)), Gr.zero(Gr.U(Nat.double(a)))) : {Some{O.Left(Gr.U(a), 1n)} == Some{_} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, O.Left(Gr.U(a), 1n), Gr.U(Nat.double(a)), Fn.left(1n, a))

def op.ptr(o: Sh.Bin, +low: Bool, +r: Nat, +q: U32, +y: U32, +rs: Areas(), +v: Val, +fi: Areas.fine(rs), l: {low == True{} : Bool} -> C.Low(y), h: {Op.ptr(Way.of(o), r, q, y, rs, Nums(Plain(low, o, Real(Ptr{r, q}, rs), y))) == Some{v} : Maybe<&2, Val>}) -> Gives(Me.Bin.eval(o, Real(Ptr{r, q}, rs), y), v, rs):
  match o:
    case Sh.Bin.add{}:
      special(Is.quad(y), low, Sh.Bin.add{}, Real(Ptr{r, q}, rs), y, Ptr{r, U32.add(q, O.Right(y, 2n))}, v, rs, l, e => ptr.add(rs, r, q, y, e), h)
    case Sh.Bin.sub{}:
      plain(low, Sh.Bin.sub{}, Real(Ptr{r, q}, rs), y, v, rs, l, h)
    case Sh.Bin.mul{}:
      plain(low, Sh.Bin.mul{}, Real(Ptr{r, q}, rs), y, v, rs, l, h)
    case Sh.Bin.div{}:
      plain(low, Sh.Bin.div{}, Real(Ptr{r, q}, rs), y, v, rs, l, h)
    case Sh.Bin.mod{}:
      plain(low, Sh.Bin.mod{}, Real(Ptr{r, q}, rs), y, v, rs, l, h)
    case Sh.Bin.and{}:
      plain(low, Sh.Bin.and{}, Real(Ptr{r, q}, rs), y, v, rs, l, h)
    case Sh.Bin.or{}:
      plain(low, Sh.Bin.or{}, Real(Ptr{r, q}, rs), y, v, rs, l, h)
    case Sh.Bin.xor{}:
      plain(low, Sh.Bin.xor{}, Real(Ptr{r, q}, rs), y, v, rs, l, h)
    case Sh.Bin.shl{}:
      plain(low, Sh.Bin.shl{}, Real(Ptr{r, q}, rs), y, v, rs, l, h)
    case Sh.Bin.shr{}:
      special(U32.is_eq(y, 2) && Up.to(rs, r, q), low, Sh.Bin.shr{}, Real(Ptr{r, q}, rs), y, Wrd{r, q}, v, rs, l, e => ptr.shr(rs, r, q, y, fi, e), h)
    case Sh.Bin.eq{}:
      special(U32.is_eq(y, 0) && Is.cell(rs, r, q), low, Sh.Bin.eq{}, Real(Ptr{r, q}, rs), y, Num{0}, v, rs, l, e => K.p2.fst(Gives(Me.Bin.eval(Sh.Bin.eq{}, Real(Ptr{r, q}, rs), y), Num{0}, rs), Gives(Me.Bin.eval(Sh.Bin.ne{}, Real(Ptr{r, q}, rs), y), Num{1}, rs), ptr.eq(rs, r, q, y, fi, e)), h)
    case Sh.Bin.ne{}:
      special(U32.is_eq(y, 0) && Is.cell(rs, r, q), low, Sh.Bin.ne{}, Real(Ptr{r, q}, rs), y, Num{1}, v, rs, l, e => K.p2.snd(Gives(Me.Bin.eval(Sh.Bin.eq{}, Real(Ptr{r, q}, rs), y), Num{0}, rs), Gives(Me.Bin.eval(Sh.Bin.ne{}, Real(Ptr{r, q}, rs), y), Num{1}, rs), ptr.eq(rs, r, q, y, fi, e)), h)
    case Sh.Bin.lt{}:
      plain(low, Sh.Bin.lt{}, Real(Ptr{r, q}, rs), y, v, rs, l, h)
    case Sh.Bin.ge{}:
      plain(low, Sh.Bin.ge{}, Real(Ptr{r, q}, rs), y, v, rs, l, h)
def op.wrd(o: Sh.Bin, +low: Bool, +r: Nat, +q: U32, +y: U32, +rs: Areas(), +v: Val, l: {low == True{} : Bool} -> C.Low(y), h: {Op.wrd(Way.of(o), r, q, y, Nums(Plain(low, o, Real(Wrd{r, q}, rs), y))) == Some{v} : Maybe<&2, Val>}) -> Gives(Me.Bin.eval(o, Real(Wrd{r, q}, rs), y), v, rs):
  match o:
    case Sh.Bin.add{}:
      (%K.some.inj(Val, Wrd{r, U32.add(q, y)}, v, h) : Gives(Some{U32.add(Real(Wrd{r, q}, rs), y)}, _, rs); Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.add(U32.add(First(rs, r), q), y), U32.add(First(rs, r), U32.add(q, y)), Gr.assoc(First(rs, r), q, y)))
    case Sh.Bin.sub{}:
      (%K.some.inj(Val, Wrd{r, U32.sub(q, y)}, v, h) : Gives(Some{U32.sub(Real(Wrd{r, q}, rs), y)}, _, rs); Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.sub(U32.add(First(rs, r), q), y), U32.add(First(rs, r), U32.sub(q, y)), Gr.eq(Nil{}, [First(rs, r), q, y], Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.v{2n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.s{Gr.G.v{1n}, Gr.G.v{2n}}}, {==})))
    case Sh.Bin.mul{}:
      plain(low, Sh.Bin.mul{}, Real(Wrd{r, q}, rs), y, v, rs, l, h)
    case Sh.Bin.div{}:
      plain(low, Sh.Bin.div{}, Real(Wrd{r, q}, rs), y, v, rs, l, h)
    case Sh.Bin.mod{}:
      plain(low, Sh.Bin.mod{}, Real(Wrd{r, q}, rs), y, v, rs, l, h)
    case Sh.Bin.and{}:
      plain(low, Sh.Bin.and{}, Real(Wrd{r, q}, rs), y, v, rs, l, h)
    case Sh.Bin.or{}:
      plain(low, Sh.Bin.or{}, Real(Wrd{r, q}, rs), y, v, rs, l, h)
    case Sh.Bin.xor{}:
      plain(low, Sh.Bin.xor{}, Real(Wrd{r, q}, rs), y, v, rs, l, h)
    case Sh.Bin.shl{}:
      plain(low, Sh.Bin.shl{}, Real(Wrd{r, q}, rs), y, v, rs, l, h)
    case Sh.Bin.shr{}:
      plain(low, Sh.Bin.shr{}, Real(Wrd{r, q}, rs), y, v, rs, l, h)
    case Sh.Bin.eq{}:
      plain(low, Sh.Bin.eq{}, Real(Wrd{r, q}, rs), y, v, rs, l, h)
    case Sh.Bin.ne{}:
      plain(low, Sh.Bin.ne{}, Real(Wrd{r, q}, rs), y, v, rs, l, h)
    case Sh.Bin.lt{}:
      plain(low, Sh.Bin.lt{}, Real(Wrd{r, q}, rs), y, v, rs, l, h)
    case Sh.Bin.ge{}:
      plain(low, Sh.Bin.ge{}, Real(Wrd{r, q}, rs), y, v, rs, l, h)
def op.hlf(o: Sh.Bin, +low: Bool, +r: Nat, +y: U32, +rs: Areas(), +v: Val, l: {low == True{} : Bool} -> C.Low(y), h: {Op.hlf(Way.of(o), r, y, Nums(Plain(low, o, Real(Hlf{r}, rs), y))) == Some{v} : Maybe<&2, Val>}) -> Gives(Me.Bin.eval(o, Real(Hlf{r}, rs), y), v, rs):
  match o:
    case Sh.Bin.add{}:
      plain(low, Sh.Bin.add{}, Real(Hlf{r}, rs), y, v, rs, l, h)
    case Sh.Bin.sub{}:
      plain(low, Sh.Bin.sub{}, Real(Hlf{r}, rs), y, v, rs, l, h)
    case Sh.Bin.mul{}:
      plain(low, Sh.Bin.mul{}, Real(Hlf{r}, rs), y, v, rs, l, h)
    case Sh.Bin.div{}:
      plain(low, Sh.Bin.div{}, Real(Hlf{r}, rs), y, v, rs, l, h)
    case Sh.Bin.mod{}:
      plain(low, Sh.Bin.mod{}, Real(Hlf{r}, rs), y, v, rs, l, h)
    case Sh.Bin.and{}:
      plain(low, Sh.Bin.and{}, Real(Hlf{r}, rs), y, v, rs, l, h)
    case Sh.Bin.or{}:
      plain(low, Sh.Bin.or{}, Real(Hlf{r}, rs), y, v, rs, l, h)
    case Sh.Bin.xor{}:
      plain(low, Sh.Bin.xor{}, Real(Hlf{r}, rs), y, v, rs, l, h)
    case Sh.Bin.shl{}:
      special(U32.is_eq(y, 1), low, Sh.Bin.shl{}, Real(Hlf{r}, rs), y, Wrd{r, 0}, v, rs, l, e => hlf.shl(rs, r, y, e), h)
    case Sh.Bin.shr{}:
      plain(low, Sh.Bin.shr{}, Real(Hlf{r}, rs), y, v, rs, l, h)
    case Sh.Bin.eq{}:
      plain(low, Sh.Bin.eq{}, Real(Hlf{r}, rs), y, v, rs, l, h)
    case Sh.Bin.ne{}:
      plain(low, Sh.Bin.ne{}, Real(Hlf{r}, rs), y, v, rs, l, h)
    case Sh.Bin.lt{}:
      plain(low, Sh.Bin.lt{}, Real(Hlf{r}, rs), y, v, rs, l, h)
    case Sh.Bin.ge{}:
      plain(low, Sh.Bin.ge{}, Real(Hlf{r}, rs), y, v, rs, l, h)
# AN OPERATION on two values gives what Op says
def op(+low: Bool, +o: Sh.Bin, a: Val, b: Val, +rs: Areas(), +v: Val, +fi: Areas.fine(rs), l: {low == True{} : Bool} -> C.Low(Real(b, rs)), h: {Op(low, o, a, b, rs) == Some{v} : Maybe<&2, Val>}) -> Gives(Me.Bin.eval(o, Real(a, rs), Real(b, rs)), v, rs):
  match a b:
    case Num{+x} Num{+y}:
      plain(low, o, Real(Num{x}, rs), Real(Num{y}, rs), v, rs, l, h)
    case Num{+x} Ptr{+k, +j}:
      plain(low, o, Real(Num{x}, rs), Real(Ptr{k, j}, rs), v, rs, l, h)
    case Num{+x} Wrd{+k, +j}:
      plain(low, o, Real(Num{x}, rs), Real(Wrd{k, j}, rs), v, rs, l, h)
    case Num{+x} Hlf{+k}:
      plain(low, o, Real(Num{x}, rs), Real(Hlf{k}, rs), v, rs, l, h)
    case Ptr{+r, +q} Num{+y}:
      op.ptr(o, low, r, q, y, rs, v, fi, l, h)
    case Ptr{+r, +q} Ptr{+k, +j}:
      plain(low, o, Real(Ptr{r, q}, rs), Real(Ptr{k, j}, rs), v, rs, l, h)
    case Ptr{+r, +q} Wrd{+k, +j}:
      plain(low, o, Real(Ptr{r, q}, rs), Real(Wrd{k, j}, rs), v, rs, l, h)
    case Ptr{+r, +q} Hlf{+k}:
      plain(low, o, Real(Ptr{r, q}, rs), Real(Hlf{k}, rs), v, rs, l, h)
    case Wrd{+r, +q} Num{+y}:
      op.wrd(o, low, r, q, y, rs, v, l, h)
    case Wrd{+r, +q} Ptr{+k, +j}:
      plain(low, o, Real(Wrd{r, q}, rs), Real(Ptr{k, j}, rs), v, rs, l, h)
    case Wrd{+r, +q} Wrd{+k, +j}:
      plain(low, o, Real(Wrd{r, q}, rs), Real(Wrd{k, j}, rs), v, rs, l, h)
    case Wrd{+r, +q} Hlf{+k}:
      plain(low, o, Real(Wrd{r, q}, rs), Real(Hlf{k}, rs), v, rs, l, h)
    case Hlf{+r} Num{+y}:
      op.hlf(o, low, r, y, rs, v, l, h)
    case Hlf{+r} Ptr{+k, +j}:
      plain(low, o, Real(Hlf{r}, rs), Real(Ptr{k, j}, rs), v, rs, l, h)
    case Hlf{+r} Wrd{+k, +j}:
      plain(low, o, Real(Hlf{r}, rs), Real(Wrd{k, j}, rs), v, rs, l, h)
    case Hlf{+r} Hlf{+k}:
      plain(low, o, Real(Hlf{r}, rs), Real(Hlf{k}, rs), v, rs, l, h)

# Two places
# ----------

# the word q of the area r, in its buffer. s: where the slice starts
def Addr(+rs: Areas(), +s: U32, +r: Nat, +q: U32) -> U32:
  Bool.pick(U32, Area.c(Nth(rs, r)), U32.add(s, U32.add(First(rs, r), q)), U32.add(First(rs, r), q))

def Buf(+rs: Areas(), +r: Nat) -> U32:
  Bool.pick(U32, Area.c(Nth(rs, r)), 0, 1)

def over(l: Nat) -> {False{} == Nat.is_le(1n+l, l) : Bool}:
  match l:
    case 0n:
      {==}
    case 1n+(+p):
      over(p)

# a word before the end of one area is not a word from the start of the other on
def before(-G: Type, +a: Nat, +n: U32, +p: U32, +b: Nat, +q: U32, +hp: {U32.is_lt(p, n) == True{} : Bool}, le: Li.Le(End(a, n), Nat.double(b)), e: {Nat.add(Nat.double(a), U32.to_nat(p)) == Nat.add(Nat.double(b), U32.to_nat(q)) : Nat}) -> G:
  +x = Nat.add(Nat.double(a), U32.to_nat(p))
  +y = Nat.add(Nat.double(b), U32.to_nat(q))
  +d = Nat.double(a)
  +i = U32.to_nat(p)
  +g = {Li.lin([d, i, U32.to_nat(n)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, {==}, (K.lt.le(i, U32.to_nat(n), No.lt.nat(p, n, hp)), {==})) : Li.Le(1n+x, End(a, n))}
  K.ff(G, Equal.trans(Bool, False{}, Nat.is_le(1n+x, x), True{}, over(x), K.le.trans(1n+x, End(a, n), x, g, K.le.trans(End(a, n), Nat.double(b), x, le, (%Equal.sym(Nat, x, y, e) : Li.Le(Nat.double(b), _); K.le.add(Nat.double(b), U32.to_nat(q)))))))

def word.back(+a: Nat, +n: U32, +q: U32, +f: {N.fits(Nu.n32(), Nat.double(Nat.double(End(a, n)))) == True{} : Bool}, +h: {U32.is_lt(q, n) == True{} : Bool}) -> {U32.to_nat(U32.add(Gr.U(Nat.double(a)), q)) == Nat.add(Nat.double(a), U32.to_nat(q)) : Nat}:
  +m = Nat.add(Nat.double(a), U32.to_nat(q))
  %Equal.sym(U32, U32.add(Gr.U(Nat.double(a)), q), Gr.U(m), word.nat(a, q)) : {U32.to_nat(_) == m : Nat}
  N.fits.eq(Nu.n32(), m, quad.fits(m, end.fits(a, n, q, f, h)))

def or.else(-G: Type, a: Bool, b: Bool, h: {a || b == True{} : Bool}, f: {a == True{} : Bool} -> G, g: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      f({==})
    case False{}:
      g(h)

# two areas of one buffer have no word that is the same
def two(-G: Type, x: Area, y: Area, +p: U32, +q: U32, fx: Area.fits(x), fy: Area.fits(y), +hp: {U32.is_lt(p, Area.n(x)) == True{} : Bool}, +hq: {U32.is_lt(q, Area.n(y)) == True{} : Bool}, c: {C.Both(Area.c(x), Area.c(y)) == True{} : Bool}, a: {Area.apart(x, y) == True{} : Bool},
    +e: {U32.add(Gr.U(Nat.double(Area.a(x))), p) == U32.add(Gr.U(Nat.double(Area.a(y))), q) : U32}) -> G:
  match x y fx fy:
    case Area{+c1, +a1, +n1} Area{+c2, +a2, +n2} Tuple{+f1, _} Tuple{+f2, _}:
      +i1 = Nat.add(Nat.double(a1), U32.to_nat(p))
      +i2 = Nat.add(Nat.double(a2), U32.to_nat(q))
      +en = {Equal.trans(Nat, i1, U32.to_nat(U32.add(Gr.U(Nat.double(a1)), p)), i2, Equal.sym(Nat, U32.to_nat(U32.add(Gr.U(Nat.double(a1)), p)), i1, word.back(a1, n1, p, f1, hp)),
        Equal.trans(Nat, U32.to_nat(U32.add(Gr.U(Nat.double(a1)), p)), U32.to_nat(U32.add(Gr.U(Nat.double(a2)), q)), i2, Equal.cong(U32, Nat, z => U32.to_nat(z), U32.add(Gr.U(Nat.double(a1)), p), U32.add(Gr.U(Nat.double(a2)), q), e), word.back(a2, n2, q, f2, hq))) : {i1 == i2 : Nat}}
      or.else(G, Nat.is_le(End(a1, n1), Nat.double(a2)), Nat.is_le(End(a2, n2), Nat.double(a1)), (%c : {Bool.not(_) || (Nat.is_le(End(a1, n1), Nat.double(a2)) || Nat.is_le(End(a2, n2), Nat.double(a1))) == True{} : Bool}; a),
        le => before(G, a1, n1, p, a2, q, hp, le, en), le => before(G, a2, n2, q, a1, p, hq, le, Equal.sym(Nat, i1, i2, en)))
