# Facts about Wasm: the lists of a module
# =======================================
#
# The items of the sections of a module as the linker writes them: function
# types, numbers, globals and exports; and what the decoder reads. A list is
# the number of its items, then the items.

import Base
import ../bytes.bend as By
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/decode.bend as Dc
import ../leb.bend as Lb
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/half.bend as H
import ./leb.bend as L
import ./code.bend as C
import ./read.bend as R
import ./reads.bend as Rs
import ./parts.bend as P
import ./func.bend as F
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nu

# Lists
# -----

# a list that ends its section
def listed(-A: Data, -g: Nat -> List<&2, Word(8n)> -> Maybe<&2, Dc.Wasm.Decoded<List<&2, A>>>, +n: Nat, +r: List<&2, Word(8n)>, -xs: List<&2, A>,
  +h: {N.fits(Nu.n32(), n) == True{} : Bool}, +l: {Nat.is_le(n, F.len(r)) == True{} : Bool}, e: {g(n, r) == L.Got(List<&2, A>, xs, Nil{}) : Maybe<&2, Dc.Wasm.Decoded<List<&2, A>>>}) ->
  {Dc.Wasm.decode.done(List<&2, A>, Dc.Wasm.decode.bind(Nat, List<&2, A>, Dc.Wasm.decode.count(L.Uleb(U32.from_nat(n), r)), g)) == Some{xs} : Maybe<&2, List<&2, A>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Nat>>, Dc.Wasm.decode.count(L.Uleb(U32.from_nat(n), r)), L.Got(Nat, n, r), F.count(n, r, h, l)) :
    {Dc.Wasm.decode.done(List<&2, A>, Dc.Wasm.decode.bind(Nat, List<&2, A>, _, g)) == Some{xs} : Maybe<&2, List<&2, A>>}
  Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, A>>>, Maybe<&2, List<&2, A>>, m => Dc.Wasm.decode.done(List<&2, A>, m), g(n, r), L.Got(List<&2, A>, xs, Nil{}), e)

# an item takes a byte or more: m is what is left of s after it
def More(-s: List<&2, Word(8n)>, -m: List<&2, Word(8n)>) -> Data:
  {Nat.is_le(1n+F.len(m), F.len(s)) == True{} : Bool}

def more.put(-b: Word(8n), +s: List<&2, Word(8n)>, +m: List<&2, Word(8n)>, h: R.Skips(s, m)) -> More(Con{b, s}, m):
  F.skips.le(s, m, h)

def more.uleb.if(z: Bool, -b: U32, +x: U32, +m: List<&2, Word(8n)>) -> More(Lb.Leb.if(~Word(8n), ~By.Put, z, b, m, s => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 4n, x, s)), m):
  match z:
    case True{}:
      K.le.refl(F.len(m))
    case False{}:
      F.skips.le(Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 4n, x, m), m, R.skip.uleb.go(4n, x, m))

def more.uleb(+x: U32, +m: List<&2, Word(8n)>) -> More(L.Uleb(x, m), m):
  %L.unsigned.if(4n, U32.is_lt(x, 128), x, m) : More(_, m)
  more.uleb.if(U32.is_lt(x, 128), U32.and(x, 127), U32.shrn(x, 7n), m)

# n items after an item more
def more.le(+n: Nat, +s: List<&2, Word(8n)>, +m: List<&2, Word(8n)>, h: More(s, m), +g: {Nat.is_le(n, F.len(m)) == True{} : Bool}) -> {Nat.is_le(1n+n, F.len(s)) == True{} : Bool}:
  K.le.trans(1n+n, 1n+F.len(m), F.len(s), g, h)

# Numbers
# -------

def Nums.bytes(xs: List<&2, U32>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      r
    case Con{x, rest}:
      L.Uleb(x, Nums.bytes(rest, r))

def nums.le(xs: List<&2, U32>, +r: List<&2, Word(8n)>) -> {Nat.is_le(List.length(&2, U32, xs), F.len(Nums.bytes(xs, r))) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.le.of_zero(F.len(r))
    case Con{+x, +rest}:
      more.le(List.length(&2, U32, rest), L.Uleb(x, Nums.bytes(rest, r)), Nums.bytes(rest, r), more.uleb(x, Nums.bytes(rest, r)), nums.le(rest, r))

def nums(xs: List<&2, U32>, +r: List<&2, Word(8n)>, +f: Nat) ->
  {Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), f, List.length(&2, U32, xs), Nums.bytes(xs, r)) == L.Got(List<&2, U32>, xs, r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>, Dc.Wasm.decode.u32(L.Uleb(x, Nums.bytes(rest, r))), L.Got(U32, x, Nums.bytes(rest, r)), L.u32(x, Nums.bytes(rest, r))) :
        {Dc.Wasm.decode.bind(U32, List<&2, U32>, _, y => s => Dc.Wasm.decode.cons(U32, y, Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), f, List.length(&2, U32, rest), s))) ==
          L.Got(List<&2, U32>, Con{x, rest}, r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}
      Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>, Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>, m => Dc.Wasm.decode.cons(U32, x, m),
        Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), f, List.length(&2, U32, rest), Nums.bytes(rest, r)), L.Got(List<&2, U32>, rest, r), nums(rest, r, f))

# Function types
# --------------

# the type of the functions of p words to one: words of 64 bits, or of 32
type Ty is Data:
  Ty{p: Nat, wide: Bool}

def Width.byte(w: Bool) -> U32:
  match w:
    case True{}:
      126
    case False{}:
      127

def Width.type(w: Bool) -> Sx.Wasm.Valtype:
  match w:
    case True{}:
      Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}
    case False{}:
      Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}

# n times the byte b, then r
def Times(n: Nat, +b: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      r
    case 1n+p:
      U321.Put(b, Times(p, b, r))

def Ty.bytes(t: Ty, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match t:
    case Ty{+p, +w}:
      U321.Put(96, L.Uleb(U32.from_nat(p), Times(p, Width.byte(w), U321.Put(1, U321.Put(Width.byte(w), r)))))

def Ty.type(t: Ty) -> Sx.Wasm.Functype:
  match t:
    case Ty{p, +w}:
      Sx.Wasm.Functype{List.replicate(Sx.Wasm.Valtype, p, Width.type(w)), [Width.type(w)]}

def Ty.ok(t: Ty) -> Bool:
  match t:
    case Ty{p, _}:
      N.fits(Nu.n32(), p)

def times.skip(n: Nat, -b: U32, +r: List<&2, Word(8n)>) -> R.Skips(Times(n, b, r), r):
  match n:
    case 0n:
      R.skip.none(r)
    case 1n+p:
      R.skip.put(Sd.Byte.from_u32(b), Times(p, b, r), r, times.skip(p, b, r))

def times.le(n: Nat, -b: U32, +r: List<&2, Word(8n)>) -> {Nat.is_le(n, F.len(Times(n, b, r))) == True{} : Bool}:
  match n:
    case 0n:
      K.le.of_zero(F.len(r))
    case 1n+p:
      times.le(p, b, r)

def vals(n: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>:
  Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, n, bs)

def width(w: Bool, -m: List<&2, Word(8n)>) -> {Dc.Wasm.decode.valtype(U321.Put(Width.byte(w), m)) == L.Got(Sx.Wasm.Valtype, Width.type(w), m) : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Valtype>>}:
  match w:
    case True{}:
      {==}
    case False{}:
      {==}

def times.vals(n: Nat, +w: Bool, +r: List<&2, Word(8n)>) ->
  {vals(n, Times(n, Width.byte(w), r)) == L.Got(List<&2, Sx.Wasm.Valtype>, List.replicate(Sx.Wasm.Valtype, n, Width.type(w)), r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Valtype>>, Dc.Wasm.decode.valtype(U321.Put(Width.byte(w), Times(p, Width.byte(w), r))), L.Got(Sx.Wasm.Valtype, Width.type(w), Times(p, Width.byte(w), r)), width(w, Times(p, Width.byte(w), r))) :
        {Dc.Wasm.decode.bind(Sx.Wasm.Valtype, List<&2, Sx.Wasm.Valtype>, _, x => s => Dc.Wasm.decode.cons(Sx.Wasm.Valtype, x, vals(p, s))) ==
          L.Got(List<&2, Sx.Wasm.Valtype>, Con{Width.type(w), List.replicate(Sx.Wasm.Valtype, p, Width.type(w))}, r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>}
      Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>, m => Dc.Wasm.decode.cons(Sx.Wasm.Valtype, Width.type(w), m),
        vals(p, Times(p, Width.byte(w), r)), L.Got(List<&2, Sx.Wasm.Valtype>, List.replicate(Sx.Wasm.Valtype, p, Width.type(w)), r), times.vals(p, w, r))

# n types, after their number
def result(+n: Nat, +w: Bool, +r: List<&2, Word(8n)>, +h: {N.fits(Nu.n32(), n) == True{} : Bool}) ->
  {Dc.Wasm.decode.resulttype(L.Uleb(U32.from_nat(n), Times(n, Width.byte(w), r))) == L.Got(List<&2, Sx.Wasm.Valtype>, List.replicate(Sx.Wasm.Valtype, n, Width.type(w)), r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Nat>>, Dc.Wasm.decode.count(L.Uleb(U32.from_nat(n), Times(n, Width.byte(w), r))), L.Got(Nat, n, Times(n, Width.byte(w), r)),
    F.count(n, Times(n, Width.byte(w), r), h, times.le(n, Width.byte(w), r))) :
    {Dc.Wasm.decode.bind(Nat, List<&2, Sx.Wasm.Valtype>, _, k => s => vals(k, s)) == L.Got(List<&2, Sx.Wasm.Valtype>, List.replicate(Sx.Wasm.Valtype, n, Width.type(w)), r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>}
  times.vals(n, w, r)

def ty(t: Ty, +r: List<&2, Word(8n)>, h: {Ty.ok(t) == True{} : Bool}) -> {Dc.Wasm.decode.rectype(Ty.bytes(t, r)) == L.Got(Sx.Wasm.Functype, Ty.type(t), r) : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Functype>>}:
  match t:
    case Ty{+p, +w}:
      +m = U321.Put(1, U321.Put(Width.byte(w), r))
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>, Dc.Wasm.decode.resulttype(L.Uleb(U32.from_nat(p), Times(p, Width.byte(w), m))), L.Got(List<&2, Sx.Wasm.Valtype>, List.replicate(Sx.Wasm.Valtype, p, Width.type(w)), m), result(p, w, m, h)) :
        {Dc.Wasm.decode.bind(List<&2, Sx.Wasm.Valtype>, Sx.Wasm.Functype, _, ps => s =>
          Dc.Wasm.decode.map(List<&2, Sx.Wasm.Valtype>, Sx.Wasm.Functype, qs => Sx.Wasm.Functype{ps, qs}, Dc.Wasm.decode.resulttype(s))) ==
          L.Got(Sx.Wasm.Functype, Sx.Wasm.Functype{List.replicate(Sx.Wasm.Valtype, p, Width.type(w)), [Width.type(w)]}, r) : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Functype>>}
      Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>, Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Functype>>,
        u => Dc.Wasm.decode.map(List<&2, Sx.Wasm.Valtype>, Sx.Wasm.Functype, qs => Sx.Wasm.Functype{List.replicate(Sx.Wasm.Valtype, p, Width.type(w)), qs}, u),
        Dc.Wasm.decode.resulttype(m), L.Got(List<&2, Sx.Wasm.Valtype>, [Width.type(w)], r), result(1n, w, r, {==}))

def Tys.bytes(ts: List<&2, Ty>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ts:
    case Nil{}:
      r
    case Con{t, rest}:
      Ty.bytes(t, Tys.bytes(rest, r))

# the second memory: of 1 page at first
def Far() -> Sx.Wasm.Memtype:
  Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{H.W64(0, 1), None{}}}

def Tys.types(ts: List<&2, Ty>) -> List<&2, Sx.Wasm.Functype>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      Con{Ty.type(t), Tys.types(rest)}

def Tys.ok(ts: List<&2, Ty>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Ty.ok(t) && Tys.ok(rest)

def ty.more(t: Ty, +m: List<&2, Word(8n)>) -> More(Ty.bytes(t, m), m):
  match t:
    case Ty{+p, +w}:
      +m2 = U321.Put(1, U321.Put(Width.byte(w), m))
      +ms = Times(p, Width.byte(w), m2)
      more.put(Sd.Byte.from_u32(96), L.Uleb(U32.from_nat(p), ms), m,
        Rs.skip.trans(L.Uleb(U32.from_nat(p), ms), ms, m, R.skip.uleb(U32.from_nat(p), ms),
          Rs.skip.trans(ms, m2, m, times.skip(p, Width.byte(w), m2),
            R.skip.put(Sd.Byte.from_u32(1), U321.Put(Width.byte(w), m), m, R.skip.one(Sd.Byte.from_u32(Width.byte(w)), m)))))

def tys.le(ts: List<&2, Ty>, +r: List<&2, Word(8n)>) -> {Nat.is_le(List.length(&2, Ty, ts), F.len(Tys.bytes(ts, r))) == True{} : Bool}:
  match ts:
    case Nil{}:
      K.le.of_zero(F.len(r))
    case Con{+t, +rest}:
      more.le(List.length(&2, Ty, rest), Ty.bytes(t, Tys.bytes(rest, r)), Tys.bytes(rest, r), ty.more(t, Tys.bytes(rest, r)), tys.le(rest, r))

def tys(ts: List<&2, Ty>, +r: List<&2, Word(8n)>, +f: Nat, +h: {Tys.ok(ts) == True{} : Bool}) ->
  {Dc.Wasm.decode.items(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), f, List.length(&2, Ty, ts), Tys.bytes(ts, r)) == L.Got(List<&2, Sx.Wasm.Functype>, Tys.types(ts), r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Functype>>>}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Functype>>, Dc.Wasm.decode.rectype(Ty.bytes(t, Tys.bytes(rest, r))), L.Got(Sx.Wasm.Functype, Ty.type(t), Tys.bytes(rest, r)), ty(t, Tys.bytes(rest, r), K.and.l(Ty.ok(t), Tys.ok(rest), h))) :
        {Dc.Wasm.decode.bind(Sx.Wasm.Functype, List<&2, Sx.Wasm.Functype>, _, y => s => Dc.Wasm.decode.cons(Sx.Wasm.Functype, y, Dc.Wasm.decode.items(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), f, List.length(&2, Ty, rest), s))) ==
          L.Got(List<&2, Sx.Wasm.Functype>, Con{Ty.type(t), Tys.types(rest)}, r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Functype>>>}
      Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Functype>>>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Functype>>>, m => Dc.Wasm.decode.cons(Sx.Wasm.Functype, Ty.type(t), m),
        Dc.Wasm.decode.items(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), f, List.length(&2, Ty, rest), Tys.bytes(rest, r)), L.Got(List<&2, Sx.Wasm.Functype>, Tys.types(rest), r),
        tys(rest, r, f, K.and.r(Ty.ok(t), Tys.ok(rest), h)))

# Globals
# -------

# a global of 64 bits that may change, whose first value the code xs gives
def Gl.bytes(xs: List<&2, C.As>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  U321.Put(126, U321.Put(1, C.As.bytes(xs, U321.Put(11, r))))

def Gl.global(xs: List<&2, C.As>) -> Sx.Wasm.Global:
  Sx.Wasm.Global{Sx.Wasm.Globaltype{True{}, C.i64()}, C.As.code(xs, Nil{})}

def Gls.bytes(gs: List<&2, List<&2, C.As>>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match gs:
    case Nil{}:
      r
    case Con{g, rest}:
      Gl.bytes(g, Gls.bytes(rest, r))

def Gls.globals(gs: List<&2, List<&2, C.As>>) -> List<&2, Sx.Wasm.Global>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{g, rest}:
      Con{Gl.global(g), Gls.globals(rest)}

def Gls.ok(gs: List<&2, List<&2, C.As>>) -> Bool:
  match gs:
    case Nil{}:
      True{}
    case Con{g, rest}:
      C.As.ok(g) && Gls.ok(rest)

def gl(+xs: List<&2, C.As>, +r: List<&2, Word(8n)>, +f: Nat, +h: {C.As.ok(xs) == True{} : Bool}, +g: {Nat.is_le(F.len(C.As.bytes(xs, U321.Put(11, r))), f) == True{} : Bool}) ->
  {Dc.Wasm.decode.global(f, Gl.bytes(xs, r)) == L.Got(Sx.Wasm.Global, Gl.global(xs), r) : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Global>>}:
  Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>, Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Global>>,
    m => Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Sx.Wasm.Global, e => Sx.Wasm.Global{Sx.Wasm.Globaltype{True{}, C.i64()}, e}, m),
    Dc.Wasm.decode.expr(f, C.As.bytes(xs, U321.Put(11, r))), L.Got(List<&2, Sx.Wasm.Instr>, C.As.code(xs, Nil{}), r), Rs.expr(xs, r, f, h, g))

# code takes no bytes after it
def code.skip(+xs: List<&2, C.As>, +m: List<&2, Word(8n)>) -> R.Skips(C.As.bytes(xs, U321.Put(11, m)), m):
  %Equal.sym(List<&2, Word(8n)>, C.As.bytes(xs, U321.Put(11, m)), P.app(C.As.bytes(xs, U321.Put(11, Nil{})), m), P.code(xs, U321.Put(11, Nil{}), m)) : R.Skips(_, m)
  (F.len(C.As.bytes(xs, U321.Put(11, Nil{}))), Equal.trans(Nat, F.len(P.app(C.As.bytes(xs, U321.Put(11, Nil{})), m)), Nat.add(F.len(C.As.bytes(xs, U321.Put(11, Nil{}))), F.len(m)), Nat.add(F.len(m), F.len(C.As.bytes(xs, U321.Put(11, Nil{})))),
    F.len.app(C.As.bytes(xs, U321.Put(11, Nil{})), m), K.add.comm(F.len(C.As.bytes(xs, U321.Put(11, Nil{}))), F.len(m))))

def gl.more(+xs: List<&2, C.As>, +m: List<&2, Word(8n)>) -> More(Gl.bytes(xs, m), m):
  more.put(Sd.Byte.from_u32(126), U321.Put(1, C.As.bytes(xs, U321.Put(11, m))), m, R.skip.put(Sd.Byte.from_u32(1), C.As.bytes(xs, U321.Put(11, m)), m, code.skip(xs, m)))

def gls.le(gs: List<&2, List<&2, C.As>>, +r: List<&2, Word(8n)>) -> {Nat.is_le(List.length(&2, List<&2, C.As>, gs), F.len(Gls.bytes(gs, r))) == True{} : Bool}:
  match gs:
    case Nil{}:
      K.le.of_zero(F.len(r))
    case Con{+g, +rest}:
      more.le(List.length(&2, List<&2, C.As>, rest), Gl.bytes(g, Gls.bytes(rest, r)), Gls.bytes(rest, r), gl.more(g, Gls.bytes(rest, r)), gls.le(rest, r))

def gls(gs: List<&2, List<&2, C.As>>, +r: List<&2, Word(8n)>, +f: Nat, +h: {Gls.ok(gs) == True{} : Bool}, +l: {Nat.is_le(F.len(Gls.bytes(gs, r)), f) == True{} : Bool}) ->
  {Dc.Wasm.decode.items(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, f, List.length(&2, List<&2, C.As>, gs), Gls.bytes(gs, r)) == L.Got(List<&2, Sx.Wasm.Global>, Gls.globals(gs), r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Global>>>}:
  match gs:
    case Nil{}:
      {==}
    case Con{+g, +rest}:
      +m = Gls.bytes(rest, r)
      +c = C.As.bytes(g, U321.Put(11, m))
      +l1 = K.le.trans(F.len(c), 2n+F.len(c), f, K.le.succ(F.len(c), 1n+F.len(c), K.le.succ(F.len(c), F.len(c), K.le.refl(F.len(c)))), l)
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Global>>, Dc.Wasm.decode.global(f, Gl.bytes(g, m)), L.Got(Sx.Wasm.Global, Gl.global(g), m), gl(g, m, f, K.and.l(C.As.ok(g), Gls.ok(rest), h), l1)) :
        {Dc.Wasm.decode.bind(Sx.Wasm.Global, List<&2, Sx.Wasm.Global>, _, y => s => Dc.Wasm.decode.cons(Sx.Wasm.Global, y, Dc.Wasm.decode.items(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, f, List.length(&2, List<&2, C.As>, rest), s))) ==
          L.Got(List<&2, Sx.Wasm.Global>, Con{Gl.global(g), Gls.globals(rest)}, r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Global>>>}
      Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Global>>>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Global>>>, u => Dc.Wasm.decode.cons(Sx.Wasm.Global, Gl.global(g), u),
        Dc.Wasm.decode.items(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, f, List.length(&2, List<&2, C.As>, rest), m), L.Got(List<&2, Sx.Wasm.Global>, Gls.globals(rest), r),
        gls(rest, r, f, K.and.r(C.As.ok(g), Gls.ok(rest), h), K.le.trans(F.len(m), F.len(c), f, F.skips.le(c, m, code.skip(g, m)), l1)))

# Exports
# -------

# the function x under the name nm; with mem, the memory x
type Xp is Data:
  Xp{nm: List<&2, Word(8n)>, mem: Bool, x: U32}

def Kind.byte(mem: Bool) -> U32:
  match mem:
    case True{}:
      2
    case False{}:
      0

def Kind.of(mem: Bool, x: U32) -> Sx.Wasm.Externidx:
  match mem:
    case True{}:
      Sx.Wasm.Externidx.memory{x}
    case False{}:
      Sx.Wasm.Externidx.func{x}

def Xp.bytes(x: Xp, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match x:
    case Xp{nm, mem, i}:
      F.Sized(nm, U321.Put(Kind.byte(mem), L.Uleb(i, r)))

def Xp.export(x: Xp) -> Sx.Wasm.Export:
  match x:
    case Xp{nm, mem, i}:
      Sx.Wasm.Export{nm, Kind.of(mem, i)}

# its name is UTF-8 and not too long
def Xp.ok(x: Xp) -> Bool:
  match x:
    case Xp{+nm, _, _}:
      Dc.Wasm.utf8.go(nm, Dc.Wasm.Char{0n, 0, 0}) && N.fits(Nu.n32(), F.len(nm))

def Xps.bytes(xs: List<&2, Xp>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      r
    case Con{x, rest}:
      Xp.bytes(x, Xps.bytes(rest, r))

def Xps.exports(xs: List<&2, Xp>) -> List<&2, Sx.Wasm.Export>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{Xp.export(x), Xps.exports(rest)}

def Xps.ok(xs: List<&2, Xp>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Xp.ok(x) && Xps.ok(rest)

def bytes(+c: List<&2, Word(8n)>, +r: List<&2, Word(8n)>, +h: {N.fits(Nu.n32(), F.len(c)) == True{} : Bool}) ->
  {Dc.Wasm.decode.bytes(F.Sized(c, r)) == L.Got(List<&2, Word(8n)>, c, r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Nat>>, Dc.Wasm.decode.count(F.Sized(c, r)), L.Got(Nat, F.len(c), P.app(c, r)), F.count(F.len(c), P.app(c, r), h, F.app.le(c, r))) :
    {Dc.Wasm.decode.bind(Nat, List<&2, Word(8n)>, _, n => s => Dc.Wasm.decode.take(n, s)) == L.Got(List<&2, Word(8n)>, c, r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}
  F.take(c, r)

def name(+c: List<&2, Word(8n)>, +r: List<&2, Word(8n)>, +h: {N.fits(Nu.n32(), F.len(c)) == True{} : Bool}, +u: {Dc.Wasm.utf8.go(c, Dc.Wasm.Char{0n, 0, 0}) == True{} : Bool}) ->
  {Dc.Wasm.decode.name(F.Sized(c, r)) == L.Got(List<&2, Word(8n)>, c, r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>, Dc.Wasm.decode.bytes(F.Sized(c, r)), L.Got(List<&2, Word(8n)>, c, r), bytes(c, r, h)) :
    {Dc.Wasm.decode.bind(List<&2, Word(8n)>, List<&2, Word(8n)>, _, +xs => s => Dc.Wasm.decode.keep(List<&2, Word(8n)>, Dc.Wasm.utf8.go(xs, Dc.Wasm.Char{0n, 0, 0}), xs, s)) ==
      L.Got(List<&2, Word(8n)>, c, r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}
  %Equal.sym(Bool, Dc.Wasm.utf8.go(c, Dc.Wasm.Char{0n, 0, 0}), True{}, u) : {Dc.Wasm.decode.keep(List<&2, Word(8n)>, _, c, r) == L.Got(List<&2, Word(8n)>, c, r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}
  {==}

def kind(mem: Bool, +i: U32, +r: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.bind(Nat, Sx.Wasm.Externidx, Dc.Wasm.decode.byte(U321.Put(Kind.byte(mem), L.Uleb(i, r))), b => s => Dc.Wasm.decode.externidx.of(b, s)) == L.Got(Sx.Wasm.Externidx, Kind.of(mem, i), r) : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Externidx>>}:
  match mem:
    case True{}:
      Equal.cong(Maybe<&2, Dc.Wasm.Decoded<U32>>, Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Externidx>>, m => Dc.Wasm.decode.map(U32, Sx.Wasm.Externidx, x => Sx.Wasm.Externidx.memory{x}, m),
        Dc.Wasm.decode.u32(L.Uleb(i, r)), L.Got(U32, i, r), L.u32(i, r))
    case False{}:
      Equal.cong(Maybe<&2, Dc.Wasm.Decoded<U32>>, Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Externidx>>, m => Dc.Wasm.decode.map(U32, Sx.Wasm.Externidx, x => Sx.Wasm.Externidx.func{x}, m),
        Dc.Wasm.decode.u32(L.Uleb(i, r)), L.Got(U32, i, r), L.u32(i, r))

def kind.named(mem: Bool, +i: U32, +r: List<&2, Word(8n)>, -nm: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.bind(Nat, Sx.Wasm.Export, Dc.Wasm.decode.byte(U321.Put(Kind.byte(mem), L.Uleb(i, r))), b => s =>
    Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x}, Dc.Wasm.decode.externidx.of(b, s))) ==
    L.Got(Sx.Wasm.Export, Sx.Wasm.Export{nm, Kind.of(mem, i)}, r) : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Export>>}:
  match mem:
    case True{}:
      Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Externidx>>, Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Export>>, m => Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x}, m),
        Dc.Wasm.decode.externidx.of(2n, L.Uleb(i, r)), L.Got(Sx.Wasm.Externidx, Sx.Wasm.Externidx.memory{i}, r), kind(True{}, i, r))
    case False{}:
      Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Externidx>>, Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Export>>, m => Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x}, m),
        Dc.Wasm.decode.externidx.of(0n, L.Uleb(i, r)), L.Got(Sx.Wasm.Externidx, Sx.Wasm.Externidx.func{i}, r), kind(False{}, i, r))

def xp(x: Xp, +r: List<&2, Word(8n)>, +h: {Xp.ok(x) == True{} : Bool}) -> {Dc.Wasm.decode.export(Xp.bytes(x, r)) == L.Got(Sx.Wasm.Export, Xp.export(x), r) : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Export>>}:
  match x:
    case Xp{+nm, +mem, +i}:
      +m = U321.Put(Kind.byte(mem), L.Uleb(i, r))
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>, Dc.Wasm.decode.name(F.Sized(nm, m)), L.Got(List<&2, Word(8n)>, nm, m),
        name(nm, m, K.and.r(Dc.Wasm.utf8.go(nm, Dc.Wasm.Char{0n, 0, 0}), N.fits(Nu.n32(), F.len(nm)), h), K.and.l(Dc.Wasm.utf8.go(nm, Dc.Wasm.Char{0n, 0, 0}), N.fits(Nu.n32(), F.len(nm)), h))) :
        {Dc.Wasm.decode.bind(List<&2, Word(8n)>, Sx.Wasm.Export, _, n => s => Dc.Wasm.decode.bind(Nat, Sx.Wasm.Export, Dc.Wasm.decode.byte(s), b => t =>
          Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, y => Sx.Wasm.Export{n, y}, Dc.Wasm.decode.externidx.of(b, t)))) ==
          L.Got(Sx.Wasm.Export, Sx.Wasm.Export{nm, Kind.of(mem, i)}, r) : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Export>>}
      kind.named(mem, i, r, nm)

def app.skip(+c: List<&2, Word(8n)>, +m: List<&2, Word(8n)>) -> R.Skips(P.app(c, m), m):
  (F.len(c), Equal.trans(Nat, F.len(P.app(c, m)), Nat.add(F.len(c), F.len(m)), Nat.add(F.len(m), F.len(c)), F.len.app(c, m), K.add.comm(F.len(c), F.len(m))))

def xp.more(x: Xp, +m: List<&2, Word(8n)>) -> More(Xp.bytes(x, m), m):
  match x:
    case Xp{+nm, +mem, +i}:
      +t = U321.Put(Kind.byte(mem), L.Uleb(i, m))
      K.le.trans(1n+F.len(m), F.len(t), F.len(F.Sized(nm, t)), F.skips.le(L.Uleb(i, m), m, R.skip.uleb(i, m)), F.sized.le.r(nm, t))

def xps.le(xs: List<&2, Xp>, +r: List<&2, Word(8n)>) -> {Nat.is_le(List.length(&2, Xp, xs), F.len(Xps.bytes(xs, r))) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.le.of_zero(F.len(r))
    case Con{+x, +rest}:
      more.le(List.length(&2, Xp, rest), Xp.bytes(x, Xps.bytes(rest, r)), Xps.bytes(rest, r), xp.more(x, Xps.bytes(rest, r)), xps.le(rest, r))

def xps(xs: List<&2, Xp>, +r: List<&2, Word(8n)>, +f: Nat, +h: {Xps.ok(xs) == True{} : Bool}) ->
  {Dc.Wasm.decode.items(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), f, List.length(&2, Xp, xs), Xps.bytes(xs, r)) == L.Got(List<&2, Sx.Wasm.Export>, Xps.exports(xs), r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Export>>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Export>>, Dc.Wasm.decode.export(Xp.bytes(x, Xps.bytes(rest, r))), L.Got(Sx.Wasm.Export, Xp.export(x), Xps.bytes(rest, r)), xp(x, Xps.bytes(rest, r), K.and.l(Xp.ok(x), Xps.ok(rest), h))) :
        {Dc.Wasm.decode.bind(Sx.Wasm.Export, List<&2, Sx.Wasm.Export>, _, y => s => Dc.Wasm.decode.cons(Sx.Wasm.Export, y, Dc.Wasm.decode.items(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), f, List.length(&2, Xp, rest), s))) ==
          L.Got(List<&2, Sx.Wasm.Export>, Con{Xp.export(x), Xps.exports(rest)}, r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Export>>>}
      Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Export>>>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Export>>>, m => Dc.Wasm.decode.cons(Sx.Wasm.Export, Xp.export(x), m),
        Dc.Wasm.decode.items(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), f, List.length(&2, Xp, rest), Xps.bytes(rest, r)), L.Got(List<&2, Sx.Wasm.Export>, Xps.exports(rest), r),
        xps(rest, r, f, K.and.r(Xp.ok(x), Xps.ok(rest), h)))
