# Facts about Wasm: the functions of a module
# ===========================================
#
# Fn is a function of a module as the linker writes it: the number of its
# type, its locals and its code. The decoder reads the bytes of the functions
# fs (Fns.bytes, the code section) as Fns.codes(fs).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/decode.bend as Dc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ./leb.bend as L
import ./code.bend as C
import ./read.bend as R
import ./reads.bend as Rs
import ./index.bend as I
import ./parts.bend as P
import ../../../../Shared/proofs/u32.bend as U321

# Sizes
# -----

# what is before m is no longer than the whole
def skips.le(+s: List<&2, Word(8n)>, +m: List<&2, Word(8n)>, h: R.Skips(s, m)) -> K.Yes(Nat.is_le(Sd.Name.len(m), Sd.Name.len(s))):
  (+j, e) = h
  %Equal.sym(Nat, Sd.Name.len(s), Nat.add(Sd.Name.len(m), j), e) : K.Yes(Nat.is_le(Sd.Name.len(m), _))
  K.le.add(Sd.Name.len(m), j)

# a count of k items, when so many bytes follow
def count(+k: Nat, +r: List<&2, Word(8n)>, +h: K.Yes(N.fits(32n, k)), +g: K.Yes(Nat.is_le(k, Sd.Name.len(r)))) ->
  {Dc.Wasm.decode.count(L.Uleb(U32.from_nat(k), r)) == L.Got(Nat, k, r) : Maybe<&2, Dc.Wasm.Decoded<Nat>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>, Dc.Wasm.decode.u32(L.Uleb(U32.from_nat(k), r)), L.Got(U32, U32.from_nat(k), r), L.u32(U32.from_nat(k), r)) :
    {Dc.Wasm.decode.bind(U32, Nat, _, n => s => Dc.Wasm.decode.count.if(Dc.Wasm.has(s, n), n, s)) == L.Got(Nat, k, r) : Maybe<&2, Dc.Wasm.Decoded<Nat>>}
  %Equal.sym(Bool, Dc.Wasm.has(r, U32.from_nat(k)), True{}, I.has(r, k, h, g)) :
    {Dc.Wasm.decode.count.if(_, U32.from_nat(k), r) == L.Got(Nat, k, r) : Maybe<&2, Dc.Wasm.Decoded<Nat>>}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), k, U321.to.from(k, h)) : {L.Got(Nat, _, r) == L.Got(Nat, k, r) : Maybe<&2, Dc.Wasm.Decoded<Nat>>}
  {==}

def take(c: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> {Dc.Wasm.decode.take(Sd.Name.len(c), P.app(c, r)) == L.Got(List<&2, Word(8n)>, c, r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}:
  match c:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %take(rest, r) : {Dc.Wasm.decode.cons(Word(8n), b, Dc.Wasm.decode.take(Sd.Name.len(rest), P.app(rest, r))) == Dc.Wasm.decode.cons(Word(8n), b, _) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}
      {==}

# the bytes c after their number, then r
def Sized(+c: List<&2, Word(8n)>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  L.Uleb(U32.from_nat(Sd.Name.len(c)), P.app(c, r))
def len(bs: List<&2, Word(8n)>) -> Nat:
  List.length(&2, Word(8n), bs)

def len.app(+c: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> {Sd.Name.len(P.app(c, r)) == Nat.add(Sd.Name.len(c), Sd.Name.len(r)) : Nat}:
  K.len.app(Word(8n), c, r)

def app.le(+c: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> K.Yes(Nat.is_le(Sd.Name.len(c), Sd.Name.len(P.app(c, r)))):
  %Equal.sym(Nat, Sd.Name.len(P.app(c, r)), Nat.add(Sd.Name.len(c), Sd.Name.len(r)), len.app(c, r)) : K.Yes(Nat.is_le(Sd.Name.len(c), _))
  K.le.add(Sd.Name.len(c), Sd.Name.len(r))

def app.le.r(+c: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> K.Yes(Nat.is_le(Sd.Name.len(r), Sd.Name.len(P.app(c, r)))):
  %Equal.sym(Nat, Sd.Name.len(P.app(c, r)), Nat.add(Sd.Name.len(c), Sd.Name.len(r)), len.app(c, r)) : K.Yes(Nat.is_le(Sd.Name.len(r), _))
  %K.add.comm(Sd.Name.len(r), Sd.Name.len(c)) : K.Yes(Nat.is_le(Sd.Name.len(r), _))
  K.le.add(Sd.Name.len(r), Sd.Name.len(c))

# both parts are no longer than the whole
def sized.le(+c: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> K.Yes(Nat.is_le(Sd.Name.len(c), Sd.Name.len(Sized(c, r)))):
  K.le.trans(Sd.Name.len(c), Sd.Name.len(P.app(c, r)), Sd.Name.len(Sized(c, r)), app.le(c, r), skips.le(Sized(c, r), P.app(c, r), R.skip.uleb(U32.from_nat(Sd.Name.len(c)), P.app(c, r))))

def sized.le.r(+c: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> K.Yes(Nat.is_le(Sd.Name.len(r), Sd.Name.len(Sized(c, r)))):
  K.le.trans(Sd.Name.len(r), Sd.Name.len(P.app(c, r)), Sd.Name.len(Sized(c, r)), app.le.r(c, r), skips.le(Sized(c, r), P.app(c, r), R.skip.uleb(U32.from_nat(Sd.Name.len(c)), P.app(c, r))))

# Functions
# ---------

type Fn is Data:
  # ls: how many locals of 64 bits it has besides its parameters, in one group
  Fn{t: U32, ls: Maybe<&2, U32>, xs: List<&2, C.As>}

def Locals.bytes(ls: Maybe<&2, U32>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ls:
    case None{}:
      Sd.Byte.put(0, r)
    case Some{n}:
      Sd.Byte.put(1, L.Uleb(n, Sd.Byte.put(126, r)))

def Locals.types(ls: Maybe<&2, U32>) -> List<&2, Sx.Wasm.Valtype>:
  match ls:
    case None{}:
      Nil{}
    case Some{n}:
      K.app(Sx.Wasm.Valtype, C.replicate.of2(n), Nil{})

def Fn.body(f: Fn, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match f:
    case Fn{_, ls, xs}:
      Locals.bytes(ls, C.As.bytes(xs, Sd.Byte.put(11, r)))

def Fn.code(f: Fn) -> Dc.Wasm.Code:
  match f:
    case Fn{_, ls, xs}:
      Dc.Wasm.Code{Locals.types(ls), C.As.code(xs, Nil{})}

def Fn.func(f: Fn) -> Sx.Wasm.Func:
  match f:
    case Fn{t, ls, xs}:
      Sx.Wasm.Func{t, Locals.types(ls), C.As.code(xs, Nil{})}

def Fn.type(f: Fn) -> U32:
  match f:
    case Fn{t, _, _}:
      t

def Fn.ok(f: Fn) -> Bool:
  match f:
    case Fn{_, _, xs}:
      C.As.ok(xs)

def locals.app(ls: Maybe<&2, U32>, +s: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> {Locals.bytes(ls, P.app(s, r)) == P.app(Locals.bytes(ls, s), r) : List<&2, Word(8n)>}:
  match ls:
    case None{}:
      {==}
    case Some{+n}:
      P.con.eq(Sd.Byte.from_u32(1), L.Uleb(n, Sd.Byte.put(126, P.app(s, r))), P.app(L.Uleb(n, Sd.Byte.put(126, s)), r), P.uleb(n, Sd.Byte.put(126, s), r))

def body.app(f: Fn, +r: List<&2, Word(8n)>) -> {Fn.body(f, r) == P.app(Fn.body(f, Nil{}), r) : List<&2, Word(8n)>}:
  match f:
    case Fn{_, +ls, +xs}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(xs, Sd.Byte.put(11, r)), P.app(C.bytes.put2(xs), r), P.code(xs, Sd.Byte.put(11, Nil{}), r)) :
        {Locals.bytes(ls, _) == P.app(Locals.bytes(ls, C.bytes.put2(xs)), r) : List<&2, Word(8n)>}
      locals.app(ls, C.bytes.put2(xs), r)

# the rest of a function's bytes, after the group of its locals gs
def after(f: Nat, gs: Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>) -> Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>:
  Dc.Wasm.decode.bind(List<&2, Dc.Wasm.Locals>, Dc.Wasm.Code, gs, +hs => r => Dc.Wasm.decode.func.if(Dc.Wasm.locals.fit(hs, 0), hs, f, r))

def groups(bs: List<&2, Word(8n)>) -> Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>:
  Dc.Wasm.decode.list(~Dc.Wasm.Locals, ~(f => b => Dc.Wasm.decode.local(b)), 0n, bs)

def items(n: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>:
  Dc.Wasm.decode.items(~Dc.Wasm.Locals, ~(f => b => Dc.Wasm.decode.local(b)), 0n, n, bs)

def done(f: Nat, -ls: List<&2, Sx.Wasm.Valtype>, +xs: List<&2, C.As>, +h: K.Yes(C.As.ok(xs)), +g: K.Yes(Nat.is_le(Sd.Name.len(C.bytes.put2(xs)), f))) ->
  {Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code, b => Dc.Wasm.Code{ls, b}, Dc.Wasm.decode.expr(f, C.bytes.put2(xs))) ==
    L.Got(Dc.Wasm.Code, Dc.Wasm.Code{ls, C.As.code(xs, Nil{})}, Nil{}) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  +k = {f : Nat}
  %Rs.expr(xs, Nil{}, k, h, g) : {Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code, b => Dc.Wasm.Code{ls, b}, Dc.Wasm.decode.expr(k, C.bytes.put2(xs))) == Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code, b => Dc.Wasm.Code{ls, b}, _) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
  {==}

def locals.le(ls: Maybe<&2, U32>, +c: List<&2, Word(8n)>) -> K.Yes(Nat.is_le(Sd.Name.len(c), Sd.Name.len(Locals.bytes(ls, c)))):
  match ls:
    case None{}:
      skips.le(Sd.Byte.put(0, c), c, R.skip.one(Sd.Byte.from_u32(0), c))
    case Some{+n}:
      +t1 = Sd.Byte.put(126, c)
      K.le.trans(Sd.Name.len(c), Sd.Name.len(t1), Sd.Name.len(Sd.Byte.put(1, L.Uleb(n, t1))), skips.le(t1, c, R.skip.one(Sd.Byte.from_u32(126), c)),
        skips.le(Sd.Byte.put(1, L.Uleb(n, t1)), t1, R.skip.put(Sd.Byte.from_u32(1), L.Uleb(n, t1), t1, R.skip.uleb(n, t1))))

# the bytes of a function, alone
def body(f: Fn, +k: Nat, h: K.Yes(Fn.ok(f)), g: K.Yes(Nat.is_le(Sd.Name.len(Fn.body(f, Nil{})), k))) ->
  {Dc.Wasm.decode.func(k, Fn.body(f, Nil{})) == L.Got(Dc.Wasm.Code, Fn.code(f), Nil{}) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  match f:
    case Fn{_, None{}, +xs}:
      +c = C.bytes.put2(xs)
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>, groups(Sd.Byte.put(0, c)), L.Got(List<&2, Dc.Wasm.Locals>, Nil{}, c), Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Nat>>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>, m => Dc.Wasm.decode.bind(Nat, List<&2, Dc.Wasm.Locals>, m, n2 => r => items(n2, r)), Dc.Wasm.decode.count(L.Uleb(U32.from_nat(0n), c)), L.Got(Nat, 0n, c), count(0n, c, {==}, K.le.of_zero(Sd.Name.len(c))))) :
        {after(k, _) == L.Got(Dc.Wasm.Code, Dc.Wasm.Code{Nil{}, C.As.code(xs, Nil{})}, Nil{}) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
      done(k, Nil{}, xs, h, K.le.trans(Sd.Name.len(c), Sd.Name.len(Locals.bytes(None{}, c)), k, locals.le(None{}, c), g))
    case Fn{_, Some{+n}, +xs}:
      -t3 = L.Got(Dc.Wasm.Code, Dc.Wasm.Code{Locals.types(Some{n}), C.As.code(xs, Nil{})}, Nil{})
      +c = C.bytes.put2(xs)
      +t2 = Sd.Byte.put(126, c)
      -t1 = L.Got(List<&2, Dc.Wasm.Locals>, [Dc.Wasm.Locals{n, C.i64()}], c)
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>, groups(Sd.Byte.put(1, L.Uleb(n, t2))), t1, (+s = L.Uleb(n, t2); %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Nat>>, Dc.Wasm.decode.count(L.Uleb(U32.from_nat(1n), s)), L.Got(Nat, 1n, s), count(1n, s, {==}, K.le.trans(1n, Sd.Name.len(t2), Sd.Name.len(s), K.le.of_zero(Sd.Name.len(c)), skips.le(s, t2, R.skip.uleb(n, t2))))) : {Dc.Wasm.decode.bind(Nat, List<&2, Dc.Wasm.Locals>, _, k2 => r2 => items(k2, r2)) == t1 : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>}; %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>, Dc.Wasm.decode.u32(s), L.Got(U32, n, t2), L.u32(n, t2)) : {Dc.Wasm.decode.bind(Dc.Wasm.Locals, List<&2, Dc.Wasm.Locals>, Dc.Wasm.decode.bind(U32, Dc.Wasm.Locals, _, k2 => r2 => Dc.Wasm.decode.map(Sx.Wasm.Valtype, Dc.Wasm.Locals, t => Dc.Wasm.Locals{k2, t}, Dc.Wasm.decode.valtype(r2))), x => r2 => Dc.Wasm.decode.cons(Dc.Wasm.Locals, x, items(0n, r2))) == t1 : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>}; {==})) :
        {after(k, _) == t3 : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
      %Equal.sym(Bool, U32.is_ge(U32.add(0, n), 0), True{}, H.ge.zero(U32.add(0, n))) :
        {Dc.Wasm.decode.func.if(Bool.and(_, True{}), [Dc.Wasm.Locals{n, C.i64()}], k, c) == t3 : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
      done(k, Locals.types(Some{n}), xs, h, K.le.trans(Sd.Name.len(c), Sd.Name.len(Locals.bytes(Some{n}, c)), k, locals.le(Some{n}, c), g))

# The code section
# ----------------

# each function after its size
def Fns.bytes(fs: List<&2, Fn>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match fs:
    case Nil{}:
      r
    case Con{+f, rest}:
      L.Uleb(U32.from_nat(Sd.Name.len(Fn.body(f, Nil{}))), Fn.body(f, Fns.bytes(rest, r)))

def Fns.codes(fs: List<&2, Fn>) -> List<&2, Dc.Wasm.Code>:
  match fs:
    case Nil{}:
      fs
    case Con{f, rest}:
      Con{Fn.code(f), Fns.codes(rest)}

def Fns.funcs(fs: List<&2, Fn>) -> List<&2, Sx.Wasm.Func>:
  match fs:
    case Nil{}:
      fs
    case Con{f, rest}:
      Con{Fn.func(f), Fns.funcs(rest)}

def Fns.types(fs: List<&2, Fn>) -> List<&2, U32>:
  match fs:
    case Nil{}:
      fs
    case Con{f, rest}:
      Con{Fn.type(f), Fns.types(rest)}

def Fns.ok(fs: List<&2, Fn>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{f, rest}:
      Fn.ok(f) && Fns.ok(rest)

def fn.sized(+f: Fn, +r: List<&2, Word(8n)>) -> {L.Uleb(U32.from_nat(Sd.Name.len(Fn.body(f, Nil{}))), Fn.body(f, r)) == Sized(Fn.body(f, Nil{}), r) : List<&2, Word(8n)>}:
  Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, b => L.Uleb(U32.from_nat(Sd.Name.len(Fn.body(f, Nil{}))), b), Fn.body(f, r), P.app(Fn.body(f, Nil{}), r), body.app(f, r))

# the functions fs, then r. lim: how many bytes there are at most, which 32
# bits hold
def codes(fs: List<&2, Fn>, +r: List<&2, Word(8n)>, +k: Nat, +lim: Nat, +h: K.Yes(Fns.ok(fs)), +e: K.Yes(N.fits(32n, lim)),
  +g: K.Yes(Nat.is_le(Sd.Name.len(Fns.bytes(fs, r)), lim)), +l: K.Yes(Nat.is_le(lim, k))) ->
  {Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, k, List.length(&2, Fn, fs), Fns.bytes(fs, r)) == L.Got(List<&2, Dc.Wasm.Code>, Fns.codes(fs), r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      +m = Fns.bytes(rest, r)
      +b = Fn.body(f, Nil{})
      +q = fn.sized(f, m)
      +g2 = {(%q : K.Yes(Nat.is_le(Sd.Name.len(_), lim)); g : K.Yes(Nat.is_le(Sd.Name.len(Sized(b, m)), lim))) : K.Yes(Nat.is_le(Sd.Name.len(Sized(b, m)), lim))}
      +lb = K.le.trans(Sd.Name.len(b), Sd.Name.len(Sized(b, m)), lim, sized.le(b, m), g2)
      %Equal.sym(List<&2, Word(8n)>, Fns.bytes(fs, r), Sized(b, m), q) :
        {Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, k, 1n+List.length(&2, Fn, rest), _) == L.Got(List<&2, Dc.Wasm.Code>, Con{Fn.code(f), Fns.codes(rest)}, r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>, Dc.Wasm.decode.code(k, Sized(b, m)), L.Got(Dc.Wasm.Code, Fn.code(f), m),
        (+b2 = Fn.body(f, Nil{}); (%body(f, k, K.and.l(Fn.ok(f), Fns.ok(rest), h), K.le.trans(Sd.Name.len(b), lim, k, lb, l)) : {Dc.Wasm.decode.code(k, Sized(b2, m)) == Dc.Wasm.decode.whole(Dc.Wasm.Code, _, m) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}; (%Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Nat>>, Dc.Wasm.decode.count(Sized(b2, m)), L.Got(Nat, Sd.Name.len(b2), P.app(b2, m)), count(Sd.Name.len(b2), P.app(b2, m), N.fits.le(32n, Sd.Name.len(b), lim, lb, e), app.le(b2, m))) : {Dc.Wasm.decode.bind(Nat, Dc.Wasm.Code, _, n => s2 => Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, Dc.Wasm.decode.take(n, s2), c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(k, c), r2))) == Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(k, b2), m) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}; %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>, Dc.Wasm.decode.take(Sd.Name.len(b2), P.app(b2, m)), L.Got(List<&2, Word(8n)>, b2, m), take(b2, m)) : {Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, _, c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(k, c), r2)) == Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(k, b2), m) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}; {==})))) :
        {Dc.Wasm.decode.bind(Dc.Wasm.Code, List<&2, Dc.Wasm.Code>, _, x => s => Dc.Wasm.decode.cons(Dc.Wasm.Code, x, Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, k, List.length(&2, Fn, rest), s))) ==
          L.Got(List<&2, Dc.Wasm.Code>, Con{Fn.code(f), Fns.codes(rest)}, r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>}
      %codes(rest, r, k, lim, K.and.r(Fn.ok(f), Fns.ok(rest), h), e, K.le.trans(Sd.Name.len(m), Sd.Name.len(Sized(b, m)), lim, sized.le.r(b, m), g2), l) : {Dc.Wasm.decode.cons(Dc.Wasm.Code, Fn.code(f), Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, k, List.length(&2, Fn, rest), m)) == Dc.Wasm.decode.cons(Dc.Wasm.Code, Fn.code(f), _) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>}
      {==}
