# Facts about Wasm: the functions of a module
# ===========================================
#
# Fn is a function of a module as the linker writes it: the number of its
# type, its locals and its code. The decoder reads the bytes of the functions
# fs (Fns.bytes, the code section) as Fns.codes(fs).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/decode.bend as Dc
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
import ../../../../Shared/proofs/nums.bend as Nu

# Sizes
# -----

def len(bs: List<&2, Word(8n)>) -> Nat:
  List.length(&2, Word(8n), bs)

# what is before m is no longer than the whole
def skips.le(+s: List<&2, Word(8n)>, +m: List<&2, Word(8n)>, h: R.Skips(s, m)) -> {Nat.is_le(len(m), len(s)) == True{} : Bool}:
  (+j, e) = h
  %Equal.sym(Nat, len(s), Nat.add(len(m), j), e) : {Nat.is_le(len(m), _) == True{} : Bool}
  K.le.add(len(m), j)

# a count of k items, when so many bytes follow
def count(+k: Nat, +r: List<&2, Word(8n)>, +h: {N.fits(Nu.n32(), k) == True{} : Bool}, +g: {Nat.is_le(k, len(r)) == True{} : Bool}) ->
  {Dc.Wasm.decode.count(L.Uleb(U32.from_nat(k), r)) == L.Got(Nat, k, r) : Maybe<&2, Dc.Wasm.Decoded<Nat>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>, Dc.Wasm.decode.u32(L.Uleb(U32.from_nat(k), r)), L.Got(U32, U32.from_nat(k), r), L.u32(U32.from_nat(k), r)) :
    {Dc.Wasm.decode.bind(U32, Nat, _, n => s => Dc.Wasm.decode.count.if(Dc.Wasm.has(s, n), n, s)) == L.Got(Nat, k, r) : Maybe<&2, Dc.Wasm.Decoded<Nat>>}
  %Equal.sym(Bool, Dc.Wasm.has(r, U32.from_nat(k)), True{}, I.has(r, k, h, g)) :
    {Dc.Wasm.decode.count.if(_, U32.from_nat(k), r) == L.Got(Nat, k, r) : Maybe<&2, Dc.Wasm.Decoded<Nat>>}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), k, U321.to.from(k, h)) : {L.Got(Nat, _, r) == L.Got(Nat, k, r) : Maybe<&2, Dc.Wasm.Decoded<Nat>>}
  {==}

def take(c: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> {Dc.Wasm.decode.take(len(c), P.app(c, r)) == L.Got(List<&2, Word(8n)>, c, r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}:
  match c:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>, m => Dc.Wasm.decode.cons(Word(8n), b, m),
        Dc.Wasm.decode.take(len(rest), P.app(rest, r)), L.Got(List<&2, Word(8n)>, rest, r), take(rest, r))

# the bytes c after their number, then r
def Sized(+c: List<&2, Word(8n)>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  L.Uleb(U32.from_nat(len(c)), P.app(c, r))

def len.app(+c: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> {len(P.app(c, r)) == Nat.add(len(c), len(r)) : Nat}:
  K.len.app(Word(8n), c, r)

def app.le(+c: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> {Nat.is_le(len(c), len(P.app(c, r))) == True{} : Bool}:
  %Equal.sym(Nat, len(P.app(c, r)), Nat.add(len(c), len(r)), len.app(c, r)) : {Nat.is_le(len(c), _) == True{} : Bool}
  K.le.add(len(c), len(r))

def app.le.r(+c: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> {Nat.is_le(len(r), len(P.app(c, r))) == True{} : Bool}:
  %Equal.sym(Nat, len(P.app(c, r)), Nat.add(len(c), len(r)), len.app(c, r)) : {Nat.is_le(len(r), _) == True{} : Bool}
  %K.add.comm(len(r), len(c)) : {Nat.is_le(len(r), _) == True{} : Bool}
  K.le.add(len(r), len(c))

# both parts are no longer than the whole
def sized.le(+c: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> {Nat.is_le(len(c), len(Sized(c, r))) == True{} : Bool}:
  K.le.trans(len(c), len(P.app(c, r)), len(Sized(c, r)), app.le(c, r), skips.le(Sized(c, r), P.app(c, r), R.skip.uleb(U32.from_nat(len(c)), P.app(c, r))))

def sized.le.r(+c: List<&2, Word(8n)>, +r: List<&2, Word(8n)>) -> {Nat.is_le(len(r), len(Sized(c, r))) == True{} : Bool}:
  K.le.trans(len(r), len(P.app(c, r)), len(Sized(c, r)), app.le.r(c, r), skips.le(Sized(c, r), P.app(c, r), R.skip.uleb(U32.from_nat(len(c)), P.app(c, r))))

# the count of c's bytes, then c
def sized(-A: Data, -k: List<&2, Word(8n)> -> List<&2, Word(8n)> -> Maybe<&2, Dc.Wasm.Decoded<A>>, +c: List<&2, Word(8n)>, +r: List<&2, Word(8n)>, +h: {N.fits(Nu.n32(), len(c)) == True{} : Bool}) ->
  {Dc.Wasm.decode.bind(Nat, A, Dc.Wasm.decode.count(Sized(c, r)), n => s => Dc.Wasm.decode.bind(List<&2, Word(8n)>, A, Dc.Wasm.decode.take(n, s), k)) == k(c, r) : Maybe<&2, Dc.Wasm.Decoded<A>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Nat>>, Dc.Wasm.decode.count(Sized(c, r)), L.Got(Nat, len(c), P.app(c, r)), count(len(c), P.app(c, r), h, app.le(c, r))) :
    {Dc.Wasm.decode.bind(Nat, A, _, n => s => Dc.Wasm.decode.bind(List<&2, Word(8n)>, A, Dc.Wasm.decode.take(n, s), k)) == k(c, r) : Maybe<&2, Dc.Wasm.Decoded<A>>}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>, Dc.Wasm.decode.take(len(c), P.app(c, r)), L.Got(List<&2, Word(8n)>, c, r), take(c, r)) :
    {Dc.Wasm.decode.bind(List<&2, Word(8n)>, A, _, k) == k(c, r) : Maybe<&2, Dc.Wasm.Decoded<A>>}
  {==}

# Functions
# ---------

type Fn is Data:
  # ls: how many locals of 64 bits it has besides its parameters, in one group
  Fn{t: U32, ls: Maybe<&2, U32>, xs: List<&2, C.As>}

def Locals.bytes(ls: Maybe<&2, U32>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ls:
    case None{}:
      U321.Put(0, r)
    case Some{n}:
      U321.Put(1, L.Uleb(n, U321.Put(126, r)))

def Locals.types(ls: Maybe<&2, U32>) -> List<&2, Sx.Wasm.Valtype>:
  match ls:
    case None{}:
      Nil{}
    case Some{n}:
      K.app(Sx.Wasm.Valtype, List.replicate(Sx.Wasm.Valtype, U32.to_nat(n), C.i64()), Nil{})

def Fn.body(f: Fn, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match f:
    case Fn{_, ls, xs}:
      Locals.bytes(ls, C.As.bytes(xs, U321.Put(11, r)))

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
      P.con.eq(Sd.Byte.from_u32(1), L.Uleb(n, U321.Put(126, P.app(s, r))), P.app(L.Uleb(n, U321.Put(126, s)), r), P.uleb(n, U321.Put(126, s), r))

def body.app(f: Fn, +r: List<&2, Word(8n)>) -> {Fn.body(f, r) == P.app(Fn.body(f, Nil{}), r) : List<&2, Word(8n)>}:
  match f:
    case Fn{_, +ls, +xs}:
      %Equal.sym(List<&2, Word(8n)>, C.As.bytes(xs, U321.Put(11, r)), P.app(C.As.bytes(xs, U321.Put(11, Nil{})), r), P.code(xs, U321.Put(11, Nil{}), r)) :
        {Locals.bytes(ls, _) == P.app(Locals.bytes(ls, C.As.bytes(xs, U321.Put(11, Nil{}))), r) : List<&2, Word(8n)>}
      locals.app(ls, C.As.bytes(xs, U321.Put(11, Nil{})), r)

# the rest of a function's bytes, after the group of its locals gs
def after(f: Nat, gs: Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>) -> Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>:
  Dc.Wasm.decode.bind(List<&2, Dc.Wasm.Locals>, Dc.Wasm.Code, gs, +hs => r => Dc.Wasm.decode.func.if(Dc.Wasm.locals.fit(hs, 0), hs, f, r))

def groups(bs: List<&2, Word(8n)>) -> Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>:
  Dc.Wasm.decode.list(~Dc.Wasm.Locals, ~(f => b => Dc.Wasm.decode.local(b)), 0n, bs)

def items(n: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>:
  Dc.Wasm.decode.items(~Dc.Wasm.Locals, ~(f => b => Dc.Wasm.decode.local(b)), 0n, n, bs)

def groups.none(+c: List<&2, Word(8n)>) -> {groups(U321.Put(0, c)) == L.Got(List<&2, Dc.Wasm.Locals>, Nil{}, c) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>}:
  Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Nat>>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>, m => Dc.Wasm.decode.bind(Nat, List<&2, Dc.Wasm.Locals>, m, n => r => items(n, r)),
    Dc.Wasm.decode.count(L.Uleb(U32.from_nat(0n), c)), L.Got(Nat, 0n, c), count(0n, c, {==}, K.le.of_zero(len(c))))

def groups.one(+n: U32, +c: List<&2, Word(8n)>) ->
  {groups(U321.Put(1, L.Uleb(n, U321.Put(126, c)))) == L.Got(List<&2, Dc.Wasm.Locals>, [Dc.Wasm.Locals{n, C.i64()}], c) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>}:
  +s = L.Uleb(n, U321.Put(126, c))
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Nat>>, Dc.Wasm.decode.count(L.Uleb(U32.from_nat(1n), s)), L.Got(Nat, 1n, s),
    count(1n, s, {==}, K.le.trans(1n, len(U321.Put(126, c)), len(s), K.le.of_zero(len(c)), skips.le(s, U321.Put(126, c), R.skip.uleb(n, U321.Put(126, c)))))) :
    {Dc.Wasm.decode.bind(Nat, List<&2, Dc.Wasm.Locals>, _, k => r => items(k, r)) == L.Got(List<&2, Dc.Wasm.Locals>, [Dc.Wasm.Locals{n, C.i64()}], c) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>, Dc.Wasm.decode.u32(s), L.Got(U32, n, U321.Put(126, c)), L.u32(n, U321.Put(126, c))) :
    {Dc.Wasm.decode.bind(Dc.Wasm.Locals, List<&2, Dc.Wasm.Locals>, Dc.Wasm.decode.bind(U32, Dc.Wasm.Locals, _, k => r => Dc.Wasm.decode.map(Sx.Wasm.Valtype, Dc.Wasm.Locals, t => Dc.Wasm.Locals{k, t}, Dc.Wasm.decode.valtype(r))),
      x => r => Dc.Wasm.decode.cons(Dc.Wasm.Locals, x, items(0n, r))) == L.Got(List<&2, Dc.Wasm.Locals>, [Dc.Wasm.Locals{n, C.i64()}], c) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>}
  {==}

def done(f: Nat, -ls: List<&2, Sx.Wasm.Valtype>, +xs: List<&2, C.As>, +h: {C.As.ok(xs) == True{} : Bool}, +g: {Nat.is_le(len(C.As.bytes(xs, U321.Put(11, Nil{}))), f) == True{} : Bool}) ->
  {Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code, b => Dc.Wasm.Code{ls, b}, Dc.Wasm.decode.expr(f, C.As.bytes(xs, U321.Put(11, Nil{})))) ==
    L.Got(Dc.Wasm.Code, Dc.Wasm.Code{ls, C.As.code(xs, Nil{})}, Nil{}) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  +k = {f : Nat}
  Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>, m => Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code, b => Dc.Wasm.Code{ls, b}, m),
    Dc.Wasm.decode.expr(k, C.As.bytes(xs, U321.Put(11, Nil{}))), L.Got(List<&2, Sx.Wasm.Instr>, C.As.code(xs, Nil{}), Nil{}), Rs.expr(xs, Nil{}, k, h, g))

def locals.le(ls: Maybe<&2, U32>, +c: List<&2, Word(8n)>) -> {Nat.is_le(len(c), len(Locals.bytes(ls, c))) == True{} : Bool}:
  match ls:
    case None{}:
      skips.le(U321.Put(0, c), c, R.skip.one(Sd.Byte.from_u32(0), c))
    case Some{+n}:
      K.le.trans(len(c), len(U321.Put(126, c)), len(U321.Put(1, L.Uleb(n, U321.Put(126, c)))), skips.le(U321.Put(126, c), c, R.skip.one(Sd.Byte.from_u32(126), c)),
        skips.le(U321.Put(1, L.Uleb(n, U321.Put(126, c))), U321.Put(126, c), R.skip.put(Sd.Byte.from_u32(1), L.Uleb(n, U321.Put(126, c)), U321.Put(126, c), R.skip.uleb(n, U321.Put(126, c)))))

# the bytes of a function, alone
def body(f: Fn, +k: Nat, h: {Fn.ok(f) == True{} : Bool}, g: {Nat.is_le(len(Fn.body(f, Nil{})), k) == True{} : Bool}) ->
  {Dc.Wasm.decode.func(k, Fn.body(f, Nil{})) == L.Got(Dc.Wasm.Code, Fn.code(f), Nil{}) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  match f:
    case Fn{_, None{}, +xs}:
      +c = C.As.bytes(xs, U321.Put(11, Nil{}))
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>, groups(U321.Put(0, c)), L.Got(List<&2, Dc.Wasm.Locals>, Nil{}, c), groups.none(c)) :
        {after(k, _) == L.Got(Dc.Wasm.Code, Dc.Wasm.Code{Nil{}, C.As.code(xs, Nil{})}, Nil{}) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
      done(k, Nil{}, xs, h, K.le.trans(len(c), len(Locals.bytes(None{}, c)), k, locals.le(None{}, c), g))
    case Fn{_, Some{+n}, +xs}:
      +c = C.As.bytes(xs, U321.Put(11, Nil{}))
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>, groups(U321.Put(1, L.Uleb(n, U321.Put(126, c)))), L.Got(List<&2, Dc.Wasm.Locals>, [Dc.Wasm.Locals{n, C.i64()}], c), groups.one(n, c)) :
        {after(k, _) == L.Got(Dc.Wasm.Code, Dc.Wasm.Code{Locals.types(Some{n}), C.As.code(xs, Nil{})}, Nil{}) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
      %Equal.sym(Bool, U32.is_ge(U32.add(0, n), 0), True{}, H.ge.zero(U32.add(0, n))) :
        {Dc.Wasm.decode.func.if(Bool.and(_, True{}), [Dc.Wasm.Locals{n, C.i64()}], k, c) == L.Got(Dc.Wasm.Code, Dc.Wasm.Code{Locals.types(Some{n}), C.As.code(xs, Nil{})}, Nil{}) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
      done(k, Locals.types(Some{n}), xs, h, K.le.trans(len(c), len(Locals.bytes(Some{n}, c)), k, locals.le(Some{n}, c), g))

# The code section
# ----------------

# each function after its size
def Fns.bytes(fs: List<&2, Fn>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match fs:
    case Nil{}:
      r
    case Con{+f, rest}:
      L.Uleb(U32.from_nat(len(Fn.body(f, Nil{}))), Fn.body(f, Fns.bytes(rest, r)))

def Fns.codes(fs: List<&2, Fn>) -> List<&2, Dc.Wasm.Code>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      Con{Fn.code(f), Fns.codes(rest)}

def Fns.funcs(fs: List<&2, Fn>) -> List<&2, Sx.Wasm.Func>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      Con{Fn.func(f), Fns.funcs(rest)}

def Fns.types(fs: List<&2, Fn>) -> List<&2, U32>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      Con{Fn.type(f), Fns.types(rest)}

def Fns.ok(fs: List<&2, Fn>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{f, rest}:
      Fn.ok(f) && Fns.ok(rest)

def fn.sized(+f: Fn, +r: List<&2, Word(8n)>) -> {L.Uleb(U32.from_nat(len(Fn.body(f, Nil{}))), Fn.body(f, r)) == Sized(Fn.body(f, Nil{}), r) : List<&2, Word(8n)>}:
  Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, b => L.Uleb(U32.from_nat(len(Fn.body(f, Nil{}))), b), Fn.body(f, r), P.app(Fn.body(f, Nil{}), r), body.app(f, r))

def entry(+f: Fn, +r: List<&2, Word(8n)>, +k: Nat, +h: {Fn.ok(f) == True{} : Bool}, +e: {N.fits(Nu.n32(), len(Fn.body(f, Nil{}))) == True{} : Bool}, +g: {Nat.is_le(len(Fn.body(f, Nil{})), k) == True{} : Bool}) ->
  {Dc.Wasm.decode.code(k, Sized(Fn.body(f, Nil{}), r)) == L.Got(Dc.Wasm.Code, Fn.code(f), r) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  +b = Fn.body(f, Nil{})
  Equal.trans(Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>, Dc.Wasm.decode.code(k, Sized(b, r)), Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(k, b), r), L.Got(Dc.Wasm.Code, Fn.code(f), r),
    sized(Dc.Wasm.Code, c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(k, c), r2), b, r, e),
    Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>, m => Dc.Wasm.decode.whole(Dc.Wasm.Code, m, r), Dc.Wasm.decode.func(k, b), L.Got(Dc.Wasm.Code, Fn.code(f), Nil{}), body(f, k, h, g)))

# the functions fs, then r. lim: how many bytes there are at most, which 32
# bits hold
def codes(fs: List<&2, Fn>, +r: List<&2, Word(8n)>, +k: Nat, +lim: Nat, +h: {Fns.ok(fs) == True{} : Bool}, +e: {N.fits(Nu.n32(), lim) == True{} : Bool},
  +g: {Nat.is_le(len(Fns.bytes(fs, r)), lim) == True{} : Bool}, +l: {Nat.is_le(lim, k) == True{} : Bool}) ->
  {Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, k, List.length(&2, Fn, fs), Fns.bytes(fs, r)) == L.Got(List<&2, Dc.Wasm.Code>, Fns.codes(fs), r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      +m = Fns.bytes(rest, r)
      +b = Fn.body(f, Nil{})
      +q = fn.sized(f, m)
      +g2 = {(%q : {Nat.is_le(len(_), lim) == True{} : Bool}; g : {Nat.is_le(len(Sized(b, m)), lim) == True{} : Bool}) : {Nat.is_le(len(Sized(b, m)), lim) == True{} : Bool}}
      +lb = K.le.trans(len(b), len(Sized(b, m)), lim, sized.le(b, m), g2)
      %Equal.sym(List<&2, Word(8n)>, Fns.bytes(Con{f, rest}, r), Sized(b, m), q) :
        {Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, k, 1n+List.length(&2, Fn, rest), _) == L.Got(List<&2, Dc.Wasm.Code>, Con{Fn.code(f), Fns.codes(rest)}, r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>, Dc.Wasm.decode.code(k, Sized(b, m)), L.Got(Dc.Wasm.Code, Fn.code(f), m),
        entry(f, m, k, K.and.l(Fn.ok(f), Fns.ok(rest), h), N.fits.le(Nu.n32(), len(b), lim, lb, e), K.le.trans(len(b), lim, k, lb, l))) :
        {Dc.Wasm.decode.bind(Dc.Wasm.Code, List<&2, Dc.Wasm.Code>, _, x => s => Dc.Wasm.decode.cons(Dc.Wasm.Code, x, Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, k, List.length(&2, Fn, rest), s))) ==
          L.Got(List<&2, Dc.Wasm.Code>, Con{Fn.code(f), Fns.codes(rest)}, r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>}
      Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>, u => Dc.Wasm.decode.cons(Dc.Wasm.Code, Fn.code(f), u),
        Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, k, List.length(&2, Fn, rest), m), L.Got(List<&2, Dc.Wasm.Code>, Fns.codes(rest), r),
        codes(rest, r, k, lim, K.and.r(Fn.ok(f), Fns.ok(rest), h), e, K.le.trans(len(m), len(Sized(b, m)), lim, sized.le.r(b, m), g2), l))
