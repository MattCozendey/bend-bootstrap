# The jumps of a lane that have to do with forks: small steps of their proofs
# ===========================================================================
#
# The runs are those of ../../Machine/proofs/lets.bend, stores.bend and rows.bend. Here: that all variables are there, that a word that can be read can be written, that
# two words of a slice are not the same, and which words a run left as they were.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J

# All variables are there
# -----------------------

def Head(xs: List<&2, U32>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{x, _}:
      x

def Tail(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# a list whose first n places can be seen
def Shape(n: Nat, +xs: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      xs
    case 1n+p:
      Con{Head(xs), Shape(p, Tail(xs))}

def shape(n: Nat, +m: Nat, xs: List<&2, U32>, h: {List.length(&2, U32, xs) == Nat.add(n, m) : Nat}) -> {Shape(n, xs) == xs : List<&2, U32>}:
  match n xs:
    case 0n _:
      {==}
    case 1n++p Nil{}:
      K.zero.succ({Shape(1n+p, Nil{}) == Nil{} : List<&2, U32>}, Nat.add(p, m), h)
    case 1n++p Con{+x, +rest}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, Shape(p, rest), rest, shape(p, m, rest, K.succ.inj(List.length(&2, U32, rest), Nat.add(p, m), h)))

# LEMMA: a list of so many variables has each of the machine's
def room(+vs: List<&2, U32>, h: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}) -> Le.Room(vs):
  %shape(84n, 3n, vs, h) : Le.Room(_)
  {==}

# Words that are there
# --------------------

def in.has(q: Bool, +d: Mm.Buffer, +i: U32, +x: U32, h: {Bool.pick(Maybe<&2, U32>, q, Some{U32{Mm.Buffer.word(d, i)}}, None{}) == Some{x} : Maybe<&2, U32>}) -> {q == True{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      K.none.some(U32, {False{} == True{} : Bool}, x, h)

def in.of(a: Maybe<&2, Mm.Buffer>, +v: Mm.Buffers, +b: U32, +i: U32, +x: U32, e: {Mm.Buffers.at(v, b) == a : Maybe<&2, Mm.Buffer>}, h: {Maybe.bind(&2, Mm.Buffer, U32, a, c => Me.Read.of(c, i)) == Some{x} : Maybe<&2, U32>}) -> W.In(v, b, i):
  match a:
    case None{}:
      K.none.some(U32, W.In(v, b, i), x, h)
    case Some{+d}:
      (Mm.Buffer.size(d), ((%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, b), Some{d}, e) : {W.Size.of(_) == Some{Mm.Buffer.size(d)} : Maybe<&2, U32>}; {==}), in.has(Me.Has(d, i), d, i, x, h)))

# LEMMA: a word that can be read can be written
def in.read(+v: Mm.Buffers, +b: U32, +i: U32, +x: U32, h: {Me.Read(v, b, i) == Some{x} : Maybe<&2, U32>}) -> W.In(v, b, i):
  in.of(Mm.Buffers.at(v, b), v, b, i, x, {==}, h)

def in.some(+v: Mm.Buffers, +b: U32, +i: U32, h: J.Read.some(v, b, i)) -> W.In(v, b, i):
  (+x, e) = h
  in.read(v, b, i, x, e)

# Places of a slice
# -----------------

def far.if(q: Bool, +r: U32, +i: U32, +j: U32, h: {U32.is_eq(i, j) == False{} : Bool}, e: {U32.is_eq(U32.add(r, i), U32.add(r, j)) == q : Bool}) -> {q == False{} : Bool}:
  match q:
    case False{}:
      {==}
    case True{}:
      %h : {True{} == _ : Bool}
      %Gr.cancel(i, j, r, Equal.trans(U32, U32.add(i, r), U32.add(r, i), U32.add(j, r), Gr.comm(i, r), Equal.trans(U32, U32.add(r, i), U32.add(r, j), U32.add(j, r), Q.eq.of(U32.add(r, i), U32.add(r, j), e), Gr.comm(r, j)))) : {True{} == U32.is_eq(i, _) : Bool}
      Equal.sym(Bool, U32.is_eq(i, i), True{}, Q.eq.same(i))

# LEMMA: two places of a slice are not one
def far(+r: U32, +i: U32, +j: U32, h: {U32.is_eq(i, j) == False{} : Bool}) -> {U32.is_eq(U32.add(r, i), U32.add(r, j)) == False{} : Bool}:
  far.if(U32.is_eq(U32.add(r, i), U32.add(r, j)), r, i, j, h, {==})

# Which words a run wrote
# -----------------------

def Places(cs: St.Stores(), +b: U32) -> List<&2, U32>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{St.Store{c, +j, _}, +rest}:
      Bool.pick(List<&2, U32>, U32.is_eq(c, b), Con{j, Places(rest, b)}, Places(rest, b))

def not.if(q: Bool, +a: Bool, +js: List<&2, U32>, +j: U32, +i: U32, +m: Bool, next: {J.Words.has(js, i) == False{} : Bool} -> {m == True{} : Bool}, h: {J.Words.has(Bool.pick(List<&2, U32>, q, Con{j, js}, js), i) == False{} : Bool}, +e: {U32.is_eq(j, i) == a : Bool}) ->
  {Bool.and(Bool.not(Bool.and(q, a)), m) == True{} : Bool}:
  match q a:
    case False{} _:
      next(h)
    case True{} False{}:
      next((%e : {Bool.or(_, J.Words.has(js, i)) == False{} : Bool}; h))
    case True{} True{}:
      K.ft({False{} == True{} : Bool}, (%e : {Bool.or(_, J.Words.has(js, i)) == False{} : Bool}; h))

def not(cs: St.Stores(), +b: U32, +i: U32, h: {J.Words.has(Places(cs, b), i) == False{} : Bool}) -> {St.Not(cs, b, i) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{St.Store{+c, +j, +x}, +rest}:
      not.if(U32.is_eq(c, b), U32.is_eq(j, i), Places(rest, b), j, i, St.Not(rest, b, i), k => not(rest, b, i, k), h, {==})

# LEMMA: a run leaves all words but those that it wrote
def only(+cs: St.Stores(), +v: Mm.Buffers, +b: U32, +t: St.There(cs, v)) -> J.Only(v, St.After(cs, v), b, Places(cs, b)):
  +i => h => St.kept(cs, v, b, i, t, not(cs, b, i, h))

# the same words in the other order
def turn(a: Bool, b: Bool, c: Bool, h: {Bool.or(a, Bool.or(b, Bool.or(c, False{}))) == False{} : Bool}) -> {Bool.or(c, Bool.or(b, Bool.or(a, False{}))) == False{} : Bool}:
  match a b c:
    case False{} False{} False{}:
      {==}
    case True{} _ _:
      K.ft({Bool.or(c, Bool.or(b, True{})) == False{} : Bool}, h)
    case False{} True{} _:
      K.ft({Bool.or(c, True{}) == False{} : Bool}, h)
    case False{} False{} True{}:
      h

# Steps on a list of variables of which nothing is asked
# ------------------------------------------------------

# a write goes on top of those before it, and the run goes on to the end e
def put(+b: U32, +a: Sh.Exp, +y: Sh.Exp, +d: Sh.Code, +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +j: U32, +x: U32, +e: R.End(), t: St.There(cs, v), ha: R.Is(a, vs, St.After(cs, v), j), hy: R.Is(y, vs, St.After(cs, v), x), i: W.In(v, b, j),
  next: {Me.Code.run(d, 0, 0, 0, vs, St.After(Con{St.Store{b, j, x}, cs}, v)) == e : R.End()}) -> {Me.Code.run(Sh.Code.put{b, a, y, d}, 0, 0, 0, vs, St.After(cs, v)) == e : R.End()}:
  R.put(o => {o == e : R.End()}, b, a, y, d, 0, 0, vs, St.After(cs, v), j, x, St.After(Con{St.Store{b, j, x}, cs}, v), ha, hy, St.write(cs, v, b, j, x, t, i), next)

# Shifts
# ------

def shl.is(x: U32) -> {O.Left(x, 2n) == U32.shln(x, 2n) : U32}:
  match x:
    case U32{+w}:
      {==}

def shl(+x: U32) -> {Me.Bin.eval(Sh.Bin.shl{}, x, 2) == Some{U32.shln(x, 2n)} : Maybe<&2, U32>}:
  %shl.is(x) : {Me.Bin.eval(Sh.Bin.shl{}, x, 2) == Some{_} : Maybe<&2, U32>}
  Wo.shl(x, 2)

def half.double(n: Nat) -> {Q.half(Nat.double(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, z => 1n+z, Q.half(Nat.double(p)), p, half.double(p))

def eight(+n: Nat) -> {Nat.mul(8n, n) == Nat.double(Nat.double(Nat.double(n))) : Nat}:
  Li.eq([n], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}}}}}}}, Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}, Unit{}, {==}, {==})

# LEMMA: the address of a record in bytes, as a place in the buffer of the cells
def place(+id: Nat, +h: {N.fits(Nu.n32(), Nat.mul(8n, id)) == True{} : Bool}) -> {Me.Bin.eval(Sh.Bin.shr{}, S.Bytes(id), 2) == Some{Ls.At(id)} : Maybe<&2, U32>}:
  %Equal.sym(U32, Ls.At(id), Gr.U(Nat.double(id)), Ls.at.u(id)) : {Me.Bin.eval(Sh.Bin.shr{}, S.Bytes(id), 2) == Some{_} : Maybe<&2, U32>}
  %half.double(Nat.double(id)) : {Me.Bin.eval(Sh.Bin.shr{}, S.Bytes(id), 2) == Some{Gr.U(_)} : Maybe<&2, U32>}
  %half.double(Nat.double(Nat.double(id))) : {Me.Bin.eval(Sh.Bin.shr{}, S.Bytes(id), 2) == Some{Gr.U(Q.half(_))} : Maybe<&2, U32>}
  %eight(id) : {Me.Bin.eval(Sh.Bin.shr{}, S.Bytes(id), 2) == Some{Gr.U(Q.half(Q.half(_)))} : Maybe<&2, U32>}
  %Fn.right(2n, Nat.mul(8n, id), h) : {Me.Bin.eval(Sh.Bin.shr{}, S.Bytes(id), 2) == Some{_} : Maybe<&2, U32>}
  Wo.shr(S.Bytes(id), 2)

def shr.is(x: U32) -> {O.Right(x, 2n) == U32.shrn(x, 2n) : U32}:
  match x:
    case U32{+w}:
      {==}

def shr(+x: U32) -> {Me.Bin.eval(Sh.Bin.shr{}, x, 2) == Some{U32.shrn(x, 2n)} : Maybe<&2, U32>}:
  %shr.is(x) : {Me.Bin.eval(Sh.Bin.shr{}, x, 2) == Some{_} : Maybe<&2, U32>}
  Wo.shr(x, 2)
