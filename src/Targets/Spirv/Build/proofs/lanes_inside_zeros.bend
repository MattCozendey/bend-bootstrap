# A helper reads 0
# ================
#
# The buffer 2 of a helper has zeros in its first 17 words (N.Arrays.none of ./lanes_now.bend). So where the lane makes up zeros (Header of ./lanes_inside_mute.bend), the walk reads them. LEMMA zeros.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U32p
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words_board.bend as Wb
import ../../Machine/proofs/find.bend as Fi
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/reads.bend as Rd
import ../../Machine/proofs/bulk_slide.bend as Bs
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ./lanes_state.bend as S
import ./lanes_sprung.bend as Sp
import ./lanes_inside_mute.bend as Mu

def Vs() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# One of the words
# ----------------

def next(p: Nat, m: Nat, l: Yes(Nat.is_le(p, m)), e: {Nat.is_eq(p, m) == False{} : Bool}) -> Yes(Nat.is_le(1n+p, m)):
  match p m:
    case 0n 0n:
      K.ft(Yes(Nat.is_le(1n, 0n)), e)
    case 0n 1n++q:
      K.le.of_zero(q)
    case 1n+_ 0n:
      l
    case 1n+a 1n+b:
      next(a, b, l, e)

def word.if(b: Bool, +m: Nat, +p: Nat, +v: Mm.Buffers, +b0: U32, +e: {Nat.is_eq(p, m) == b : Bool}, h: S.Words.zero(1n+m, v, b0), l: Li.Le(p, m), k: @+l: Li.Le(1n+p, m) -> {Me.Read(v, b0, Gr.U(p)) == Some{0} : Maybe<&2, U32>}) -> {Me.Read(v, b0, Gr.U(p)) == Some{0} : Maybe<&2, U32>}:
  match b h:
    case True{} Tuple{a, _}:
      %Equal.sym(Nat, p, m, K.eq.nat(p, m, e)) : {Me.Read(v, b0, Gr.U(_)) == Some{0} : Maybe<&2, U32>}
      a
    case False{} _:
      k(next(p, m, l, e))

def word(n: Nat, +p: Nat, +v: Mm.Buffers, +b: U32, +h: S.Words.zero(n, v, b), +l: Li.Le(1n+p, n)) -> {Me.Read(v, b, Gr.U(p)) == Some{0} : Maybe<&2, U32>}:
  match n h:
    case 0n _:
      K.ff({Me.Read(v, b, Gr.U(p)) == Some{0} : Maybe<&2, U32>}, l)
    case 1n++m Tuple{+a, +h}:
      word.if(Nat.is_eq(p, m), m, p, v, b, {==}, (a, h), l, +l2 => word(m, p, v, b, h, l2))

# The number of the word
# ----------------------

def At(x: U32) -> Nat:
  Q.halved(2n, U32.to_nat(x))

def back(+x: U32) -> {U.U(U32.to_nat(x)) == x : U32}:
  Equal.trans(U32, U.U(U32.to_nat(x)), Gr.U(U32.to_nat(x)), x, N.u32.from(U32.to_nat(x)), Pc.u.to(x))

def at.is(+x: U32) -> {O.Right(x, 2n) == Gr.U(At(x)) : U32}:
  Equal.trans(U32, O.Right(x, 2n), U32.shrn(x, 2n), Gr.U(At(x)), Wb.right(2n, x),
    Equal.trans(U32, U32.shrn(x, 2n), U.U(At(x)), Gr.U(At(x)),
      (%back(x) : {U32.shrn(_, 2n) == U.U(At(x)) : U32}; U32p.shrn(2n, U32.to_nat(x), Na.to.fits(x))), N.u32.from(At(x))))

def at.lt(+x: U32, +h: Yes(U32.is_lt(x, 64))) -> Yes(Nat.is_lt(At(x), 16n)):
  U32p.halved.lt(2n, U32.to_nat(x), 16n, Q.lt.nat(x, 64, h))

# The test
# --------

def right.if(b: Bool, +e: Sh.Exp, +d: Sh.Exp, +vs: Vs(), +m: Mm.Buffers, +x: U32, +y: U32, +hd: R.Is(d, vs, m, y), +h: R.Is(Ma.And(e, d), vs, m, x), +nx: Yes(U32.is_ne(x, 0)), +q: {U32.is_ne(y, 0) == b : Bool}) -> Yes(U32.is_ne(y, 0)):
  match b:
    case True{}:
      q
    case False{}:
      K.ff(Yes(U32.is_ne(y, 0)), (%Sp.and.right(e, d, vs, m, x, (%Mu.zero.is(U32.is_eq(y, 0), y, {==}, q) : R.Is(d, vs, m, _); hd), h) : {U32.is_ne(_, 0) == True{} : Bool}; nx))

def left.if(b: Bool, +e: Sh.Exp, +d: Sh.Exp, +vs: Vs(), +m: Mm.Buffers, +x: U32, +y: Bool, +hd: R.Is(e, vs, m, Me.Bit(y)), +h: R.Is(Ma.And(e, d), vs, m, x), +nx: Yes(U32.is_ne(x, 0)), +q: {y == b : Bool}) -> Yes(y):
  match b:
    case True{}:
      q
    case False{}:
      K.ff(Yes(y), (%Sp.and.left(e, d, vs, m, x, (%q : R.Is(e, vs, m, Me.Bit(_)); hd), h) : {U32.is_ne(_, 0) == True{} : Bool}; nx))

def Few() -> Sh.Exp:
  Ma.Lt(Ma.X(), Ma.K(64))

def Other() -> Sh.Exp:
  Ma.Ne(Ma.X(), Ma.K(8))

def Less() -> Sh.Exp:
  Ma.And(Few(), Other())

# the word is one of the first 16
def few(+us: Vs(), +v: Mm.Buffers, +x: U32, +z: U32, +hx: R.Is(Ma.X(), us, v, x), +hz: R.Is(Gt.Arrays.test(), us, v, z), +nz: Yes(U32.is_ne(z, 0))) -> Yes(U32.is_lt(x, 64)):
  +a = {Me.Bit(U32.is_lt(x, 64)) : U32}
  +b = {Me.Bit(U32.is_ne(x, 8)) : U32}
  +ha = {R.bin(Sh.Bin.lt{}, Ma.X(), Ma.K(64), us, v, x, 64, a, hx, {==}, {==}) : R.Is(Few(), us, v, a)}
  +hb = {R.bin(Sh.Bin.ne{}, Ma.X(), Ma.K(8), us, v, x, 8, b, hx, {==}, {==}) : R.Is(Other(), us, v, b)}
  +hm = {R.bin(Sh.Bin.and{}, Few(), Other(), us, v, a, b, U32.and(a, b), ha, hb, {==}) : R.Is(Less(), us, v, U32.and(a, b))}
  left.if(U32.is_lt(x, 64), Few(), Other(), us, v, U32.and(a, b), U32.is_lt(x, 64), ha, hm, right.if(U32.is_ne(U32.and(a, b), 0), Ma.Ne(G.Lent(), Ma.K(0)), Less(), us, v, z, U32.and(a, b), hm, hz, nz, {==}), {==})

# Together
# --------

def Found(+xs: Vs(), +w: Mm.Buffers) -> Data:
  Hp.Ex(U32, at => Gc.And(R.Is(Ma.Shr(Ma.X(), 2), xs, w, at), Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), Ma.Op.number(Ma.Op.flat_get{}), 0, xs, w, Gt.Heads.none(Me.With(U32, xs, Ma.U(), 0, at)), w)))

def own.at(+xs: Vs(), +at: U32, h: Hp.Ex(U32, a => {Me.At(U32, xs, Ma.U(), 0) == Some{a} : Maybe<&2, U32>})) -> {Me.At(U32, Me.With(U32, xs, Ma.U(), 0, at), Ma.U(), 0) == Some{at} : Maybe<&2, U32>}:
  (+a, +e) = h
  Bs.with.same(xs, Ma.U(), 0, at, a, e)

def zeros.at(+xs: Vs(), +w: Mm.Buffers, +x: U32, +full: Gt.Full(xs), +hx: R.Is(Ma.X(), xs, w, x), +l: Yes(U32.is_lt(x, 64)), +z: S.Words.zero(17n, w, 2)) -> Found(xs, w):
  +p = At(x)
  +lp = at.lt(x, l)
  +hs = {R.bin(Sh.Bin.shr{}, Ma.X(), Ma.K(2), xs, w, x, 2, Gr.U(p), hx, {==}, (%at.is(x) : {Me.Bin.eval(Sh.Bin.shr{}, x, 2) == Some{_} : Maybe<&2, U32>}; Fi.shr.by(2n, 2, x, {==}, {==}))) : R.Is(Ma.Shr(Ma.X(), 2), xs, w, Gr.U(p))}
  (Gr.U(p), (hs, Gt.heads.zero(Ma.Op.number(Ma.Op.flat_get{}), Ma.Op.number(Ma.Op.flat_get{}), xs, w, Gr.U(p), hs, own.at(xs, Gr.U(p), Ts.total(Ma.V(Ma.U()), xs, w, {==}, full)),
    word(17n, p, w, 2, z, K.le.trans(1n+p, 16n, 17n, K.lt.le(p, 16n, lp), {==})),
    (%Equal.sym(U32, U32.add(Gr.U(p), 1), Gr.U(1n+p), Rd.one.more(p)) : {Me.Read(w, 2, _) == Some{0} : Maybe<&2, U32>}; word(17n, 1n+p, w, 2, z, K.lt.le(p, 16n, lp))))))

def zeros.of(+xs: Vs(), +us: Vs(), +more: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +full: Gt.Full(xs), +q0: {Ts.Only(xs, Ts.Seen()) == Ts.Only(us, Ts.Seen()) : Vs()}, +z: S.Words.zero(17n, w, 2), h: Mu.Header(Gt.Lane.vars(us, more), y), t: Hp.Ex(U32, x => R.Is(Ma.X(), xs, w, x))) -> Found(xs, w):
  match h t:
    case Tuple{+q, Tuple{+hq, +nq}} Tuple{+x, +hx}:
      zeros.at(xs, w, x, full, hx, few(Gt.Lane.vars(us, more), y, x, q, Gt.wide.exp(Ma.X(), us, more, y, x, Ts.value(Ma.X(), Ts.Seen(), xs, us, y, x, {==}, q0, hx)), hq, nq), z)

# LEMMA. xs: the variables of the walk, us: those of the lane
def zeros(+xs: Vs(), +us: Vs(), +more: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +full: Gt.Full(xs), +q0: {Ts.Only(xs, Ts.Seen()) == Ts.Only(us, Ts.Seen()) : Vs()}, +z: S.Words.zero(17n, w, 2), h: Mu.Header(Gt.Lane.vars(us, more), y)) -> Found(xs, w):
  zeros.of(xs, us, more, y, w, full, q0, z, h, Ts.total(Ma.X(), xs, w, {==}, full))
