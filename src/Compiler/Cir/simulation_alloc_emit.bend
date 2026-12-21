# compiler: the cells that the machine takes, and the output's bytes
# ==================================================================
#
# Arithmetic for memory growth, invariant preservation for bump allocation
# (using the zero-tail invariant Q.ZT so no zero-writes are needed) and
# byte emission, and multi-frame WASM step lemmas for the three builtin
# helper functions (Cir.fn.alloc, Cir.fn.make, Cir.fn.release) as well as
# Cir.code.oom, Cir.code.check_oom, Cir.code.grow, and Cir.code.emit.

import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/i32/impl.bend as Wa
import ./impl.bend as Cr
import ../need_big.bend as N
import ./instrs_round_trip.bend as I
import ./module_round_trip.bend as M
import ./simulation_steps.bend as S
import ./simulation_memory_bytes.bend as Y
import ./simulation_numbers.bend as Z
import ./simulation_relation.bend as Q
import ./simulation_write_frame.bend as F
import ./simulation_expr.bend as E

# Words
# -----

# (x - p) + p = x, with the carries of the subtraction c and of the addition
# not c
def W.subadd(+n: Nat, +x: Word(n), +p: Word(n), c: Bool) ->
  {Word.adc(n, Word.adc(n, x, p, True{}, c), p, False{}, Bool.not(c)) == x : Word(n)}:
  match n:
    case 0n:
      match x p:
        case WNil{} WNil{}:
          {==}
    case 1n+q:
      match x p c:
        case WCon{False{}, +xt} WCon{False{}, +pt} False{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, False{}), pt, False{}, True{}), xt, W.subadd(q, xt, pt, False{}))
        case WCon{False{}, +xt} WCon{False{}, +pt} True{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, True{}), pt, False{}, False{}), xt, W.subadd(q, xt, pt, True{}))
        case WCon{False{}, +xt} WCon{True{}, +pt} False{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, False{}), pt, False{}, True{}), xt, W.subadd(q, xt, pt, False{}))
        case WCon{False{}, +xt} WCon{True{}, +pt} True{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, False{}), pt, False{}, True{}), xt, W.subadd(q, xt, pt, False{}))
        case WCon{True{}, +xt} WCon{False{}, +pt} False{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{True{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, True{}), pt, False{}, False{}), xt, W.subadd(q, xt, pt, True{}))
        case WCon{True{}, +xt} WCon{False{}, +pt} True{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{True{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, True{}), pt, False{}, False{}), xt, W.subadd(q, xt, pt, True{}))
        case WCon{True{}, +xt} WCon{True{}, +pt} False{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{True{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, False{}), pt, False{}, True{}), xt, W.subadd(q, xt, pt, False{}))
        case WCon{True{}, +xt} WCon{True{}, +pt} True{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{True{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, True{}), pt, False{}, False{}), xt, W.subadd(q, xt, pt, True{}))

# (x - p) + p = x
def U32.subadd(+x: U32, +p: U32) -> {U32.add(U32.sub(x, p), p) == x : U32}:
  match x p:
    case U32{+xw} U32{+pw}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, Word.adc(32n, xw, pw, True{}, True{}), pw, False{}, False{}), xw, W.subadd(32n, xw, pw, True{}))

# p + (x - p) = x
def U32.addsub(+p: U32, +x: U32) -> {U32.add(p, U32.sub(x, p)) == x : U32}:
  Equal.trans(U32, U32.add(p, U32.sub(x, p)), U32.add(U32.sub(x, p), p), x, U32.add_comm(p, U32.sub(x, p)), U32.subadd(x, p))

# The literal 268435456 = 2^28 = P
def lit.P(+P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}) -> {U32.to_nat(268435456) == P : Nat}:
  F.lit.P(P, W, hW, hP)

# Right shift upper bound
# -----------------------

# 1 + x <= 2 * (1 + (x >> 1))
def shr.up(x: U32) -> N.Le(1n+U32.to_nat(x), Nat.double(1n+U32.to_nat(U32.shr(x)))):
  match x:
    case U32{w}:
      match w:
        case WCon{False{}, +t}:
          %Equal.sym(Nat, Word.to_nat(32n, Word.shr.pad(31n, t)), Word.to_nat(31n, t), Z.pad.val(31n, t)) :
            N.Le(1n+Nat.double(Word.to_nat(31n, t)), Nat.double(1n+_))
          N.le_succ(1n+Nat.double(Word.to_nat(31n, t)), 1n+Nat.double(Word.to_nat(31n, t)), N.le_refl(1n+Nat.double(Word.to_nat(31n, t))))
        case WCon{True{}, +t}:
          %Equal.sym(Nat, Word.to_nat(32n, Word.shr.pad(31n, t)), Word.to_nat(31n, t), Z.pad.val(31n, t)) :
            N.Le(2n+Nat.double(Word.to_nat(31n, t)), Nat.double(1n+_))
          N.le_refl(2n+Nat.double(Word.to_nat(31n, t)))

# 1 + x <= 2^k * (1 + (x >> k))
def shrn.up(k: Nat, +x: U32) -> N.Le(1n+U32.to_nat(x), N.D(k, 1n+U32.to_nat(U32.shrn(x, k)))):
  match k:
    case 0n:
      N.le_refl(1n+U32.to_nat(x))
    case 1n+(+p):
      +y = U32.shr(x)
      +h1 = shr.up(x)
      +h2 = N.double_mono(1n+U32.to_nat(y), N.D(p, 1n+U32.to_nat(U32.shrn(y, p))), shrn.up(p, y))
      N.le_rw_r(1n+U32.to_nat(x), Nat.double(N.D(p, 1n+U32.to_nat(U32.shrn(y, p)))),
        Nat.double(N.D(p, 1n+U32.to_nat(U32.shrn(x, 1n+p)))),
        Equal.cong(U32, Nat, z => Nat.double(N.D(p, 1n+U32.to_nat(z))), U32.shrn(y, p), U32.shrn(x, 1n+p),
          Equal.sym(U32, U32.shrn(x, 1n+p), U32.shrn(y, p), Z.shrn.succ(x, p))),
        N.le_trans(1n+U32.to_nat(x), Nat.double(1n+U32.to_nat(y)), Nat.double(N.D(p, 1n+U32.to_nat(U32.shrn(y, p)))), h1, h2))

# Lists and order helpers
# -----------------------

# setting element r in a list of length > r and getting element r gives v
def get.set(xs: List<&2, U32>, r: Nat, +v: U32, h: {Nat.is_lt(r, List.length(&2, U32, xs)) == True{} : Bool}) ->
  {List.get(&2, U32, List.set(&2, U32, xs, r, v), r) == Some{v} : Maybe<&2, U32>}:
  match xs r:
    case Nil{} 0n:
      Empty.absurd({List.get(&2, U32, Nil{}, 0n) == Some{v} : Maybe<&2, U32>}, N.false_ne_true(h))
    case Nil{} 1n+p:
      Empty.absurd({List.get(&2, U32, Nil{}, 1n+p) == Some{v} : Maybe<&2, U32>}, N.false_ne_true(h))
    case Con{_, _} 0n:
      {==}
    case Con{_, t} 1n+p:
      get.set(t, p, v, h)

# x <= 2^k x
def D.ge(+k: Nat, +x: Nat) -> N.Le(x, N.D(k, x)):
  match k:
    case 0n:
      N.le_refl(x)
    case 1n+p:
      N.le_trans(x, N.D(p, x), Nat.double(N.D(p, x)), D.ge(p, x), Q.le.double(N.D(p, x)))

def le.succ.double(x: Nat, hx: N.Le(1n, x)) -> N.Le(1n+x, Nat.double(x)):
  match x:
    case 0n:
      Empty.absurd(N.Le(1n, 0n), hx)
    case 1n+q:
      Q.le.double(q)

# 1 + x <= 2^k x for x >= 1 and k >= 1
def D.gt(+k: Nat, +x: Nat, hk: N.Le(1n, k), hx: N.Le(1n, x)) -> N.Le(1n+x, N.D(k, x)):
  match k:
    case 0n:
      Empty.absurd(N.Le(1n+x, x), hk)
    case 1n+p:
      N.le_trans(1n+x, Nat.double(x), Nat.double(N.D(p, x)),
        le.succ.double(x, hx), N.double_mono(x, N.D(p, x), D.ge(p, x)))

def rel.nle(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), e: {Cmp.is_le(c) == False{} : Bool}) -> N.Le(1n+y, x):
  match c:
    case LT{}:
      Empty.absurd(N.Le(1n+y, x), N.true_ne_false(e))
    case EQ{}:
      Empty.absurd(N.Le(1n+y, x), N.true_ne_false(e))
    case GT{}:
      r

# U32.is_le(a, b) == False gives 1 + b <= a
def nle.u32(+a: U32, +b: U32, e: {U32.is_le(a, b) == False{} : Bool}) -> N.Le(1n+U32.to_nat(b), U32.to_nat(a)):
  rel.nle(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

# 2 + x <= 2^16 x for x >= 1
def D.gt2(+x: Nat, hx: N.Le(1n, x)) -> N.Le(2n+x, N.D(16n, x)):
  +h1 = D.gt(15n, x, Unit{}, hx)
  N.le_trans(2n+x, Nat.double(1n+x), Nat.double(N.D(15n, x)),
    Q.le.double(x), N.double_mono(1n+x, N.D(15n, x), h1))

def lit.max.w() -> {4294967295 == U32{N.ones(32n, 32n)} : U32}:
  {==}

def lit.max(+W: Nat, +hW: {W == Z.H.W(32n) : Nat}) -> {1n+U32.to_nat(4294967295) == W : Nat}:
  %Equal.sym(U32, 4294967295, U32{N.ones(32n, 32n)}, lit.max.w()) : {1n+U32.to_nat(_) == W : Nat}
  %Equal.sym(Nat, U32.to_nat(U32{N.ones(32n, 32n)}), Word.to_nat(32n, N.ones(32n, 32n)), N.u32_to_nat(N.ones(32n, 32n))) : {1n+_ == W : Nat}
  Equal.trans(Nat, 1n+Word.to_nat(32n, N.ones(32n, 32n)), N.D(32n, 1n), W, N.ones_val(32n, 32n, Unit{}), Z.d32.w(W, hW))

def pg.ne.sym(+pg: U32, +M: U32, +W: Nat, hM: {1n+U32.to_nat(M) == W : Nat}, hb: N.Le(Q.PB(pg), W), hp: N.Le(1n, U32.to_nat(pg))) ->
  {U32.is_ne(pg, M) == True{} : Bool}:
  +h = N.le_trans(2n+U32.to_nat(pg), Q.PB(pg), W, D.gt2(U32.to_nat(pg), hp), hb)
  +hlt = N.le_rw_r(2n+U32.to_nat(pg), W, 1n+U32.to_nat(M), Equal.sym(Nat, 1n+U32.to_nat(M), W, hM), h)
  +hne = F.ne.nat(pg, M, Inl{hlt})
  %Equal.sym(Bool, U32.is_eq(pg, M), False{}, hne) : {Bool.not(_) == True{} : Bool}
  {==}

# a page count pg >= 1 with 2^16 * pg <= 2^32 is not 4294967295
def pg.ne(+pg: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, hb: N.Le(Q.PB(pg), W), hp: N.Le(1n, U32.to_nat(pg))) ->
  {U32.is_ne(pg, 4294967295) == True{} : Bool}:
  pg.ne.sym(pg, 4294967295, W, lit.max(W, hW), hb, hp)

def lt.sym.to(+x: U32, +M: U32, +P: Nat, eM: {U32.to_nat(M) == P : Nat}, h: N.Le(1n+U32.to_nat(x), P)) -> {U32.is_lt(x, M) == True{} : Bool}:
  Z.lt.to(x, M, N.le_rw_r(1n+U32.to_nat(x), P, U32.to_nat(M), Equal.sym(Nat, U32.to_nat(M), P, eM), h))

def lt.sym.of(+x: U32, +M: U32, +P: Nat, eM: {U32.to_nat(M) == P : Nat}, e: {U32.is_lt(x, M) == True{} : Bool}) -> N.Le(1n+U32.to_nat(x), P):
  N.le_rw_r(1n+U32.to_nat(x), U32.to_nat(M), P, eM, Z.lt.of(x, M, e))

def s2w.go(S: Nat, +W: Nat, h16: N.Le(16n, W), hs: N.Le(1n+N.D(16n, S), W)) -> N.Le(2n+S, W):
  match S:
    case 0n:
      N.le_trans(2n, 16n, W, Unit{}, h16)
    case 1n+(+q):
      N.le_trans(3n+q, 1n+N.D(16n, 1n+q), W, N.le_succ(3n+q, N.D(16n, 1n+q), D.gt2(1n+q, N.le_zero(q))), hs)

def s2w(+b: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +h16: N.Le(16n, W)) -> N.Le(2n+U32.to_nat(U32.shrn(b, 16n)), W):
  +S = U32.to_nat(U32.shrn(b, 16n))
  +hb = Z.u32.w(b, W, hW)
  +hs = N.le_trans(1n+N.D(16n, S), 1n+U32.to_nat(b), W, Z.shrn.le(16n, b), hb)
  s2w.go(S, W, h16, hs)

def pos.of.D(+x: Nat, h: N.Le(16n, N.D(16n, x))) -> N.Le(1n, x):
  match x:
    case 0n:
      Empty.absurd(N.Le(1n, 0n), N.le_rw_r(16n, N.D(16n, 0n), 0n, Q.D.zero(16n), h))
    case 1n+q:
      N.le_zero(q)

def sub.succ.l(+x: Nat, +y: Nat, h: N.Le(y, x)) -> {Nat.sub(1n+x, y) == 1n+Nat.sub(x, y) : Nat}:
  match x y:
    case _ 0n:
      {==}
    case 0n 1n+q:
      Empty.absurd({Nat.sub(1n, 1n+q) == 1n+Nat.sub(0n, 1n+q) : Nat}, h)
    case 1n+p 1n+q:
      sub.succ.l(p, q, h)

def RB.snoc(q: Nat, +m: Wa.Wasm.Bytes, +x: U32) ->
  {Q.RB(1n+q, m, x) == List.append(&2, Word(8n), Q.RB(q, m, x), [Y.R8(m, Z.incn(q, x))]) : List<&2, Word(8n)>}:
  match q:
    case 0n:
      {==}
    case 1n+p:
      F.cons.cong(Word(8n), Y.R8(m, x), Y.R8(m, x), Q.RB(1n+p, m, U32.inc(x)),
        List.append(&2, Word(8n), Q.RB(p, m, U32.inc(x)), [Y.R8(m, Z.incn(p, U32.inc(x)))]),
        {==}, RB.snoc(p, m, U32.inc(x)))

def revgo.app(xs: List<&2, Word(8n)>, +acc: List<&2, Word(8n)>, +ys: List<&2, Word(8n)>) ->
  {List.reverse.go(&2, Word(8n), xs, List.append(&2, Word(8n), acc, ys)) == List.append(&2, Word(8n), List.reverse.go(&2, Word(8n), xs, acc), ys) : List<&2, Word(8n)>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      revgo.app(t, Con{h, acc}, ys)

def rev.cons(+y: Word(8n), +xs: List<&2, Word(8n)>) ->
  {List.reverse(&2, Word(8n), Con{y, xs}) == List.append(&2, Word(8n), List.reverse(&2, Word(8n), xs), [y]) : List<&2, Word(8n)>}:
  revgo.app(xs, Nil{}, [y])

def and.ok(a: Bool, b: Bool, e: {Bool.and(a, b) == True{} : Bool}) ->
  {U32.is_zero(U32.and(Bool.to_u32(a), Bool.to_u32(b))) == False{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      Empty.absurd({U32.is_zero(U32.and(1, 0)) == False{} : Bool}, N.false_ne_true(e))
    case False{} _:
      Empty.absurd({U32.is_zero(U32.and(0, Bool.to_u32(b))) == False{} : Bool}, N.false_ne_true(e))

def and.fail(a: Bool, b: Bool, e: {Bool.and(a, b) == False{} : Bool}) ->
  {U32.is_zero(U32.and(Bool.to_u32(a), Bool.to_u32(b))) == True{} : Bool}:
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      Empty.absurd({U32.is_zero(U32.and(1, 1)) == True{} : Bool}, N.true_ne_false(e))

def ge.rel(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), h: N.Le(y, x)) -> {Cmp.is_ge(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_trans(1n+x, y, x, r, h)))
    case EQ{}:
      {==}
    case GT{}:
      {==}

def ge.of(+a: U32, +b: U32, h: N.Le(U32.to_nat(b), U32.to_nat(a))) -> {U32.is_ge(a, b) == True{} : Bool}:
  ge.rel(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def tz.t(b: Bool, e: {b == True{} : Bool}) -> {U32.is_zero(Bool.to_u32(b)) == False{} : Bool}:
  %Equal.sym(Bool, b, True{}, e) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}
  {==}

def tz.f(b: Bool, e: {b == False{} : Bool}) -> {U32.is_zero(Bool.to_u32(b)) == True{} : Bool}:
  %Equal.sym(Bool, b, False{}, e) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}
  {==}

# Pages needed for a cell or byte
# -------------------------------

def nc(+nx: U32) -> U32:
  U32.inc(U32.shrn(U32.add(Cr.Cir.at(nx), 15), 16n))

def eb(+nx: U32, +on: U32) -> U32:
  U32.add(Cr.Cir.at(nx), on)

def nce(+nx: U32, +on: U32) -> U32:
  U32.inc(U32.shrn(eb(nx, on), 16n))

def room.b(+nx: U32, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hnx: N.Le(1n+U32.to_nat(nx), P)) -> {U32.to_nat(U32.add(Cr.Cir.at(nx), 15)) == 15n+N.D(4n, U32.to_nat(nx)) : Nat}:
  +NX = U32.to_nat(nx)
  +et = F.at.nat(nx, P, W, hW, hP, hnx)
  +hroom = F.cell.room(NX, P, W, hP, hnx)
  +hsum = N.le_rw_l(16n+N.D(4n, NX), 1n+Nat.add(U32.to_nat(Cr.Cir.at(nx)), 15n), W,
    Equal.trans(Nat, 16n+N.D(4n, NX), 1n+Nat.add(N.D(4n, NX), 15n), 1n+Nat.add(U32.to_nat(Cr.Cir.at(nx)), 15n),
      Equal.cong(Nat, Nat, z => 1n+z, 15n+N.D(4n, NX), Nat.add(N.D(4n, NX), 15n), Z.add.comm(15n, N.D(4n, NX))),
      Equal.cong(Nat, Nat, z => 1n+Nat.add(z, 15n), N.D(4n, NX), U32.to_nat(Cr.Cir.at(nx)), Equal.sym(Nat, U32.to_nat(Cr.Cir.at(nx)), N.D(4n, NX), et))), hroom)
  Equal.trans(Nat, U32.to_nat(U32.add(Cr.Cir.at(nx), 15)), Nat.add(U32.to_nat(Cr.Cir.at(nx)), 15n), 15n+N.D(4n, NX),
    Z.u32.add_ex(Cr.Cir.at(nx), 15, W, hW, hsum),
    Equal.trans(Nat, Nat.add(U32.to_nat(Cr.Cir.at(nx)), 15n), Nat.add(N.D(4n, NX), 15n), 15n+N.D(4n, NX),
      Equal.cong(Nat, Nat, z => Nat.add(z, 15n), U32.to_nat(Cr.Cir.at(nx)), N.D(4n, NX), et),
      Z.add.comm(N.D(4n, NX), 15n)))

def room.of(+b: U32, +p2: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +h16: N.Le(16n, W),
  +h: N.Le(U32.to_nat(U32.inc(U32.shrn(b, 16n))), U32.to_nat(p2))) -> N.Le(1n+U32.to_nat(b), Q.PB(p2)):
  +sh = U32.shrn(b, 16n)
  +e1 = F.inc.nat(sh, W, hW, s2w(b, W, hW, h16))
  +h1 = N.le_rw_l(U32.to_nat(U32.inc(sh)), 1n+U32.to_nat(sh), U32.to_nat(p2), e1, h)
  N.le_trans(1n+U32.to_nat(b), N.D(16n, 1n+U32.to_nat(sh)), Q.PB(p2), shrn.up(16n, b), M.D_mono(16n, 1n+U32.to_nat(sh), U32.to_nat(p2), h1))

def room.pb(+nx: U32, +p2: U32, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hnx: N.Le(1n+U32.to_nat(nx), P), +h: N.Le(U32.to_nat(nc(nx)), U32.to_nat(p2))) -> N.Le(N.D(4n, 1n+U32.to_nat(nx)), Q.PB(p2)):
  +b = U32.add(Cr.Cir.at(nx), 15)
  +eb2 = room.b(nx, P, W, hW, hP, hnx)
  +h1 = room.of(b, p2, W, hW, F.w16(W, hW), h)
  N.le_rw_l(1n+U32.to_nat(b), 16n+N.D(4n, U32.to_nat(nx)), Q.PB(p2),
    Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(b), 15n+N.D(4n, U32.to_nat(nx)), eb2), h1)

def pb2.le(+p2: U32, +lm: U32, +G: Nat, +W: Nat, +hG: {N.D(16n, G) == W : Nat},
  hpl: N.Le(U32.to_nat(p2), U32.to_nat(lm)), hlm: N.Le(U32.to_nat(lm), G)) -> N.Le(Q.PB(p2), W):
  N.le_rw_r(Q.PB(p2), N.D(16n, G), W, hG, M.D_mono(16n, U32.to_nat(p2), G, N.le_trans(U32.to_nat(p2), U32.to_nat(lm), G, hpl, hlm)))

# Monotonicity of Inv and eval under page growth
# ----------------------------------------------

def CF.mono(q: Nat, +nx: Nat, +p1: Nat, +p2: Nat, h: N.Le(p1, p2), hc: Q.CF(q, nx, p1)) -> Q.CF(q, nx, p2):
  match q:
    case 0n:
      Unit{}
    case 1n+_:
      N.le_trans(N.D(4n, nx), p1, p2, hc, h)

def OF.mono(o: Nat, +nx: Nat, +p1: Nat, +p2: Nat, h: N.Le(p1, p2), ho: Q.OF(o, nx, p1)) -> Q.OF(o, nx, p2):
  match o:
    case 0n:
      Unit{}
    case 1n+q:
      N.le_trans(Nat.add(N.D(4n, nx), 1n+q), p1, p2, ho, h)

def inv.pg(+P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +p2: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +hp: N.Le(U32.to_nat(pg), U32.to_nat(p2)), +hpl: N.Le(U32.to_nat(p2), U32.to_nat(lm))) ->
  Q.Inv(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m):
  +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
  +hpb = M.D_mono(16n, U32.to_nat(pg), U32.to_nat(p2), hp)
  +hB2 : Q.Bounds(P, G, a, nx, fi, im, p2, lm, inp, on) =
    (((Q.b.a(P, G, a, nx, fi, im, pg, lm, inp, on, hB), Q.b.k(P, G, a, nx, fi, im, pg, lm, inp, on, hB)),
      (Q.b.e16(P, G, a, nx, fi, im, pg, lm, inp, on, hB),
       N.le_trans(Nat.add(U32.to_nat(a), List.length(&2, Word(8n), inp)), Q.PB(pg), Q.PB(p2), Q.b.epb(P, G, a, nx, fi, im, pg, lm, inp, on, hB), hpb))),
     ((Q.b.efi(P, G, a, nx, fi, im, pg, lm, inp, on, hB), Q.b.nx(P, G, a, nx, fi, im, pg, lm, inp, on, hB)),
      ((CF.mono(Nat.sub(U32.to_nat(nx), U32.to_nat(fi)), U32.to_nat(nx), Q.PB(pg), Q.PB(p2), hpb, Q.b.cf(P, G, a, nx, fi, im, pg, lm, inp, on, hB)),
        OF.mono(U32.to_nat(on), U32.to_nat(nx), Q.PB(pg), Q.PB(p2), hpb, Q.b.of(P, G, a, nx, fi, im, pg, lm, inp, on, hB))),
       (Q.b.lm(P, G, a, nx, fi, im, pg, lm, inp, on, hB), hpl))))
  (((Q.inv.ea(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI), Q.q.size(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)),
    (Q.inv.book(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI), Q.inv.inp(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI))),
   ((Q.inv.fle(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI), Q.inv.mach(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)),
    ((Q.inv.out(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI),
      (Q.inv.free(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI), Q.inv.next(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI))),
     (Q.inv.zt(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI), hB2))))

def eval.field.pg(mc: Maybe<&2, U32>, +k: Nat, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +p1: U32, +p2: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32) ->
  {Cr.Cir.eval.field(k, mc, Q.St(rg, cl, fr, nx, fi, im, p1, lm, inp, ou, on)) ==
    Cr.Cir.eval.field(k, mc, Q.St(rg, cl, fr, nx, fi, im, p2, lm, inp, ou, on)) : Maybe<&2, U32>}:
  match mc:
    case None{}:
      {==}
    case Some{_}:
      {==}

def eval.byte.pg(in_func: Bool, +mc1: Maybe<&2, U32>, +mc2: Maybe<&2, U32>, +inp: List<&2, Word(8n)>,
  ec: {mc1 == mc2 : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in.if(in_func, u => Cr.Cir.eval.byte(mc1, inp)) ==
    Cr.Cir.eval.in.if(in_func, u => Cr.Cir.eval.byte(mc2, inp)) : Maybe<&2, U32>}:
  match in_func:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.byte(z, inp), mc1, mc2, ec)

def eval.pg(+in_func: Bool, e: Cr.Cir.Expr, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +p1: U32, +p2: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32) ->
  {Cr.Cir.eval.in(in_func, e, Q.St(rg, cl, fr, nx, fi, im, p1, lm, inp, ou, on)) ==
    Cr.Cir.eval.in(in_func, e, Q.St(rg, cl, fr, nx, fi, im, p2, lm, inp, ou, on)) : Maybe<&2, U32>}:
  match e:
    case Cr.Cir.Expr.const{_}:
      {==}
    case Cr.Cir.Expr.get{_}:
      {==}
    case Cr.Cir.Expr.op{+o, +a, +b}:
      +ea = eval.pg(in_func, a, rg, cl, fr, nx, fi, im, p1, p2, lm, inp, ou, on)
      +eb2 = eval.pg(in_func, b, rg, cl, fr, nx, fi, im, p1, p2, lm, inp, ou, on)
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, a, Q.St(rg, cl, fr, nx, fi, im, p1, lm, inp, ou, on)),
        Cr.Cir.eval.in(in_func, a, Q.St(rg, cl, fr, nx, fi, im, p2, lm, inp, ou, on)), ea) :
        {Cr.Cir.eval.op(o, _, Cr.Cir.eval.in(in_func, b, Q.St(rg, cl, fr, nx, fi, im, p1, lm, inp, ou, on))) ==
          Cr.Cir.eval.op(o, Cr.Cir.eval.in(in_func, a, Q.St(rg, cl, fr, nx, fi, im, p2, lm, inp, ou, on)),
            Cr.Cir.eval.in(in_func, b, Q.St(rg, cl, fr, nx, fi, im, p2, lm, inp, ou, on))) : Maybe<&2, U32>}
      Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.op(o, Cr.Cir.eval.in(in_func, a, Q.St(rg, cl, fr, nx, fi, im, p2, lm, inp, ou, on)), z),
        Cr.Cir.eval.in(in_func, b, Q.St(rg, cl, fr, nx, fi, im, p1, lm, inp, ou, on)),
        Cr.Cir.eval.in(in_func, b, Q.St(rg, cl, fr, nx, fi, im, p2, lm, inp, ou, on)), eb2)
    case Cr.Cir.Expr.eqz{+a}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.eqz(z),
        Cr.Cir.eval.in(in_func, a, Q.St(rg, cl, fr, nx, fi, im, p1, lm, inp, ou, on)),
        Cr.Cir.eval.in(in_func, a, Q.St(rg, cl, fr, nx, fi, im, p2, lm, inp, ou, on)),
        eval.pg(in_func, a, rg, cl, fr, nx, fi, im, p1, p2, lm, inp, ou, on))
    case Cr.Cir.Expr.field{+k, +c}:
      +ec = eval.pg(in_func, c, rg, cl, fr, nx, fi, im, p1, p2, lm, inp, ou, on)
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, c, Q.St(rg, cl, fr, nx, fi, im, p1, lm, inp, ou, on)),
        Cr.Cir.eval.in(in_func, c, Q.St(rg, cl, fr, nx, fi, im, p2, lm, inp, ou, on)), ec) :
        {Cr.Cir.eval.field(k, _, Q.St(rg, cl, fr, nx, fi, im, p1, lm, inp, ou, on)) ==
          Cr.Cir.eval.field(k, Cr.Cir.eval.in(in_func, c, Q.St(rg, cl, fr, nx, fi, im, p2, lm, inp, ou, on)), Q.St(rg, cl, fr, nx, fi, im, p2, lm, inp, ou, on)) : Maybe<&2, U32>}
      eval.field.pg(Cr.Cir.eval.in(in_func, c, Q.St(rg, cl, fr, nx, fi, im, p2, lm, inp, ou, on)), k, rg, cl, fr, nx, fi, im, p1, p2, lm, inp, ou, on)
    case Cr.Cir.Expr.byte{+i}:
      eval.byte.pg(in_func, Cr.Cir.eval.in(in_func, i, Q.St(rg, cl, fr, nx, fi, im, p1, lm, inp, ou, on)),
        Cr.Cir.eval.in(in_func, i, Q.St(rg, cl, fr, nx, fi, im, p2, lm, inp, ou, on)), inp,
        eval.pg(in_func, i, rg, cl, fr, nx, fi, im, p1, p2, lm, inp, ou, on))
    case Cr.Cir.Expr.size{}:
      {==}

# Bump allocation invariant (via zero-tail Q.ZT, no zero-writes needed!)
# ----------------------------------------------------------------------

def zt.v32.off(+m: Wa.Wasm.Bytes, +A: U32, +o: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hz: {Q.ZGe(m, A) == True{} : Bool}, +ho: N.Le(4n+U32.to_nat(o), 16n), +hA16: N.Le(16n+U32.to_nat(A), W)) ->
  {Y.V32(m, U32.add(A, o)) == 0 : U32}:
  +Ao = U32.add(A, o)
  +On = U32.to_nat(o)
  +An = U32.to_nat(A)
  +hsum = N.le_trans(1n+Nat.add(On, An), 16n+An, W,
    N.le_rw_l(Nat.add(1n+On, An), 1n+Nat.add(On, An), 16n+An, {==},
      N.add_mono(1n+On, 16n, An, An, N.le_trans(1n+On, 4n+On, 16n, N.add_mono(1n, 4n, On, On, Unit{}, N.le_refl(On)), ho), N.le_refl(An))), hA16)
  +eo = F.add.nat(A, o, W, hW, hsum)
  +hAo = N.le_rw_r(An, Nat.add(On, An), U32.to_nat(Ao), Equal.sym(Nat, U32.to_nat(Ao), Nat.add(On, An), eo), N.le_add_l(On, An))
  +hW4 = N.le_rw_l(4n+Nat.add(On, An), 4n+U32.to_nat(Ao), W,
    Equal.cong(Nat, Nat, z => 4n+z, Nat.add(On, An), U32.to_nat(Ao), Equal.sym(Nat, U32.to_nat(Ao), Nat.add(On, An), eo)),
    N.le_trans(4n+Nat.add(On, An), 16n+An, W, N.add_mono(4n+On, 16n, An, An, ho, N.le_refl(An)), hA16))
  +e1 = F.add.nat(Ao, 1, W, hW, N.weaken(2n+U32.to_nat(Ao), W, N.weaken(3n+U32.to_nat(Ao), W, hW4)))
  +e2 = F.add.nat(Ao, 2, W, hW, N.weaken(3n+U32.to_nat(Ao), W, hW4))
  +e3 = F.add.nat(Ao, 3, W, hW, hW4)
  Q.ZGe.V32(m, A, Ao, hz,
    ge.of(Ao, A, hAo),
    ge.of(U32.add(Ao, 1), A, N.le_rw_r(An, 1n+U32.to_nat(Ao), U32.to_nat(U32.add(Ao, 1)), Equal.sym(Nat, U32.to_nat(U32.add(Ao, 1)), 1n+U32.to_nat(Ao), e1), N.le_trans(An, U32.to_nat(Ao), 1n+U32.to_nat(Ao), hAo, N.le_add_l(1n, U32.to_nat(Ao))))),
    ge.of(U32.add(Ao, 2), A, N.le_rw_r(An, 2n+U32.to_nat(Ao), U32.to_nat(U32.add(Ao, 2)), Equal.sym(Nat, U32.to_nat(U32.add(Ao, 2)), 2n+U32.to_nat(Ao), e2), N.le_trans(An, U32.to_nat(Ao), 2n+U32.to_nat(Ao), hAo, N.le_add_l(2n, U32.to_nat(Ao))))),
    ge.of(U32.add(Ao, 3), A, N.le_rw_r(An, 3n+U32.to_nat(Ao), U32.to_nat(U32.add(Ao, 3)), Equal.sym(Nat, U32.to_nat(U32.add(Ao, 3)), 3n+U32.to_nat(Ao), e3), N.le_trans(An, U32.to_nat(Ao), 3n+U32.to_nat(Ao), hAo, N.le_add_l(3n, U32.to_nat(Ao))))))

def zt.rcell(+m: Wa.Wasm.Bytes, +nx: U32, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hnx: N.Le(1n+U32.to_nat(nx), P), +hz: {Q.ZGe(m, Cr.Cir.at(nx)) == True{} : Bool}) -> {Q.RCell(m, nx) == Cr.Cir.Cell.zero() : Cr.Cir.Cell}:
  +NX = U32.to_nat(nx)
  +A = Cr.Cir.at(nx)
  +eA = F.at.nat(nx, P, W, hW, hP, hnx)
  +hA16 = N.le_rw_l(16n+N.D(4n, NX), 16n+U32.to_nat(A), W,
    Equal.cong(Nat, Nat, z => 16n+z, N.D(4n, NX), U32.to_nat(A), Equal.sym(Nat, U32.to_nat(A), N.D(4n, NX), eA)),
    F.cell.room(NX, P, W, hP, hnx))
  +f0 = zt.v32.off(m, A, 0, W, hW, hz, Unit{}, hA16)
  +f1 = zt.v32.off(m, A, 4, W, hW, hz, Unit{}, hA16)
  +f2 = zt.v32.off(m, A, 8, W, hW, hz, Unit{}, hA16)
  +f3 = zt.v32.off(m, A, 12, W, hW, hz, Unit{}, hA16)
  %Equal.sym(U32, Y.V32(m, Q.at.f(nx, 0n)), 0, f0) : {Cr.Cir.Cell{_, Y.V32(m, Q.at.f(nx, 1n)), Y.V32(m, Q.at.f(nx, 2n)), Y.V32(m, Q.at.f(nx, 3n))} == Cr.Cir.Cell.zero() : Cr.Cir.Cell}
  %Equal.sym(U32, Y.V32(m, Q.at.f(nx, 1n)), 0, f1) : {Cr.Cir.Cell{0, _, Y.V32(m, Q.at.f(nx, 2n)), Y.V32(m, Q.at.f(nx, 3n))} == Cr.Cir.Cell.zero() : Cr.Cir.Cell}
  %Equal.sym(U32, Y.V32(m, Q.at.f(nx, 2n)), 0, f2) : {Cr.Cir.Cell{0, 0, _, Y.V32(m, Q.at.f(nx, 3n))} == Cr.Cir.Cell.zero() : Cr.Cir.Cell}
  %Equal.sym(U32, Y.V32(m, Q.at.f(nx, 3n)), 0, f3) : {Cr.Cir.Cell{0, 0, 0, _} == Cr.Cir.Cell.zero() : Cr.Cir.Cell}
  {==}

def zt.bump.lt(b: Bool, +m2: Wa.Wasm.Bytes, +nx: U32, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hnx: N.Le(1n+U32.to_nat(nx), P), +enx1: {U32.to_nat(U32.inc(nx)) == 1n+U32.to_nat(nx) : Nat},
  +eb: {U32.is_lt(U32.inc(nx), 268435456) == b : Bool}, +hz: {Q.ZGe(m2, Cr.Cir.at(nx)) == True{} : Bool}) ->
  Q.ZT.lt(b, U32.inc(nx), m2):
  match b:
    case False{}:
      Unit{}
    case True{}:
      +NX = U32.to_nat(nx)
      +hnx1 = lt.sym.of(U32.inc(nx), 268435456, P, lit.P(P, W, hW, hP), eb)
      +ea0 = F.at.nat(nx, P, W, hW, hP, hnx)
      +ea1 = F.at.nat(U32.inc(nx), P, W, hW, hP, hnx1)
      +hle = N.le_rw_l(N.D(4n, NX), U32.to_nat(Cr.Cir.at(nx)), U32.to_nat(Cr.Cir.at(U32.inc(nx))), Equal.sym(Nat, U32.to_nat(Cr.Cir.at(nx)), N.D(4n, NX), ea0),
        N.le_rw_r(N.D(4n, NX), N.D(4n, U32.to_nat(U32.inc(nx))), U32.to_nat(Cr.Cir.at(U32.inc(nx))),
          Equal.sym(Nat, U32.to_nat(Cr.Cir.at(U32.inc(nx))), N.D(4n, U32.to_nat(U32.inc(nx))), ea1),
          M.D_mono(4n, NX, U32.to_nat(U32.inc(nx)), N.le_rw_r(NX, 1n+NX, U32.to_nat(U32.inc(nx)), Equal.sym(Nat, U32.to_nat(U32.inc(nx)), 1n+NX, enx1), N.le_add_l(1n, NX)))))
      Q.ZGe.mono(m2, Cr.Cir.at(nx), Cr.Cir.at(U32.inc(nx)), hz, Z.le.to(Cr.Cir.at(nx), Cr.Cir.at(U32.inc(nx)), hle))

def RC.snoc(q: Nat, +m: Wa.Wasm.Bytes, +c: U32) ->
  {Q.RC(1n+q, m, c) == List.append(&2, Cr.Cir.Cell, Q.RC(q, m, c), [Q.RCell(m, Z.incn(q, c))]) : List<&2, Cr.Cir.Cell>}:
  match q:
    case 0n:
      {==}
    case 1n+p:
      F.cons.cong(Cr.Cir.Cell, Q.RCell(m, c), Q.RCell(m, c), Q.RC(1n+p, m, U32.inc(c)),
        List.append(&2, Cr.Cir.Cell, Q.RC(p, m, U32.inc(c)), [Q.RCell(m, Z.incn(p, U32.inc(c)))]),
        {==}, RC.snoc(p, m, U32.inc(c)))

def GC.snoc(q: Nat, +cl: Cr.Cir.Cells, +c: U32) ->
  {Q.GC(1n+q, cl, c) == List.append(&2, Cr.Cir.Cell, Q.GC(q, cl, c), [Cr.Cir.Cells.get(cl, Z.incn(q, c))]) : List<&2, Cr.Cir.Cell>}:
  match q:
    case 0n:
      {==}
    case 1n+p:
      F.cons.cong(Cr.Cir.Cell, Cr.Cir.Cells.get(cl, c), Cr.Cir.Cells.get(cl, c), Q.GC(1n+p, cl, U32.inc(c)),
        List.append(&2, Cr.Cir.Cell, Q.GC(p, cl, U32.inc(c)), [Cr.Cir.Cells.get(cl, Z.incn(p, U32.inc(c)))]),
        {==}, GC.snoc(p, cl, U32.inc(c)))

def GC.set.out(q: Nat, +cl: Cr.Cir.Cells, +c: U32, +Cn: Nat, +ec: {U32.to_nat(c) == Cn : Nat},
  +i: U32, +v: Cr.Cir.Cell, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hcq: N.Le(Nat.add(q, Cn), P), +hli: N.Le(Nat.add(q, Cn), U32.to_nat(i))) ->
  {Q.GC(q, Cr.Cir.Cells.set(cl, i, v), c) == Q.GC(q, cl, c) : List<&2, Cr.Cir.Cell>}:
  match q:
    case 0n:
      {==}
    case 1n+(+p):
      +hci = N.le_rw_l(1n+Cn, 1n+U32.to_nat(c), U32.to_nat(i), Equal.cong(Nat, Nat, z => 1n+z, Cn, U32.to_nat(c), Equal.sym(Nat, U32.to_nat(c), Cn, ec)),
        N.le_trans(1n+Cn, 1n+Nat.add(p, Cn), U32.to_nat(i), N.le_add_l(p, Cn), hli))
      +ene = F.ne.nat(c, i, Inl{hci})
      +hli2 = N.le_rw_l(1n+Nat.add(p, Cn), Nat.add(p, 1n+Cn), U32.to_nat(i), Equal.sym(Nat, Nat.add(p, 1n+Cn), 1n+Nat.add(p, Cn), N.add_succ_r(p, Cn)), hli)
      F.cons.cong(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(cl, i, v), c), Cr.Cir.Cells.get(cl, c),
        Q.GC(p, Cr.Cir.Cells.set(cl, i, v), U32.inc(c)), Q.GC(p, cl, U32.inc(c)),
        F.cells.other(cl, i, c, v, ene),
        GC.set.out(p, cl, U32.inc(c), 1n+Cn, F.rc.inc(c, Cn, ec, p, P, W, hW, hP, hcq), i, v, P, W, hW, hP, F.rc.hcq(p, Cn, P, hcq), hli2))

def incn.nat(q: Nat, +c: U32, +Cn: Nat, +ec: {U32.to_nat(c) == Cn : Nat},
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +h: N.Le(1n+Nat.add(q, Cn), W)) -> {U32.to_nat(Z.incn(q, c)) == Nat.add(q, Cn) : Nat}:
  match q:
    case 0n:
      ec
    case 1n+(+p):
      +hc1 = N.le_trans(2n+Cn, 2n+Nat.add(p, Cn), W, N.le_add_l(p, Cn), h)
      +e1 = F.inc.eq(c, Cn, ec, W, hW, hc1)
      +h2 = N.le_rw_l(2n+Nat.add(p, Cn), 1n+Nat.add(p, 1n+Cn), W,
        Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(p, Cn), Nat.add(p, 1n+Cn), Equal.sym(Nat, Nat.add(p, 1n+Cn), 1n+Nat.add(p, Cn), N.add_succ_r(p, Cn))), h)
      Equal.trans(Nat, U32.to_nat(Z.incn(p, U32.inc(c))), Nat.add(p, 1n+Cn), 1n+Nat.add(p, Cn),
        incn.nat(p, U32.inc(c), 1n+Cn, e1, W, hW, h2), N.add_succ_r(p, Cn))

def incn.fi(+fi: U32, +nx: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, fle: N.Le(U32.to_nat(fi), U32.to_nat(nx))) ->
  {Z.incn(Nat.sub(U32.to_nat(nx), U32.to_nat(fi)), fi) == nx : U32}:
  +q = Nat.sub(U32.to_nat(nx), U32.to_nat(fi))
  +es = Z.sub.add(U32.to_nat(nx), U32.to_nat(fi), fle)
  +h = N.le_rw_l(1n+U32.to_nat(nx), 1n+Nat.add(q, U32.to_nat(fi)), W,
    Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(nx), Nat.add(q, U32.to_nat(fi)), Equal.sym(Nat, Nat.add(q, U32.to_nat(fi)), U32.to_nat(nx), es)),
    Z.u32.w(nx, W, hW))
  +en = Equal.trans(Nat, U32.to_nat(Z.incn(q, fi)), Nat.add(q, U32.to_nat(fi)), U32.to_nat(nx), incn.nat(q, fi, U32.to_nat(fi), {==}, W, hW, h), es)
  Equal.trans(U32, Z.incn(q, fi), U32.from_nat(U32.to_nat(Z.incn(q, fi))), nx,
    Equal.sym(U32, U32.from_nat(U32.to_nat(Z.incn(q, fi))), Z.incn(q, fi), Z.from.to(Z.incn(q, fi))),
    Equal.trans(U32, U32.from_nat(U32.to_nat(Z.incn(q, fi))), U32.from_nat(U32.to_nat(nx)), nx,
      Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(Z.incn(q, fi)), U32.to_nat(nx), en), Z.from.to(nx)))

# Bump allocation invariant: on == 0, nx < P, 16*(1+nx) <= PB(p2), mem[12] := nx + 1
def inv.bump(+P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +p2: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hon: {U32.to_nat(on) == 0n : Nat}, +hnx: N.Le(1n+U32.to_nat(nx), P),
  +hroom: N.Le(N.D(4n, 1n+U32.to_nat(nx)), Q.PB(p2)),
  +hp: N.Le(U32.to_nat(pg), U32.to_nat(p2)), +hpl: N.Le(U32.to_nat(p2), U32.to_nat(lm))) ->
  Q.Inv(P, G, a, n, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), fr, U32.inc(nx), fi, im, p2, lm, inp, ou, on, Wa.Wasm.write32(m, 12, U32.inc(nx))):
  +hI1 = inv.pg(P, G, a, n, cl, fr, nx, fi, im, pg, p2, lm, inp, ou, on, m, hI, hp, hpl)
  +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1)
  +K = U32.to_nat(im)
  +NX = U32.to_nat(nx)
  +FI = U32.to_nat(fi)
  +L = List.length(&2, Word(8n), inp)
  +fle = Q.inv.fle(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1)
  +nx1 = U32.inc(nx)
  +enx1 = F.inc.nat(nx, W, hW, N.le_trans(2n+NX, 16n+N.D(4n, NX), W,
    N.add_mono(2n, 16n, NX, N.D(4n, NX), Unit{}, F.le.d4(NX)), F.cell.room(NX, P, W, hP, hnx)))
  +m2 = Wa.Wasm.write32(m, 12, nx1)
  +cl2 = Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero())
  +h12 = F.w16(W, hW)
  +hcb = N.le_rw_l(1n+K, Nat.add(K, 1n), P, Equal.sym(Nat, Nat.add(K, 1n), 1n+K, I.add.one(K)), N.weaken(1n+K, P, Q.b.k(P, G, a, nx, fi, im, p2, lm, inp, on, hB)))
  +hknx = N.le_trans(1n+K, FI, NX,
    Z.dle(4n, 1n+K, FI, N.le_rw_l(U32.to_nat(a), N.D(4n, 1n+K), N.D(4n, FI), Q.b.a(P, G, a, nx, fi, im, p2, lm, inp, on, hB),
      N.le_trans(U32.to_nat(a), Nat.add(U32.to_nat(a), L), N.D(4n, FI), N.le_add_r(U32.to_nat(a), L), Q.b.efi(P, G, a, nx, fi, im, p2, lm, inp, on, hB)))), fle)
  +book = Equal.trans(List<&2, Cr.Cir.Cell>, Q.RC(K, m2, 1), Q.RC(K, m, 1), Q.GC(K, cl2, 1),
    F.RC.w32(K, m, 12, nx1, 1, 1n, {==}, P, W, hW, hP, h12, hcb, Inr{Unit{}}),
    Equal.trans(List<&2, Cr.Cir.Cell>, Q.RC(K, m, 1), Q.GC(K, cl, 1), Q.GC(K, cl2, 1),
      Q.inv.book(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1),
      Equal.sym(List<&2, Cr.Cir.Cell>, Q.GC(K, cl2, 1), Q.GC(K, cl, 1),
        GC.set.out(K, cl, 1, 1n, {==}, nx, Cr.Cir.Cell.zero(), P, W, hW, hP, hcb,
          N.le_rw_l(1n+K, Nat.add(K, 1n), NX, Equal.sym(Nat, Nat.add(K, 1n), 1n+K, I.add.one(K)), hknx)))))
  +inp2 = Equal.trans(List<&2, Word(8n)>, Q.RB(L, m2, a), Q.RB(L, m, a), inp,
    F.RB.w32(L, m, 12, nx1, a, U32.to_nat(a), {==}, W, hW, h12, F.b.inw(P, G, a, nx, fi, im, p2, lm, inp, on, W, hP, hB),
      Inr{F.b.a16(P, G, a, nx, fi, im, p2, lm, inp, on, hB)}),
    Q.inv.inp(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1))
  # Zero tail gives Q.RCell(m, nx) == Cir.Cell.zero()
  +elt = lt.sym.to(nx, 268435456, P, lit.P(P, W, hW, hP), hnx)
  +hzt0 = {(%hon : Q.ZT(_, nx, m); Q.inv.zt(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1)) : Q.ZT.lt(U32.is_lt(nx, 268435456), nx, m)}
  +hz = {(%elt : Q.ZT.lt(_, nx, m); hzt0) : {Q.ZGe(m, Cr.Cir.at(nx)) == True{} : Bool}}
  +erc_nx = Equal.trans(Cr.Cir.Cell, Q.RCell(m2, nx), Q.RCell(m, nx), Cr.Cir.Cell.zero(),
    F.rcell.w32(m, 12, nx1, nx, P, W, hW, hP, hnx, h12, Inr{F.inv.x16(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1)}),
    zt.rcell(m, nx, P, W, hW, hP, hnx, hz))
  +q = Nat.sub(NX, FI)
  +hcm = N.le_rw_l(NX, Nat.add(q, FI), P, Equal.sym(Nat, Nat.add(q, FI), NX, Z.sub.add(NX, FI, fle)), Q.b.nx(P, G, a, nx, fi, im, p2, lm, inp, on, hB))
  +mach_old = Equal.trans(List<&2, Cr.Cir.Cell>, Q.RC(q, m2, fi), Q.RC(q, m, fi), Q.GC(q, cl2, fi),
    F.RC.w32(q, m, 12, nx1, fi, FI, {==}, P, W, hW, hP, h12, hcm, Inr{F.inv.fi16(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1)}),
    Equal.trans(List<&2, Cr.Cir.Cell>, Q.RC(q, m, fi), Q.GC(q, cl, fi), Q.GC(q, cl2, fi),
      Q.inv.mach(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1),
      Equal.sym(List<&2, Cr.Cir.Cell>, Q.GC(q, cl2, fi), Q.GC(q, cl, fi),
        GC.set.out(q, cl, fi, FI, {==}, nx, Cr.Cir.Cell.zero(), P, W, hW, hP, hcm,
          N.le_rw_l(NX, Nat.add(q, FI), NX, Equal.sym(Nat, Nat.add(q, FI), NX, Z.sub.add(NX, FI, fle)), N.le_refl(NX))))))
  +eif = incn.fi(fi, nx, W, hW, fle)
  +etip = Equal.trans(Cr.Cir.Cell, Q.RCell(m2, Z.incn(q, fi)), Q.RCell(m2, nx), Cr.Cir.Cells.get(cl2, Z.incn(q, fi)),
    Equal.cong(U32, Cr.Cir.Cell, z => Q.RCell(m2, z), Z.incn(q, fi), nx, eif),
    Equal.trans(Cr.Cir.Cell, Q.RCell(m2, nx), Cr.Cir.Cell.zero(), Cr.Cir.Cells.get(cl2, Z.incn(q, fi)), erc_nx,
      Equal.trans(Cr.Cir.Cell, Cr.Cir.Cell.zero(), Cr.Cir.Cells.get(cl2, nx), Cr.Cir.Cells.get(cl2, Z.incn(q, fi)),
        Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(cl2, nx), Cr.Cir.Cell.zero(), F.cells.same(cl, nx, Cr.Cir.Cell.zero())),
        Equal.cong(U32, Cr.Cir.Cell, z => Cr.Cir.Cells.get(cl2, z), nx, Z.incn(q, fi), Equal.sym(U32, Z.incn(q, fi), nx, eif)))))
  +mach1 = Equal.trans(List<&2, Cr.Cir.Cell>, Q.RC(1n+q, m2, fi),
    List.append(&2, Cr.Cir.Cell, Q.RC(q, m2, fi), [Q.RCell(m2, Z.incn(q, fi))]),
    Q.GC(1n+q, cl2, fi),
    RC.snoc(q, m2, fi),
    Equal.trans(List<&2, Cr.Cir.Cell>,
      List.append(&2, Cr.Cir.Cell, Q.RC(q, m2, fi), [Q.RCell(m2, Z.incn(q, fi))]),
      List.append(&2, Cr.Cir.Cell, Q.GC(q, cl2, fi), [Cr.Cir.Cells.get(cl2, Z.incn(q, fi))]),
      Q.GC(1n+q, cl2, fi),
      Equal.trans(List<&2, Cr.Cir.Cell>,
        List.append(&2, Cr.Cir.Cell, Q.RC(q, m2, fi), [Q.RCell(m2, Z.incn(q, fi))]),
        List.append(&2, Cr.Cir.Cell, Q.GC(q, cl2, fi), [Q.RCell(m2, Z.incn(q, fi))]),
        List.append(&2, Cr.Cir.Cell, Q.GC(q, cl2, fi), [Cr.Cir.Cells.get(cl2, Z.incn(q, fi))]),
        Equal.cong(List<&2, Cr.Cir.Cell>, List<&2, Cr.Cir.Cell>, z => List.append(&2, Cr.Cir.Cell, z, [Q.RCell(m2, Z.incn(q, fi))]), Q.RC(q, m2, fi), Q.GC(q, cl2, fi), mach_old),
        Equal.cong(Cr.Cir.Cell, List<&2, Cr.Cir.Cell>, z => List.append(&2, Cr.Cir.Cell, Q.GC(q, cl2, fi), [z]), Q.RCell(m2, Z.incn(q, fi)), Cr.Cir.Cells.get(cl2, Z.incn(q, fi)), etip)),
      Equal.sym(List<&2, Cr.Cir.Cell>, Q.GC(1n+q, cl2, fi), List.append(&2, Cr.Cir.Cell, Q.GC(q, cl2, fi), [Cr.Cir.Cells.get(cl2, Z.incn(q, fi))]), GC.snoc(q, cl2, fi))))
  +esub = Equal.trans(Nat, Nat.sub(U32.to_nat(nx1), FI), Nat.sub(1n+NX, FI), 1n+q,
    Equal.cong(Nat, Nat, z => Nat.sub(z, FI), U32.to_nat(nx1), 1n+NX, enx1), sub.succ.l(NX, FI, fle))
  +mach2 = {(%Equal.sym(Nat, Nat.sub(U32.to_nat(nx1), FI), 1n+q, esub) : {Q.RC(_, m2, fi) == Q.GC(_, cl2, fi) : List<&2, Cr.Cir.Cell>}; mach1) :
    {Q.RC(Nat.sub(U32.to_nat(nx1), FI), m2, fi) == Q.GC(Nat.sub(U32.to_nat(nx1), FI), cl2, fi) : List<&2, Cr.Cir.Cell>}}
  +fle2 = N.le_rw_r(FI, 1n+NX, U32.to_nat(nx1), Equal.sym(Nat, U32.to_nat(nx1), 1n+NX, enx1), N.le_succ(FI, NX, fle))
  +out2 = {(%Equal.sym(Nat, U32.to_nat(on), 0n, hon) : {Q.RB(_, m2, Cr.Cir.at(nx1)) == List.reverse(&2, Word(8n), ou) : List<&2, Word(8n)>};
      (%hon : {Q.RB(_, m, Cr.Cir.at(nx)) == List.reverse(&2, Word(8n), ou) : List<&2, Word(8n)>};
        Q.inv.out(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1))) :
    {Q.RB(U32.to_nat(on), m2, Cr.Cir.at(nx1)) == List.reverse(&2, Word(8n), ou) : List<&2, Word(8n)>}}
  +efr2 = Equal.trans(U32, Y.V32(m2, 8), Y.V32(m, 8), fr, Y.V32.out32(m, 12, nx1, 8, F.d812()),
    Q.inv.free(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1))
  +enx2 = Y.V32.same(m, 12, nx1)
  +h16_nx = F.inv.x16(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1)
  +hzt_m2 = F.zt.w32(0n, m, 12, nx1, nx, P, W, hW, hP, h16_nx, hzt0)
  +hz_m2 = {(%elt : Q.ZT.lt(_, nx, m2); hzt_m2) : {Q.ZGe(m2, Cr.Cir.at(nx)) == True{} : Bool}}
  +zt2 = {(%Equal.sym(Nat, U32.to_nat(on), 0n, hon) : Q.ZT(_, nx1, m2);
      zt.bump.lt(U32.is_lt(nx1, 268435456), m2, nx, P, W, hW, hP, hnx, enx1, {==}, hz_m2)) : Q.ZT(U32.to_nat(on), nx1, m2)}
  +hcf2 = {(%Equal.sym(Nat, Nat.sub(U32.to_nat(nx1), FI), 1n+q, esub) : Q.CF(_, U32.to_nat(nx1), Q.PB(p2));
      N.le_rw_l(N.D(4n, 1n+NX), N.D(4n, U32.to_nat(nx1)), Q.PB(p2),
        Equal.cong(Nat, Nat, z => N.D(4n, z), 1n+NX, U32.to_nat(nx1), Equal.sym(Nat, U32.to_nat(nx1), 1n+NX, enx1)), hroom)) :
    Q.CF(Nat.sub(U32.to_nat(nx1), FI), U32.to_nat(nx1), Q.PB(p2))}
  +hof2 = {(%Equal.sym(Nat, U32.to_nat(on), 0n, hon) : Q.OF(_, U32.to_nat(nx1), Q.PB(p2)); Unit{}) : Q.OF(U32.to_nat(on), U32.to_nat(nx1), Q.PB(p2))}
  +hnx2 = N.le_rw_l(1n+NX, U32.to_nat(nx1), P, Equal.sym(Nat, U32.to_nat(nx1), 1n+NX, enx1), hnx)
  +hB2 : Q.Bounds(P, G, a, nx1, fi, im, p2, lm, inp, on) =
    (((Q.b.a(P, G, a, nx, fi, im, p2, lm, inp, on, hB), Q.b.k(P, G, a, nx, fi, im, p2, lm, inp, on, hB)),
      (Q.b.e16(P, G, a, nx, fi, im, p2, lm, inp, on, hB), Q.b.epb(P, G, a, nx, fi, im, p2, lm, inp, on, hB))),
     ((Q.b.efi(P, G, a, nx, fi, im, p2, lm, inp, on, hB), hnx2),
      ((hcf2, hof2), (Q.b.lm(P, G, a, nx, fi, im, p2, lm, inp, on, hB), hpl))))
  (((Q.inv.ea(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1), Q.q.size(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1)), (book, inp2)),
   ((fle2, mach2), ((out2, (efr2, enx2)), (zt2, hB2))))

def or.true.r(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# After bump, nx is a valid cell in [fi, inc(nx))
def bump.is_cell(+nx: U32, +fi: U32, +im: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +P: Nat, +hP: {N.D(4n, P) == W : Nat},
  +fle: N.Le(U32.to_nat(fi), U32.to_nat(nx)), +hnx: N.Le(1n+U32.to_nat(nx), P)) ->
  {Cr.Cir.is_cell(nx, im, fi, U32.inc(nx)) == True{} : Bool}:
  +NX = U32.to_nat(nx)
  +enx1 = F.inc.nat(nx, W, hW, N.le_trans(2n+NX, 16n+N.D(4n, NX), W,
    N.add_mono(2n, 16n, NX, N.D(4n, NX), Unit{}, F.le.d4(NX)), F.cell.room(NX, P, W, hP, hnx)))
  +c1 = Z.le.to(fi, nx, fle)
  +c2 = Z.lt.to(nx, U32.inc(nx), N.le_rw_r(1n+NX, 1n+NX, U32.to_nat(U32.inc(nx)), Equal.sym(Nat, U32.to_nat(U32.inc(nx)), 1n+NX, enx1), N.le_refl(1n+NX)))
  +band = {(%Equal.sym(Bool, U32.is_le(fi, nx), True{}, c1) : {Bool.and(_, U32.is_lt(nx, U32.inc(nx))) == True{} : Bool};
      %Equal.sym(Bool, U32.is_lt(nx, U32.inc(nx)), True{}, c2) : {Bool.and(True{}, _) == True{} : Bool}; {==}) :
    {Bool.and(U32.is_le(fi, nx), U32.is_lt(nx, U32.inc(nx))) == True{} : Bool}}
  %Equal.sym(Bool, Bool.and(U32.is_le(fi, nx), U32.is_lt(nx, U32.inc(nx))), True{}, band) :
    {Bool.or(Bool.and(Bool.not(U32.is_zero(nx)), U32.is_le(nx, im)), _) == True{} : Bool}
  or.true.r(Bool.and(Bool.not(U32.is_zero(nx)), U32.is_le(nx, im)))

# Bump + 4-field write (for make on bump path)
def inv.make.bump(+P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +p2: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +v0: U32, +v1: U32, +v2: U32, +v3: U32,
  +hon: {U32.to_nat(on) == 0n : Nat}, +hnx: N.Le(1n+U32.to_nat(nx), P),
  +hroom: N.Le(N.D(4n, 1n+U32.to_nat(nx)), Q.PB(p2)),
  +hp: N.Le(U32.to_nat(pg), U32.to_nat(p2)), +hpl: N.Le(U32.to_nat(p2), U32.to_nat(lm))) ->
  Q.Inv(P, G, a, n, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell{v0, v1, v2, v3}), fr, U32.inc(nx), fi, im, p2, lm, inp, ou, on,
    Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(m, 12, U32.inc(nx)), Q.at.f(nx, 0n), v0), Q.at.f(nx, 1n), v1), Q.at.f(nx, 2n), v2), Q.at.f(nx, 3n), v3)):
  +m0 = Wa.Wasm.write32(m, 12, U32.inc(nx))
  +h1 = inv.bump(P, G, a, n, cl, fr, nx, fi, im, pg, p2, lm, inp, ou, on, m, hI, W, hW, hP, hG, hon, hnx, hroom, hp, hpl)
  +hc = bump.is_cell(nx, fi, im, W, hW, P, hP, Q.inv.fle(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI), hnx)
  +h2 = F.inv.set4(P, G, a, n, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), fr, U32.inc(nx), fi, im, p2, lm, inp, ou, on, m0, h1, W, hW, hP, hG, nx, v0, v1, v2, v3, hc)
  %F.cells.over(cl, nx, Cr.Cir.Cell.zero(), Cr.Cir.Cell{v0, v1, v2, v3}) :
    Q.Inv(P, G, a, n, _, fr, U32.inc(nx), fi, im, p2, lm, inp, ou, on,
      Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(m0, Q.at.f(nx, 0n), v0), Q.at.f(nx, 1n), v1), Q.at.f(nx, 2n), v2), Q.at.f(nx, 3n), v3))
  h2

# Emit invariant
# --------------

def inv.emit(+P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +p2: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +x: U32, +hp: N.Le(U32.to_nat(pg), U32.to_nat(p2)), +hpl: N.Le(U32.to_nat(p2), U32.to_nat(lm)),
  +hroom: N.Le(1n+U32.to_nat(eb(nx, on)), Q.PB(p2)),
  +hnx: N.Le(1n+U32.to_nat(nx), P), +hge: {U32.is_ge(eb(nx, on), on) == True{} : Bool}) ->
  Q.Inv(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, Con{Sd.Byte.from_u32(x), ou}, U32.inc(on), Wa.Wasm.write8(m, eb(nx, on), Sd.Byte.from_u32(x))):
  +hI1 = inv.pg(P, G, a, n, cl, fr, nx, fi, im, pg, p2, lm, inp, ou, on, m, hI, hp, hpl)
  +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1)
  +K = U32.to_nat(im)
  +NX = U32.to_nat(nx)
  +FI = U32.to_nat(fi)
  +ON = U32.to_nat(on)
  +L = List.length(&2, Word(8n), inp)
  +b = eb(nx, on)
  +y = Sd.Byte.from_u32(x)
  +m2 = Wa.Wasm.write8(m, b, y)
  +fle = Q.inv.fle(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1)
  +ex = F.at.nat(nx, P, W, hW, hP, hnx)
  +eb1 = Equal.trans(Nat, U32.to_nat(b), Nat.add(U32.to_nat(Cr.Cir.at(nx)), ON), Nat.add(N.D(4n, NX), ON),
    Z.ge.add_ex(Cr.Cir.at(nx), on, W, hW, hge),
    Equal.cong(Nat, Nat, z => Nat.add(z, ON), U32.to_nat(Cr.Cir.at(nx)), N.D(4n, NX), ex))
  +hb1 = N.le_trans(1n+U32.to_nat(b), Q.PB(p2), W, hroom, pb2.le(p2, lm, G, W, hG, hpl, Q.b.lm(P, G, a, nx, fi, im, p2, lm, inp, on, hB)))
  +h16nx = F.inv.x16(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1)
  +h16b = N.le_rw_r(16n, Nat.add(N.D(4n, NX), ON), U32.to_nat(b), Equal.sym(Nat, U32.to_nat(b), Nat.add(N.D(4n, NX), ON), eb1),
    N.le_trans(16n, N.D(4n, NX), Nat.add(N.D(4n, NX), ON), h16nx, N.le_add_r(N.D(4n, NX), ON)))
  +hcb = N.le_rw_l(1n+K, Nat.add(K, 1n), P, Equal.sym(Nat, Nat.add(K, 1n), 1n+K, I.add.one(K)), N.weaken(1n+K, P, Q.b.k(P, G, a, nx, fi, im, p2, lm, inp, on, hB)))
  +hcm = N.le_rw_l(NX, Nat.add(Nat.sub(NX, FI), FI), P, Equal.sym(Nat, Nat.add(Nat.sub(NX, FI), FI), NX, Z.sub.add(NX, FI, fle)),
    Q.b.nx(P, G, a, nx, fi, im, p2, lm, inp, on, hB))
  +hnxb = N.le_rw_r(N.D(4n, NX), Nat.add(N.D(4n, NX), ON), U32.to_nat(b), Equal.sym(Nat, U32.to_nat(b), Nat.add(N.D(4n, NX), ON), eb1), N.le_add_r(N.D(4n, NX), ON))
  +hk_b = N.le_trans(N.D(4n, Nat.add(K, 1n)), N.D(4n, NX), U32.to_nat(b),
    N.le_rw_l(N.D(4n, 1n+K), N.D(4n, Nat.add(K, 1n)), N.D(4n, NX),
      Equal.cong(Nat, Nat, z => N.D(4n, z), 1n+K, Nat.add(K, 1n), Equal.sym(Nat, Nat.add(K, 1n), 1n+K, I.add.one(K))),
      N.le_rw_l(U32.to_nat(a), N.D(4n, 1n+K), N.D(4n, NX), Q.b.a(P, G, a, nx, fi, im, p2, lm, inp, on, hB),
        N.le_trans(U32.to_nat(a), Nat.add(U32.to_nat(a), L), N.D(4n, NX), N.le_add_r(U32.to_nat(a), L),
          N.le_trans(Nat.add(U32.to_nat(a), L), N.D(4n, FI), N.D(4n, NX), Q.b.efi(P, G, a, nx, fi, im, p2, lm, inp, on, hB), M.D_mono(4n, FI, NX, fle))))), hnxb)
  +hm_b = N.le_rw_l(N.D(4n, NX), N.D(4n, Nat.add(Nat.sub(NX, FI), FI)), U32.to_nat(b),
    Equal.cong(Nat, Nat, z => N.D(4n, z), NX, Nat.add(Nat.sub(NX, FI), FI), Equal.sym(Nat, Nat.add(Nat.sub(NX, FI), FI), NX, Z.sub.add(NX, FI, fle))), hnxb)
  +hin_b = N.le_trans(Nat.add(L, U32.to_nat(a)), N.D(4n, NX), U32.to_nat(b),
    N.le_trans(Nat.add(L, U32.to_nat(a)), N.D(4n, FI), N.D(4n, NX),
      N.le_rw_l(Nat.add(U32.to_nat(a), L), Nat.add(L, U32.to_nat(a)), N.D(4n, FI), Z.add.comm(U32.to_nat(a), L), Q.b.efi(P, G, a, nx, fi, im, p2, lm, inp, on, hB)),
      M.D_mono(4n, FI, NX, fle)), hnxb)
  +book = Equal.trans(List<&2, Cr.Cir.Cell>, Q.RC(K, m2, 1), Q.RC(K, m, 1), Q.GC(K, cl, 1),
    F.RC.w8(K, m, b, y, 1, 1n, {==}, P, W, hW, hP, hcb, Inl{hk_b}), Q.inv.book(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1))
  +inp2 = Equal.trans(List<&2, Word(8n)>, Q.RB(L, m2, a), Q.RB(L, m, a), inp,
    F.RB.w8(L, m, b, y, a, U32.to_nat(a), {==}, W, hW, F.b.inw(P, G, a, nx, fi, im, p2, lm, inp, on, W, hP, hB), Inl{hin_b}),
    Q.inv.inp(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1))
  +mach = Equal.trans(List<&2, Cr.Cir.Cell>, Q.RC(Nat.sub(NX, FI), m2, fi), Q.RC(Nat.sub(NX, FI), m, fi), Q.GC(Nat.sub(NX, FI), cl, fi),
    F.RC.w8(Nat.sub(NX, FI), m, b, y, fi, FI, {==}, P, W, hW, hP, hcm, Inl{hm_b}), Q.inv.mach(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1))
  # on + 1 <= W (since 16 + on <= 16*nx + on = b < W)
  +hon2 = N.le_trans(2n+ON, 1n+U32.to_nat(b), W,
    N.le_rw_r(2n+ON, 1n+Nat.add(N.D(4n, NX), ON), 1n+U32.to_nat(b),
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(N.D(4n, NX), ON), U32.to_nat(b), Equal.sym(Nat, U32.to_nat(b), Nat.add(N.D(4n, NX), ON), eb1)),
      N.add_mono(1n, N.D(4n, NX), ON, ON, N.le_trans(1n, 16n, N.D(4n, NX), Unit{}, h16nx), N.le_refl(ON))), hb1)
  +eon1 = F.inc.nat(on, W, hW, hon2)
  +hxon = N.le_rw_l(Nat.add(N.D(4n, NX), ON), Nat.add(ON, N.D(4n, NX)), W, Z.add.comm(N.D(4n, NX), ON),
    N.weaken(Nat.add(N.D(4n, NX), ON), W, N.le_rw_l(1n+U32.to_nat(b), 1n+Nat.add(N.D(4n, NX), ON), W, Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(b), Nat.add(N.D(4n, NX), ON), eb1), hb1)))
  +hobs = N.le_rw_r(Nat.add(ON, N.D(4n, NX)), Nat.add(N.D(4n, NX), ON), U32.to_nat(b), Equal.sym(Nat, U32.to_nat(b), Nat.add(N.D(4n, NX), ON), eb1),
    N.le_rw_l(Nat.add(N.D(4n, NX), ON), Nat.add(ON, N.D(4n, NX)), Nat.add(N.D(4n, NX), ON), Z.add.comm(N.D(4n, NX), ON), N.le_refl(Nat.add(N.D(4n, NX), ON))))
  +out_pre = Equal.trans(List<&2, Word(8n)>, Q.RB(ON, m2, Cr.Cir.at(nx)), Q.RB(ON, m, Cr.Cir.at(nx)), List.reverse(&2, Word(8n), ou),
    F.RB.w8(ON, m, b, y, Cr.Cir.at(nx), N.D(4n, NX), ex, W, hW, hxon, Inl{hobs}),
    Q.inv.out(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1))
  +einc = Equal.trans(U32, Z.incn(ON, Cr.Cir.at(nx)), U32.add(U32.from_nat(ON), Cr.Cir.at(nx)), b,
    Z.incn.add(ON, Cr.Cir.at(nx)),
    Equal.trans(U32, U32.add(U32.from_nat(ON), Cr.Cir.at(nx)), U32.add(on, Cr.Cir.at(nx)), b,
      Equal.cong(U32, U32, z => U32.add(z, Cr.Cir.at(nx)), U32.from_nat(ON), on, Z.from.to(on)),
      U32.add_comm(on, Cr.Cir.at(nx))))
  +elast = Equal.trans(Word(8n), Y.R8(m2, Z.incn(ON, Cr.Cir.at(nx))), Y.R8(m2, b), y,
    Equal.cong(U32, Word(8n), z => Y.R8(m2, z), Z.incn(ON, Cr.Cir.at(nx)), b, einc), Y.R8.same(m, b, y))
  +out1 = Equal.trans(List<&2, Word(8n)>, Q.RB(1n+ON, m2, Cr.Cir.at(nx)),
    List.append(&2, Word(8n), Q.RB(ON, m2, Cr.Cir.at(nx)), [Y.R8(m2, Z.incn(ON, Cr.Cir.at(nx)))]),
    List.reverse(&2, Word(8n), Con{y, ou}),
    RB.snoc(ON, m2, Cr.Cir.at(nx)),
    Equal.trans(List<&2, Word(8n)>,
      List.append(&2, Word(8n), Q.RB(ON, m2, Cr.Cir.at(nx)), [Y.R8(m2, Z.incn(ON, Cr.Cir.at(nx)))]),
      List.append(&2, Word(8n), List.reverse(&2, Word(8n), ou), [y]),
      List.reverse(&2, Word(8n), Con{y, ou}),
      Equal.trans(List<&2, Word(8n)>,
        List.append(&2, Word(8n), Q.RB(ON, m2, Cr.Cir.at(nx)), [Y.R8(m2, Z.incn(ON, Cr.Cir.at(nx)))]),
        List.append(&2, Word(8n), List.reverse(&2, Word(8n), ou), [Y.R8(m2, Z.incn(ON, Cr.Cir.at(nx)))]),
        List.append(&2, Word(8n), List.reverse(&2, Word(8n), ou), [y]),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => List.append(&2, Word(8n), z, [Y.R8(m2, Z.incn(ON, Cr.Cir.at(nx)))]), Q.RB(ON, m2, Cr.Cir.at(nx)), List.reverse(&2, Word(8n), ou), out_pre),
        Equal.cong(Word(8n), List<&2, Word(8n)>, z => List.append(&2, Word(8n), List.reverse(&2, Word(8n), ou), [z]), Y.R8(m2, Z.incn(ON, Cr.Cir.at(nx))), y, elast)),
      Equal.sym(List<&2, Word(8n)>, List.reverse(&2, Word(8n), Con{y, ou}), List.append(&2, Word(8n), List.reverse(&2, Word(8n), ou), [y]), rev.cons(y, ou))))
  +out2 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(on)), 1n+ON, eon1) : {Q.RB(_, m2, Cr.Cir.at(nx)) == List.reverse(&2, Word(8n), Con{y, ou}) : List<&2, Word(8n)>}; out1) :
    {Q.RB(U32.to_nat(U32.inc(on)), m2, Cr.Cir.at(nx)) == List.reverse(&2, Word(8n), Con{y, ou}) : List<&2, Word(8n)>}}
  +efr2 = Equal.trans(U32, Y.V32(m2, 8), Y.V32(m, 8), fr, F.mem8.w8(m, b, y, W, hW, h16b), Q.inv.free(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1))
  +enx2 = Equal.trans(U32, Y.V32(m2, 12), Y.V32(m, 12), nx, F.mem12.w8(m, b, y, W, hW, h16b), Q.inv.next(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1))
  +zt2 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(on)), 1n+ON, eon1) : Q.ZT(_, nx, m2); Unit{}) : Q.ZT(U32.to_nat(U32.inc(on)), nx, m2)}
  +hof1 = N.le_rw_l(1n+U32.to_nat(b), Nat.add(N.D(4n, NX), 1n+ON), Q.PB(p2),
    Equal.trans(Nat, 1n+U32.to_nat(b), 1n+Nat.add(N.D(4n, NX), ON), Nat.add(N.D(4n, NX), 1n+ON),
      Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(b), Nat.add(N.D(4n, NX), ON), eb1),
      Equal.sym(Nat, Nat.add(N.D(4n, NX), 1n+ON), 1n+Nat.add(N.D(4n, NX), ON), N.add_succ_r(N.D(4n, NX), ON))), hroom)
  +hof2 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(on)), 1n+ON, eon1) : Q.OF(_, NX, Q.PB(p2)); hof1) : Q.OF(U32.to_nat(U32.inc(on)), NX, Q.PB(p2))}
  +hB2 : Q.Bounds(P, G, a, nx, fi, im, p2, lm, inp, U32.inc(on)) =
    (((Q.b.a(P, G, a, nx, fi, im, p2, lm, inp, on, hB), Q.b.k(P, G, a, nx, fi, im, p2, lm, inp, on, hB)),
      (Q.b.e16(P, G, a, nx, fi, im, p2, lm, inp, on, hB), Q.b.epb(P, G, a, nx, fi, im, p2, lm, inp, on, hB))),
     ((Q.b.efi(P, G, a, nx, fi, im, p2, lm, inp, on, hB), Q.b.nx(P, G, a, nx, fi, im, p2, lm, inp, on, hB)),
      ((Q.b.cf(P, G, a, nx, fi, im, p2, lm, inp, on, hB), hof2), (Q.b.lm(P, G, a, nx, fi, im, p2, lm, inp, on, hB), hpl))))
  (((Q.inv.ea(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1), Q.q.size(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1)), (book, inp2)),
   ((fle, mach), ((out2, (efr2, enx2)), (zt2, hB2))))

# Builtin functions and basic step helpers
# ----------------------------------------

def Builtins(ts: List<&2, Wa.Wasm.Type>, fns: List<&2, Wa.Wasm.Func>) -> Data:
  S.P2({Wa.Wasm.type.at(ts, 2) == Some{Wa.Wasm.Type{0n, 1n}} : Maybe<&2, Wa.Wasm.Type>},
  S.P2({Wa.Wasm.type.at(ts, 3) == Some{Wa.Wasm.Type{4n, 1n}} : Maybe<&2, Wa.Wasm.Type>},
  S.P2({Wa.Wasm.type.at(ts, 4) == Some{Wa.Wasm.Type{1n, 0n}} : Maybe<&2, Wa.Wasm.Type>},
  S.P2({Wa.Wasm.func.at(fns, 2) == Some{Cr.Cir.fn.alloc()} : Maybe<&2, Wa.Wasm.Func>},
  S.P2({Wa.Wasm.func.at(fns, 3) == Some{Cr.Cir.fn.make()} : Maybe<&2, Wa.Wasm.Func>},
       {Wa.Wasm.func.at(fns, 4) == Some{Cr.Cir.fn.release()} : Maybe<&2, Wa.Wasm.Func>})))))

def bi.t2(-ts: List<&2, Wa.Wasm.Type>, -fns: List<&2, Wa.Wasm.Func>, h: Builtins(ts, fns)) -> {Wa.Wasm.type.at(ts, 2) == Some{Wa.Wasm.Type{0n, 1n}} : Maybe<&2, Wa.Wasm.Type>}:
  (x, _) = h
  x

def bi.t3(-ts: List<&2, Wa.Wasm.Type>, -fns: List<&2, Wa.Wasm.Func>, h: Builtins(ts, fns)) -> {Wa.Wasm.type.at(ts, 3) == Some{Wa.Wasm.Type{4n, 1n}} : Maybe<&2, Wa.Wasm.Type>}:
  (_, (x, _)) = h
  x

def bi.t4(-ts: List<&2, Wa.Wasm.Type>, -fns: List<&2, Wa.Wasm.Func>, h: Builtins(ts, fns)) -> {Wa.Wasm.type.at(ts, 4) == Some{Wa.Wasm.Type{1n, 0n}} : Maybe<&2, Wa.Wasm.Type>}:
  (_, (_, (x, _))) = h
  x

def bi.f2(-ts: List<&2, Wa.Wasm.Type>, -fns: List<&2, Wa.Wasm.Func>, h: Builtins(ts, fns)) -> {Wa.Wasm.func.at(fns, 2) == Some{Cr.Cir.fn.alloc()} : Maybe<&2, Wa.Wasm.Func>}:
  (_, (_, (_, (x, _)))) = h
  x

def bi.f3(-ts: List<&2, Wa.Wasm.Type>, -fns: List<&2, Wa.Wasm.Func>, h: Builtins(ts, fns)) -> {Wa.Wasm.func.at(fns, 3) == Some{Cr.Cir.fn.make()} : Maybe<&2, Wa.Wasm.Func>}:
  (_, (_, (_, (_, (x, _))))) = h
  x

def bi.f4(-ts: List<&2, Wa.Wasm.Type>, -fns: List<&2, Wa.Wasm.Func>, h: Builtins(ts, fns)) -> {Wa.Wasm.func.at(fns, 4) == Some{Cr.Cir.fn.release()} : Maybe<&2, Wa.Wasm.Func>}:
  (_, (_, (_, (_, (_, x))))) = h
  x

def load.step(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +o: U32, +x: U32, +v: U32,
  +k: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  hin: {Wa.Wasm.inside(pg, x, o, 4) == True{} : Bool}, ev: {Y.V32(m, U32.add(x, o)) == v : U32}) ->
  {S.msteps(1n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.load{o}, k}, ls, res, Con{x, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(k, ls, res, Con{v, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}:
  %Equal.sym(Bool, Wa.Wasm.inside(pg, x, o, 4), True{}, hin) :
    {S.mstep.of(Wa.Wasm.step.loaded(_, U32.is_eq(4, 4), U32.add(x, o), k, ls, res, stk, loc, Wa.Wasm.Memory{pg, lm, gs, m}), callers) ==
      Q.Cfg(k, ls, res, Con{v, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}
  %Equal.sym(Wa.Wasm.Peek<U32>, Wa.Wasm.read32(m, U32.add(x, o)), Wa.Wasm.Peek{Y.V32(m, U32.add(x, o)), m}, Y.read32.eq(m, U32.add(x, o))) :
    {S.mstep.of(Wa.Wasm.step.peeked(_, pg, lm, gs, k, ls, res, stk, loc), callers) ==
      Q.Cfg(k, ls, res, Con{v, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}
  %Equal.sym(U32, Y.V32(m, U32.add(x, o)), v, ev) :
    {Q.Cfg(k, ls, res, Con{_, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) ==
      Q.Cfg(k, ls, res, Con{v, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}
  {==}

def br_if.skip(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +v: U32, ez: {U32.is_zero(v) == True{} : Bool},
  +l: U32, +k: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +M: Wa.Wasm.Memory) ->
  {S.msteps(1n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.br_if{l}, k}, ls, res, Con{v, stk}, loc, callers, M)) ==
    Q.Cfg(k, ls, res, stk, loc, callers, M) : S.MStep}:
  %Equal.sym(Bool, U32.is_zero(v), True{}, ez) :
    {S.mstep.of(Wa.Wasm.step.br_if.if(_, l, k, ls, res, stk, loc, M), callers) == Q.Cfg(k, ls, res, stk, loc, callers, M) : S.MStep}
  {==}

def br_if.take0(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +v: U32, enz: {U32.is_zero(v) == False{} : Bool},
  +k: List<&2, Wa.Wasm.Instr>, +after: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +M: Wa.Wasm.Memory) ->
  {S.msteps(1n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, k}, Con{Wa.Wasm.Label{0n, None{}, after, 0n}, ls}, res, [v], loc, callers, M)) ==
    Q.Cfg(after, ls, res, [], loc, callers, M) : S.MStep}:
  %Equal.sym(Bool, U32.is_zero(v), False{}, enz) :
    {S.mstep.of(Wa.Wasm.step.br_if.if(_, 0, k, Con{Wa.Wasm.Label{0n, None{}, after, 0n}, ls}, res, [], loc, M), callers) ==
      Q.Cfg(after, ls, res, [], loc, callers, M) : S.MStep}
  {==}

def take0(xs: List<&2, U32>) -> {List.take(&2, U32, xs, 0n) == Nil{} : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def drop0(xs: List<&2, U32>) -> {List.drop(&2, U32, xs, 0n) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def call.step(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +idx: U32, +tx: U32, +n: Nat, +body: List<&2, Wa.Wasm.Instr>,
  +p: Nat, +q: Nat, +k: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +M: Wa.Wasm.Memory,
  ef: {Wa.Wasm.func.at(fns, idx) == Some{Wa.Wasm.Func{tx, n, body}} : Maybe<&2, Wa.Wasm.Func>},
  et: {Wa.Wasm.type.at(ts, tx) == Some{Wa.Wasm.Type{p, q}} : Maybe<&2, Wa.Wasm.Type>}) ->
  {S.msteps(1n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{idx}, k}, ls, res, stk, loc, callers, M)) ==
    Q.Cfg(body, Nil{}, q, Nil{}, List.append(&2, U32, List.reverse(&2, U32, List.take(&2, U32, stk, p)), List.replicate(U32, n, 0)),
      Con{Wa.Wasm.Frame{k, ls, res, List.drop(&2, U32, stk, p), loc}, callers}, M) : S.MStep}:
  +C2 = Q.Cfg(body, Nil{}, q, Nil{}, List.append(&2, U32, List.reverse(&2, U32, List.take(&2, U32, stk, p)), List.replicate(U32, n, 0)),
    Con{Wa.Wasm.Frame{k, ls, res, List.drop(&2, U32, stk, p), loc}, callers}, M)
  %Equal.sym(Maybe<&2, Wa.Wasm.Func>, Wa.Wasm.func.at(fns, idx), Some{Wa.Wasm.Func{tx, n, body}}, ef) :
    {S.mstep.of(Wa.Wasm.step.call(ts, _, k, ls, res, stk, loc, M), callers) == C2 : S.MStep}
  %Equal.sym(Maybe<&2, Wa.Wasm.Type>, Wa.Wasm.type.at(ts, tx), Some{Wa.Wasm.Type{p, q}}, et) :
    {S.mstep.of(Wa.Wasm.step.call.of(_, n, body, k, ls, res, stk, loc, M), callers) == C2 : S.MStep}
  {==}

def grow.step.ok(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +N: U32, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +k: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>,
  hge: {U32.is_ge(N, pg) == True{} : Bool}, e3: {U32.is_le(N, lm) == True{} : Bool}, hgr: {Wa.Wasm.grants(gs) == True{} : Bool}) ->
  {S.msteps(1n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.memory_grow{}, k}, ls, res, Con{U32.sub(N, pg), stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(k, ls, res, Con{pg, stk}, loc, callers, Wa.Wasm.Memory{N, lm, List.drop(&2, Bool, gs, 1n), m}) : S.MStep}:
  +C2 = Q.Cfg(k, ls, res, Con{pg, stk}, loc, callers, Wa.Wasm.Memory{N, lm, List.drop(&2, Bool, gs, 1n), m})
  %Equal.sym(U32, U32.add(pg, U32.sub(N, pg)), N, U32.addsub(pg, N)) :
    {S.mstep.of(Wa.Wasm.step.within(Bool.and(U32.is_ge(_, pg), U32.is_le(_, lm)), pg, _, lm, gs, m, k, ls, res, stk, loc), callers) == C2 : S.MStep}
  %Equal.sym(Bool, U32.is_ge(N, pg), True{}, hge) :
    {S.mstep.of(Wa.Wasm.step.within(Bool.and(_, U32.is_le(N, lm)), pg, N, lm, gs, m, k, ls, res, stk, loc), callers) == C2 : S.MStep}
  %Equal.sym(Bool, U32.is_le(N, lm), True{}, e3) :
    {S.mstep.of(Wa.Wasm.step.within(Bool.and(True{}, _), pg, N, lm, gs, m, k, ls, res, stk, loc), callers) == C2 : S.MStep}
  %Equal.sym(Bool, Wa.Wasm.grants(gs), True{}, hgr) :
    {S.mstep.of(Wa.Wasm.step.grown(_, pg, N, lm, List.drop(&2, Bool, gs, 1n), m, k, ls, res, stk, loc), callers) == C2 : S.MStep}
  {==}

def grow.step.fail(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +N: U32, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +k: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>,
  hge: {U32.is_ge(N, pg) == True{} : Bool}, e3: {U32.is_le(N, lm) == False{} : Bool}) ->
  {S.msteps(1n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.memory_grow{}, k}, ls, res, Con{U32.sub(N, pg), stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(k, ls, res, Con{4294967295, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}:
  +C2 = Q.Cfg(k, ls, res, Con{4294967295, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
  %Equal.sym(U32, U32.add(pg, U32.sub(N, pg)), N, U32.addsub(pg, N)) :
    {S.mstep.of(Wa.Wasm.step.within(Bool.and(U32.is_ge(_, pg), U32.is_le(_, lm)), pg, _, lm, gs, m, k, ls, res, stk, loc), callers) == C2 : S.MStep}
  %Equal.sym(Bool, U32.is_ge(N, pg), True{}, hge) :
    {S.mstep.of(Wa.Wasm.step.within(Bool.and(_, U32.is_le(N, lm)), pg, N, lm, gs, m, k, ls, res, stk, loc), callers) == C2 : S.MStep}
  %Equal.sym(Bool, U32.is_le(N, lm), False{}, e3) :
    {S.mstep.of(Wa.Wasm.step.within(Bool.and(True{}, _), pg, N, lm, gs, m, k, ls, res, stk, loc), callers) == C2 : S.MStep}
  {==}

def grow.step.refused(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +N: U32, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +k: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>,
  hge: {U32.is_ge(N, pg) == True{} : Bool}, e3: {U32.is_le(N, lm) == True{} : Bool}, hgr: {Wa.Wasm.grants(gs) == False{} : Bool}) ->
  {S.msteps(1n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.memory_grow{}, k}, ls, res, Con{U32.sub(N, pg), stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(k, ls, res, Con{4294967295, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, List.drop(&2, Bool, gs, 1n), m}) : S.MStep}:
  +C2 = Q.Cfg(k, ls, res, Con{4294967295, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, List.drop(&2, Bool, gs, 1n), m})
  %Equal.sym(U32, U32.add(pg, U32.sub(N, pg)), N, U32.addsub(pg, N)) :
    {S.mstep.of(Wa.Wasm.step.within(Bool.and(U32.is_ge(_, pg), U32.is_le(_, lm)), pg, _, lm, gs, m, k, ls, res, stk, loc), callers) == C2 : S.MStep}
  %Equal.sym(Bool, U32.is_ge(N, pg), True{}, hge) :
    {S.mstep.of(Wa.Wasm.step.within(Bool.and(_, U32.is_le(N, lm)), pg, N, lm, gs, m, k, ls, res, stk, loc), callers) == C2 : S.MStep}
  %Equal.sym(Bool, U32.is_le(N, lm), True{}, e3) :
    {S.mstep.of(Wa.Wasm.step.within(Bool.and(True{}, _), pg, N, lm, gs, m, k, ls, res, stk, loc), callers) == C2 : S.MStep}
  %Equal.sym(Bool, Wa.Wasm.grants(gs), False{}, hgr) :
    {S.mstep.of(Wa.Wasm.step.grown(_, pg, N, lm, List.drop(&2, Bool, gs, 1n), m, k, ls, res, stk, loc), callers) == C2 : S.MStep}
  {==}

# Steps of builtin func 2: Cir.fn.alloc()
# ---------------------------------------

def alloc.after_free() -> List<&2, Wa.Wasm.Instr>:
  [Cr.Cir.i.const(0), Wa.Wasm.Instr.load{12}, Cr.Cir.i.set(1),
   Cr.Cir.i.block([
     Cr.Cir.i.get(1), Cr.Cir.i.const(268435456), Cr.Cir.i.op(Wa.Wasm.Op.lt_u{}), Wa.Wasm.Instr.br_if{0},
     Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}]),
   Cr.Cir.i.get(1), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}), Cr.Cir.i.const(15), Cr.Cir.i.op(Wa.Wasm.Op.add{}),
   Cr.Cir.i.const(16), Cr.Cir.i.op(Wa.Wasm.Op.shr_u{}), Cr.Cir.i.const(1), Cr.Cir.i.op(Wa.Wasm.Op.add{}), Cr.Cir.i.set(2),
   Cr.Cir.i.block([
     Cr.Cir.i.get(2), Wa.Wasm.Instr.memory_size{}, Cr.Cir.i.op(Wa.Wasm.Op.le_u{}), Wa.Wasm.Instr.br_if{0},
     Cr.Cir.i.get(2), Wa.Wasm.Instr.memory_size{}, Cr.Cir.i.op(Wa.Wasm.Op.sub{}), Wa.Wasm.Instr.memory_grow{},
     Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0},
     Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}]),
   Cr.Cir.i.const(0), Cr.Cir.i.get(1), Cr.Cir.i.const(1), Cr.Cir.i.op(Wa.Wasm.Op.add{}), Wa.Wasm.Instr.store{12},
   Cr.Cir.i.get(1)]

def alloc.after_lt() -> List<&2, Wa.Wasm.Instr>:
  [Cr.Cir.i.get(1), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}), Cr.Cir.i.const(15), Cr.Cir.i.op(Wa.Wasm.Op.add{}),
   Cr.Cir.i.const(16), Cr.Cir.i.op(Wa.Wasm.Op.shr_u{}), Cr.Cir.i.const(1), Cr.Cir.i.op(Wa.Wasm.Op.add{}), Cr.Cir.i.set(2),
   Cr.Cir.i.block([
     Cr.Cir.i.get(2), Wa.Wasm.Instr.memory_size{}, Cr.Cir.i.op(Wa.Wasm.Op.le_u{}), Wa.Wasm.Instr.br_if{0},
     Cr.Cir.i.get(2), Wa.Wasm.Instr.memory_size{}, Cr.Cir.i.op(Wa.Wasm.Op.sub{}), Wa.Wasm.Instr.memory_grow{},
     Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0},
     Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}]),
   Cr.Cir.i.const(0), Cr.Cir.i.get(1), Cr.Cir.i.const(1), Cr.Cir.i.op(Wa.Wasm.Op.add{}), Wa.Wasm.Instr.store{12},
   Cr.Cir.i.get(1)]

def alloc.after_grow() -> List<&2, Wa.Wasm.Instr>:
  [Cr.Cir.i.const(0), Cr.Cir.i.get(1), Cr.Cir.i.const(1), Cr.Cir.i.op(Wa.Wasm.Op.add{}), Wa.Wasm.Instr.store{12},
   Cr.Cir.i.get(1)]

def fn.alloc.pre(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: Builtins(ts, fns),
  +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +fr: U32,
  hin8: {Wa.Wasm.inside(pg, 0, 8, 4) == True{} : Bool}, efr: {Y.V32(m, 8) == fr : U32}) ->
  {S.msteps(8n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K}, ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg([Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Cr.Cir.i.get(0), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}),
           Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Cr.Cir.i.get(0), Wa.Wasm.Instr.br{1}],
      [Wa.Wasm.Label{0n, None{}, alloc.after_free(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}],
      1n, [Bool.to_u32(U32.is_zero(fr))], [fr, 0, 0],
      Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers}, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}:
  +M = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +CF = {Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers} : List<&2, Wa.Wasm.Frame>}
  +C0 = Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K}, ls, res, stk, loc, callers, M)
  +C1 = Q.Cfg([Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.i32{},
    Con{Cr.Cir.i.const(0), Con{Wa.Wasm.Instr.load{8}, Con{Cr.Cir.i.set(0),
      Con{Cr.Cir.i.block([Cr.Cir.i.get(0), Wa.Wasm.Instr.eqz{}, Wa.Wasm.Instr.br_if{0},
        Cr.Cir.i.const(0), Cr.Cir.i.get(0), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}),
        Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Cr.Cir.i.get(0), Wa.Wasm.Instr.br{1}]),
      alloc.after_free()}}}}}], Nil{}, 1n, Nil{}, [0, 0, 0], CF, M)
  +KL = {Con{Cr.Cir.i.set(0), Con{Cr.Cir.i.block([Cr.Cir.i.get(0), Wa.Wasm.Instr.eqz{}, Wa.Wasm.Instr.br_if{0},
        Cr.Cir.i.const(0), Cr.Cir.i.get(0), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}),
        Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Cr.Cir.i.get(0), Wa.Wasm.Instr.br{1}]),
      alloc.after_free()}} : List<&2, Wa.Wasm.Instr>}
  +C2 = Q.Cfg(Con{Wa.Wasm.Instr.load{8}, KL}, [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [0], [0, 0, 0], CF, M)
  +C3 = Q.Cfg(KL, [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [fr], [0, 0, 0], CF, M)
  +C4 = Q.Cfg([Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Cr.Cir.i.get(0), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}),
           Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Cr.Cir.i.get(0), Wa.Wasm.Instr.br{1}],
      [Wa.Wasm.Label{0n, None{}, alloc.after_free(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}],
      1n, [Bool.to_u32(U32.is_zero(fr))], [fr, 0, 0], CF, M)
  +e01a = call.step(ts, fns, 2, 2, 3n, [Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.i32{},
    Con{Cr.Cir.i.const(0), Con{Wa.Wasm.Instr.load{8}, KL}}}], 0n, 1n, K, ls, res, stk, loc, callers, M, bi.f2(ts, fns, hBI), bi.t2(ts, fns, hBI))
  +e01 = {(%take0(stk) : {S.msteps(1n, ts, fns, C0) == Q.Cfg([Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.i32{},
      Con{Cr.Cir.i.const(0), Con{Wa.Wasm.Instr.load{8}, KL}}}], Nil{}, 1n, Nil{},
      List.append(&2, U32, List.reverse(&2, U32, _), [0, 0, 0]), CF, M) : S.MStep};
    %drop0(stk) : {S.msteps(1n, ts, fns, C0) == Q.Cfg([Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.i32{},
      Con{Cr.Cir.i.const(0), Con{Wa.Wasm.Instr.load{8}, KL}}}], Nil{}, 1n, Nil{},
      List.append(&2, U32, List.reverse(&2, U32, List.take(&2, U32, stk, 0n)), [0, 0, 0]),
      Con{Wa.Wasm.Frame{K, ls, res, _, loc}, callers}, M) : S.MStep};
    e01a) : {S.msteps(1n, ts, fns, C0) == C1 : S.MStep}}
  +e23 = load.step(ts, fns, 8, 0, fr, KL, [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [0, 0, 0], CF, pg, lm, gs, m, hin8, efr)
  S.steps.then(1n, 7n, ts, fns, C0, C1, C4, e01,
    S.steps.then(2n, 5n, ts, fns, C1, C2, C4, {==},
      S.steps.then(1n, 4n, ts, fns, C2, C3, C4, e23, {==})))

def fn.alloc.pop(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: Builtins(ts, fns),
  +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +fr: U32, +nf: U32,
  +hin8: {Wa.Wasm.inside(pg, 0, 8, 4) == True{} : Bool}, efr: {Y.V32(m, 8) == fr : U32},
  enz: {U32.is_zero(fr) == False{} : Bool},
  hinf: {Wa.Wasm.inside(pg, Cr.Cir.at(fr), 4, 4) == True{} : Bool}, enf: {Y.V32(m, U32.add(Cr.Cir.at(fr), 4)) == nf : U32}) ->
  {S.msteps(18n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K}, ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(K, ls, res, Con{fr, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, Wa.Wasm.write32(m, 8, nf)}) : S.MStep}:
  +M = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +M2 = {Wa.Wasm.Memory{pg, lm, gs, Wa.Wasm.write32(m, 8, nf)} : Wa.Wasm.Memory}
  +CF = {Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers} : List<&2, Wa.Wasm.Frame>}
  +LF = {[Wa.Wasm.Label{0n, None{}, alloc.after_free(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}] : List<&2, Wa.Wasm.Label>}
  +C0 = Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K}, ls, res, stk, loc, callers, M)
  +C1 = Q.Cfg([Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Cr.Cir.i.get(0), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}),
           Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Cr.Cir.i.get(0), Wa.Wasm.Instr.br{1}],
      LF, 1n, [Bool.to_u32(U32.is_zero(fr))], [fr, 0, 0], CF, M)
  +C2 = Q.Cfg([Cr.Cir.i.const(0), Cr.Cir.i.get(0), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}),
           Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Cr.Cir.i.get(0), Wa.Wasm.Instr.br{1}],
      LF, 1n, [], [fr, 0, 0], CF, M)
  +C3 = Q.Cfg([Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Cr.Cir.i.get(0), Wa.Wasm.Instr.br{1}],
      LF, 1n, [Cr.Cir.at(fr), 0], [fr, 0, 0], CF, M)
  +C4 = Q.Cfg([Wa.Wasm.Instr.store{8}, Cr.Cir.i.get(0), Wa.Wasm.Instr.br{1}], LF, 1n, [nf, 0], [fr, 0, 0], CF, M)
  +C5 = Q.Cfg([Cr.Cir.i.get(0), Wa.Wasm.Instr.br{1}], LF, 1n, [], [fr, 0, 0], CF, M2)
  +CE = Q.Cfg(K, ls, res, Con{fr, stk}, loc, callers, M2)
  +e01 = fn.alloc.pre(ts, fns, hBI, K, ls, res, stk, loc, callers, pg, lm, gs, m, fr, hin8, efr)
  +e12 = br_if.skip(ts, fns, Bool.to_u32(U32.is_zero(fr)), tz.f(U32.is_zero(fr), enz), 0,
    [Cr.Cir.i.const(0), Cr.Cir.i.get(0), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}),
     Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Cr.Cir.i.get(0), Wa.Wasm.Instr.br{1}], LF, 1n, [], [fr, 0, 0], CF, M)
  +e34 = load.step(ts, fns, 4, Cr.Cir.at(fr), nf, [Wa.Wasm.Instr.store{8}, Cr.Cir.i.get(0), Wa.Wasm.Instr.br{1}], LF, 1n, [0], [fr, 0, 0], CF, pg, lm, gs, m, hinf, enf)
  +e45 = F.store.step(ts, fns, 8, 0, nf, [Cr.Cir.i.get(0), Wa.Wasm.Instr.br{1}], LF, 1n, [], [fr, 0, 0], CF, pg, lm, gs, m, hin8)
  S.steps.then(8n, 10n, ts, fns, C0, C1, CE, e01,
    S.steps.then(1n, 9n, ts, fns, C1, C2, CE, e12,
      S.steps.then(4n, 5n, ts, fns, C2, C3, CE, {==},
        S.steps.then(1n, 4n, ts, fns, C3, C4, CE, e34,
          S.steps.then(1n, 3n, ts, fns, C4, C5, CE, e45, {==})))))

def fn.alloc.bump.pre(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: Builtins(ts, fns),
  +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +fr: U32, +nx: U32,
  hin8: {Wa.Wasm.inside(pg, 0, 8, 4) == True{} : Bool}, efr: {Y.V32(m, 8) == fr : U32},
  ez: {U32.is_zero(fr) == True{} : Bool},
  hin12: {Wa.Wasm.inside(pg, 0, 12, 4) == True{} : Bool}, enx: {Y.V32(m, 12) == nx : U32}) ->
  {S.msteps(16n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K}, ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg([Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}],
      [Wa.Wasm.Label{0n, None{}, alloc.after_lt(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}],
      1n, [Bool.to_u32(U32.is_lt(nx, 268435456))], [fr, nx, 0],
      Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers}, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}:
  +M = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +CF = {Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers} : List<&2, Wa.Wasm.Frame>}
  +C0 = Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K}, ls, res, stk, loc, callers, M)
  +C1 = Q.Cfg([Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Cr.Cir.i.get(0), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}),
           Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Cr.Cir.i.get(0), Wa.Wasm.Instr.br{1}],
      [Wa.Wasm.Label{0n, None{}, alloc.after_free(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}],
      1n, [Bool.to_u32(U32.is_zero(fr))], [fr, 0, 0], CF, M)
  +C2 = Q.Cfg(alloc.after_free(), [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [fr, 0, 0], CF, M)
  +K12 = {Con{Cr.Cir.i.set(1), Con{Cr.Cir.i.block([Cr.Cir.i.get(1), Cr.Cir.i.const(268435456), Cr.Cir.i.op(Wa.Wasm.Op.lt_u{}), Wa.Wasm.Instr.br_if{0},
    Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}]), alloc.after_lt()}} : List<&2, Wa.Wasm.Instr>}
  +C3 = Q.Cfg(Con{Wa.Wasm.Instr.load{12}, K12}, [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [0], [fr, 0, 0], CF, M)
  +C4 = Q.Cfg(K12, [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [nx], [fr, 0, 0], CF, M)
  +C5 = Q.Cfg([Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}],
      [Wa.Wasm.Label{0n, None{}, alloc.after_lt(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}],
      1n, [Bool.to_u32(U32.is_lt(nx, 268435456))], [fr, nx, 0], CF, M)
  +e01 = fn.alloc.pre(ts, fns, hBI, K, ls, res, stk, loc, callers, pg, lm, gs, m, fr, hin8, efr)
  +e12 = br_if.take0(ts, fns, Bool.to_u32(U32.is_zero(fr)), tz.t(U32.is_zero(fr), ez),
    [Cr.Cir.i.const(0), Cr.Cir.i.get(0), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}),
     Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Cr.Cir.i.get(0), Wa.Wasm.Instr.br{1}],
    alloc.after_free(), [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [fr, 0, 0], CF, M)
  +e34 = load.step(ts, fns, 12, 0, nx, K12, [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [fr, 0, 0], CF, pg, lm, gs, m, hin12, enx)
  S.steps.then(8n, 8n, ts, fns, C0, C1, C5, e01,
    S.steps.then(1n, 7n, ts, fns, C1, C2, C5, e12,
      S.steps.then(1n, 6n, ts, fns, C2, C3, C5, {==},
        S.steps.then(1n, 5n, ts, fns, C3, C4, C5, e34, {==}))))

def fn.alloc.bump.hi(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: Builtins(ts, fns),
  +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +fr: U32, +nx: U32,
  hin8: {Wa.Wasm.inside(pg, 0, 8, 4) == True{} : Bool}, efr: {Y.V32(m, 8) == fr : U32},
  ez: {U32.is_zero(fr) == True{} : Bool},
  hin12: {Wa.Wasm.inside(pg, 0, 12, 4) == True{} : Bool}, enx: {Y.V32(m, 12) == nx : U32},
  elt: {U32.is_lt(nx, 268435456) == False{} : Bool}) ->
  {S.msteps(20n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K}, ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(K, ls, res, Con{0, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}:
  +M = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +CF = {Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers} : List<&2, Wa.Wasm.Frame>}
  +LL = {[Wa.Wasm.Label{0n, None{}, alloc.after_lt(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}] : List<&2, Wa.Wasm.Label>}
  +C0 = Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K}, ls, res, stk, loc, callers, M)
  +C1 = Q.Cfg([Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}], LL, 1n, [Bool.to_u32(U32.is_lt(nx, 268435456))], [fr, nx, 0], CF, M)
  +C2 = Q.Cfg([Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}], LL, 1n, [], [fr, nx, 0], CF, M)
  +CE = Q.Cfg(K, ls, res, Con{0, stk}, loc, callers, M)
  +e01 = fn.alloc.bump.pre(ts, fns, hBI, K, ls, res, stk, loc, callers, pg, lm, gs, m, fr, nx, hin8, efr, ez, hin12, enx)
  +e12 = br_if.skip(ts, fns, Bool.to_u32(U32.is_lt(nx, 268435456)), tz.f(U32.is_lt(nx, 268435456), elt), 0,
    [Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}], LL, 1n, [], [fr, nx, 0], CF, M)
  S.steps.then(16n, 4n, ts, fns, C0, C1, CE, e01, S.steps.then(1n, 3n, ts, fns, C1, C2, CE, e12, {==}))

def alloc.grow_body() -> List<&2, Wa.Wasm.Instr>:
  [Cr.Cir.i.get(2), Wa.Wasm.Instr.memory_size{}, Cr.Cir.i.op(Wa.Wasm.Op.sub{}), Wa.Wasm.Instr.memory_grow{},
   Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0},
   Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}]

def fn.alloc.bump.mid(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: Builtins(ts, fns),
  +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +fr: U32, +nx: U32,
  hin8: {Wa.Wasm.inside(pg, 0, 8, 4) == True{} : Bool}, efr: {Y.V32(m, 8) == fr : U32},
  ez: {U32.is_zero(fr) == True{} : Bool},
  hin12: {Wa.Wasm.inside(pg, 0, 12, 4) == True{} : Bool}, enx: {Y.V32(m, 12) == nx : U32},
  elt: {U32.is_lt(nx, 268435456) == True{} : Bool}) ->
  {S.msteps(31n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K}, ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, alloc.grow_body()},
      [Wa.Wasm.Label{0n, None{}, alloc.after_grow(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}],
      1n, [Bool.to_u32(U32.is_le(nc(nx), pg))], [fr, nx, nc(nx)],
      Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers}, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}:
  +M = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +CF = {Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers} : List<&2, Wa.Wasm.Frame>}
  +C0 = Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K}, ls, res, stk, loc, callers, M)
  +C1 = Q.Cfg([Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}],
      [Wa.Wasm.Label{0n, None{}, alloc.after_lt(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}],
      1n, [Bool.to_u32(U32.is_lt(nx, 268435456))], [fr, nx, 0], CF, M)
  +C2 = Q.Cfg(alloc.after_lt(), [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [fr, nx, 0], CF, M)
  +sh = U32.shrn(U32.add(Cr.Cir.at(nx), 15), 16n)
  +C3 = Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, alloc.grow_body()},
      [Wa.Wasm.Label{0n, None{}, alloc.after_grow(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}],
      1n, [Bool.to_u32(U32.is_le(nc(nx), pg))], [fr, nx, nc(nx)], CF, M)
  +e01 = fn.alloc.bump.pre(ts, fns, hBI, K, ls, res, stk, loc, callers, pg, lm, gs, m, fr, nx, hin8, efr, ez, hin12, enx)
  +e12 = br_if.take0(ts, fns, Bool.to_u32(U32.is_lt(nx, 268435456)), tz.t(U32.is_lt(nx, 268435456), elt),
    [Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}], alloc.after_lt(), [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [fr, nx, 0], CF, M)
  +e23 = {(%F.inc.add1(sh) :
      {S.msteps(14n, ts, fns, C2) == Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, alloc.grow_body()},
        [Wa.Wasm.Label{0n, None{}, alloc.after_grow(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}],
        1n, [Bool.to_u32(U32.is_le(_, pg))], [fr, nx, _], CF, M) : S.MStep}; {==}) :
    {S.msteps(14n, ts, fns, C2) == C3 : S.MStep}}
  S.steps.then(16n, 15n, ts, fns, C0, C1, C3, e01, S.steps.then(1n, 14n, ts, fns, C1, C2, C3, e12, e23))

def fn.alloc.fin(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +p2: U32, +lm: U32, +gs2: List<&2, Bool>, +m: Wa.Wasm.Bytes, +fr: U32, +nx: U32, +nd: U32,
  hin12: {Wa.Wasm.inside(p2, 0, 12, 4) == True{} : Bool}) ->
  {S.msteps(8n, ts, fns, Q.Cfg(alloc.after_grow(), [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [fr, nx, nd],
      Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers}, Wa.Wasm.Memory{p2, lm, gs2, m})) ==
    Q.Cfg(K, ls, res, Con{nx, stk}, loc, callers, Wa.Wasm.Memory{p2, lm, gs2, Wa.Wasm.write32(m, 12, U32.inc(nx))}) : S.MStep}:
  +M1 = {Wa.Wasm.Memory{p2, lm, gs2, m} : Wa.Wasm.Memory}
  +M2 = {Wa.Wasm.Memory{p2, lm, gs2, Wa.Wasm.write32(m, 12, U32.add(nx, 1))} : Wa.Wasm.Memory}
  +CF = {Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers} : List<&2, Wa.Wasm.Frame>}
  +C0 = Q.Cfg(alloc.after_grow(), [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [fr, nx, nd], CF, M1)
  +C1 = Q.Cfg([Wa.Wasm.Instr.store{12}, Cr.Cir.i.get(1)], [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [U32.add(nx, 1), 0], [fr, nx, nd], CF, M1)
  +C2 = Q.Cfg([Cr.Cir.i.get(1)], [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [fr, nx, nd], CF, M2)
  +CE = Q.Cfg(K, ls, res, Con{nx, stk}, loc, callers, M2)
  +e12 = F.store.step(ts, fns, 12, 0, U32.add(nx, 1), [Cr.Cir.i.get(1)], [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [fr, nx, nd], CF, p2, lm, gs2, m, hin12)
  +eq = S.steps.then(4n, 4n, ts, fns, C0, C1, CE, {==}, S.steps.then(1n, 3n, ts, fns, C1, C2, CE, e12, {==}))
  %F.inc.add1(nx) :
    {S.msteps(8n, ts, fns, C0) == Q.Cfg(K, ls, res, Con{nx, stk}, loc, callers, Wa.Wasm.Memory{p2, lm, gs2, Wa.Wasm.write32(m, 12, _)}) : S.MStep}
  eq

def fn.alloc.bump.skip(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: Builtins(ts, fns),
  +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +fr: U32, +nx: U32,
  hin8: {Wa.Wasm.inside(pg, 0, 8, 4) == True{} : Bool}, efr: {Y.V32(m, 8) == fr : U32},
  ez: {U32.is_zero(fr) == True{} : Bool},
  +hin12: {Wa.Wasm.inside(pg, 0, 12, 4) == True{} : Bool}, enx: {Y.V32(m, 12) == nx : U32},
  elt: {U32.is_lt(nx, 268435456) == True{} : Bool}, ele: {U32.is_le(nc(nx), pg) == True{} : Bool}) ->
  {S.msteps(40n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K}, ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(K, ls, res, Con{nx, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, Wa.Wasm.write32(m, 12, U32.inc(nx))}) : S.MStep}:
  +M = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +CF = {Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers} : List<&2, Wa.Wasm.Frame>}
  +C0 = Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K}, ls, res, stk, loc, callers, M)
  +C1 = Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, alloc.grow_body()},
      [Wa.Wasm.Label{0n, None{}, alloc.after_grow(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}],
      1n, [Bool.to_u32(U32.is_le(nc(nx), pg))], [fr, nx, nc(nx)], CF, M)
  +C2 = Q.Cfg(alloc.after_grow(), [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [fr, nx, nc(nx)], CF, M)
  +CE = Q.Cfg(K, ls, res, Con{nx, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, Wa.Wasm.write32(m, 12, U32.inc(nx))})
  +e01 = fn.alloc.bump.mid(ts, fns, hBI, K, ls, res, stk, loc, callers, pg, lm, gs, m, fr, nx, hin8, efr, ez, hin12, enx, elt)
  +e12 = br_if.take0(ts, fns, Bool.to_u32(U32.is_le(nc(nx), pg)), tz.t(U32.is_le(nc(nx), pg), ele),
    alloc.grow_body(), alloc.after_grow(), [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [fr, nx, nc(nx)], CF, M)
  +e2E = fn.alloc.fin(ts, fns, K, ls, res, stk, loc, callers, pg, lm, gs, m, fr, nx, nc(nx), hin12)
  S.steps.then(31n, 9n, ts, fns, C0, C1, CE, e01, S.steps.then(1n, 8n, ts, fns, C1, C2, CE, e12, e2E))

def fn.alloc.bump.grow_pre(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: Builtins(ts, fns),
  +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +fr: U32, +nx: U32,
  hin8: {Wa.Wasm.inside(pg, 0, 8, 4) == True{} : Bool}, efr: {Y.V32(m, 8) == fr : U32},
  ez: {U32.is_zero(fr) == True{} : Bool},
  hin12: {Wa.Wasm.inside(pg, 0, 12, 4) == True{} : Bool}, enx: {Y.V32(m, 12) == nx : U32},
  elt: {U32.is_lt(nx, 268435456) == True{} : Bool}, ele: {U32.is_le(nc(nx), pg) == False{} : Bool}) ->
  {S.msteps(35n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K}, ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg([Wa.Wasm.Instr.memory_grow{}, Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0},
           Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}],
      [Wa.Wasm.Label{0n, None{}, alloc.after_grow(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}],
      1n, [U32.sub(nc(nx), pg)], [fr, nx, nc(nx)],
      Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers}, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}:
  +M = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +CF = {Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers} : List<&2, Wa.Wasm.Frame>}
  +LG = {[Wa.Wasm.Label{0n, None{}, alloc.after_grow(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}] : List<&2, Wa.Wasm.Label>}
  +C0 = Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K}, ls, res, stk, loc, callers, M)
  +C1 = Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, alloc.grow_body()}, LG, 1n, [Bool.to_u32(U32.is_le(nc(nx), pg))], [fr, nx, nc(nx)], CF, M)
  +C2 = Q.Cfg(alloc.grow_body(), LG, 1n, [], [fr, nx, nc(nx)], CF, M)
  +C3 = Q.Cfg([Wa.Wasm.Instr.memory_grow{}, Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0},
           Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}], LG, 1n, [U32.sub(nc(nx), pg)], [fr, nx, nc(nx)], CF, M)
  +e01 = fn.alloc.bump.mid(ts, fns, hBI, K, ls, res, stk, loc, callers, pg, lm, gs, m, fr, nx, hin8, efr, ez, hin12, enx, elt)
  +e12 = br_if.skip(ts, fns, Bool.to_u32(U32.is_le(nc(nx), pg)), tz.f(U32.is_le(nc(nx), pg), ele), 0, alloc.grow_body(), LG, 1n, [], [fr, nx, nc(nx)], CF, M)
  S.steps.then(31n, 4n, ts, fns, C0, C1, C3, e01, S.steps.then(1n, 3n, ts, fns, C1, C2, C3, e12, {==}))

def fn.alloc.bump.grow_ok(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: Builtins(ts, fns),
  +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +fr: U32, +nx: U32,
  hin8: {Wa.Wasm.inside(pg, 0, 8, 4) == True{} : Bool}, efr: {Y.V32(m, 8) == fr : U32},
  ez: {U32.is_zero(fr) == True{} : Bool},
  hin12: {Wa.Wasm.inside(pg, 0, 12, 4) == True{} : Bool}, enx: {Y.V32(m, 12) == nx : U32},
  elt: {U32.is_lt(nx, 268435456) == True{} : Bool}, ele: {U32.is_le(nc(nx), pg) == False{} : Bool},
  hge: {U32.is_ge(nc(nx), pg) == True{} : Bool}, e3: {U32.is_le(nc(nx), lm) == True{} : Bool},
  hgr: {Wa.Wasm.grants(gs) == True{} : Bool}, hpg: {U32.is_ne(pg, 4294967295) == True{} : Bool},
  hin12b: {Wa.Wasm.inside(nc(nx), 0, 12, 4) == True{} : Bool}) ->
  {S.msteps(47n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K}, ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(K, ls, res, Con{nx, stk}, loc, callers, Wa.Wasm.Memory{nc(nx), lm, List.drop(&2, Bool, gs, 1n), Wa.Wasm.write32(m, 12, U32.inc(nx))}) : S.MStep}:
  +M = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +gs1 = List.drop(&2, Bool, gs, 1n)
  +M1 = {Wa.Wasm.Memory{nc(nx), lm, gs1, m} : Wa.Wasm.Memory}
  +CF = {Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers} : List<&2, Wa.Wasm.Frame>}
  +LG = {[Wa.Wasm.Label{0n, None{}, alloc.after_grow(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}] : List<&2, Wa.Wasm.Label>}
  +Kgr = {[Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}] : List<&2, Wa.Wasm.Instr>}
  +C0 = Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K}, ls, res, stk, loc, callers, M)
  +C1 = Q.Cfg(Con{Wa.Wasm.Instr.memory_grow{}, Kgr}, LG, 1n, [U32.sub(nc(nx), pg)], [fr, nx, nc(nx)], CF, M)
  +C2 = Q.Cfg(Kgr, LG, 1n, [pg], [fr, nx, nc(nx)], CF, M1)
  +C3 = Q.Cfg([Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}], LG, 1n, [Bool.to_u32(U32.is_ne(pg, 4294967295))], [fr, nx, nc(nx)], CF, M1)
  +C4 = Q.Cfg(alloc.after_grow(), [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [fr, nx, nc(nx)], CF, M1)
  +CE = Q.Cfg(K, ls, res, Con{nx, stk}, loc, callers, Wa.Wasm.Memory{nc(nx), lm, gs1, Wa.Wasm.write32(m, 12, U32.inc(nx))})
  +e01 = fn.alloc.bump.grow_pre(ts, fns, hBI, K, ls, res, stk, loc, callers, pg, lm, gs, m, fr, nx, hin8, efr, ez, hin12, enx, elt, ele)
  +e12 = grow.step.ok(ts, fns, nc(nx), pg, lm, gs, m, Kgr, LG, 1n, [], [fr, nx, nc(nx)], CF, hge, e3, hgr)
  +e34 = br_if.take0(ts, fns, Bool.to_u32(U32.is_ne(pg, 4294967295)), tz.t(U32.is_ne(pg, 4294967295), hpg),
    [Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}], alloc.after_grow(), [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [fr, nx, nc(nx)], CF, M1)
  +e4E = fn.alloc.fin(ts, fns, K, ls, res, stk, loc, callers, nc(nx), lm, gs1, m, fr, nx, nc(nx), hin12b)
  S.steps.then(35n, 12n, ts, fns, C0, C1, CE, e01,
    S.steps.then(1n, 11n, ts, fns, C1, C2, CE, e12,
      S.steps.then(2n, 9n, ts, fns, C2, C3, CE, {==},
        S.steps.then(1n, 8n, ts, fns, C3, C4, CE, e34, e4E))))

def fn.alloc.bump.grow_fail(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: Builtins(ts, fns),
  +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +fr: U32, +nx: U32,
  hin8: {Wa.Wasm.inside(pg, 0, 8, 4) == True{} : Bool}, efr: {Y.V32(m, 8) == fr : U32},
  ez: {U32.is_zero(fr) == True{} : Bool},
  hin12: {Wa.Wasm.inside(pg, 0, 12, 4) == True{} : Bool}, enx: {Y.V32(m, 12) == nx : U32},
  elt: {U32.is_lt(nx, 268435456) == True{} : Bool}, ele: {U32.is_le(nc(nx), pg) == False{} : Bool},
  hge: {U32.is_ge(nc(nx), pg) == True{} : Bool}, e3: {U32.is_le(nc(nx), lm) == False{} : Bool}) ->
  {S.msteps(42n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K}, ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(K, ls, res, Con{0, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}:
  +M = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +CF = {Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers} : List<&2, Wa.Wasm.Frame>}
  +LG = {[Wa.Wasm.Label{0n, None{}, alloc.after_grow(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}] : List<&2, Wa.Wasm.Label>}
  +Kgr = {[Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}] : List<&2, Wa.Wasm.Instr>}
  +C0 = Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K}, ls, res, stk, loc, callers, M)
  +C1 = Q.Cfg(Con{Wa.Wasm.Instr.memory_grow{}, Kgr}, LG, 1n, [U32.sub(nc(nx), pg)], [fr, nx, nc(nx)], CF, M)
  +C2 = Q.Cfg(Kgr, LG, 1n, [4294967295], [fr, nx, nc(nx)], CF, M)
  +CE = Q.Cfg(K, ls, res, Con{0, stk}, loc, callers, M)
  +e01 = fn.alloc.bump.grow_pre(ts, fns, hBI, K, ls, res, stk, loc, callers, pg, lm, gs, m, fr, nx, hin8, efr, ez, hin12, enx, elt, ele)
  +e12 = grow.step.fail(ts, fns, nc(nx), pg, lm, gs, m, Kgr, LG, 1n, [], [fr, nx, nc(nx)], CF, hge, e3)
  S.steps.then(35n, 7n, ts, fns, C0, C1, CE, e01, S.steps.then(1n, 6n, ts, fns, C1, C2, CE, e12, {==}))

def fn.alloc.bump.grow_refused(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: Builtins(ts, fns),
  +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +fr: U32, +nx: U32,
  hin8: {Wa.Wasm.inside(pg, 0, 8, 4) == True{} : Bool}, efr: {Y.V32(m, 8) == fr : U32},
  ez: {U32.is_zero(fr) == True{} : Bool},
  hin12: {Wa.Wasm.inside(pg, 0, 12, 4) == True{} : Bool}, enx: {Y.V32(m, 12) == nx : U32},
  elt: {U32.is_lt(nx, 268435456) == True{} : Bool}, ele: {U32.is_le(nc(nx), pg) == False{} : Bool},
  hge: {U32.is_ge(nc(nx), pg) == True{} : Bool}, e3: {U32.is_le(nc(nx), lm) == True{} : Bool},
  hgr: {Wa.Wasm.grants(gs) == False{} : Bool}) ->
  {S.msteps(42n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K}, ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(K, ls, res, Con{0, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, List.drop(&2, Bool, gs, 1n), m}) : S.MStep}:
  +M = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +M1 = {Wa.Wasm.Memory{pg, lm, List.drop(&2, Bool, gs, 1n), m} : Wa.Wasm.Memory}
  +CF = {Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers} : List<&2, Wa.Wasm.Frame>}
  +LG = {[Wa.Wasm.Label{0n, None{}, alloc.after_grow(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}] : List<&2, Wa.Wasm.Label>}
  +Kgr = {[Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}] : List<&2, Wa.Wasm.Instr>}
  +C0 = Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K}, ls, res, stk, loc, callers, M)
  +C1 = Q.Cfg(Con{Wa.Wasm.Instr.memory_grow{}, Kgr}, LG, 1n, [U32.sub(nc(nx), pg)], [fr, nx, nc(nx)], CF, M)
  +C2 = Q.Cfg(Kgr, LG, 1n, [4294967295], [fr, nx, nc(nx)], CF, M1)
  +CE = Q.Cfg(K, ls, res, Con{0, stk}, loc, callers, M1)
  +e01 = fn.alloc.bump.grow_pre(ts, fns, hBI, K, ls, res, stk, loc, callers, pg, lm, gs, m, fr, nx, hin8, efr, ez, hin12, enx, elt, ele)
  +e12 = grow.step.refused(ts, fns, nc(nx), pg, lm, gs, m, Kgr, LG, 1n, [], [fr, nx, nc(nx)], CF, hge, e3, hgr)
  S.steps.then(35n, 7n, ts, fns, C0, C1, CE, e01, S.steps.then(1n, 6n, ts, fns, C1, C2, CE, e12, {==}))

# Steps of builtin func 3: Cir.fn.make(v0, v1, v2, v3)
# ----------------------------------------------------

def make.tail() -> List<&2, Wa.Wasm.Instr>:
  [Cr.Cir.i.get(4), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}), Wa.Wasm.Instr.local_tee{5},
   Cr.Cir.i.get(0), Wa.Wasm.Instr.store{0},
   Cr.Cir.i.get(5), Cr.Cir.i.get(1), Wa.Wasm.Instr.store{4},
   Cr.Cir.i.get(5), Cr.Cir.i.get(2), Wa.Wasm.Instr.store{8},
   Cr.Cir.i.get(5), Cr.Cir.i.get(3), Wa.Wasm.Instr.store{12},
   Cr.Cir.i.get(4)]

def make.bump_code() -> List<&2, Wa.Wasm.Instr>:
  [Wa.Wasm.Instr.call{2}, Cr.Cir.i.set(4),
   Cr.Cir.i.get(4), Cr.Cir.i.const(0), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0},
   Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}]

def fn.make.write4(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +p: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32, +c: U32,
  h0: {Wa.Wasm.inside(p, Cr.Cir.at(c), 0, 4) == True{} : Bool},
  h1: {Wa.Wasm.inside(p, Cr.Cir.at(c), 4, 4) == True{} : Bool},
  h2: {Wa.Wasm.inside(p, Cr.Cir.at(c), 8, 4) == True{} : Bool},
  h3: {Wa.Wasm.inside(p, Cr.Cir.at(c), 12, 4) == True{} : Bool}) ->
  {S.msteps(18n, ts, fns, Q.Cfg(make.tail(), [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [v0, v1, v2, v3, c, 0],
      Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers}, Wa.Wasm.Memory{p, lm, gs, m})) ==
    Q.Cfg(K, ls, res, Con{c, stk}, loc, callers, Wa.Wasm.Memory{p, lm, gs,
      Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(m, Q.at.f(c, 0n), v0), Q.at.f(c, 1n), v1), Q.at.f(c, 2n), v2), Q.at.f(c, 3n), v3)}) : S.MStep}:
  +A = Cr.Cir.at(c)
  +CF = {Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers} : List<&2, Wa.Wasm.Frame>}
  +L1 = {[Wa.Wasm.Label{1n, None{}, [], 0n}] : List<&2, Wa.Wasm.Label>}
  +LC = {[v0, v1, v2, v3, c, A] : List<&2, U32>}
  +m1 = Wa.Wasm.write32(m, Q.at.f(c, 0n), v0)
  +m2 = Wa.Wasm.write32(m1, Q.at.f(c, 1n), v1)
  +m3 = Wa.Wasm.write32(m2, Q.at.f(c, 2n), v2)
  +m4 = Wa.Wasm.write32(m3, Q.at.f(c, 3n), v3)
  +K0 = {[Cr.Cir.i.get(5), Cr.Cir.i.get(1), Wa.Wasm.Instr.store{4}, Cr.Cir.i.get(5), Cr.Cir.i.get(2), Wa.Wasm.Instr.store{8},
          Cr.Cir.i.get(5), Cr.Cir.i.get(3), Wa.Wasm.Instr.store{12}, Cr.Cir.i.get(4)] : List<&2, Wa.Wasm.Instr>}
  +K1 = {[Cr.Cir.i.get(5), Cr.Cir.i.get(2), Wa.Wasm.Instr.store{8}, Cr.Cir.i.get(5), Cr.Cir.i.get(3), Wa.Wasm.Instr.store{12}, Cr.Cir.i.get(4)] : List<&2, Wa.Wasm.Instr>}
  +K2 = {[Cr.Cir.i.get(5), Cr.Cir.i.get(3), Wa.Wasm.Instr.store{12}, Cr.Cir.i.get(4)] : List<&2, Wa.Wasm.Instr>}
  +K3 = {[Cr.Cir.i.get(4)] : List<&2, Wa.Wasm.Instr>}
  +C0 = Q.Cfg(make.tail(), L1, 1n, [], [v0, v1, v2, v3, c, 0], CF, Wa.Wasm.Memory{p, lm, gs, m})
  +C1 = Q.Cfg(Con{Wa.Wasm.Instr.store{0}, K0}, L1, 1n, [v0, A], LC, CF, Wa.Wasm.Memory{p, lm, gs, m})
  +C2 = Q.Cfg(K0, L1, 1n, [], LC, CF, Wa.Wasm.Memory{p, lm, gs, m1})
  +C3 = Q.Cfg(Con{Wa.Wasm.Instr.store{4}, K1}, L1, 1n, [v1, A], LC, CF, Wa.Wasm.Memory{p, lm, gs, m1})
  +C4 = Q.Cfg(K1, L1, 1n, [], LC, CF, Wa.Wasm.Memory{p, lm, gs, m2})
  +C5 = Q.Cfg(Con{Wa.Wasm.Instr.store{8}, K2}, L1, 1n, [v2, A], LC, CF, Wa.Wasm.Memory{p, lm, gs, m2})
  +C6 = Q.Cfg(K2, L1, 1n, [], LC, CF, Wa.Wasm.Memory{p, lm, gs, m3})
  +C7 = Q.Cfg(Con{Wa.Wasm.Instr.store{12}, K3}, L1, 1n, [v3, A], LC, CF, Wa.Wasm.Memory{p, lm, gs, m3})
  +C8 = Q.Cfg(K3, L1, 1n, [], LC, CF, Wa.Wasm.Memory{p, lm, gs, m4})
  +CE = Q.Cfg(K, ls, res, Con{c, stk}, loc, callers, Wa.Wasm.Memory{p, lm, gs, m4})
  +e12 = F.store.step(ts, fns, 0, A, v0, K0, L1, 1n, [], LC, CF, p, lm, gs, m, h0)
  +e34 = F.store.step(ts, fns, 4, A, v1, K1, L1, 1n, [], LC, CF, p, lm, gs, m1, h1)
  +e56 = F.store.step(ts, fns, 8, A, v2, K2, L1, 1n, [], LC, CF, p, lm, gs, m2, h2)
  +e78 = F.store.step(ts, fns, 12, A, v3, K3, L1, 1n, [], LC, CF, p, lm, gs, m3, h3)
  S.steps.then(5n, 13n, ts, fns, C0, C1, CE, {==},
    S.steps.then(1n, 12n, ts, fns, C1, C2, CE, e12,
      S.steps.then(2n, 10n, ts, fns, C2, C3, CE, {==},
        S.steps.then(1n, 9n, ts, fns, C3, C4, CE, e34,
          S.steps.then(2n, 7n, ts, fns, C4, C5, CE, {==},
            S.steps.then(1n, 6n, ts, fns, C5, C6, CE, e56,
              S.steps.then(2n, 4n, ts, fns, C6, C7, CE, {==},
                S.steps.then(1n, 3n, ts, fns, C7, C8, CE, e78, {==}))))))))

def fn.make.pre(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: Builtins(ts, fns),
  +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32, +fr: U32,
  hin8: {Wa.Wasm.inside(pg, 0, 8, 4) == True{} : Bool}, efr: {Y.V32(m, 8) == fr : U32}) ->
  {S.msteps(9n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{3}, K}, ls, res, Con{v3, Con{v2, Con{v1, Con{v0, stk}}}}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg([Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Cr.Cir.i.get(4), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}),
           Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Wa.Wasm.Instr.br{1}],
      [Wa.Wasm.Label{0n, None{}, make.bump_code(), 0n}, Wa.Wasm.Label{0n, None{}, make.tail(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}],
      1n, [Bool.to_u32(U32.is_zero(fr))], [v0, v1, v2, v3, fr, 0],
      Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers}, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}:
  +M = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +CF = {Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers} : List<&2, Wa.Wasm.Frame>}
  +K1 = {Con{Cr.Cir.i.set(4), Con{Cr.Cir.i.block(Con{Cr.Cir.i.block([Cr.Cir.i.get(4), Wa.Wasm.Instr.eqz{}, Wa.Wasm.Instr.br_if{0},
    Cr.Cir.i.const(0), Cr.Cir.i.get(4), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}),
    Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Wa.Wasm.Instr.br{1}]), make.bump_code()}), make.tail()}} : List<&2, Wa.Wasm.Instr>}
  +C0 = Q.Cfg(Con{Wa.Wasm.Instr.call{3}, K}, ls, res, Con{v3, Con{v2, Con{v1, Con{v0, stk}}}}, loc, callers, M)
  +C1 = Q.Cfg([Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.i32{}, Con{Cr.Cir.i.const(0), Con{Wa.Wasm.Instr.load{8}, K1}}}],
    Nil{}, 1n, Nil{}, [v0, v1, v2, v3, 0, 0], CF, M)
  +C2 = Q.Cfg(Con{Wa.Wasm.Instr.load{8}, K1}, [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [0], [v0, v1, v2, v3, 0, 0], CF, M)
  +C3 = Q.Cfg(K1, [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [fr], [v0, v1, v2, v3, 0, 0], CF, M)
  +C4 = Q.Cfg([Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Cr.Cir.i.get(4), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}),
           Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Wa.Wasm.Instr.br{1}],
      [Wa.Wasm.Label{0n, None{}, make.bump_code(), 0n}, Wa.Wasm.Label{0n, None{}, make.tail(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}],
      1n, [Bool.to_u32(U32.is_zero(fr))], [v0, v1, v2, v3, fr, 0], CF, M)
  +e01a = call.step(ts, fns, 3, 3, 2n, [Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.i32{}, Con{Cr.Cir.i.const(0), Con{Wa.Wasm.Instr.load{8}, K1}}}],
    4n, 1n, K, ls, res, Con{v3, Con{v2, Con{v1, Con{v0, stk}}}}, loc, callers, M, bi.f3(ts, fns, hBI), bi.t3(ts, fns, hBI))
  +e01 = {(%take0(stk) : {S.msteps(1n, ts, fns, C0) == Q.Cfg([Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.i32{}, Con{Cr.Cir.i.const(0), Con{Wa.Wasm.Instr.load{8}, K1}}}],
      Nil{}, 1n, Nil{}, List.append(&2, U32, List.reverse(&2, U32, Con{v3, Con{v2, Con{v1, Con{v0, _}}}}), [0, 0]), CF, M) : S.MStep};
    %drop0(stk) : {S.msteps(1n, ts, fns, C0) == Q.Cfg([Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.i32{}, Con{Cr.Cir.i.const(0), Con{Wa.Wasm.Instr.load{8}, K1}}}],
      Nil{}, 1n, Nil{}, List.append(&2, U32, List.reverse(&2, U32, Con{v3, Con{v2, Con{v1, Con{v0, List.take(&2, U32, stk, 0n)}}}}), [0, 0]),
      Con{Wa.Wasm.Frame{K, ls, res, _, loc}, callers}, M) : S.MStep};
    e01a) : {S.msteps(1n, ts, fns, C0) == C1 : S.MStep}}
  +e23 = load.step(ts, fns, 8, 0, fr, K1, [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [v0, v1, v2, v3, 0, 0], CF, pg, lm, gs, m, hin8, efr)
  S.steps.then(1n, 8n, ts, fns, C0, C1, C4, e01,
    S.steps.then(2n, 6n, ts, fns, C1, C2, C4, {==},
      S.steps.then(1n, 5n, ts, fns, C2, C3, C4, e23, {==})))

def fn.make.pop(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: Builtins(ts, fns),
  +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32, +fr: U32, +nf: U32,
  +hin8: {Wa.Wasm.inside(pg, 0, 8, 4) == True{} : Bool}, efr: {Y.V32(m, 8) == fr : U32},
  enz: {U32.is_zero(fr) == False{} : Bool},
  h0: {Wa.Wasm.inside(pg, Cr.Cir.at(fr), 0, 4) == True{} : Bool},
  +h1: {Wa.Wasm.inside(pg, Cr.Cir.at(fr), 4, 4) == True{} : Bool},
  h2: {Wa.Wasm.inside(pg, Cr.Cir.at(fr), 8, 4) == True{} : Bool},
  h3: {Wa.Wasm.inside(pg, Cr.Cir.at(fr), 12, 4) == True{} : Bool},
  enf: {Y.V32(m, U32.add(Cr.Cir.at(fr), 4)) == nf : U32}) ->
  {S.msteps(35n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{3}, K}, ls, res, Con{v3, Con{v2, Con{v1, Con{v0, stk}}}}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(K, ls, res, Con{fr, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs,
      Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(m, 8, nf), Q.at.f(fr, 0n), v0), Q.at.f(fr, 1n), v1), Q.at.f(fr, 2n), v2), Q.at.f(fr, 3n), v3)}) : S.MStep}:
  +M = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +m1 = Wa.Wasm.write32(m, 8, nf)
  +M1 = {Wa.Wasm.Memory{pg, lm, gs, m1} : Wa.Wasm.Memory}
  +CF = {Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers} : List<&2, Wa.Wasm.Frame>}
  +LM = {[Wa.Wasm.Label{0n, None{}, make.bump_code(), 0n}, Wa.Wasm.Label{0n, None{}, make.tail(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}] : List<&2, Wa.Wasm.Label>}
  +LC = {[v0, v1, v2, v3, fr, 0] : List<&2, U32>}
  +C0 = Q.Cfg(Con{Wa.Wasm.Instr.call{3}, K}, ls, res, Con{v3, Con{v2, Con{v1, Con{v0, stk}}}}, loc, callers, M)
  +C1 = Q.Cfg([Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Cr.Cir.i.get(4), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}),
           Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Wa.Wasm.Instr.br{1}], LM, 1n, [Bool.to_u32(U32.is_zero(fr))], LC, CF, M)
  +C2 = Q.Cfg([Cr.Cir.i.const(0), Cr.Cir.i.get(4), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}),
           Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Wa.Wasm.Instr.br{1}], LM, 1n, [], LC, CF, M)
  +C3 = Q.Cfg([Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Wa.Wasm.Instr.br{1}], LM, 1n, [Cr.Cir.at(fr), 0], LC, CF, M)
  +C4 = Q.Cfg([Wa.Wasm.Instr.store{8}, Wa.Wasm.Instr.br{1}], LM, 1n, [nf, 0], LC, CF, M)
  +C5 = Q.Cfg([Wa.Wasm.Instr.br{1}], LM, 1n, [], LC, CF, M1)
  +C6 = Q.Cfg(make.tail(), [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [], LC, CF, M1)
  +CE = Q.Cfg(K, ls, res, Con{fr, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs,
      Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(m1, Q.at.f(fr, 0n), v0), Q.at.f(fr, 1n), v1), Q.at.f(fr, 2n), v2), Q.at.f(fr, 3n), v3)})
  +e01 = fn.make.pre(ts, fns, hBI, K, ls, res, stk, loc, callers, pg, lm, gs, m, v0, v1, v2, v3, fr, hin8, efr)
  +e12 = br_if.skip(ts, fns, Bool.to_u32(U32.is_zero(fr)), tz.f(U32.is_zero(fr), enz), 0,
    [Cr.Cir.i.const(0), Cr.Cir.i.get(4), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}),
     Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Wa.Wasm.Instr.br{1}], LM, 1n, [], LC, CF, M)
  +e34 = load.step(ts, fns, 4, Cr.Cir.at(fr), nf, [Wa.Wasm.Instr.store{8}, Wa.Wasm.Instr.br{1}], LM, 1n, [0], LC, CF, pg, lm, gs, m, h1, enf)
  +e45 = F.store.step(ts, fns, 8, 0, nf, [Wa.Wasm.Instr.br{1}], LM, 1n, [], LC, CF, pg, lm, gs, m, hin8)
  +e6E = fn.make.write4(ts, fns, K, ls, res, stk, loc, callers, pg, lm, gs, m1, v0, v1, v2, v3, fr, h0, h1, h2, h3)
  S.steps.then(9n, 26n, ts, fns, C0, C1, CE, e01,
    S.steps.then(1n, 25n, ts, fns, C1, C2, CE, e12,
      S.steps.then(4n, 21n, ts, fns, C2, C3, CE, {==},
        S.steps.then(1n, 20n, ts, fns, C3, C4, CE, e34,
          S.steps.then(1n, 19n, ts, fns, C4, C5, CE, e45,
            S.steps.then(1n, 18n, ts, fns, C5, C6, CE, {==}, e6E))))))

# make bump branch delegates to call 2 (either returning 0 on OOM, or c != 0 and writing 4 fields)
def fn.make.bump.oom(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: Builtins(ts, fns),
  +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32, +fr: U32, +Na: Nat, +M1: Wa.Wasm.Memory,
  hin8: {Wa.Wasm.inside(pg, 0, 8, 4) == True{} : Bool}, efr: {Y.V32(m, 8) == fr : U32},
  ez: {U32.is_zero(fr) == True{} : Bool},
  ealloc: {S.msteps(Na, ts, fns, Q.Cfg(make.bump_code(), [Wa.Wasm.Label{0n, None{}, make.tail(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}],
      1n, [], [v0, v1, v2, v3, fr, 0], Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers}, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg([Cr.Cir.i.set(4), Cr.Cir.i.get(4), Cr.Cir.i.const(0), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0},
           Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}],
      [Wa.Wasm.Label{0n, None{}, make.tail(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}],
      1n, [0], [v0, v1, v2, v3, fr, 0], Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers}, M1) : S.MStep}) ->
  {S.msteps(Nat.add(10n, Nat.add(Na, 8n)), ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{3}, K}, ls, res, Con{v3, Con{v2, Con{v1, Con{v0, stk}}}}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(K, ls, res, Con{0, stk}, loc, callers, M1) : S.MStep}:
  +M = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +CF = {Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers} : List<&2, Wa.Wasm.Frame>}
  +LM = {[Wa.Wasm.Label{0n, None{}, make.bump_code(), 0n}, Wa.Wasm.Label{0n, None{}, make.tail(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}] : List<&2, Wa.Wasm.Label>}
  +LB = {[Wa.Wasm.Label{0n, None{}, make.tail(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}] : List<&2, Wa.Wasm.Label>}
  +LC = {[v0, v1, v2, v3, fr, 0] : List<&2, U32>}
  +C0 = Q.Cfg(Con{Wa.Wasm.Instr.call{3}, K}, ls, res, Con{v3, Con{v2, Con{v1, Con{v0, stk}}}}, loc, callers, M)
  +C1 = Q.Cfg([Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Cr.Cir.i.get(4), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}),
           Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Wa.Wasm.Instr.br{1}], LM, 1n, [Bool.to_u32(U32.is_zero(fr))], LC, CF, M)
  +C2 = Q.Cfg(make.bump_code(), LB, 1n, [], LC, CF, M)
  +C3 = Q.Cfg([Cr.Cir.i.set(4), Cr.Cir.i.get(4), Cr.Cir.i.const(0), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0},
           Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}], LB, 1n, [0], LC, CF, M1)
  +CE = Q.Cfg(K, ls, res, Con{0, stk}, loc, callers, M1)
  +e01 = fn.make.pre(ts, fns, hBI, K, ls, res, stk, loc, callers, pg, lm, gs, m, v0, v1, v2, v3, fr, hin8, efr)
  +e12 = br_if.take0(ts, fns, Bool.to_u32(U32.is_zero(fr)), tz.t(U32.is_zero(fr), ez),
    [Cr.Cir.i.const(0), Cr.Cir.i.get(4), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}),
     Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Wa.Wasm.Instr.br{1}], make.bump_code(), LB, 1n, LC, CF, M)
  S.steps.then(10n, Nat.add(Na, 8n), ts, fns, C0, C2, CE, S.steps.then(9n, 1n, ts, fns, C0, C1, C2, e01, e12),
    S.steps.then(Na, 8n, ts, fns, C2, C3, CE, ealloc, {==}))

def fn.make.bump.ok(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: Builtins(ts, fns),
  +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32, +fr: U32, +c: U32, +Na: Nat, +p2: U32, +gs2: List<&2, Bool>, +m1: Wa.Wasm.Bytes,
  hin8: {Wa.Wasm.inside(pg, 0, 8, 4) == True{} : Bool}, efr: {Y.V32(m, 8) == fr : U32},
  ez: {U32.is_zero(fr) == True{} : Bool}, enc: {U32.is_ne(c, 0) == True{} : Bool},
  ealloc: {S.msteps(Na, ts, fns, Q.Cfg(make.bump_code(), [Wa.Wasm.Label{0n, None{}, make.tail(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}],
      1n, [], [v0, v1, v2, v3, fr, 0], Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers}, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg([Cr.Cir.i.set(4), Cr.Cir.i.get(4), Cr.Cir.i.const(0), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0},
           Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}],
      [Wa.Wasm.Label{0n, None{}, make.tail(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}],
      1n, [c], [v0, v1, v2, v3, fr, 0], Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers}, Wa.Wasm.Memory{p2, lm, gs2, m1}) : S.MStep},
  h0: {Wa.Wasm.inside(p2, Cr.Cir.at(c), 0, 4) == True{} : Bool},
  h1: {Wa.Wasm.inside(p2, Cr.Cir.at(c), 4, 4) == True{} : Bool},
  h2: {Wa.Wasm.inside(p2, Cr.Cir.at(c), 8, 4) == True{} : Bool},
  h3: {Wa.Wasm.inside(p2, Cr.Cir.at(c), 12, 4) == True{} : Bool}) ->
  {S.msteps(Nat.add(10n, Nat.add(Na, 23n)), ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{3}, K}, ls, res, Con{v3, Con{v2, Con{v1, Con{v0, stk}}}}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(K, ls, res, Con{c, stk}, loc, callers, Wa.Wasm.Memory{p2, lm, gs2,
      Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(m1, Q.at.f(c, 0n), v0), Q.at.f(c, 1n), v1), Q.at.f(c, 2n), v2), Q.at.f(c, 3n), v3)}) : S.MStep}:
  +M = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +M1 = {Wa.Wasm.Memory{p2, lm, gs2, m1} : Wa.Wasm.Memory}
  +CF = {Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers} : List<&2, Wa.Wasm.Frame>}
  +LM = {[Wa.Wasm.Label{0n, None{}, make.bump_code(), 0n}, Wa.Wasm.Label{0n, None{}, make.tail(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}] : List<&2, Wa.Wasm.Label>}
  +LB = {[Wa.Wasm.Label{0n, None{}, make.tail(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}] : List<&2, Wa.Wasm.Label>}
  +LC = {[v0, v1, v2, v3, fr, 0] : List<&2, U32>}
  +LC2 = {[v0, v1, v2, v3, c, 0] : List<&2, U32>}
  +C0 = Q.Cfg(Con{Wa.Wasm.Instr.call{3}, K}, ls, res, Con{v3, Con{v2, Con{v1, Con{v0, stk}}}}, loc, callers, M)
  +C1 = Q.Cfg([Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Cr.Cir.i.get(4), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}),
           Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Wa.Wasm.Instr.br{1}], LM, 1n, [Bool.to_u32(U32.is_zero(fr))], LC, CF, M)
  +C2 = Q.Cfg(make.bump_code(), LB, 1n, [], LC, CF, M)
  +C3 = Q.Cfg([Cr.Cir.i.set(4), Cr.Cir.i.get(4), Cr.Cir.i.const(0), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0},
           Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}], LB, 1n, [c], LC, CF, M1)
  +C4 = Q.Cfg([Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}], LB, 1n, [Bool.to_u32(U32.is_ne(c, 0))], LC2, CF, M1)
  +C5 = Q.Cfg(make.tail(), [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, [], LC2, CF, M1)
  +CE = Q.Cfg(K, ls, res, Con{c, stk}, loc, callers, Wa.Wasm.Memory{p2, lm, gs2,
      Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(m1, Q.at.f(c, 0n), v0), Q.at.f(c, 1n), v1), Q.at.f(c, 2n), v2), Q.at.f(c, 3n), v3)})
  +e01 = fn.make.pre(ts, fns, hBI, K, ls, res, stk, loc, callers, pg, lm, gs, m, v0, v1, v2, v3, fr, hin8, efr)
  +e12 = br_if.take0(ts, fns, Bool.to_u32(U32.is_zero(fr)), tz.t(U32.is_zero(fr), ez),
    [Cr.Cir.i.const(0), Cr.Cir.i.get(4), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}),
     Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8}, Wa.Wasm.Instr.br{1}], make.bump_code(), LB, 1n, LC, CF, M)
  +e45 = br_if.take0(ts, fns, Bool.to_u32(U32.is_ne(c, 0)), tz.t(U32.is_ne(c, 0), enc),
    [Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}], make.tail(), [Wa.Wasm.Label{1n, None{}, [], 0n}], 1n, LC2, CF, M1)
  +e5E = fn.make.write4(ts, fns, K, ls, res, stk, loc, callers, p2, lm, gs2, m1, v0, v1, v2, v3, c, h0, h1, h2, h3)
  S.steps.then(10n, Nat.add(Na, 23n), ts, fns, C0, C2, CE, S.steps.then(9n, 1n, ts, fns, C0, C1, C2, e01, e12),
    S.steps.then(Na, 23n, ts, fns, C2, C3, CE, ealloc,
      S.steps.then(4n, 19n, ts, fns, C3, C4, CE, {==},
        S.steps.then(1n, 18n, ts, fns, C4, C5, CE, e45, e5E))))

# Steps of builtin func 4: Cir.fn.release(c)
# ------------------------------------------

def fn.release.ok(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: Builtins(ts, fns),
  +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +c: U32, +fr: U32,
  h0: {Wa.Wasm.inside(pg, Cr.Cir.at(c), 0, 4) == True{} : Bool},
  h1: {Wa.Wasm.inside(pg, Cr.Cir.at(c), 4, 4) == True{} : Bool},
  +hin8: {Wa.Wasm.inside(pg, 0, 8, 4) == True{} : Bool},
  efr1: {Y.V32(Wa.Wasm.write32(m, Q.at.f(c, 0n), 46), 8) == fr : U32}) ->
  {S.msteps(15n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{4}, K}, ls, res, Con{c, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(K, ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs,
      Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(m, Q.at.f(c, 0n), 46), Q.at.f(c, 1n), fr), 8, c)}) : S.MStep}:
  +A = Cr.Cir.at(c)
  +CF = {Con{Wa.Wasm.Frame{K, ls, res, stk, loc}, callers} : List<&2, Wa.Wasm.Frame>}
  +LC = {[c, A] : List<&2, U32>}
  +m1 = Wa.Wasm.write32(m, Q.at.f(c, 0n), 46)
  +m2 = Wa.Wasm.write32(m1, Q.at.f(c, 1n), fr)
  +m3 = Wa.Wasm.write32(m2, 8, c)
  +body = {[Cr.Cir.i.get(0), Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shl{}), Wa.Wasm.Instr.local_tee{1},
    Cr.Cir.i.const(46), Wa.Wasm.Instr.store{0},
    Cr.Cir.i.get(1), Cr.Cir.i.const(0), Wa.Wasm.Instr.load{8}, Wa.Wasm.Instr.store{4},
    Cr.Cir.i.const(0), Cr.Cir.i.get(0), Wa.Wasm.Instr.store{8}] : List<&2, Wa.Wasm.Instr>}
  +K1 = {[Cr.Cir.i.get(1), Cr.Cir.i.const(0), Wa.Wasm.Instr.load{8}, Wa.Wasm.Instr.store{4}, Cr.Cir.i.const(0), Cr.Cir.i.get(0), Wa.Wasm.Instr.store{8}] : List<&2, Wa.Wasm.Instr>}
  +K2 = {[Wa.Wasm.Instr.store{4}, Cr.Cir.i.const(0), Cr.Cir.i.get(0), Wa.Wasm.Instr.store{8}] : List<&2, Wa.Wasm.Instr>}
  +K3 = {[Cr.Cir.i.const(0), Cr.Cir.i.get(0), Wa.Wasm.Instr.store{8}] : List<&2, Wa.Wasm.Instr>}
  +C0 = Q.Cfg(Con{Wa.Wasm.Instr.call{4}, K}, ls, res, Con{c, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
  +C1 = Q.Cfg(body, Nil{}, 0n, Nil{}, [c, 0], CF, Wa.Wasm.Memory{pg, lm, gs, m})
  +C2 = Q.Cfg(Con{Wa.Wasm.Instr.store{0}, K1}, Nil{}, 0n, [46, A], LC, CF, Wa.Wasm.Memory{pg, lm, gs, m})
  +C3 = Q.Cfg(K1, Nil{}, 0n, [], LC, CF, Wa.Wasm.Memory{pg, lm, gs, m1})
  +C4 = Q.Cfg(Con{Wa.Wasm.Instr.load{8}, K2}, Nil{}, 0n, [0, A], LC, CF, Wa.Wasm.Memory{pg, lm, gs, m1})
  +C5 = Q.Cfg(K2, Nil{}, 0n, [fr, A], LC, CF, Wa.Wasm.Memory{pg, lm, gs, m1})
  +C6 = Q.Cfg(K3, Nil{}, 0n, [], LC, CF, Wa.Wasm.Memory{pg, lm, gs, m2})
  +C7 = Q.Cfg([Wa.Wasm.Instr.store{8}], Nil{}, 0n, [c, 0], LC, CF, Wa.Wasm.Memory{pg, lm, gs, m2})
  +C8 = Q.Cfg([], Nil{}, 0n, [], LC, CF, Wa.Wasm.Memory{pg, lm, gs, m3})
  +CE = Q.Cfg(K, ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m3})
  +e01a = call.step(ts, fns, 4, 4, 1n, body, 1n, 0n, K, ls, res, Con{c, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}, bi.f4(ts, fns, hBI), bi.t4(ts, fns, hBI))
  +e01 = {(%take0(stk) : {S.msteps(1n, ts, fns, C0) == Q.Cfg(body, Nil{}, 0n, Nil{},
      List.append(&2, U32, List.reverse(&2, U32, Con{c, _}), [0]), CF, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep};
    %drop0(stk) : {S.msteps(1n, ts, fns, C0) == Q.Cfg(body, Nil{}, 0n, Nil{},
      List.append(&2, U32, List.reverse(&2, U32, Con{c, List.take(&2, U32, stk, 0n)}), [0]),
      Con{Wa.Wasm.Frame{K, ls, res, _, loc}, callers}, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep};
    e01a) : {S.msteps(1n, ts, fns, C0) == C1 : S.MStep}}
  +e23 = F.store.step(ts, fns, 0, A, 46, K1, Nil{}, 0n, [], LC, CF, pg, lm, gs, m, h0)
  +e45 = load.step(ts, fns, 8, 0, fr, K2, Nil{}, 0n, [A], LC, CF, pg, lm, gs, m1, hin8, efr1)
  +e56 = F.store.step(ts, fns, 4, A, fr, K3, Nil{}, 0n, [], LC, CF, pg, lm, gs, m1, h1)
  +e78 = F.store.step(ts, fns, 8, 0, c, [], Nil{}, 0n, [], LC, CF, pg, lm, gs, m2, hin8)
  S.steps.then(1n, 14n, ts, fns, C0, C1, CE, e01,
    S.steps.then(5n, 9n, ts, fns, C1, C2, CE, {==},
      S.steps.then(1n, 8n, ts, fns, C2, C3, CE, e23,
        S.steps.then(2n, 6n, ts, fns, C3, C4, CE, {==},
          S.steps.then(1n, 5n, ts, fns, C4, C5, CE, e45,
            S.steps.then(1n, 4n, ts, fns, C5, C6, CE, e56,
              S.steps.then(2n, 2n, ts, fns, C6, C7, CE, {==},
                S.steps.then(1n, 1n, ts, fns, C7, C8, CE, e78, {==}))))))))

# Steps of Cir.code.consts, Cir.code.oom, Cir.code.check_oom
# ---------------------------------------------------------

def consts.steps(xs: List<&2, U32>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +M: Wa.Wasm.Memory) ->
  {S.msteps(List.length(&2, U32, xs), ts, fns, Q.Cfg(Cr.Cir.code.consts(xs, K), ls, res, stk, loc, callers, M)) ==
    Q.Cfg(K, ls, res, List.reverse.go(&2, U32, xs, stk), loc, callers, M) : S.MStep}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      consts.steps(rest, ts, fns, K, ls, res, Con{x, stk}, loc, callers, M)

# Branching out of run with status 1 (callers == Nil{})
def exit1.steps(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], 0n}] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(1n+d)) == 1n+d : Nat},
  +a: U32, +n: U32, +s: U32, +nx: U32, +on: U32, +t: U32, +nd: U32, +ad: U32, +rg: List<&2, U32>, +M: Wa.Wasm.Memory) ->
  {S.msteps(6n, ts, fns, Q.Cfg(Con{Cr.Cir.code.exit(1, d), K}, ls, 1n, [], Q.Loc(a, n, s, nx, on, t, nd, ad, rg), Nil{}, M)) ==
    S.MStep.done{[1], M} : S.MStep}:
  +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
  +L1 = Q.Loc(a, n, 1, nx, on, t, nd, ad, rg)
  +C0 = Q.Cfg(Con{Cr.Cir.code.exit(1, d), K}, ls, 1n, [], Q.Loc(a, n, s, nx, on, t, nd, ad, rg), Nil{}, M)
  +C1 = Q.Cfg([Wa.Wasm.Instr.br{U32.from_nat(1n+d)}], LS, 1n, [], L1, Nil{}, M)
  +e1E = {(%Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+d)), 1n+d, ej) :
      {S.msteps(2n, ts, fns, S.mstep.of(Wa.Wasm.step.br(List.drop(&2, Wa.Wasm.Label, LS, _), 1n, [], L1, M), Nil{})) == S.MStep.done{[1], M} : S.MStep};
      %Equal.sym(List<&2, Wa.Wasm.Label>, List.drop(&2, Wa.Wasm.Label, ls, d), [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], 0n}], hL) :
      {S.msteps(2n, ts, fns, S.mstep.of(Wa.Wasm.step.br(_, 1n, [], L1, M), Nil{})) == S.MStep.done{[1], M} : S.MStep};
      {==}) : {S.msteps(3n, ts, fns, C1) == S.MStep.done{[1], M} : S.MStep}}
  S.steps.then(3n, 3n, ts, fns, C0, C1, S.MStep.done{[1], M}, {==}, e1E)

def take.len(xs: List<&2, U32>) -> {List.take(&2, U32, xs, List.length(&2, U32, xs)) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      F.cons.cong(U32, h, h, List.take(&2, U32, t, List.length(&2, U32, t)), t, {==}, take.len(t))

def revgo.len(xs: List<&2, U32>, +acc: List<&2, U32>) ->
  {List.length(&2, U32, List.reverse.go(&2, U32, xs, acc)) == Nat.add(List.length(&2, U32, xs), List.length(&2, U32, acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(Nat, List.length(&2, U32, List.reverse.go(&2, U32, t, Con{h, acc})),
        Nat.add(List.length(&2, U32, t), 1n+List.length(&2, U32, acc)),
        1n+Nat.add(List.length(&2, U32, t), List.length(&2, U32, acc)),
        revgo.len(t, Con{h, acc}), N.add_succ_r(List.length(&2, U32, t), List.length(&2, U32, acc)))

def rev.len(+xs: List<&2, U32>) -> {List.length(&2, U32, List.reverse(&2, U32, xs)) == List.length(&2, U32, xs) : Nat}:
  Equal.trans(Nat, List.length(&2, U32, List.reverse.go(&2, U32, xs, Nil{})),
    Nat.add(List.length(&2, U32, xs), 0n), List.length(&2, U32, xs),
    revgo.len(xs, Nil{}), N.add_zero(List.length(&2, U32, xs)))

def app.nil(xs: List<&2, U32>) -> {List.append(&2, U32, xs, Nil{}) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      F.cons.cong(U32, h, h, List.append(&2, U32, t, Nil{}), t, {==}, app.nil(t))

def app.assoc(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>) ->
  {List.append(&2, U32, List.append(&2, U32, xs, ys), zs) == List.append(&2, U32, xs, List.append(&2, U32, ys, zs)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      F.cons.cong(U32, h, h, List.append(&2, U32, List.append(&2, U32, t, ys), zs), List.append(&2, U32, t, List.append(&2, U32, ys, zs)),
        {==}, app.assoc(t, ys, zs))

def revgo.app.u32(xs: List<&2, U32>, +acc: List<&2, U32>, +ys: List<&2, U32>) ->
  {List.reverse.go(&2, U32, xs, List.append(&2, U32, acc, ys)) == List.append(&2, U32, List.reverse.go(&2, U32, xs, acc), ys) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      revgo.app.u32(t, Con{h, acc}, ys)

def revgo.rev(xs: List<&2, U32>, +acc: List<&2, U32>) ->
  {List.reverse.go(&2, U32, List.reverse.go(&2, U32, xs, acc), Nil{}) == List.append(&2, U32, List.reverse.go(&2, U32, acc, Nil{}), xs) : List<&2, U32>}:
  match xs:
    case Nil{}:
      Equal.sym(List<&2, U32>, List.append(&2, U32, List.reverse.go(&2, U32, acc, Nil{}), Nil{}),
        List.reverse.go(&2, U32, acc, Nil{}), app.nil(List.reverse.go(&2, U32, acc, Nil{})))
    case Con{+h, +t}:
      Equal.trans(List<&2, U32>, List.reverse.go(&2, U32, List.reverse.go(&2, U32, t, Con{h, acc}), Nil{}),
        List.append(&2, U32, List.reverse.go(&2, U32, Con{h, acc}, Nil{}), t),
        List.append(&2, U32, List.reverse.go(&2, U32, acc, Nil{}), Con{h, t}),
        revgo.rev(t, Con{h, acc}),
        Equal.trans(List<&2, U32>,
          List.append(&2, U32, List.reverse.go(&2, U32, acc, [h]), t),
          List.append(&2, U32, List.append(&2, U32, List.reverse.go(&2, U32, acc, Nil{}), [h]), t),
          List.append(&2, U32, List.reverse.go(&2, U32, acc, Nil{}), Con{h, t}),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, t),
            List.reverse.go(&2, U32, acc, [h]), List.append(&2, U32, List.reverse.go(&2, U32, acc, Nil{}), [h]),
            revgo.app.u32(acc, Nil{}, [h])),
          app.assoc(List.reverse.go(&2, U32, acc, Nil{}), [h], t)))

def rev.rev(+xs: List<&2, U32>) -> {List.reverse(&2, U32, List.reverse(&2, U32, xs)) == xs : List<&2, U32>}:
  revgo.rev(xs, Nil{})

def drop.len(xs: List<&2, U32>) -> {List.drop(&2, U32, xs, List.length(&2, U32, xs)) == Nil{} : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, t}:
      drop.len(t)

# OOM inside a helper function: pushes oom values and returns them to caller!
def oom.func.steps(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +x: U32, +rest: List<&2, U32>, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat,
  +loc: List<&2, U32>, +cf: Wa.Wasm.Frame, +callers: List<&2, Wa.Wasm.Frame>, +M: Wa.Wasm.Memory,
  +hlen: {List.length(&2, U32, Con{x, rest}) == res : Nat},
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [Wa.Wasm.Label{res, None{}, [], 0n}] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(1n+d)) == 1n+d : Nat}) ->
  {S.msteps(Nat.add(1n, Nat.add(List.length(&2, U32, Con{x, rest}), 2n)), ts, fns,
      Q.Cfg(Con{Cr.Cir.code.oom(Con{x, rest}, d), K}, ls, res, [], loc, Con{cf, callers}, M)) ==
    S.mstep.of(Wa.Wasm.Step.done{Con{x, rest}, M}, Con{cf, callers}) : S.MStep}:
  +om = {Con{x, rest} : List<&2, U32>}
  +rm = List.reverse(&2, U32, om)
  +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
  +C0 = Q.Cfg(Con{Cr.Cir.code.oom(om, d), K}, ls, res, [], loc, Con{cf, callers}, M)
  +C1 = Q.Cfg(Cr.Cir.code.consts(om, [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}]), LS, res, [], loc, Con{cf, callers}, M)
  +C2 = Q.Cfg([Wa.Wasm.Instr.br{U32.from_nat(1n+d)}], LS, res, rm, loc, Con{cf, callers}, M)
  +C3 = Q.Cfg([], Nil{}, res, rm, loc, Con{cf, callers}, M)
  +CE = S.mstep.of(Wa.Wasm.Step.done{om, M}, Con{cf, callers})
  +elrm = Equal.trans(Nat, List.length(&2, U32, rm), List.length(&2, U32, om), res, rev.len(om), hlen)
  +etk = {(%elrm : {List.take(&2, U32, rm, _) == rm : List<&2, U32>}; take.len(rm)) : {List.take(&2, U32, rm, res) == rm : List<&2, U32>}}
  +e12 = consts.steps(om, ts, fns, [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}], LS, res, [], loc, Con{cf, callers}, M)
  +e23 = {(%Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+d)), 1n+d, ej) :
      {S.mstep.of(Wa.Wasm.step.br(List.drop(&2, Wa.Wasm.Label, LS, _), res, rm, loc, M), Con{cf, callers}) == C3 : S.MStep};
      %Equal.sym(List<&2, Wa.Wasm.Label>, List.drop(&2, Wa.Wasm.Label, ls, d), [Wa.Wasm.Label{res, None{}, [], 0n}], hL) :
      {S.mstep.of(Wa.Wasm.step.br(_, res, rm, loc, M), Con{cf, callers}) == C3 : S.MStep};
      %Equal.sym(List<&2, U32>, List.take(&2, U32, rm, res), rm, etk) :
      {Q.Cfg([], Nil{}, res, List.append(&2, U32, _, List.drop(&2, U32, rm, Nat.sub(List.length(&2, U32, rm), 0n))), loc, Con{cf, callers}, M) == C3 : S.MStep};
      %Equal.sym(Nat, Nat.sub(List.length(&2, U32, rm), 0n), List.length(&2, U32, rm), Q.sub0(List.length(&2, U32, rm))) :
      {Q.Cfg([], Nil{}, res, List.append(&2, U32, rm, List.drop(&2, U32, rm, _)), loc, Con{cf, callers}, M) == C3 : S.MStep};
      %Equal.sym(List<&2, U32>, List.drop(&2, U32, rm, List.length(&2, U32, rm)), Nil{}, drop.len(rm)) :
      {Q.Cfg([], Nil{}, res, List.append(&2, U32, rm, _), loc, Con{cf, callers}, M) == C3 : S.MStep};
      %Equal.sym(List<&2, U32>, List.append(&2, U32, rm, Nil{}), rm, app.nil(rm)) :
      {Q.Cfg([], Nil{}, res, _, loc, Con{cf, callers}, M) == C3 : S.MStep};
      {==}) : {S.msteps(1n, ts, fns, C2) == C3 : S.MStep}}
  +e3E = {(%Equal.sym(List<&2, U32>, List.take(&2, U32, rm, res), rm, etk) :
      {S.mstep.of(Wa.Wasm.Step.done{List.reverse(&2, U32, _), M}, Con{cf, callers}) == CE : S.MStep};
      %Equal.sym(List<&2, U32>, List.reverse(&2, U32, rm), om, rev.rev(om)) :
      {S.mstep.of(Wa.Wasm.Step.done{_, M}, Con{cf, callers}) == CE : S.MStep};
      {==}) : {S.msteps(1n, ts, fns, C3) == CE : S.MStep}}
  S.steps.then(1n, Nat.add(List.length(&2, U32, om), 2n), ts, fns, C0, C1, CE, {==},
    S.steps.then(List.length(&2, U32, om), 2n, ts, fns, C1, C2, CE, e12,
      S.steps.then(1n, 1n, ts, fns, C2, C3, CE, e23, e3E)))

# check_oom when local r != 0: skips straight to K (5 steps)
def check_oom.nz(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +lr: U32, +v: U32, +oom: List<&2, U32>, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat,
  +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +M: Wa.Wasm.Memory,
  eg: {List.get(&2, U32, loc, U32.to_nat(lr)) == Some{v} : Maybe<&2, U32>},
  enz: {U32.is_ne(v, 0) == True{} : Bool}) ->
  {S.msteps(5n, ts, fns, Q.Cfg(Cr.Cir.code.check_oom(lr, oom, d, K), ls, res, [], loc, callers, M)) ==
    Q.Cfg(K, ls, res, [], loc, callers, M) : S.MStep}:
  +LB = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
  +C0 = Q.Cfg(Cr.Cir.code.check_oom(lr, oom, d, K), ls, res, [], loc, callers, M)
  +C1 = Q.Cfg([Cr.Cir.i.get(lr), Cr.Cir.i.const(0), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.oom(oom, 1n+d)], LB, res, [], loc, callers, M)
  +C2 = Q.Cfg([Cr.Cir.i.const(0), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.oom(oom, 1n+d)], LB, res, [v], loc, callers, M)
  +C3 = Q.Cfg([Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.oom(oom, 1n+d)], LB, res, [Bool.to_u32(U32.is_ne(v, 0))], loc, callers, M)
  +CE = Q.Cfg(K, ls, res, [], loc, callers, M)
  +e12 = {(%Equal.sym(Maybe<&2, U32>, List.get(&2, U32, loc, U32.to_nat(lr)), Some{v}, eg) :
      {Q.Cfg([Cr.Cir.i.const(0), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.oom(oom, 1n+d)], LB, res, [Maybe.default(&2, U32, _, 0)], loc, callers, M) == C2 : S.MStep};
      {==}) : {S.msteps(1n, ts, fns, C1) == C2 : S.MStep}}
  +e3E = br_if.take0(ts, fns, Bool.to_u32(U32.is_ne(v, 0)), tz.t(U32.is_ne(v, 0), enz),
    [Cr.Cir.code.oom(oom, 1n+d)], K, ls, res, loc, callers, M)
  S.steps.then(1n, 4n, ts, fns, C0, C1, CE, {==},
    S.steps.then(1n, 3n, ts, fns, C1, C2, CE, e12,
      S.steps.then(2n, 1n, ts, fns, C2, C3, CE, {==}, e3E)))

# check_oom when local r == 0: enters Cir.code.oom(oom, 1n+d) (5 steps)
def check_oom.z(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +lr: U32, +oom: List<&2, U32>, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat,
  +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +M: Wa.Wasm.Memory,
  eg: {List.get(&2, U32, loc, U32.to_nat(lr)) == Some{0} : Maybe<&2, U32>}) ->
  {S.msteps(5n, ts, fns, Q.Cfg(Cr.Cir.code.check_oom(lr, oom, d, K), ls, res, [], loc, callers, M)) ==
    Q.Cfg([Cr.Cir.code.oom(oom, 1n+d)], Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, res, [], loc, callers, M) : S.MStep}:
  +LB = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
  +C0 = Q.Cfg(Cr.Cir.code.check_oom(lr, oom, d, K), ls, res, [], loc, callers, M)
  +C1 = Q.Cfg([Cr.Cir.i.get(lr), Cr.Cir.i.const(0), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.oom(oom, 1n+d)], LB, res, [], loc, callers, M)
  +C2 = Q.Cfg([Cr.Cir.i.const(0), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.oom(oom, 1n+d)], LB, res, [0], loc, callers, M)
  +CE = Q.Cfg([Cr.Cir.code.oom(oom, 1n+d)], LB, res, [], loc, callers, M)
  +e12 = {(%Equal.sym(Maybe<&2, U32>, List.get(&2, U32, loc, U32.to_nat(lr)), Some{0}, eg) :
      {Q.Cfg([Cr.Cir.i.const(0), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.oom(oom, 1n+d)], LB, res, [Maybe.default(&2, U32, _, 0)], loc, callers, M) == C2 : S.MStep};
      {==}) : {S.msteps(1n, ts, fns, C1) == C2 : S.MStep}}
  S.steps.then(1n, 4n, ts, fns, C0, C1, CE, {==}, S.steps.then(1n, 3n, ts, fns, C1, C2, CE, e12, {==}))

# Steps of Cir.code.grow and Cir.code.emit (used only in run, callers == Nil{})
# -----------------------------------------------------------------------------

def GR(d: Nat) -> List<&2, Wa.Wasm.Instr>:
  [Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.exit(1, 1n+(1n+d))]

def un.ok(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +v: U32, enz: {U32.is_zero(v) == False{} : Bool},
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +L: List<&2, U32>, +M: Wa.Wasm.Memory) ->
  {S.msteps(1n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, [Cr.Cir.code.exit(1, 1n+d)]},
      Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, 1n, [v], L, Nil{}, M)) == Q.Cfg(K, ls, 1n, [], L, Nil{}, M) : S.MStep}:
  br_if.take0(ts, fns, v, enz, [Cr.Cir.code.exit(1, 1n+d)], K, ls, 1n, L, Nil{}, M)

def un.fail(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +v: U32, ez: {U32.is_zero(v) == True{} : Bool},
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], 0n}] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +a: U32, +n: U32, +s: U32, +nx: U32, +on: U32, +t: U32, +nd: U32, +ad: U32, +rg: List<&2, U32>, +M: Wa.Wasm.Memory) ->
  {S.msteps(7n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, [Cr.Cir.code.exit(1, 1n+d)]},
      Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, 1n, [v], Q.Loc(a, n, s, nx, on, t, nd, ad, rg), Nil{}, M)) ==
    S.MStep.done{[1], M} : S.MStep}:
  +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
  +L = Q.Loc(a, n, s, nx, on, t, nd, ad, rg)
  +C0 = Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, [Cr.Cir.code.exit(1, 1n+d)]}, LS, 1n, [v], L, Nil{}, M)
  +C1 = Q.Cfg([Cr.Cir.code.exit(1, 1n+d)], LS, 1n, [], L, Nil{}, M)
  S.steps.then(1n, 6n, ts, fns, C0, C1, S.MStep.done{[1], M},
    br_if.skip(ts, fns, v, ez, 0, [Cr.Cir.code.exit(1, 1n+d)], LS, 1n, [], L, Nil{}, M),
    exit1.steps(ts, fns, 1n+d, [], LS, hL, ej, a, n, s, nx, on, t, nd, ad, rg, M))

def grow.skip(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +N: U32, +d: Nat, +X2: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +s: U32, +nx: U32, +on: U32, +t: U32, +ad: U32, +rg: List<&2, U32>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, e2: {U32.is_le(N, pg) == True{} : Bool}) ->
  {S.msteps(5n, ts, fns, Q.Cfg(Cr.Cir.code.grow(d, X2), ls, 1n, [], Q.Loc(a, n, s, nx, on, t, N, ad, rg), Nil{}, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(X2, ls, 1n, [], Q.Loc(a, n, s, nx, on, t, N, ad, rg), Nil{}, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}:
  +L = Q.Loc(a, n, s, nx, on, t, N, ad, rg)
  +M = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +LG = {Con{Wa.Wasm.Label{0n, None{}, X2, 0n}, ls} : List<&2, Wa.Wasm.Label>}
  +KU = Cr.Cir.code.unless([Cr.Cir.i.get(Cr.Cir.l.need()), Wa.Wasm.Instr.memory_size{}, Cr.Cir.i.op(Wa.Wasm.Op.sub{}),
    Wa.Wasm.Instr.memory_grow{}, Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.ne{})], 1n+d, [])
  +C0 = Q.Cfg(Cr.Cir.code.grow(d, X2), ls, 1n, [], L, Nil{}, M)
  +C1 = Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, KU}, LG, 1n, [Bool.to_u32(U32.is_le(N, pg))], L, Nil{}, M)
  +CE = Q.Cfg(X2, ls, 1n, [], L, Nil{}, M)
  S.steps.then(4n, 1n, ts, fns, C0, C1, CE, {==},
    br_if.take0(ts, fns, Bool.to_u32(U32.is_le(N, pg)), tz.t(U32.is_le(N, pg), e2), KU, X2, ls, 1n, L, Nil{}, M))

def grow.pre(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +N: U32, +d: Nat, +X2: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +s: U32, +nx: U32, +on: U32, +t: U32, +ad: U32, +rg: List<&2, U32>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, e2: {U32.is_le(N, pg) == False{} : Bool}) ->
  {S.msteps(9n, ts, fns, Q.Cfg(Cr.Cir.code.grow(d, X2), ls, 1n, [], Q.Loc(a, n, s, nx, on, t, N, ad, rg), Nil{}, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Con{Wa.Wasm.Instr.memory_grow{}, GR(d)}, Con{Wa.Wasm.Label{0n, None{}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, X2, 0n}, ls}},
      1n, [U32.sub(N, pg)], Q.Loc(a, n, s, nx, on, t, N, ad, rg), Nil{}, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}:
  +L = Q.Loc(a, n, s, nx, on, t, N, ad, rg)
  +M = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +LG = {Con{Wa.Wasm.Label{0n, None{}, X2, 0n}, ls} : List<&2, Wa.Wasm.Label>}
  +LU2 = {Con{Wa.Wasm.Label{0n, None{}, [], 0n}, LG} : List<&2, Wa.Wasm.Label>}
  +KU = Cr.Cir.code.unless([Cr.Cir.i.get(Cr.Cir.l.need()), Wa.Wasm.Instr.memory_size{}, Cr.Cir.i.op(Wa.Wasm.Op.sub{}),
    Wa.Wasm.Instr.memory_grow{}, Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.ne{})], 1n+d, [])
  +C0 = Q.Cfg(Cr.Cir.code.grow(d, X2), ls, 1n, [], L, Nil{}, M)
  +C1 = Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, KU}, LG, 1n, [Bool.to_u32(U32.is_le(N, pg))], L, Nil{}, M)
  +C2 = Q.Cfg(KU, LG, 1n, [], L, Nil{}, M)
  +CE = Q.Cfg(Con{Wa.Wasm.Instr.memory_grow{}, GR(d)}, LU2, 1n, [U32.sub(N, pg)], L, Nil{}, M)
  S.steps.then(4n, 5n, ts, fns, C0, C1, CE, {==},
    S.steps.then(1n, 4n, ts, fns, C1, C2, CE,
      br_if.skip(ts, fns, Bool.to_u32(U32.is_le(N, pg)), tz.f(U32.is_le(N, pg), e2), 0, KU, LG, 1n, [], L, Nil{}, M), {==}))

def grow.ok(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +N: U32, +d: Nat, +X2: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +s: U32, +nx: U32, +on: U32, +t: U32, +ad: U32, +rg: List<&2, U32>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  e2: {U32.is_le(N, pg) == False{} : Bool}, +e3: {U32.is_le(N, lm) == True{} : Bool},
  +hge: {U32.is_ge(N, pg) == True{} : Bool}, +hpg: {U32.is_ne(pg, 4294967295) == True{} : Bool},
  +hgr: {Wa.Wasm.grants(gs) == True{} : Bool}) ->
  {S.msteps(14n, ts, fns, Q.Cfg(Cr.Cir.code.grow(d, X2), ls, 1n, [], Q.Loc(a, n, s, nx, on, t, N, ad, rg), Nil{}, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(X2, ls, 1n, [], Q.Loc(a, n, s, nx, on, t, N, ad, rg), Nil{}, Wa.Wasm.Memory{N, lm, List.drop(&2, Bool, gs, 1n), m}) : S.MStep}:
  +L = Q.Loc(a, n, s, nx, on, t, N, ad, rg)
  +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +M1 = {Wa.Wasm.Memory{N, lm, List.drop(&2, Bool, gs, 1n), m} : Wa.Wasm.Memory}
  +LG = {Con{Wa.Wasm.Label{0n, None{}, X2, 0n}, ls} : List<&2, Wa.Wasm.Label>}
  +LU2 = {Con{Wa.Wasm.Label{0n, None{}, [], 0n}, LG} : List<&2, Wa.Wasm.Label>}
  +C3 = Q.Cfg(Con{Wa.Wasm.Instr.memory_grow{}, GR(d)}, LU2, 1n, [U32.sub(N, pg)], L, Nil{}, M0)
  +C4 = Q.Cfg(GR(d), LU2, 1n, [pg], L, Nil{}, M1)
  +C5 = Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, [Cr.Cir.code.exit(1, 1n+(1n+d))]}, LU2, 1n, [Bool.to_u32(U32.is_ne(pg, 4294967295))], L, Nil{}, M1)
  +C6 = Q.Cfg([], LG, 1n, [], L, Nil{}, M1)
  +C7 = Q.Cfg(X2, ls, 1n, [], L, Nil{}, M1)
  +e34 = grow.step.ok(ts, fns, N, pg, lm, gs, m, GR(d), LU2, 1n, [], L, Nil{}, hge, e3, hgr)
  +e56 = br_if.take0(ts, fns, Bool.to_u32(U32.is_ne(pg, 4294967295)), tz.t(U32.is_ne(pg, 4294967295), hpg), [Cr.Cir.code.exit(1, 1n+(1n+d))], [], LG, 1n, L, Nil{}, M1)
  S.steps.then(9n, 5n, ts, fns, Q.Cfg(Cr.Cir.code.grow(d, X2), ls, 1n, [], L, Nil{}, M0), C3, C7,
    grow.pre(ts, fns, N, d, X2, ls, a, n, s, nx, on, t, ad, rg, pg, lm, gs, m, e2),
    S.steps.then(1n, 4n, ts, fns, C3, C4, C7, e34,
      S.steps.then(2n, 2n, ts, fns, C4, C5, C7, {==}, S.steps.then(1n, 1n, ts, fns, C5, C6, C7, e56, {==}))))

def grow.fail(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +N: U32, +d: Nat, +X2: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], 0n}] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(3n+d)) == 3n+d : Nat},
  +a: U32, +n: U32, +s: U32, +nx: U32, +on: U32, +t: U32, +ad: U32, +rg: List<&2, U32>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  e2: {U32.is_le(N, pg) == False{} : Bool}, +e3: {U32.is_le(N, lm) == False{} : Bool},
  +hge: {U32.is_ge(N, pg) == True{} : Bool}) ->
  {S.msteps(19n, ts, fns, Q.Cfg(Cr.Cir.code.grow(d, X2), ls, 1n, [], Q.Loc(a, n, s, nx, on, t, N, ad, rg), Nil{}, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    S.MStep.done{[1], Wa.Wasm.Memory{pg, lm, gs, m}} : S.MStep}:
  +L = Q.Loc(a, n, s, nx, on, t, N, ad, rg)
  +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +LG = {Con{Wa.Wasm.Label{0n, None{}, X2, 0n}, ls} : List<&2, Wa.Wasm.Label>}
  +LU2 = {Con{Wa.Wasm.Label{0n, None{}, [], 0n}, LG} : List<&2, Wa.Wasm.Label>}
  +C3 = Q.Cfg(Con{Wa.Wasm.Instr.memory_grow{}, GR(d)}, LU2, 1n, [U32.sub(N, pg)], L, Nil{}, M0)
  +C4 = Q.Cfg(GR(d), LU2, 1n, [4294967295], L, Nil{}, M0)
  +C5 = Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, [Cr.Cir.code.exit(1, 1n+(1n+d))]}, LU2, 1n, [0], L, Nil{}, M0)
  +D = {S.MStep.done{[1], M0} : S.MStep}
  +e34 = grow.step.fail(ts, fns, N, pg, lm, gs, m, GR(d), LU2, 1n, [], L, Nil{}, hge, e3)
  +e5D = un.fail(ts, fns, 0, {==}, 1n+d, [], LG, hL, ej, a, n, s, nx, on, t, N, ad, rg, M0)
  S.steps.then(9n, 10n, ts, fns, Q.Cfg(Cr.Cir.code.grow(d, X2), ls, 1n, [], L, Nil{}, M0), C3, D,
    grow.pre(ts, fns, N, d, X2, ls, a, n, s, nx, on, t, ad, rg, pg, lm, gs, m, e2),
    S.steps.then(1n, 9n, ts, fns, C3, C4, D, e34, S.steps.then(2n, 7n, ts, fns, C4, C5, D, {==}, e5D)))

def grow.refused(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +N: U32, +d: Nat, +X2: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], 0n}] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(3n+d)) == 3n+d : Nat},
  +a: U32, +n: U32, +s: U32, +nx: U32, +on: U32, +t: U32, +ad: U32, +rg: List<&2, U32>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  e2: {U32.is_le(N, pg) == False{} : Bool}, +e3: {U32.is_le(N, lm) == True{} : Bool},
  +hge: {U32.is_ge(N, pg) == True{} : Bool}, +hgr: {Wa.Wasm.grants(gs) == False{} : Bool}) ->
  {S.msteps(19n, ts, fns, Q.Cfg(Cr.Cir.code.grow(d, X2), ls, 1n, [], Q.Loc(a, n, s, nx, on, t, N, ad, rg), Nil{}, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    S.MStep.done{[1], Wa.Wasm.Memory{pg, lm, List.drop(&2, Bool, gs, 1n), m}} : S.MStep}:
  +L = Q.Loc(a, n, s, nx, on, t, N, ad, rg)
  +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +M1 = {Wa.Wasm.Memory{pg, lm, List.drop(&2, Bool, gs, 1n), m} : Wa.Wasm.Memory}
  +LG = {Con{Wa.Wasm.Label{0n, None{}, X2, 0n}, ls} : List<&2, Wa.Wasm.Label>}
  +LU2 = {Con{Wa.Wasm.Label{0n, None{}, [], 0n}, LG} : List<&2, Wa.Wasm.Label>}
  +C3 = Q.Cfg(Con{Wa.Wasm.Instr.memory_grow{}, GR(d)}, LU2, 1n, [U32.sub(N, pg)], L, Nil{}, M0)
  +C4 = Q.Cfg(GR(d), LU2, 1n, [4294967295], L, Nil{}, M1)
  +C5 = Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, [Cr.Cir.code.exit(1, 1n+(1n+d))]}, LU2, 1n, [0], L, Nil{}, M1)
  +D = {S.MStep.done{[1], M1} : S.MStep}
  +e34 = grow.step.refused(ts, fns, N, pg, lm, gs, m, GR(d), LU2, 1n, [], L, Nil{}, hge, e3, hgr)
  +e5D = un.fail(ts, fns, 0, {==}, 1n+d, [], LG, hL, ej, a, n, s, nx, on, t, N, ad, rg, M1)
  S.steps.then(9n, 10n, ts, fns, Q.Cfg(Cr.Cir.code.grow(d, X2), ls, 1n, [], L, Nil{}, M0), C3, D,
    grow.pre(ts, fns, N, d, X2, ls, a, n, s, nx, on, t, ad, rg, pg, lm, gs, m, e2),
    S.steps.then(1n, 9n, ts, fns, C3, C4, D, e34, S.steps.then(2n, 7n, ts, fns, C4, C5, D, {==}, e5D)))

# Steps of Cir.code.emit(8, v, d, K)
def ex2(v: Cr.Cir.Expr, K: List<&2, Wa.Wasm.Instr>) -> List<&2, Wa.Wasm.Instr>:
  Con{Cr.Cir.i.get(Cr.Cir.l.addr()), Cr.Cir.code.expr(8, v, Con{Wa.Wasm.Instr.store8{0},
    Con{Cr.Cir.i.get(Cr.Cir.l.outn()), Con{Cr.Cir.i.const(1), Con{Cr.Cir.i.op(Wa.Wasm.Op.add{}), Con{Cr.Cir.i.set(Cr.Cir.l.outn()), K}}}}})}

def ex1(v: Cr.Cir.Expr, d: Nat, K: List<&2, Wa.Wasm.Instr>) -> List<&2, Wa.Wasm.Instr>:
  Con{Cr.Cir.i.get(Cr.Cir.l.addr()), Cr.Cir.code.need(Cr.Cir.code.grow(d, ex2(v, K)))}

def emit.E1(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +v: Cr.Cir.Expr, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +s: U32, +nx0: U32, +nx: U32, +on: U32, +t: U32, +nd: U32, +ad: U32, +rg: List<&2, U32>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hin12: {Wa.Wasm.inside(pg, 0, 12, 4) == True{} : Bool}, +enx: {Y.V32(m, 12) == nx : U32}) ->
  {S.msteps(16n, ts, fns, Q.Cfg(Cr.Cir.code.emit(8, v, d, K), ls, 1n, [], Q.Loc(a, n, s, nx0, on, t, nd, ad, rg), Nil{}, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, [Cr.Cir.code.exit(1, 1n+d)]}, Con{Wa.Wasm.Label{0n, None{}, ex1(v, d, K), 0n}, ls}, 1n,
      [U32.and(Bool.to_u32(U32.is_lt(nx, 268435456)), Bool.to_u32(U32.is_ge(eb(nx, on), on)))],
      Q.Loc(a, n, s, nx0, on, t, nd, eb(nx, on), rg), Nil{}, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}:
  +M = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +L0 = Q.Loc(a, n, s, nx0, on, t, nd, ad, rg)
  +L1 = Q.Loc(a, n, s, nx0, on, t, nd, eb(nx, on), rg)
  +LU = {Con{Wa.Wasm.Label{0n, None{}, ex1(v, d, K), 0n}, ls} : List<&2, Wa.Wasm.Label>}
  +K1 = Cr.Cir.code.at(Con{Cr.Cir.i.get(Cr.Cir.l.outn()), Con{Cr.Cir.i.op(Wa.Wasm.Op.add{}), Con{Cr.Cir.i.set(Cr.Cir.l.addr()),
    Cr.Cir.code.unless([Cr.Cir.i.const(0), Wa.Wasm.Instr.load{12}, Cr.Cir.i.const(268435456), Cr.Cir.i.op(Wa.Wasm.Op.lt_u{}),
      Cr.Cir.i.get(Cr.Cir.l.addr()), Cr.Cir.i.get(Cr.Cir.l.outn()), Cr.Cir.i.op(Wa.Wasm.Op.ge_u{}), Cr.Cir.i.op(Wa.Wasm.Op.and{})], d, ex1(v, d, K))}}})
  +K2 = {[Cr.Cir.i.const(268435456), Cr.Cir.i.op(Wa.Wasm.Op.lt_u{}), Cr.Cir.i.get(Cr.Cir.l.addr()), Cr.Cir.i.get(Cr.Cir.l.outn()),
    Cr.Cir.i.op(Wa.Wasm.Op.ge_u{}), Cr.Cir.i.op(Wa.Wasm.Op.and{}), Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.exit(1, 1n+d)] : List<&2, Wa.Wasm.Instr>}
  +C0 = Q.Cfg(Cr.Cir.code.emit(8, v, d, K), ls, 1n, [], L0, Nil{}, M)
  +C1 = Q.Cfg(Con{Wa.Wasm.Instr.load{12}, K1}, ls, 1n, [0], L0, Nil{}, M)
  +C2 = Q.Cfg(K1, ls, 1n, [nx], L0, Nil{}, M)
  +C3 = Q.Cfg(Con{Wa.Wasm.Instr.load{12}, K2}, LU, 1n, [0], L1, Nil{}, M)
  +C4 = Q.Cfg(K2, LU, 1n, [nx], L1, Nil{}, M)
  +CE = Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, [Cr.Cir.code.exit(1, 1n+d)]}, LU, 1n,
    [U32.and(Bool.to_u32(U32.is_lt(nx, 268435456)), Bool.to_u32(U32.is_ge(eb(nx, on), on)))], L1, Nil{}, M)
  +e12 = load.step(ts, fns, 12, 0, nx, K1, ls, 1n, [], L0, Nil{}, pg, lm, gs, m, hin12, enx)
  +e34 = load.step(ts, fns, 12, 0, nx, K2, LU, 1n, [], L1, Nil{}, pg, lm, gs, m, hin12, enx)
  S.steps.then(1n, 15n, ts, fns, C0, C1, CE, {==},
    S.steps.then(1n, 14n, ts, fns, C1, C2, CE, e12,
      S.steps.then(7n, 7n, ts, fns, C2, C3, CE, {==},
        S.steps.then(1n, 6n, ts, fns, C3, C4, CE, e34, {==}))))

def emit.E3(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +v: Cr.Cir.Expr, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +s: U32, +nx0: U32, +nx: U32, +on: U32, +t: U32, +nd: U32, +rg: List<&2, U32>, +M: Wa.Wasm.Memory) ->
  {S.msteps(6n, ts, fns, Q.Cfg(ex1(v, d, K), ls, 1n, [], Q.Loc(a, n, s, nx0, on, t, nd, eb(nx, on), rg), Nil{}, M)) ==
    Q.Cfg(Cr.Cir.code.grow(d, ex2(v, K)), ls, 1n, [], Q.Loc(a, n, s, nx0, on, t, nce(nx, on), eb(nx, on), rg), Nil{}, M) : S.MStep}:
  +sh = U32.shrn(eb(nx, on), 16n)
  %F.inc.add1(sh) :
    {S.msteps(6n, ts, fns, Q.Cfg(ex1(v, d, K), ls, 1n, [], Q.Loc(a, n, s, nx0, on, t, nd, eb(nx, on), rg), Nil{}, M)) ==
      Q.Cfg(Cr.Cir.code.grow(d, ex2(v, K)), ls, 1n, [], Q.Loc(a, n, s, nx0, on, t, _, eb(nx, on), rg), Nil{}, M) : S.MStep}
  {==}

def emit.E5(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +v: Cr.Cir.Expr, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +p2: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +x: U32,
  +ev: {Cr.Cir.eval.in(False{}, v, Q.St(rg, cl, fr, nx, fi, im, p2, lm, inp, ou, on)) == Some{x} : Maybe<&2, U32>},
  +R: Nat, +MX: U32, +okv: {E.ok.expr(v, R) == True{} : Bool}, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +nx0: U32, +t: U32, +nd: U32, +gs2: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI2: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hroom: N.Le(1n+U32.to_nat(eb(nx, on)), Q.PB(p2)), +hb: N.Le(Q.PB(p2), W)) ->
  {S.msteps(Nat.add(1n, Nat.add(E.cost(v), 5n)), ts, fns, Q.Cfg(ex2(v, K), ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, nd, eb(nx, on), rg), Nil{}, Wa.Wasm.Memory{p2, lm, gs2, m})) ==
    Q.Cfg(K, ls, 1n, [], Q.Loc(a, n, 2, nx0, U32.inc(on), t, nd, eb(nx, on), rg), Nil{}, Wa.Wasm.Memory{p2, lm, gs2, Wa.Wasm.write8(m, eb(nx, on), Sd.Byte.from_u32(x))}) : S.MStep}:
  +b = eb(nx, on)
  +y = Sd.Byte.from_u32(x)
  +L0 = Q.Loc(a, n, 2, nx0, on, t, nd, b, rg)
  +L1 = Q.Loc(a, n, 2, nx0, U32.add(on, 1), t, nd, b, rg)
  +M0 = {Wa.Wasm.Memory{p2, lm, gs2, m} : Wa.Wasm.Memory}
  +M1 = {Wa.Wasm.Memory{p2, lm, gs2, Wa.Wasm.write8(m, U32.add(b, 0), y)} : Wa.Wasm.Memory}
  +Ktail = {Con{Cr.Cir.i.get(Cr.Cir.l.outn()), Con{Cr.Cir.i.const(1), Con{Cr.Cir.i.op(Wa.Wasm.Op.add{}), Con{Cr.Cir.i.set(Cr.Cir.l.outn()), K}}}} : List<&2, Wa.Wasm.Instr>}
  +C0 = Q.Cfg(ex2(v, K), ls, 1n, [], L0, Nil{}, M0)
  +C1 = Q.Cfg(Cr.Cir.code.expr(8, v, Con{Wa.Wasm.Instr.store8{0}, Ktail}), ls, 1n, [b], L0, Nil{}, M0)
  +C2 = Q.Cfg(Con{Wa.Wasm.Instr.store8{0}, Ktail}, ls, 1n, [x, b], L0, Nil{}, M0)
  +C3 = Q.Cfg(Ktail, ls, 1n, [], L0, Nil{}, M1)
  +C4 = Q.Cfg(K, ls, 1n, [], L1, Nil{}, M1)
  +hloc = {({==}, ({==}, ({==}, drop0(rg)))) : E.ExprLoc(False{}, 8, a, n, rg, L0)}
  +e12 = E.sim.expr(v, False{}, 8, rg, cl, fr, nx, fi, im, p2, lm, inp, ou, on, x, ev, R, MX, okv, hR,
    ts, fns, Con{Wa.Wasm.Instr.store8{0}, Ktail}, ls, 1n, [b], P, G, a, n, L0, hloc, Nil{}, gs2, m, hI2, W, hW, hP, hG)
  +hin = Z.inside.le(p2, b, 0, 1, W, hW, Unit{},
    N.le_rw_l(1n+U32.to_nat(b), Nat.add(Nat.add(U32.to_nat(b), 0n), 1n), Q.PB(p2),
      Equal.trans(Nat, 1n+U32.to_nat(b), Nat.add(U32.to_nat(b), 1n), Nat.add(Nat.add(U32.to_nat(b), 0n), 1n),
        Z.add.comm(1n, U32.to_nat(b)), Equal.cong(Nat, Nat, z => Nat.add(z, 1n), U32.to_nat(b), Nat.add(U32.to_nat(b), 0n), Equal.sym(Nat, Nat.add(U32.to_nat(b), 0n), U32.to_nat(b), N.add_zero(U32.to_nat(b))))), hroom), hb)
  +e23 = F.store8.step(ts, fns, 0, b, x, Ktail, ls, 1n, [], L0, Nil{}, p2, lm, gs2, m, hin)
  +eq = S.steps.then(1n, Nat.add(E.cost(v), 5n), ts, fns, C0, C1, C4, {==},
    S.steps.then(E.cost(v), 5n, ts, fns, C1, C2, C4, e12,
      S.steps.then(1n, 4n, ts, fns, C2, C3, C4, e23, {==})))
  %F.inc.add1(on) :
    {S.msteps(Nat.add(1n, Nat.add(E.cost(v), 5n)), ts, fns, C0) ==
      Q.Cfg(K, ls, 1n, [], Q.Loc(a, n, 2, nx0, _, t, nd, b, rg), Nil{}, Wa.Wasm.Memory{p2, lm, gs2, Wa.Wasm.write8(m, b, y)}) : S.MStep}
  %Y.U32.add_zero(b) :
    {S.msteps(Nat.add(1n, Nat.add(E.cost(v), 5n)), ts, fns, C0) ==
      Q.Cfg(K, ls, 1n, [], L1, Nil{}, Wa.Wasm.Memory{p2, lm, gs2, Wa.Wasm.write8(m, _, y)}) : S.MStep}
  eq

# Depth helper
def dep.n(+d: Nat, +k: Nat, +MD: U32, +hk: N.Le(k, 4n), h: N.Le(Nat.add(d, 4n), U32.to_nat(MD))) ->
  {U32.to_nat(U32.from_nat(Nat.add(k, d))) == Nat.add(k, d) : Nat}:
  M.tofrom(Nat.add(k, d), MD,
    N.le_trans(Nat.add(k, d), Nat.add(d, 4n), U32.to_nat(MD),
      N.le_rw_l(Nat.add(d, k), Nat.add(k, d), Nat.add(d, 4n), Z.add.comm(d, k), N.add_mono(d, d, k, 4n, N.le_refl(d), hk)), h))
