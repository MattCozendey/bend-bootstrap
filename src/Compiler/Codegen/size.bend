# compiler: code-size and OOM-vector bounds for Codegen
# =====================================================
#
# Proves that for every book ds, Cg.compile(ds) satisfies the code-size and
# OOM-vector premises of Cir/simulation_code_size.bend (CS.OomsOk,
# CS.prog.with.size) and the function-count bound of Cir/module_valid.bend:
#   - CS.OomsOk(S.Result.funcs(C.Cg.compile(ds)))
#   - N.Le(Nat.add(CS.NS(Mc.Mach.code()), CS.NFs(S.Result.funcs(C.Cg.compile(ds)))), N.D(20n, 1n))
#   - N.Le(List.length(&2, Cr.Cir.Func, S.Result.funcs(C.Cg.compile(ds))), 8n+U32.to_nat(8000))

import Base
import ../../Book/impl.bend as Bk
import ../../Wasm/i32/impl.bend as Wa
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/heap/spec.bend as Hp
import ../need_big.bend as N
import ../Cir/instrs_round_trip.bend as I
import ../Cir/module_round_trip.bend as M
import ../Cir/simulation_numbers.bend as Z
import ../Cir/simulation_code_size.bend as CS
import ./impl.bend as C
import ./spec.bend as S
import ./proof.bend as P

# Arithmetic helpers
# ------------------

def lit_B() -> {524288 == U32{N.bit(32n, 19n)} : U32}:
  {==}

def val_B() -> {U32.to_nat(524288) == N.D(19n, 1n) : Nat}:
  %Equal.sym(U32, 524288, U32{N.bit(32n, 19n)}, lit_B()) : {U32.to_nat(_) == N.D(19n, 1n) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32{N.bit(32n, 19n)}), Word.to_nat(32n, N.bit(32n, 19n)), N.u32_to_nat(N.bit(32n, 19n))) :
    {_ == N.D(19n, 1n) : Nat}
  N.bit_val(32n, 19n, Unit{})

def le.add_l(+c: Nat, +a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(Nat.add(c, a), Nat.add(c, b)):
  N.add_mono(c, c, a, b, N.le_refl(c), h)

def u32.eq_zero_of_rel(+x: U32, c: Cmp, r: N.Rel(c, U32.to_nat(x), 0n), hz: {Cmp.is_eq(c) == True{} : Bool}) ->
  {x == 0 : U32}:
  match c:
    case LT{}:
      P.ft({x == 0 : U32}, hz)
    case GT{}:
      P.ft({x == 0 : U32}, hz)
    case EQ{}:
      Equal.trans(U32, x, U32.from_nat(U32.to_nat(x)), 0,
        Equal.sym(U32, U32.from_nat(U32.to_nat(x)), x, Z.from.to(x)),
        Equal.cong(Nat, U32, U32.from_nat, U32.to_nat(x), 0n, r))

def u32.eq_zero_of_is_zero(+x: U32, hz: {U32.is_zero(x) == True{} : Bool}) -> {x == 0 : U32}:
  u32.eq_zero_of_rel(x, U32.cmp(x, 0), N.U32.rel(x, 0), hz)

def u32.ne_zero_not_zero.of(+x: U32, b: Bool, eb: {U32.is_zero(x) == b : Bool}, h: {U32.is_ne(x, 0) == True{} : Bool}) ->
  {U32.is_zero(x) == False{} : Bool}:
  match b:
    case False{}:
      eb
    case True{}:
      +ex = u32.eq_zero_of_is_zero(x, eb)
      +h0 : {U32.is_ne(0, 0) == True{} : Bool} =
        %ex : {U32.is_ne(_, 0) == True{} : Bool}
        h
      P.ft({U32.is_zero(x) == False{} : Bool}, h0)

def u32.pos_of_rel(+x: U32, c: Cmp, r: N.Rel(c, U32.to_nat(x), 0n), hz: {Cmp.is_eq(c) == False{} : Bool}) ->
  N.Le(1n, U32.to_nat(x)):
  match c:
    case LT{}:
      Empty.absurd(N.Le(1n, U32.to_nat(x)), r)
    case EQ{}:
      P.ft(N.Le(1n, U32.to_nat(x)), Equal.sym(Bool, True{}, False{}, hz))
    case GT{}:
      r

def u32.pos_of_zero_false(+x: U32, hz: {U32.is_zero(x) == False{} : Bool}) -> N.Le(1n, U32.to_nat(x)):
  u32.pos_of_rel(x, U32.cmp(x, 0), N.U32.rel(x, 0), hz)

def word.ones(+n: Nat) -> Word(n):
  match n:
    case 0n: WNil{}
    case 1n+p: WCon{True{}, word.ones(p)}

def word.ones_not_lt.fin(b: Bool, c: Cmp, ih: {Cmp.is_lt(c) == False{} : Bool}) ->
  {Cmp.is_lt(Word.cmp.fin(True{}, b, c)) == False{} : Bool}:
  match b c:
    case _ LT{}:
      P.ft({Cmp.is_lt(Word.cmp.fin(True{}, b, LT{})) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, ih))
    case False{} EQ{}: {==}
    case True{} EQ{}: {==}
    case _ GT{}: {==}

def word.ones_not_lt(+n: Nat, +w: Word(n)) -> {Cmp.is_lt(Word.cmp(n, word.ones(n), w)) == False{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{b, +t}:
          +ih = word.ones_not_lt(p, t)
          word.ones_not_lt.fin(b, Word.cmp(p, word.ones(p), t), ih)

def u32.max_not_lt(+b: U32) -> {U32.is_lt(4294967295, b) == False{} : Bool}:
  match b:
    case U32{+w}:
      word.ones_not_lt(32n, w)

def u32.inc_not_zero.of(+a: U32, +b: U32, z: Bool, ez: {U32.is_zero(U32.inc(a)) == z : Bool},
  h: {U32.is_lt(a, b) == True{} : Bool}) -> {False{} == U32.is_zero(U32.inc(a)) : Bool}:
  match z:
    case False{}:
      Equal.sym(Bool, U32.is_zero(U32.inc(a)), False{}, ez)
    case True{}:
      +ei : {U32.inc(a) == 0 : U32} = u32.eq_zero_of_is_zero(U32.inc(a), ez)
      +ea : {a == 4294967295 : U32} =
        Equal.trans(U32, a, U32.sub(U32.inc(a), 1), 4294967295, I.U32.inc_dec(a),
          Equal.cong(U32, U32, v => U32.sub(v, 1), U32.inc(a), 0, ei))
      +h1 : {U32.is_lt(4294967295, b) == True{} : Bool} =
        %ea : {U32.is_lt(_, b) == True{} : Bool}
        h
      +h2 : {False{} == True{} : Bool} =
        Equal.trans(Bool, False{}, U32.is_lt(4294967295, b), True{},
          Equal.sym(Bool, U32.is_lt(4294967295, b), False{}, u32.max_not_lt(b)), h1)
      P.ft({False{} == U32.is_zero(U32.inc(a)) : Bool}, h2)

def u32.lt_of_rel(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), h: {Cmp.is_lt(c) == True{} : Bool}) ->
  N.Le(1n+x, y):
  match c:
    case LT{}:
      r
    case EQ{}:
      P.ft(N.Le(1n+x, y), h)
    case GT{}:
      P.ft(N.Le(1n+x, y), h)

def u32.lt_to_le_succ(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) ->
  N.Le(1n+U32.to_nat(a), U32.to_nat(b)):
  u32.lt_of_rel(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def u32.inc_of_lt(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  I.U32.inc_nat(a, u32.inc_not_zero.of(a, b, U32.is_zero(U32.inc(a)), {==}, h))

# Budget spend1 / spend.expr / spend.stmt exact accounting
# --------------------------------------------------------

def spend.nat.zero(n: Nat) -> {C.Cg.spend.nat(n, 0) == 0 : U32}:
  match n:
    case 0n: {==}
    case 1n+p: spend.nat.zero(p)

def spend.expr.zero(e: Cr.Cir.Expr) -> {C.Cg.spend.expr(e, 0) == 0 : U32}:
  match e:
    case Cr.Cir.Expr.const{_}: {==}
    case Cr.Cir.Expr.get{_}: {==}
    case Cr.Cir.Expr.op{_, a, b}:
      %Equal.sym(U32, C.Cg.spend.expr(a, 0), 0, spend.expr.zero(a)) : {C.Cg.spend1(C.Cg.spend.expr(b, _)) == 0 : U32}
      %Equal.sym(U32, C.Cg.spend.expr(b, 0), 0, spend.expr.zero(b)) : {C.Cg.spend1(_) == 0 : U32}
      {==}
    case Cr.Cir.Expr.eqz{a}:
      %Equal.sym(U32, C.Cg.spend.expr(a, 0), 0, spend.expr.zero(a)) : {C.Cg.spend1(_) == 0 : U32}
      {==}
    case Cr.Cir.Expr.field{_, c}:
      %Equal.sym(U32, C.Cg.spend.expr(c, 0), 0, spend.expr.zero(c)) : {C.Cg.spend1(_) == 0 : U32}
      {==}
    case Cr.Cir.Expr.byte{i}:
      %Equal.sym(U32, C.Cg.spend.expr(i, 0), 0, spend.expr.zero(i)) : {C.Cg.spend1(_) == 0 : U32}
      {==}
    case Cr.Cir.Expr.size{}: {==}

def spend.exprs.zero(es: List<&2, Cr.Cir.Expr>) -> {C.Cg.spend.exprs(es, 0) == 0 : U32}:
  match es:
    case Nil{}: {==}
    case Con{e, rest}:
      %Equal.sym(U32, C.Cg.spend.expr(e, 0), 0, spend.expr.zero(e)) : {C.Cg.spend.exprs(rest, _) == 0 : U32}
      spend.exprs.zero(rest)

def spend.regs.zero(rs: List<&2, Nat>) -> {C.Cg.spend.regs(rs, 0) == 0 : U32}:
  match rs:
    case Nil{}: {==}
    case Con{_, rest}: spend.regs.zero(rest)

def spend.stmt.zero(s: Cr.Cir.Stmt) -> {C.Cg.spend.stmt(s, 0) == 0 : U32}:
  match s:
    case Cr.Cir.Stmt.nop{}: {==}
    case Cr.Cir.Stmt.set{_, e}:
      %Equal.sym(U32, C.Cg.spend.expr(e, 0), 0, spend.expr.zero(e)) : {C.Cg.spend1(_) == 0 : U32}
      {==}
    case Cr.Cir.Stmt.store{_, c, v}:
      %Equal.sym(U32, C.Cg.spend.expr(c, 0), 0, spend.expr.zero(c)) : {C.Cg.spend1(C.Cg.spend.expr(v, C.Cg.spend1(_))) == 0 : U32}
      %Equal.sym(U32, C.Cg.spend.expr(v, 0), 0, spend.expr.zero(v)) : {C.Cg.spend1(_) == 0 : U32}
      {==}
    case Cr.Cir.Stmt.alloc{_}: {==}
    case Cr.Cir.Stmt.make{_, f0, f1, f2, f3}:
      %Equal.sym(U32, C.Cg.spend.expr(f0, 0), 0, spend.expr.zero(f0)) : {C.Cg.spend1(C.Cg.spend.expr(f3, C.Cg.spend.expr(f2, C.Cg.spend.expr(f1, _)))) == 0 : U32}
      %Equal.sym(U32, C.Cg.spend.expr(f1, 0), 0, spend.expr.zero(f1)) : {C.Cg.spend1(C.Cg.spend.expr(f3, C.Cg.spend.expr(f2, _))) == 0 : U32}
      %Equal.sym(U32, C.Cg.spend.expr(f2, 0), 0, spend.expr.zero(f2)) : {C.Cg.spend1(C.Cg.spend.expr(f3, _)) == 0 : U32}
      %Equal.sym(U32, C.Cg.spend.expr(f3, 0), 0, spend.expr.zero(f3)) : {C.Cg.spend1(_) == 0 : U32}
      {==}
    case Cr.Cir.Stmt.release{c}:
      %Equal.sym(U32, C.Cg.spend.expr(c, 0), 0, spend.expr.zero(c)) : {C.Cg.spend1(_) == 0 : U32}
      {==}
    case Cr.Cir.Stmt.emit{v}:
      %Equal.sym(U32, C.Cg.spend.expr(v, 0), 0, spend.expr.zero(v)) : {C.Cg.spend1(_) == 0 : U32}
      {==}
    case Cr.Cir.Stmt.seq{a, b}:
      %Equal.sym(U32, C.Cg.spend.stmt(a, 0), 0, spend.stmt.zero(a)) : {C.Cg.spend.stmt(b, _) == 0 : U32}
      spend.stmt.zero(b)
    case Cr.Cir.Stmt.if{c, t, e}:
      %Equal.sym(U32, C.Cg.spend.expr(c, 0), 0, spend.expr.zero(c)) : {C.Cg.spend1(C.Cg.spend.stmt(e, C.Cg.spend1(C.Cg.spend.stmt(t, C.Cg.spend1(_))))) == 0 : U32}
      %Equal.sym(U32, C.Cg.spend.stmt(t, 0), 0, spend.stmt.zero(t)) : {C.Cg.spend1(C.Cg.spend.stmt(e, C.Cg.spend1(_))) == 0 : U32}
      %Equal.sym(U32, C.Cg.spend.stmt(e, 0), 0, spend.stmt.zero(e)) : {C.Cg.spend1(_) == 0 : U32}
      {==}
    case Cr.Cir.Stmt.br_table{e, n}:
      %Equal.sym(U32, C.Cg.spend.expr(e, 0), 0, spend.expr.zero(e)) : {C.Cg.spend1(C.Cg.spend.nat(n, _)) == 0 : U32}
      %Equal.sym(U32, C.Cg.spend.nat(n, 0), 0, spend.nat.zero(n)) : {C.Cg.spend1(_) == 0 : U32}
      {==}
    case Cr.Cir.Stmt.arm{inner, body, _}:
      %Equal.sym(U32, C.Cg.spend.stmt(inner, 0), 0, spend.stmt.zero(inner)) : {C.Cg.spend1(C.Cg.spend.stmt(body, _)) == 0 : U32}
      %Equal.sym(U32, C.Cg.spend.stmt(body, 0), 0, spend.stmt.zero(body)) : {C.Cg.spend1(_) == 0 : U32}
      {==}
    case Cr.Cir.Stmt.switch_end{inner, other}:
      %Equal.sym(U32, C.Cg.spend.stmt(inner, 0), 0, spend.stmt.zero(inner)) : {C.Cg.spend1(C.Cg.spend.stmt(other, _)) == 0 : U32}
      %Equal.sym(U32, C.Cg.spend.stmt(other, 0), 0, spend.stmt.zero(other)) : {C.Cg.spend1(_) == 0 : U32}
      {==}
    case Cr.Cir.Stmt.while{c, body}:
      %Equal.sym(U32, C.Cg.spend.expr(c, 0), 0, spend.expr.zero(c)) : {C.Cg.spend1(C.Cg.spend1(C.Cg.spend.stmt(body, C.Cg.spend1(_)))) == 0 : U32}
      %Equal.sym(U32, C.Cg.spend.stmt(body, 0), 0, spend.stmt.zero(body)) : {C.Cg.spend1(C.Cg.spend1(_)) == 0 : U32}
      {==}
    case Cr.Cir.Stmt.call{_, args, dsts, _}:
      %Equal.sym(U32, C.Cg.spend.exprs(args, 0), 0, spend.exprs.zero(args)) : {C.Cg.spend1(C.Cg.spend.regs(dsts, C.Cg.spend1(_))) == 0 : U32}
      %Equal.sym(U32, C.Cg.spend.regs(dsts, 0), 0, spend.regs.zero(dsts)) : {C.Cg.spend1(_) == 0 : U32}
      {==}
    case Cr.Cir.Stmt.halt{_}: {==}

# Contrapositive: if f(0) == 0 and U32.is_zero(f(r)) == False, then U32.is_zero(r) == False
def nz.back.of(-f: U32 -> U32, +r: U32, z: Bool, ez: {U32.is_zero(r) == z : Bool},
  f0: {f(0) == 0 : U32}, h: {U32.is_zero(f(r)) == False{} : Bool}) -> {U32.is_zero(r) == False{} : Bool}:
  match z:
    case False{}:
      ez
    case True{}:
      +er = u32.eq_zero_of_is_zero(r, ez)
      +hf0 : {U32.is_zero(f(0)) == False{} : Bool} =
        %er : {U32.is_zero(f(_)) == False{} : Bool}
        h
      +h00 : {U32.is_zero(0) == False{} : Bool} =
        %f0 : {U32.is_zero(_) == False{} : Bool}
        hf0
      P.ft({U32.is_zero(r) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h00))

def nz.back(-f: U32 -> U32, +r: U32, f0: {f(0) == 0 : U32}, h: {U32.is_zero(f(r)) == False{} : Bool}) ->
  {U32.is_zero(r) == False{} : Bool}:
  nz.back.of(f, r, U32.is_zero(r), {==}, f0, h)

def nz.back1.of(+r: U32, z: Bool, ez: {U32.is_zero(r) == z : Bool}, h: {U32.is_zero(C.Cg.spend1(r)) == False{} : Bool}) ->
  {U32.is_zero(r) == False{} : Bool}:
  match z:
    case False{}:
      ez
    case True{}:
      +er = u32.eq_zero_of_is_zero(r, ez)
      +h0 : {U32.is_zero(C.Cg.spend1(0)) == False{} : Bool} =
        %er : {U32.is_zero(C.Cg.spend1(_)) == False{} : Bool}
        h
      P.ft({U32.is_zero(r) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h0))

def nz.back1(+r: U32, h: {U32.is_zero(C.Cg.spend1(r)) == False{} : Bool}) ->
  {U32.is_zero(r) == False{} : Bool}:
  nz.back1.of(r, U32.is_zero(r), {==}, h)

def spend1.nz.of(+r: U32, z: Bool, +ez: {U32.is_zero(r) == z : Bool}, h: {U32.is_zero(C.Cg.spend1(r)) == False{} : Bool}) ->
  {1n+U32.to_nat(C.Cg.spend1(r)) == U32.to_nat(r) : Nat}:
  match z:
    case True{}:
      +h0 : {U32.is_zero(Bool.pick(U32, True{}, 0, U32.sub(r, 1))) == False{} : Bool} =
        %ez : {U32.is_zero(Bool.pick(U32, _, 0, U32.sub(r, 1))) == False{} : Bool}
        h
      P.ft({1n+U32.to_nat(C.Cg.spend1(r)) == U32.to_nat(r) : Nat}, Equal.sym(Bool, True{}, False{}, h0))
    case False{}:
      %Equal.sym(Bool, U32.is_zero(r), False{}, ez) : {1n+U32.to_nat(Bool.pick(U32, _, 0, U32.sub(r, 1))) == U32.to_nat(r) : Nat}
      Z.dec.nat(r, u32.pos_of_zero_false(r, ez))

def spend1.nz(+r: U32, h: {U32.is_zero(C.Cg.spend1(r)) == False{} : Bool}) ->
  {1n+U32.to_nat(C.Cg.spend1(r)) == U32.to_nat(r) : Nat}:
  spend1.nz.of(r, U32.is_zero(r), {==}, h)

def add.chain(+a: Nat, +b: Nat, +c: Nat, +x: Nat, +y: Nat,
  h1: {Nat.add(a, x) == y : Nat}, h2: {Nat.add(b, y) == c : Nat}) ->
  {Nat.add(Nat.add(b, a), x) == c : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(b, a), x), Nat.add(b, Nat.add(a, x)), c,
    Z.add.assoc(b, a, x),
    Equal.trans(Nat, Nat.add(b, Nat.add(a, x)), Nat.add(b, y), c,
      Equal.cong(Nat, Nat, v => Nat.add(b, v), Nat.add(a, x), y, h1), h2))

def add.inc_r(+a: Nat, +x: Nat, +y: Nat, +z: Nat,
  h1: {1n+x == y : Nat}, h2: {Nat.add(a, y) == z : Nat}) ->
  {Nat.add(Nat.add(a, 1n), x) == z : Nat}:
  add.chain(1n, a, z, x, y, h1, h2)

def spend.nat.eq(+n: Nat, +r: U32, +h: {U32.is_zero(C.Cg.spend.nat(n, r)) == False{} : Bool}) ->
  {Nat.add(n, U32.to_nat(C.Cg.spend.nat(n, r))) == U32.to_nat(r) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +r1 = C.Cg.spend1(r)
      +h1 : {U32.is_zero(r1) == False{} : Bool} = nz.back(x => C.Cg.spend.nat(p, x), r1, spend.nat.zero(p), h)
      +ih = spend.nat.eq(p, r1, h)
      +es = spend1.nz(r, h1)
      Equal.trans(Nat, 1n+Nat.add(p, U32.to_nat(C.Cg.spend.nat(p, r1))), 1n+U32.to_nat(r1), U32.to_nat(r),
        Equal.cong(Nat, Nat, v => 1n+v, Nat.add(p, U32.to_nat(C.Cg.spend.nat(p, r1))), U32.to_nat(r1), ih), es)

def spend.expr.eq(+e: Cr.Cir.Expr, +r: U32, +h: {U32.is_zero(C.Cg.spend.expr(e, r)) == False{} : Bool}) ->
  {Nat.add(CS.NE(e), U32.to_nat(C.Cg.spend.expr(e, r))) == U32.to_nat(r) : Nat}:
  match e:
    case Cr.Cir.Expr.const{_}:
      spend1.nz(r, h)
    case Cr.Cir.Expr.get{_}:
      spend1.nz(r, h)
    case Cr.Cir.Expr.op{_, +a, +b}:
      +ra = C.Cg.spend.expr(a, r)
      +rb = C.Cg.spend.expr(b, ra)
      +hrb = nz.back1(rb, h)
      +hra = nz.back(x => C.Cg.spend.expr(b, x), ra, spend.expr.zero(b), hrb)
      +eb = add.inc_r(CS.NE(b), U32.to_nat(C.Cg.spend1(rb)), U32.to_nat(rb), U32.to_nat(ra), spend1.nz(rb, h), spend.expr.eq(b, ra, hrb))
      add.chain(Nat.add(CS.NE(b), 1n), CS.NE(a), U32.to_nat(r), U32.to_nat(C.Cg.spend1(rb)), U32.to_nat(ra), eb, spend.expr.eq(a, r, hra))
    case Cr.Cir.Expr.eqz{+a}:
      +ra = C.Cg.spend.expr(a, r)
      +hra = nz.back1(ra, h)
      add.inc_r(CS.NE(a), U32.to_nat(C.Cg.spend1(ra)), U32.to_nat(ra), U32.to_nat(r), spend1.nz(ra, h), spend.expr.eq(a, r, hra))
    case Cr.Cir.Expr.field{_, +c}:
      +rc = C.Cg.spend.expr(c, r)
      +hrc = nz.back1(rc, h)
      add.inc_r(CS.NE(c), U32.to_nat(C.Cg.spend1(rc)), U32.to_nat(rc), U32.to_nat(r), spend1.nz(rc, h), spend.expr.eq(c, r, hrc))
    case Cr.Cir.Expr.byte{+i}:
      +ri = C.Cg.spend.expr(i, r)
      +hri = nz.back1(ri, h)
      add.inc_r(CS.NE(i), U32.to_nat(C.Cg.spend1(ri)), U32.to_nat(ri), U32.to_nat(r), spend1.nz(ri, h), spend.expr.eq(i, r, hri))
    case Cr.Cir.Expr.size{}:
      spend1.nz(r, h)

def spend.exprs.eq(+es: List<&2, Cr.Cir.Expr>, +r: U32, +h: {U32.is_zero(C.Cg.spend.exprs(es, r)) == False{} : Bool}) ->
  {Nat.add(CS.NEs(es), U32.to_nat(C.Cg.spend.exprs(es, r))) == U32.to_nat(r) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      +re = C.Cg.spend.expr(e, r)
      +hre = nz.back(x => C.Cg.spend.exprs(rest, x), re, spend.exprs.zero(rest), h)
      add.chain(CS.NEs(rest), CS.NE(e), U32.to_nat(r), U32.to_nat(C.Cg.spend.exprs(rest, re)), U32.to_nat(re),
        spend.exprs.eq(rest, re, h), spend.expr.eq(e, r, hre))

def spend.regs.eq(+rs: List<&2, Nat>, +r: U32, +h: {U32.is_zero(C.Cg.spend.regs(rs, r)) == False{} : Bool}) ->
  {Nat.add(List.length(&2, Nat, rs), U32.to_nat(C.Cg.spend.regs(rs, r))) == U32.to_nat(r) : Nat}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +r1 = C.Cg.spend1(r)
      +hr1 = nz.back(x => C.Cg.spend.regs(rest, x), r1, spend.regs.zero(rest), h)
      add.chain(List.length(&2, Nat, rest), 1n, U32.to_nat(r), U32.to_nat(C.Cg.spend.regs(rest, r1)), U32.to_nat(r1),
        spend.regs.eq(rest, r1, h), spend1.nz(r, hr1))

def spend.stmt.eq(+s: Cr.Cir.Stmt, +r: U32, +h: {U32.is_zero(C.Cg.spend.stmt(s, r)) == False{} : Bool}) ->
  {Nat.add(CS.NS(s), U32.to_nat(C.Cg.spend.stmt(s, r))) == U32.to_nat(r) : Nat}:
  match s:
    case Cr.Cir.Stmt.nop{}:
      {==}
    case Cr.Cir.Stmt.set{_, +e}:
      +re = C.Cg.spend.expr(e, r)
      +hre = nz.back1(re, h)
      add.inc_r(CS.NE(e), U32.to_nat(C.Cg.spend1(re)), U32.to_nat(re), U32.to_nat(r), spend1.nz(re, h), spend.expr.eq(e, r, hre))
    case Cr.Cir.Stmt.store{_, +c, +v}:
      +rc = C.Cg.spend.expr(c, r)
      +rc1 = C.Cg.spend1(rc)
      +rv = C.Cg.spend.expr(v, rc1)
      +hrv = nz.back1(rv, h)
      +hrc1 = nz.back(x => C.Cg.spend.expr(v, x), rc1, spend.expr.zero(v), hrv)
      +hrc = nz.back1(rc, hrc1)
      +ev1 = add.inc_r(CS.NE(v), U32.to_nat(C.Cg.spend1(rv)), U32.to_nat(rv), U32.to_nat(rc1), spend1.nz(rv, h), spend.expr.eq(v, rc1, hrv))
      +ec1 = add.chain(Nat.add(CS.NE(v), 1n), 1n, U32.to_nat(rc), U32.to_nat(C.Cg.spend1(rv)), U32.to_nat(rc1), ev1, spend1.nz(rc, hrc1))
      add.chain(Nat.add(1n, Nat.add(CS.NE(v), 1n)), CS.NE(c), U32.to_nat(r), U32.to_nat(C.Cg.spend1(rv)), U32.to_nat(rc), ec1, spend.expr.eq(c, r, hrc))
    case Cr.Cir.Stmt.alloc{_}:
      spend1.nz(r, h)
    case Cr.Cir.Stmt.make{_, +f0, +f1, +f2, +f3}:
      +r0 = C.Cg.spend.expr(f0, r)
      +r1 = C.Cg.spend.expr(f1, r0)
      +r2 = C.Cg.spend.expr(f2, r1)
      +r3 = C.Cg.spend.expr(f3, r2)
      +hr3 = nz.back1(r3, h)
      +hr2 = nz.back(x => C.Cg.spend.expr(f3, x), r2, spend.expr.zero(f3), hr3)
      +hr1 = nz.back(x => C.Cg.spend.expr(f2, x), r1, spend.expr.zero(f2), hr2)
      +hr0 = nz.back(x => C.Cg.spend.expr(f1, x), r0, spend.expr.zero(f1), hr1)
      +e3 = add.inc_r(CS.NE(f3), U32.to_nat(C.Cg.spend1(r3)), U32.to_nat(r3), U32.to_nat(r2), spend1.nz(r3, h), spend.expr.eq(f3, r2, hr3))
      +e2 = add.chain(Nat.add(CS.NE(f3), 1n), CS.NE(f2), U32.to_nat(r1), U32.to_nat(C.Cg.spend1(r3)), U32.to_nat(r2), e3, spend.expr.eq(f2, r1, hr2))
      +e1 = add.chain(Nat.add(CS.NE(f2), Nat.add(CS.NE(f3), 1n)), CS.NE(f1), U32.to_nat(r0), U32.to_nat(C.Cg.spend1(r3)), U32.to_nat(r1), e2, spend.expr.eq(f1, r0, hr1))
      add.chain(Nat.add(CS.NE(f1), Nat.add(CS.NE(f2), Nat.add(CS.NE(f3), 1n))), CS.NE(f0), U32.to_nat(r), U32.to_nat(C.Cg.spend1(r3)), U32.to_nat(r0), e1, spend.expr.eq(f0, r, hr0))
    case Cr.Cir.Stmt.release{+c}:
      +rc = C.Cg.spend.expr(c, r)
      +hrc = nz.back1(rc, h)
      add.inc_r(CS.NE(c), U32.to_nat(C.Cg.spend1(rc)), U32.to_nat(rc), U32.to_nat(r), spend1.nz(rc, h), spend.expr.eq(c, r, hrc))
    case Cr.Cir.Stmt.emit{+v}:
      +r0 = C.Cg.spend1(r)
      +rv = C.Cg.spend.expr(v, r0)
      +hrv = nz.back1(rv, h)
      +hr0 = nz.back(x => C.Cg.spend.expr(v, x), r0, spend.expr.zero(v), hrv)
      +ev1 = add.inc_r(CS.NE(v), U32.to_nat(C.Cg.spend1(rv)), U32.to_nat(rv), U32.to_nat(r0), spend1.nz(rv, h), spend.expr.eq(v, r0, hrv))
      add.chain(Nat.add(CS.NE(v), 1n), 1n, U32.to_nat(r), U32.to_nat(C.Cg.spend1(rv)), U32.to_nat(r0), ev1, spend1.nz(r, hr0))
    case Cr.Cir.Stmt.seq{+a, +b}:
      +ra = C.Cg.spend.stmt(a, r)
      +hra = nz.back(x => C.Cg.spend.stmt(b, x), ra, spend.stmt.zero(b), h)
      add.chain(CS.NS(b), CS.NS(a), U32.to_nat(r), U32.to_nat(C.Cg.spend.stmt(b, ra)), U32.to_nat(ra), spend.stmt.eq(b, ra, h), spend.stmt.eq(a, r, hra))
    case Cr.Cir.Stmt.if{+c, +t, +e}:
      +rc = C.Cg.spend.expr(c, r)
      +rc1 = C.Cg.spend1(rc)
      +rt = C.Cg.spend.stmt(t, rc1)
      +rt1 = C.Cg.spend1(rt)
      +re = C.Cg.spend.stmt(e, rt1)
      +hre = nz.back1(re, h)
      +hrt1 = nz.back(x => C.Cg.spend.stmt(e, x), rt1, spend.stmt.zero(e), hre)
      +hrt = nz.back1(rt, hrt1)
      +hrc1 = nz.back(x => C.Cg.spend.stmt(t, x), rc1, spend.stmt.zero(t), hrt)
      +hrc = nz.back1(rc, hrc1)
      +et1 = add.chain(CS.NS(t), 1n, U32.to_nat(rc), U32.to_nat(rt), U32.to_nat(rc1), spend.stmt.eq(t, rc1, hrt), spend1.nz(rc, hrc1))
      +ec1 = add.chain(Nat.add(1n, CS.NS(t)), CS.NE(c), U32.to_nat(r), U32.to_nat(rt), U32.to_nat(rc), et1, spend.expr.eq(c, r, hrc))
      +ec2 = add.inc_r(Nat.add(CS.NE(c), Nat.add(1n, CS.NS(t))), U32.to_nat(rt1), U32.to_nat(rt), U32.to_nat(r), spend1.nz(rt, hrt1), ec1)
      +ec3 = add.chain(CS.NS(e), Nat.add(Nat.add(CS.NE(c), Nat.add(1n, CS.NS(t))), 1n), U32.to_nat(r), U32.to_nat(re), U32.to_nat(rt1), spend.stmt.eq(e, rt1, hre), ec2)
      add.inc_r(Nat.add(Nat.add(Nat.add(CS.NE(c), Nat.add(1n, CS.NS(t))), 1n), CS.NS(e)), U32.to_nat(C.Cg.spend1(re)), U32.to_nat(re), U32.to_nat(r), spend1.nz(re, h), ec3)
    case Cr.Cir.Stmt.br_table{+e, +n}:
      +re = C.Cg.spend.expr(e, r)
      +rn = C.Cg.spend.nat(n, re)
      +hrn = nz.back1(rn, h)
      +hre = nz.back(x => C.Cg.spend.nat(n, x), re, spend.nat.zero(n), hrn)
      +en = add.chain(n, CS.NE(e), U32.to_nat(r), U32.to_nat(rn), U32.to_nat(re), spend.nat.eq(n, re, hrn), spend.expr.eq(e, r, hre))
      add.inc_r(Nat.add(CS.NE(e), n), U32.to_nat(C.Cg.spend1(rn)), U32.to_nat(rn), U32.to_nat(r), spend1.nz(rn, h), en)
    case Cr.Cir.Stmt.arm{+inner, +body, _}:
      +ri = C.Cg.spend.stmt(inner, r)
      +rb = C.Cg.spend.stmt(body, ri)
      +hrb = nz.back1(rb, h)
      +hri = nz.back(x => C.Cg.spend.stmt(body, x), ri, spend.stmt.zero(body), hrb)
      +eb = add.chain(CS.NS(body), CS.NS(inner), U32.to_nat(r), U32.to_nat(rb), U32.to_nat(ri), spend.stmt.eq(body, ri, hrb), spend.stmt.eq(inner, r, hri))
      add.inc_r(Nat.add(CS.NS(inner), CS.NS(body)), U32.to_nat(C.Cg.spend1(rb)), U32.to_nat(rb), U32.to_nat(r), spend1.nz(rb, h), eb)
    case Cr.Cir.Stmt.switch_end{+inner, +other}:
      +ri = C.Cg.spend.stmt(inner, r)
      +ro = C.Cg.spend.stmt(other, ri)
      +hro = nz.back1(ro, h)
      +hri = nz.back(x => C.Cg.spend.stmt(other, x), ri, spend.stmt.zero(other), hro)
      +eo = add.chain(CS.NS(other), CS.NS(inner), U32.to_nat(r), U32.to_nat(ro), U32.to_nat(ri), spend.stmt.eq(other, ri, hro), spend.stmt.eq(inner, r, hri))
      add.inc_r(Nat.add(CS.NS(inner), CS.NS(other)), U32.to_nat(C.Cg.spend1(ro)), U32.to_nat(ro), U32.to_nat(r), spend1.nz(ro, h), eo)
    case Cr.Cir.Stmt.while{+c, +body}:
      +rc = C.Cg.spend.expr(c, r)
      +rc1 = C.Cg.spend1(rc)
      +rb = C.Cg.spend.stmt(body, rc1)
      +rb1 = C.Cg.spend1(rb)
      +hrb1 = nz.back1(rb1, h)
      +hrb = nz.back1(rb, hrb1)
      +hrc1 = nz.back(x => C.Cg.spend.stmt(body, x), rc1, spend.stmt.zero(body), hrb)
      +hrc = nz.back1(rc, hrc1)
      +eb1 = add.chain(CS.NS(body), 1n, U32.to_nat(rc), U32.to_nat(rb), U32.to_nat(rc1), spend.stmt.eq(body, rc1, hrb), spend1.nz(rc, hrc1))
      +ec1 = add.chain(Nat.add(1n, CS.NS(body)), CS.NE(c), U32.to_nat(r), U32.to_nat(rb), U32.to_nat(rc), eb1, spend.expr.eq(c, r, hrc))
      +ec2 = add.inc_r(Nat.add(CS.NE(c), Nat.add(1n, CS.NS(body))), U32.to_nat(rb1), U32.to_nat(rb), U32.to_nat(r), spend1.nz(rb, hrb1), ec1)
      add.inc_r(Nat.add(Nat.add(CS.NE(c), Nat.add(1n, CS.NS(body))), 1n), U32.to_nat(C.Cg.spend1(rb1)), U32.to_nat(rb1), U32.to_nat(r), spend1.nz(rb1, h), ec2)
    case Cr.Cir.Stmt.call{_, +args, +dsts, _}:
      +ra = C.Cg.spend.exprs(args, r)
      +ra1 = C.Cg.spend1(ra)
      +rd = C.Cg.spend.regs(dsts, ra1)
      +hrd = nz.back1(rd, h)
      +hra1 = nz.back(x => C.Cg.spend.regs(dsts, x), ra1, spend.regs.zero(dsts), hrd)
      +hra = nz.back1(ra, hra1)
      +ed1 = add.inc_r(List.length(&2, Nat, dsts), U32.to_nat(C.Cg.spend1(rd)), U32.to_nat(rd), U32.to_nat(ra1), spend1.nz(rd, h), spend.regs.eq(dsts, ra1, hrd))
      +ea1 = add.chain(Nat.add(List.length(&2, Nat, dsts), 1n), 1n, U32.to_nat(ra), U32.to_nat(C.Cg.spend1(rd)), U32.to_nat(ra1), ed1, spend1.nz(ra, hra1))
      add.chain(Nat.add(1n, Nat.add(List.length(&2, Nat, dsts), 1n)), CS.NEs(args), U32.to_nat(r), U32.to_nat(C.Cg.spend1(rd)), U32.to_nat(ra), ea1, spend.exprs.eq(args, r, hra))
    case Cr.Cir.Stmt.halt{_}:
      spend1.nz(r, h)

# Dispatch function unit bound
# ----------------------------

def dispatch.cases.ns(cases: List<&2, Cr.Cir.Stmt>) -> Nat:
  match cases:
    case Nil{}:
      0n
    case Con{s, rest}:
      Nat.add(CS.NS(s), 1n+dispatch.cases.ns(rest))

def switch.wrap.ns(cases: List<&2, Cr.Cir.Stmt>, +inner: Cr.Cir.Stmt, +rem: Nat) ->
  {CS.NS(Mc.M.switch.wrap(cases, inner, rem)) == Nat.add(CS.NS(inner), dispatch.cases.ns(cases)) : Nat}:
  match cases:
    case Nil{}:
      Equal.sym(Nat, Nat.add(CS.NS(inner), 0n), CS.NS(inner), N.add_zero(CS.NS(inner)))
    case Con{+s, +rest}:
      +ih = switch.wrap.ns(rest, Cr.Cir.Stmt.arm{inner, s, rem}, Nat.sub(rem, 1n))
      +e1 = Equal.trans(Nat, Nat.add(Nat.add(Nat.add(CS.NS(inner), CS.NS(s)), 1n), dispatch.cases.ns(rest)),
        Nat.add(Nat.add(CS.NS(inner), CS.NS(s)), 1n+dispatch.cases.ns(rest)),
        Nat.add(CS.NS(inner), Nat.add(CS.NS(s), 1n+dispatch.cases.ns(rest))),
        Z.add.assoc(Nat.add(CS.NS(inner), CS.NS(s)), 1n, dispatch.cases.ns(rest)),
        Z.add.assoc(CS.NS(inner), CS.NS(s), 1n+dispatch.cases.ns(rest)))
      Equal.trans(Nat, CS.NS(Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, rem}, Nat.sub(rem, 1n))),
        Nat.add(Nat.add(Nat.add(CS.NS(inner), CS.NS(s)), 1n), dispatch.cases.ns(rest)),
        Nat.add(CS.NS(inner), Nat.add(CS.NS(s), 1n+dispatch.cases.ns(rest))),
        ih, e1)

def dispatch.args.ne(ar: Nat) -> N.Le(CS.NEs(C.Cg.dispatch_args(ar)), 4n):
  match ar:
    case 0n: Unit{}
    case 1n: Unit{}
    case 2n: Unit{}
    case 3n: Unit{}
    case 4n+_: Unit{}

def dispatch.cases.len(fs: List<&2, C.Cg.Compiled>, +idx: U32) ->
  {List.length(&2, Cr.Cir.Stmt, C.Cg.dispatch_cases(fs, idx)) == List.length(&2, C.Cg.Compiled, fs) : Nat}:
  match fs:
    case Nil{}: {==}
    case Con{C.Cg.Compiled{_, _}, +rest}:
      Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Cr.Cir.Stmt, C.Cg.dispatch_cases(rest, U32.inc(idx))),
        List.length(&2, C.Cg.Compiled, rest), dispatch.cases.len(rest, U32.inc(idx)))

def dispatch.cases.bound(fs: List<&2, C.Cg.Compiled>, +idx: U32) ->
  N.Le(dispatch.cases.ns(C.Cg.dispatch_cases(fs, idx)), Nat.mul(List.length(&2, C.Cg.Compiled, fs), 10n)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{C.Cg.Compiled{_, +ar}, +rest}:
      +ha = dispatch.args.ne(ar)
      +h1 : N.Le(Nat.add(CS.NEs(C.Cg.dispatch_args(ar)), 4n), 8n) =
        N.add_mono(CS.NEs(C.Cg.dispatch_args(ar)), 4n, 4n, 4n, ha, Unit{})
      +ih = dispatch.cases.bound(rest, U32.inc(idx))
      +h2 = N.add_mono(Nat.add(CS.NEs(C.Cg.dispatch_args(ar)), 4n), 9n, 1n+dispatch.cases.ns(C.Cg.dispatch_cases(rest, U32.inc(idx))),
        1n+Nat.mul(List.length(&2, C.Cg.Compiled, rest), 10n),
        N.le_trans(Nat.add(CS.NEs(C.Cg.dispatch_args(ar)), 4n), 8n, 9n, h1, Unit{}), ih)
      +e1 : {Nat.add(9n, 1n+Nat.mul(List.length(&2, C.Cg.Compiled, rest), 10n)) == 10n+Nat.mul(List.length(&2, C.Cg.Compiled, rest), 10n) : Nat} =
        Equal.trans(Nat, Nat.add(9n, 1n+Nat.mul(List.length(&2, C.Cg.Compiled, rest), 10n)),
          1n+Nat.add(9n, Nat.mul(List.length(&2, C.Cg.Compiled, rest), 10n)),
          10n+Nat.mul(List.length(&2, C.Cg.Compiled, rest), 10n),
          N.add_succ_r(9n, Nat.mul(List.length(&2, C.Cg.Compiled, rest), 10n)), {==})
      N.le_rw_r(Nat.add(Nat.add(CS.NEs(C.Cg.dispatch_args(ar)), 4n), 1n+dispatch.cases.ns(C.Cg.dispatch_cases(rest, U32.inc(idx)))),
        Nat.add(9n, 1n+Nat.mul(List.length(&2, C.Cg.Compiled, rest), 10n)),
        10n+Nat.mul(List.length(&2, C.Cg.Compiled, rest), 10n), e1, h2)

def mul_step(+n: Nat) -> {Nat.add(n, Nat.mul(n, 10n)) == Nat.mul(n, 11n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+p:
      +ih = mul_step(p)
      +e1 = Equal.trans(Nat, Nat.add(p, 10n+Nat.mul(p, 10n)), 10n+Nat.add(p, Nat.mul(p, 10n)), 10n+Nat.mul(p, 11n),
        CS.shk(p, 10n, Nat.mul(p, 10n)), Equal.cong(Nat, Nat, v => 10n+v, Nat.add(p, Nat.mul(p, 10n)), Nat.mul(p, 11n), ih))
      Equal.cong(Nat, Nat, v => 1n+v, Nat.add(p, 10n+Nat.mul(p, 10n)), 10n+Nat.mul(p, 11n), e1)

def mul11_le_mul12(+n: Nat) -> N.Le(Nat.mul(n, 11n), Nat.mul(n, 12n)):
  match n:
    case 0n: Unit{}
    case 1n+p:
      N.le_trans(11n+Nat.mul(p, 11n), 11n+Nat.mul(p, 12n), 12n+Nat.mul(p, 12n),
        le.add_l(11n, Nat.mul(p, 11n), Nat.mul(p, 12n), mul11_le_mul12(p)),
        Z.le.add_r(11n, 12n, Nat.mul(p, 12n), Unit{}))

def make_dispatch.nf.le(+fs: List<&2, C.Cg.Compiled>) ->
  N.Le(CS.NF(C.Cg.make_dispatch(fs)), 20n+Nat.mul(List.length(&2, C.Cg.Compiled, fs), 12n)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+c, +rest}:
      +fs1 : List<&2, C.Cg.Compiled> = Con{c, rest}
      +cs = C.Cg.dispatch_cases(fs1, 8)
      +n = List.length(&2, Cr.Cir.Stmt, cs)
      +m = List.length(&2, C.Cg.Compiled, fs1)
      +en = dispatch.cases.len(fs1, 8)
      +ew = switch.wrap.ns(cs, Cr.Cir.Stmt.br_table{Mc.M.sub(Mc.M.g(0n), Mc.M.c(1)), n}, n)
      +hcs = dispatch.cases.bound(fs1, 8)
      +h1 : N.Le(Nat.add(n, dispatch.cases.ns(cs)), Nat.mul(m, 11n)) =
        N.le_rw_r(Nat.add(n, dispatch.cases.ns(cs)), Nat.add(m, Nat.mul(m, 10n)), Nat.mul(m, 11n), mul_step(m),
          N.add_mono(n, m, dispatch.cases.ns(cs), Nat.mul(m, 10n),
            N.le_rw_l(m, n, m, Equal.sym(Nat, n, m, en), N.le_refl(m)), hcs))
      +h2 : N.Le(Nat.add(Nat.add(3n, n), 1n), 4n+n) =
        N.le_rw_l(4n+n, Nat.add(3n+n, 1n), 4n+n,
          Equal.sym(Nat, Nat.add(3n+n, 1n), 4n+n, Equal.trans(Nat, Nat.add(3n+n, 1n), 1n+(3n+n), 4n+n, Z.add.comm(3n+n, 1n), {==})),
          N.le_refl(4n+n))
      +hwrap : N.Le(CS.NS(Mc.M.switch.wrap(cs, Cr.Cir.Stmt.br_table{Mc.M.sub(Mc.M.g(0n), Mc.M.c(1)), n}, n)),
        4n+Nat.mul(m, 11n)) =
        N.le_rw_l(Nat.add(Nat.add(Nat.add(3n, n), 1n), dispatch.cases.ns(cs)),
          CS.NS(Mc.M.switch.wrap(cs, Cr.Cir.Stmt.br_table{Mc.M.sub(Mc.M.g(0n), Mc.M.c(1)), n}, n)),
          4n+Nat.mul(m, 11n),
          Equal.sym(Nat, CS.NS(Mc.M.switch.wrap(cs, Cr.Cir.Stmt.br_table{Mc.M.sub(Mc.M.g(0n), Mc.M.c(1)), n}, n)),
            Nat.add(Nat.add(Nat.add(3n, n), 1n), dispatch.cases.ns(cs)), ew),
          N.le_trans(Nat.add(Nat.add(Nat.add(3n, n), 1n), dispatch.cases.ns(cs)),
            4n+Nat.add(n, dispatch.cases.ns(cs)), 4n+Nat.mul(m, 11n),
            N.le_rw_r(Nat.add(Nat.add(Nat.add(3n, n), 1n), dispatch.cases.ns(cs)),
              Nat.add(4n+n, dispatch.cases.ns(cs)), 4n+Nat.add(n, dispatch.cases.ns(cs)),
              Z.add.assoc(4n, n, dispatch.cases.ns(cs)),
              N.add_mono(Nat.add(Nat.add(3n, n), 1n), 4n+n, dispatch.cases.ns(cs), dispatch.cases.ns(cs), h2, N.le_refl(dispatch.cases.ns(cs)))),
            le.add_l(4n, Nat.add(n, dispatch.cases.ns(cs)), Nat.mul(m, 11n), h1)))
      +W = CS.NS(Mc.M.switch.wrap(cs, Cr.Cir.Stmt.br_table{Mc.M.sub(Mc.M.g(0n), Mc.M.c(1)), n}, n))
      +e_nf : {Nat.add(Nat.add(Nat.add(W, 2n), 1n), 2n) == 5n+W : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(Nat.add(W, 2n), 1n), 2n), Nat.add(Nat.add(W, 2n), 3n), 5n+W,
          Z.add.assoc(Nat.add(W, 2n), 1n, 2n),
          Equal.trans(Nat, Nat.add(Nat.add(W, 2n), 3n), Nat.add(W, 5n), 5n+W, Z.add.assoc(W, 2n, 3n), Z.add.comm(W, 5n)))
      N.le_rw_l(5n+W, Nat.add(Nat.add(Nat.add(W, 2n), 1n), 2n), 19n+Nat.mul(m, 12n),
        Equal.sym(Nat, Nat.add(Nat.add(Nat.add(W, 2n), 1n), 2n), 5n+W, e_nf),
        N.le_trans(5n+W, 9n+Nat.mul(m, 11n), 19n+Nat.mul(m, 12n),
          le.add_l(5n, W, 4n+Nat.mul(m, 11n), hwrap),
          N.add_mono(9n, 19n, Nat.mul(m, 11n), Nat.mul(m, 12n), Unit{}, mul11_le_mul12(m))))

# Loop invariant for Cg.compile_defs: units, OomsOk, function count
# -----------------------------------------------------------------

def AccSize(+L: U32, +D19: Nat, acc: C.Cg.LoopAcc) -> Data:
  match acc:
    case C.Cg.LoopAcc{+cid, +bud, _, _, _, +rev_fs, +frs}:
      Sigma<&2, &2,
        N.Le(Nat.add(CS.NFs(C.Cg.extract_funcs(rev_fs)), Nat.add(Nat.mul(List.length(&2, C.Cg.Compiled, rev_fs), 12n), U32.to_nat(bud))), D19), _ =>
      Sigma<&2, &2, CS.OomsOk(C.Cg.extract_funcs(rev_fs)), _ =>
      Sigma<&2, &2, {U32.to_nat(cid) == 1n+List.length(&2, C.Cg.Compiled, rev_fs) : Nat}, _ =>
        N.Le(U32.to_nat(cid), U32.to_nat(L))>>>

def rearrange_commit(+S: Nat, +M: Nat, +W: Nat, +b1: Nat, +b0: Nat,
  eb: {15n+Nat.add(W, b1) == b0 : Nat}) ->
  {Nat.add(Nat.add(1n+Nat.add(W, 2n), S), Nat.add(12n+M, b1)) == Nat.add(S, Nat.add(M, b0)) : Nat}:
  +e1 : {1n+Nat.add(W, 2n) == 3n+W : Nat} =
    Equal.cong(Nat, Nat, v => 1n+v, Nat.add(W, 2n), 2n+W, Z.add.comm(W, 2n))
  +e2 : {Nat.add(3n+W, S) == Nat.add(S, 3n+W) : Nat} = Z.add.comm(3n+W, S)
  +e3 : {Nat.add(Nat.add(S, 3n+W), Nat.add(12n+M, b1)) == Nat.add(S, Nat.add(3n+W, Nat.add(12n+M, b1))) : Nat} =
    Z.add.assoc(S, 3n+W, Nat.add(12n+M, b1))
  +e4 : {Nat.add(3n+W, 12n+Nat.add(M, b1)) == 15n+Nat.add(W, Nat.add(M, b1)) : Nat} =
    Equal.trans(Nat, 3n+Nat.add(W, 12n+Nat.add(M, b1)), 3n+(12n+Nat.add(W, Nat.add(M, b1))), 15n+Nat.add(W, Nat.add(M, b1)),
      Equal.cong(Nat, Nat, v => 3n+v, Nat.add(W, 12n+Nat.add(M, b1)), 12n+Nat.add(W, Nat.add(M, b1)), CS.shk(W, 12n, Nat.add(M, b1))), {==})
  +e5 : {Nat.add(W, Nat.add(M, b1)) == Nat.add(M, Nat.add(W, b1)) : Nat} =
    Equal.trans(Nat, Nat.add(W, Nat.add(M, b1)), Nat.add(Nat.add(W, M), b1), Nat.add(M, Nat.add(W, b1)),
      Equal.sym(Nat, Nat.add(Nat.add(W, M), b1), Nat.add(W, Nat.add(M, b1)), Z.add.assoc(W, M, b1)),
      Equal.trans(Nat, Nat.add(Nat.add(W, M), b1), Nat.add(Nat.add(M, W), b1), Nat.add(M, Nat.add(W, b1)),
        Equal.cong(Nat, Nat, v => Nat.add(v, b1), Nat.add(W, M), Nat.add(M, W), Z.add.comm(W, M)),
        Z.add.assoc(M, W, b1)))
  +e6 : {15n+Nat.add(M, Nat.add(W, b1)) == Nat.add(M, b0) : Nat} =
    Equal.trans(Nat, 15n+Nat.add(M, Nat.add(W, b1)), Nat.add(M, 15n+Nat.add(W, b1)), Nat.add(M, b0),
      Equal.sym(Nat, Nat.add(M, 15n+Nat.add(W, b1)), 15n+Nat.add(M, Nat.add(W, b1)), CS.shk(M, 15n, Nat.add(W, b1))),
      Equal.cong(Nat, Nat, v => Nat.add(M, v), 15n+Nat.add(W, b1), b0, eb))
  %Equal.sym(Nat, 1n+Nat.add(W, 2n), 3n+W, e1) : {Nat.add(Nat.add(_, S), Nat.add(12n+M, b1)) == Nat.add(S, Nat.add(M, b0)) : Nat}
  %Equal.sym(Nat, Nat.add(3n+W, S), Nat.add(S, 3n+W), e2) : {Nat.add(_, Nat.add(12n+M, b1)) == Nat.add(S, Nat.add(M, b0)) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(S, 3n+W), Nat.add(12n+M, b1)), Nat.add(S, Nat.add(3n+W, Nat.add(12n+M, b1))), e3) : {_ == Nat.add(S, Nat.add(M, b0)) : Nat}
  %Equal.sym(Nat, Nat.add(3n+W, 12n+Nat.add(M, b1)), 15n+Nat.add(W, Nat.add(M, b1)), e4) : {Nat.add(S, _) == Nat.add(S, Nat.add(M, b0)) : Nat}
  %Equal.sym(Nat, Nat.add(W, Nat.add(M, b1)), Nat.add(M, Nat.add(W, b1)), e5) : {Nat.add(S, 15n+_) == Nat.add(S, Nat.add(M, b0)) : Nat}
  Equal.cong(Nat, Nat, v => Nat.add(S, v), 15n+Nat.add(M, Nat.add(W, b1)), Nat.add(M, b0), e6)

def compile_def.commit.size(
  +L: U32, +D19: Nat,
  ok: Bool, +cid: U32, +bud0: U32, +bud1: U32, +seen: Mc.Img.Trie,
  +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, C.Cg.Compiled>, +frs: List<&2, Nat>,
  +k: List<&2, Word(8n)>, +info: U32, +smeta: U32, +wrapped: Cr.Cir.Stmt, +regs: Nat, +ar: Nat, +nf: Nat,
  hok: {ok == U32.is_ne(bud1, 0) && Nat.is_le(regs, 64n) && Nat.is_le(nf, C.Cg.frames()) : Bool},
  +ebud: {bud1 == C.Cg.spend.stmt(wrapped, C.Cg.spend.nat(15n, bud0)) : U32},
  +hcid: {U32.is_lt(cid, L) == True{} : Bool},
  hacc: AccSize(L, D19, C.Cg.LoopAcc{cid, bud0, seen, cg, meta, funcs, frs})
) -> AccSize(L, D19, C.Cg.compile_def.commit(ok, cid, bud0, bud1, seen, cg, meta, funcs, frs, k, info, smeta,
       Cr.Cir.Func{ar, regs, wrapped, [Mc.M.g(C.Cg.r.st(ar)), Mc.M.g(C.Cg.r.res(ar))], [0, 0]}, ar, nf)):
  match ok:
    case False{}:
      hacc
    case True{}:
      (hsz, (hoom, (ecid, hcid_le))) = hacc
      +hne : {U32.is_ne(bud1, 0) == True{} : Bool} =
        P.and.l(U32.is_ne(bud1, 0), Nat.is_le(regs, 64n),
          P.and.l(U32.is_ne(bud1, 0) && Nat.is_le(regs, 64n), Nat.is_le(nf, C.Cg.frames()),
            Equal.sym(Bool, True{}, U32.is_ne(bud1, 0) && Nat.is_le(regs, 64n) && Nat.is_le(nf, C.Cg.frames()), hok)))
      +hz1 : {U32.is_zero(bud1) == False{} : Bool} = u32.ne_zero_not_zero.of(bud1, U32.is_zero(bud1), {==}, hne)
      +hz_w : {U32.is_zero(C.Cg.spend.stmt(wrapped, C.Cg.spend.nat(15n, bud0))) == False{} : Bool} =
        %ebud : {U32.is_zero(_) == False{} : Bool}
        hz1
      +hz_15 : {U32.is_zero(C.Cg.spend.nat(15n, bud0)) == False{} : Bool} =
        nz.back(x => C.Cg.spend.stmt(wrapped, x), C.Cg.spend.nat(15n, bud0), spend.stmt.zero(wrapped), hz_w)
      +ew : {Nat.add(CS.NS(wrapped), U32.to_nat(bud1)) == U32.to_nat(C.Cg.spend.nat(15n, bud0)) : Nat} =
        %Equal.sym(U32, bud1, C.Cg.spend.stmt(wrapped, C.Cg.spend.nat(15n, bud0)), ebud) :
          {Nat.add(CS.NS(wrapped), U32.to_nat(_)) == U32.to_nat(C.Cg.spend.nat(15n, bud0)) : Nat}
        spend.stmt.eq(wrapped, C.Cg.spend.nat(15n, bud0), hz_w)
      +e15 : {15n+U32.to_nat(C.Cg.spend.nat(15n, bud0)) == U32.to_nat(bud0) : Nat} = spend.nat.eq(15n, bud0, hz_15)
      +eb : {15n+Nat.add(CS.NS(wrapped), U32.to_nat(bud1)) == U32.to_nat(bud0) : Nat} =
        Equal.trans(Nat, 15n+Nat.add(CS.NS(wrapped), U32.to_nat(bud1)), 15n+U32.to_nat(C.Cg.spend.nat(15n, bud0)), U32.to_nat(bud0),
          Equal.cong(Nat, Nat, v => 15n+v, Nat.add(CS.NS(wrapped), U32.to_nat(bud1)), U32.to_nat(C.Cg.spend.nat(15n, bud0)), ew), e15)
      +hsz1 = N.le_rw_l(
        Nat.add(CS.NFs(C.Cg.extract_funcs(funcs)), Nat.add(Nat.mul(List.length(&2, C.Cg.Compiled, funcs), 12n), U32.to_nat(bud0))),
        Nat.add(Nat.add(1n+Nat.add(CS.NS(wrapped), 2n), CS.NFs(C.Cg.extract_funcs(funcs))),
          Nat.add(12n+Nat.mul(List.length(&2, C.Cg.Compiled, funcs), 12n), U32.to_nat(bud1))),
        D19,
        Equal.sym(Nat,
          Nat.add(Nat.add(1n+Nat.add(CS.NS(wrapped), 2n), CS.NFs(C.Cg.extract_funcs(funcs))),
            Nat.add(12n+Nat.mul(List.length(&2, C.Cg.Compiled, funcs), 12n), U32.to_nat(bud1))),
          Nat.add(CS.NFs(C.Cg.extract_funcs(funcs)), Nat.add(Nat.mul(List.length(&2, C.Cg.Compiled, funcs), 12n), U32.to_nat(bud0))),
          rearrange_commit(CS.NFs(C.Cg.extract_funcs(funcs)), Nat.mul(List.length(&2, C.Cg.Compiled, funcs), 12n),
            CS.NS(wrapped), U32.to_nat(bud1), U32.to_nat(bud0), eb)),
        hsz)
      +einc = u32.inc_of_lt(cid, L, hcid)
      +ecid1 = Equal.trans(Nat, U32.to_nat(U32.inc(cid)), 1n+U32.to_nat(cid), 2n+List.length(&2, C.Cg.Compiled, funcs),
        einc, Equal.cong(Nat, Nat, v => 1n+v, U32.to_nat(cid), 1n+List.length(&2, C.Cg.Compiled, funcs), ecid))
      +hcid1 = N.le_rw_l(1n+U32.to_nat(cid), U32.to_nat(U32.inc(cid)), U32.to_nat(L),
        Equal.sym(Nat, U32.to_nat(U32.inc(cid)), 1n+U32.to_nat(cid), einc), u32.lt_to_le_succ(cid, L, hcid))
      (hsz1, ((Unit{}, hoom), (ecid1, hcid1)))

def compile_def.built.size(
  +L: U32, +D19: Nat,
  res: Maybe<&2, C.Cg.Out>, +k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +smeta: U32,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, C.Cg.Compiled>,
  +frs: List<&2, Nat>,
  hcid: {U32.is_lt(cid, L) == True{} : Bool},
  hacc: AccSize(L, D19, C.Cg.LoopAcc{cid, bud, seen, cg, meta, funcs, frs})
) -> AccSize(L, D19, C.Cg.compile_def.built(res, k, ar, qm, smeta, cid, bud, seen, cg, meta, funcs, frs)):
  match res:
    case None{}:
      hacc
    case Some{C.Cg.Out{body, +mr, +dp, _, +ue, +ul, +hnt}}:
      +wrapped = C.Cg.wrap_body(ar, ul, body)
      +bud1 = C.Cg.spend.stmt(wrapped, C.Cg.spend.nat(15n, bud))
      +info = C.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)
      +nf = C.Cg.frames.def(wrapped, frs, Nat.sub(U32.to_nat(cid), 1n))
      compile_def.commit.size(L, D19, U32.is_ne(bud1, 0) && Nat.is_le(C.Cg.nat_max(mr, C.Cg.r.first(ar)), 64n) && Nat.is_le(nf, C.Cg.frames()),
        cid, bud, bud1, seen, cg, meta, funcs, frs, k, info, smeta,
        wrapped, C.Cg.nat_max(mr, C.Cg.r.first(ar)), ar, nf, {==}, {==}, hcid, hacc)

def compile_def.sig.size(
  +L: U32, +D19: Nat,
  sr: C.Cg.SigRes, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, C.Cg.Compiled>,
  +frs: List<&2, Nat>,
  hcid: {U32.is_lt(cid, L) == True{} : Bool},
  hacc: AccSize(L, D19, C.Cg.LoopAcc{cid, bud, seen, cg, meta, funcs, frs})
) -> AccSize(L, D19, C.Cg.compile_def.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs)):
  match sr:
    case C.Cg.SigRes.bad{}:
      hacc
    case C.Cg.SigRes.any{}:
      hacc
    case C.Cg.SigRes.ok{+ar, +qm}:
      +smeta = C.Cg.pack_meta(cid, ar, qm)
      +ctx : C.Cg.Ctx = C.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, meta, consts, cg}
      compile_def.built.size(L, D19,
        C.Cg.tres.out(C.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, C.Cg.r.first(ar), C.Cg.TTask.tree{v})),
        k, ar, qm, smeta, cid, bud, seen, cg, meta, funcs, frs, hcid, hacc)

def compile_def.if.size(
  +L: U32, +D19: Nat,
  ok: Bool, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, C.Cg.Compiled>,
  +frs: List<&2, Nat>,
  hcid: {ok == True{} : Bool} -> {U32.is_lt(cid, L) == True{} : Bool},
  hacc: AccSize(L, D19, C.Cg.LoopAcc{cid, bud, seen, cg, meta, funcs, frs})
) -> AccSize(L, D19, C.Cg.compile_def.if(ok, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs)):
  match ok:
    case False{}:
      hacc
    case True{}:
      compile_def.sig.size(L, D19, C.Cg.sig.go(v, 0n, 0n, 0), k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs, hcid({==}), hacc)

def compile_def.size(
  +L: U32, +eL: {L == 8000 : U32}, +D19: Nat,
  +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, acc: C.Cg.LoopAcc,
  hacc: AccSize(L, D19, acc)
) -> AccSize(L, D19, C.Cg.compile_def(k, v, at, sz, ids, refs, rc, consts, acc)):
  match acc:
    case C.Cg.LoopAcc{+cid, +bud, +seen, +cg, +meta, +funcs, +frs}:
      +is_dup = U32.is_ne(Mc.Img.trie.find(seen, k), 0)
      +seen1 = Mc.Img.trie.add(seen, k, 1)
      +is_prim = U32.is_ne(U32.and(Mc.Img.trie.find(meta, k), 255), 0)
      +ok_size = U32.is_le(sz, 640) && U32.is_lt(cid, 8000)
      compile_def.if.size(L, D19, Bool.not(is_dup) && Bool.not(is_prim) && ok_size && C.Cg.takes_term(v),
        k, v, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs, frs,
        h =>
          %Equal.sym(U32, L, 8000, eL) : {U32.is_lt(cid, _) == True{} : Bool}
          P.and.r(U32.is_le(sz, 640), U32.is_lt(cid, 8000),
            P.and.r(Bool.not(is_dup) && Bool.not(is_prim), ok_size,
              P.and.l((Bool.not(is_dup) && Bool.not(is_prim)) && ok_size, C.Cg.takes_term(v), h))),
        hacc)

def compile_defs.size(
  +L: U32, +eL: {L == 8000 : U32}, +D19: Nat,
  ds: List<&2, Bk.Def>, es: List<&2, Mc.Img.Def>,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, +acc: C.Cg.LoopAcc,
  hacc: AccSize(L, D19, acc)
) -> AccSize(L, D19, C.Cg.compile_defs(ds, es, ids, refs, rc, consts, acc)):
  match ds es:
    case Con{Bk.Def{+k, _, +v, _}, rds} Con{Mc.Img.Def{_, +at, +upto}, res}:
      compile_defs.size(L, eL, D19, rds, res, ids, refs, rc, consts,
        C.Cg.compile_def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc),
        compile_def.size(L, eL, D19, k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc, hacc))
    case Nil{} _:
      hacc
    case Con{_, _} Nil{}:
      hacc

# List.reverse & List.append preservation for NFs, OomsOk, length
# ---------------------------------------------------------------

def nfs.app(+a: List<&2, Cr.Cir.Func>, +b: List<&2, Cr.Cir.Func>) ->
  {CS.NFs(List.append(&2, Cr.Cir.Func, a, b)) == Nat.add(CS.NFs(a), CS.NFs(b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Equal.trans(Nat, Nat.add(CS.NF(f), CS.NFs(List.append(&2, Cr.Cir.Func, rest, b))),
        Nat.add(CS.NF(f), Nat.add(CS.NFs(rest), CS.NFs(b))),
        Nat.add(Nat.add(CS.NF(f), CS.NFs(rest)), CS.NFs(b)),
        Equal.cong(Nat, Nat, v => Nat.add(CS.NF(f), v), CS.NFs(List.append(&2, Cr.Cir.Func, rest, b)), Nat.add(CS.NFs(rest), CS.NFs(b)), nfs.app(rest, b)),
        Equal.sym(Nat, Nat.add(Nat.add(CS.NF(f), CS.NFs(rest)), CS.NFs(b)), Nat.add(CS.NF(f), Nat.add(CS.NFs(rest), CS.NFs(b))), Z.add.assoc(CS.NF(f), CS.NFs(rest), CS.NFs(b))))

def ooms.app(a: List<&2, Cr.Cir.Func>, b: List<&2, Cr.Cir.Func>, ha: CS.OomsOk(a), hb: CS.OomsOk(b)) ->
  CS.OomsOk(List.append(&2, Cr.Cir.Func, a, b)):
  match a:
    case Nil{}:
      hb
    case Con{Cr.Cir.Func{_, _, _, _, _}, rest}:
      (h1, hr) = ha
      (h1, ooms.app(rest, b, hr, hb))

def rev_go.nfs(xs: List<&2, C.Cg.Compiled>, +acc: List<&2, C.Cg.Compiled>) ->
  {CS.NFs(C.Cg.extract_funcs(List.reverse.go(&2, C.Cg.Compiled, xs, acc))) ==
   Nat.add(CS.NFs(C.Cg.extract_funcs(xs)), CS.NFs(C.Cg.extract_funcs(acc))) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{C.Cg.Compiled{+f, +ar}, +rest}:
      +ih = rev_go.nfs(rest, Con{C.Cg.Compiled{f, ar}, acc})
      +e1 : {Nat.add(CS.NFs(C.Cg.extract_funcs(rest)), Nat.add(CS.NF(f), CS.NFs(C.Cg.extract_funcs(acc)))) ==
             Nat.add(Nat.add(CS.NF(f), CS.NFs(C.Cg.extract_funcs(rest))), CS.NFs(C.Cg.extract_funcs(acc))) : Nat} =
        Equal.trans(Nat, Nat.add(CS.NFs(C.Cg.extract_funcs(rest)), Nat.add(CS.NF(f), CS.NFs(C.Cg.extract_funcs(acc)))),
          Nat.add(Nat.add(CS.NFs(C.Cg.extract_funcs(rest)), CS.NF(f)), CS.NFs(C.Cg.extract_funcs(acc))),
          Nat.add(Nat.add(CS.NF(f), CS.NFs(C.Cg.extract_funcs(rest))), CS.NFs(C.Cg.extract_funcs(acc))),
          Equal.sym(Nat, Nat.add(Nat.add(CS.NFs(C.Cg.extract_funcs(rest)), CS.NF(f)), CS.NFs(C.Cg.extract_funcs(acc))),
            Nat.add(CS.NFs(C.Cg.extract_funcs(rest)), Nat.add(CS.NF(f), CS.NFs(C.Cg.extract_funcs(acc)))),
            Z.add.assoc(CS.NFs(C.Cg.extract_funcs(rest)), CS.NF(f), CS.NFs(C.Cg.extract_funcs(acc)))),
          Equal.cong(Nat, Nat, v => Nat.add(v, CS.NFs(C.Cg.extract_funcs(acc))),
            Nat.add(CS.NFs(C.Cg.extract_funcs(rest)), CS.NF(f)), Nat.add(CS.NF(f), CS.NFs(C.Cg.extract_funcs(rest))),
            Z.add.comm(CS.NFs(C.Cg.extract_funcs(rest)), CS.NF(f))))
      Equal.trans(Nat, CS.NFs(C.Cg.extract_funcs(List.reverse.go(&2, C.Cg.Compiled, rest, Con{C.Cg.Compiled{f, ar}, acc}))),
        Nat.add(CS.NFs(C.Cg.extract_funcs(rest)), Nat.add(CS.NF(f), CS.NFs(C.Cg.extract_funcs(acc)))),
        Nat.add(Nat.add(CS.NF(f), CS.NFs(C.Cg.extract_funcs(rest))), CS.NFs(C.Cg.extract_funcs(acc))), ih, e1)

def rev.nfs(+xs: List<&2, C.Cg.Compiled>) ->
  {CS.NFs(C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, xs))) == CS.NFs(C.Cg.extract_funcs(xs)) : Nat}:
  Equal.trans(Nat, CS.NFs(C.Cg.extract_funcs(List.reverse(&2, C.Cg.Compiled, xs))),
    Nat.add(CS.NFs(C.Cg.extract_funcs(xs)), 0n), CS.NFs(C.Cg.extract_funcs(xs)),
    rev_go.nfs(xs, Nil{}), N.add_zero(CS.NFs(C.Cg.extract_funcs(xs))))

def rev_go.ooms(xs: List<&2, C.Cg.Compiled>, +acc: List<&2, C.Cg.Compiled>,
  hx: CS.OomsOk(C.Cg.extract_funcs(xs)), ha: CS.OomsOk(C.Cg.extract_funcs(acc))) ->
  CS.OomsOk(C.Cg.extract_funcs(List.reverse.go(&2, C.Cg.Compiled, xs, acc))):
  match xs:
    case Nil{}:
      ha
    case Con{C.Cg.Compiled{Cr.Cir.Func{p, r, b, rt, o}, ar}, rest}:
      (h1, hr) = hx
      rev_go.ooms(rest, Con{C.Cg.Compiled{Cr.Cir.Func{p, r, b, rt, o}, ar}, acc}, hr, (h1, ha))

def rev_go.len(xs: List<&2, C.Cg.Compiled>, +acc: List<&2, C.Cg.Compiled>) ->
  {List.length(&2, C.Cg.Compiled, List.reverse.go(&2, C.Cg.Compiled, xs, acc)) ==
   Nat.add(List.length(&2, C.Cg.Compiled, xs), List.length(&2, C.Cg.Compiled, acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Nat, List.length(&2, C.Cg.Compiled, List.reverse.go(&2, C.Cg.Compiled, rest, Con{x, acc})),
        Nat.add(List.length(&2, C.Cg.Compiled, rest), 1n+List.length(&2, C.Cg.Compiled, acc)),
        1n+Nat.add(List.length(&2, C.Cg.Compiled, rest), List.length(&2, C.Cg.Compiled, acc)),
        rev_go.len(rest, Con{x, acc}), N.add_succ_r(List.length(&2, C.Cg.Compiled, rest), List.length(&2, C.Cg.Compiled, acc)))

def rev.len(+xs: List<&2, C.Cg.Compiled>) ->
  {List.length(&2, C.Cg.Compiled, List.reverse(&2, C.Cg.Compiled, xs)) == List.length(&2, C.Cg.Compiled, xs) : Nat}:
  Equal.trans(Nat, List.length(&2, C.Cg.Compiled, List.reverse(&2, C.Cg.Compiled, xs)),
    Nat.add(List.length(&2, C.Cg.Compiled, xs), 0n), List.length(&2, C.Cg.Compiled, xs),
    rev_go.len(xs, Nil{}), N.add_zero(List.length(&2, C.Cg.Compiled, xs)))

def extract.len(fs: List<&2, C.Cg.Compiled>) ->
  {List.length(&2, Cr.Cir.Func, C.Cg.extract_funcs(fs)) == List.length(&2, C.Cg.Compiled, fs) : Nat}:
  match fs:
    case Nil{}: {==}
    case Con{C.Cg.Compiled{_, _}, +rest}:
      Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Cr.Cir.Func, C.Cg.extract_funcs(rest)),
        List.length(&2, C.Cg.Compiled, rest), extract.len(rest))

# Core machine OomsOk & NF bound
# ------------------------------

def core.ooms() -> CS.OomsOk(Mc.Mach.funcs.core()):
  (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{})))))))

def dispatch.ooms.cons(fs: List<&2, C.Cg.Compiled>, rest: List<&2, Cr.Cir.Func>, hr: CS.OomsOk(rest)) ->
  CS.OomsOk(Con{C.Cg.make_dispatch(fs), rest}):
  match fs:
    case Nil{}: (Unit{}, hr)
    case Con{_, _}: (Unit{}, hr)

def core.nodes() -> N.Le(Nat.add(CS.NS(Mc.Mach.code()), CS.NFs(Mc.Mach.funcs.core())), N.D(16n, 1n)):
  Unit{}

# at an abstract x, so that a use at a power of 2 does not expand it in unary
def D.one(+x: Nat) -> {Nat.double(x) == N.D(1n, x) : Nat}:
  {==}

def le_d16_20_d19() -> N.Le(Nat.add(N.D(16n, 1n), 20n), N.D(19n, 1n)):
  +h20 : N.Le(20n, N.D(16n, 1n)) =
    N.le_trans(20n, N.D(5n, 1n), N.D(16n, 1n), Unit{},
      N.le_rw_r(N.D(5n, 1n), N.D(11n, N.D(5n, 1n)), N.D(16n, 1n), N.D_add(11n, 5n, 16n, 1n, {==}), CS.D.ge(11n, N.D(5n, 1n))))
  +h17 = N.le_rw_r(Nat.add(N.D(16n, 1n), 20n), Nat.add(N.D(16n, 1n), N.D(16n, 1n)), N.D(17n, 1n),
    Equal.trans(Nat, Nat.add(N.D(16n, 1n), N.D(16n, 1n)), N.D(1n, N.D(16n, 1n)), N.D(17n, 1n),
      Equal.trans(Nat, Nat.add(N.D(16n, 1n), N.D(16n, 1n)), Nat.double(N.D(16n, 1n)), N.D(1n, N.D(16n, 1n)),
        CS.add.self(N.D(16n, 1n)), D.one(N.D(16n, 1n))),
      N.D_add(1n, 16n, 17n, 1n, {==})),
    N.add_mono(N.D(16n, 1n), N.D(16n, 1n), 20n, N.D(16n, 1n), N.le_refl(N.D(16n, 1n)), h20))
  N.le_trans(Nat.add(N.D(16n, 1n), 20n), N.D(17n, 1n), N.D(19n, 1n), h17,
    N.le_rw_r(N.D(17n, 1n), N.D(2n, N.D(17n, 1n)), N.D(19n, 1n), N.D_add(2n, 17n, 19n, 1n, {==}), CS.D.ge(2n, N.D(17n, 1n))))

# at an abstract x, so no conversion expands D(19n, 1n)
def double.D1(+x: Nat) -> {Nat.double(x) == N.D(1n, x) : Nat}:
  {==}

def add20.assoc(+a: Nat, +x: Nat) -> {Nat.add(20n, Nat.add(a, x)) == Nat.add(20n+a, x) : Nat}:
  Equal.sym(Nat, Nat.add(Nat.add(20n, a), x), Nat.add(20n, Nat.add(a, x)), Z.add.assoc(20n, a, x))

def d19_plus_d19() -> {Nat.add(N.D(19n, 1n), N.D(19n, 1n)) == N.D(20n, 1n) : Nat}:
  Equal.trans(Nat, Nat.add(N.D(19n, 1n), N.D(19n, 1n)), N.D(1n, N.D(19n, 1n)), N.D(20n, 1n),
    Equal.trans(Nat, Nat.add(N.D(19n, 1n), N.D(19n, 1n)), Nat.double(N.D(19n, 1n)), N.D(1n, N.D(19n, 1n)),
      CS.add.self(N.D(19n, 1n)), double.D1(N.D(19n, 1n))),
    N.D_add(1n, 19n, 20n, 1n, {==}))

# Main theorems for Cg.compile(ds)
# --------------------------------

def compile.done.info(
  +L: U32,
  +ds: List<&2, Bk.Def>, +es: List<&2, Mc.Img.Def>, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie,
  res: C.Cg.LoopAcc, hres: AccSize(L, N.D(19n, 1n), res)
) -> Sigma<&2, &2,
  N.Le(Nat.add(CS.NS(Mc.Mach.code()), CS.NFs(S.Result.funcs(C.Cg.compile.done(ds, es, ids, refs, res)))), N.D(20n, 1n)), _ =>
  Sigma<&2, &2, CS.OomsOk(S.Result.funcs(C.Cg.compile.done(ds, es, ids, refs, res))), _ =>
    N.Le(List.length(&2, Cr.Cir.Func, S.Result.funcs(C.Cg.compile.done(ds, es, ids, refs, res))), 8n+U32.to_nat(L))>>:
  match res:
    case C.Cg.LoopAcc{+cid, +bud, +a2, +a3, +a4, +rev_fs, +frs}:
      (hsz, (hoom, (ecid, hcid_le))) = hres
      +fs = List.reverse(&2, C.Cg.Compiled, rev_fs)
      +ext = C.Cg.extract_funcs(fs)
      +rest : List<&2, Cr.Cir.Func> = Con{C.Cg.make_dispatch(fs), ext}
      +all_fs = List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(), rest)
      +hoom_rev = rev_go.ooms(rev_fs, Nil{}, hoom, Unit{})
      +hoom_all = ooms.app(Mc.Mach.funcs.core(), rest, core.ooms(), dispatch.ooms.cons(fs, ext, hoom_rev))
      +hlen_fs : N.Le(List.length(&2, C.Cg.Compiled, fs), U32.to_nat(L)) =
        N.le_rw_l(List.length(&2, C.Cg.Compiled, rev_fs), List.length(&2, C.Cg.Compiled, fs), U32.to_nat(L),
          Equal.sym(Nat, List.length(&2, C.Cg.Compiled, fs), List.length(&2, C.Cg.Compiled, rev_fs), rev.len(rev_fs)),
          N.le_trans(List.length(&2, C.Cg.Compiled, rev_fs), 1n+List.length(&2, C.Cg.Compiled, rev_fs), U32.to_nat(L),
            N.le_succ(List.length(&2, C.Cg.Compiled, rev_fs), List.length(&2, C.Cg.Compiled, rev_fs), N.le_refl(List.length(&2, C.Cg.Compiled, rev_fs))),
            N.le_rw_l(U32.to_nat(cid), 1n+List.length(&2, C.Cg.Compiled, rev_fs), U32.to_nat(L), ecid, hcid_le)))
      +hlen_all : N.Le(List.length(&2, Cr.Cir.Func, all_fs), 8n+U32.to_nat(L)) =
        N.le_rw_l(8n+List.length(&2, C.Cg.Compiled, fs), List.length(&2, Cr.Cir.Func, all_fs), 8n+U32.to_nat(L),
          Equal.sym(Nat, List.length(&2, Cr.Cir.Func, all_fs), 8n+List.length(&2, C.Cg.Compiled, fs),
            Equal.cong(Nat, Nat, v => 8n+v, List.length(&2, Cr.Cir.Func, ext), List.length(&2, C.Cg.Compiled, fs), extract.len(fs))),
          le.add_l(8n, List.length(&2, C.Cg.Compiled, fs), U32.to_nat(L), hlen_fs))
      +hsz_nobud : N.Le(Nat.add(CS.NFs(C.Cg.extract_funcs(rev_fs)), Nat.mul(List.length(&2, C.Cg.Compiled, rev_fs), 12n)), N.D(19n, 1n)) =
        N.le_trans(Nat.add(CS.NFs(C.Cg.extract_funcs(rev_fs)), Nat.mul(List.length(&2, C.Cg.Compiled, rev_fs), 12n)),
          Nat.add(CS.NFs(C.Cg.extract_funcs(rev_fs)), Nat.add(Nat.mul(List.length(&2, C.Cg.Compiled, rev_fs), 12n), U32.to_nat(bud))),
          N.D(19n, 1n),
          N.add_mono(CS.NFs(C.Cg.extract_funcs(rev_fs)), CS.NFs(C.Cg.extract_funcs(rev_fs)),
            Nat.mul(List.length(&2, C.Cg.Compiled, rev_fs), 12n), Nat.add(Nat.mul(List.length(&2, C.Cg.Compiled, rev_fs), 12n), U32.to_nat(bud)),
            N.le_refl(CS.NFs(C.Cg.extract_funcs(rev_fs))), N.le_add_r(Nat.mul(List.length(&2, C.Cg.Compiled, rev_fs), 12n), U32.to_nat(bud))),
          hsz)
      +hfs_sz : N.Le(Nat.add(Nat.mul(List.length(&2, C.Cg.Compiled, fs), 12n), CS.NFs(ext)), N.D(19n, 1n)) =
        N.le_rw_l(Nat.add(CS.NFs(C.Cg.extract_funcs(rev_fs)), Nat.mul(List.length(&2, C.Cg.Compiled, rev_fs), 12n)),
          Nat.add(Nat.mul(List.length(&2, C.Cg.Compiled, fs), 12n), CS.NFs(ext)), N.D(19n, 1n),
          Equal.trans(Nat, Nat.add(CS.NFs(C.Cg.extract_funcs(rev_fs)), Nat.mul(List.length(&2, C.Cg.Compiled, rev_fs), 12n)),
            Nat.add(Nat.mul(List.length(&2, C.Cg.Compiled, rev_fs), 12n), CS.NFs(C.Cg.extract_funcs(rev_fs))),
            Nat.add(Nat.mul(List.length(&2, C.Cg.Compiled, fs), 12n), CS.NFs(ext)),
            Z.add.comm(CS.NFs(C.Cg.extract_funcs(rev_fs)), Nat.mul(List.length(&2, C.Cg.Compiled, rev_fs), 12n)),
            Equal.trans(Nat, Nat.add(Nat.mul(List.length(&2, C.Cg.Compiled, rev_fs), 12n), CS.NFs(C.Cg.extract_funcs(rev_fs))),
              Nat.add(Nat.mul(List.length(&2, C.Cg.Compiled, fs), 12n), CS.NFs(C.Cg.extract_funcs(rev_fs))),
              Nat.add(Nat.mul(List.length(&2, C.Cg.Compiled, fs), 12n), CS.NFs(ext)),
              Equal.cong(Nat, Nat, v => Nat.add(Nat.mul(v, 12n), CS.NFs(C.Cg.extract_funcs(rev_fs))),
                List.length(&2, C.Cg.Compiled, rev_fs), List.length(&2, C.Cg.Compiled, fs),
                Equal.sym(Nat, List.length(&2, C.Cg.Compiled, fs), List.length(&2, C.Cg.Compiled, rev_fs), rev.len(rev_fs))),
              Equal.cong(Nat, Nat, v => Nat.add(Nat.mul(List.length(&2, C.Cg.Compiled, fs), 12n), v),
                CS.NFs(C.Cg.extract_funcs(rev_fs)), CS.NFs(ext),
                Equal.sym(Nat, CS.NFs(ext), CS.NFs(C.Cg.extract_funcs(rev_fs)), rev.nfs(rev_fs))))),
          hsz_nobud)
      +enfs : {Nat.add(CS.NF(C.Cg.make_dispatch(fs)), CS.NFs(ext)) == CS.NFs(rest) : Nat} = {==}
      +hrest : N.Le(CS.NFs(rest), Nat.add(20n, N.D(19n, 1n))) =
        N.le_rw_l(Nat.add(CS.NF(C.Cg.make_dispatch(fs)), CS.NFs(ext)), CS.NFs(rest), Nat.add(20n, N.D(19n, 1n)), enfs,
          N.le_trans(Nat.add(CS.NF(C.Cg.make_dispatch(fs)), CS.NFs(ext)),
            Nat.add(20n+Nat.mul(List.length(&2, C.Cg.Compiled, fs), 12n), CS.NFs(ext)),
            Nat.add(20n, N.D(19n, 1n)),
            N.add_mono(CS.NF(C.Cg.make_dispatch(fs)), 20n+Nat.mul(List.length(&2, C.Cg.Compiled, fs), 12n),
              CS.NFs(ext), CS.NFs(ext), make_dispatch.nf.le(fs), N.le_refl(CS.NFs(ext))),
            N.le_rw_l(Nat.add(20n, Nat.add(Nat.mul(List.length(&2, C.Cg.Compiled, fs), 12n), CS.NFs(ext))),
              Nat.add(20n+Nat.mul(List.length(&2, C.Cg.Compiled, fs), 12n), CS.NFs(ext)),
              Nat.add(20n, N.D(19n, 1n)),
              add20.assoc(Nat.mul(List.length(&2, C.Cg.Compiled, fs), 12n), CS.NFs(ext)),
              le.add_l(20n, Nat.add(Nat.mul(List.length(&2, C.Cg.Compiled, fs), 12n), CS.NFs(ext)), N.D(19n, 1n), hfs_sz))))
      +C0 = Nat.add(CS.NS(Mc.Mach.code()), CS.NFs(Mc.Mach.funcs.core()))
      +e_tot : {Nat.add(CS.NS(Mc.Mach.code()), CS.NFs(all_fs)) == Nat.add(C0, CS.NFs(rest)) : Nat} =
        Equal.trans(Nat, Nat.add(CS.NS(Mc.Mach.code()), CS.NFs(all_fs)),
          Nat.add(CS.NS(Mc.Mach.code()), Nat.add(CS.NFs(Mc.Mach.funcs.core()), CS.NFs(rest))),
          Nat.add(C0, CS.NFs(rest)),
          Equal.cong(Nat, Nat, v => Nat.add(CS.NS(Mc.Mach.code()), v), CS.NFs(all_fs),
            Nat.add(CS.NFs(Mc.Mach.funcs.core()), CS.NFs(rest)), nfs.app(Mc.Mach.funcs.core(), rest)),
          Equal.sym(Nat, Nat.add(C0, CS.NFs(rest)),
            Nat.add(CS.NS(Mc.Mach.code()), Nat.add(CS.NFs(Mc.Mach.funcs.core()), CS.NFs(rest))),
            Z.add.assoc(CS.NS(Mc.Mach.code()), CS.NFs(Mc.Mach.funcs.core()), CS.NFs(rest))))
      +h_tot1 = N.le_trans(Nat.add(C0, CS.NFs(rest)), Nat.add(N.D(16n, 1n), Nat.add(20n, N.D(19n, 1n))), N.D(20n, 1n),
        N.add_mono(C0, N.D(16n, 1n), CS.NFs(rest), Nat.add(20n, N.D(19n, 1n)), core.nodes(), hrest),
        N.le_rw_r(Nat.add(N.D(16n, 1n), Nat.add(20n, N.D(19n, 1n))), Nat.add(N.D(19n, 1n), N.D(19n, 1n)), N.D(20n, 1n), d19_plus_d19(),
          N.le_rw_l(Nat.add(Nat.add(N.D(16n, 1n), 20n), N.D(19n, 1n)), Nat.add(N.D(16n, 1n), Nat.add(20n, N.D(19n, 1n))),
            Nat.add(N.D(19n, 1n), N.D(19n, 1n)), Z.add.assoc(N.D(16n, 1n), 20n, N.D(19n, 1n)),
            N.add_mono(Nat.add(N.D(16n, 1n), 20n), N.D(19n, 1n), N.D(19n, 1n), N.D(19n, 1n), le_d16_20_d19(), N.le_refl(N.D(19n, 1n))))))
      +h_tot = N.le_rw_l(Nat.add(C0, CS.NFs(rest)), Nat.add(CS.NS(Mc.Mach.code()), CS.NFs(all_fs)), N.D(20n, 1n),
        Equal.sym(Nat, Nat.add(CS.NS(Mc.Mach.code()), CS.NFs(all_fs)), Nat.add(C0, CS.NFs(rest)), e_tot), h_tot1)
      +RF = S.Result.funcs(C.Cg.compile.done(ds, es, ids, refs, C.Cg.LoopAcc{cid, bud, a2, a3, a4, rev_fs, frs}))
      +eF : {RF == all_fs : List<&2, Cr.Cir.Func>} = {==}
      %Equal.sym(List<&2, Cr.Cir.Func>, RF, all_fs, eF) :
        Sigma<&2, &2, N.Le(Nat.add(CS.NS(Mc.Mach.code()), CS.NFs(_)), N.D(20n, 1n)), _ =>
        Sigma<&2, &2, CS.OomsOk(_), _ => N.Le(List.length(&2, Cr.Cir.Func, _), 8n+U32.to_nat(L))>>
      (h_tot, (hoom_all, hlen_all))

def cg.size.all.sym(
  +ds: List<&2, Bk.Def>, +B: U32, +L: U32,
  +eB: {B == 524288 : U32}, +eL: {L == 8000 : U32},
  +vB: {U32.to_nat(B) == N.D(19n, 1n) : Nat},
  +h0L: {U32.is_lt(0, L) == True{} : Bool}
) -> Sigma<&2, &2,
    N.Le(Nat.add(CS.NS(Mc.Mach.code()), CS.NFs(S.Result.funcs(C.Cg.compile(ds)))), N.D(20n, 1n)), _ =>
    Sigma<&2, &2, CS.OomsOk(S.Result.funcs(C.Cg.compile(ds))), _ =>
      N.Le(List.length(&2, Cr.Cir.Func, S.Result.funcs(C.Cg.compile(ds))), 8n+U32.to_nat(L))>>:
  +es = Hp.CgMeta.es(ds)
  +ids = Hp.CgMeta.ids(ds)
  +refs = Hp.CgMeta.refs(ds)
  +rc = Hp.CgMeta.rc(ds)
  +prims = Hp.CgMeta.prims(ds)
  +consts = Hp.CgMeta.consts(ds)
  +sz0 = Nat.add(CS.NFs(C.Cg.extract_funcs(Nil{})), Nat.add(Nat.mul(List.length(&2, C.Cg.Compiled, Nil{}), 12n), U32.to_nat(B)))
  +e0 : {U32.to_nat(B) == sz0 : Nat} = {==}
  +h0 : AccSize(L, N.D(19n, 1n), C.Cg.LoopAcc{1, B, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, prims, Nil{}, Nil{}}) =
    (N.le_rw_l(U32.to_nat(B), sz0, N.D(19n, 1n), e0,
       N.le_rw_l(N.D(19n, 1n), U32.to_nat(B), N.D(19n, 1n), Equal.sym(Nat, U32.to_nat(B), N.D(19n, 1n), vB), N.le_refl(N.D(19n, 1n)))),
     (Unit{}, ({==}, u32.lt_to_le_succ(0, L, h0L))))
  +resB = C.Cg.compile_defs(ds, es, ids, refs, rc, consts, C.Cg.LoopAcc{1, B, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, prims, Nil{}, Nil{}})
  +hresB = compile_defs.size(L, eL, N.D(19n, 1n), ds, es, ids, refs, rc, consts, C.Cg.LoopAcc{1, B, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, prims, Nil{}, Nil{}}, h0)
  +acc = Hp.CgMeta.accum(ds)
  +eacc : {C.Cg.compile_defs(ds, es, ids, refs, rc, consts, C.Cg.LoopAcc{1, 524288, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, prims, Nil{}, Nil{}}) == acc : C.Cg.LoopAcc} = {==}
  %Equal.sym(C.Cg.Result, C.Cg.compile(ds), C.Cg.compile.done(ds, es, ids, refs, acc), Hp.CgMeta.compile.eq(ds)) :
    Sigma<&2, &2, N.Le(Nat.add(CS.NS(Mc.Mach.code()), CS.NFs(S.Result.funcs(_))), N.D(20n, 1n)), _ =>
    Sigma<&2, &2, CS.OomsOk(S.Result.funcs(_)), _ => N.Le(List.length(&2, Cr.Cir.Func, S.Result.funcs(_)), 8n+U32.to_nat(L))>>
  %eacc :
    Sigma<&2, &2, N.Le(Nat.add(CS.NS(Mc.Mach.code()), CS.NFs(S.Result.funcs(C.Cg.compile.done(ds, es, ids, refs, _)))), N.D(20n, 1n)), _ =>
    Sigma<&2, &2, CS.OomsOk(S.Result.funcs(C.Cg.compile.done(ds, es, ids, refs, _))), _ =>
      N.Le(List.length(&2, Cr.Cir.Func, S.Result.funcs(C.Cg.compile.done(ds, es, ids, refs, _))), 8n+U32.to_nat(L))>>
  %eB :
    Sigma<&2, &2,
      N.Le(Nat.add(CS.NS(Mc.Mach.code()), CS.NFs(S.Result.funcs(C.Cg.compile.done(ds, es, ids, refs,
        C.Cg.compile_defs(ds, es, ids, refs, rc, consts, C.Cg.LoopAcc{1, _, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, prims, Nil{}, Nil{}}))))), N.D(20n, 1n)), _ =>
      Sigma<&2, &2, CS.OomsOk(S.Result.funcs(C.Cg.compile.done(ds, es, ids, refs,
        C.Cg.compile_defs(ds, es, ids, refs, rc, consts, C.Cg.LoopAcc{1, _, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, prims, Nil{}, Nil{}})))), _ =>
        N.Le(List.length(&2, Cr.Cir.Func, S.Result.funcs(C.Cg.compile.done(ds, es, ids, refs,
          C.Cg.compile_defs(ds, es, ids, refs, rc, consts, C.Cg.LoopAcc{1, _, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, prims, Nil{}, Nil{}})))), 8n+U32.to_nat(L))>>
  compile.done.info(L, ds, es, ids, refs, resB, hresB)


def cg.with.size.of(
  +ds: List<&2, Bk.Def>, +L: U32,
  info: Sigma<&2, &2,
    N.Le(Nat.add(CS.NS(Mc.Mach.code()), CS.NFs(S.Result.funcs(C.Cg.compile(ds)))), N.D(20n, 1n)), _ =>
    Sigma<&2, &2, CS.OomsOk(S.Result.funcs(C.Cg.compile(ds))), _ =>
      N.Le(List.length(&2, Cr.Cir.Func, S.Result.funcs(C.Cg.compile(ds))), 8n+U32.to_nat(L))>>
) -> N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(
    Cr.Wasm.encode.len(Wa.Wasm.Func, M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), S.Result.funcs(C.Cg.compile(ds)),
      Cr.Wasm.encode.len(Cr.Cir.Cell, S.Result.cells(C.Cg.compile(ds))))),
    Cr.Wasm.encode.codes(M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), S.Result.funcs(C.Cg.compile(ds)),
      Cr.Wasm.encode.len(Cr.Cir.Cell, S.Result.cells(C.Cg.compile(ds))))))),
    U32.to_nat(4294967295)):
  (hN, (ho, _)) = info
  CS.prog.with.size(Mc.Mach.code(), Mc.Mach.regs(), S.Result.funcs(C.Cg.compile(ds)),
    Cr.Wasm.encode.len(Cr.Cir.Cell, S.Result.cells(C.Cg.compile(ds))), 4294967295, M.val_MAX(), ho, hN)

# Exported theorem matching Cir/simulation_code_size.bend (CS.prog.with.size)
def cg.with.size(+ds: List<&2, Bk.Def>) ->
  N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(
    Cr.Wasm.encode.len(Wa.Wasm.Func, M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), S.Result.funcs(C.Cg.compile(ds)),
      Cr.Wasm.encode.len(Cr.Cir.Cell, S.Result.cells(C.Cg.compile(ds))))),
    Cr.Wasm.encode.codes(M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), S.Result.funcs(C.Cg.compile(ds)),
      Cr.Wasm.encode.len(Cr.Cir.Cell, S.Result.cells(C.Cg.compile(ds))))))),
    U32.to_nat(4294967295)):
  cg.with.size.of(ds, 8000, cg.size.all.sym(ds, 524288, 8000, {==}, {==}, val_B(), {==}))
