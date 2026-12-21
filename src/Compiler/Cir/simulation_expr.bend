# compiler: the simulation of Cir's expressions
# =============================================
#
# sim.expr: when Cir.eval.in(in_func, e, st) == Some{v} and the run holds st
# (Inv of simulation_relation.bend), the code of e pushes v in cost(e) steps,
# leaving all locals and callers unchanged. sim.exprs lifts this to lists of
# expressions (for call arguments and helper return lists).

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

# Expression bounds & local indices
# ---------------------------------

# every register that e reads is below regs, and every field is at most 3
def ok.expr(e: Cr.Cir.Expr, +regs: Nat) -> Bool:
  match e:
    case Cr.Cir.Expr.const{_}:
      True{}
    case Cr.Cir.Expr.get{r}:
      Nat.is_lt(r, regs)
    case Cr.Cir.Expr.op{_, a, b}:
      ok.expr(a, regs) && ok.expr(b, regs)
    case Cr.Cir.Expr.eqz{a}:
      ok.expr(a, regs)
    case Cr.Cir.Expr.field{k, c}:
      Nat.is_le(k, 3n) && ok.expr(c, regs)
    case Cr.Cir.Expr.byte{i}:
      ok.expr(i, regs)
    case Cr.Cir.Expr.size{}:
      True{}

def ok.exprs(es: List<&2, Cr.Cir.Expr>, +regs: Nat) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{e, rest}:
      ok.expr(e, regs) && ok.exprs(rest, regs)

def add8(+r: Nat) -> {Cr.Cir.l.of(8, r) == U32.from_nat(8n+r) : U32}:
  match r:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(U32, U32.add(8, U32.inc(U32.from_nat(p))), U32.inc(U32.add(8, U32.from_nat(p))), U32.from_nat(9n+p),
        Z.add.inc(8, U32.from_nat(p)), Equal.cong(U32, U32, x => U32.inc(x), U32.add(8, U32.from_nat(p)), U32.from_nat(8n+p), add8(p)))

def add0(+r: Nat) -> {Cr.Cir.l.of(0, r) == U32.from_nat(r) : U32}:
  Equal.trans(U32, U32.add(0, U32.from_nat(r)), U32.add(U32.from_nat(r), 0), U32.from_nat(r),
    U32.add_comm(0, U32.from_nat(r)), Y.U32.add_zero(U32.from_nat(r)))

def get.drop(k: Nat, xs: List<&2, U32>, r: Nat) ->
  {List.get(&2, U32, xs, Nat.add(k, r)) == List.get(&2, U32, List.drop(&2, U32, xs, k), r) : Maybe<&2, U32>}:
  match k:
    case 0n:
      match xs:
        case Nil{}:
          {==}
        case Con{_, _}:
          {==}
    case 1n+p:
      match xs:
        case Nil{}:
          {==}
        case Con{_, t}:
          get.drop(p, t, r)

# Locals layout for expression evaluation
# ---------------------------------------

def ExprLoc(in_func: Bool, +base: U32, +a: U32, +n: U32, +rg: List<&2, U32>, +loc: List<&2, U32>) -> Data:
  match in_func:
    case False{}:
      S.P2({base == 8 : U32},
        S.P2({List.get(&2, U32, loc, 0n) == Some{a} : Maybe<&2, U32>},
          S.P2({List.get(&2, U32, loc, 1n) == Some{n} : Maybe<&2, U32>},
               {List.drop(&2, U32, loc, 8n) == rg : List<&2, U32>})))
    case True{}:
      S.P2({base == 0 : U32}, {loc == rg : List<&2, U32>})

# lookup of register r in loc equals lookup in rg
def loc.get(in_func: Bool, +base: U32, +a: U32, +n: U32, +rg: List<&2, U32>, +loc: List<&2, U32>,
  +eloc: ExprLoc(in_func, base, a, n, rg, loc), +r: Nat, +R: Nat, +MX: U32,
  ok: {Nat.is_lt(r, R) == True{} : Bool}, hR: N.Le(8n+R, U32.to_nat(MX))) ->
  {List.get(&2, U32, loc, U32.to_nat(Cr.Cir.l.of(base, r))) == List.get(&2, U32, rg, r) : Maybe<&2, U32>}:
  match in_func:
    case False{}:
      (+eb, +erest) = eloc
      (+e0, +erest2) = erest
      (+e1, +edrop) = erest2
      +le = N.le_trans(8n+r, 8n+R, U32.to_nat(MX), N.weaken(r, R, M.lt_le(r, R, ok)), hR)
      +eq1 = Equal.cong(U32, Nat, z => U32.to_nat(Cr.Cir.l.of(z, r)), base, 8, eb)
      +eq2 = Equal.trans(Nat, U32.to_nat(Cr.Cir.l.of(8, r)), U32.to_nat(U32.from_nat(8n+r)), 8n+r,
        Equal.cong(U32, Nat, z => U32.to_nat(z), Cr.Cir.l.of(8, r), U32.from_nat(8n+r), add8(r)), M.tofrom(8n+r, MX, le))
      Equal.trans(Maybe<&2, U32>, List.get(&2, U32, loc, U32.to_nat(Cr.Cir.l.of(base, r))), List.get(&2, U32, loc, 8n+r), List.get(&2, U32, rg, r),
        Equal.cong(Nat, Maybe<&2, U32>, z => List.get(&2, U32, loc, z), U32.to_nat(Cr.Cir.l.of(base, r)), 8n+r,
          Equal.trans(Nat, U32.to_nat(Cr.Cir.l.of(base, r)), U32.to_nat(Cr.Cir.l.of(8, r)), 8n+r, eq1, eq2)),
        Equal.trans(Maybe<&2, U32>, List.get(&2, U32, loc, 8n+r), List.get(&2, U32, List.drop(&2, U32, loc, 8n), r), List.get(&2, U32, rg, r),
          get.drop(8n, loc, r),
          Equal.cong(List<&2, U32>, Maybe<&2, U32>, z => List.get(&2, U32, z, r), List.drop(&2, U32, loc, 8n), rg, edrop)))
    case True{}:
      (+eb, +el) = eloc
      +le = N.le_trans(r, 8n+R, U32.to_nat(MX), N.le_trans(r, R, 8n+R, N.weaken(r, R, M.lt_le(r, R, ok)), N.le_add_l(8n, R)), hR)
      +eq1 = Equal.cong(U32, Nat, z => U32.to_nat(Cr.Cir.l.of(z, r)), base, 0, eb)
      +eq2 = Equal.trans(Nat, U32.to_nat(Cr.Cir.l.of(0, r)), U32.to_nat(U32.from_nat(r)), r,
        Equal.cong(U32, Nat, z => U32.to_nat(z), Cr.Cir.l.of(0, r), U32.from_nat(r), add0(r)), M.tofrom(r, MX, le))
      Equal.trans(Maybe<&2, U32>, List.get(&2, U32, loc, U32.to_nat(Cr.Cir.l.of(base, r))), List.get(&2, U32, loc, r), List.get(&2, U32, rg, r),
        Equal.cong(Nat, Maybe<&2, U32>, z => List.get(&2, U32, loc, z), U32.to_nat(Cr.Cir.l.of(base, r)), r,
          Equal.trans(Nat, U32.to_nat(Cr.Cir.l.of(base, r)), U32.to_nat(Cr.Cir.l.of(0, r)), r, eq1, eq2)),
        Equal.cong(List<&2, U32>, Maybe<&2, U32>, z => List.get(&2, U32, z, r), loc, rg, el))

# Inversions of Cir.eval
# ----------------------

def D(m: Maybe<&2, U32>) -> U32:
  Maybe.default(&2, U32, m, 0)

def op.eq(o: Cr.Cir.Op, +x: U32, +y: U32) -> {Wa.Wasm.op(Cr.Cir.op.wasm(o), x, y) == Cr.Cir.op.eval(o, x, y) : U32}:
  match o:
    case Cr.Cir.Op.add{}: {==}
    case Cr.Cir.Op.sub{}: {==}
    case Cr.Cir.Op.and{}: {==}
    case Cr.Cir.Op.or{}: {==}
    case Cr.Cir.Op.shl{}: {==}
    case Cr.Cir.Op.shr_u{}: {==}
    case Cr.Cir.Op.eq{}: {==}
    case Cr.Cir.Op.ne{}: {==}
    case Cr.Cir.Op.lt_u{}: {==}
    case Cr.Cir.Op.gt_u{}: {==}
    case Cr.Cir.Op.le_u{}: {==}
    case Cr.Cir.Op.ge_u{}: {==}

def inv.op.a(+o: Cr.Cir.Op, ma: Maybe<&2, U32>, mb: Maybe<&2, U32>, -v: U32,
  e: {Cr.Cir.eval.op(o, ma, mb) == Some{v} : Maybe<&2, U32>}) -> {ma == Some{D(ma)} : Maybe<&2, U32>}:
  match ma mb:
    case Some{+x} Some{+y}:
      {==}
    case None{} _:
      Empty.absurd({None{} == Some{D(None{})} : Maybe<&2, U32>}, Q.none.some(v, e))
    case Some{+x} None{}:
      {==}

def inv.op.b(+o: Cr.Cir.Op, ma: Maybe<&2, U32>, mb: Maybe<&2, U32>, -v: U32,
  e: {Cr.Cir.eval.op(o, ma, mb) == Some{v} : Maybe<&2, U32>}) -> {mb == Some{D(mb)} : Maybe<&2, U32>}:
  match ma mb:
    case Some{+x} Some{+y}:
      {==}
    case None{} Some{+y}:
      {==}
    case _ None{}:
      Empty.absurd({None{} == Some{D(None{})} : Maybe<&2, U32>}, Q.none.some(v, e))

def inv.op.v(+o: Cr.Cir.Op, ma: Maybe<&2, U32>, mb: Maybe<&2, U32>, -v: U32,
  e: {Cr.Cir.eval.op(o, ma, mb) == Some{v} : Maybe<&2, U32>}) -> {Wa.Wasm.op(Cr.Cir.op.wasm(o), D(ma), D(mb)) == v : U32}:
  match ma mb:
    case Some{+x} Some{+y}:
      Equal.trans(U32, Wa.Wasm.op(Cr.Cir.op.wasm(o), x, y), Cr.Cir.op.eval(o, x, y), v, op.eq(o, x, y), Q.some.inj(Cr.Cir.op.eval(o, x, y), v, e))
    case None{} _:
      Empty.absurd({Wa.Wasm.op(Cr.Cir.op.wasm(o), D(None{}), D(mb)) == v : U32}, Q.none.some(v, e))
    case Some{+x} None{}:
      Empty.absurd({Wa.Wasm.op(Cr.Cir.op.wasm(o), x, D(None{})) == v : U32}, Q.none.some(v, e))

def inv.eqz.a(ma: Maybe<&2, U32>, -v: U32, e: {Cr.Cir.eval.eqz(ma) == Some{v} : Maybe<&2, U32>}) -> {ma == Some{D(ma)} : Maybe<&2, U32>}:
  match ma:
    case Some{+x}:
      {==}
    case None{}:
      Empty.absurd({None{} == Some{D(None{})} : Maybe<&2, U32>}, Q.none.some(v, e))

def inv.eqz.v(ma: Maybe<&2, U32>, -v: U32, e: {Cr.Cir.eval.eqz(ma) == Some{v} : Maybe<&2, U32>}) ->
  {Bool.to_u32(U32.is_zero(D(ma))) == v : U32}:
  match ma:
    case Some{+x}:
      Q.some.inj(Bool.to_u32(U32.is_zero(x)), v, e)
    case None{}:
      Empty.absurd({Bool.to_u32(U32.is_zero(D(None{}))) == v : U32}, Q.none.some(v, e))

def inv.field.if.ok(b: Bool, +k: Nat, +cl: Cr.Cir.Cells, +i: U32, -v: U32,
  e: {Cr.Cir.eval.field.if(b, k, cl, i) == Some{v} : Maybe<&2, U32>}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, Q.none.some(v, e))

def inv.field.if.v(b: Bool, +k: Nat, +cl: Cr.Cir.Cells, +i: U32, -v: U32,
  e: {Cr.Cir.eval.field.if(b, k, cl, i) == Some{v} : Maybe<&2, U32>}) -> {Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(cl, i)) == v : U32}:
  match b:
    case True{}:
      Q.some.inj(Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(cl, i)), v, e)
    case False{}:
      Empty.absurd({Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(cl, i)) == v : U32}, Q.none.some(v, e))

def inv.field.c(+k: Nat, mc: Maybe<&2, U32>, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, -v: U32,
  e: {Cr.Cir.eval.field(k, mc, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == Some{v} : Maybe<&2, U32>}) ->
  {mc == Some{D(mc)} : Maybe<&2, U32>}:
  match mc:
    case Some{+i}:
      {==}
    case None{}:
      Empty.absurd({None{} == Some{D(None{})} : Maybe<&2, U32>}, Q.none.some(v, e))

def inv.field.ok(+k: Nat, mc: Maybe<&2, U32>, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, -v: U32,
  e: {Cr.Cir.eval.field(k, mc, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.is_cell(D(mc), im, fi, nx) == True{} : Bool}:
  match mc:
    case Some{+i}:
      inv.field.if.ok(Cr.Cir.is_cell(i, im, fi, nx), k, cl, i, v, e)
    case None{}:
      Empty.absurd({Cr.Cir.is_cell(D(None{}), im, fi, nx) == True{} : Bool}, Q.none.some(v, e))

def inv.field.v(+k: Nat, mc: Maybe<&2, U32>, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, -v: U32,
  e: {Cr.Cir.eval.field(k, mc, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(cl, D(mc))) == v : U32}:
  match mc:
    case Some{+i}:
      inv.field.if.v(Cr.Cir.is_cell(i, im, fi, nx), k, cl, i, v, e)
    case None{}:
      Empty.absurd({Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(cl, D(None{}))) == v : U32}, Q.none.some(v, e))

def D8(m: Maybe<&2, Word(8n)>) -> Word(8n):
  Maybe.default(&2, Word(8n), m, Word.zero(8n))

def inv.byte.of.b(mb: Maybe<&2, Word(8n)>, -v: U32, e: {Cr.Cir.eval.byte.of(mb) == Some{v} : Maybe<&2, U32>}) ->
  {mb == Some{D8(mb)} : Maybe<&2, Word(8n)>}:
  match mb:
    case Some{+b}:
      {==}
    case None{}:
      Empty.absurd({None{} == Some{D8(None{})} : Maybe<&2, Word(8n)>}, Q.none.some(v, e))

def inv.byte.of.v(mb: Maybe<&2, Word(8n)>, -v: U32, e: {Cr.Cir.eval.byte.of(mb) == Some{v} : Maybe<&2, U32>}) ->
  {Sd.Byte.to_u32(D8(mb)) == v : U32}:
  match mb:
    case Some{+b}:
      Q.some.inj(Sd.Byte.to_u32(b), v, e)
    case None{}:
      Empty.absurd({Sd.Byte.to_u32(D8(None{})) == v : U32}, Q.none.some(v, e))

def BI(mi: Maybe<&2, U32>, +inp: List<&2, Word(8n)>) -> Maybe<&2, Word(8n)>:
  List.get(&2, Word(8n), inp, U32.to_nat(D(mi)))

def inv.byte.i(mi: Maybe<&2, U32>, +inp: List<&2, Word(8n)>, -v: U32, e: {Cr.Cir.eval.byte(mi, inp) == Some{v} : Maybe<&2, U32>}) ->
  {mi == Some{D(mi)} : Maybe<&2, U32>}:
  match mi:
    case Some{+x}:
      {==}
    case None{}:
      Empty.absurd({None{} == Some{D(None{})} : Maybe<&2, U32>}, Q.none.some(v, e))

def inv.byte.b(mi: Maybe<&2, U32>, +inp: List<&2, Word(8n)>, -v: U32, e: {Cr.Cir.eval.byte(mi, inp) == Some{v} : Maybe<&2, U32>}) ->
  {BI(mi, inp) == Some{D8(BI(mi, inp))} : Maybe<&2, Word(8n)>}:
  match mi:
    case Some{+x}:
      inv.byte.of.b(List.get(&2, Word(8n), inp, U32.to_nat(x)), v, e)
    case None{}:
      Empty.absurd({BI(None{}, inp) == Some{D8(BI(None{}, inp))} : Maybe<&2, Word(8n)>}, Q.none.some(v, e))

def inv.byte.v(mi: Maybe<&2, U32>, +inp: List<&2, Word(8n)>, -v: U32, e: {Cr.Cir.eval.byte(mi, inp) == Some{v} : Maybe<&2, U32>}) ->
  {Sd.Byte.to_u32(D8(BI(mi, inp))) == v : U32}:
  match mi:
    case Some{+x}:
      inv.byte.of.v(List.get(&2, Word(8n), inp, U32.to_nat(x)), v, e)
    case None{}:
      Empty.absurd({Sd.Byte.to_u32(D8(BI(None{}, inp))) == v : U32}, Q.none.some(v, e))

# Steps of the code of an expression
# ----------------------------------

def cost(e: Cr.Cir.Expr) -> Nat:
  match e:
    case Cr.Cir.Expr.const{_}:
      1n
    case Cr.Cir.Expr.get{_}:
      1n
    case Cr.Cir.Expr.op{_, a, b}:
      Nat.add(cost(a), Nat.add(cost(b), 1n))
    case Cr.Cir.Expr.eqz{a}:
      Nat.add(cost(a), 1n)
    case Cr.Cir.Expr.field{_, c}:
      Nat.add(cost(c), 3n)
    case Cr.Cir.Expr.byte{i}:
      Nat.add(cost(i), 3n)
    case Cr.Cir.Expr.size{}:
      1n

def cost.many(es: List<&2, Cr.Cir.Expr>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{e, rest}:
      Nat.add(cost(e), cost.many(rest))

# the cell number c on the stack becomes its first byte 16 × c (2 steps, locals unchanged)
def at.steps(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +c: U32, +k: List<&2, Wa.Wasm.Instr>,
  +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory) ->
  {S.msteps(2n, ts, fns, Q.Cfg(Cr.Cir.code.at(k), ls, res, Con{c, stk}, loc, callers, mem)) ==
    Q.Cfg(k, ls, res, Con{Cr.Cir.at(c), stk}, loc, callers, mem) : S.MStep}:
  {==}

# a load of a word inside the memory
def load.step(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +o: U32, +x: U32, +k: List<&2, Wa.Wasm.Instr>,
  +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  hin: {Wa.Wasm.inside(pg, x, o, 4) == True{} : Bool}) ->
  {S.msteps(1n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.load{o}, k}, ls, res, Con{x, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(k, ls, res, Con{Y.V32(m, U32.add(x, o)), stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}:
  %Equal.sym(Bool, Wa.Wasm.inside(pg, x, o, 4), True{}, hin) :
    {S.mstep.of(Wa.Wasm.step.loaded(_, U32.is_eq(4, 4), U32.add(x, o), k, ls, res, stk, loc, Wa.Wasm.Memory{pg, lm, gs, m}), callers) ==
      Q.Cfg(k, ls, res, Con{Y.V32(m, U32.add(x, o)), stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}
  %Equal.sym(Wa.Wasm.Peek<U32>, Wa.Wasm.read32(m, U32.add(x, o)), Wa.Wasm.Peek{Y.V32(m, U32.add(x, o)), m}, Y.read32.eq(m, U32.add(x, o))) :
    {S.mstep.of(Wa.Wasm.step.peeked(_, pg, lm, gs, k, ls, res, stk, loc), callers) ==
      Q.Cfg(k, ls, res, Con{Y.V32(m, U32.add(x, o)), stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}
  {==}

# a load of a byte inside the memory
def load8.step(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +x: U32, +k: List<&2, Wa.Wasm.Instr>,
  +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  hin: {Wa.Wasm.inside(pg, x, 0, 1) == True{} : Bool}) ->
  {S.msteps(1n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.load8_u{0}, k}, ls, res, Con{x, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(k, ls, res, Con{Sd.Byte.to_u32(Y.R8(m, U32.add(x, 0))), stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}:
  %Equal.sym(Bool, Wa.Wasm.inside(pg, x, 0, 1), True{}, hin) :
    {S.mstep.of(Wa.Wasm.step.loaded(_, U32.is_eq(1, 4), U32.add(x, 0), k, ls, res, stk, loc, Wa.Wasm.Memory{pg, lm, gs, m}), callers) ==
      Q.Cfg(k, ls, res, Con{Sd.Byte.to_u32(Y.R8(m, U32.add(x, 0))), stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}
  %Equal.sym(Wa.Wasm.Peek<Word(8n)>, Wa.Wasm.read8(m, U32.add(x, 0)), Wa.Wasm.Peek{Y.R8(m, U32.add(x, 0)), m}, Y.read8.eq(m, U32.add(x, 0))) :
    {S.mstep.of(Wa.Wasm.step.peeked(Wa.Wasm.peek.value(_), pg, lm, gs, k, ls, res, stk, loc), callers) ==
      Q.Cfg(k, ls, res, Con{Sd.Byte.to_u32(Y.R8(m, U32.add(x, 0))), stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}
  {==}

def fix.top(-N: Nat, -ts: List<&2, Wa.Wasm.Type>, -fns: List<&2, Wa.Wasm.Func>, -X: S.MStep, -k: List<&2, Wa.Wasm.Instr>,
  -ls: List<&2, Wa.Wasm.Label>, -res: Nat, -stk: List<&2, U32>, -loc: List<&2, U32>, -callers: List<&2, Wa.Wasm.Frame>, -mem: Wa.Wasm.Memory,
  -x: U32, -y: U32, h: {S.msteps(N, ts, fns, X) == Q.Cfg(k, ls, res, Con{x, stk}, loc, callers, mem) : S.MStep}, e: {x == y : U32}) ->
  {S.msteps(N, ts, fns, X) == Q.Cfg(k, ls, res, Con{y, stk}, loc, callers, mem) : S.MStep}:
  %e : {S.msteps(N, ts, fns, X) == Q.Cfg(k, ls, res, Con{_, stk}, loc, callers, mem) : S.MStep}
  h

# The simulation of expressions
# -----------------------------

def sim.expr.byte(in_func: Bool, +base: U32, +i1: Cr.Cir.Expr, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +v: U32,
  +ev: {Cr.Cir.eval.in(in_func, Cr.Cir.Expr.byte{i1}, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == Some{v} : Maybe<&2, U32>},
  +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>,
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +eloc: ExprLoc(in_func, base, a, n, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hG: {N.D(16n, G) == W : Nat},
  hi: @K1: List<&2, Wa.Wasm.Instr> -> @x: U32 ->
    {Cr.Cir.eval.in(in_func, i1, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == Some{x} : Maybe<&2, U32>} ->
    {S.msteps(cost(i1), ts, fns, Q.Cfg(Cr.Cir.code.expr(base, i1, K1), ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
      Q.Cfg(K1, ls, res, Con{x, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}) ->
  {S.msteps(Nat.add(cost(i1), 3n), ts, fns, Q.Cfg(Cr.Cir.code.expr(base, Cr.Cir.Expr.byte{i1}, k), ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(k, ls, res, Con{v, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}:
  match in_func:
    case True{}:
      Empty.absurd({S.msteps(Nat.add(cost(i1), 3n), ts, fns, Q.Cfg(Cr.Cir.code.expr(base, Cr.Cir.Expr.byte{i1}, k), ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
        Q.Cfg(k, ls, res, Con{v, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}, Q.none.some(v, ev))
    case False{}:
      (+eb, +erest) = eloc
      (+e0, +erest2) = erest
      +st = Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)
      +MM = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +mi = Cr.Cir.eval.in(False{}, i1, st)
      +x = D(mi)
      +K3 = {Con{Wa.Wasm.Instr.load8_u{0}, k} : List<&2, Wa.Wasm.Instr>}
      +K2 = {Con{Cr.Cir.i.op(Wa.Wasm.Op.add{}), K3} : List<&2, Wa.Wasm.Instr>}
      +K1 = {Con{Cr.Cir.i.get(0), K2} : List<&2, Wa.Wasm.Instr>}
      +hsub = hi(K1, x, inv.byte.i(mi, inp, v, ev))
      +bv = D8(BI(mi, inp))
      +ax = U32.add(x, a)
      +rb = Y.R8(m, U32.add(ax, 0))
      +X0 = Q.Cfg(Cr.Cir.code.expr(base, i1, K1), ls, res, stk, loc, callers, MM)
      +X1 = Q.Cfg(K1, ls, res, Con{x, stk}, loc, callers, MM)
      +X1a = Q.Cfg(K2, ls, res, Con{a, Con{x, stk}}, loc, callers, MM)
      +X2 = Q.Cfg(K3, ls, res, Con{ax, stk}, loc, callers, MM)
      +X3 = Q.Cfg(k, ls, res, Con{Sd.Byte.to_u32(rb), stk}, loc, callers, MM)
      +hget = fix.top(1n, ts, fns, X1, K2, ls, res, Con{x, stk}, loc, callers, MM,
        Maybe.default(&2, U32, List.get(&2, U32, loc, 0n), 0), a, {==},
        Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), List.get(&2, U32, loc, 0n), Some{a}, e0))
      +hld = load8.step(ts, fns, ax, k, ls, res, stk, loc, callers, pg, lm, gs, m,
        Q.q.byte.in(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, W, hW, hG, x, bv, inv.byte.b(mi, inp, v, ev)))
      +val = Equal.trans(U32, Sd.Byte.to_u32(rb), Sd.Byte.to_u32(bv), v,
        Equal.cong(Word(8n), U32, z => Sd.Byte.to_u32(z), rb, bv, Q.q.byte.val(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, x, bv, inv.byte.b(mi, inp, v, ev))),
        inv.byte.v(mi, inp, v, ev))
      fix.top(Nat.add(cost(i1), 3n), ts, fns, X0, k, ls, res, stk, loc, callers, MM, Sd.Byte.to_u32(rb), v,
        S.steps.then(cost(i1), 3n, ts, fns, X0, X1, X3, hsub,
          S.steps.then(1n, 2n, ts, fns, X1, X1a, X3, hget,
            S.steps.then(1n, 1n, ts, fns, X1a, X2, X3, {==}, hld))), val)

def sim.expr.size(in_func: Bool, +base: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +v: U32,
  +ev: {Cr.Cir.eval.in(in_func, Cr.Cir.Expr.size{}, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == Some{v} : Maybe<&2, U32>},
  +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>,
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +eloc: ExprLoc(in_func, base, a, n, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m)) ->
  {S.msteps(1n, ts, fns, Q.Cfg(Con{Cr.Cir.i.get(1), k}, ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(k, ls, res, Con{v, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}:
  match in_func:
    case True{}:
      Empty.absurd({S.msteps(1n, ts, fns, Q.Cfg(Con{Cr.Cir.i.get(1), k}, ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
        Q.Cfg(k, ls, res, Con{v, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}, Q.none.some(v, ev))
    case False{}:
      (+eb, +erest) = eloc
      (+e0, +erest2) = erest
      (+e1, +edrop) = erest2
      +MM = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +en = Equal.trans(U32, Maybe.default(&2, U32, List.get(&2, U32, loc, 1n), 0), n, v,
        Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), List.get(&2, U32, loc, 1n), Some{n}, e1),
        Equal.trans(U32, n, Cr.Wasm.encode.len(Word(8n), inp), v, Q.q.size(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI),
          Q.some.inj(Cr.Wasm.encode.len(Word(8n), inp), v, ev)))
      fix.top(1n, ts, fns, Q.Cfg(Con{Cr.Cir.i.get(1), k}, ls, res, stk, loc, callers, MM), k, ls, res, stk, loc, callers, MM,
        Maybe.default(&2, U32, List.get(&2, U32, loc, 1n), 0), v, {==}, en)

# when Cir.eval.in(in_func, e, st) gives v, the code of e pushes v in cost(e)
# steps, preserving all locals and callers
def sim.expr(e: Cr.Cir.Expr, +in_func: Bool, +base: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +v: U32,
  +ev: {Cr.Cir.eval.in(in_func, e, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == Some{v} : Maybe<&2, U32>},
  +R: Nat, +MX: U32, +ok: {ok.expr(e, R) == True{} : Bool}, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>,
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +eloc: ExprLoc(in_func, base, a, n, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat}) ->
  {S.msteps(cost(e), ts, fns, Q.Cfg(Cr.Cir.code.expr(base, e, k), ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(k, ls, res, Con{v, stk}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}:
  match e:
    case Cr.Cir.Expr.const{+c}:
      +MM = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      fix.top(1n, ts, fns, Q.Cfg(Con{Cr.Cir.i.const(c), k}, ls, res, stk, loc, callers, MM), k, ls, res, stk, loc, callers, MM, c, v, {==}, Q.some.inj(c, v, ev))
    case Cr.Cir.Expr.get{+r}:
      +MM = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +e1 = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, loc, U32.to_nat(Cr.Cir.l.of(base, r))), List.get(&2, U32, rg, r), Some{v},
        loc.get(in_func, base, a, n, rg, loc, eloc, r, R, MX, ok, hR), ev)
      fix.top(1n, ts, fns, Q.Cfg(Con{Cr.Cir.i.get(Cr.Cir.l.of(base, r)), k}, ls, res, stk, loc, callers, MM), k, ls, res, stk, loc, callers, MM,
        Maybe.default(&2, U32, List.get(&2, U32, loc, U32.to_nat(Cr.Cir.l.of(base, r))), 0), v, {==},
        Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), List.get(&2, U32, loc, U32.to_nat(Cr.Cir.l.of(base, r))), Some{v}, e1))
    case Cr.Cir.Expr.op{+o, +a1, +b1}:
      +st = Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)
      +MM = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +ma = Cr.Cir.eval.in(in_func, a1, st)
      +mb = Cr.Cir.eval.in(in_func, b1, st)
      +va = D(ma)
      +vb = D(mb)
      +K2 = {Con{Cr.Cir.i.op(Cr.Cir.op.wasm(o)), k} : List<&2, Wa.Wasm.Instr>}
      +K1 = Cr.Cir.code.expr(base, b1, K2)
      +ha = sim.expr(a1, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, va, inv.op.a(o, ma, mb, v, ev), R, MX,
        I.and.l(ok.expr(a1, R), ok.expr(b1, R), ok), hR, ts, fns, K1, ls, res, stk, P, G, a, n, loc, eloc, callers, gs, m, hI, W, hW, hP, hG)
      +hb = sim.expr(b1, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, vb, inv.op.b(o, ma, mb, v, ev), R, MX,
        I.and.r(ok.expr(a1, R), ok.expr(b1, R), ok), hR, ts, fns, K2, ls, res, Con{va, stk}, P, G, a, n, loc, eloc, callers, gs, m, hI, W, hW, hP, hG)
      +X0 = Q.Cfg(Cr.Cir.code.expr(base, a1, K1), ls, res, stk, loc, callers, MM)
      +X1 = Q.Cfg(K1, ls, res, Con{va, stk}, loc, callers, MM)
      +X2 = Q.Cfg(K2, ls, res, Con{vb, Con{va, stk}}, loc, callers, MM)
      +X3 = Q.Cfg(k, ls, res, Con{Wa.Wasm.op(Cr.Cir.op.wasm(o), va, vb), stk}, loc, callers, MM)
      fix.top(Nat.add(cost(a1), Nat.add(cost(b1), 1n)), ts, fns, X0, k, ls, res, stk, loc, callers, MM,
        Wa.Wasm.op(Cr.Cir.op.wasm(o), va, vb), v,
        S.steps.then(cost(a1), Nat.add(cost(b1), 1n), ts, fns, X0, X1, X3, ha, S.steps.then(cost(b1), 1n, ts, fns, X1, X2, X3, hb, {==})),
        inv.op.v(o, ma, mb, v, ev))
    case Cr.Cir.Expr.eqz{+a1}:
      +st = Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)
      +MM = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +ma = Cr.Cir.eval.in(in_func, a1, st)
      +va = D(ma)
      +K1 = {Con{Wa.Wasm.Instr.eqz{}, k} : List<&2, Wa.Wasm.Instr>}
      +ha = sim.expr(a1, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, va, inv.eqz.a(ma, v, ev), R, MX, ok, hR,
        ts, fns, K1, ls, res, stk, P, G, a, n, loc, eloc, callers, gs, m, hI, W, hW, hP, hG)
      +X0 = Q.Cfg(Cr.Cir.code.expr(base, a1, K1), ls, res, stk, loc, callers, MM)
      +X1 = Q.Cfg(K1, ls, res, Con{va, stk}, loc, callers, MM)
      +X2 = Q.Cfg(k, ls, res, Con{Bool.to_u32(U32.is_zero(va)), stk}, loc, callers, MM)
      fix.top(Nat.add(cost(a1), 1n), ts, fns, X0, k, ls, res, stk, loc, callers, MM,
        Bool.to_u32(U32.is_zero(va)), v, S.steps.then(cost(a1), 1n, ts, fns, X0, X1, X2, ha, {==}), inv.eqz.v(ma, v, ev))
    case Cr.Cir.Expr.field{+kf, +c1}:
      +st = Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)
      +MM = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +mc = Cr.Cir.eval.in(in_func, c1, st)
      +i = D(mc)
      +o = U32.shln(U32.from_nat(kf), 2n)
      +K2 = {Con{Wa.Wasm.Instr.load{o}, k} : List<&2, Wa.Wasm.Instr>}
      +K1 = Cr.Cir.code.at(K2)
      +okk = I.and.l(Nat.is_le(kf, 3n), ok.expr(c1, R), ok)
      +okc = I.and.r(Nat.is_le(kf, 3n), ok.expr(c1, R), ok)
      +cel = inv.field.ok(kf, mc, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, v, ev)
      +hc = sim.expr(c1, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, i, inv.field.c(kf, mc, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, v, ev),
        R, MX, okc, hR, ts, fns, K1, ls, res, stk, P, G, a, n, loc, eloc, callers, gs, m, hI, W, hW, hP, hG)
      +X0 = Q.Cfg(Cr.Cir.code.expr(base, c1, K1), ls, res, stk, loc, callers, MM)
      +X1 = Q.Cfg(K1, ls, res, Con{i, stk}, loc, callers, MM)
      +X2 = Q.Cfg(K2, ls, res, Con{Cr.Cir.at(i), stk}, loc, callers, MM)
      +VW = Y.V32(m, U32.add(Cr.Cir.at(i), o))
      +X3 = Q.Cfg(k, ls, res, Con{VW, stk}, loc, callers, MM)
      +hat = at.steps(ts, fns, i, K2, ls, res, stk, loc, callers, MM)
      +hld = load.step(ts, fns, o, Cr.Cir.at(i), k, ls, res, stk, loc, callers, pg, lm, gs, m,
        Q.q.field.in(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG, i, kf, cel, okk))
      +val = Equal.trans(U32, VW, Cr.Cir.Cell.get(kf, Cr.Cir.Cells.get(cl, i)), v,
        Q.q.field.val(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, i, kf, cel, okk),
        inv.field.v(kf, mc, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, v, ev))
      fix.top(Nat.add(cost(c1), 3n), ts, fns, X0, k, ls, res, stk, loc, callers, MM, VW, v,
        S.steps.then(cost(c1), 3n, ts, fns, X0, X1, X3, hc, S.steps.then(2n, 1n, ts, fns, X1, X2, X3, hat, hld)), val)
    case Cr.Cir.Expr.byte{+i1}:
      sim.expr.byte(in_func, base, i1, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, v, ev, ts, fns, k, ls, res, stk,
        P, G, a, n, loc, eloc, callers, gs, m, hI, W, hW, hG,
        K1 => x => ev1 => sim.expr(i1, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, x, ev1, R, MX, ok, hR,
          ts, fns, K1, ls, res, stk, P, G, a, n, loc, eloc, callers, gs, m, hI, W, hW, hP, hG))
    case Cr.Cir.Expr.size{}:
      sim.expr.size(in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, v, ev, ts, fns, k, ls, res, stk,
        P, G, a, n, loc, eloc, callers, gs, m, hI)

# Inversions and simulation of Cir.eval.many
# ------------------------------------------

def DL(m: Maybe<&2, List<&2, U32>>) -> List<&2, U32>:
  Maybe.default(&2, List<&2, U32>, m, Nil{})

def is.someL(x: Maybe<&2, List<&2, U32>>) -> Data:
  match x:
    case None{}:
      Empty
    case Some{_}:
      Unit

def none.someL(-y: List<&2, U32>, e: {None{} == Some{y} : Maybe<&2, List<&2, U32>>}) -> Empty:
  %Equal.sym(Maybe<&2, List<&2, U32>>, None{}, Some{y}, e) : is.someL(_)
  Unit{}

def someL.inj(-x: List<&2, U32>, -y: List<&2, U32>, e: {Some{x} == Some{y} : Maybe<&2, List<&2, U32>>}) -> {x == y : List<&2, U32>}:
  Equal.cong(Maybe<&2, List<&2, U32>>, List<&2, U32>, z => Maybe.default(&2, List<&2, U32>, z, Nil{}), Some{x}, Some{y}, e)

def inv.many.h(mh: Maybe<&2, U32>, mt: Maybe<&2, List<&2, U32>>, -vs: List<&2, U32>,
  e: {Cr.Cir.eval.many.cons(mh, mt) == Some{vs} : Maybe<&2, List<&2, U32>>}) -> {mh == Some{D(mh)} : Maybe<&2, U32>}:
  match mh mt:
    case Some{+x} Some{+xs}:
      {==}
    case Some{+x} None{}:
      {==}
    case None{} _:
      Empty.absurd({None{} == Some{D(None{})} : Maybe<&2, U32>}, none.someL(vs, e))

def inv.many.t(mh: Maybe<&2, U32>, mt: Maybe<&2, List<&2, U32>>, -vs: List<&2, U32>,
  e: {Cr.Cir.eval.many.cons(mh, mt) == Some{vs} : Maybe<&2, List<&2, U32>>}) -> {mt == Some{DL(mt)} : Maybe<&2, List<&2, U32>>}:
  match mh mt:
    case Some{+x} Some{+xs}:
      {==}
    case None{} Some{+xs}:
      {==}
    case _ None{}:
      Empty.absurd({None{} == Some{DL(None{})} : Maybe<&2, List<&2, U32>>}, none.someL(vs, e))

def inv.many.v(mh: Maybe<&2, U32>, mt: Maybe<&2, List<&2, U32>>, -vs: List<&2, U32>,
  e: {Cr.Cir.eval.many.cons(mh, mt) == Some{vs} : Maybe<&2, List<&2, U32>>}) -> {Con{D(mh), DL(mt)} == vs : List<&2, U32>}:
  match mh mt:
    case Some{+x} Some{+xs}:
      someL.inj(Con{x, xs}, vs, e)
    case None{} _:
      Empty.absurd({Con{D(None{}), DL(mt)} == vs : List<&2, U32>}, none.someL(vs, e))
    case Some{+x} None{}:
      Empty.absurd({Con{x, DL(None{})} == vs : List<&2, U32>}, none.someL(vs, e))

def revgo.app.u32(xs: List<&2, U32>, +acc: List<&2, U32>) ->
  {List.reverse.go(&2, U32, xs, acc) == List.append(&2, U32, List.reverse.go(&2, U32, xs, Nil{}), acc) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(List<&2, U32>, List.reverse.go(&2, U32, t, Con{h, acc}),
        List.append(&2, U32, List.reverse.go(&2, U32, t, Nil{}), Con{h, acc}),
        List.append(&2, U32, List.reverse.go(&2, U32, t, [h]), acc),
        revgo.app.u32(t, Con{h, acc}),
        Equal.trans(List<&2, U32>, List.append(&2, U32, List.reverse.go(&2, U32, t, Nil{}), Con{h, acc}),
          List.append(&2, U32, List.append(&2, U32, List.reverse.go(&2, U32, t, Nil{}), [h]), acc),
          List.append(&2, U32, List.reverse.go(&2, U32, t, [h]), acc),
          Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, List.reverse.go(&2, U32, t, Nil{}), [h]), acc),
            List.append(&2, U32, List.reverse.go(&2, U32, t, Nil{}), Con{h, acc}), M.app.assoc(U32, List.reverse.go(&2, U32, t, Nil{}), [h], acc)),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, acc),
            List.append(&2, U32, List.reverse.go(&2, U32, t, Nil{}), [h]), List.reverse.go(&2, U32, t, [h]),
            Equal.sym(List<&2, U32>, List.reverse.go(&2, U32, t, [h]), List.append(&2, U32, List.reverse.go(&2, U32, t, Nil{}), [h]), revgo.app.u32(t, [h])))))

def rev.cons.app(+v: U32, +vt: List<&2, U32>, +stk: List<&2, U32>) ->
  {List.append(&2, U32, List.reverse(&2, U32, vt), Con{v, stk}) == List.append(&2, U32, List.reverse(&2, U32, Con{v, vt}), stk) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.append(&2, U32, List.reverse(&2, U32, vt), Con{v, stk}),
    List.append(&2, U32, List.append(&2, U32, List.reverse(&2, U32, vt), [v]), stk),
    List.append(&2, U32, List.reverse(&2, U32, Con{v, vt}), stk),
    Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, List.reverse(&2, U32, vt), [v]), stk),
      List.append(&2, U32, List.reverse(&2, U32, vt), Con{v, stk}), M.app.assoc(U32, List.reverse(&2, U32, vt), [v], stk)),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, stk),
      List.append(&2, U32, List.reverse(&2, U32, vt), [v]), List.reverse(&2, U32, Con{v, vt}),
      Equal.sym(List<&2, U32>, List.reverse(&2, U32, Con{v, vt}), List.append(&2, U32, List.reverse(&2, U32, vt), [v]), revgo.app.u32(vt, [v]))))

def sim.exprs(es: List<&2, Cr.Cir.Expr>, +in_func: Bool, +base: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +vs: List<&2, U32>,
  +ev: {Cr.Cir.eval.many(in_func, es, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == Some{vs} : Maybe<&2, List<&2, U32>>},
  +R: Nat, +MX: U32, +ok: {ok.exprs(es, R) == True{} : Bool}, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>,
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +eloc: ExprLoc(in_func, base, a, n, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat}) ->
  {S.msteps(cost.many(es), ts, fns, Q.Cfg(Cr.Cir.code.exprs(base, es, k), ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(k, ls, res, List.append(&2, U32, List.reverse(&2, U32, vs), stk), loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}:
  match es:
    case Nil{}:
      +MM = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +ev0 = someL.inj(Nil{}, vs, ev)
      %ev0 : {Q.Cfg(k, ls, res, stk, loc, callers, MM) == Q.Cfg(k, ls, res, List.append(&2, U32, List.reverse(&2, U32, _), stk), loc, callers, MM) : S.MStep}
      {==}
    case Con{+e, +rest}:
      +st = Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)
      +MM = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +mh = Cr.Cir.eval.in(in_func, e, st)
      +mt = Cr.Cir.eval.many(in_func, rest, st)
      +vh = D(mh)
      +vt = DL(mt)
      +K1 = Cr.Cir.code.exprs(base, rest, k)
      +hh = sim.expr(e, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, vh, inv.many.h(mh, mt, vs, ev), R, MX,
        I.and.l(ok.expr(e, R), ok.exprs(rest, R), ok), hR, ts, fns, K1, ls, res, stk, P, G, a, n, loc, eloc, callers, gs, m, hI, W, hW, hP, hG)
      +ht = sim.exprs(rest, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, vt, inv.many.t(mh, mt, vs, ev), R, MX,
        I.and.r(ok.expr(e, R), ok.exprs(rest, R), ok), hR, ts, fns, k, ls, res, Con{vh, stk}, P, G, a, n, loc, eloc, callers, gs, m, hI, W, hW, hP, hG)
      +X0 = Q.Cfg(Cr.Cir.code.expr(base, e, K1), ls, res, stk, loc, callers, MM)
      +X1 = Q.Cfg(K1, ls, res, Con{vh, stk}, loc, callers, MM)
      +X2 = Q.Cfg(k, ls, res, List.append(&2, U32, List.reverse(&2, U32, vt), Con{vh, stk}), loc, callers, MM)
      +hstep = S.steps.then(cost(e), cost.many(rest), ts, fns, X0, X1, X2, hh, ht)
      +estk = Equal.trans(List<&2, U32>, List.append(&2, U32, List.reverse(&2, U32, vt), Con{vh, stk}),
        List.append(&2, U32, List.reverse(&2, U32, Con{vh, vt}), stk),
        List.append(&2, U32, List.reverse(&2, U32, vs), stk),
        rev.cons.app(vh, vt, stk),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, List.reverse(&2, U32, z), stk), Con{vh, vt}, vs, inv.many.v(mh, mt, vs, ev)))
      Equal.trans(S.MStep, S.msteps(Nat.add(cost(e), cost.many(rest)), ts, fns, X0), X2,
        Q.Cfg(k, ls, res, List.append(&2, U32, List.reverse(&2, U32, vs), stk), loc, callers, MM),
        hstep,
        Equal.cong(List<&2, U32>, S.MStep, z => Q.Cfg(k, ls, res, z, loc, callers, MM),
          List.append(&2, U32, List.reverse(&2, U32, vt), Con{vh, stk}), List.append(&2, U32, List.reverse(&2, U32, vs), stk), estk))
