# Frames of Cir code
# ==================
#
# The WASM code that Cir.code.stmt writes for a Cir statement fits a frames
# table (frames.bend) when the statement's calls do: a cell's alloc, make
# and release are the WASM functions 2, 3 and 4, a Cir function fn is 5 + fn,
# and nothing else that Cir writes is a call.

import Base
import ../../Wasm/i32/impl.bend as Wa
import ../need_big.bend as PN
import ./impl.bend as Cr
import ./frames.bend as Fr

# each call of the statement is of a function that needs at most e frames
def cir.fits(+tb: List<&2, Nat>, +e: Nat, s: Cr.Cir.Stmt) -> Bool:
  match s:
    case Cr.Cir.Stmt.alloc{_}:
      Nat.is_le(Fr.tb.at(tb, 2), e)
    case Cr.Cir.Stmt.make{_, _, _, _, _}:
      Nat.is_le(Fr.tb.at(tb, 3), e)
    case Cr.Cir.Stmt.release{_}:
      Nat.is_le(Fr.tb.at(tb, 4), e)
    case Cr.Cir.Stmt.call{fn, _, _, _}:
      Nat.is_le(Fr.tb.at(tb, U32.add(5, fn)), e)
    case Cr.Cir.Stmt.seq{a, b}:
      cir.fits(tb, e, a) && cir.fits(tb, e, b)
    case Cr.Cir.Stmt.if{_, t, f}:
      cir.fits(tb, e, t) && cir.fits(tb, e, f)
    case Cr.Cir.Stmt.arm{inner, body, _}:
      cir.fits(tb, e, inner) && cir.fits(tb, e, body)
    case Cr.Cir.Stmt.switch_end{inner, other}:
      cir.fits(tb, e, inner) && cir.fits(tb, e, other)
    case Cr.Cir.Stmt.while{_, body}:
      cir.fits(tb, e, body)
    case _:
      True{}

# Code that makes no call
# -----------------------

def tr.expr(+tb: List<&2, Nat>, +e: Nat, +base: U32, x: Cr.Cir.Expr, +acc: List<&2, Wa.Wasm.Instr>,
  ha: PN.T(Fr.fits(tb, e, acc))) -> PN.T(Fr.fits(tb, e, Cr.Cir.code.expr(base, x, acc))):
  match x:
    case Cr.Cir.Expr.const{n}:
      ha
    case Cr.Cir.Expr.get{r}:
      ha
    case Cr.Cir.Expr.op{+o, +a, +b}:
      tr.expr(tb, e, base, a, Cr.Cir.code.expr(base, b, Con{Cr.Cir.i.op(Cr.Cir.op.wasm(o)), acc}),
        tr.expr(tb, e, base, b, Con{Cr.Cir.i.op(Cr.Cir.op.wasm(o)), acc}, ha))
    case Cr.Cir.Expr.eqz{+a}:
      tr.expr(tb, e, base, a, Con{Wa.Wasm.Instr.eqz{}, acc}, ha)
    case Cr.Cir.Expr.field{+k, +c}:
      tr.expr(tb, e, base, c, Cr.Cir.code.at(Con{Wa.Wasm.Instr.load{U32.shln(U32.from_nat(k), 2n)}, acc}), ha)
    case Cr.Cir.Expr.byte{+i}:
      tr.expr(tb, e, base, i, Con{Cr.Cir.i.get(0), Con{Cr.Cir.i.op(Wa.Wasm.Op.add{}), Con{Wa.Wasm.Instr.load8_u{0}, acc}}}, ha)
    case Cr.Cir.Expr.size{}:
      ha

def tr.exprs(+tb: List<&2, Nat>, +e: Nat, +base: U32, xs: List<&2, Cr.Cir.Expr>, +acc: List<&2, Wa.Wasm.Instr>,
  ha: PN.T(Fr.fits(tb, e, acc))) -> PN.T(Fr.fits(tb, e, Cr.Cir.code.exprs(base, xs, acc))):
  match xs:
    case Nil{}:
      ha
    case Con{+x, +rest}:
      tr.expr(tb, e, base, x, Cr.Cir.code.exprs(base, rest, acc), tr.exprs(tb, e, base, rest, acc, ha))

def tr.consts(+tb: List<&2, Nat>, +e: Nat, xs: List<&2, U32>, +acc: List<&2, Wa.Wasm.Instr>,
  ha: PN.T(Fr.fits(tb, e, acc))) -> PN.T(Fr.fits(tb, e, Cr.Cir.code.consts(xs, acc))):
  match xs:
    case Nil{}:
      ha
    case Con{x, +rest}:
      tr.consts(tb, e, rest, acc, ha)

def tr.oom(+tb: List<&2, Nat>, +e: Nat, oom: List<&2, U32>, +d: Nat) ->
  PN.T(Fr.fits(tb, e, [Cr.Cir.code.oom(oom, d)])):
  match oom:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      Fr.and.true(Fr.fits(tb, e, Cr.Cir.code.consts(Con{x, rest}, [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}])),
        tr.consts(tb, e, Con{x, rest}, [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}], Unit{}))

def tr.check_oom(+tb: List<&2, Nat>, +e: Nat, +r: U32, +oom: List<&2, U32>, +d: Nat, +acc: List<&2, Wa.Wasm.Instr>,
  ha: PN.T(Fr.fits(tb, e, acc))) -> PN.T(Fr.fits(tb, e, Cr.Cir.code.check_oom(r, oom, d, acc))):
  Fr.and.i(Fr.fits(tb, e, [Cr.Cir.i.get(r), Cr.Cir.i.const(0), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0},
    Cr.Cir.code.oom(oom, 1n+d)]), Fr.fits(tb, e, acc), tr.oom(tb, e, oom, 1n+d), ha)

def tr.pops(+tb: List<&2, Nat>, +e: Nat, +base: U32, dsts: List<&2, Nat>, +acc: List<&2, Wa.Wasm.Instr>,
  ha: PN.T(Fr.fits(tb, e, acc))) -> PN.T(Fr.fits(tb, e, Cr.Cir.code.pops(base, dsts, acc))):
  match dsts:
    case Nil{}:
      ha
    case Con{+r, +rest}:
      tr.pops(tb, e, base, rest, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), acc}, ha)

def tr.call_oom(+tb: List<&2, Nat>, +e: Nat, +base: U32, oz: Bool, dsts: List<&2, Nat>, +oom: List<&2, U32>, +d: Nat,
  +acc: List<&2, Wa.Wasm.Instr>, ha: PN.T(Fr.fits(tb, e, acc))) ->
  PN.T(Fr.fits(tb, e, Cr.Cir.code.call_oom(base, oz, dsts, oom, d, acc))):
  match oz dsts:
    case True{} Con{+r, rest}:
      tr.check_oom(tb, e, Cr.Cir.l.of(base, r), oom, d, acc, ha)
    case True{} Nil{}:
      ha
    case False{} _:
      ha

def tr.result(+tb: List<&2, Nat>, +e: Nat, ok: Bool, +d: Nat) ->
  PN.T(Fr.fits(tb, e, List.append(&2, Wa.Wasm.Instr, Cr.Cir.code.result(ok), [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}]))):
  match ok:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def tr.emit(+tb: List<&2, Nat>, +e: Nat, +base: U32, v: Cr.Cir.Expr, +d: Nat, +acc: List<&2, Wa.Wasm.Instr>,
  ha: PN.T(Fr.fits(tb, e, acc))) -> PN.T(Fr.fits(tb, e, Cr.Cir.code.emit(base, v, d, acc))):
  tr.expr(tb, e, base, v, Con{Wa.Wasm.Instr.store8{0}, Con{Cr.Cir.i.get(Cr.Cir.l.outn()), Con{Cr.Cir.i.const(1),
    Con{Cr.Cir.i.op(Wa.Wasm.Op.add{}), Con{Cr.Cir.i.set(Cr.Cir.l.outn()), acc}}}}}, ha)

# Statements
# ----------

# the code of a statement whose calls fit, before code that fits, fits
def tr.stmt(+tb: List<&2, Nat>, +e: Nat, +base: U32, +oom: List<&2, U32>, s: Cr.Cir.Stmt, +d: Nat, +acc: List<&2, Wa.Wasm.Instr>,
  +hs: PN.T(cir.fits(tb, e, s)), +ha: PN.T(Fr.fits(tb, e, acc))) ->
  PN.T(Fr.fits(tb, e, Cr.Cir.code.stmt(base, oom, s, d, acc))):
  match s:
    case Cr.Cir.Stmt.nop{}:
      ha
    case Cr.Cir.Stmt.set{+r, +x}:
      tr.expr(tb, e, base, x, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), acc}, ha)
    case Cr.Cir.Stmt.store{+k, +c, +v}:
      tr.expr(tb, e, base, c, Cr.Cir.code.at(Cr.Cir.code.expr(base, v, Con{Wa.Wasm.Instr.store{U32.shln(U32.from_nat(k), 2n)}, acc})),
        tr.expr(tb, e, base, v, Con{Wa.Wasm.Instr.store{U32.shln(U32.from_nat(k), 2n)}, acc}, ha))
    case Cr.Cir.Stmt.alloc{+r}:
      Fr.and.i(Nat.is_le(Fr.tb.at(tb, 2), e), Fr.fits(tb, e, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r), oom, d, acc)}),
        hs, tr.check_oom(tb, e, Cr.Cir.l.of(base, r), oom, d, acc, ha))
    case Cr.Cir.Stmt.make{+r, +f0, +f1, +f2, +f3}:
      +tail : List<&2, Wa.Wasm.Instr> = Con{Wa.Wasm.Instr.call{3}, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r), oom, d, acc)}}
      +h3 : PN.T(Fr.fits(tb, e, tail)) =
        Fr.and.i(Nat.is_le(Fr.tb.at(tb, 3), e), Fr.fits(tb, e, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r), oom, d, acc)}),
          hs, tr.check_oom(tb, e, Cr.Cir.l.of(base, r), oom, d, acc, ha))
      tr.expr(tb, e, base, f0, Cr.Cir.code.expr(base, f1, Cr.Cir.code.expr(base, f2, Cr.Cir.code.expr(base, f3, tail))),
        tr.expr(tb, e, base, f1, Cr.Cir.code.expr(base, f2, Cr.Cir.code.expr(base, f3, tail)),
          tr.expr(tb, e, base, f2, Cr.Cir.code.expr(base, f3, tail),
            tr.expr(tb, e, base, f3, tail, h3))))
    case Cr.Cir.Stmt.release{+c}:
      tr.expr(tb, e, base, c, Con{Wa.Wasm.Instr.call{4}, acc}, Fr.and.i(Nat.is_le(Fr.tb.at(tb, 4), e), Fr.fits(tb, e, acc), hs, ha))
    case Cr.Cir.Stmt.emit{+v}:
      tr.emit(tb, e, base, v, d, acc, ha)
    case Cr.Cir.Stmt.seq{+a, +b}:
      tr.stmt(tb, e, base, oom, a, d, Cr.Cir.code.stmt(base, oom, b, d, acc),
        Fr.and.l(cir.fits(tb, e, a), cir.fits(tb, e, b), hs),
        tr.stmt(tb, e, base, oom, b, d, acc, Fr.and.r(cir.fits(tb, e, a), cir.fits(tb, e, b), hs), ha))
    case Cr.Cir.Stmt.if{+c, +t, +f}:
      +inner : List<&2, Wa.Wasm.Instr> = Cr.Cir.code.expr(base, c, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{0},
        Cr.Cir.code.stmt(base, oom, t, 2n+d, [Wa.Wasm.Instr.br{1}])}})
      +hi : PN.T(Fr.fits(tb, e, inner)) =
        tr.expr(tb, e, base, c, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.stmt(base, oom, t, 2n+d, [Wa.Wasm.Instr.br{1}])}},
          tr.stmt(tb, e, base, oom, t, 2n+d, [Wa.Wasm.Instr.br{1}], Fr.and.l(cir.fits(tb, e, t), cir.fits(tb, e, f), hs), Unit{}))
      +he : PN.T(Fr.fits(tb, e, Cr.Cir.code.stmt(base, oom, f, 1n+d, []))) =
        tr.stmt(tb, e, base, oom, f, 1n+d, [], Fr.and.r(cir.fits(tb, e, t), cir.fits(tb, e, f), hs), Unit{})
      Fr.and.i(Fr.fits(tb, e, inner) && Fr.fits(tb, e, Cr.Cir.code.stmt(base, oom, f, 1n+d, [])), Fr.fits(tb, e, acc),
        Fr.and.i(Fr.fits(tb, e, inner), Fr.fits(tb, e, Cr.Cir.code.stmt(base, oom, f, 1n+d, [])), hi, he), ha)
    case Cr.Cir.Stmt.br_table{+x, +n}:
      Fr.and.i(Fr.fits(tb, e, Cr.Cir.code.expr(base, x, [Wa.Wasm.Instr.br_table{Cr.Cir.code.iota(n, 0), U32.from_nat(n)}])), Fr.fits(tb, e, acc),
        tr.expr(tb, e, base, x, [Wa.Wasm.Instr.br_table{Cr.Cir.code.iota(n, 0), U32.from_nat(n)}], Unit{}), ha)
    case Cr.Cir.Stmt.arm{+inner, +body, +rem}:
      +hb : PN.T(Fr.fits(tb, e, Cr.Cir.code.stmt(base, oom, body, 1n+d, [Wa.Wasm.Instr.br{U32.from_nat(rem)}]))) =
        tr.stmt(tb, e, base, oom, body, 1n+d, [Wa.Wasm.Instr.br{U32.from_nat(rem)}], Fr.and.r(cir.fits(tb, e, inner), cir.fits(tb, e, body), hs), Unit{})
      Fr.and.i(Fr.fits(tb, e, Cr.Cir.code.stmt(base, oom, inner, 1n+d, Cr.Cir.code.stmt(base, oom, body, 1n+d, [Wa.Wasm.Instr.br{U32.from_nat(rem)}]))),
        Fr.fits(tb, e, acc),
        tr.stmt(tb, e, base, oom, inner, 1n+d, Cr.Cir.code.stmt(base, oom, body, 1n+d, [Wa.Wasm.Instr.br{U32.from_nat(rem)}]),
          Fr.and.l(cir.fits(tb, e, inner), cir.fits(tb, e, body), hs), hb), ha)
    case Cr.Cir.Stmt.switch_end{+inner, +other}:
      +hb : PN.T(Fr.fits(tb, e, Cr.Cir.code.stmt(base, oom, other, 1n+d, []))) =
        tr.stmt(tb, e, base, oom, other, 1n+d, [], Fr.and.r(cir.fits(tb, e, inner), cir.fits(tb, e, other), hs), Unit{})
      Fr.and.i(Fr.fits(tb, e, Cr.Cir.code.stmt(base, oom, inner, 1n+d, Cr.Cir.code.stmt(base, oom, other, 1n+d, []))),
        Fr.fits(tb, e, acc),
        tr.stmt(tb, e, base, oom, inner, 1n+d, Cr.Cir.code.stmt(base, oom, other, 1n+d, []),
          Fr.and.l(cir.fits(tb, e, inner), cir.fits(tb, e, other), hs), hb), ha)
    case Cr.Cir.Stmt.while{+c, +body}:
      +lb : List<&2, Wa.Wasm.Instr> = Cr.Cir.code.expr(base, c, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1},
        Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])}})
      +hl : PN.T(Fr.fits(tb, e, lb)) =
        tr.expr(tb, e, base, c, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])}},
          tr.stmt(tb, e, base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}], hs, Unit{}))
      Fr.and.i(Fr.fits(tb, e, lb) && True{}, Fr.fits(tb, e, acc), Fr.and.true(Fr.fits(tb, e, lb), hl), ha)
    case Cr.Cir.Stmt.call{+fn, +args, +dsts, +oz}:
      +tail : List<&2, Wa.Wasm.Instr> = Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oz, dsts, oom, d, acc))
      tr.exprs(tb, e, base, args, Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, tail},
        Fr.and.i(Nat.is_le(Fr.tb.at(tb, U32.add(5, fn)), e), Fr.fits(tb, e, tail), hs,
          tr.pops(tb, e, base, dsts, Cr.Cir.code.call_oom(base, oz, dsts, oom, d, acc),
            tr.call_oom(tb, e, base, oz, dsts, oom, d, acc, ha))))
    case Cr.Cir.Stmt.halt{+st}:
      Fr.and.i(Fr.fits(tb, e, Con{Cr.Cir.i.const(st), Con{Cr.Cir.i.set(Cr.Cir.l.status()),
        List.append(&2, Wa.Wasm.Instr, Cr.Cir.code.result(U32.is_zero(st)), [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}])}}),
        Fr.fits(tb, e, acc), tr.result(tb, e, U32.is_zero(st), d), ha)

def cir.body(f: Cr.Cir.Func) -> Cr.Cir.Stmt:
  match f:
    case Cr.Cir.Func{_, _, body, _, _}:
      body

# the WASM function of a Cir function whose calls fit e frames fits them
def tr.func(+tb: List<&2, Nat>, +e: Nat, f: Cr.Cir.Func, +ti: U32, +bti: U32, hs: PN.T(cir.fits(tb, e, cir.body(f)))) ->
  PN.T(Fr.fits(tb, e, Fr.body.of(Some{Cr.Cir.func.compile(f, ti, bti)}))):
  match f:
    case Cr.Cir.Func{+p, +regs, +body, +ret, +oom}:
      Fr.and.true(Fr.fits(tb, e, Cr.Cir.code.stmt(0, oom, body, 0n, Cr.Cir.code.exprs(0, ret, []))),
        tr.stmt(tb, e, 0, oom, body, 0n, Cr.Cir.code.exprs(0, ret, []), hs, tr.exprs(tb, e, 0, ret, [], Unit{})))
