import Base
import ../../Shared/shared.bend as Sd
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/memory.bend as Mm
import ../shared/exec.bend as Ex
import ../i32/impl.bend as Old
import ./run_rel.bend as R
import ./run_lists.bend as Ls
import ./run_bytes.bend as By

# Run: one step
# =============
#
# A step of the model (exec.bend: Wasm.step) from a frame and a store in
# the old subset stands for the old model's step (Wasm/i32/impl.bend: Wasm.step) from
# their old frame and memory, and stays in the subset (R.sim.step).

# Stacks
# ------

def results.old(+stack: List<&2, Sx.Wasm.Value>, +n: Nat) ->
  {R.old.values(Ex.Wasm.results(stack, n)) == Old.Wasm.results(R.old.values(stack), n) : List<&2, U32>}:
  %Ls.take.old(stack, n) :
    {R.old.values(List.reverse.go(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stack, n), Nil{})) == List.reverse.go(&2, U32, _, Nil{}) : List<&2, U32>}
  Ls.reverse.old(List.take(&2, Sx.Wasm.Value, stack, n), Nil{})

def results.ok(+stack: List<&2, Sx.Wasm.Value>, +n: Nat, h: R.ok.values(stack)) -> R.ok.values(Ex.Wasm.results(stack, n)):
  Ls.reverse.ok(List.take(&2, Sx.Wasm.Value, stack, n), Nil{}, Ls.take.ok(stack, n, h), Unit{})

# the values that a branch keeps: n on top, over the stack cut to height h
def kept(+stack: List<&2, Sx.Wasm.Value>, +n: Nat, +h: Nat) -> List<&2, Sx.Wasm.Value>:
  List.append(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stack, n),
    List.drop(&2, Sx.Wasm.Value, stack, Nat.sub(List.length(&2, Sx.Wasm.Value, stack), h)))

def kept.old(+stack: List<&2, Sx.Wasm.Value>, +n: Nat, +h: Nat) ->
  {R.old.values(kept(stack, n, h)) ==
    List.append(&2, U32, List.take(&2, U32, R.old.values(stack), n),
      List.drop(&2, U32, R.old.values(stack), Nat.sub(List.length(&2, U32, R.old.values(stack)), h))) : List<&2, U32>}:
  +d = Nat.sub(List.length(&2, Sx.Wasm.Value, stack), h)
  %Equal.sym(Nat, List.length(&2, U32, R.old.values(stack)), List.length(&2, Sx.Wasm.Value, stack), Ls.length.old(stack)) :
    {R.old.values(kept(stack, n, h)) ==
      List.append(&2, U32, List.take(&2, U32, R.old.values(stack), n), List.drop(&2, U32, R.old.values(stack), Nat.sub(_, h))) : List<&2, U32>}
  %Ls.take.old(stack, n) :
    {R.old.values(kept(stack, n, h)) == List.append(&2, U32, _, List.drop(&2, U32, R.old.values(stack), d)) : List<&2, U32>}
  %Ls.drop.old(stack, d) :
    {R.old.values(kept(stack, n, h)) == List.append(&2, U32, R.old.values(List.take(&2, Sx.Wasm.Value, stack, n)), _) : List<&2, U32>}
  Ls.append.old(List.take(&2, Sx.Wasm.Value, stack, n), List.drop(&2, Sx.Wasm.Value, stack, d))

def kept.ok(+stack: List<&2, Sx.Wasm.Value>, +n: Nat, +h: Nat, +hs: R.ok.values(stack)) -> R.ok.values(kept(stack, n, h)):
  Ls.append.ok(List.take(&2, Sx.Wasm.Value, stack, n), List.drop(&2, Sx.Wasm.Value, stack, Nat.sub(List.length(&2, Sx.Wasm.Value, stack), h)),
    Ls.take.ok(stack, n, hs), Ls.drop.ok(stack, Nat.sub(List.length(&2, Sx.Wasm.Value, stack), h), hs))

# Steps
# -----

# a step to the next frame
def next.sim(
  +L: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>,
  +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +os: List<&2, U32>, +ol: List<&2, U32>, +om: Old.Wasm.Memory,
  e1: {R.old.values(stack) == os : List<&2, U32>}, e2: {R.old.values(locals) == ol : List<&2, U32>},
  e3: {R.old.mem(L, s) == om : Old.Wasm.Memory},
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(stack), hlo: R.ok.values(locals), hs: R.ok.store(s)
) -> R.sim.step(L, Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, stack, locals}, s},
    Old.Wasm.Step.next{Old.Wasm.Frame{R.old.instrs(rest), R.old.labels(labels), results, os, ol}, om}):
  %e1 : R.sim.step(L, Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, stack, locals}, s},
    Old.Wasm.Step.next{Old.Wasm.Frame{R.old.instrs(rest), R.old.labels(labels), results, _, ol}, om})
  %e2 : R.sim.step(L, Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, stack, locals}, s},
    Old.Wasm.Step.next{Old.Wasm.Frame{R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), _}, om})
  %e3 : R.sim.step(L, Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, stack, locals}, s},
    Old.Wasm.Step.next{Old.Wasm.Frame{R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals)}, _})
  ({==}, ((hr, (hl, (hst, hlo))), hs))

# a trap
def trap.sim(+L: U32, +s: Ex.Wasm.Store, hs: R.ok.store(s)) -> R.sim.step(L, Ex.Wasm.Step.trap{s}, Old.Wasm.Step.trap{R.old.mem(L, s)}):
  ({==}, hs)

# the store with the engine's bits it had
def bits.mem(+L: U32, s: Ex.Wasm.Store) -> {R.old.mem(L, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s))) == R.old.mem(L, s) : Old.Wasm.Memory}:
  match s:
    case Ex.Wasm.Store{tb, ms, gl, el, da, ex, gs, bi}:
      {==}

def bits.ok(s: Ex.Wasm.Store, h: R.ok.store(s)) -> R.ok.store(Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s))):
  match s:
    case Ex.Wasm.Store{tb, ms, gl, el, da, ex, gs, bi}:
      h

# Instructions
# ------------

# the end of a block
def end.sim(
  +L: U32, labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>,
  +s: Ex.Wasm.Store, hl: R.ok.labels(labels), +hst: R.ok.values(stack), hlo: R.ok.values(locals), hs: R.ok.store(s)
) -> R.sim.step(L, Ex.Wasm.step.end(labels, results, stack, locals, s),
    Old.Wasm.step.end(R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(L, s))):
  match labels:
    case Nil{}:
      %results.old(stack, results) :
        R.sim.step(L, Ex.Wasm.Step.done{Ex.Wasm.results(stack, results), s}, Old.Wasm.Step.done{_, R.old.mem(L, s)})
      ({==}, (results.ok(stack, results, hst), hs))
    case Con{l, outer}:
      match l:
        case Ex.Wasm.Label{a, loop, after, h, cs}:
          (hl1, hout) = hl
          (hloop, hafter) = hl1
          next.sim(L, after, outer, results, stack, locals, s, R.old.values(stack), R.old.values(locals), R.old.mem(L, s),
            {==}, {==}, {==}, hafter, hout, hst, hlo, hs)

# local.set
def set.sim(
  +L: U32, +i: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, stack: List<&2, Sx.Wasm.Value>,
  +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(stack), hlo: R.ok.values(locals), hs: R.ok.store(s)
) -> R.sim.step(L, Ex.Wasm.step.set(i, rest, labels, results, stack, locals, s),
    Old.Wasm.step.set(i, R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(L, s))):
  match stack:
    case Nil{}:
      trap.sim(L, s, hs)
    case Con{+v, +st}:
      (hv, hst2) = hst
      +e = Ls.put.set(Sx.Wasm.Value, locals, i, v)
      next.sim(L, rest, labels, results, st, Ex.Wasm.put(Sx.Wasm.Value, locals, i, v), s, R.old.values(st),
        List.set(&2, U32, R.old.values(locals), U32.to_nat(i), R.old.value(v)), R.old.mem(L, s),
        {==},
        (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.put(Sx.Wasm.Value, locals, i, v), List.set(&2, Sx.Wasm.Value, locals, U32.to_nat(i), v), e) :
          {R.old.values(_) == List.set(&2, U32, R.old.values(locals), U32.to_nat(i), R.old.value(v)) : List<&2, U32>}
         Ls.set.old(locals, U32.to_nat(i), v)),
        {==}, hr, hl, hst2,
        (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.put(Sx.Wasm.Value, locals, i, v), List.set(&2, Sx.Wasm.Value, locals, U32.to_nat(i), v), e) :
          R.ok.values(_)
         Ls.set.ok(locals, U32.to_nat(i), v, hlo, hv)),
        hs)

# local.tee
def tee.sim(
  +L: U32, +i: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, stack: List<&2, Sx.Wasm.Value>,
  +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), +hst: R.ok.values(stack), hlo: R.ok.values(locals), hs: R.ok.store(s)
) -> R.sim.step(L, Ex.Wasm.step.tee(i, rest, labels, results, stack, locals, s),
    Old.Wasm.step.tee(i, R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(L, s))):
  match stack:
    case Nil{}:
      trap.sim(L, s, hs)
    case Con{+v, +st}:
      (hv, hst2) = hst
      +e = Ls.put.set(Sx.Wasm.Value, locals, i, v)
      next.sim(L, rest, labels, results, Con{v, st}, Ex.Wasm.put(Sx.Wasm.Value, locals, i, v), s, Con{R.old.value(v), R.old.values(st)},
        List.set(&2, U32, R.old.values(locals), U32.to_nat(i), R.old.value(v)), R.old.mem(L, s),
        {==},
        (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.put(Sx.Wasm.Value, locals, i, v), List.set(&2, Sx.Wasm.Value, locals, U32.to_nat(i), v), e) :
          {R.old.values(_) == List.set(&2, U32, R.old.values(locals), U32.to_nat(i), R.old.value(v)) : List<&2, U32>}
         Ls.set.old(locals, U32.to_nat(i), v)),
        {==}, hr, hl, hst,
        (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.put(Sx.Wasm.Value, locals, i, v), List.set(&2, Sx.Wasm.Value, locals, U32.to_nat(i), v), e) :
          R.ok.values(_)
         Ls.set.ok(locals, U32.to_nat(i), v, hlo, hv)),
        hs)

# the binary operators of i32 that the old model has
def binop.of.sim(
  +L: U32, op: Sx.Wasm.Binop, hop: R.ok.binop(op), +x: U32, +y: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +results: Nat, +st: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(st), hlo: R.ok.values(locals), +hs: R.ok.store(s)
) -> R.sim.step(L,
    Ex.Wasm.step.plain(Ex.Wasm.pushed(Ex.Wasm.binop(op, Sx.Wasm.Value.i32{x}, Sx.Wasm.Value.i32{y}, Ex.Wasm.Store.bits(s)), st, s),
      rest, labels, results, locals),
    Old.Wasm.Step.next{Old.Wasm.Frame{R.old.instrs(rest), R.old.labels(labels), results, Con{Old.Wasm.op(R.old.binop(op), x, y), R.old.values(st)},
      R.old.values(locals)}, R.old.mem(L, s)}):
  match op:
    case Sx.Wasm.Binop.add{}:
      next.sim(L, rest, labels, results, Con{Sx.Wasm.Value.i32{U32.add(x, y)}, st}, locals, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)),
        Con{U32.add(x, y), R.old.values(st)}, R.old.values(locals), R.old.mem(L, s), {==}, {==}, bits.mem(L, s),
        hr, hl, (Unit{}, hst), hlo, bits.ok(s, hs))
    case Sx.Wasm.Binop.sub{}:
      next.sim(L, rest, labels, results, Con{Sx.Wasm.Value.i32{U32.sub(x, y)}, st}, locals, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)),
        Con{U32.sub(x, y), R.old.values(st)}, R.old.values(locals), R.old.mem(L, s), {==}, {==}, bits.mem(L, s),
        hr, hl, (Unit{}, hst), hlo, bits.ok(s, hs))
    case Sx.Wasm.Binop.and{}:
      next.sim(L, rest, labels, results, Con{Sx.Wasm.Value.i32{U32.and(x, y)}, st}, locals, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)),
        Con{U32.and(x, y), R.old.values(st)}, R.old.values(locals), R.old.mem(L, s), {==}, {==}, bits.mem(L, s),
        hr, hl, (Unit{}, hst), hlo, bits.ok(s, hs))
    case Sx.Wasm.Binop.or{}:
      next.sim(L, rest, labels, results, Con{Sx.Wasm.Value.i32{U32.or(x, y)}, st}, locals, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)),
        Con{U32.or(x, y), R.old.values(st)}, R.old.values(locals), R.old.mem(L, s), {==}, {==}, bits.mem(L, s),
        hr, hl, (Unit{}, hst), hlo, bits.ok(s, hs))
    case Sx.Wasm.Binop.shl{}:
      +v = U32.shln(x, U32.to_nat(U32.and(y, 31)))
      next.sim(L, rest, labels, results, Con{Sx.Wasm.Value.i32{v}, st}, locals, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)),
        Con{v, R.old.values(st)}, R.old.values(locals), R.old.mem(L, s), {==}, {==}, bits.mem(L, s),
        hr, hl, (Unit{}, hst), hlo, bits.ok(s, hs))
    case Sx.Wasm.Binop.shr{sg}:
      match sg:
        case False{}:
          +v = U32.shrn(x, U32.to_nat(U32.and(y, 31)))
          next.sim(L, rest, labels, results, Con{Sx.Wasm.Value.i32{v}, st}, locals, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)),
            Con{v, R.old.values(st)}, R.old.values(locals), R.old.mem(L, s), {==}, {==}, bits.mem(L, s),
            hr, hl, (Unit{}, hst), hlo, bits.ok(s, hs))
        case True{}:
          match hop:
    case Sx.Wasm.Binop.mul{}:
      match hop:
    case Sx.Wasm.Binop.div{_}:
      match hop:
    case Sx.Wasm.Binop.rem{_}:
      match hop:
    case Sx.Wasm.Binop.xor{}:
      match hop:
    case Sx.Wasm.Binop.rotl{}:
      match hop:
    case Sx.Wasm.Binop.rotr{}:
      match hop:
    case Sx.Wasm.Binop.fdiv{}:
      match hop:
    case Sx.Wasm.Binop.min{}:
      match hop:
    case Sx.Wasm.Binop.max{}:
      match hop:
    case Sx.Wasm.Binop.copysign{}:
      match hop:

# a binary operator (Wasm.Instr.binop) on the stack
def binop.sim(
  +L: U32, op: Sx.Wasm.Binop, hop: R.ok.binop(op), +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(stack), hlo: R.ok.values(locals), +hs: R.ok.store(s)
) -> R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.exec.binop(op, stack, s), rest, labels, results, locals),
    Old.Wasm.step.op(R.old.binop(op), R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(L, s))):
  match stack:
    case Nil{}:
      trap.sim(L, s, hs)
    case Con{b, t}:
      match b:
        case Sx.Wasm.Value.i32{y}:
          match t:
            case Nil{}:
              trap.sim(L, s, hs)
            case Con{a, st}:
              match a:
                case Sx.Wasm.Value.i32{x}:
                  (hb, hst1) = hst
                  (ha, hst2) = hst1
                  binop.of.sim(L, op, hop, x, y, rest, labels, results, st, locals, s, hr, hl, hst2, hlo, hs)
                case Sx.Wasm.Value.i64{_}:
                  (hb, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.f32{_}:
                  (hb, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.f64{_}:
                  (hb, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.v128{_}:
                  (hb, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.null{_}:
                  (hb, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.func{_}:
                  (hb, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.exn{_}:
                  (hb, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.extern{_}:
                  (hb, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
        case Sx.Wasm.Value.i64{_}:
          (hb, hst1) = hst
          match hb:
        case Sx.Wasm.Value.f32{_}:
          (hb, hst1) = hst
          match hb:
        case Sx.Wasm.Value.f64{_}:
          (hb, hst1) = hst
          match hb:
        case Sx.Wasm.Value.v128{_}:
          (hb, hst1) = hst
          match hb:
        case Sx.Wasm.Value.null{_}:
          (hb, hst1) = hst
          match hb:
        case Sx.Wasm.Value.func{_}:
          (hb, hst1) = hst
          match hb:
        case Sx.Wasm.Value.exn{_}:
          (hb, hst1) = hst
          match hb:
        case Sx.Wasm.Value.extern{_}:
          (hb, hst1) = hst
          match hb:

# the comparisons of i32 that the old model has
def relop.of.sim(
  +L: U32, op: Sx.Wasm.Relop, hop: R.ok.relop(op), +x: U32, +y: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +results: Nat, +st: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(st), hlo: R.ok.values(locals), hs: R.ok.store(s)
) -> R.sim.step(L,
    Ex.Wasm.step.plain(Ex.Wasm.push(Ex.Wasm.relop(op, Sx.Wasm.Value.i32{x}, Sx.Wasm.Value.i32{y}), st, s), rest, labels, results, locals),
    Old.Wasm.Step.next{Old.Wasm.Frame{R.old.instrs(rest), R.old.labels(labels), results, Con{Old.Wasm.op(R.old.relop(op), x, y), R.old.values(st)},
      R.old.values(locals)}, R.old.mem(L, s)}):
  match op:
    case Sx.Wasm.Relop.eq{}:
      ({==}, ((hr, (hl, ((Unit{}, hst), hlo))), hs))
    case Sx.Wasm.Relop.ne{}:
      ({==}, ((hr, (hl, ((Unit{}, hst), hlo))), hs))
    case Sx.Wasm.Relop.lt{sg}:
      match sg:
        case False{}:
          ({==}, ((hr, (hl, ((Unit{}, hst), hlo))), hs))
        case True{}:
          match hop:
    case Sx.Wasm.Relop.gt{sg}:
      match sg:
        case False{}:
          ({==}, ((hr, (hl, ((Unit{}, hst), hlo))), hs))
        case True{}:
          match hop:
    case Sx.Wasm.Relop.le{sg}:
      match sg:
        case False{}:
          ({==}, ((hr, (hl, ((Unit{}, hst), hlo))), hs))
        case True{}:
          match hop:
    case Sx.Wasm.Relop.ge{sg}:
      match sg:
        case False{}:
          ({==}, ((hr, (hl, ((Unit{}, hst), hlo))), hs))
        case True{}:
          match hop:
    case Sx.Wasm.Relop.flt{}:
      match hop:
    case Sx.Wasm.Relop.fgt{}:
      match hop:
    case Sx.Wasm.Relop.fle{}:
      match hop:
    case Sx.Wasm.Relop.fge{}:
      match hop:

# a comparison (Wasm.Instr.relop) on the stack
def relop.sim(
  +L: U32, op: Sx.Wasm.Relop, hop: R.ok.relop(op), +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(stack), hlo: R.ok.values(locals), +hs: R.ok.store(s)
) -> R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.exec.relop(op, stack, s), rest, labels, results, locals),
    Old.Wasm.step.op(R.old.relop(op), R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(L, s))):
  match stack:
    case Nil{}:
      trap.sim(L, s, hs)
    case Con{b, t}:
      match b:
        case Sx.Wasm.Value.i32{y}:
          match t:
            case Nil{}:
              trap.sim(L, s, hs)
            case Con{a, st}:
              match a:
                case Sx.Wasm.Value.i32{x}:
                  (hb, hst1) = hst
                  (ha, hst2) = hst1
                  relop.of.sim(L, op, hop, x, y, rest, labels, results, st, locals, s, hr, hl, hst2, hlo, hs)
                case Sx.Wasm.Value.i64{_}:
                  (hb, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.f32{_}:
                  (hb, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.f64{_}:
                  (hb, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.v128{_}:
                  (hb, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.null{_}:
                  (hb, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.func{_}:
                  (hb, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.exn{_}:
                  (hb, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.extern{_}:
                  (hb, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
        case Sx.Wasm.Value.i64{_}:
          (hb, hst1) = hst
          match hb:
        case Sx.Wasm.Value.f32{_}:
          (hb, hst1) = hst
          match hb:
        case Sx.Wasm.Value.f64{_}:
          (hb, hst1) = hst
          match hb:
        case Sx.Wasm.Value.v128{_}:
          (hb, hst1) = hst
          match hb:
        case Sx.Wasm.Value.null{_}:
          (hb, hst1) = hst
          match hb:
        case Sx.Wasm.Value.func{_}:
          (hb, hst1) = hst
          match hb:
        case Sx.Wasm.Value.exn{_}:
          (hb, hst1) = hst
          match hb:
        case Sx.Wasm.Value.extern{_}:
          (hb, hst1) = hst
          match hb:

# eqz of i32
def eqz.sim(
  +L: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(stack), hlo: R.ok.values(locals), +hs: R.ok.store(s)
) -> R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.exec.eqz(stack, s), rest, labels, results, locals),
    Old.Wasm.step.eqz(R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(L, s))):
  match stack:
    case Nil{}:
      trap.sim(L, s, hs)
    case Con{a, st}:
      match a:
        case Sx.Wasm.Value.i32{x}:
          (ha, hst1) = hst
          ({==}, ((hr, (hl, ((Unit{}, hst1), hlo))), hs))
        case Sx.Wasm.Value.i64{_}:
          (ha, hst1) = hst
          match ha:
        case Sx.Wasm.Value.f32{_}:
          (ha, hst1) = hst
          match ha:
        case Sx.Wasm.Value.f64{_}:
          (ha, hst1) = hst
          match ha:
        case Sx.Wasm.Value.v128{_}:
          (ha, hst1) = hst
          match ha:
        case Sx.Wasm.Value.null{_}:
          (ha, hst1) = hst
          match ha:
        case Sx.Wasm.Value.func{_}:
          (ha, hst1) = hst
          match ha:
        case Sx.Wasm.Value.exn{_}:
          (ha, hst1) = hst
          match ha:
        case Sx.Wasm.Value.extern{_}:
          (ha, hst1) = hst
          match ha:

# Blocks
# ------

def labelof.old(loop: Maybe<&2, List<&2, Sx.Wasm.Instr>>, +p: Nat, +q: Nat, +rest: List<&2, Sx.Wasm.Instr>, +h: Nat) ->
  {R.old.label(Ex.Wasm.label.of(loop, p, q, rest, h, Nil{})) == Old.Wasm.label.of(R.old.loop(loop), p, q, R.old.instrs(rest), h) : Old.Wasm.Label}:
  match loop:
    case None{}:
      {==}
    case Some{b}:
      {==}

def labelof.ok(loop: Maybe<&2, List<&2, Sx.Wasm.Instr>>, +p: Nat, +q: Nat, +rest: List<&2, Sx.Wasm.Instr>, +h: Nat,
  hloop: R.ok.loop(loop), hr: R.ok.instrs(rest)) -> R.ok.label(Ex.Wasm.label.of(loop, p, q, rest, h, Nil{})):
  match loop:
    case None{}:
      (hloop, hr)
    case Some{b}:
      (hloop, hr)

# a block or a loop of the type t, if any
def block.sim(
  +L: U32, t: Maybe<&2, Sx.Wasm.Functype>, +loop: Maybe<&2, List<&2, Sx.Wasm.Instr>>, +body: List<&2, Sx.Wasm.Instr>,
  +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>,
  +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  hloop: R.ok.loop(loop), hb: R.ok.instrs(body), hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(stack),
  hlo: R.ok.values(locals), hs: R.ok.store(s)
) -> R.sim.step(L, Ex.Wasm.step.block(t, loop, Nil{}, body, rest, labels, results, stack, locals, s),
    Old.Wasm.step.block(Maybe.map(&2, Sx.Wasm.Functype, Old.Wasm.Type, u => R.old.functype(u), t), R.old.loop(loop), R.old.instrs(body), R.old.instrs(rest), R.old.labels(labels), results,
      R.old.values(stack), R.old.values(locals), R.old.mem(L, s))):
  match t:
    case None{}:
      trap.sim(L, s, hs)
    case Some{ft}:
      match ft:
        case Sx.Wasm.Functype{+ps, +qs}:
          +p = List.length(&2, Sx.Wasm.Valtype, ps)
          +q = List.length(&2, Sx.Wasm.Valtype, qs)
          +h = Nat.sub(List.length(&2, Sx.Wasm.Value, stack), p)
          +ne = Ex.Wasm.step.block(Some{Sx.Wasm.Functype{ps, qs}}, loop, Nil{}, body, rest, labels, results, stack, locals, s)
          %Equal.sym(Nat, List.length(&2, U32, R.old.values(stack)), List.length(&2, Sx.Wasm.Value, stack), Ls.length.old(stack)) :
            R.sim.step(L, ne, Old.Wasm.Step.next{Old.Wasm.Frame{R.old.instrs(body),
              Con{Old.Wasm.label.of(R.old.loop(loop), p, q, R.old.instrs(rest), Nat.sub(_, p)), R.old.labels(labels)},
              results, R.old.values(stack), R.old.values(locals)}, R.old.mem(L, s)})
          %labelof.old(loop, p, q, rest, h) :
            R.sim.step(L, ne, Old.Wasm.Step.next{Old.Wasm.Frame{R.old.instrs(body), Con{_, R.old.labels(labels)},
              results, R.old.values(stack), R.old.values(locals)}, R.old.mem(L, s)})
          ({==}, ((hb, ((labelof.ok(loop, p, q, rest, h, hloop, hr), hl), (hst, hlo))), hs))

# Branches
# --------

# a branch to a loop or the end of a block
def brto.sim(
  +L: U32, +n: Nat, loop: Maybe<&2, List<&2, Sx.Wasm.Instr>>, +after: List<&2, Sx.Wasm.Instr>, +h: Nat, +outer: List<&2, Ex.Wasm.Label>,
  +results: Nat, +kp: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +hloop: R.ok.loop(loop), hafter: R.ok.instrs(after), hout: R.ok.labels(outer), hk: R.ok.values(kp), hlo: R.ok.values(locals),
  hs: R.ok.store(s)
) -> R.sim.step(L, Ex.Wasm.step.br.to(n, loop, after, h, outer, results, kp, locals, s),
    Old.Wasm.step.br.to(n, R.old.loop(loop), R.old.instrs(after), h, R.old.labels(outer), results, R.old.values(kp), R.old.values(locals),
      R.old.mem(L, s))):
  match loop:
    case None{}:
      ({==}, ((hafter, (hout, (hk, hlo))), hs))
    case Some{body}:
      ({==}, ((hloop, (((hloop, hafter), hout), (hk, hlo))), hs))

# a branch to the first label of ls
def br.sim(
  +L: U32, ls: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>,
  +s: Ex.Wasm.Store, hls: R.ok.labels(ls), +hst: R.ok.values(stack), hlo: R.ok.values(locals), hs: R.ok.store(s)
) -> R.sim.step(L, Ex.Wasm.step.br(ls, results, stack, locals, s),
    Old.Wasm.step.br(R.old.labels(ls), results, R.old.values(stack), R.old.values(locals), R.old.mem(L, s))):
  match ls:
    case Nil{}:
      %results.old(stack, results) :
        R.sim.step(L, Ex.Wasm.Step.done{Ex.Wasm.results(stack, results), s}, Old.Wasm.Step.done{_, R.old.mem(L, s)})
      ({==}, (results.ok(stack, results, hst), hs))
    case Con{l, outer}:
      match l:
        case Ex.Wasm.Label{+n, loop, after, +h, cs}:
          (hl1, hout) = hls
          (hloop, hafter) = hl1
          %kept.old(stack, n, h) :
            R.sim.step(L, Ex.Wasm.step.br.to(n, loop, after, h, outer, results, kept(stack, n, h), locals, s),
              Old.Wasm.step.br.to(n, R.old.loop(loop), R.old.instrs(after), h, R.old.labels(outer), results, _, R.old.values(locals), R.old.mem(L, s)))
          brto.sim(L, n, loop, after, h, outer, results, kept(stack, n, h), locals, s, hloop, hafter, hout, kept.ok(stack, n, h, hst), hlo, hs)

# a branch to the label of index l
def br.at.sim(
  +L: U32, +l: U32, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>,
  +s: Ex.Wasm.Store, hl: R.ok.labels(labels), hst: R.ok.values(stack), hlo: R.ok.values(locals), hs: R.ok.store(s)
) -> R.sim.step(L, Ex.Wasm.step.br(List.drop(&2, Ex.Wasm.Label, labels, U32.to_nat(l)), results, stack, locals, s),
    Old.Wasm.step.br(List.drop(&2, Old.Wasm.Label, R.old.labels(labels), U32.to_nat(l)), results, R.old.values(stack), R.old.values(locals),
      R.old.mem(L, s))):
  +k = U32.to_nat(l)
  %Ls.labels.drop.old(labels, k) :
    R.sim.step(L, Ex.Wasm.step.br(List.drop(&2, Ex.Wasm.Label, labels, k), results, stack, locals, s),
      Old.Wasm.step.br(_, results, R.old.values(stack), R.old.values(locals), R.old.mem(L, s)))
  br.sim(L, List.drop(&2, Ex.Wasm.Label, labels, k), results, stack, locals, s, Ls.labels.drop.ok(labels, k, hl), hst, hlo, hs)

def brif.if.sim(
  +L: U32, z: Bool, +l: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +st: List<&2, Sx.Wasm.Value>,
  +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(st), hlo: R.ok.values(locals), hs: R.ok.store(s)
) -> R.sim.step(L, Ex.Wasm.step.br_if.if(z, l, rest, labels, results, st, locals, s),
    Old.Wasm.step.br_if.if(z, l, R.old.instrs(rest), R.old.labels(labels), results, R.old.values(st), R.old.values(locals), R.old.mem(L, s))):
  match z:
    case True{}:
      ({==}, ((hr, (hl, (hst, hlo))), hs))
    case False{}:
      br.at.sim(L, l, labels, results, st, locals, s, hl, hst, hlo, hs)

# br_if
def br_if.sim(
  +L: U32, +l: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, stack: List<&2, Sx.Wasm.Value>,
  +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(stack), hlo: R.ok.values(locals), hs: R.ok.store(s)
) -> R.sim.step(L, Ex.Wasm.step.br_if(l, rest, labels, results, stack, locals, s),
    Old.Wasm.step.br_if(l, R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(L, s))):
  match stack:
    case Nil{}:
      trap.sim(L, s, hs)
    case Con{c, st}:
      match c:
        case Sx.Wasm.Value.i32{+u}:
          (hc, hst1) = hst
          brif.if.sim(L, U32.is_zero(u), l, rest, labels, results, st, locals, s, hr, hl, hst1, hlo, hs)
        case Sx.Wasm.Value.i64{_}:
          (hc, hst1) = hst
          match hc:
        case Sx.Wasm.Value.f32{_}:
          (hc, hst1) = hst
          match hc:
        case Sx.Wasm.Value.f64{_}:
          (hc, hst1) = hst
          match hc:
        case Sx.Wasm.Value.v128{_}:
          (hc, hst1) = hst
          match hc:
        case Sx.Wasm.Value.null{_}:
          (hc, hst1) = hst
          match hc:
        case Sx.Wasm.Value.func{_}:
          (hc, hst1) = hst
          match hc:
        case Sx.Wasm.Value.exn{_}:
          (hc, hst1) = hst
          match hc:
        case Sx.Wasm.Value.extern{_}:
          (hc, hst1) = hst
          match hc:

def target.old(ls: List<&2, U32>, +i: U32, +d: U32) -> {Ex.Wasm.br_table.target(ls, i, d) == Old.Wasm.br_table.target(ls, i, d) : U32}:
  match ls:
    case Nil{}:
      {==}
    case Con{+l, rest}:
      %target.old(rest, U32.sub(i, 1), d) :
        {Bool.pick(U32, U32.is_zero(i), l, Ex.Wasm.br_table.target(rest, U32.sub(i, 1), d)) == Bool.pick(U32, U32.is_zero(i), l, _) : U32}
      {==}

# br_table
def br_table.sim(
  +L: U32, +ls: List<&2, U32>, +d: U32, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, stack: List<&2, Sx.Wasm.Value>,
  +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  hl: R.ok.labels(labels), hst: R.ok.values(stack), hlo: R.ok.values(locals), hs: R.ok.store(s)
) -> R.sim.step(L, Ex.Wasm.step.br_table(ls, d, labels, results, stack, locals, s),
    Old.Wasm.step.br_table(ls, d, R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(L, s))):
  match stack:
    case Nil{}:
      trap.sim(L, s, hs)
    case Con{c, +st}:
      match c:
        case Sx.Wasm.Value.i32{+i}:
          (hc, hst1) = hst
          %target.old(ls, i, d) :
            R.sim.step(L, Ex.Wasm.step.br(List.drop(&2, Ex.Wasm.Label, labels, U32.to_nat(Ex.Wasm.br_table.target(ls, i, d))), results, st, locals, s),
              Old.Wasm.step.br(List.drop(&2, Old.Wasm.Label, R.old.labels(labels), U32.to_nat(_)), results, R.old.values(st),
                R.old.values(locals), R.old.mem(L, s)))
          br.at.sim(L, Ex.Wasm.br_table.target(ls, i, d), labels, results, st, locals, s, hl, hst1, hlo, hs)
        case Sx.Wasm.Value.i64{_}:
          (hc, hst1) = hst
          match hc:
        case Sx.Wasm.Value.f32{_}:
          (hc, hst1) = hst
          match hc:
        case Sx.Wasm.Value.f64{_}:
          (hc, hst1) = hst
          match hc:
        case Sx.Wasm.Value.v128{_}:
          (hc, hst1) = hst
          match hc:
        case Sx.Wasm.Value.null{_}:
          (hc, hst1) = hst
          match hc:
        case Sx.Wasm.Value.func{_}:
          (hc, hst1) = hst
          match hc:
        case Sx.Wasm.Value.exn{_}:
          (hc, hst1) = hst
          match hc:
        case Sx.Wasm.Value.extern{_}:
          (hc, hst1) = hst
          match hc:

# Calls
# -----

# the locals of a callee: its arguments, then its own locals at 0
def args.old(+stack: List<&2, Sx.Wasm.Value>, +p: Nat, +ls: List<&2, Sx.Wasm.Valtype>, hls: R.ok.i32s(ls)) ->
  {R.old.values(List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stack, p)), Ex.Wasm.defaults(ls))) ==
    List.append(&2, U32, List.reverse(&2, U32, List.take(&2, U32, R.old.values(stack), p)),
      List.replicate(U32, List.length(&2, Sx.Wasm.Valtype, ls), 0)) : List<&2, U32>}:
  +tk = List.take(&2, Sx.Wasm.Value, stack, p)
  +lhs = R.old.values(List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, tk), Ex.Wasm.defaults(ls)))
  %Ls.defaults.old(ls, hls) :
    {lhs == List.append(&2, U32, List.reverse(&2, U32, List.take(&2, U32, R.old.values(stack), p)), _) : List<&2, U32>}
  %Ls.take.old(stack, p) :
    {lhs == List.append(&2, U32, List.reverse.go(&2, U32, _, Nil{}), R.old.values(Ex.Wasm.defaults(ls))) : List<&2, U32>}
  %Ls.reverse.old(tk, Nil{}) :
    {lhs == List.append(&2, U32, _, R.old.values(Ex.Wasm.defaults(ls))) : List<&2, U32>}
  Ls.append.old(List.reverse(&2, Sx.Wasm.Value, tk), Ex.Wasm.defaults(ls))

def args.ok(+stack: List<&2, Sx.Wasm.Value>, +p: Nat, +ls: List<&2, Sx.Wasm.Valtype>, hls: R.ok.i32s(ls), hst: R.ok.values(stack)) ->
  R.ok.values(List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stack, p)), Ex.Wasm.defaults(ls))):
  Ls.append.ok(List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stack, p)), Ex.Wasm.defaults(ls),
    Ls.reverse.ok(List.take(&2, Sx.Wasm.Value, stack, p), Nil{}, Ls.take.ok(stack, p, hst), Unit{}), Ls.defaults.ok(ls, hls))

# a call of a function of the type t, if any
def invoke.of.sim(
  +L: U32, t: Maybe<&2, Sx.Wasm.Functype>, +ls: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>,
  +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>,
  +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +hls: R.ok.i32s(ls), hb: R.ok.instrs(body), hr: R.ok.instrs(rest), hl: R.ok.labels(labels), +hst: R.ok.values(stack),
  hlo: R.ok.values(locals), hs: R.ok.store(s)
) -> R.sim.step(L, Ex.Wasm.step.invoke.of(t, ls, body, False{}, rest, labels, results, stack, locals, s),
    Old.Wasm.step.call.of(Maybe.map(&2, Sx.Wasm.Functype, Old.Wasm.Type, u => R.old.functype(u), t), List.length(&2, Sx.Wasm.Valtype, ls),
      R.old.instrs(body), R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(L, s))):
  match t:
    case None{}:
      trap.sim(L, s, hs)
    case Some{ft}:
      match ft:
        case Sx.Wasm.Functype{+ps, +qs}:
          +p = List.length(&2, Sx.Wasm.Valtype, ps)
          +q = List.length(&2, Sx.Wasm.Valtype, qs)
          +n = List.length(&2, Sx.Wasm.Valtype, ls)
          +ne = Ex.Wasm.step.invoke.of(Some{Sx.Wasm.Functype{ps, qs}}, ls, body, False{}, rest, labels, results, stack, locals, s)
          %args.old(stack, p, ls, hls) :
            R.sim.step(L, ne, Old.Wasm.Step.call{
              Old.Wasm.Frame{R.old.instrs(body), Nil{}, q, Nil{}, _},
              Old.Wasm.Frame{R.old.instrs(rest), R.old.labels(labels), results, List.drop(&2, U32, R.old.values(stack), p), R.old.values(locals)},
              R.old.mem(L, s)})
          %Ls.drop.old(stack, p) :
            R.sim.step(L, ne, Old.Wasm.Step.call{
              Old.Wasm.Frame{R.old.instrs(body), Nil{}, q, Nil{},
                R.old.values(List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stack, p)), Ex.Wasm.defaults(ls)))},
              Old.Wasm.Frame{R.old.instrs(rest), R.old.labels(labels), results, _, R.old.values(locals)},
              R.old.mem(L, s)})
          ({==}, ((hb, (Unit{}, (Unit{}, args.ok(stack, p, ls, hls, hst)))), ((hr, (hl, (Ls.drop.ok(stack, p, hst), hlo))), hs)))

# a call of the function f, if any
def call.sim(
  +L: U32, +fx: Ex.Wasm.Fixed, mf: Maybe<&2, Sx.Wasm.Func>, hmf: Ls.ok.mfunc(mf),
  +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>,
  +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(stack), hlo: R.ok.values(locals), hs: R.ok.store(s)
) -> R.sim.step(L, Ex.Wasm.step.invoke(fx, mf, False{}, rest, labels, results, stack, locals, s),
    Old.Wasm.step.call(R.old.types(Ex.Wasm.Fixed.types(fx)), Maybe.map(&2, Sx.Wasm.Func, Old.Wasm.Func, u => R.old.func(u), mf),
      R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(L, s))):
  match mf:
    case None{}:
      trap.sim(L, s, hs)
    case Some{f}:
      match f:
        case Sx.Wasm.Func{+x, +ls, +body}:
          (hls, hb) = hmf
          +ts = Ex.Wasm.Fixed.types(fx)
          %Equal.sym(Maybe<&2, Old.Wasm.Type>, Old.Wasm.type.at(R.old.types(ts), x),
            Maybe.map(&2, Sx.Wasm.Functype, Old.Wasm.Type, u => R.old.functype(u), Ex.Wasm.at(Sx.Wasm.Functype, ts, x)), Ls.types.at.old(ts, x)) :
            R.sim.step(L, Ex.Wasm.step.invoke.of(Ex.Wasm.at(Sx.Wasm.Functype, ts, x), ls, body, False{}, rest, labels, results, stack, locals, s),
              Old.Wasm.step.call.of(_, List.length(&2, Sx.Wasm.Valtype, ls), R.old.instrs(body), R.old.instrs(rest), R.old.labels(labels), results,
                R.old.values(stack), R.old.values(locals), R.old.mem(L, s)))
          invoke.of.sim(L, Ex.Wasm.at(Sx.Wasm.Functype, ts, x), ls, body, rest, labels, results, stack, locals, s, hls, hb, hr, hl, hst, hlo, hs)

# Memory
# ------

# a word's own bits, padded, then cut
def low_pad(n: Nat, -m: Nat, w: Word(n)) -> {Sd.Word.low(n, m, Sd.Word.pad(n, m, w)) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{h, t}:
          %low_pad(p, m, t) : {WCon{h, Sd.Word.low(p, m, Sd.Word.pad(p, m, t))} == WCon{h, _} : Word(1n+p)}
          {==}

# a U32 in 64 bits, and back
def u32.w64(n: U32) -> {Ex.Wasm.u32(Ex.Wasm.w64(n)) == n : U32}:
  match n:
    case U32{w}:
      %low_pad(32n, 32n, w) : {U32{Sd.Word.low(32n, 32n, Sd.Word.pad(32n, 32n, w))} == U32{_} : U32}
      {==}

# the store of the subset: one 32-bit memory of no maximum
def one(+tb: List<&2, Ex.Wasm.Tab>, +gl: List<&2, Sx.Wasm.Value>, +el: List<&2, List<&2, Sx.Wasm.Value>>, +da: List<&2, List<&2, Word(8n)>>, +xs: List<&2, Ex.Wasm.Exn>, +gs: List<&2, Bool>, +bi: List<&2, Bool>, +pages: Word(64n), +bytes: Mm.Wasm.Bytes) -> Ex.Wasm.Store:
  Ex.Wasm.Store{tb, Con{Mm.Wasm.Mem{False{}, pages, None{}, bytes}, Nil{}}, gl, el, da, xs, gs, bi}

def peeked.sim(
  +L: U32, r: Ex.Wasm.Peek<U32>, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +st: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +tb: List<&2, Ex.Wasm.Tab>, +gl: List<&2, Sx.Wasm.Value>, +el: List<&2, List<&2, Sx.Wasm.Value>>, +da: List<&2, List<&2, Word(8n)>>, +xs: List<&2, Ex.Wasm.Exn>, +gs: List<&2, Bool>, +bi: List<&2, Bool>, +pages: Word(64n), +bytes: Mm.Wasm.Bytes,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(st), hlo: R.ok.values(locals)
) -> R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.load32.peeked(r, 0, pages, None{}, st, one(tb, gl, el, da, xs, gs, bi, pages, bytes)), rest, labels, results, locals),
    Old.Wasm.step.peeked(By.old.peek(U32, r), Ex.Wasm.u32(pages), L, gs, R.old.instrs(rest), R.old.labels(labels), results, R.old.values(st),
      R.old.values(locals))):
  match r:
    case Ex.Wasm.Peek{v, b}:
      ({==}, ((hr, (hl, ((Unit{}, hst), hlo))), Unit{}))

def loaded.sim(
  +L: U32, ok: Bool, +wide: Bool, +ea: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +st: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +tb: List<&2, Ex.Wasm.Tab>, +gl: List<&2, Sx.Wasm.Value>, +el: List<&2, List<&2, Sx.Wasm.Value>>, +da: List<&2, List<&2, Word(8n)>>, +xs: List<&2, Ex.Wasm.Exn>, +gs: List<&2, Bool>, +bi: List<&2, Bool>, +pages: Word(64n), +bytes: Mm.Wasm.Bytes,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(st), hlo: R.ok.values(locals)
) -> R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.load32.loaded(ok, wide, ea, 0, pages, None{}, bytes, st, one(tb, gl, el, da, xs, gs, bi, pages, bytes)), rest, labels, results, locals),
    Old.Wasm.step.loaded(ok, wide, ea, R.old.instrs(rest), R.old.labels(labels), results, R.old.values(st), R.old.values(locals), Old.Wasm.Memory{Ex.Wasm.u32(pages), L, gs, R.old.bytes(bytes)})):
  match ok:
    case False{}:
      ({==}, Unit{})
    case True{}:
      %By.load.of.old(wide, bytes, ea) :
        R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.load32.peeked(Ex.Wasm.load.of(wide, bytes, ea), 0, pages, None{}, st, one(tb, gl, el, da, xs, gs, bi, pages, bytes)), rest, labels, results, locals),
          Old.Wasm.step.peeked(_, Ex.Wasm.u32(pages), L, gs, R.old.instrs(rest), R.old.labels(labels), results, R.old.values(st), R.old.values(locals)))
      peeked.sim(L, Ex.Wasm.load.of(wide, bytes, ea), rest, labels, results, st, locals, tb, gl, el, da, xs, gs, bi, pages, bytes, hr, hl, hst, hlo)

# i32.load or i32.load8_u of w bytes from the address av
def load.at.sim(
  +L: U32, +w: U32, +av: U32, +o: Word(64n), +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +st: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +tb: List<&2, Ex.Wasm.Tab>, +gl: List<&2, Sx.Wasm.Value>, +el: List<&2, List<&2, Sx.Wasm.Value>>, +da: List<&2, List<&2, Word(8n)>>, +xs: List<&2, Ex.Wasm.Exn>, +gs: List<&2, Bool>, +bi: List<&2, Bool>, +pages: Word(64n), +bytes: Mm.Wasm.Bytes,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(st), hlo: R.ok.values(locals)
) -> R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.load32(w, 0, pages, None{}, bytes, av, Ex.Wasm.u32(o), st, one(tb, gl, el, da, xs, gs, bi, pages, bytes)), rest, labels, results, locals),
    Old.Wasm.step.load(Ex.Wasm.u32(o), w, R.old.instrs(rest), R.old.labels(labels), results, Con{av, R.old.values(st)}, R.old.values(locals), Old.Wasm.Memory{Ex.Wasm.u32(pages), L, gs, R.old.bytes(bytes)})):
  +p = Ex.Wasm.u32(pages)
  +oo = Ex.Wasm.u32(o)
  %By.inside.old(p, av, oo, w) :
    R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.load32(w, 0, pages, None{}, bytes, av, oo, st, one(tb, gl, el, da, xs, gs, bi, pages, bytes)), rest, labels, results, locals),
      Old.Wasm.step.loaded(_, U32.is_eq(w, 4), U32.add(av, oo), R.old.instrs(rest), R.old.labels(labels), results, R.old.values(st), R.old.values(locals), Old.Wasm.Memory{Ex.Wasm.u32(pages), L, gs, R.old.bytes(bytes)}))
  loaded.sim(L, Ex.Wasm.inside(p, av, oo, w), U32.is_eq(w, 4), U32.add(av, oo), rest, labels, results, st, locals, tb, gl, el, da, xs, gs, bi, pages, bytes, hr, hl, hst, hlo)

# i32.load8_u, of memory 0, on a store of the subset
def load8.sim(
  +L: U32, +al: U32, +o: Word(64n), +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +tb: List<&2, Ex.Wasm.Tab>, +gl: List<&2, Sx.Wasm.Value>, +el: List<&2, List<&2, Sx.Wasm.Value>>, +da: List<&2, List<&2, Word(8n)>>, +xs: List<&2, Ex.Wasm.Exn>, +gs: List<&2, Bool>, +bi: List<&2, Bool>, +pages: Word(64n), +bytes: Mm.Wasm.Bytes,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(stack), hlo: R.ok.values(locals)
) -> R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.exec.load(Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{8n, False{}}}, Sx.Wasm.Memarg{0, al, o}, stack, one(tb, gl, el, da, xs, gs, bi, pages, bytes)),
    rest, labels, results, locals),
    Old.Wasm.step.load(Ex.Wasm.u32(o), 1, R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), Old.Wasm.Memory{Ex.Wasm.u32(pages), L, gs, R.old.bytes(bytes)})):
  match stack:
    case Nil{}:
      ({==}, Unit{})
    case Con{a, st}:
      match a:
        case Sx.Wasm.Value.i32{av}:
          (ha, hst1) = hst
          load.at.sim(L, 1, av, o, rest, labels, results, st, locals, tb, gl, el, da, xs, gs, bi, pages, bytes, hr, hl, hst1, hlo)
        case Sx.Wasm.Value.i64{_}:
          (ha, hst1) = hst
          match ha:
        case Sx.Wasm.Value.f32{_}:
          (ha, hst1) = hst
          match ha:
        case Sx.Wasm.Value.f64{_}:
          (ha, hst1) = hst
          match ha:
        case Sx.Wasm.Value.v128{_}:
          (ha, hst1) = hst
          match ha:
        case Sx.Wasm.Value.null{_}:
          (ha, hst1) = hst
          match ha:
        case Sx.Wasm.Value.func{_}:
          (ha, hst1) = hst
          match ha:
        case Sx.Wasm.Value.exn{_}:
          (ha, hst1) = hst
          match ha:
        case Sx.Wasm.Value.extern{_}:
          (ha, hst1) = hst
          match ha:

# i32.load and i32.load8_u, of memory 0, on a store of the subset
def load.one.sim(
  +L: U32, +ts: List<&2, Old.Wasm.Type>, +fs: List<&2, Old.Wasm.Func>, pack: Maybe<&2, Sx.Wasm.Pack>, hp: R.ok.pack(pack), +al: U32, +o: Word(64n),
  +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +tb: List<&2, Ex.Wasm.Tab>, +gl: List<&2, Sx.Wasm.Value>, +el: List<&2, List<&2, Sx.Wasm.Value>>, +da: List<&2, List<&2, Word(8n)>>, +xs: List<&2, Ex.Wasm.Exn>, +gs: List<&2, Bool>, +bi: List<&2, Bool>, +pages: Word(64n), +bytes: Mm.Wasm.Bytes,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(stack), hlo: R.ok.values(locals)
) -> R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.exec.load(Sx.Wasm.Numtype.i32{}, pack, Sx.Wasm.Memarg{0, al, o}, stack, one(tb, gl, el, da, xs, gs, bi, pages, bytes)), rest, labels, results, locals),
    Old.Wasm.step.instr(ts, fs, R.old.load(pack, Ex.Wasm.u32(o)), R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), Old.Wasm.Memory{Ex.Wasm.u32(pages), L, gs, R.old.bytes(bytes)})):
  match pack:
    case None{}:
      match stack:
        case Nil{}:
          ({==}, Unit{})
        case Con{a, st}:
          match a:
            case Sx.Wasm.Value.i32{av}:
              (ha, hst1) = hst
              load.at.sim(L, 4, av, o, rest, labels, results, st, locals, tb, gl, el, da, xs, gs, bi, pages, bytes, hr, hl, hst1, hlo)
            case Sx.Wasm.Value.i64{_}:
              (ha, hst1) = hst
              match ha:
            case Sx.Wasm.Value.f32{_}:
              (ha, hst1) = hst
              match ha:
            case Sx.Wasm.Value.f64{_}:
              (ha, hst1) = hst
              match ha:
            case Sx.Wasm.Value.v128{_}:
              (ha, hst1) = hst
              match ha:
            case Sx.Wasm.Value.null{_}:
              (ha, hst1) = hst
              match ha:
            case Sx.Wasm.Value.func{_}:
              (ha, hst1) = hst
              match ha:
            case Sx.Wasm.Value.exn{_}:
              (ha, hst1) = hst
              match ha:
            case Sx.Wasm.Value.extern{_}:
              (ha, hst1) = hst
              match ha:
    case Some{pk}:
      match pk:
        case Sx.Wasm.Pack{k, sg}:
          match sg:
            case True{}:
              (ek, hsg) = hp
              match hsg:
            case False{}:
              (ek, hsg) = hp
              %Equal.sym(Nat, k, 8n, ek) :
                R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.exec.load(Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{_, False{}}}, Sx.Wasm.Memarg{0, al, o}, stack, one(tb, gl, el, da, xs, gs, bi, pages, bytes)),
                  rest, labels, results, locals),
                  Old.Wasm.step.load(Ex.Wasm.u32(o), 1, R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), Old.Wasm.Memory{Ex.Wasm.u32(pages), L, gs, R.old.bytes(bytes)}))
              load8.sim(L, al, o, rest, labels, results, stack, locals, tb, gl, el, da, xs, gs, bi, pages, bytes, hr, hl, hst, hlo)

def stored.sim(
  +L: U32, ok: Bool, +wide: Bool, +ea: U32, +v: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +st: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +tb: List<&2, Ex.Wasm.Tab>, +gl: List<&2, Sx.Wasm.Value>, +el: List<&2, List<&2, Sx.Wasm.Value>>, +da: List<&2, List<&2, Word(8n)>>, +xs: List<&2, Ex.Wasm.Exn>, +gs: List<&2, Bool>, +bi: List<&2, Bool>, +pages: Word(64n), +bytes: Mm.Wasm.Bytes,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(st), hlo: R.ok.values(locals)
) -> R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.store32.stored(ok, wide, ea, v, 0, pages, None{}, bytes, st, one(tb, gl, el, da, xs, gs, bi, pages, bytes)), rest, labels, results, locals),
    Old.Wasm.step.stored(ok, wide, ea, v, R.old.instrs(rest), R.old.labels(labels), results, R.old.values(st), R.old.values(locals), Old.Wasm.Memory{Ex.Wasm.u32(pages), L, gs, R.old.bytes(bytes)})):
  match ok:
    case False{}:
      ({==}, Unit{})
    case True{}:
      %By.store.of.old(wide, bytes, ea, v) :
        R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.store32.stored(True{}, wide, ea, v, 0, pages, None{}, bytes, st, one(tb, gl, el, da, xs, gs, bi, pages, bytes)), rest, labels, results, locals),
          Old.Wasm.Step.next{Old.Wasm.Frame{R.old.instrs(rest), R.old.labels(labels), results, R.old.values(st), R.old.values(locals)}, Old.Wasm.Memory{Ex.Wasm.u32(pages), L, gs, _}})
      ({==}, ((hr, (hl, (hst, hlo))), Unit{}))

# i32.store or i32.store8 of w bytes of vv at the address av
def store.at.sim(
  +L: U32, +w: U32, +av: U32, +vv: U32, +o: Word(64n), +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +st: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +tb: List<&2, Ex.Wasm.Tab>, +gl: List<&2, Sx.Wasm.Value>, +el: List<&2, List<&2, Sx.Wasm.Value>>, +da: List<&2, List<&2, Word(8n)>>, +xs: List<&2, Ex.Wasm.Exn>, +gs: List<&2, Bool>, +bi: List<&2, Bool>, +pages: Word(64n), +bytes: Mm.Wasm.Bytes,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(st), hlo: R.ok.values(locals)
) -> R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.store32(w, 0, pages, None{}, bytes, av, Ex.Wasm.u32(o), vv, st, one(tb, gl, el, da, xs, gs, bi, pages, bytes)), rest, labels, results, locals),
    Old.Wasm.step.store(Ex.Wasm.u32(o), w, R.old.instrs(rest), R.old.labels(labels), results, Con{vv, Con{av, R.old.values(st)}}, R.old.values(locals), Old.Wasm.Memory{Ex.Wasm.u32(pages), L, gs, R.old.bytes(bytes)})):
  +p = Ex.Wasm.u32(pages)
  +oo = Ex.Wasm.u32(o)
  %By.inside.old(p, av, oo, w) :
    R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.store32(w, 0, pages, None{}, bytes, av, oo, vv, st, one(tb, gl, el, da, xs, gs, bi, pages, bytes)), rest, labels, results, locals),
      Old.Wasm.step.stored(_, U32.is_eq(w, 4), U32.add(av, oo), vv, R.old.instrs(rest), R.old.labels(labels), results, R.old.values(st), R.old.values(locals), Old.Wasm.Memory{Ex.Wasm.u32(pages), L, gs, R.old.bytes(bytes)}))
  stored.sim(L, Ex.Wasm.inside(p, av, oo, w), U32.is_eq(w, 4), U32.add(av, oo), vv, rest, labels, results, st, locals, tb, gl, el, da, xs, gs, bi, pages, bytes, hr, hl, hst, hlo)

# i32.store8, of memory 0, on a store of the subset
def store8.sim(
  +L: U32, +al: U32, +o: Word(64n), +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +tb: List<&2, Ex.Wasm.Tab>, +gl: List<&2, Sx.Wasm.Value>, +el: List<&2, List<&2, Sx.Wasm.Value>>, +da: List<&2, List<&2, Word(8n)>>, +xs: List<&2, Ex.Wasm.Exn>, +gs: List<&2, Bool>, +bi: List<&2, Bool>, +pages: Word(64n), +bytes: Mm.Wasm.Bytes,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(stack), hlo: R.ok.values(locals)
) -> R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.exec.store(Some{8n}, Sx.Wasm.Memarg{0, al, o}, stack, one(tb, gl, el, da, xs, gs, bi, pages, bytes)), rest, labels, results, locals),
    Old.Wasm.step.store(Ex.Wasm.u32(o), 1, R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), Old.Wasm.Memory{Ex.Wasm.u32(pages), L, gs, R.old.bytes(bytes)})):
  match stack:
    case Nil{}:
      ({==}, Unit{})
    case Con{v, t}:
      match v:
        case Sx.Wasm.Value.i32{vv}:
          match t:
            case Nil{}:
              ({==}, Unit{})
            case Con{a, st}:
              match a:
                case Sx.Wasm.Value.i32{av}:
                  (hv, hst1) = hst
                  (ha, hst2) = hst1
                  store.at.sim(L, 1, av, vv, o, rest, labels, results, st, locals, tb, gl, el, da, xs, gs, bi, pages, bytes, hr, hl, hst2, hlo)
                case Sx.Wasm.Value.i64{_}:
                  (hv, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.f32{_}:
                  (hv, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.f64{_}:
                  (hv, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.v128{_}:
                  (hv, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.null{_}:
                  (hv, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.func{_}:
                  (hv, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.exn{_}:
                  (hv, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
                case Sx.Wasm.Value.extern{_}:
                  (hv, hst1) = hst
                  (ha, hst2) = hst1
                  match ha:
        case Sx.Wasm.Value.i64{_}:
          (hv, hst1) = hst
          match hv:
        case Sx.Wasm.Value.f32{_}:
          (hv, hst1) = hst
          match hv:
        case Sx.Wasm.Value.f64{_}:
          (hv, hst1) = hst
          match hv:
        case Sx.Wasm.Value.v128{_}:
          (hv, hst1) = hst
          match hv:
        case Sx.Wasm.Value.null{_}:
          (hv, hst1) = hst
          match hv:
        case Sx.Wasm.Value.func{_}:
          (hv, hst1) = hst
          match hv:
        case Sx.Wasm.Value.exn{_}:
          (hv, hst1) = hst
          match hv:
        case Sx.Wasm.Value.extern{_}:
          (hv, hst1) = hst
          match hv:

# i32.store and i32.store8, of memory 0, on a store of the subset
def store.one.sim(
  +L: U32, +ts: List<&2, Old.Wasm.Type>, +fs: List<&2, Old.Wasm.Func>, bits: Maybe<&2, Nat>, hb: R.ok.bits(bits), +al: U32, +o: Word(64n),
  +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +tb: List<&2, Ex.Wasm.Tab>, +gl: List<&2, Sx.Wasm.Value>, +el: List<&2, List<&2, Sx.Wasm.Value>>, +da: List<&2, List<&2, Word(8n)>>, +xs: List<&2, Ex.Wasm.Exn>, +gs: List<&2, Bool>, +bi: List<&2, Bool>, +pages: Word(64n), +bytes: Mm.Wasm.Bytes,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(stack), hlo: R.ok.values(locals)
) -> R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.exec.store(bits, Sx.Wasm.Memarg{0, al, o}, stack, one(tb, gl, el, da, xs, gs, bi, pages, bytes)), rest, labels, results, locals),
    Old.Wasm.step.instr(ts, fs, R.old.store(bits, Ex.Wasm.u32(o)), R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), Old.Wasm.Memory{Ex.Wasm.u32(pages), L, gs, R.old.bytes(bytes)})):
  match bits:
    case None{}:
      match stack:
        case Nil{}:
          ({==}, Unit{})
        case Con{v, t}:
          match v:
            case Sx.Wasm.Value.i32{vv}:
              match t:
                case Nil{}:
                  ({==}, Unit{})
                case Con{a, st}:
                  match a:
                    case Sx.Wasm.Value.i32{av}:
                      (hv, hst1) = hst
                      (ha, hst2) = hst1
                      store.at.sim(L, 4, av, vv, o, rest, labels, results, st, locals, tb, gl, el, da, xs, gs, bi, pages, bytes, hr, hl, hst2, hlo)
                    case Sx.Wasm.Value.i64{_}:
                      (hv, hst1) = hst
                      (ha, hst2) = hst1
                      match ha:
                    case Sx.Wasm.Value.f32{_}:
                      (hv, hst1) = hst
                      (ha, hst2) = hst1
                      match ha:
                    case Sx.Wasm.Value.f64{_}:
                      (hv, hst1) = hst
                      (ha, hst2) = hst1
                      match ha:
                    case Sx.Wasm.Value.v128{_}:
                      (hv, hst1) = hst
                      (ha, hst2) = hst1
                      match ha:
                    case Sx.Wasm.Value.null{_}:
                      (hv, hst1) = hst
                      (ha, hst2) = hst1
                      match ha:
                    case Sx.Wasm.Value.func{_}:
                      (hv, hst1) = hst
                      (ha, hst2) = hst1
                      match ha:
                    case Sx.Wasm.Value.exn{_}:
                      (hv, hst1) = hst
                      (ha, hst2) = hst1
                      match ha:
                    case Sx.Wasm.Value.extern{_}:
                      (hv, hst1) = hst
                      (ha, hst2) = hst1
                      match ha:
            case Sx.Wasm.Value.i64{_}:
              (hv, hst1) = hst
              match hv:
            case Sx.Wasm.Value.f32{_}:
              (hv, hst1) = hst
              match hv:
            case Sx.Wasm.Value.f64{_}:
              (hv, hst1) = hst
              match hv:
            case Sx.Wasm.Value.v128{_}:
              (hv, hst1) = hst
              match hv:
            case Sx.Wasm.Value.null{_}:
              (hv, hst1) = hst
              match hv:
            case Sx.Wasm.Value.func{_}:
              (hv, hst1) = hst
              match hv:
            case Sx.Wasm.Value.exn{_}:
              (hv, hst1) = hst
              match hv:
            case Sx.Wasm.Value.extern{_}:
              (hv, hst1) = hst
              match hv:
    case Some{k}:
      %Equal.sym(Nat, k, 8n, hb) :
        R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.exec.store(Some{_}, Sx.Wasm.Memarg{0, al, o}, stack, one(tb, gl, el, da, xs, gs, bi, pages, bytes)), rest, labels, results, locals),
          Old.Wasm.step.store(Ex.Wasm.u32(o), 1, R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), Old.Wasm.Memory{Ex.Wasm.u32(pages), L, gs, R.old.bytes(bytes)}))
      store8.sim(L, al, o, rest, labels, results, stack, locals, tb, gl, el, da, xs, gs, bi, pages, bytes, hr, hl, hst, hlo)

# memory.size of memory 0, on a store of the subset
def size.sim(
  +L: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +tb: List<&2, Ex.Wasm.Tab>, +gl: List<&2, Sx.Wasm.Value>, +el: List<&2, List<&2, Sx.Wasm.Value>>, +da: List<&2, List<&2, Word(8n)>>, +xs: List<&2, Ex.Wasm.Exn>, +gs: List<&2, Bool>, +bi: List<&2, Bool>, +pages: Word(64n), +bytes: Mm.Wasm.Bytes,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(stack), hlo: R.ok.values(locals)
) -> R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.exec.memory_size(0, stack, one(tb, gl, el, da, xs, gs, bi, pages, bytes)), rest, labels, results, locals),
    Old.Wasm.step.size(R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), Old.Wasm.Memory{Ex.Wasm.u32(pages), L, gs, R.old.bytes(bytes)})):
  ({==}, ((hr, (hl, ((Unit{}, hst), hlo))), Unit{}))

def grants.old(gs: List<&2, Bool>) -> {Ex.Wasm.grants(gs) == Old.Wasm.grants(gs) : Bool}:
  match gs:
    case Nil{}:
      {==}
    case Con{g, r}:
      {==}

# a grow that the engine grants (g) or not, with its answers gs2 after it
def grown.sim(
  +L: U32, g: Bool, +gs2: List<&2, Bool>, +p: U32, +nn: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +st: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>,
  +tb: List<&2, Ex.Wasm.Tab>, +gl: List<&2, Sx.Wasm.Value>, +el: List<&2, List<&2, Sx.Wasm.Value>>, +da: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +bi: List<&2, Bool>, +pages: Word(64n), +bytes: Mm.Wasm.Bytes,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(st), hlo: R.ok.values(locals)
) -> R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.grow32.done((g, one(tb, gl, el, da, xs, gs2, bi, pages, bytes)), 0, p, nn, None{}, bytes, st),
      rest, labels, results, locals),
    Old.Wasm.step.grown(g, p, nn, L, gs2, R.old.bytes(bytes), R.old.instrs(rest), R.old.labels(labels), results, R.old.values(st), R.old.values(locals))):
  match g:
    case True{}:
      %u32.w64(nn) :
        R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.grow32.done((True{}, one(tb, gl, el, da, xs, gs2, bi, pages, bytes)), 0, p, nn, None{}, bytes, st),
          rest, labels, results, locals),
          Old.Wasm.Step.next{Old.Wasm.Frame{R.old.instrs(rest), R.old.labels(labels), results, Con{p, R.old.values(st)}, R.old.values(locals)}, Old.Wasm.Memory{_, L, gs2, R.old.bytes(bytes)}})
      ({==}, ((hr, (hl, ((Unit{}, hst), hlo))), Unit{}))
    case False{}:
      %u32.w64(p) :
        R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.grow32.done((False{}, one(tb, gl, el, da, xs, gs2, bi, pages, bytes)), 0, p, nn, None{}, bytes, st),
          rest, labels, results, locals),
          Old.Wasm.Step.next{Old.Wasm.Frame{R.old.instrs(rest), R.old.labels(labels), results, Con{4294967295, R.old.values(st)}, R.old.values(locals)}, Old.Wasm.Memory{_, L, gs2, R.old.bytes(bytes)}})
      ({==}, ((hr, (hl, ((Unit{}, hst), hlo))), Unit{}))

# a grow within the limit (in) or not
def grow.in.sim(
  +L: U32, in: Bool, +p: U32, +nn: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +st: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +tb: List<&2, Ex.Wasm.Tab>, +gl: List<&2, Sx.Wasm.Value>, +el: List<&2, List<&2, Sx.Wasm.Value>>, +da: List<&2, List<&2, Word(8n)>>, +xs: List<&2, Ex.Wasm.Exn>, +gs: List<&2, Bool>, +bi: List<&2, Bool>, +pages: Word(64n), +bytes: Mm.Wasm.Bytes,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(st), hlo: R.ok.values(locals)
) -> R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(in, one(tb, gl, el, da, xs, gs, bi, pages, bytes)), 0, p, nn, None{}, bytes, st), rest, labels, results, locals),
    Old.Wasm.step.within(in, p, nn, L, gs, R.old.bytes(bytes), R.old.instrs(rest), R.old.labels(labels), results, R.old.values(st), R.old.values(locals))):
  match in:
    case True{}:
      +gs2 = List.drop(&2, Bool, gs, 1n)
      %grants.old(gs) :
        R.sim.step(L, Ex.Wasm.step.plain(Ex.Wasm.grow32.done((Ex.Wasm.grants(gs), one(tb, gl, el, da, xs, gs2, bi, pages, bytes)), 0, p, nn, None{}, bytes, st),
          rest, labels, results, locals),
          Old.Wasm.step.grown(_, p, nn, L, gs2, R.old.bytes(bytes), R.old.instrs(rest), R.old.labels(labels), results, R.old.values(st), R.old.values(locals)))
      grown.sim(L, Ex.Wasm.grants(gs), gs2, p, nn, rest, labels, results, st, locals, tb, gl, el, da, xs, bi, pages, bytes, hr, hl, hst, hlo)
    case False{}:
      grown.sim(L, False{}, gs, p, nn, rest, labels, results, st, locals, tb, gl, el, da, xs, bi, pages, bytes, hr, hl, hst, hlo)

# memory.grow of memory 0, on a store of the subset, on an engine of the page limit lim
def grow.sim(
  +lim: Word(64n), +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +tb: List<&2, Ex.Wasm.Tab>, +gl: List<&2, Sx.Wasm.Value>, +el: List<&2, List<&2, Sx.Wasm.Value>>, +da: List<&2, List<&2, Word(8n)>>, +xs: List<&2, Ex.Wasm.Exn>, +gs: List<&2, Bool>, +bi: List<&2, Bool>, +pages: Word(64n), +bytes: Mm.Wasm.Bytes,
  hr: R.ok.instrs(rest), hl: R.ok.labels(labels), hst: R.ok.values(stack), hlo: R.ok.values(locals)
) -> R.sim.step(Ex.Wasm.limit32(lim, None{}), Ex.Wasm.step.plain(Ex.Wasm.exec.memory_grow(lim, 0, stack, one(tb, gl, el, da, xs, gs, bi, pages, bytes)), rest, labels, results, locals),
    Old.Wasm.step.grow(R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals),
      Old.Wasm.Memory{Ex.Wasm.u32(pages), Ex.Wasm.limit32(lim, None{}), gs, R.old.bytes(bytes)})):
  match stack:
    case Nil{}:
      ({==}, Unit{})
    case Con{n, st}:
      match n:
        case Sx.Wasm.Value.i32{+d}:
          (hn, hst1) = hst
          +L = Ex.Wasm.limit32(lim, None{})
          +p = Ex.Wasm.u32(pages)
          +nn = U32.add(p, d)
          grow.in.sim(L, Bool.and(U32.is_ge(nn, p), U32.is_le(nn, L)), p, nn, rest, labels, results, st, locals, tb, gl, el, da, xs, gs, bi, pages, bytes, hr, hl, hst1, hlo)
        case Sx.Wasm.Value.i64{_}:
          (hn, hst1) = hst
          match hn:
        case Sx.Wasm.Value.f32{_}:
          (hn, hst1) = hst
          match hn:
        case Sx.Wasm.Value.f64{_}:
          (hn, hst1) = hst
          match hn:
        case Sx.Wasm.Value.v128{_}:
          (hn, hst1) = hst
          match hn:
        case Sx.Wasm.Value.null{_}:
          (hn, hst1) = hst
          match hn:
        case Sx.Wasm.Value.func{_}:
          (hn, hst1) = hst
          match hn:
        case Sx.Wasm.Value.exn{_}:
          (hn, hst1) = hst
          match hn:
        case Sx.Wasm.Value.extern{_}:
          (hn, hst1) = hst
          match hn:

# Steps
# -----

# a goal about a store of the subset holds when it holds of each store of one
# 32-bit memory of no maximum
def by.one(
  -G: Ex.Wasm.Store -> Type, s: Ex.Wasm.Store, hs: R.ok.store(s),
  k: @tb: List<&2, Ex.Wasm.Tab> -> @gl: List<&2, Sx.Wasm.Value> -> @el: List<&2, List<&2, Sx.Wasm.Value>> ->
    @da: List<&2, List<&2, Word(8n)>> -> @xs: List<&2, Ex.Wasm.Exn> -> @gs: List<&2, Bool> -> @bi: List<&2, Bool> ->
    @pages: Word(64n) -> @bytes: Mm.Wasm.Bytes -> G(one(tb, gl, el, da, xs, gs, bi, pages, bytes))
) -> G(s):
  match s:
    case Ex.Wasm.Store{tb, ms, gl, el, da, xs, gs, bi}:
      match ms:
        case Nil{}:
          match hs:
        case Con{m, t}:
          match m:
            case Mm.Wasm.Mem{is64, pages, max, bytes}:
              match is64:
                case True{}:
                  match hs:
                case False{}:
                  match max:
                    case Some{mx}:
                      match hs:
                    case None{}:
                      match t:
                        case Con{m2, t2}:
                          match hs:
                        case Nil{}:
                          k(tb, gl, el, da, xs, gs, bi, pages, bytes)

# local.get
def getl.old(+locals: List<&2, Sx.Wasm.Value>, +i: U32) ->
  {R.old.value(Maybe.default(&2, Sx.Wasm.Value, Ex.Wasm.at(Sx.Wasm.Value, locals, i), Sx.Wasm.Value.i32{0})) ==
    Maybe.default(&2, U32, List.get(&2, U32, R.old.values(locals), U32.to_nat(i)), 0) : U32}:
  %Equal.sym(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.at(Sx.Wasm.Value, locals, i), List.get(&2, Sx.Wasm.Value, locals, U32.to_nat(i)),
    Ls.at.get(Sx.Wasm.Value, locals, i)) :
    {R.old.value(Maybe.default(&2, Sx.Wasm.Value, _, Sx.Wasm.Value.i32{0})) ==
      Maybe.default(&2, U32, List.get(&2, U32, R.old.values(locals), U32.to_nat(i)), 0) : U32}
  Ls.get.old(locals, U32.to_nat(i))

def getl.ok(+locals: List<&2, Sx.Wasm.Value>, +i: U32, h: R.ok.values(locals)) ->
  R.ok.value(Maybe.default(&2, Sx.Wasm.Value, Ex.Wasm.at(Sx.Wasm.Value, locals, i), Sx.Wasm.Value.i32{0})):
  %Equal.sym(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.at(Sx.Wasm.Value, locals, i), List.get(&2, Sx.Wasm.Value, locals, U32.to_nat(i)),
    Ls.at.get(Sx.Wasm.Value, locals, i)) :
    R.ok.value(Maybe.default(&2, Sx.Wasm.Value, _, Sx.Wasm.Value.i32{0}))
  Ls.get.ok(locals, U32.to_nat(i), h)

# one step of the instruction x
def instr.sim(
  +fx: Ex.Wasm.Fixed, x: Sx.Wasm.Instr, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +hfs: R.ok.funcs(Ex.Wasm.Fixed.funcs(fx)),
  +hc: R.ok.instrs(Con{x, rest}), hl: R.ok.labels(labels), +hst: R.ok.values(stack), +hlo: R.ok.values(locals), hs: R.ok.store(s)
) -> R.sim.step(R.lim(fx), Ex.Wasm.step(fx, Ex.Wasm.Frame{Con{x, rest}, labels, results, stack, locals}, s),
    Old.Wasm.step(R.old.types(Ex.Wasm.Fixed.types(fx)), R.old.funcs(Ex.Wasm.Fixed.funcs(fx)),
      Old.Wasm.Frame{R.old.instrs(Con{x, rest}), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals)}, R.old.mem(R.lim(fx), s))):
  match x:
    case Sx.Wasm.Instr.const{v}:
      match v:
        case Sx.Wasm.Value.i32{n}:
          (hx, hr) = hc
          ({==}, ((hr, (hl, ((Unit{}, hst), hlo))), hs))
        case Sx.Wasm.Value.i64{_}:
          (hx, hr) = hc
          match hx:
        case Sx.Wasm.Value.f32{_}:
          (hx, hr) = hc
          match hx:
        case Sx.Wasm.Value.f64{_}:
          (hx, hr) = hc
          match hx:
        case Sx.Wasm.Value.v128{_}:
          (hx, hr) = hc
          match hx:
        case Sx.Wasm.Value.null{_}:
          (hx, hr) = hc
          match hx:
        case Sx.Wasm.Value.func{_}:
          (hx, hr) = hc
          match hx:
        case Sx.Wasm.Value.exn{_}:
          (hx, hr) = hc
          match hx:
        case Sx.Wasm.Value.extern{_}:
          (hx, hr) = hc
          match hx:
    case Sx.Wasm.Instr.unop{t, op}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.binop{t, op}:
      match t:
        case Sx.Wasm.Numtype.i32{}:
          (hx, hr) = hc
          binop.sim(R.lim(fx), op, hx, rest, labels, results, stack, locals, s, hr, hl, hst, hlo, hs)
        case Sx.Wasm.Numtype.i64{}:
          (hx, hr) = hc
          match hx:
        case Sx.Wasm.Numtype.f32{}:
          (hx, hr) = hc
          match hx:
        case Sx.Wasm.Numtype.f64{}:
          (hx, hr) = hc
          match hx:
    case Sx.Wasm.Instr.eqz{t}:
      match t:
        case Sx.Wasm.Numtype.i32{}:
          (hx, hr) = hc
          eqz.sim(R.lim(fx), rest, labels, results, stack, locals, s, hr, hl, hst, hlo, hs)
        case Sx.Wasm.Numtype.i64{}:
          (hx, hr) = hc
          match hx:
        case Sx.Wasm.Numtype.f32{}:
          (hx, hr) = hc
          match hx:
        case Sx.Wasm.Numtype.f64{}:
          (hx, hr) = hc
          match hx:
    case Sx.Wasm.Instr.relop{t, op}:
      match t:
        case Sx.Wasm.Numtype.i32{}:
          (hx, hr) = hc
          relop.sim(R.lim(fx), op, hx, rest, labels, results, stack, locals, s, hr, hl, hst, hlo, hs)
        case Sx.Wasm.Numtype.i64{}:
          (hx, hr) = hc
          match hx:
        case Sx.Wasm.Numtype.f32{}:
          (hx, hr) = hc
          match hx:
        case Sx.Wasm.Numtype.f64{}:
          (hx, hr) = hc
          match hx:
    case Sx.Wasm.Instr.cvtop{to, op, from}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.vec{op}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.ref_null{ht}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.ref_is_null{}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.ref_as_non_null{}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.ref_func{f}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.nop{}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.unreachable{}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.drop{}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.select{t}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.local_get{+i}:
      (hx, hr) = hc
      next.sim(R.lim(fx), rest, labels, results, Con{Maybe.default(&2, Sx.Wasm.Value, Ex.Wasm.at(Sx.Wasm.Value, locals, i), Sx.Wasm.Value.i32{0}), stack}, locals, s,
        Con{Maybe.default(&2, U32, List.get(&2, U32, R.old.values(locals), U32.to_nat(i)), 0), R.old.values(stack)}, R.old.values(locals),
        R.old.mem(R.lim(fx), s),
        (%getl.old(locals, i) : {Con{R.old.value(Maybe.default(&2, Sx.Wasm.Value, Ex.Wasm.at(Sx.Wasm.Value, locals, i), Sx.Wasm.Value.i32{0})), R.old.values(stack)} == Con{_, R.old.values(stack)} : List<&2, U32>}
         {==}),
        {==}, {==}, hr, hl, (getl.ok(locals, i, hlo), hst), hlo, hs)
    case Sx.Wasm.Instr.local_set{i}:
      (hx, hr) = hc
      set.sim(R.lim(fx), i, rest, labels, results, stack, locals, s, hr, hl, hst, hlo, hs)
    case Sx.Wasm.Instr.local_tee{i}:
      (hx, hr) = hc
      tee.sim(R.lim(fx), i, rest, labels, results, stack, locals, s, hr, hl, hst, hlo, hs)
    case Sx.Wasm.Instr.global_get{i}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.global_set{i}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.table_get{t}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.table_set{t}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.table_size{t}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.table_grow{t}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.table_fill{t}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.table_copy{t, u}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.table_init{t, e}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.elem_drop{e}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.load{t, pack, ma}:
      match t ma:
        case Sx.Wasm.Numtype.i32{} Sx.Wasm.Memarg{mx, +al, +o}:
          (hx, hr) = hc
          (hp, hm) = hx
          %Equal.sym(U32, mx, 0, hm) : R.sim.step(R.lim(fx), Ex.Wasm.step.plain(Ex.Wasm.exec.load(Sx.Wasm.Numtype.i32{}, pack, Sx.Wasm.Memarg{_, al, o}, stack, s), rest, labels, results, locals), Old.Wasm.step.instr(R.old.types(Ex.Wasm.Fixed.types(fx)), R.old.funcs(Ex.Wasm.Fixed.funcs(fx)), R.old.load(pack, Ex.Wasm.u32(o)), R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(R.lim(fx), s)))
          by.one(s2 => R.sim.step(R.lim(fx), Ex.Wasm.step.plain(Ex.Wasm.exec.load(Sx.Wasm.Numtype.i32{}, pack, Sx.Wasm.Memarg{0, al, o}, stack, s2), rest, labels, results, locals), Old.Wasm.step.instr(R.old.types(Ex.Wasm.Fixed.types(fx)), R.old.funcs(Ex.Wasm.Fixed.funcs(fx)), R.old.load(pack, Ex.Wasm.u32(o)), R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(R.lim(fx), s2))), s, hs,
            tb => gl => el => da => xs => gs => bi => pages => bytes => load.one.sim(R.lim(fx), R.old.types(Ex.Wasm.Fixed.types(fx)), R.old.funcs(Ex.Wasm.Fixed.funcs(fx)), pack, hp, al, o, rest, labels, results, stack, locals, tb, gl, el, da, xs, gs, bi, pages, bytes, hr, hl, hst, hlo))
        case Sx.Wasm.Numtype.i64{} _:
          (hx, hr) = hc
          match hx:
        case Sx.Wasm.Numtype.f32{} _:
          (hx, hr) = hc
          match hx:
        case Sx.Wasm.Numtype.f64{} _:
          (hx, hr) = hc
          match hx:
    case Sx.Wasm.Instr.store{t, bits, ma}:
      match t ma:
        case Sx.Wasm.Numtype.i32{} Sx.Wasm.Memarg{mx, +al, +o}:
          (hx, hr) = hc
          (hb, hm) = hx
          %Equal.sym(U32, mx, 0, hm) : R.sim.step(R.lim(fx), Ex.Wasm.step.plain(Ex.Wasm.exec.store(bits, Sx.Wasm.Memarg{_, al, o}, stack, s), rest, labels, results, locals), Old.Wasm.step.instr(R.old.types(Ex.Wasm.Fixed.types(fx)), R.old.funcs(Ex.Wasm.Fixed.funcs(fx)), R.old.store(bits, Ex.Wasm.u32(o)), R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(R.lim(fx), s)))
          by.one(s2 => R.sim.step(R.lim(fx), Ex.Wasm.step.plain(Ex.Wasm.exec.store(bits, Sx.Wasm.Memarg{0, al, o}, stack, s2), rest, labels, results, locals), Old.Wasm.step.instr(R.old.types(Ex.Wasm.Fixed.types(fx)), R.old.funcs(Ex.Wasm.Fixed.funcs(fx)), R.old.store(bits, Ex.Wasm.u32(o)), R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(R.lim(fx), s2))), s, hs,
            tb => gl => el => da => xs => gs => bi => pages => bytes => store.one.sim(R.lim(fx), R.old.types(Ex.Wasm.Fixed.types(fx)), R.old.funcs(Ex.Wasm.Fixed.funcs(fx)), bits, hb, al, o, rest, labels, results, stack, locals, tb, gl, el, da, xs, gs, bi, pages, bytes, hr, hl, hst, hlo))
        case Sx.Wasm.Numtype.i64{} _:
          (hx, hr) = hc
          match hx:
        case Sx.Wasm.Numtype.f32{} _:
          (hx, hr) = hc
          match hx:
        case Sx.Wasm.Numtype.f64{} _:
          (hx, hr) = hc
          match hx:
    case Sx.Wasm.Instr.vload{how, ma}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.vload_lane{k, ma, i}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.vstore{ma}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.vstore_lane{k, ma, i}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.memory_size{mx}:
      (hx, hr) = hc
      %Equal.sym(U32, mx, 0, hx) : R.sim.step(R.lim(fx), Ex.Wasm.step.plain(Ex.Wasm.exec.memory_size(_, stack, s), rest, labels, results, locals), Old.Wasm.step.size(R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(R.lim(fx), s)))
      by.one(s2 => R.sim.step(R.lim(fx), Ex.Wasm.step.plain(Ex.Wasm.exec.memory_size(0, stack, s2), rest, labels, results, locals), Old.Wasm.step.size(R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(R.lim(fx), s2))), s, hs,
        tb => gl => el => da => xs => gs => bi => pages => bytes => size.sim(R.lim(fx), rest, labels, results, stack, locals, tb, gl, el, da, xs, gs, bi, pages, bytes, hr, hl, hst, hlo))
    case Sx.Wasm.Instr.memory_grow{mx}:
      (hx, hr) = hc
      %Equal.sym(U32, mx, 0, hx) : R.sim.step(R.lim(fx), Ex.Wasm.step.plain(Ex.Wasm.exec.memory_grow(Ex.Wasm.Fixed.pages(fx), _, stack, s), rest, labels, results, locals), Old.Wasm.step.grow(R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(R.lim(fx), s)))
      by.one(s2 => R.sim.step(R.lim(fx), Ex.Wasm.step.plain(Ex.Wasm.exec.memory_grow(Ex.Wasm.Fixed.pages(fx), 0, stack, s2), rest, labels, results, locals), Old.Wasm.step.grow(R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(R.lim(fx), s2))), s, hs,
        tb => gl => el => da => xs => gs => bi => pages => bytes => grow.sim(Ex.Wasm.Fixed.pages(fx), rest, labels, results, stack, locals, tb, gl, el, da, xs, gs, bi, pages, bytes, hr, hl, hst, hlo))
    case Sx.Wasm.Instr.memory_fill{m}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.memory_copy{m, n}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.memory_init{m, d}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.data_drop{d}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.block{+bt, +body}:
      (hbt, hbr) = hc
      (hb, hr) = hbr
      +ts = Ex.Wasm.Fixed.types(fx)
      %Equal.sym(Maybe<&2, Old.Wasm.Type>, Old.Wasm.blocktype(R.old.types(ts), R.old.blocktype(bt)), Maybe.map(&2, Sx.Wasm.Functype, Old.Wasm.Type, u => R.old.functype(u), Ex.Wasm.blocktype(ts, bt)), Ls.blocktype.old(ts, bt)) :
        R.sim.step(R.lim(fx), Ex.Wasm.step.block(Ex.Wasm.blocktype(ts, bt), None{}, Nil{}, body, rest, labels, results, stack, locals, s), Old.Wasm.step.block(_, None{}, R.old.instrs(body), R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(R.lim(fx), s)))
      block.sim(R.lim(fx), Ex.Wasm.blocktype(ts, bt), None{}, body, rest, labels, results, stack, locals, s, Unit{}, hb, hr, hl, hst, hlo, hs)
    case Sx.Wasm.Instr.loop{+bt, +body}:
      (hbt, hbr) = hc
      (hb, hr) = hbr
      +ts = Ex.Wasm.Fixed.types(fx)
      %Equal.sym(Maybe<&2, Old.Wasm.Type>, Old.Wasm.blocktype(R.old.types(ts), R.old.blocktype(bt)), Maybe.map(&2, Sx.Wasm.Functype, Old.Wasm.Type, u => R.old.functype(u), Ex.Wasm.blocktype(ts, bt)), Ls.blocktype.old(ts, bt)) :
        R.sim.step(R.lim(fx), Ex.Wasm.step.block(Ex.Wasm.blocktype(ts, bt), Some{body}, Nil{}, body, rest, labels, results, stack, locals, s), Old.Wasm.step.block(_, Some{R.old.instrs(body)}, R.old.instrs(body), R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(R.lim(fx), s)))
      block.sim(R.lim(fx), Ex.Wasm.blocktype(ts, bt), Some{body}, body, rest, labels, results, stack, locals, s, hb, hb, hr, hl, hst, hlo, hs)
    case Sx.Wasm.Instr.if{bt, th, el}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.try_table{bt, cs, body}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.br{+l}:
      (hx, hr) = hc
      br.at.sim(R.lim(fx), l, labels, results, stack, locals, s, hl, hst, hlo, hs)
    case Sx.Wasm.Instr.br_if{l}:
      (hx, hr) = hc
      br_if.sim(R.lim(fx), l, rest, labels, results, stack, locals, s, hr, hl, hst, hlo, hs)
    case Sx.Wasm.Instr.br_table{ls, d}:
      (hx, hr) = hc
      br_table.sim(R.lim(fx), ls, d, labels, results, stack, locals, s, hl, hst, hlo, hs)
    case Sx.Wasm.Instr.br_on_null{l}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.br_on_non_null{l}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.return{}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.call{+fi}:
      (hx, hr) = hc
      +fs = Ex.Wasm.Fixed.funcs(fx)
      %Equal.sym(Maybe<&2, Old.Wasm.Func>, Old.Wasm.func.at(R.old.funcs(fs), fi), Maybe.map(&2, Sx.Wasm.Func, Old.Wasm.Func, u => R.old.func(u), Ex.Wasm.at(Sx.Wasm.Func, fs, fi)), Ls.funcs.at.old(fs, fi)) :
        R.sim.step(R.lim(fx), Ex.Wasm.step.invoke(fx, Ex.Wasm.at(Sx.Wasm.Func, fs, fi), False{}, rest, labels, results, stack, locals, s), Old.Wasm.step.call(R.old.types(Ex.Wasm.Fixed.types(fx)), _, R.old.instrs(rest), R.old.labels(labels), results, R.old.values(stack), R.old.values(locals), R.old.mem(R.lim(fx), s)))
      call.sim(R.lim(fx), fx, Ex.Wasm.at(Sx.Wasm.Func, fs, fi), Ls.funcs.at.ok(fs, fi, hfs), rest, labels, results, stack, locals, s, hr, hl, hst, hlo, hs)
    case Sx.Wasm.Instr.call_ref{y}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.call_indirect{t, y}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.return_call{y}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.return_call_ref{y}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.return_call_indirect{t, y}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.throw{t}:
      (hx, hr) = hc
      match hx:
    case Sx.Wasm.Instr.throw_ref{}:
      (hx, hr) = hc
      match hx:

# one step of a frame of the subset, on a store of the subset, of a module
# whose functions are of the subset, stands for the old step, and stays in
# the subset
def step(
  +fx: Ex.Wasm.Fixed, f: Ex.Wasm.Frame, +s: Ex.Wasm.Store, +hfs: R.ok.funcs(Ex.Wasm.Fixed.funcs(fx)), hf: R.ok.frame(f), hs: R.ok.store(s)
) -> R.sim.step(R.lim(fx), Ex.Wasm.step(fx, f, s), Old.Wasm.step(R.old.types(Ex.Wasm.Fixed.types(fx)), R.old.funcs(Ex.Wasm.Fixed.funcs(fx)), R.old.frame(f), R.old.mem(R.lim(fx), s))):
  match f:
    case Ex.Wasm.Frame{code, +labels, +results, +stack, +locals}:
      match code:
        case Nil{}:
          (hc, h1) = hf
          (hl, h2) = h1
          (hst, hlo) = h2
          end.sim(R.lim(fx), labels, results, stack, locals, s, hl, hst, hlo, hs)
        case Con{x, +rest}:
          (hc, h1) = hf
          (hl, h2) = h1
          (hst, hlo) = h2
          instr.sim(fx, x, rest, labels, results, stack, locals, s, hfs, hc, hl, hst, hlo, hs)
