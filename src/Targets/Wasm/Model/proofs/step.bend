# One step of a WASM machine, whatever its instruction is
# =======================================================
#
# LEMMA step.keeps: if Wasm.access of the pair lets the next instruction run, the step leaves each byte of the shared memory that is not safe to write as it was,
# and the memory does not get shorter. It speaks of Wasm.step itself, so an instruction that writes and is not in the list of Wasm.access would make it false.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../Pair/Model/host.bend as H
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/memory.bend as Mm
import ../shared/exec.bend as Ex
import ../host.bend as Wh
import ./keep.bend as Kp
import ./still.bend as St
import ./stores.bend as So
import ./writes.bend as Wr
import ./steps.bend as Sp
import ./grows.bend as Gw

def Is() -> Data:
  List<&2, Sx.Wasm.Instr>

def Ls() -> Data:
  List<&2, Ex.Wasm.Label>

# a step that leaves the memories as they were
def still(t: Ex.Wasm.Step, -live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), e: {St.Step.mems(t) == Ex.Wasm.Store.mems(s) : St.MS()}) -> So.To(live, ix, s, St.Step.store(t)):
  So.to.same(live, ix, s, St.Step.store(t), z, e)

# the step of an instruction of the stack and the store alone
def plain(p: Ex.Wasm.Plain, -rest: Is(), -labels: Ls(), -results: Nat, -locals: Wr.Vs(), -live: H.Live, -ix: U32, -s: Ex.Wasm.Store, h: So.To.plain(live, ix, s, p)) -> So.To(live, ix, s, St.Step.store(Ex.Wasm.step.plain(p, rest, labels, results, locals))):
  match p:
    case Ex.Wasm.Plain.ok{_, _}:
      h
    case Ex.Wasm.Plain.trap{_}:
      h

def plain.still(+p: Ex.Wasm.Plain, -rest: Is(), -labels: Ls(), -results: Nat, -locals: Wr.Vs(), -live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), e: {St.Plain.mems(p) == Ex.Wasm.Store.mems(s) : St.MS()}) ->
  So.To(live, ix, s, St.Step.store(Ex.Wasm.step.plain(p, rest, labels, results, locals))):
  plain(p, rest, labels, results, locals, live, ix, s, So.to.same(live, ix, s, St.Plain.store(p), z, e))

def step.instr(+fx: Ex.Wasm.Fixed, x: Sx.Wasm.Instr, +rest: Is(), +labels: Ls(), +results: Nat, +stack: Wr.Vs(), +locals: Wr.Vs(), +s: Ex.Wasm.Store, +live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s, ix)),
  +g: {Wh.Wasm.access(Wh.Wasm.Window{ix, w, lo, hi, live}, Ex.Wasm.Frame{Con{x, rest}, labels, results, stack, locals}) == True{} : Bool}) -> So.To(live, ix, s, St.Step.store(Ex.Wasm.step.instr(fx, x, rest, labels, results, stack, locals, s))):
  match x:
    case Sx.Wasm.Instr.const{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Instr.unop{_, +op}:
      plain.still(Ex.Wasm.exec.unop(op, stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.unop(op, stack, s))
    case Sx.Wasm.Instr.binop{_, +op}:
      plain.still(Ex.Wasm.exec.binop(op, stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.binop(op, stack, s))
    case Sx.Wasm.Instr.eqz{_}:
      plain.still(Ex.Wasm.exec.eqz(stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.eqz(stack, s))
    case Sx.Wasm.Instr.relop{_, +op}:
      plain.still(Ex.Wasm.exec.relop(op, stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.relop(op, stack, s))
    case Sx.Wasm.Instr.cvtop{+t, +op, _}:
      plain.still(Ex.Wasm.exec.cvtop(t, op, stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.cvtop(t, op, stack, s))
    case Sx.Wasm.Instr.vec{+op}:
      plain.still(Ex.Wasm.exec.vec(Ex.Wasm.Fixed.relaxed(fx), op, stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.vec(Ex.Wasm.Fixed.relaxed(fx), op, stack, s))
    case Sx.Wasm.Instr.ref_null{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Instr.ref_is_null{}:
      plain.still(Ex.Wasm.exec.is_null(stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.is_null(stack, s))
    case Sx.Wasm.Instr.ref_as_non_null{}:
      plain.still(Ex.Wasm.exec.as_non_null(stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.as_non_null(stack, s))
    case Sx.Wasm.Instr.ref_func{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Instr.nop{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Instr.unreachable{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Instr.drop{}:
      plain.still(Ex.Wasm.exec.drop(stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.drop(stack, s))
    case Sx.Wasm.Instr.select{_}:
      plain.still(Ex.Wasm.exec.select(stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.select(stack, s))
    case Sx.Wasm.Instr.local_get{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Instr.local_set{+i}:
      still(Ex.Wasm.step.set(i, rest, labels, results, stack, locals, s), live, ix, s, z, St.step.set(i, rest, labels, results, stack, locals, s))
    case Sx.Wasm.Instr.local_tee{+i}:
      still(Ex.Wasm.step.tee(i, rest, labels, results, stack, locals, s), live, ix, s, z, St.step.tee(i, rest, labels, results, stack, locals, s))
    case Sx.Wasm.Instr.global_get{+i}:
      plain.still(Ex.Wasm.exec.global_get(i, stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.global_get(i, stack, s))
    case Sx.Wasm.Instr.global_set{+i}:
      plain.still(Ex.Wasm.exec.global_set(i, stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.global_set(i, stack, s))
    case Sx.Wasm.Instr.table_get{+t}:
      plain.still(Ex.Wasm.exec.table_get(t, stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.table_get(t, stack, s))
    case Sx.Wasm.Instr.table_set{+t}:
      plain.still(Ex.Wasm.exec.table_set(t, stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.table_set(t, stack, s))
    case Sx.Wasm.Instr.table_size{+t}:
      plain.still(Ex.Wasm.exec.table_size(t, stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.table_size(t, stack, s))
    case Sx.Wasm.Instr.table_grow{+t}:
      plain.still(Ex.Wasm.exec.table_grow(t, stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.table_grow(t, stack, s))
    case Sx.Wasm.Instr.table_fill{+t}:
      plain.still(Ex.Wasm.exec.table_fill(t, stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.table_fill(t, stack, s))
    case Sx.Wasm.Instr.elem_drop{+t}:
      plain.still(Ex.Wasm.exec.elem_drop(t, stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.elem_drop(t, stack, s))
    case Sx.Wasm.Instr.table_copy{+t, +u}:
      plain.still(Ex.Wasm.exec.table_copy(t, u, stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.table_copy(t, u, stack, s))
    case Sx.Wasm.Instr.table_init{+t, +e}:
      plain.still(Ex.Wasm.exec.table_init(t, e, stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.table_init(t, e, stack, s))
    case Sx.Wasm.Instr.load{+t, +pack, +ma}:
      plain(Ex.Wasm.exec.load(t, pack, ma, stack, s), rest, labels, results, locals, live, ix, s, Sp.exec.load(live, ix, s, t, pack, ma, stack, z))
    case Sx.Wasm.Instr.store{_, +bits, +ma}:
      plain(Ex.Wasm.exec.store(bits, ma, stack, s), rest, labels, results, locals, live, ix, s, Sp.exec.store(live, ix, w, lo, hi, s, bits, ma, stack, z, wd, g))
    case Sx.Wasm.Instr.vload{+how, +ma}:
      plain.still(Ex.Wasm.exec.vload(how, ma, stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.vload(how, ma, stack, s))
    case Sx.Wasm.Instr.vload_lane{+k, +ma, +i}:
      plain.still(Ex.Wasm.exec.vload_lane(k, ma, i, stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.vload_lane(k, ma, i, stack, s))
    case Sx.Wasm.Instr.vstore{+ma}:
      plain(Ex.Wasm.exec.vstore(ma, stack, s), rest, labels, results, locals, live, ix, s, Sp.exec.vstore(live, ix, w, lo, hi, s, ma, stack, z, wd, g))
    case Sx.Wasm.Instr.vstore_lane{+k, +ma, +i}:
      plain(Ex.Wasm.exec.vstore_lane(k, ma, i, stack, s), rest, labels, results, locals, live, ix, s, Sp.exec.vstore_lane(live, ix, w, lo, hi, s, k, i, ma, stack, z, wd, g))
    case Sx.Wasm.Instr.memory_size{+m}:
      plain.still(Ex.Wasm.exec.memory_size(m, stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.memory_size(m, stack, s))
    case Sx.Wasm.Instr.memory_grow{+m}:
      plain(Ex.Wasm.exec.memory_grow(Ex.Wasm.Fixed.pages(fx), m, stack, s), rest, labels, results, locals, live, ix, s, Gw.exec.memory_grow(live, ix, s, Ex.Wasm.Fixed.pages(fx), m, stack, z))
    case Sx.Wasm.Instr.memory_fill{+m}:
      plain(Ex.Wasm.exec.memory_fill(m, stack, s), rest, labels, results, locals, live, ix, s, Sp.exec.memory_fill(live, ix, w, lo, hi, s, m, stack, z, g))
    case Sx.Wasm.Instr.memory_copy{+m, +n}:
      plain(Ex.Wasm.exec.memory_copy(m, n, stack, s), rest, labels, results, locals, live, ix, s, Sp.exec.memory_copy(live, ix, w, lo, hi, s, m, n, stack, z, g))
    case Sx.Wasm.Instr.memory_init{+m, +d}:
      plain(Ex.Wasm.exec.memory_init(m, d, stack, s), rest, labels, results, locals, live, ix, s, Sp.exec.memory_init(live, ix, w, lo, hi, s, m, d, stack, z, g))
    case Sx.Wasm.Instr.data_drop{+d}:
      plain.still(Ex.Wasm.exec.data_drop(d, stack, s), rest, labels, results, locals, live, ix, s, z, St.exec.data_drop(d, stack, s))
    case Sx.Wasm.Instr.block{+bt, +body}:
      still(Ex.Wasm.step.block(Ex.Wasm.blocktype(Ex.Wasm.Fixed.types(fx), bt), None{}, Nil{}, body, rest, labels, results, stack, locals, s), live, ix, s, z, St.step.block(Ex.Wasm.blocktype(Ex.Wasm.Fixed.types(fx), bt), None{}, Nil{}, body, rest, labels, results, stack, locals, s))
    case Sx.Wasm.Instr.loop{+bt, +body}:
      still(Ex.Wasm.step.block(Ex.Wasm.blocktype(Ex.Wasm.Fixed.types(fx), bt), Some{body}, Nil{}, body, rest, labels, results, stack, locals, s), live, ix, s, z, St.step.block(Ex.Wasm.blocktype(Ex.Wasm.Fixed.types(fx), bt), Some{body}, Nil{}, body, rest, labels, results, stack, locals, s))
    case Sx.Wasm.Instr.if{+bt, +then, +else}:
      still(Ex.Wasm.step.if(Ex.Wasm.blocktype(Ex.Wasm.Fixed.types(fx), bt), then, else, rest, labels, results, stack, locals, s), live, ix, s, z, St.step.if(Ex.Wasm.blocktype(Ex.Wasm.Fixed.types(fx), bt), then, else, rest, labels, results, stack, locals, s))
    case Sx.Wasm.Instr.try_table{+bt, +cs, +body}:
      still(Ex.Wasm.step.block(Ex.Wasm.blocktype(Ex.Wasm.Fixed.types(fx), bt), None{}, cs, body, rest, labels, results, stack, locals, s), live, ix, s, z, St.step.block(Ex.Wasm.blocktype(Ex.Wasm.Fixed.types(fx), bt), None{}, cs, body, rest, labels, results, stack, locals, s))
    case Sx.Wasm.Instr.br{+l}:
      still(Ex.Wasm.step.br(List.drop(&2, Ex.Wasm.Label, labels, U32.to_nat(l)), results, stack, locals, s), live, ix, s, z, St.step.br(List.drop(&2, Ex.Wasm.Label, labels, U32.to_nat(l)), results, stack, locals, s))
    case Sx.Wasm.Instr.br_if{+l}:
      still(Ex.Wasm.step.br_if(l, rest, labels, results, stack, locals, s), live, ix, s, z, St.step.br_if(l, rest, labels, results, stack, locals, s))
    case Sx.Wasm.Instr.br_table{+ls, +d}:
      still(Ex.Wasm.step.br_table(ls, d, labels, results, stack, locals, s), live, ix, s, z, St.step.br_table(ls, d, labels, results, stack, locals, s))
    case Sx.Wasm.Instr.br_on_null{+l}:
      still(Ex.Wasm.step.br_on_null(l, rest, labels, results, stack, locals, s), live, ix, s, z, St.step.br_on_null(l, rest, labels, results, stack, locals, s))
    case Sx.Wasm.Instr.br_on_non_null{+l}:
      still(Ex.Wasm.step.br_on_non_null(l, rest, labels, results, stack, locals, s), live, ix, s, z, St.step.br_on_non_null(l, rest, labels, results, stack, locals, s))
    case Sx.Wasm.Instr.return{}:
      still(Ex.Wasm.step.br(Nil{}, results, stack, locals, s), live, ix, s, z, St.step.br(Nil{}, results, stack, locals, s))
    case Sx.Wasm.Instr.call{+f}:
      still(Ex.Wasm.step.invoke(fx, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), f), False{}, rest, labels, results, stack, locals, s), live, ix, s, z, St.step.invoke(fx, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), f), False{}, rest, labels, results, stack, locals, s))
    case Sx.Wasm.Instr.call_ref{_}:
      still(Ex.Wasm.step.call_ref(fx, False{}, rest, labels, results, stack, locals, s), live, ix, s, z, St.step.call_ref(fx, False{}, rest, labels, results, stack, locals, s))
    case Sx.Wasm.Instr.call_indirect{+t, +y}:
      still(Ex.Wasm.step.call_indirect(fx, t, y, False{}, rest, labels, results, stack, locals, s), live, ix, s, z, St.step.call_indirect(fx, t, y, False{}, rest, labels, results, stack, locals, s))
    case Sx.Wasm.Instr.return_call{+f}:
      still(Ex.Wasm.step.invoke(fx, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), f), True{}, rest, labels, results, stack, locals, s), live, ix, s, z, St.step.invoke(fx, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), f), True{}, rest, labels, results, stack, locals, s))
    case Sx.Wasm.Instr.return_call_ref{_}:
      still(Ex.Wasm.step.call_ref(fx, True{}, rest, labels, results, stack, locals, s), live, ix, s, z, St.step.call_ref(fx, True{}, rest, labels, results, stack, locals, s))
    case Sx.Wasm.Instr.return_call_indirect{+t, +y}:
      still(Ex.Wasm.step.call_indirect(fx, t, y, True{}, rest, labels, results, stack, locals, s), live, ix, s, z, St.step.call_indirect(fx, t, y, True{}, rest, labels, results, stack, locals, s))
    case Sx.Wasm.Instr.throw{+t}:
      still(Ex.Wasm.step.throw(fx, t, labels, results, stack, locals, s), live, ix, s, z, St.step.throw(fx, t, labels, results, stack, locals, s))
    case Sx.Wasm.Instr.throw_ref{}:
      still(Ex.Wasm.step.throw_ref(labels, results, stack, locals, s), live, ix, s, z, St.step.throw_ref(labels, results, stack, locals, s))

# LEMMA
def step.keeps(+fx: Ex.Wasm.Fixed, f: Ex.Wasm.Frame, +s: Ex.Wasm.Store, +live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s, ix)),
  +g: {Wh.Wasm.access(Wh.Wasm.Window{ix, w, lo, hi, live}, f) == True{} : Bool}) -> So.To(live, ix, s, St.Step.store(Ex.Wasm.step(fx, f, s))):
  match f:
    case Ex.Wasm.Frame{Nil{}, +labels, +results, +stack, +locals}:
      still(Ex.Wasm.step.end(labels, results, stack, locals, s), live, ix, s, z, St.step.end(labels, results, stack, locals, s))
    case Ex.Wasm.Frame{Con{+x, +rest}, +labels, +results, +stack, +locals}:
      step.instr(fx, x, rest, labels, results, stack, locals, s, live, ix, w, lo, hi, z, wd, g)
