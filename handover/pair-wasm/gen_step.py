o=[]; w=o.append
w('''# One step of a WASM machine, whatever its instruction is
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
''')
W='Wh.Wasm.Window{ix, w, lo, hi, live}'
REFL='Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)'
def frame(code): return f'Ex.Wasm.Frame{{{code}, labels, results, stack, locals}}'
w(f'''def step.instr(+fx: Ex.Wasm.Fixed, x: Sx.Wasm.Instr, +rest: Is(), +labels: Ls(), +results: Nat, +stack: Wr.Vs(), +locals: Wr.Vs(), +s: Ex.Wasm.Store, +live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s, ix)),
  +g: {{Wh.Wasm.access({W}, {frame('Con{x, rest}')}) == True{{}} : Bool}}) -> So.To(live, ix, s, St.Step.store(Ex.Wasm.step.instr(fx, x, rest, labels, results, stack, locals, s))):
  match x:''')
def case(p,b): w(f'    case Sx.Wasm.Instr.{p}:'); w('      '+b)
def ps(ex,args):  # still plain
    return f'plain.still(Ex.Wasm.{ex}({args}), rest, labels, results, locals, live, ix, s, z, St.{ex}({args}))'
def ct(ex,args): return f'still(Ex.Wasm.{ex}({args}), live, ix, s, z, St.{ex}({args}))'
def wr(ex,args,pf): return f'plain(Ex.Wasm.{ex}({args}), rest, labels, results, locals, live, ix, s, {pf})'
C='rest, labels, results, stack, locals, s'
FT='Ex.Wasm.blocktype(Ex.Wasm.Fixed.types(fx), bt)'
AT='Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), f)'
A0='live, ix, w, lo, hi, s'
case('const{_}',REFL)
case('unop{_, +op}',ps('exec.unop','op, stack, s'))
case('binop{_, +op}',ps('exec.binop','op, stack, s'))
case('eqz{_}',ps('exec.eqz','stack, s'))
case('relop{_, +op}',ps('exec.relop','op, stack, s'))
case('cvtop{+t, +op, _}',ps('exec.cvtop','t, op, stack, s'))
case('vec{+op}',ps('exec.vec','Ex.Wasm.Fixed.relaxed(fx), op, stack, s'))
case('ref_null{_}',REFL)
case('ref_is_null{}',ps('exec.is_null','stack, s'))
case('ref_as_non_null{}',ps('exec.as_non_null','stack, s'))
case('ref_func{_}',REFL); case('nop{}',REFL); case('unreachable{}',REFL)
case('drop{}',ps('exec.drop','stack, s')); case('select{_}',ps('exec.select','stack, s'))
case('local_get{_}',REFL)
case('local_set{+i}',ct('step.set','i, '+C)); case('local_tee{+i}',ct('step.tee','i, '+C))
case('global_get{+i}',ps('exec.global_get','i, stack, s')); case('global_set{+i}',ps('exec.global_set','i, stack, s'))
for n in ['table_get','table_set','table_size','table_grow','table_fill','elem_drop']: case(n+'{+t}',ps('exec.'+n,'t, stack, s'))
case('table_copy{+t, +u}',ps('exec.table_copy','t, u, stack, s')); case('table_init{+t, +e}',ps('exec.table_init','t, e, stack, s'))
case('load{+t, +pack, +ma}',wr('exec.load','t, pack, ma, stack, s','Sp.exec.load(live, ix, s, t, pack, ma, stack, z)'))
case('store{_, +bits, +ma}',wr('exec.store','bits, ma, stack, s',f'Sp.exec.store({A0}, bits, ma, stack, z, wd, g)'))
case('vload{+how, +ma}',ps('exec.vload','how, ma, stack, s'))
case('vload_lane{+k, +ma, +i}',ps('exec.vload_lane','k, ma, i, stack, s'))
case('vstore{+ma}',wr('exec.vstore','ma, stack, s',f'Sp.exec.vstore({A0}, ma, stack, z, wd, g)'))
case('vstore_lane{+k, +ma, +i}',wr('exec.vstore_lane','k, ma, i, stack, s',f'Sp.exec.vstore_lane({A0}, k, i, ma, stack, z, wd, g)'))
case('memory_size{+m}',ps('exec.memory_size','m, stack, s'))
case('memory_grow{+m}',wr('exec.memory_grow','Ex.Wasm.Fixed.pages(fx), m, stack, s','Gw.exec.memory_grow(live, ix, s, Ex.Wasm.Fixed.pages(fx), m, stack, z)'))
case('memory_fill{+m}',wr('exec.memory_fill','m, stack, s',f'Sp.exec.memory_fill({A0}, m, stack, z, g)'))
case('memory_copy{+m, +n}',wr('exec.memory_copy','m, n, stack, s',f'Sp.exec.memory_copy({A0}, m, n, stack, z, g)'))
case('memory_init{+m, +d}',wr('exec.memory_init','m, d, stack, s',f'Sp.exec.memory_init({A0}, m, d, stack, z, g)'))
case('data_drop{+d}',ps('exec.data_drop','d, stack, s'))
case('block{+bt, +body}',ct('step.block',f'{FT}, None{{}}, Nil{{}}, body, {C}'))
case('loop{+bt, +body}',ct('step.block',f'{FT}, Some{{body}}, Nil{{}}, body, {C}'))
case('if{+bt, +then, +else}',ct('step.if',f'{FT}, then, else, {C}'))
case('try_table{+bt, +cs, +body}',ct('step.block',f'{FT}, None{{}}, cs, body, {C}'))
case('br{+l}',ct('step.br','List.drop(&2, Ex.Wasm.Label, labels, U32.to_nat(l)), results, stack, locals, s'))
case('br_if{+l}',ct('step.br_if','l, '+C)); case('br_table{+ls, +d}',ct('step.br_table','ls, d, labels, results, stack, locals, s'))
case('br_on_null{+l}',ct('step.br_on_null','l, '+C)); case('br_on_non_null{+l}',ct('step.br_on_non_null','l, '+C))
case('return{}',ct('step.br','Nil{}, results, stack, locals, s'))
for pre,b in [('','False{}'),('return_','True{}')]:
    case(pre+'call{+f}',ct('step.invoke',f'fx, {AT}, {b}, {C}')); case(pre+'call_ref{_}',ct('step.call_ref',f'fx, {b}, {C}'))
    case(pre+'call_indirect{+t, +y}',ct('step.call_indirect',f'fx, t, y, {b}, {C}'))
case('throw{+t}',ct('step.throw','fx, t, labels, results, stack, locals, s')); case('throw_ref{}',ct('step.throw_ref','labels, results, stack, locals, s'))
w(f'''
# LEMMA
def step.keeps(+fx: Ex.Wasm.Fixed, f: Ex.Wasm.Frame, +s: Ex.Wasm.Store, +live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s, ix)),
  +g: {{Wh.Wasm.access({W}, f) == True{{}} : Bool}}) -> So.To(live, ix, s, St.Step.store(Ex.Wasm.step(fx, f, s))):
  match f:
    case Ex.Wasm.Frame{{Nil{{}}, +labels, +results, +stack, +locals}}:
      still(Ex.Wasm.step.end(labels, results, stack, locals, s), live, ix, s, z, St.step.end(labels, results, stack, locals, s))
    case Ex.Wasm.Frame{{Con{{+x, +rest}}, +labels, +results, +stack, +locals}}:
      step.instr(fx, x, rest, labels, results, stack, locals, s, live, ix, w, lo, hi, z, wd, g)
''')
open('REPOS/bb-merge/pair-wasm/src/Targets/Wasm/Model/proofs/step.bend','w',encoding='utf-8',newline='\n').write('\n'.join(o))
