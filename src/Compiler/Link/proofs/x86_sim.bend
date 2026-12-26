# Link: multi-frame X86 <-> Wasm simulation (Section 1: bridges & arg-splitting)
# ==============================================================================
#
# Bridges between Emit/Object/Module/Slots/Wasm and X86 runtime invariants:
# 1. typed.weaken (As.typed monotonicity under base operand stack).
# 2. depth.peak_le_ps (Sl.Body.ps_ok + typed + CallArityOk -> peak0 < 2^31).
# 3. Module/Type/Slot/Table/Canon bridges (Mp.Types, V.Cn, InW.Fx, Tb.Table, arity.canon.all).
# 4. stack_split_args (splits StackRel + StackTyped + V.Pops into RegArgs, ShiftArgs,
#    SpillArgs, ShiftSpillFit, LocalsFit, OverFit, and caller StackRel).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as WmM
import ../../../Wasm/shared/valid.bend as Vd
import ../../../Wasm/shared/exec.bend as Ex
import ../../../Wasm/impl.bend as Wm
import ../../../X86/shared/word.bend as XW
import ../../../X86/shared/memory.bend as XM
import ../../../X86/shared/elf.bend as XEl
import ../../../X86/shared/exec.bend as XE
import ../../../X86/impl.bend as X86
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/sums.bend as U
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/access.bend as A
import ../../shared/wasm/index.bend as I
import ../../shared/wasm/code.bend as C
import ../../shared/wasm/func.bend as F
import ../../shared/wasm/items.bend as It
import ../../shared/wasm/module.bend as M
import ../../shared/wasm/valid.bend as V
import ../../shared/wasm/typed.bend as T
import ../../shared/wasm/modvalid.bend as Mv
import ../../shared/wasm/memstep.bend as Ms
import ../../shared/wasm/table.bend as Tb
import ../../shared/wasm/fixed.bend as Fx
import ../../shared/wasm/inst.bend as InW
import ../../shared/x86/word.bend as X
import ../../shared/x86/step.bend as XSt
import ./nums.bend as Nu
import ./low.bend as Lo
import ./slots.bend as Sl
import ./valid.bend as Va
import ./arity.bend as Ar
import ./laid_bytes.bend as Lb
import ./x86_emit.bend as Xe
import ./x86_state.bend as St
import ./x86_mem.bend as XMm
import ./x86_inv.bend as Iv
import ./x86_micro.bend as Mc
import ./x86_op.bend as Op
import ./x86_instr.bend as In
import ./x86_ctrl.bend as Ct
import ./x86_call.bend as Ca
import ./x86_world.bend as Wd
import ./x86_step.bend as Xs

def Bs() -> Data:
  List<&2, Word(8n)>

def Vals() -> Data:
  List<&2, Sx.Wasm.Value>

# ---------------------------------------------------------------------------
# 1.1. typed.weaken: As.typed monotonicity under appending base operand stack
# ---------------------------------------------------------------------------

def Out.app(t: T.Out, us: List<&2, Bool>) -> T.Out:
  match t:
    case T.Out.live{res}: T.Out.live{K.app(Bool, res, us)}
    case T.Out.dead{}: T.Out.dead{}

def pops.if.ok(ok: Bool, +r: Maybe<&2, List<&2, Bool>>, +rest: List<&2, Bool>,
  h: {V.Pops.if(ok, r) == Some{rest} : Maybe<&2, List<&2, Bool>>}) -> {ok == True{} : Bool}:
  match ok h:
    case True{} _: {==}
    case False{} h0: K.none.some(List<&2, Bool>, {False{} == True{} : Bool}, rest, h0)

def pops.if.r(ok: Bool, +r: Maybe<&2, List<&2, Bool>>, +rest: List<&2, Bool>,
  h: {V.Pops.if(ok, r) == Some{rest} : Maybe<&2, List<&2, Bool>>}) -> {r == Some{rest} : Maybe<&2, List<&2, Bool>>}:
  match ok h:
    case True{} h0: h0
    case False{} h0: K.none.some(List<&2, Bool>, {r == Some{rest} : Maybe<&2, List<&2, Bool>>}, rest, h0)

def pops.app(p: Nat, +v: Bool, vs: List<&2, Bool>, +us: List<&2, Bool>, +rest: List<&2, Bool>,
  +h: {V.Pops(p, v, vs) == Some{rest} : Maybe<&2, List<&2, Bool>>}) ->
  {V.Pops(p, v, K.app(Bool, vs, us)) == Some{K.app(Bool, rest, us)} : Maybe<&2, List<&2, Bool>>}:
  match p vs h:
    case 0n +vs0 h0:
      Equal.cong(List<&2, Bool>, Maybe<&2, List<&2, Bool>>, z => Some{K.app(Bool, z, us)}, vs0, rest, K.some.inj(List<&2, Bool>, vs0, rest, h0))
    case 1n++q Nil{} h0:
      K.none.some(List<&2, Bool>, {V.Pops(1n+q, v, us) == Some{K.app(Bool, rest, us)} : Maybe<&2, List<&2, Bool>>}, rest, h0)
    case 1n+q Con{+b, +vr} h0:
      +eb: {V.same(b, v) == True{} : Bool} = pops.if.ok(V.same(b, v), V.Pops(q, v, vr), rest, h0)
      +hr: {V.Pops(q, v, vr) == Some{rest} : Maybe<&2, List<&2, Bool>>} = pops.if.r(V.same(b, v), V.Pops(q, v, vr), rest, h0)
      %Equal.sym(Bool, V.same(b, v), True{}, eb) :
        {V.Pops.if(_, V.Pops(q, v, K.app(Bool, vr, us))) == Some{K.app(Bool, rest, us)} : Maybe<&2, List<&2, Bool>>}
      pops.app(q, v, vr, us, rest, hr)

def typed.when_weaken(ok: Bool, +r1: Maybe<&2, T.Out>, +r2: Maybe<&2, T.Out>, +us: List<&2, Bool>, +tout: T.Out,
  h: {T.when(ok, r1) == Some{tout} : Maybe<&2, T.Out>},
  f: {r1 == Some{tout} : Maybe<&2, T.Out>} -> {r2 == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}) ->
  {T.when(ok, r2) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}:
  match ok h:
    case True{} h0: f(h0)
    case False{} h0: K.none.some(T.Out, {None{} == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)

def typed.call_after_weaken(ms: Maybe<&2, List<&2, Bool>>, +p: Nat, +v: Bool, +vs: List<&2, Bool>, +us: List<&2, Bool>,
  +rest: List<&2, C.As>, +cn: V.Cn, +w: Bool, +tout: T.Out,
  ems: {V.Pops(p, v, vs) == ms : Maybe<&2, List<&2, Bool>>},
  h: {T.Call.after(ms, v, r => T.As.typed(rest, cn, w, r)) == Some{tout} : Maybe<&2, T.Out>},
  rec: @+r: List<&2, Bool> -> {T.As.typed(rest, cn, w, r) == Some{tout} : Maybe<&2, T.Out>} ->
       {T.As.typed(rest, cn, w, K.app(Bool, r, us)) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}) ->
  {T.Call.after(V.Pops(p, v, K.app(Bool, vs, us)), v, r => T.As.typed(rest, cn, w, r)) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}:
  match ms ems h:
    case None{} _ h0:
      K.none.some(T.Out, {T.Call.after(V.Pops(p, v, K.app(Bool, vs, us)), v, r => T.As.typed(rest, cn, w, r)) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Some{+r} em0 h0:
      %Equal.sym(Maybe<&2, List<&2, Bool>>, V.Pops(p, v, K.app(Bool, vs, us)), Some{K.app(Bool, r, us)}, pops.app(p, v, vs, us, r, em0)) :
        {T.Call.after(_, v, r2 => T.As.typed(rest, cn, w, r2)) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}
      rec(Con{v, r}, h0)

def typed.call_weaken(mt: Maybe<&2, It.Ty>, +vs: List<&2, Bool>, +us: List<&2, Bool>,
  +rest: List<&2, C.As>, +cn: V.Cn, +w: Bool, +tout: T.Out,
  h: {T.Call.typed(mt, vs, r => T.As.typed(rest, cn, w, r)) == Some{tout} : Maybe<&2, T.Out>},
  rec: @+r: List<&2, Bool> -> {T.As.typed(rest, cn, w, r) == Some{tout} : Maybe<&2, T.Out>} ->
       {T.As.typed(rest, cn, w, K.app(Bool, r, us)) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}) ->
  {T.Call.typed(mt, K.app(Bool, vs, us), r => T.As.typed(rest, cn, w, r)) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}:
  match mt h:
    case None{} h0:
      K.none.some(T.Out, {None{} == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Some{It.Ty{+p, +v}} h0:
      typed.call_after_weaken(V.Pops(p, v, vs), p, v, vs, us, rest, cn, w, tout, {==}, h0, rec)

def typed.tail_after_weaken(ms: Maybe<&2, List<&2, Bool>>, +p: Nat, +v: Bool, +vs: List<&2, Bool>, +us: List<&2, Bool>, +tout: T.Out,
  ems: {V.Pops(p, v, vs) == ms : Maybe<&2, List<&2, Bool>>},
  h: {T.Tail.after(ms) == Some{tout} : Maybe<&2, T.Out>}) ->
  {T.Tail.after(V.Pops(p, v, K.app(Bool, vs, us))) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}:
  match ms ems h:
    case None{} _ h0:
      K.none.some(T.Out, {T.Tail.after(V.Pops(p, v, K.app(Bool, vs, us))) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Some{+r} em0 h0:
      +et: {T.Out.dead{} == tout : T.Out} = K.some.inj(T.Out, T.Out.dead{}, tout, h0)
      %Equal.sym(Maybe<&2, List<&2, Bool>>, V.Pops(p, v, K.app(Bool, vs, us)), Some{K.app(Bool, r, us)}, pops.app(p, v, vs, us, r, em0)) :
        {T.Tail.after(_) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}
      %et : {Some{T.Out.dead{}} == Some{Out.app(_, us)} : Maybe<&2, T.Out>}
      {==}

def typed.tail_weaken(mt: Maybe<&2, It.Ty>, +w: Bool, +vs: List<&2, Bool>, +us: List<&2, Bool>, +tout: T.Out,
  h: {T.Tail.typed(mt, w, vs) == Some{tout} : Maybe<&2, T.Out>}) ->
  {T.Tail.typed(mt, w, K.app(Bool, vs, us)) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}:
  match mt h:
    case None{} h0:
      K.none.some(T.Out, {None{} == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Some{It.Ty{+p, +v}} h0:
      typed.when_weaken(V.same(v, w), T.Tail.after(V.Pops(p, v, vs)), T.Tail.after(V.Pops(p, v, K.app(Bool, vs, us))), us, tout, h0,
        h1 => typed.tail_after_weaken(V.Pops(p, v, vs), p, v, vs, us, tout, {==}, h1))

def typed.op_weaken(op: C.Op, +rest: List<&2, C.As>, +cn: V.Cn, +w: Bool, vs: List<&2, Bool>, +us: List<&2, Bool>, +tout: T.Out,
  h: {T.As.typed(Con{C.As.op{op}, rest}, cn, w, vs) == Some{tout} : Maybe<&2, T.Out>},
  rec: @+r: List<&2, Bool> -> {T.As.typed(rest, cn, w, r) == Some{tout} : Maybe<&2, T.Out>} ->
       {T.As.typed(rest, cn, w, K.app(Bool, r, us)) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}) ->
  {T.As.typed(Con{C.As.op{op}, rest}, cn, w, K.app(Bool, vs, us)) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}:
  match op rest vs h:
    case C.Op.drop{} _ Con{_, +vr} h0: rec(vr, h0)
    case C.Op.drop{} _ Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.drop{}}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.select{} _ Con{False{}, Con{True{}, Con{True{}, +vr}}} h0: rec(Con{True{}, vr}, h0)
    case C.Op.select{} _ Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.select{}}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.select{} _ Con{True{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.select{}}, rest}, cn, w, Con{True{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.select{} _ Con{False{}, Nil{}} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.select{}}, rest}, cn, w, Con{False{}, us}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.select{} _ Con{False{}, Con{False{}, +vr}} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.select{}}, rest}, cn, w, Con{False{}, Con{False{}, K.app(Bool, vr, us)}}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.select{} _ Con{False{}, Con{True{}, Nil{}}} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.select{}}, rest}, cn, w, Con{False{}, Con{True{}, us}}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.select{} _ Con{False{}, Con{True{}, Con{False{}, +vr}}} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.select{}}, rest}, cn, w, Con{False{}, Con{True{}, Con{False{}, K.app(Bool, vr, us)}}}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.eqz{} _ Con{True{}, +vr} h0: rec(Con{False{}, vr}, h0)
    case C.Op.eqz{} _ Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.eqz{}}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.eqz{} _ Con{False{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.eqz{}}, rest}, cn, w, Con{False{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.un{+o} _ Con{True{}, +vr} h0:
      typed.when_weaken(Vd.Wasm.valid.is_unop(Sx.Wasm.Numtype.i64{}, o), T.As.typed(rest, cn, w, Con{True{}, vr}), T.As.typed(rest, cn, w, Con{True{}, K.app(Bool, vr, us)}), us, tout, h0, h1 => rec(Con{True{}, vr}, h1))
    case C.Op.un{+o} _ Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.un{o}}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.un{+o} _ Con{False{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.un{o}}, rest}, cn, w, Con{False{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.bin{+o} _ Con{True{}, Con{True{}, +vr}} h0:
      typed.when_weaken(Vd.Wasm.valid.is_binop(True{}, o), T.As.typed(rest, cn, w, Con{True{}, vr}), T.As.typed(rest, cn, w, Con{True{}, K.app(Bool, vr, us)}), us, tout, h0, h1 => rec(Con{True{}, vr}, h1))
    case C.Op.bin{+o} _ Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.bin{o}}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.bin{+o} _ Con{False{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.bin{o}}, rest}, cn, w, Con{False{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.bin{+o} _ Con{True{}, Nil{}} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.bin{o}}, rest}, cn, w, Con{True{}, us}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.bin{+o} _ Con{True{}, Con{False{}, +vr}} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.bin{o}}, rest}, cn, w, Con{True{}, Con{False{}, K.app(Bool, vr, us)}}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.rel{+o} _ Con{True{}, Con{True{}, +vr}} h0:
      typed.when_weaken(Vd.Wasm.valid.is_relop(True{}, o), T.As.typed(rest, cn, w, Con{False{}, vr}), T.As.typed(rest, cn, w, Con{False{}, K.app(Bool, vr, us)}), us, tout, h0, h1 => rec(Con{False{}, vr}, h1))
    case C.Op.rel{+o} _ Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.rel{o}}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.rel{+o} _ Con{False{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.rel{o}}, rest}, cn, w, Con{False{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.rel{+o} _ Con{True{}, Nil{}} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.rel{o}}, rest}, cn, w, Con{True{}, us}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.rel{+o} _ Con{True{}, Con{False{}, +vr}} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.rel{o}}, rest}, cn, w, Con{True{}, Con{False{}, K.app(Bool, vr, us)}}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.eqz32{} _ Con{False{}, +vr} h0: rec(Con{False{}, vr}, h0)
    case C.Op.eqz32{} _ Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.eqz32{}}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.eqz32{} _ Con{True{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.eqz32{}}, rest}, cn, w, Con{True{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.bin32{+o} _ Con{False{}, Con{False{}, +vr}} h0:
      typed.when_weaken(Vd.Wasm.valid.is_binop(True{}, o), T.As.typed(rest, cn, w, Con{False{}, vr}), T.As.typed(rest, cn, w, Con{False{}, K.app(Bool, vr, us)}), us, tout, h0, h1 => rec(Con{False{}, vr}, h1))
    case C.Op.bin32{+o} _ Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.bin32{o}}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.bin32{+o} _ Con{True{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.bin32{o}}, rest}, cn, w, Con{True{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.bin32{+o} _ Con{False{}, Nil{}} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.bin32{o}}, rest}, cn, w, Con{False{}, us}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.bin32{+o} _ Con{False{}, Con{True{}, +vr}} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.bin32{o}}, rest}, cn, w, Con{False{}, Con{True{}, K.app(Bool, vr, us)}}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.rel32{+o} _ Con{False{}, Con{False{}, +vr}} h0:
      typed.when_weaken(Vd.Wasm.valid.is_relop(True{}, o), T.As.typed(rest, cn, w, Con{False{}, vr}), T.As.typed(rest, cn, w, Con{False{}, K.app(Bool, vr, us)}), us, tout, h0, h1 => rec(Con{False{}, vr}, h1))
    case C.Op.rel32{+o} _ Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.rel32{o}}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.rel32{+o} _ Con{True{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.rel32{o}}, rest}, cn, w, Con{True{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.rel32{+o} _ Con{False{}, Nil{}} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.rel32{o}}, rest}, cn, w, Con{False{}, us}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.rel32{+o} _ Con{False{}, Con{True{}, +vr}} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.rel32{o}}, rest}, cn, w, Con{False{}, Con{True{}, K.app(Bool, vr, us)}}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.wrap{} _ Con{True{}, +vr} h0: rec(Con{False{}, vr}, h0)
    case C.Op.wrap{} _ Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.wrap{}}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.wrap{} _ Con{False{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.wrap{}}, rest}, cn, w, Con{False{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.extend{+s} _ Con{False{}, +vr} h0: rec(Con{True{}, vr}, h0)
    case C.Op.extend{+s} _ Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.extend{s}}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.extend{+s} _ Con{True{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.extend{s}}, rest}, cn, w, Con{True{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.return{} Nil{} Con{+b, _} h0:
      typed.when_weaken(V.same(b, w), Some{T.Out.dead{}}, Some{T.Out.dead{}}, us, tout, h0,
        h1 => (%K.some.inj(T.Out, T.Out.dead{}, tout, h1) : {Some{T.Out.dead{}} == Some{Out.app(_, us)} : Maybe<&2, T.Out>}; {==}))
    case C.Op.return{} Nil{} Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.return{}}, Nil{}}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.return{} Con{+rx, +rxs} _ h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.return{}}, Con{rx, rxs}}, cn, w, K.app(Bool, vs, us)) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case C.Op.unreachable{} Nil{} _ h0:
      %K.some.inj(T.Out, T.Out.dead{}, tout, h0) : {Some{T.Out.dead{}} == Some{Out.app(_, us)} : Maybe<&2, T.Out>}
      {==}
    case C.Op.unreachable{} Con{+rx, +rxs} _ h0: K.none.some(T.Out, {T.As.typed(Con{C.As.op{C.Op.unreachable{}}, Con{rx, rxs}}, cn, w, K.app(Bool, vs, us)) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)

def typed.weaken(xs: List<&2, C.As>, +cn: V.Cn, +w: Bool, vs: List<&2, Bool>, +us: List<&2, Bool>, +tout: T.Out,
  h: {T.As.typed(xs, cn, w, vs) == Some{tout} : Maybe<&2, T.Out>}) ->
  {T.As.typed(xs, cn, w, K.app(Bool, vs, us)) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}:
  match xs vs h:
    case Nil{} +vs0 h0:
      %K.some.inj(T.Out, T.Out.live{vs0}, tout, h0) : {Some{T.Out.live{K.app(Bool, vs0, us)}} == Some{Out.app(_, us)} : Maybe<&2, T.Out>}
      {==}
    case Con{C.As.op{+op}, +rest} +vs0 h0:
      typed.op_weaken(op, rest, cn, w, vs0, us, tout, h0, +r => hr => typed.weaken(rest, cn, w, r, us, tout, hr))
    case Con{C.As.i32{_}, +rest} +vs0 h0: typed.weaken(rest, cn, w, Con{False{}, vs0}, us, tout, h0)
    case Con{C.As.i64{_, _}, +rest} +vs0 h0: typed.weaken(rest, cn, w, Con{True{}, vs0}, us, tout, h0)
    case Con{C.As.ten{_, _}, +rest} +vs0 h0: typed.weaken(rest, cn, w, Con{True{}, vs0}, us, tout, h0)
    case Con{C.As.low{_, _}, +rest} +vs0 h0: typed.weaken(rest, cn, w, Con{True{}, vs0}, us, tout, h0)
    case Con{C.As.four{_}, +rest} +vs0 h0: typed.weaken(rest, cn, w, Con{True{}, vs0}, us, tout, h0)
    case Con{C.As.mask{_}, +rest} +vs0 h0: typed.weaken(rest, cn, w, Con{True{}, vs0}, us, tout, h0)
    case Con{C.As.reg{_}, +rest} +vs0 h0: typed.weaken(rest, cn, w, Con{True{}, vs0}, us, tout, h0)
    case Con{C.As.reg_set{_}, +rest} Con{True{}, +vr} h0: typed.weaken(rest, cn, w, vr, us, tout, h0)
    case Con{C.As.reg_set{+i}, +rest} Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.reg_set{i}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.reg_set{+i}, +rest} Con{False{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.reg_set{i}, rest}, cn, w, Con{False{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.load{_}, +rest} Con{False{}, +vr} h0: typed.weaken(rest, cn, w, Con{True{}, vr}, us, tout, h0)
    case Con{C.As.load{+o}, +rest} Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.load{o}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.load{+o}, +rest} Con{True{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.load{o}, rest}, cn, w, Con{True{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.store{_}, +rest} Con{True{}, Con{False{}, +vr}} h0: typed.weaken(rest, cn, w, vr, us, tout, h0)
    case Con{C.As.store{+o}, +rest} Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.store{o}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.store{+o}, +rest} Con{False{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.store{o}, rest}, cn, w, Con{False{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.store{+o}, +rest} Con{True{}, Nil{}} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.store{o}, rest}, cn, w, Con{True{}, us}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.store{+o}, +rest} Con{True{}, Con{True{}, +vr}} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.store{o}, rest}, cn, w, Con{True{}, Con{True{}, K.app(Bool, vr, us)}}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.load8{}, +rest} Con{False{}, +vr} h0: typed.weaken(rest, cn, w, Con{True{}, vr}, us, tout, h0)
    case Con{C.As.load8{}, +rest} Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.load8{}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.load8{}, +rest} Con{True{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.load8{}, rest}, cn, w, Con{True{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.store8{}, +rest} Con{True{}, Con{False{}, +vr}} h0: typed.weaken(rest, cn, w, vr, us, tout, h0)
    case Con{C.As.store8{}, +rest} Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.store8{}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.store8{}, +rest} Con{False{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.store8{}, rest}, cn, w, Con{False{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.store8{}, +rest} Con{True{}, Nil{}} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.store8{}, rest}, cn, w, Con{True{}, us}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.store8{}, +rest} Con{True{}, Con{True{}, +vr}} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.store8{}, rest}, cn, w, Con{True{}, Con{True{}, K.app(Bool, vr, us)}}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.grow{}, +rest} Con{False{}, +vr} h0: typed.weaken(rest, cn, w, Con{False{}, vr}, us, tout, h0)
    case Con{C.As.grow{}, +rest} Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.grow{}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.grow{}, +rest} Con{True{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.grow{}, rest}, cn, w, Con{True{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.far_load{}, +rest} Con{False{}, +vr} h0: typed.weaken(rest, cn, w, Con{True{}, vr}, us, tout, h0)
    case Con{C.As.far_load{}, +rest} Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.far_load{}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.far_load{}, +rest} Con{True{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.far_load{}, rest}, cn, w, Con{True{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.far_store{}, +rest} Con{True{}, Con{False{}, +vr}} h0: typed.weaken(rest, cn, w, vr, us, tout, h0)
    case Con{C.As.far_store{}, +rest} Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.far_store{}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.far_store{}, +rest} Con{False{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.far_store{}, rest}, cn, w, Con{False{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.far_store{}, +rest} Con{True{}, Nil{}} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.far_store{}, rest}, cn, w, Con{True{}, us}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.far_store{}, +rest} Con{True{}, Con{True{}, +vr}} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.far_store{}, rest}, cn, w, Con{True{}, Con{True{}, K.app(Bool, vr, us)}}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.far_grow{}, +rest} Con{False{}, +vr} h0: typed.weaken(rest, cn, w, Con{False{}, vr}, us, tout, h0)
    case Con{C.As.far_grow{}, +rest} Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.far_grow{}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.far_grow{}, +rest} Con{True{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.far_grow{}, rest}, cn, w, Con{True{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.get{_}, +rest} +vs0 h0: typed.weaken(rest, cn, w, Con{w, vs0}, us, tout, h0)
    case Con{C.As.set{_}, +rest} Con{+b, +vr} h0:
      typed.when_weaken(V.same(b, w), T.As.typed(rest, cn, w, vr), T.As.typed(rest, cn, w, K.app(Bool, vr, us)), us, tout, h0, h1 => typed.weaken(rest, cn, w, vr, us, tout, h1))
    case Con{C.As.set{+i}, +rest} Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.set{i}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.tee{_}, +rest} Con{+b, +vr} h0:
      typed.when_weaken(V.same(b, w), T.As.typed(rest, cn, w, Con{w, vr}), T.As.typed(rest, cn, w, Con{w, K.app(Bool, vr, us)}), us, tout, h0, h1 => typed.weaken(rest, cn, w, Con{w, vr}, us, tout, h1))
    case Con{C.As.tee{+i}, +rest} Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.tee{i}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.call{+f}, +rest} +vs0 h0:
      typed.call_weaken(V.Cn.sig(cn, f), vs0, us, rest, cn, w, tout, h0, +r => hr => typed.weaken(rest, cn, w, r, us, tout, hr))
    case Con{C.As.tail{_, +f}, Nil{}} +vs0 h0:
      typed.tail_weaken(V.Cn.sig(cn, f), w, vs0, us, tout, h0)
    case Con{C.As.tail{+y, +f}, Con{+rx, +rxs}} +vs0 h0:
      K.none.some(T.Out, {T.As.typed(Con{C.As.tail{y, f}, Con{rx, rxs}}, cn, w, K.app(Bool, vs0, us)) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.goto{+t}, Nil{}} Con{False{}, +vr} h0:
      typed.tail_weaken(V.Cn.type(cn, t), w, vr, us, tout, h0)
    case Con{C.As.goto{+t}, Nil{}} Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.goto{t}, Nil{}}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.goto{+t}, Nil{}} Con{True{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.goto{t}, Nil{}}, cn, w, Con{True{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.goto{+t}, Con{+rx, +rxs}} +vs0 h0: K.none.some(T.Out, {T.As.typed(Con{C.As.goto{t}, Con{rx, rxs}}, cn, w, K.app(Bool, vs0, us)) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.if{+a, +b}, +rest} Con{False{}, +vr} h0:
      typed.when_weaken(T.Ends.one(T.As.typed(a, cn, w, Nil{}), True{}),
        T.when(T.Ends.one(T.As.typed(b, cn, w, Nil{}), True{}), T.As.typed(rest, cn, w, Con{True{}, vr})),
        T.when(T.Ends.one(T.As.typed(b, cn, w, Nil{}), True{}), T.As.typed(rest, cn, w, Con{True{}, K.app(Bool, vr, us)})),
        us, tout, h0,
        h1 => typed.when_weaken(T.Ends.one(T.As.typed(b, cn, w, Nil{}), True{}),
          T.As.typed(rest, cn, w, Con{True{}, vr}), T.As.typed(rest, cn, w, Con{True{}, K.app(Bool, vr, us)}),
          us, tout, h1, h2 => typed.weaken(rest, cn, w, Con{True{}, vr}, us, tout, h2)))
    case Con{C.As.if{+a, +b}, +rest} Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.if{a, b}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.if{+a, +b}, +rest} Con{True{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.if{a, b}, rest}, cn, w, Con{True{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.when{+a}, +rest} Con{False{}, +vr} h0:
      typed.when_weaken(T.Ends.none(T.As.typed(a, cn, w, Nil{})),
        T.As.typed(rest, cn, w, vr), T.As.typed(rest, cn, w, K.app(Bool, vr, us)),
        us, tout, h0, h1 => typed.weaken(rest, cn, w, vr, us, tout, h1))
    case Con{C.As.when{+a}, +rest} Nil{} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.when{a}, rest}, cn, w, us) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)
    case Con{C.As.when{+a}, +rest} Con{True{}, +vr} h0: K.none.some(T.Out, {T.As.typed(Con{C.As.when{a}, rest}, cn, w, Con{True{}, K.app(Bool, vr, us)}) == Some{Out.app(tout, us)} : Maybe<&2, T.Out>}, tout, h0)

# ---------------------------------------------------------------------------
# 1.2. depth.peak_le_ps: Sl.Body.ps_ok -> Ob.Depth.peak < 2^31
# ---------------------------------------------------------------------------

def ps_inc.lt_inv(lt: Bool, +ps: U32, elt: {U32.is_lt(ps, 2147483648) == lt : Bool},
  h: {U32.is_lt(Ob.If.u32(lt, u => U32.inc(ps), u => ps), 2147483648) == True{} : Bool}) ->
  K.P2({U32.is_lt(ps, 2147483648) == True{} : Bool},
       {Ob.If.u32(lt, u => U32.inc(ps), u => ps) == U32.inc(ps) : U32}):
  match lt elt h:
    case True{} ht _: (ht, {==})
    case False{} hf h0:
      K.ff(K.P2({U32.is_lt(ps, 2147483648) == True{} : Bool}, {ps == U32.inc(ps) : U32}),
        Equal.trans(Bool, False{}, U32.is_lt(ps, 2147483648), True{}, Equal.sym(Bool, U32.is_lt(ps, 2147483648), False{}, hf), h0))

def ps_inc.mono.if(lt: Bool, +ps: U32, elt: {U32.is_lt(ps, 2147483648) == lt : Bool}) ->
  {U32.is_le(ps, Ob.If.u32(lt, u => U32.inc(ps), u => ps)) == True{} : Bool}:
  match lt elt:
    case True{} ht:
      Wd.u32.lt.to_le(ps, U32.inc(ps), Wd.u32.lt.inc(ps, Q.lt.trans(ps, 2147483648, 4294967295, ht, {==})))
    case False{} _: Op.u32.le.refl(ps)

def ps_inc.mono(+ps: U32) -> {U32.is_le(ps, Ob.Ps.inc(ps)) == True{} : Bool}:
  ps_inc.mono.if(U32.is_lt(ps, 2147483648), ps, {==})

def depth.op.ps(op: Em.Opcode, +d: U32, +p: U32, +ps: U32) ->
  {Ob.Depth.ps(Ob.Opcode.depth(op, d, p, ps)) == ps : U32}:
  match op:
    case Em.Opcode.unreachable{}: {==}
    case Em.Opcode.return{}: {==}
    case Em.Opcode.select{}: {==}
    case Em.Opcode.eqz{}: {==}
    case Em.Opcode.eqz32{}: {==}
    case Em.Opcode.wrap{}: {==}
    case Em.Opcode.extend{}: {==}
    case Em.Opcode.extend_s{}: {==}
    case Em.Opcode.add{}: {==}
    case Em.Opcode.sub{}: {==}
    case Em.Opcode.mul{}: {==}
    case Em.Opcode.div{}: {==}
    case Em.Opcode.rem{}: {==}
    case Em.Opcode.and{}: {==}
    case Em.Opcode.or{}: {==}
    case Em.Opcode.xor{}: {==}
    case Em.Opcode.shl{}: {==}
    case Em.Opcode.shr{}: {==}
    case Em.Opcode.eq{}: {==}
    case Em.Opcode.lt{}: {==}
    case Em.Opcode.ge{}: {==}
    case Em.Opcode.ge_s{}: {==}
    case Em.Opcode.add32{}: {==}
    case Em.Opcode.sub32{}: {==}
    case Em.Opcode.mul32{}: {==}
    case Em.Opcode.and32{}: {==}
    case Em.Opcode.or32{}: {==}
    case Em.Opcode.shl32{}: {==}
    case Em.Opcode.shr32{}: {==}

def depth.ps.mono(xs: List<&2, Em.Instr>, st: Ob.Depth) ->
  {U32.is_le(Ob.Depth.ps(st), Ob.Depth.ps(Ob.Code.depth(xs, st))) == True{} : Bool}:
  match xs st:
    case Nil{} Ob.Depth{_, _, +ps}: Op.u32.le.refl(ps)
    case Con{Em.Instr.op{+op}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Opcode.depth(op, d, p, ps)
      %depth.op.ps(op, d, p, ps) : {U32.is_le(_, Ob.Depth.ps(Ob.Code.depth(rest, s1))) == True{} : Bool}
      depth.ps.mono(rest, s1)
    case Con{Em.Instr.i64{_, _}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      Op.u32.le.trans(ps, Ob.Ps.inc(ps), Ob.Depth.ps(Ob.Code.depth(rest, s1)), ps_inc.mono(ps), depth.ps.mono(rest, s1))
    case Con{Em.Instr.mask{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      Op.u32.le.trans(ps, Ob.Ps.inc(ps), Ob.Depth.ps(Ob.Code.depth(rest, s1)), ps_inc.mono(ps), depth.ps.mono(rest, s1))
    case Con{Em.Instr.ctor{_, _, _}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      Op.u32.le.trans(ps, Ob.Ps.inc(ps), Ob.Depth.ps(Ob.Code.depth(rest, s1)), ps_inc.mono(ps), depth.ps.mono(rest, s1))
    case Con{Em.Instr.kind{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      Op.u32.le.trans(ps, Ob.Ps.inc(ps), Ob.Depth.ps(Ob.Code.depth(rest, s1)), ps_inc.mono(ps), depth.ps.mono(rest, s1))
    case Con{Em.Instr.lab{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      Op.u32.le.trans(ps, Ob.Ps.inc(ps), Ob.Depth.ps(Ob.Code.depth(rest, s1)), ps_inc.mono(ps), depth.ps.mono(rest, s1))
    case Con{Em.Instr.ref{_, _, _, _}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      Op.u32.le.trans(ps, Ob.Ps.inc(ps), Ob.Depth.ps(Ob.Code.depth(rest, s1)), ps_inc.mono(ps), depth.ps.mono(rest, s1))
    case Con{Em.Instr.i32{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      Op.u32.le.trans(ps, Ob.Ps.inc(ps), Ob.Depth.ps(Ob.Code.depth(rest, s1)), ps_inc.mono(ps), depth.ps.mono(rest, s1))
    case Con{Em.Instr.get{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      Op.u32.le.trans(ps, Ob.Ps.inc(ps), Ob.Depth.ps(Ob.Code.depth(rest, s1)), ps_inc.mono(ps), depth.ps.mono(rest, s1))
    case Con{Em.Instr.set{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1: Ob.Depth = Ob.Depth{U32.sub(d, 1), p, Ob.Ps.inc(ps)}
      Op.u32.le.trans(ps, Ob.Ps.inc(ps), Ob.Depth.ps(Ob.Code.depth(rest, s1)), ps_inc.mono(ps), depth.ps.mono(rest, s1))
    case Con{Em.Instr.tee{_}, +rest} Ob.Depth{+d, +p, +ps}: depth.ps.mono(rest, Ob.Depth{d, p, ps})
    case Con{Em.Instr.reg{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      Op.u32.le.trans(ps, Ob.Ps.inc(ps), Ob.Depth.ps(Ob.Code.depth(rest, s1)), ps_inc.mono(ps), depth.ps.mono(rest, s1))
    case Con{Em.Instr.reg_set{_}, +rest} Ob.Depth{+d, +p, +ps}: depth.ps.mono(rest, Ob.Depth{U32.sub(d, 1), p, ps})
    case Con{Em.Instr.load{_}, +rest} Ob.Depth{+d, +p, +ps}: depth.ps.mono(rest, Ob.Depth{d, p, ps})
    case Con{Em.Instr.store{_}, +rest} Ob.Depth{+d, +p, +ps}: depth.ps.mono(rest, Ob.Depth{U32.sub(d, 2), p, ps})
    case Con{Em.Instr.load8{}, +rest} Ob.Depth{+d, +p, +ps}: depth.ps.mono(rest, Ob.Depth{d, p, ps})
    case Con{Em.Instr.store8{}, +rest} Ob.Depth{+d, +p, +ps}: depth.ps.mono(rest, Ob.Depth{U32.sub(d, 2), p, ps})
    case Con{Em.Instr.grow{}, +rest} Ob.Depth{+d, +p, +ps}: depth.ps.mono(rest, Ob.Depth{d, p, ps})
    case Con{Em.Instr.flat_load{}, +rest} Ob.Depth{+d, +p, +ps}: depth.ps.mono(rest, Ob.Depth{d, p, ps})
    case Con{Em.Instr.flat_store{}, +rest} Ob.Depth{+d, +p, +ps}: depth.ps.mono(rest, Ob.Depth{U32.sub(d, 2), p, ps})
    case Con{Em.Instr.flat_grow{}, +rest} Ob.Depth{+d, +p, +ps}: depth.ps.mono(rest, Ob.Depth{d, p, ps})
    case Con{Em.Instr.call{_, +k}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(U32.sub(d, k)), p, Ob.Ps.inc(ps))
      Op.u32.le.trans(ps, Ob.Ps.inc(ps), Ob.Depth.ps(Ob.Code.depth(rest, s1)), ps_inc.mono(ps), depth.ps.mono(rest, s1))
    case Con{Em.Instr.jump{_, _}, +rest} Ob.Depth{_, +p, +ps}: depth.ps.mono(rest, Ob.Depth{0, p, ps})
    case Con{Em.Instr.goto{_}, +rest} Ob.Depth{_, +p, +ps}: depth.ps.mono(rest, Ob.Depth{0, p, ps})
    case Con{Em.Instr.if{+a, +b}, +rest} Ob.Depth{+d, +p, +ps}:
      +d0 = U32.sub(d, 1)
      +s1 = Ob.Code.depth(a, Ob.Depth{d0, p, ps})
      +s2 = Ob.Code.depth(b, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})
      +s3 = Ob.Depth.set(d, Ob.Depth.peak(s2), Ob.Depth.ps(s2))
      Op.u32.le.trans(ps, Ob.Depth.ps(s1), Ob.Depth.ps(Ob.Code.depth(rest, s3)),
        depth.ps.mono(a, Ob.Depth{d0, p, ps}),
        Op.u32.le.trans(Ob.Depth.ps(s1), Ob.Depth.ps(s2), Ob.Depth.ps(Ob.Code.depth(rest, s3)),
          depth.ps.mono(b, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}),
          depth.ps.mono(rest, s3)))
    case Con{Em.Instr.when{+a}, +rest} Ob.Depth{+d, +p, +ps}:
      +d0 = U32.sub(d, 1)
      +s1 = Ob.Code.depth(a, Ob.Depth{d0, p, ps})
      Op.u32.le.trans(ps, Ob.Depth.ps(s1), Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})),
        depth.ps.mono(a, Ob.Depth{d0, p, ps}),
        depth.ps.mono(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}))

def u32.max.le_both.if(lt: Bool, +a: U32, +b: U32, +c: U32,
  ha: {U32.is_le(a, c) == True{} : Bool}, hb: {U32.is_le(b, c) == True{} : Bool}) ->
  {U32.is_le(Bool.pick(U32, lt, b, a), c) == True{} : Bool}:
  match lt:
    case True{}: hb
    case False{}: ha

def u32.max.le_both(a: U32, b: U32, +c: U32,
  ha: {U32.is_le(a, c) == True{} : Bool}, hb: {U32.is_le(b, c) == True{} : Bool}) ->
  {U32.is_le(U32.max(a, b), c) == True{} : Bool}:
  match a b ha hb:
    case U32{+wa} U32{+wb} ha0 hb0:
      u32.max.le_both.if(U32.is_lt(U32{wa}, U32{wb}), U32{wa}, U32{wb}, c, ha0, hb0)

def u32.inc.mono(+a: U32, +b: U32, +hab: {U32.is_le(a, b) == True{} : Bool}, +hb: {U32.is_lt(b, 4294967295) == True{} : Bool}) ->
  {U32.is_le(U32.inc(a), U32.inc(b)) == True{} : Bool}:
  +ha_lt: {U32.is_lt(a, 4294967295) == True{} : Bool} = Op.u32.le_lt_lt(a, b, 4294967295, hab, hb)
  %Equal.sym(Bool, U32.is_le(U32.inc(a), U32.inc(b)), Nat.is_le(U32.to_nat(U32.inc(a)), U32.to_nat(U32.inc(b))), Wd.u32.le.to_nat_eq(U32.inc(a), U32.inc(b))) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), In.u32.inc.to_nat(a, ha_lt)) : {Nat.is_le(_, U32.to_nat(U32.inc(b))) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.inc(b)), 1n+U32.to_nat(b), In.u32.inc.to_nat(b, hb)) : {Nat.is_le(1n+U32.to_nat(a), _) == True{} : Bool}
  (%Wd.u32.le.to_nat_eq(a, b) : {_ == True{} : Bool}; hab)

def u32.zero_le(+x: U32) -> {U32.is_le(0, x) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_le(0, x), Nat.is_le(0n, U32.to_nat(x)), Wd.u32.le.to_nat_eq(0, x)) : {_ == True{} : Bool}
  K.le.of_zero(U32.to_nat(x))

def pops.len(p: Nat, +v: Bool, vs: List<&2, Bool>, +rest: List<&2, Bool>,
  h: {V.Pops(p, v, vs) == Some{rest} : Maybe<&2, List<&2, Bool>>}) ->
  {List.length(&2, Bool, vs) == Nat.add(p, List.length(&2, Bool, rest)) : Nat}:
  match p vs h:
    case 0n +vs0 h0:
      Equal.cong(List<&2, Bool>, Nat, z => List.length(&2, Bool, z), vs0, rest, K.some.inj(List<&2, Bool>, vs0, rest, h0))
    case 1n++q Nil{} h0:
      K.none.some(List<&2, Bool>, {0n == 1n+Nat.add(q, List.length(&2, Bool, rest)) : Nat}, rest, h0)
    case 1n+q Con{+b, +vr} h0:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bool, vr), Nat.add(q, List.length(&2, Bool, rest)),
        pops.len(q, v, vr, rest, pops.if.r(V.same(b, v), V.Pops(q, v, vr), rest, h0)))

def ends_one.some(-R: Type, r: Maybe<&2, T.Out>, +w: Bool, h: {T.Ends.one(r, w) == True{} : Bool},
  k: @+t: T.Out -> {r == Some{t} : Maybe<&2, T.Out>} -> R) -> R:
  match r h:
    case None{} h0: K.ff(R, h0)
    case Some{+t} _: k(t, {==})

def ends_none.some(-R: Type, r: Maybe<&2, T.Out>, h: {T.Ends.none(r) == True{} : Bool},
  k: @+t: T.Out -> {r == Some{t} : Maybe<&2, T.Out>} -> R) -> R:
  match r h:
    case None{} h0: K.ff(R, h0)
    case Some{+t} _: k(t, {==})

def low.code.non_nil(x: Em.Instr, +xs: List<&2, Em.Instr>, +n: Nu.Nums, -G: Type,
  f: @+c: C.As -> @+cs: List<&2, C.As> -> {Lo.Low.code(Con{x, xs}, n) == Con{c, cs} : List<&2, C.As>} -> G) -> G:
  match x:
    case Em.Instr.op{+o}: f(C.As.op{Lo.Low.op(o)}, Lo.Low.code(xs, n), {==})
    case Em.Instr.i64{+hi, +lo}: f(C.As.i64{hi, lo}, Lo.Low.code(xs, n), {==})
    case Em.Instr.mask{+m}: f(C.As.mask{Lo.Low.mask(m)}, Lo.Low.code(xs, n), {==})
    case Em.Instr.ctor{+k, +fl, +lo}: f(C.As.ten{Em.Hi(Nu.Lab(n, k), fl), lo}, Lo.Low.code(xs, n), {==})
    case Em.Instr.kind{+k}: f(C.As.four{Nu.Lab(n, k)}, Lo.Low.code(xs, n), {==})
    case Em.Instr.lab{+k}: f(C.As.low{Em.Hi(Em.Kind.lab(), Em.Flag.data()), Fx.Cut(Nu.Lab(n, k))}, Lo.Low.code(xs, n), {==})
    case Em.Instr.ref{+hi, +s, +k, +u}: f(C.As.low{hi, Fx.Cut(Nu.Fun(n, s, k, u))}, Lo.Low.code(xs, n), {==})
    case Em.Instr.i32{+v}: f(C.As.i32{v}, Lo.Low.code(xs, n), {==})
    case Em.Instr.get{+i}: f(C.As.get{i}, Lo.Low.code(xs, n), {==})
    case Em.Instr.set{+i}: f(C.As.set{i}, Lo.Low.code(xs, n), {==})
    case Em.Instr.tee{+i}: f(C.As.tee{i}, Lo.Low.code(xs, n), {==})
    case Em.Instr.reg{+i}: f(C.As.reg{i}, Lo.Low.code(xs, n), {==})
    case Em.Instr.reg_set{+i}: f(C.As.reg_set{i}, Lo.Low.code(xs, n), {==})
    case Em.Instr.load{+o}: f(C.As.load{o}, Lo.Low.code(xs, n), {==})
    case Em.Instr.store{+o}: f(C.As.store{o}, Lo.Low.code(xs, n), {==})
    case Em.Instr.load8{}: f(C.As.load8{}, Lo.Low.code(xs, n), {==})
    case Em.Instr.store8{}: f(C.As.store8{}, Lo.Low.code(xs, n), {==})
    case Em.Instr.grow{}: f(C.As.grow{}, Lo.Low.code(xs, n), {==})
    case Em.Instr.call{+u, _}: f(C.As.call{u}, Lo.Low.code(xs, n), {==})
    case Em.Instr.jump{+j, _}: f(Lo.Low.jump(j, n), Lo.Low.code(xs, n), {==})
    case Em.Instr.goto{+t}: f(C.As.goto{t}, Lo.Low.code(xs, n), {==})
    case Em.Instr.if{+a, +b}: f(C.As.if{Lo.Low.code(a, n), Lo.Low.code(b, n)}, Lo.Low.code(xs, n), {==})
    case Em.Instr.when{+a}: f(C.As.when{Lo.Low.code(a, n)}, Lo.Low.code(xs, n), {==})
    case Em.Instr.flat_grow{}: f(C.As.far_grow{}, Lo.Low.code(xs, n), {==})
    case Em.Instr.flat_store{}: f(C.As.far_store{}, Lo.Low.code(xs, n), {==})
    case Em.Instr.flat_load{}: f(C.As.far_load{}, Lo.Low.code(xs, n), {==})

def depth.push_step(+d: U32, +p: U32, +ps: U32, +rest: List<&2, Em.Instr>, +vs: List<&2, Bool>, +b: Bool,
  +hd_len: {U32.to_nat(d) == List.length(&2, Bool, vs) : Nat},
  +hd_ps: {U32.is_le(d, ps) == True{} : Bool},
  +hp_ps: {U32.is_le(p, ps) == True{} : Bool},
  +hps_lt: {U32.is_lt(Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps)))), 2147483648) == True{} : Bool},
  rec: {U32.to_nat(U32.inc(d)) == List.length(&2, Bool, Con{b, vs}) : Nat} ->
       {U32.is_le(U32.inc(d), Ob.Ps.inc(ps)) == True{} : Bool} ->
       {U32.is_le(U32.max(U32.inc(d), p), Ob.Ps.inc(ps)) == True{} : Bool} ->
       {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps)))), Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))) == True{} : Bool}) ->
  {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps)))), Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))) == True{} : Bool}:
  +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
  +hps1_lt: {U32.is_lt(Ob.Ps.inc(ps), 2147483648) == True{} : Bool} = Op.u32.le_lt_lt(Ob.Ps.inc(ps), Ob.Depth.ps(Ob.Code.depth(rest, s1)), 2147483648, depth.ps.mono(rest, s1), hps_lt)
  +hinv = ps_inc.lt_inv(U32.is_lt(ps, 2147483648), ps, {==}, hps1_lt)
  +hps_lt0: {U32.is_lt(ps, 2147483648) == True{} : Bool} = K.p2.fst({U32.is_lt(ps, 2147483648) == True{} : Bool}, {Ob.Ps.inc(ps) == U32.inc(ps) : U32}, hinv)
  +eps_eq: {Ob.Ps.inc(ps) == U32.inc(ps) : U32} = K.p2.snd({U32.is_lt(ps, 2147483648) == True{} : Bool}, {Ob.Ps.inc(ps) == U32.inc(ps) : U32}, hinv)
  +hps_nc: {U32.is_lt(ps, 4294967295) == True{} : Bool} = Q.lt.trans(ps, 2147483648, 4294967295, hps_lt0, {==})
  +hd_nc: {U32.is_lt(d, 4294967295) == True{} : Bool} = Op.u32.le_lt_lt(d, ps, 4294967295, hd_ps, hps_nc)
  +hd1_len: {U32.to_nat(U32.inc(d)) == 1n+List.length(&2, Bool, vs) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.inc(d)), 1n+U32.to_nat(d), 1n+List.length(&2, Bool, vs), In.u32.inc.to_nat(d, hd_nc),
      Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(d), List.length(&2, Bool, vs), hd_len))
  +hd1_ps1: {U32.is_le(U32.inc(d), Ob.Ps.inc(ps)) == True{} : Bool} =
    (%Equal.sym(U32, Ob.Ps.inc(ps), U32.inc(ps), eps_eq) : {U32.is_le(U32.inc(d), _) == True{} : Bool}; u32.inc.mono(d, ps, hd_ps, hps_nc))
  +hp_ps1: {U32.is_le(p, Ob.Ps.inc(ps)) == True{} : Bool} = Op.u32.le.trans(p, ps, Ob.Ps.inc(ps), hp_ps, ps_inc.mono(ps))
  rec(hd1_len, hd1_ps1, u32.max.le_both(U32.inc(d), p, Ob.Ps.inc(ps), hd1_ps1, hp_ps1))

def Depth.cur(st: Ob.Depth) -> U32:
  match st:
    case Ob.Depth{d, _, _}: d

def OpOut(op: Em.Opcode, +tout: T.Out) -> T.Out:
  match op:
    case Em.Opcode.unreachable{}: T.Out.live{Nil{}}
    case Em.Opcode.return{}: T.Out.live{Nil{}}
    case _: tout

def OpLeRes(+d1: U32, +ps: U32, +rest: List<&2, Em.Instr>, +n: Nu.Nums, +cn: V.Cn, +tw: Bool, +tout: T.Out) -> Data:
  Sigma<&2, &2, List<&2, Bool>, vs2 =>
    K.P2({U32.to_nat(d1) == List.length(&2, Bool, vs2) : Nat},
    K.P2({U32.is_le(d1, ps) == True{} : Bool},
         {T.As.typed(Lo.Low.code(rest, n), cn, tw, vs2) == Some{tout} : Maybe<&2, T.Out>}))>

def depth.op_le_ps(op: Em.Opcode, +rest: List<&2, Em.Instr>, +d: U32, +p: U32, +ps: U32, +n: Nu.Nums, +cn: V.Cn, +tw: Bool,
  vs: List<&2, Bool>, +tout: T.Out,
  +hd_len: {U32.to_nat(d) == List.length(&2, Bool, vs) : Nat},
  +hd_ps: {U32.is_le(d, ps) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(Con{Em.Instr.op{op}, rest}, n), cn, tw, vs) == Some{tout} : Maybe<&2, T.Out>}) ->
  OpLeRes(Depth.cur(Ob.Opcode.depth(op, d, p, ps)), ps, rest, n, cn, tw, OpOut(op, tout)):
  match op rest vs hd_len htyp:
    case Em.Opcode.unreachable{} Nil{} _ _ _: (Nil{}, ({==}, (u32.zero_le(ps), {==})))
    case Em.Opcode.unreachable{} Con{+rx, +rxs} +vs0 _ ht:
      low.code.non_nil(rx, rxs, n, OpLeRes(0, ps, Con{rx, rxs}, n, cn, tw, T.Out.live{Nil{}}),
        +c => +cs => eq => K.none.some(T.Out, OpLeRes(0, ps, Con{rx, rxs}, n, cn, tw, T.Out.live{Nil{}}), tout,
          (%eq : {T.As.typed(Con{C.As.op{C.Op.unreachable{}}, _}, cn, tw, vs0) == Some{tout} : Maybe<&2, T.Out>}; ht)))
    case Em.Opcode.return{} Nil{} Con{+b, _} _ ht: (Nil{}, ({==}, (u32.zero_le(ps), {==})))
    case Em.Opcode.return{} Nil{} Nil{} _ ht: K.none.some(T.Out, OpLeRes(0, ps, Nil{}, n, cn, tw, T.Out.live{Nil{}}), tout, ht)
    case Em.Opcode.return{} Con{+rx, +rxs} +vs0 _ ht:
      low.code.non_nil(rx, rxs, n, OpLeRes(0, ps, Con{rx, rxs}, n, cn, tw, T.Out.live{Nil{}}),
        +c => +cs => eq => K.none.some(T.Out, OpLeRes(0, ps, Con{rx, rxs}, n, cn, tw, T.Out.live{Nil{}}), tout,
          (%eq : {T.As.typed(Con{C.As.op{C.Op.return{}}, _}, cn, tw, vs0) == Some{tout} : Maybe<&2, T.Out>}; ht)))
    case Em.Opcode.select{} _ Con{False{}, Con{True{}, Con{True{}, +vr}}} hl ht:
      (Con{True{}, vr}, (Xs.u32.sub2.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 2), d, ps, Xs.u32.sub2.le(d, 1n+List.length(&2, Bool, vr), hl), hd_ps), ht)))
    case Em.Opcode.select{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 2), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.select{} _ Con{True{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 2), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.select{} _ Con{False{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 2), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.select{} _ Con{False{}, Con{False{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 2), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.select{} _ Con{False{}, Con{True{}, Nil{}}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 2), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.select{} _ Con{False{}, Con{True{}, Con{False{}, _}}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 2), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.eqz{} _ Con{True{}, +vr} hl ht: (Con{False{}, vr}, (hl, (hd_ps, ht)))
    case Em.Opcode.eqz{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(d, ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.eqz{} _ Con{False{}, _} _ ht: K.none.some(T.Out, OpLeRes(d, ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.eqz32{} _ Con{False{}, +vr} hl ht: (Con{False{}, vr}, (hl, (hd_ps, ht)))
    case Em.Opcode.eqz32{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(d, ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.eqz32{} _ Con{True{}, _} _ ht: K.none.some(T.Out, OpLeRes(d, ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.wrap{} _ Con{True{}, +vr} hl ht: (Con{False{}, vr}, (hl, (hd_ps, ht)))
    case Em.Opcode.wrap{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(d, ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.wrap{} _ Con{False{}, _} _ ht: K.none.some(T.Out, OpLeRes(d, ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.extend{} _ Con{False{}, +vr} hl ht: (Con{True{}, vr}, (hl, (hd_ps, ht)))
    case Em.Opcode.extend{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(d, ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.extend{} _ Con{True{}, _} _ ht: K.none.some(T.Out, OpLeRes(d, ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.extend_s{} _ Con{False{}, +vr} hl ht: (Con{True{}, vr}, (hl, (hd_ps, ht)))
    case Em.Opcode.extend_s{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(d, ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.extend_s{} _ Con{True{}, _} _ ht: K.none.some(T.Out, OpLeRes(d, ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.add{} _ Con{True{}, Con{True{}, +vr}} hl ht: (Con{True{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.add{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.add{} _ Con{False{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.add{} _ Con{True{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.add{} _ Con{True{}, Con{False{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.sub{} _ Con{True{}, Con{True{}, +vr}} hl ht: (Con{True{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.sub{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.sub{} _ Con{False{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.sub{} _ Con{True{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.sub{} _ Con{True{}, Con{False{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.mul{} _ Con{True{}, Con{True{}, +vr}} hl ht: (Con{True{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.mul{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.mul{} _ Con{False{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.mul{} _ Con{True{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.mul{} _ Con{True{}, Con{False{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.div{} _ Con{True{}, Con{True{}, +vr}} hl ht: (Con{True{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.div{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.div{} _ Con{False{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.div{} _ Con{True{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.div{} _ Con{True{}, Con{False{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.rem{} _ Con{True{}, Con{True{}, +vr}} hl ht: (Con{True{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.rem{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.rem{} _ Con{False{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.rem{} _ Con{True{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.rem{} _ Con{True{}, Con{False{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.and{} _ Con{True{}, Con{True{}, +vr}} hl ht: (Con{True{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.and{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.and{} _ Con{False{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.and{} _ Con{True{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.and{} _ Con{True{}, Con{False{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.or{} _ Con{True{}, Con{True{}, +vr}} hl ht: (Con{True{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.or{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.or{} _ Con{False{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.or{} _ Con{True{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.or{} _ Con{True{}, Con{False{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.xor{} _ Con{True{}, Con{True{}, +vr}} hl ht: (Con{True{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.xor{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.xor{} _ Con{False{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.xor{} _ Con{True{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.xor{} _ Con{True{}, Con{False{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.shl{} _ Con{True{}, Con{True{}, +vr}} hl ht: (Con{True{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.shl{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.shl{} _ Con{False{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.shl{} _ Con{True{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.shl{} _ Con{True{}, Con{False{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.shr{} _ Con{True{}, Con{True{}, +vr}} hl ht: (Con{True{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.shr{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.shr{} _ Con{False{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.shr{} _ Con{True{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.shr{} _ Con{True{}, Con{False{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.eq{} _ Con{True{}, Con{True{}, +vr}} hl ht: (Con{False{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.eq{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.eq{} _ Con{False{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.eq{} _ Con{True{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.eq{} _ Con{True{}, Con{False{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.lt{} _ Con{True{}, Con{True{}, +vr}} hl ht: (Con{False{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.lt{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.lt{} _ Con{False{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.lt{} _ Con{True{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.lt{} _ Con{True{}, Con{False{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.ge{} _ Con{True{}, Con{True{}, +vr}} hl ht: (Con{False{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.ge{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.ge{} _ Con{False{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.ge{} _ Con{True{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.ge{} _ Con{True{}, Con{False{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.ge_s{} _ Con{True{}, Con{True{}, +vr}} hl ht: (Con{False{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.ge_s{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.ge_s{} _ Con{False{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.ge_s{} _ Con{True{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.ge_s{} _ Con{True{}, Con{False{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.add32{} _ Con{False{}, Con{False{}, +vr}} hl ht: (Con{False{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.add32{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.add32{} _ Con{True{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.add32{} _ Con{False{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.add32{} _ Con{False{}, Con{True{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.sub32{} _ Con{False{}, Con{False{}, +vr}} hl ht: (Con{False{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.sub32{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.sub32{} _ Con{True{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.sub32{} _ Con{False{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.sub32{} _ Con{False{}, Con{True{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.mul32{} _ Con{False{}, Con{False{}, +vr}} hl ht: (Con{False{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.mul32{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.mul32{} _ Con{True{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.mul32{} _ Con{False{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.mul32{} _ Con{False{}, Con{True{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.and32{} _ Con{False{}, Con{False{}, +vr}} hl ht: (Con{False{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.and32{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.and32{} _ Con{True{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.and32{} _ Con{False{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.and32{} _ Con{False{}, Con{True{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.or32{} _ Con{False{}, Con{False{}, +vr}} hl ht: (Con{False{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.or32{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.or32{} _ Con{True{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.or32{} _ Con{False{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.or32{} _ Con{False{}, Con{True{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.shl32{} _ Con{False{}, Con{False{}, +vr}} hl ht: (Con{False{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.shl32{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.shl32{} _ Con{True{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.shl32{} _ Con{False{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.shl32{} _ Con{False{}, Con{True{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.shr32{} _ Con{False{}, Con{False{}, +vr}} hl ht: (Con{False{}, vr}, (Xs.u32.sub1.to_nat(d, 1n+List.length(&2, Bool, vr), hl), (Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, 1n+List.length(&2, Bool, vr), hl)), hd_ps), ht)))
    case Em.Opcode.shr32{} _ Nil{} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.shr32{} _ Con{True{}, _} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.shr32{} _ Con{False{}, Nil{}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)
    case Em.Opcode.shr32{} _ Con{False{}, Con{True{}, _}} _ ht: K.none.some(T.Out, OpLeRes(U32.sub(d, 1), ps, rest, n, cn, tw, tout), tout, ht)

def depth.eta(s: Ob.Depth) -> {s == Ob.Depth{Depth.cur(s), Ob.Depth.peak(s), Ob.Depth.ps(s)} : Ob.Depth}:
  match s:
    case Ob.Depth{_, _, _}: {==}

def CallPopRes(+d1: U32, +ps: U32, +rest: List<&2, Em.Instr>, +n: Nu.Nums, +cn: V.Cn, +tw: Bool, +tout: T.Out) -> Data:
  Sigma<&2, &2, List<&2, Bool>, vr =>
  Sigma<&2, &2, Bool, v0 =>
    K.P2({U32.to_nat(d1) == List.length(&2, Bool, vr) : Nat},
    K.P2({U32.is_le(d1, ps) == True{} : Bool},
         {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{v0, vr}) == Some{tout} : Maybe<&2, T.Out>}))>>

def depth.call_pop.go(ms: Maybe<&2, List<&2, Bool>>, +p: Nat, +v: Bool, +k: U32, +rest: List<&2, Em.Instr>, +d: U32, +ps: U32, +n: Nu.Nums, +cn: V.Cn, +tw: Bool,
  +vs: List<&2, Bool>, +tout: T.Out,
  +hd_len: {U32.to_nat(d) == List.length(&2, Bool, vs) : Nat},
  +hd_ps: {U32.is_le(d, ps) == True{} : Bool},
  +epk: {p == U32.to_nat(k) : Nat},
  +ems: {V.Pops(p, v, vs) == ms : Maybe<&2, List<&2, Bool>>},
  +ht0: {T.Call.after(ms, v, r => T.As.typed(Lo.Low.code(rest, n), cn, tw, r)) == Some{tout} : Maybe<&2, T.Out>}) ->
  CallPopRes(U32.sub(d, k), ps, rest, n, cn, tw, tout):
  match ms ems ht0:
    case None{} _ h0: K.none.some(T.Out, CallPopRes(U32.sub(d, k), ps, rest, n, cn, tw, tout), tout, h0)
    case Some{+vr} em0 h0:
      +elen: {U32.to_nat(d) == Nat.add(U32.to_nat(k), List.length(&2, Bool, vr)) : Nat} =
        Equal.trans(Nat, U32.to_nat(d), List.length(&2, Bool, vs), Nat.add(U32.to_nat(k), List.length(&2, Bool, vr)), hd_len,
          Equal.trans(Nat, List.length(&2, Bool, vs), Nat.add(p, List.length(&2, Bool, vr)), Nat.add(U32.to_nat(k), List.length(&2, Bool, vr)),
            pops.len(p, v, vs, vr, em0), Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, Bool, vr)), p, U32.to_nat(k), epk)))
      +hk_le_d_n: {Nat.is_le(U32.to_nat(k), U32.to_nat(d)) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(d), Nat.add(U32.to_nat(k), List.length(&2, Bool, vr)), elen) : {Nat.is_le(U32.to_nat(k), _) == True{} : Bool}; K.le.add(U32.to_nat(k), List.length(&2, Bool, vr)))
      +hk_le_d: {U32.is_le(k, d) == True{} : Bool} = (%Equal.sym(Bool, U32.is_le(k, d), Nat.is_le(U32.to_nat(k), U32.to_nat(d)), Wd.u32.le.to_nat_eq(k, d)) : {_ == True{} : Bool}; hk_le_d_n)
      +esub: {U32.to_nat(U32.sub(d, k)) == List.length(&2, Bool, vr) : Nat} =
        Equal.trans(Nat, U32.to_nat(U32.sub(d, k)), Nat.sub(U32.to_nat(d), U32.to_nat(k)), List.length(&2, Bool, vr),
          Op.u32.sub.to_nat(d, k, hk_le_d_n),
          Equal.trans(Nat, Nat.sub(U32.to_nat(d), U32.to_nat(k)), Nat.sub(Nat.add(U32.to_nat(k), List.length(&2, Bool, vr)), U32.to_nat(k)), List.length(&2, Bool, vr),
            Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(k)), U32.to_nat(d), Nat.add(U32.to_nat(k), List.length(&2, Bool, vr)), elen),
            K.sub.add(U32.to_nat(k), List.length(&2, Bool, vr))))
      (vr, (v, (esub, (Op.u32.le.trans(U32.sub(d, k), d, ps, Xs.u32.sub.le_self(d, k, hk_le_d), hd_ps), h0))))

def depth.call_pop(mt: Maybe<&2, It.Ty>, +k: U32, +rest: List<&2, Em.Instr>, +d: U32, +ps: U32, +n: Nu.Nums, +cn: V.Cn, +tw: Bool,
  +vs: List<&2, Bool>, +tout: T.Out,
  +hd_len: {U32.to_nat(d) == List.length(&2, Bool, vs) : Nat},
  +hd_ps: {U32.is_le(d, ps) == True{} : Bool},
  +har: {Wd.Ty.arity_eq(mt, k) == True{} : Bool},
  +htyp: {T.Call.typed(mt, vs, r => T.As.typed(Lo.Low.code(rest, n), cn, tw, r)) == Some{tout} : Maybe<&2, T.Out>}) ->
  CallPopRes(U32.sub(d, k), ps, rest, n, cn, tw, tout):
  match mt har htyp:
    case None{} hf _: K.ff(CallPopRes(U32.sub(d, k), ps, rest, n, cn, tw, tout), hf)
    case Some{It.Ty{+p, +v}} hp_eq ht0:
      depth.call_pop.go(V.Pops(p, v, vs), p, v, k, rest, d, ps, n, cn, tw, vs, tout, hd_len, hd_ps, K.eq.nat(p, U32.to_nat(k), hp_eq), {==}, ht0)

def depth.op_le_ps.use(-R: Type, +d1: U32, +ps: U32, +rest: List<&2, Em.Instr>, +n: Nu.Nums, +cn: V.Cn, +tw: Bool, +tout: T.Out,
  p: OpLeRes(d1, ps, rest, n, cn, tw, tout),
  k: @+vs2: List<&2, Bool> -> {U32.to_nat(d1) == List.length(&2, Bool, vs2) : Nat} -> {U32.is_le(d1, ps) == True{} : Bool} -> {T.As.typed(Lo.Low.code(rest, n), cn, tw, vs2) == Some{tout} : Maybe<&2, T.Out>} -> R) -> R:
  (+vs2, +q) = p
  +q2 = K.p2.snd({U32.to_nat(d1) == List.length(&2, Bool, vs2) : Nat}, K.P2({U32.is_le(d1, ps) == True{} : Bool}, {T.As.typed(Lo.Low.code(rest, n), cn, tw, vs2) == Some{tout} : Maybe<&2, T.Out>}), q)
  k(vs2,
    K.p2.fst({U32.to_nat(d1) == List.length(&2, Bool, vs2) : Nat}, K.P2({U32.is_le(d1, ps) == True{} : Bool}, {T.As.typed(Lo.Low.code(rest, n), cn, tw, vs2) == Some{tout} : Maybe<&2, T.Out>}), q),
    K.p2.fst({U32.is_le(d1, ps) == True{} : Bool}, {T.As.typed(Lo.Low.code(rest, n), cn, tw, vs2) == Some{tout} : Maybe<&2, T.Out>}, q2),
    K.p2.snd({U32.is_le(d1, ps) == True{} : Bool}, {T.As.typed(Lo.Low.code(rest, n), cn, tw, vs2) == Some{tout} : Maybe<&2, T.Out>}, q2))

def depth.call_pop.use.go(-R: Type, +d1: U32, +ps: U32, +rest: List<&2, Em.Instr>, +n: Nu.Nums, +cn: V.Cn, +tw: Bool, +tout: T.Out, +vr: List<&2, Bool>,
  p2: Sigma<&2, &2, Bool, v => K.P2({U32.to_nat(d1) == List.length(&2, Bool, vr) : Nat}, K.P2({U32.is_le(d1, ps) == True{} : Bool}, {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{v, vr}) == Some{tout} : Maybe<&2, T.Out>}))>,
  k: @+v: Bool -> {U32.to_nat(d1) == List.length(&2, Bool, vr) : Nat} -> {U32.is_le(d1, ps) == True{} : Bool} -> {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{v, vr}) == Some{tout} : Maybe<&2, T.Out>} -> R) -> R:
  (+v, +q) = p2
  +q2 = K.p2.snd({U32.to_nat(d1) == List.length(&2, Bool, vr) : Nat}, K.P2({U32.is_le(d1, ps) == True{} : Bool}, {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{v, vr}) == Some{tout} : Maybe<&2, T.Out>}), q)
  k(v,
    K.p2.fst({U32.to_nat(d1) == List.length(&2, Bool, vr) : Nat}, K.P2({U32.is_le(d1, ps) == True{} : Bool}, {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{v, vr}) == Some{tout} : Maybe<&2, T.Out>}), q),
    K.p2.fst({U32.is_le(d1, ps) == True{} : Bool}, {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{v, vr}) == Some{tout} : Maybe<&2, T.Out>}, q2),
    K.p2.snd({U32.is_le(d1, ps) == True{} : Bool}, {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{v, vr}) == Some{tout} : Maybe<&2, T.Out>}, q2))

def depth.call_pop.use(-R: Type, +d1: U32, +ps: U32, +rest: List<&2, Em.Instr>, +n: Nu.Nums, +cn: V.Cn, +tw: Bool, +tout: T.Out,
  p: CallPopRes(d1, ps, rest, n, cn, tw, tout),
  k: @+vr: List<&2, Bool> -> @+v: Bool -> {U32.to_nat(d1) == List.length(&2, Bool, vr) : Nat} -> {U32.is_le(d1, ps) == True{} : Bool} -> {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{v, vr}) == Some{tout} : Maybe<&2, T.Out>} -> R) -> R:
  (+vr, p2) = p
  depth.call_pop.use.go(R, d1, ps, rest, n, cn, tw, tout, vr, p2, +v => hl => hp => ht => k(vr, v, hl, hp, ht))

def depth.peak_le_ps(xs: List<&2, Em.Instr>, +d: U32, +p: U32, +ps: U32, +n: Nu.Nums, +cn: V.Cn, +tw: Bool,
  vs: List<&2, Bool>, +tout: T.Out,
  +hd_len: {U32.to_nat(d) == List.length(&2, Bool, vs) : Nat},
  +hd_ps: {U32.is_le(d, ps) == True{} : Bool},
  +hp_ps: {U32.is_le(p, ps) == True{} : Bool},
  +hps_lt: {U32.is_lt(Ob.Depth.ps(Ob.Code.depth(xs, Ob.Depth{d, p, ps})), 2147483648) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(xs, n), cn, tw, vs) == Some{tout} : Maybe<&2, T.Out>},
  +hca: {Wd.CallArityOk(xs, n, cn) == True{} : Bool}) ->
  {U32.is_le(Ob.Depth.peak(Ob.Code.depth(xs, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(xs, Ob.Depth{d, p, ps}))) == True{} : Bool}:
  match xs vs hd_len hps_lt htyp hca:
    case Nil{} _ _ _ _ _: hp_ps
    case Con{Em.Instr.op{+op}, +rest} +vs0 hl hlt ht hca0:
      +s1 = Ob.Opcode.depth(op, d, p, ps)
      +es1: {s1 == Ob.Depth{Depth.cur(s1), p, ps} : Ob.Depth} =
        Equal.trans(Ob.Depth, s1, Ob.Depth{Depth.cur(s1), Ob.Depth.peak(s1), Ob.Depth.ps(s1)}, Ob.Depth{Depth.cur(s1), p, ps},
          depth.eta(s1),
          (%Equal.sym(U32, Ob.Depth.peak(s1), p, Wd.depth.op.peak(op, d, p, ps)) : {Ob.Depth{Depth.cur(s1), _, Ob.Depth.ps(s1)} == Ob.Depth{Depth.cur(s1), p, ps} : Ob.Depth};
           %Equal.sym(U32, Ob.Depth.ps(s1), ps, depth.op.ps(op, d, p, ps)) : {Ob.Depth{Depth.cur(s1), p, _} == Ob.Depth{Depth.cur(s1), p, ps} : Ob.Depth}; {==}))
      %Equal.sym(Ob.Depth, s1, Ob.Depth{Depth.cur(s1), p, ps}, es1) :
        {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, _)), Ob.Depth.ps(Ob.Code.depth(rest, _))) == True{} : Bool}
      depth.op_le_ps.use(
        {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{Depth.cur(s1), p, ps})), Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth{Depth.cur(s1), p, ps}))) == True{} : Bool},
        Depth.cur(s1), ps, rest, n, cn, tw, OpOut(op, tout),
        depth.op_le_ps(op, rest, d, p, ps, n, cn, tw, vs0, tout, hl, hd_ps, ht),
        +vs2 => hd2_len => hd2_ps => ht2 =>
          depth.peak_le_ps(rest, Depth.cur(s1), p, ps, n, cn, tw, vs2, OpOut(op, tout), hd2_len, hd2_ps, hp_ps,
            (%es1 : {U32.is_lt(Ob.Depth.ps(Ob.Code.depth(rest, _)), 2147483648) == True{} : Bool}; hlt), ht2, hca0))
    case Con{Em.Instr.i64{_, _}, +rest} +vs0 hl hlt ht hca0:
      depth.push_step(d, p, ps, rest, vs0, True{}, hl, hd_ps, hp_ps, hlt,
        hl1 => hd1 => hp1 => depth.peak_le_ps(rest, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), n, cn, tw, Con{True{}, vs0}, tout, hl1, hd1, hp1, hlt, ht, hca0))
    case Con{Em.Instr.mask{_}, +rest} +vs0 hl hlt ht hca0:
      depth.push_step(d, p, ps, rest, vs0, True{}, hl, hd_ps, hp_ps, hlt,
        hl1 => hd1 => hp1 => depth.peak_le_ps(rest, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), n, cn, tw, Con{True{}, vs0}, tout, hl1, hd1, hp1, hlt, ht, hca0))
    case Con{Em.Instr.ctor{_, _, _}, +rest} +vs0 hl hlt ht hca0:
      depth.push_step(d, p, ps, rest, vs0, True{}, hl, hd_ps, hp_ps, hlt,
        hl1 => hd1 => hp1 => depth.peak_le_ps(rest, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), n, cn, tw, Con{True{}, vs0}, tout, hl1, hd1, hp1, hlt, ht, hca0))
    case Con{Em.Instr.kind{_}, +rest} +vs0 hl hlt ht hca0:
      depth.push_step(d, p, ps, rest, vs0, True{}, hl, hd_ps, hp_ps, hlt,
        hl1 => hd1 => hp1 => depth.peak_le_ps(rest, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), n, cn, tw, Con{True{}, vs0}, tout, hl1, hd1, hp1, hlt, ht, hca0))
    case Con{Em.Instr.lab{+k}, +rest} +vs0 hl hlt ht hca0:
      depth.push_step(d, p, ps, rest, vs0, True{}, hl, hd_ps, hp_ps, hlt,
        hl1 => hd1 => hp1 => depth.peak_le_ps(rest, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), n, cn, tw, Con{True{}, vs0}, tout, hl1, hd1, hp1, hlt, ht,
          Xs.bool.and_snd(Fx.is_cut(Nu.Lab(n, k)), Wd.CallArityOk(rest, n, cn), hca0)))
    case Con{Em.Instr.ref{_, +s0, +k, +u}, +rest} +vs0 hl hlt ht hca0:
      depth.push_step(d, p, ps, rest, vs0, True{}, hl, hd_ps, hp_ps, hlt,
        hl1 => hd1 => hp1 => depth.peak_le_ps(rest, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), n, cn, tw, Con{True{}, vs0}, tout, hl1, hd1, hp1, hlt, ht,
          Xs.bool.and_snd(Fx.is_cut(Nu.Fun(n, s0, k, u)), Wd.CallArityOk(rest, n, cn), hca0)))
    case Con{Em.Instr.i32{_}, +rest} +vs0 hl hlt ht hca0:
      depth.push_step(d, p, ps, rest, vs0, False{}, hl, hd_ps, hp_ps, hlt,
        hl1 => hd1 => hp1 => depth.peak_le_ps(rest, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), n, cn, tw, Con{False{}, vs0}, tout, hl1, hd1, hp1, hlt, ht, hca0))
    case Con{Em.Instr.get{_}, +rest} +vs0 hl hlt ht hca0:
      depth.push_step(d, p, ps, rest, vs0, tw, hl, hd_ps, hp_ps, hlt,
        hl1 => hd1 => hp1 => depth.peak_le_ps(rest, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), n, cn, tw, Con{tw, vs0}, tout, hl1, hd1, hp1, hlt, ht, hca0))
    case Con{Em.Instr.set{_}, +rest} Con{+b, +vr} hl hlt ht hca0:
      +hd1_ps1 = Op.u32.le.trans(U32.sub(d, 1), d, Ob.Ps.inc(ps), Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, List.length(&2, Bool, vr), hl)), Op.u32.le.trans(d, ps, Ob.Ps.inc(ps), hd_ps, ps_inc.mono(ps)))
      depth.peak_le_ps(rest, U32.sub(d, 1), p, Ob.Ps.inc(ps), n, cn, tw, vr, tout,
        Xs.u32.sub1.to_nat(d, List.length(&2, Bool, vr), hl), hd1_ps1, Op.u32.le.trans(p, ps, Ob.Ps.inc(ps), hp_ps, ps_inc.mono(ps)), hlt,
        T.when.r(V.same(b, tw), T.As.typed(Lo.Low.code(rest, n), cn, tw, vr), tout, ht), hca0)
    case Con{Em.Instr.set{+i}, +rest} Nil{} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.set{i}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.set{i}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.tee{_}, +rest} Con{+b, +vr} hl hlt ht hca0:
      depth.peak_le_ps(rest, d, p, ps, n, cn, tw, Con{tw, vr}, tout, hl, hd_ps, hp_ps, hlt,
        T.when.r(V.same(b, tw), T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{tw, vr}), tout, ht), hca0)
    case Con{Em.Instr.tee{+i}, +rest} Nil{} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.tee{i}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.tee{i}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.reg{_}, +rest} +vs0 hl hlt ht hca0:
      depth.push_step(d, p, ps, rest, vs0, True{}, hl, hd_ps, hp_ps, hlt,
        hl1 => hd1 => hp1 => depth.peak_le_ps(rest, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), n, cn, tw, Con{True{}, vs0}, tout, hl1, hd1, hp1, hlt, ht, hca0))
    case Con{Em.Instr.reg_set{_}, +rest} Con{True{}, +vr} hl hlt ht hca0:
      depth.peak_le_ps(rest, U32.sub(d, 1), p, ps, n, cn, tw, vr, tout,
        Xs.u32.sub1.to_nat(d, List.length(&2, Bool, vr), hl), Op.u32.le.trans(U32.sub(d, 1), d, ps, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, List.length(&2, Bool, vr), hl)), hd_ps), hp_ps, hlt, ht, hca0)
    case Con{Em.Instr.reg_set{+i}, +rest} Nil{} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.reg_set{i}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.reg_set{i}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.reg_set{+i}, +rest} Con{False{}, _} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.reg_set{i}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.reg_set{i}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.load{+off}, +rest} Con{False{}, +vr} hl hlt ht hca0:
      depth.peak_le_ps(rest, d, p, ps, n, cn, tw, Con{True{}, vr}, tout, hl, hd_ps, hp_ps, hlt, ht, hca0)
    case Con{Em.Instr.load{+off}, +rest} Nil{} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.load{off}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.load{off}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.load{+off}, +rest} Con{True{}, _} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.load{off}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.load{off}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.store{+off}, +rest} Con{True{}, Con{False{}, +vr}} hl hlt ht hca0:
      depth.peak_le_ps(rest, U32.sub(d, 2), p, ps, n, cn, tw, vr, tout,
        Xs.u32.sub2.to_nat(d, List.length(&2, Bool, vr), hl), Op.u32.le.trans(U32.sub(d, 2), d, ps, Xs.u32.sub2.le(d, List.length(&2, Bool, vr), hl), hd_ps), hp_ps, hlt, ht, hca0)
    case Con{Em.Instr.store{+off}, +rest} Nil{} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.store{off}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.store{off}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.store{+off}, +rest} Con{False{}, _} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.store{off}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.store{off}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.store{+off}, +rest} Con{True{}, Nil{}} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.store{off}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.store{off}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.store{+off}, +rest} Con{True{}, Con{True{}, _}} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.store{off}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.store{off}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.load8{}, +rest} Con{False{}, +vr} hl hlt ht hca0:
      depth.peak_le_ps(rest, d, p, ps, n, cn, tw, Con{True{}, vr}, tout, hl, hd_ps, hp_ps, hlt, ht, hca0)
    case Con{Em.Instr.load8{}, +rest} Nil{} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.load8{}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.load8{}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.load8{}, +rest} Con{True{}, _} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.load8{}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.load8{}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.store8{}, +rest} Con{True{}, Con{False{}, +vr}} hl hlt ht hca0:
      depth.peak_le_ps(rest, U32.sub(d, 2), p, ps, n, cn, tw, vr, tout,
        Xs.u32.sub2.to_nat(d, List.length(&2, Bool, vr), hl), Op.u32.le.trans(U32.sub(d, 2), d, ps, Xs.u32.sub2.le(d, List.length(&2, Bool, vr), hl), hd_ps), hp_ps, hlt, ht, hca0)
    case Con{Em.Instr.store8{}, +rest} Nil{} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.store8{}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.store8{}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.store8{}, +rest} Con{False{}, _} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.store8{}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.store8{}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.store8{}, +rest} Con{True{}, Nil{}} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.store8{}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.store8{}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.store8{}, +rest} Con{True{}, Con{True{}, _}} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.store8{}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.store8{}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.grow{}, +rest} Con{False{}, +vr} hl hlt ht hca0:
      depth.peak_le_ps(rest, d, p, ps, n, cn, tw, Con{False{}, vr}, tout, hl, hd_ps, hp_ps, hlt, ht, hca0)
    case Con{Em.Instr.grow{}, +rest} Nil{} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.grow{}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.grow{}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.grow{}, +rest} Con{True{}, _} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.grow{}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.grow{}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.flat_load{}, +rest} Con{False{}, +vr} hl hlt ht hca0:
      depth.peak_le_ps(rest, d, p, ps, n, cn, tw, Con{True{}, vr}, tout, hl, hd_ps, hp_ps, hlt, ht, hca0)
    case Con{Em.Instr.flat_load{}, +rest} Nil{} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.flat_load{}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.flat_load{}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.flat_load{}, +rest} Con{True{}, _} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.flat_load{}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.flat_load{}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.flat_store{}, +rest} Con{True{}, Con{False{}, +vr}} hl hlt ht hca0:
      depth.peak_le_ps(rest, U32.sub(d, 2), p, ps, n, cn, tw, vr, tout,
        Xs.u32.sub2.to_nat(d, List.length(&2, Bool, vr), hl), Op.u32.le.trans(U32.sub(d, 2), d, ps, Xs.u32.sub2.le(d, List.length(&2, Bool, vr), hl), hd_ps), hp_ps, hlt, ht, hca0)
    case Con{Em.Instr.flat_store{}, +rest} Nil{} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.flat_store{}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.flat_store{}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.flat_store{}, +rest} Con{False{}, _} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.flat_store{}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.flat_store{}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.flat_store{}, +rest} Con{True{}, Nil{}} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.flat_store{}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.flat_store{}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.flat_store{}, +rest} Con{True{}, Con{True{}, _}} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.flat_store{}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.flat_store{}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.flat_grow{}, +rest} Con{False{}, +vr} hl hlt ht hca0:
      depth.peak_le_ps(rest, d, p, ps, n, cn, tw, Con{False{}, vr}, tout, hl, hd_ps, hp_ps, hlt, ht, hca0)
    case Con{Em.Instr.flat_grow{}, +rest} Nil{} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.flat_grow{}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.flat_grow{}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.flat_grow{}, +rest} Con{True{}, _} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.flat_grow{}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.flat_grow{}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.call{+f, +k}, +rest} +vs0 hl hlt ht hca0:
      +har = Xs.bool.and_fst(Wd.Ty.arity_eq(V.Cn.sig(cn, f), k), Wd.CallArityOk(rest, n, cn), hca0)
      +hca_r = Xs.bool.and_snd(Wd.Ty.arity_eq(V.Cn.sig(cn, f), k), Wd.CallArityOk(rest, n, cn), hca0)
      depth.call_pop.use(
        {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(U32.sub(d, k)), p, Ob.Ps.inc(ps)))), Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(U32.sub(d, k)), p, Ob.Ps.inc(ps))))) == True{} : Bool},
        U32.sub(d, k), ps, rest, n, cn, tw, tout,
        depth.call_pop(V.Cn.sig(cn, f), k, rest, d, ps, n, cn, tw, vs0, tout, hl, hd_ps, har, ht),
        +vr => +v => hdk_len => hdk_ps => ht_r =>
          depth.push_step(U32.sub(d, k), p, ps, rest, vr, v, hdk_len, hdk_ps, hp_ps, hlt,
            hl1 => hd1 => hp1 => depth.peak_le_ps(rest, U32.inc(U32.sub(d, k)), U32.max(U32.inc(U32.sub(d, k)), p), Ob.Ps.inc(ps), n, cn, tw, Con{v, vr}, tout, hl1, hd1, hp1, hlt, ht_r, hca_r)))
    case Con{Em.Instr.jump{_, _}, Nil{}} _ _ _ _ _: hp_ps
    case Con{Em.Instr.jump{Nt.Fn.def{+s, +k0, +u}, +k}, Con{+rx, +rxs}} +vs0 _ _ ht _:
      low.code.non_nil(rx, rxs, n, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.jump{Nt.Fn.def{s, k0, u}, k}, Con{rx, rxs}}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.jump{Nt.Fn.def{s, k0, u}, k}, Con{rx, rxs}}, Ob.Depth{d, p, ps}))) == True{} : Bool},
        +c => +cs => eq => K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.jump{Nt.Fn.def{s, k0, u}, k}, Con{rx, rxs}}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.jump{Nt.Fn.def{s, k0, u}, k}, Con{rx, rxs}}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout,
          (%eq : {T.As.typed(Con{C.As.tail{True{}, Nu.Fun(n, s, k0, u)}, _}, cn, tw, vs0) == Some{tout} : Maybe<&2, T.Out>}; ht)))
    case Con{Em.Instr.jump{Nt.Fn.rt{+u}, +k}, Con{+rx, +rxs}} +vs0 _ _ ht _:
      low.code.non_nil(rx, rxs, n, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.jump{Nt.Fn.rt{u}, k}, Con{rx, rxs}}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.jump{Nt.Fn.rt{u}, k}, Con{rx, rxs}}, Ob.Depth{d, p, ps}))) == True{} : Bool},
        +c => +cs => eq => K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.jump{Nt.Fn.rt{u}, k}, Con{rx, rxs}}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.jump{Nt.Fn.rt{u}, k}, Con{rx, rxs}}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout,
          (%eq : {T.As.typed(Con{C.As.tail{False{}, U32.from_nat(u)}, _}, cn, tw, vs0) == Some{tout} : Maybe<&2, T.Out>}; ht)))
    case Con{Em.Instr.goto{_}, Nil{}} _ _ _ _ _: hp_ps
    case Con{Em.Instr.goto{+t}, Con{+rx, +rxs}} +vs0 _ _ ht _:
      low.code.non_nil(rx, rxs, n, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.goto{t}, Con{rx, rxs}}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.goto{t}, Con{rx, rxs}}, Ob.Depth{d, p, ps}))) == True{} : Bool},
        +c => +cs => eq => K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.goto{t}, Con{rx, rxs}}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.goto{t}, Con{rx, rxs}}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout,
          (%eq : {T.As.typed(Con{C.As.goto{t}, _}, cn, tw, vs0) == Some{tout} : Maybe<&2, T.Out>}; ht)))
    case Con{Em.Instr.if{+a, +b}, +rest} Con{False{}, +vr} hl hlt ht hca0:
      +d0 = U32.sub(d, 1)
      +s1 = Ob.Code.depth(a, Ob.Depth{d0, p, ps})
      +s2 = Ob.Code.depth(b, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})
      +s3 = Ob.Depth.set(d, Ob.Depth.peak(s2), Ob.Depth.ps(s2))
      +hd0_len = Xs.u32.sub1.to_nat(d, List.length(&2, Bool, vr), hl)
      +hd0_ps = Op.u32.le.trans(d0, d, ps, Wd.u32.lt.to_le(d0, d, Xs.u32.sub1.lt(d, List.length(&2, Bool, vr), hl)), hd_ps)
      +he_a = T.when.ok(T.Ends.one(T.As.typed(Lo.Low.code(a, n), cn, tw, Nil{}), True{}), T.when(T.Ends.one(T.As.typed(Lo.Low.code(b, n), cn, tw, Nil{}), True{}), T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, vr})), tout, ht)
      +ht_br = T.when.r(T.Ends.one(T.As.typed(Lo.Low.code(a, n), cn, tw, Nil{}), True{}), T.when(T.Ends.one(T.As.typed(Lo.Low.code(b, n), cn, tw, Nil{}), True{}), T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, vr})), tout, ht)
      +he_b = T.when.ok(T.Ends.one(T.As.typed(Lo.Low.code(b, n), cn, tw, Nil{}), True{}), T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, vr}), tout, ht_br)
      +ht_r = T.when.r(T.Ends.one(T.As.typed(Lo.Low.code(b, n), cn, tw, Nil{}), True{}), T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, vr}), tout, ht_br)
      +hca_a = Xs.bool.and_fst(Wd.CallArityOk(a, n, cn), Bool.and(Wd.CallArityOk(b, n, cn), Wd.CallArityOk(rest, n, cn)), hca0)
      +hca_br = Xs.bool.and_snd(Wd.CallArityOk(a, n, cn), Bool.and(Wd.CallArityOk(b, n, cn), Wd.CallArityOk(rest, n, cn)), hca0)
      +hca_b = Xs.bool.and_fst(Wd.CallArityOk(b, n, cn), Wd.CallArityOk(rest, n, cn), hca_br)
      +hca_r = Xs.bool.and_snd(Wd.CallArityOk(b, n, cn), Wd.CallArityOk(rest, n, cn), hca_br)
      +hps2_le_end = depth.ps.mono(rest, s3)
      +hps1_le_2 = depth.ps.mono(b, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})
      +hps2_lt = Op.u32.le_lt_lt(Ob.Depth.ps(s2), Ob.Depth.ps(Ob.Code.depth(rest, s3)), 2147483648, hps2_le_end, hlt)
      +hps1_lt = Op.u32.le_lt_lt(Ob.Depth.ps(s1), Ob.Depth.ps(s2), 2147483648, hps1_le_2, hps2_lt)
      ends_one.some({U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, s3)), Ob.Depth.ps(Ob.Code.depth(rest, s3))) == True{} : Bool}, T.As.typed(Lo.Low.code(a, n), cn, tw, Nil{}), True{}, he_a, +ta => eta =>
        ends_one.some({U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, s3)), Ob.Depth.ps(Ob.Code.depth(rest, s3))) == True{} : Bool}, T.As.typed(Lo.Low.code(b, n), cn, tw, Nil{}), True{}, he_b, +tb => etb =>
          +hp1_ps1 = depth.peak_le_ps(a, d0, p, ps, n, cn, tw, vr, Out.app(ta, vr), hd0_len, hd0_ps, hp_ps, hps1_lt, typed.weaken(Lo.Low.code(a, n), cn, tw, Nil{}, vr, ta, eta), hca_a)
          +hd0_ps1 = Op.u32.le.trans(d0, ps, Ob.Depth.ps(s1), hd0_ps, depth.ps.mono(a, Ob.Depth{d0, p, ps}))
          +hp2_ps2 = depth.peak_le_ps(b, d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1), n, cn, tw, vr, Out.app(tb, vr), hd0_len, hd0_ps1, hp1_ps1, hps2_lt, typed.weaken(Lo.Low.code(b, n), cn, tw, Nil{}, vr, tb, etb), hca_b)
          +hd_ps2 = Op.u32.le.trans(d, ps, Ob.Depth.ps(s2), hd_ps, Op.u32.le.trans(ps, Ob.Depth.ps(s1), Ob.Depth.ps(s2), depth.ps.mono(a, Ob.Depth{d0, p, ps}), hps1_le_2))
          depth.peak_le_ps(rest, d, U32.max(d, Ob.Depth.peak(s2)), Ob.Depth.ps(s2), n, cn, tw, Con{True{}, vr}, tout, hl, hd_ps2, u32.max.le_both(d, Ob.Depth.peak(s2), Ob.Depth.ps(s2), hd_ps2, hp2_ps2), hlt, ht_r, hca_r)))
    case Con{Em.Instr.if{+a, +b}, +rest} Nil{} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.if{a, b}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.if{a, b}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.if{+a, +b}, +rest} Con{True{}, _} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.if{a, b}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.if{a, b}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.when{+a}, +rest} Con{False{}, +vr} hl hlt ht hca0:
      +d0 = U32.sub(d, 1)
      +s1 = Ob.Code.depth(a, Ob.Depth{d0, p, ps})
      +hd0_len = Xs.u32.sub1.to_nat(d, List.length(&2, Bool, vr), hl)
      +hd0_ps = Op.u32.le.trans(d0, d, ps, Wd.u32.lt.to_le(d0, d, Xs.u32.sub1.lt(d, List.length(&2, Bool, vr), hl)), hd_ps)
      +he_a = T.when.ok(T.Ends.none(T.As.typed(Lo.Low.code(a, n), cn, tw, Nil{})), T.As.typed(Lo.Low.code(rest, n), cn, tw, vr), tout, ht)
      +ht_r = T.when.r(T.Ends.none(T.As.typed(Lo.Low.code(a, n), cn, tw, Nil{})), T.As.typed(Lo.Low.code(rest, n), cn, tw, vr), tout, ht)
      +hca_a = Xs.bool.and_fst(Wd.CallArityOk(a, n, cn), Wd.CallArityOk(rest, n, cn), hca0)
      +hca_r = Xs.bool.and_snd(Wd.CallArityOk(a, n, cn), Wd.CallArityOk(rest, n, cn), hca0)
      +hps1_lt = Op.u32.le_lt_lt(Ob.Depth.ps(s1), Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})), 2147483648, depth.ps.mono(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}), hlt)
      ends_none.some({U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})), Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}))) == True{} : Bool}, T.As.typed(Lo.Low.code(a, n), cn, tw, Nil{}), he_a, +ta => eta =>
        +hp1_ps1 = depth.peak_le_ps(a, d0, p, ps, n, cn, tw, vr, Out.app(ta, vr), hd0_len, hd0_ps, hp_ps, hps1_lt, typed.weaken(Lo.Low.code(a, n), cn, tw, Nil{}, vr, ta, eta), hca_a)
        +hd0_ps1 = Op.u32.le.trans(d0, ps, Ob.Depth.ps(s1), hd0_ps, depth.ps.mono(a, Ob.Depth{d0, p, ps}))
        depth.peak_le_ps(rest, d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1), n, cn, tw, vr, tout, hd0_len, hd0_ps1, hp1_ps1, hlt, ht_r, hca_r))
    case Con{Em.Instr.when{+a}, +rest} Nil{} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.when{a}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.when{a}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.when{+a}, +rest} Con{True{}, _} _ _ ht _: K.none.some(T.Out, {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.when{a}, rest}, Ob.Depth{d, p, ps})), Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.when{a}, rest}, Ob.Depth{d, p, ps}))) == True{} : Bool}, tout, ht)

def body.peak_lt2g(b: Em.Body, +n: Nu.Nums, +cn: V.Cn, +tw: Bool, +tout: T.Out,
  +hps_ok: {Sl.Body.ps_ok(b) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(Wd.Body.xs(b), n), cn, tw, Nil{}) == Some{tout} : Maybe<&2, T.Out>},
  +hca: {Wd.CallArityOk(Wd.Body.xs(b), n, cn) == True{} : Bool}) ->
  {U32.is_lt(Ob.Depth.peak(Ob.Code.depth(Wd.Body.xs(b), Ob.Depth{0, 0, 0})), 2147483648) == True{} : Bool}:
  match b hps_ok htyp hca:
    case Em.Body{_, _, +xs} hp0 ht0 hca0:
      Op.u32.le_lt_lt(Ob.Depth.peak(Ob.Code.depth(xs, Ob.Depth{0, 0, 0})), Ob.Depth.ps(Ob.Code.depth(xs, Ob.Depth{0, 0, 0})), 2147483648,
        depth.peak_le_ps(xs, 0, 0, 0, n, cn, tw, Nil{}, tout, {==}, {==}, {==}, hp0, ht0, hca0), hp0)

# ---------------------------------------------------------------------------
# 1.3. Module / Type / Slot / Table / Canon Bridges
# ---------------------------------------------------------------------------

def at.get(-A: Data, xs: List<&2, A>, +i: U32) ->
  {Ex.Wasm.at(A, xs, i) == List.get(&2, A, xs, U32.to_nat(i)) : Maybe<&2, A>}:
  %Op.u32.from_to_nat(i) : {Ex.Wasm.at(A, xs, _) == List.get(&2, A, xs, U32.to_nat(i)) : Maybe<&2, A>}
  I.at(A, xs, U32.to_nat(i), Ca.u32.to_nat.fits32(i))

def vat.get(-A: Data, xs: List<&2, A>, +i: U32) ->
  {Vd.Wasm.at(A, xs, i) == List.get(&2, A, xs, U32.to_nat(i)) : Maybe<&2, A>}:
  %Op.u32.from_to_nat(i) : {Vd.Wasm.at(A, xs, _) == List.get(&2, A, xs, U32.to_nat(i)) : Maybe<&2, A>}
  I.vat(A, xs, U32.to_nat(i), Ca.u32.to_nat.fits32(i))

def types.words.get_some(w: Nat, +j: Nat, i: Nat, +ty: It.Ty,
  h: {List.get(&2, It.Ty, Mp.Types.words(w, j), i) == Some{ty} : Maybe<&2, It.Ty>}) ->
  K.P2({Nat.is_lt(i, w) == True{} : Bool}, {ty == It.Ty{Nat.add(j, i), True{}} : It.Ty}):
  match w i h:
    case 0n +i0 h0:
      K.none.some(It.Ty, K.P2({Nat.is_lt(i0, 0n) == True{} : Bool}, {ty == It.Ty{Nat.add(j, i0), True{}} : It.Ty}), ty, h0)
    case 1n+_ 0n h0:
      +e1: {It.Ty{j, True{}} == ty : It.Ty} = K.some.inj(It.Ty, It.Ty{j, True{}}, ty, h0)
      +e2: {Nat.add(j, 0n) == j : Nat} = K.add.zero(j)
      ({==}, Equal.trans(It.Ty, ty, It.Ty{j, True{}}, It.Ty{Nat.add(j, 0n), True{}}, Equal.sym(It.Ty, It.Ty{j, True{}}, ty, e1),
        Equal.cong(Nat, It.Ty, z => It.Ty{z, True{}}, j, Nat.add(j, 0n), Equal.sym(Nat, Nat.add(j, 0n), j, e2))))
    case 1n+p 1n++q h0:
      +r = types.words.get_some(p, 1n+j, q, ty, h0)
      +hlt = K.p2.fst({Nat.is_lt(q, p) == True{} : Bool}, {ty == It.Ty{Nat.add(1n+j, q), True{}} : It.Ty}, r)
      +ety = K.p2.snd({Nat.is_lt(q, p) == True{} : Bool}, {ty == It.Ty{Nat.add(1n+j, q), True{}} : It.Ty}, r)
      (hlt, Equal.trans(It.Ty, ty, It.Ty{Nat.add(1n+j, q), True{}}, It.Ty{Nat.add(j, 1n+q), True{}}, ety,
        Equal.cong(Nat, It.Ty, z => It.Ty{z, True{}}, Nat.add(1n+j, q), Nat.add(j, 1n+q), Equal.sym(Nat, Nat.add(j, 1n+q), 1n+Nat.add(j, q), K.add.succ(j, q)))))

def u32.cmp.ne_of_lt(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c h:
    case LT{} _: {==}
    case EQ{} h0: K.ff({True{} == False{} : Bool}, h0)
    case GT{} h0: K.ff({False{} == False{} : Bool}, h0)

def u32.lt.ne(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  match a b h:
    case U32{+wa} U32{+wb} h0: u32.cmp.ne_of_lt(Word.cmp(32n, wa, wb), h0)

def nat.lt.irrefl(n: Nat) -> {Nat.is_lt(n, n) == False{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: nat.lt.irrefl(p)

def u32.lt.irrefl(+b: U32) -> {U32.is_lt(b, b) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(b, b), Nat.is_lt(U32.to_nat(b), U32.to_nat(b)), Wd.u32.lt.to_nat_eq(b, b)) : {_ == False{} : Bool}
  nat.lt.irrefl(U32.to_nat(b))

def u32.gt.ne.if(eq: Bool, +a: U32, +b: U32, +eeq: {U32.is_eq(a, b) == eq : Bool}, h: {U32.is_lt(b, a) == True{} : Bool}) -> {eq == False{} : Bool}:
  match eq eeq:
    case False{} _: {==}
    case True{} et:
      +eab: {a == b : U32} = Q.eq.of(a, b, et)
      +hbb: {U32.is_lt(b, b) == True{} : Bool} = (%eab : {U32.is_lt(b, _) == True{} : Bool}; h)
      K.ff({True{} == False{} : Bool}, Equal.trans(Bool, False{}, U32.is_lt(b, b), True{}, Equal.sym(Bool, U32.is_lt(b, b), False{}, u32.lt.irrefl(b)), hbb))

def u32.gt.ne(+a: U32, +b: U32, h: {U32.is_lt(b, a) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  u32.gt.ne.if(U32.is_eq(a, b), a, b, {==}, h)

def u32.zero.of(+t: U32, h: {U32.is_zero(t) == True{} : Bool}) -> {t == 0 : U32}:
  match t h:
    case U32{+w} h0: Q.eq.of(U32{w}, 0, h0)

def u32.is_zero.false_of_pos.if(z: Bool, +t: U32, +q: Nat, +ez: {U32.is_zero(t) == z : Bool}, +hq: {U32.to_nat(t) == 2n+q : Nat}) -> {z == False{} : Bool}:
  match z ez:
    case False{} _: {==}
    case True{} et:
      +et0: {t == 0 : U32} = u32.zero.of(t, et)
      +e02: {0n == 2n+q : Nat} = (%et0 : {U32.to_nat(_) == 2n+q : Nat}; hq)
      K.ff({True{} == False{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 0n), 2n+q, 0n, Equal.sym(Nat, 0n, 2n+q, e02)))

def u32.sub2.arity_ok(+t: U32, +q: Nat, +hq: {U32.to_nat(t) == 2n+q : Nat}, +hbound: {U32.is_lt(t, 4294967295) == True{} : Bool}) ->
  K.P2({Ob.Body.arity(t) == U32.sub(t, 2) : U32}, {U32.to_nat(U32.sub(t, 2)) == q : Nat}):
  +esub: {U32.to_nat(U32.sub(t, 2)) == q : Nat} = Xs.u32.sub2.to_nat(t, q, hq)
  +hne_max: {U32.is_eq(t, 4294967295) == False{} : Bool} = u32.lt.ne(t, 4294967295, hbound)
  +hne0: {U32.is_zero(t) == False{} : Bool} = u32.is_zero.false_of_pos.if(U32.is_zero(t), t, q, {==}, hq)
  +hne1: {U32.is_eq(t, 1) == False{} : Bool} =
    u32.gt.ne(t, 1, (%Equal.sym(Bool, U32.is_lt(1, t), Nat.is_lt(1n, U32.to_nat(t)), Wd.u32.lt.to_nat_eq(1, t)) : {_ == True{} : Bool}; (%Equal.sym(Nat, U32.to_nat(t), 2n+q, hq) : {Nat.is_lt(1n, _) == True{} : Bool}; {==})))
  +ear: {Ob.Body.arity(t) == U32.sub(t, 2) : U32} =
    (%Equal.sym(Bool, U32.is_eq(t, 4294967295), False{}, hne_max) : {Ob.If.u32(_, u => 4294967295, u => Ob.If.u32(U32.is_zero(t), v => 1, v => Ob.If.u32(U32.is_eq(t, 1), w0 => 2, w0 => U32.sub(t, 2)))) == U32.sub(t, 2) : U32};
     %Equal.sym(Bool, U32.is_zero(t), False{}, hne0) : {Ob.If.u32(_, v => 1, v => Ob.If.u32(U32.is_eq(t, 1), w0 => 2, w0 => U32.sub(t, 2))) == U32.sub(t, 2) : U32};
     %Equal.sym(Bool, U32.is_eq(t, 1), False{}, hne1) : {Ob.If.u32(_, w0 => 2, w0 => U32.sub(t, 2)) == U32.sub(t, 2) : U32}; {==})
  (ear, esub)

def u32.to_nat_32770() -> {U32.to_nat(32770) == 2n+U32.to_nat(32768) : Nat}:
  Equal.trans(Nat, U32.to_nat(32770), 1n+U32.to_nat(32769), 2n+U32.to_nat(32768),
    In.u32.inc.to_nat(32769, {==}),
    Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(32769), 1n+U32.to_nat(32768), In.u32.inc.to_nat(32768, {==})))

def u32.lt_max_of_le_lim(+x: U32, +w: Nat, +hw: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool},
  +hx: {Nat.is_le(U32.to_nat(x), 2n+w) == True{} : Bool}) ->
  {U32.is_lt(x, 4294967295) == True{} : Bool}:
  +hle_n: {Nat.is_le(U32.to_nat(x), U32.to_nat(32770)) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(32770), 2n+U32.to_nat(32768), u32.to_nat_32770()) : {Nat.is_le(U32.to_nat(x), _) == True{} : Bool};
     K.le.trans(U32.to_nat(x), 2n+w, 2n+U32.to_nat(32768), hx, hw))
  +hle_u: {U32.is_le(x, 32770) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_le(x, 32770), Nat.is_le(U32.to_nat(x), U32.to_nat(32770)), Wd.u32.le.to_nat_eq(x, 32770)) : {_ == True{} : Bool}; hle_n)
  Op.u32.le_lt_lt(x, 32770, 4294967295, hle_u, {==})

def Ty.params(ty: It.Ty) -> Nat:
  match ty:
    case It.Ty{a, _}: a

def mp_types.get.go(tn: Nat, +w: Nat, +t: U32, +p: Nat, +tw: Bool,
  +etn: {U32.to_nat(t) == tn : Nat},
  +hw: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool},
  h: {List.get(&2, It.Ty, Mp.Types(w), tn) == Some{It.Ty{p, tw}} : Maybe<&2, It.Ty>}) ->
  K.P2({Nat.is_lt(U32.to_nat(t), 2n+w) == True{} : Bool},
  K.P2({p == U32.to_nat(Ob.Body.arity(t)) : Nat},
  K.P2({Nat.is_le(p, 2n+w) == True{} : Bool},
       {U32.is_lt(Ob.Body.arity(t), 4294967295) == True{} : Bool}))):
  match tn etn h:
    case 0n et0 h0:
      +et_eq: {t == 0 : U32} = Equal.trans(U32, t, U32.from_nat(U32.to_nat(t)), 0, Equal.sym(U32, U32.from_nat(U32.to_nat(t)), t, Op.u32.from_to_nat(t)), Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(t), 0n, et0))
      +ety: {It.Ty{1n, False{}} == It.Ty{p, tw} : It.Ty} = K.some.inj(It.Ty, It.Ty{1n, False{}}, It.Ty{p, tw}, h0)
      +ep: {1n == p : Nat} = Equal.cong(It.Ty, Nat, z => Ty.params(z), It.Ty{1n, False{}}, It.Ty{p, tw}, ety)
      %Equal.sym(U32, t, 0, et_eq) : K.P2({Nat.is_lt(U32.to_nat(_), 2n+w) == True{} : Bool}, K.P2({p == U32.to_nat(Ob.Body.arity(_)) : Nat}, K.P2({Nat.is_le(p, 2n+w) == True{} : Bool}, {U32.is_lt(Ob.Body.arity(_), 4294967295) == True{} : Bool})))
      %ep : K.P2({True{} == True{} : Bool}, K.P2({_ == 1n : Nat}, K.P2({Nat.is_le(_, 2n+w) == True{} : Bool}, {True{} == True{} : Bool})))
      ({==}, ({==}, (K.le.of_zero(1n+w), {==})))
    case 1n et1 h0:
      +et_eq: {t == 1 : U32} = Equal.trans(U32, t, U32.from_nat(U32.to_nat(t)), 1, Equal.sym(U32, U32.from_nat(U32.to_nat(t)), t, Op.u32.from_to_nat(t)), Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(t), 1n, et1))
      +ety: {It.Ty{2n, False{}} == It.Ty{p, tw} : It.Ty} = K.some.inj(It.Ty, It.Ty{2n, False{}}, It.Ty{p, tw}, h0)
      +ep: {2n == p : Nat} = Equal.cong(It.Ty, Nat, z => Ty.params(z), It.Ty{2n, False{}}, It.Ty{p, tw}, ety)
      %Equal.sym(U32, t, 1, et_eq) : K.P2({Nat.is_lt(U32.to_nat(_), 2n+w) == True{} : Bool}, K.P2({p == U32.to_nat(Ob.Body.arity(_)) : Nat}, K.P2({Nat.is_le(p, 2n+w) == True{} : Bool}, {U32.is_lt(Ob.Body.arity(_), 4294967295) == True{} : Bool})))
      %ep : K.P2({True{} == True{} : Bool}, K.P2({_ == 2n : Nat}, K.P2({Nat.is_le(_, 2n+w) == True{} : Bool}, {True{} == True{} : Bool})))
      ({==}, ({==}, (K.le.of_zero(w), {==})))
    case 2n++q et2 h0:
      +r = types.words.get_some(w, 0n, q, It.Ty{p, tw}, h0)
      +hqw: {Nat.is_lt(q, w) == True{} : Bool} = K.p2.fst({Nat.is_lt(q, w) == True{} : Bool}, {It.Ty{p, tw} == It.Ty{q, True{}} : It.Ty}, r)
      +ety: {It.Ty{p, tw} == It.Ty{q, True{}} : It.Ty} = K.p2.snd({Nat.is_lt(q, w) == True{} : Bool}, {It.Ty{p, tw} == It.Ty{q, True{}} : It.Ty}, r)
      +epq: {p == q : Nat} = Equal.cong(It.Ty, Nat, z => Ty.params(z), It.Ty{p, tw}, It.Ty{q, True{}}, ety)
      +hlt_t: {Nat.is_lt(U32.to_nat(t), 2n+w) == True{} : Bool} = (%Equal.sym(Nat, U32.to_nat(t), 2n+q, et2) : {Nat.is_lt(_, 2n+w) == True{} : Bool}; hqw)
      +ht_max: {U32.is_lt(t, 4294967295) == True{} : Bool} = u32.lt_max_of_le_lim(t, w, hw, K.lt.weak(U32.to_nat(t), 2n+w, hlt_t))
      +ar_r = u32.sub2.arity_ok(t, q, et2, ht_max)
      +ear: {Ob.Body.arity(t) == U32.sub(t, 2) : U32} = K.p2.fst({Ob.Body.arity(t) == U32.sub(t, 2) : U32}, {U32.to_nat(U32.sub(t, 2)) == q : Nat}, ar_r)
      +esub: {U32.to_nat(U32.sub(t, 2)) == q : Nat} = K.p2.snd({Ob.Body.arity(t) == U32.sub(t, 2) : U32}, {U32.to_nat(U32.sub(t, 2)) == q : Nat}, ar_r)
      +ep_ar: {p == U32.to_nat(Ob.Body.arity(t)) : Nat} =
        Equal.trans(Nat, p, q, U32.to_nat(Ob.Body.arity(t)), epq,
          Equal.trans(Nat, q, U32.to_nat(U32.sub(t, 2)), U32.to_nat(Ob.Body.arity(t)), Equal.sym(Nat, U32.to_nat(U32.sub(t, 2)), q, esub),
            Equal.cong(U32, Nat, z => U32.to_nat(z), U32.sub(t, 2), Ob.Body.arity(t), Equal.sym(U32, Ob.Body.arity(t), U32.sub(t, 2), ear))))
      +hw_le2: {Nat.is_le(w, 2n+w) == True{} : Bool} = (%K.add.comm(w, 2n) : {Nat.is_le(w, _) == True{} : Bool}; K.le.add(w, 2n))
      +hp_le: {Nat.is_le(p, 2n+w) == True{} : Bool} =
        (%Equal.sym(Nat, p, q, epq) : {Nat.is_le(_, 2n+w) == True{} : Bool}; K.le.trans(q, w, 2n+w, K.lt.weak(q, w, hqw), hw_le2))
      +har_lt: {U32.is_lt(Ob.Body.arity(t), 4294967295) == True{} : Bool} =
        u32.lt_max_of_le_lim(Ob.Body.arity(t), w, hw, (%ep_ar : {Nat.is_le(_, 2n+w) == True{} : Bool}; hp_le))
      (hlt_t, (ep_ar, (hp_le, har_lt)))

def mp_types.get(+w: Nat, +t: U32, +p: Nat, +tw: Bool,
  +hw: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool},
  h: {List.get(&2, It.Ty, Mp.Types(w), U32.to_nat(t)) == Some{It.Ty{p, tw}} : Maybe<&2, It.Ty>}) ->
  K.P2({Nat.is_lt(U32.to_nat(t), 2n+w) == True{} : Bool},
  K.P2({p == U32.to_nat(Ob.Body.arity(t)) : Nat},
  K.P2({Nat.is_le(p, 2n+w) == True{} : Bool},
       {U32.is_lt(Ob.Body.arity(t), 4294967295) == True{} : Bool}))):
  mp_types.get.go(U32.to_nat(t), w, t, p, tw, {==}, hw, h)

def tys.types.get(ts: List<&2, It.Ty>, i: Nat, +ty: It.Ty,
  h: {List.get(&2, It.Ty, ts, i) == Some{ty} : Maybe<&2, It.Ty>}) ->
  {List.get(&2, Sx.Wasm.Functype, It.Tys.types(ts), i) == Some{It.Ty.type(ty)} : Maybe<&2, Sx.Wasm.Functype>}:
  match ts i h:
    case Nil{} _ h0:
      K.none.some(It.Ty, {None{} == Some{It.Ty.type(ty)} : Maybe<&2, Sx.Wasm.Functype>}, ty, h0)
    case Con{+t0, _} 0n h0:
      Equal.cong(It.Ty, Maybe<&2, Sx.Wasm.Functype>, z => Some{It.Ty.type(z)}, t0, ty, K.some.inj(It.Ty, t0, ty, h0))
    case Con{_, +rest} 1n+j h0:
      tys.types.get(rest, j, ty, h0)

def slots.fns.len(ss: List<&2, Sl.Slot>, +n: Nu.Nums) ->
  {List.length(&2, F.Fn, Sl.Slots.fns(ss, n)) == List.length(&2, Sl.Slot, ss) : Nat}:
  match ss:
    case Nil{}: {==}
    case Con{_, +rest}: Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, F.Fn, Sl.Slots.fns(rest, n)), List.length(&2, Sl.Slot, rest), slots.fns.len(rest, n))

def slots.at_of_lt(ss: List<&2, Sl.Slot>, i: Nat,
  h: {Nat.is_lt(i, List.length(&2, Sl.Slot, ss)) == True{} : Bool}) ->
  Sigma<&2, &2, Sl.Slot, s => {Sl.At(ss, i) == Some{s} : Maybe<&2, Sl.Slot>}>:
  match ss i h:
    case Nil{} +j h0: K.lt.zero(Sigma<&2, &2, Sl.Slot, s => {None{} == Some{s} : Maybe<&2, Sl.Slot>}>, j, h0)
    case Con{+s, _} 0n _: (s, {==})
    case Con{_, +rest} 1n+j h0: slots.at_of_lt(rest, j, h0)

def fn_type_eq(b: Em.Body, +n: Nu.Nums) -> {F.Fn.type(Lo.Low.fn(b, n)) == Wd.Body.t(b) : U32}:
  match b:
    case Em.Body{_, _, _}: {==}

def funcs.at.get(ss: List<&2, Sl.Slot>, i: Nat, +s: Sl.Slot, +n: Nu.Nums,
  h: {Sl.At(ss, i) == Some{s} : Maybe<&2, Sl.Slot>}) ->
  K.P2({List.get(&2, Sx.Wasm.Func, F.Fns.funcs(Sl.Slots.fns(ss, n)), i) == Some{F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), n))} : Maybe<&2, Sx.Wasm.Func>},
       {List.get(&2, U32, F.Fns.types(Sl.Slots.fns(ss, n)), i) == Some{Wd.Body.t(Sl.Slot.body(s))} : Maybe<&2, U32>}):
  match ss i h:
    case Nil{} _ h0:
      K.none.some(Sl.Slot, K.P2({None{} == Some{F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), n))} : Maybe<&2, Sx.Wasm.Func>}, {None{} == Some{Wd.Body.t(Sl.Slot.body(s))} : Maybe<&2, U32>}), s, h0)
    case Con{+s0, _} 0n h0:
      +es: {s0 == s : Sl.Slot} = K.some.inj(Sl.Slot, s0, s, h0)
      +et_eq: {F.Fn.type(Lo.Low.fn(Sl.Slot.body(s0), n)) == Wd.Body.t(Sl.Slot.body(s0)) : U32} = fn_type_eq(Sl.Slot.body(s0), n)
      (Equal.cong(Sl.Slot, Maybe<&2, Sx.Wasm.Func>, z => Some{F.Fn.func(Lo.Low.fn(Sl.Slot.body(z), n))}, s0, s, es),
       Equal.trans(Maybe<&2, U32>, Some{F.Fn.type(Lo.Low.fn(Sl.Slot.body(s0), n))}, Some{Wd.Body.t(Sl.Slot.body(s0))}, Some{Wd.Body.t(Sl.Slot.body(s))},
         Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, F.Fn.type(Lo.Low.fn(Sl.Slot.body(s0), n)), Wd.Body.t(Sl.Slot.body(s0)), et_eq),
         Equal.cong(Sl.Slot, Maybe<&2, U32>, z => Some{Wd.Body.t(Sl.Slot.body(z))}, s0, s, es)))
    case Con{_, +rest} 1n+j h0:
      funcs.at.get(rest, j, s, n, h0)

def table.entry.ok(+len: Nat, +idx: U32,
  +hfit: {N.fits(27n, len) == True{} : Bool},
  +hlt: {U32.is_lt(idx, U32.from_nat(len)) == True{} : Bool}) ->
  {Ex.Wasm.table.entry(Some{Tb.Table(len)}, Ex.Wasm.addr(Sx.Wasm.Value.i32{idx})) == Some{Sx.Wasm.Value.func{idx}} : Maybe<&2, Sx.Wasm.Value>}:
  +hfit32: {N.fits(32n, len) == True{} : Bool} = N.fits.more(27n, 5n, len, hfit)
  +elen: {U32.to_nat(U32.from_nat(len)) == len : Nat} = I.to.from(len, hfit32)
  +hlt_n: {Nat.is_lt(U32.to_nat(idx), len) == True{} : Bool} =
    (%elen : {Nat.is_lt(U32.to_nat(idx), _) == True{} : Bool};
     (%Wd.u32.lt.to_nat_eq(idx, U32.from_nat(len)) : {_ == True{} : Bool}; hlt))
  +eidx: {U32.from_nat(U32.to_nat(idx)) == idx : U32} = Op.u32.from_to_nat(idx)
  %eidx : {Ex.Wasm.table.entry(Some{Tb.Table(len)}, Ex.Wasm.addr(Sx.Wasm.Value.i32{_})) == Some{Sx.Wasm.Value.func{_}} : Maybe<&2, Sx.Wasm.Value>}
  Tb.entry(len, U32.to_nat(idx), hfit32, hlt_n)

def pad.not_full(w: Nat, x: Word(w)) -> {N.full(Nat.add(w, 1n), Sd.Word.pad(w, 1n, x)) == False{} : Bool}:
  match w x:
    case 0n WNil{}: {==}
    case 1n+_ WCon{False{}, _}: {==}
    case 1n+p WCon{True{}, +t}: pad.not_full(p, t)

def fits.succ_more(+w: Nat, +n: Nat, +h: {N.fits(w, n) == True{} : Bool}) ->
  {N.fits(Nat.add(w, 1n), 1n+n) == True{} : Bool}:
  +e1: {N.from(Nat.add(w, 1n), n) == Sd.Word.pad(w, 1n, N.from(w, n)) : Word(Nat.add(w, 1n))} =
    Equal.sym(Word(Nat.add(w, 1n)), Sd.Word.pad(w, 1n, N.from(w, n)), N.from(Nat.add(w, 1n), n), N.pad(n, w, 1n, h))
  +hnf: {N.full(Nat.add(w, 1n), N.from(Nat.add(w, 1n), n)) == False{} : Bool} =
    (%Equal.sym(Word(Nat.add(w, 1n)), N.from(Nat.add(w, 1n), n), Sd.Word.pad(w, 1n, N.from(w, n)), e1) : {N.full(Nat.add(w, 1n), _) == False{} : Bool};
     pad.not_full(w, N.from(w, n)))
  +eto: {N.to(Nat.add(w, 1n), N.from(Nat.add(w, 1n), n)) == n : Nat} =
    N.fits.eq(Nat.add(w, 1n), n, N.fits.more(w, 1n, n, h))
  N.eq.fits(Nat.add(w, 1n), 1n+n,
    Equal.trans(Nat, N.to(Nat.add(w, 1n), Word.inc(Nat.add(w, 1n), N.from(Nat.add(w, 1n), n))),
      N.bump(N.full(Nat.add(w, 1n), N.from(Nat.add(w, 1n), n)), N.to(Nat.add(w, 1n), N.from(Nat.add(w, 1n), n))), 1n+n,
      N.inc.nat(Nat.add(w, 1n), N.from(Nat.add(w, 1n), n)),
      (%Equal.sym(Bool, N.full(Nat.add(w, 1n), N.from(Nat.add(w, 1n), n)), False{}, hnf) : {N.bump(_, N.to(Nat.add(w, 1n), N.from(Nat.add(w, 1n), n))) == 1n+n : Nat};
       Equal.cong(Nat, Nat, z => 1n+z, N.to(Nat.add(w, 1n), N.from(Nat.add(w, 1n), n)), n, eto))))

def nat.le_succ_eq_lt(a: Nat, b: Nat) -> {Nat.is_le(1n+a, b) == Nat.is_lt(a, b) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+p: K.le.of_zero(p)
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: nat.le_succ_eq_lt(p, q)

def table.entry.oob(+len: Nat, +idx: U32,
  +hfit: {N.fits(27n, len) == True{} : Bool},
  +hge: {U32.is_lt(idx, U32.from_nat(len)) == False{} : Bool}) ->
  {Ex.Wasm.table.entry(Some{Tb.Table(len)}, Ex.Wasm.addr(Sx.Wasm.Value.i32{idx})) == None{} : Maybe<&2, Sx.Wasm.Value>}:
  +hfit32: {N.fits(32n, len) == True{} : Bool} = N.fits.more(27n, 5n, len, hfit)
  +hfit64_l: {N.fits(64n, len) == True{} : Bool} = N.fits.more(32n, 32n, len, hfit32)
  +i = U32.to_nat(idx)
  +hfit32_i: {N.fits(32n, i) == True{} : Bool} = Ca.u32.to_nat.fits32(idx)
  +hfit64_i: {N.fits(64n, i) == True{} : Bool} = N.fits.more(32n, 32n, i, hfit32_i)
  +eidx: {U32.from_nat(i) == idx : U32} = Op.u32.from_to_nat(idx)
  +haddr: {Ex.Wasm.addr(Sx.Wasm.Value.i32{idx}) == N.from(64n, i) : Word(64n)} =
    (%eidx : {Ex.Wasm.addr(Sx.Wasm.Value.i32{_}) == N.from(64n, i) : Word(64n)}; Ms.addr(i, hfit32_i))
  +hsize: {H.W64(0, U32.from_nat(len)) == N.from(64n, len) : Word(64n)} = Q.wide(len, hfit32)
  +elen: {U32.to_nat(U32.from_nat(len)) == len : Nat} = I.to.from(len, hfit32)
  +hlt_f: {Nat.is_lt(i, len) == False{} : Bool} =
    (%elen : {Nat.is_lt(i, _) == False{} : Bool};
     (%Wd.u32.lt.to_nat_eq(idx, U32.from_nat(len)) : {_ == False{} : Bool}; hge))
  +hfit80_i1: {N.fits(80n, Nat.add(i, 1n)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(i, 1n), 1n+i, K.add.comm(i, 1n)) : {N.fits(80n, _) == True{} : Bool};
     N.fits.more(33n, 47n, 1n+i, fits.succ_more(32n, i, hfit32_i)))
  +hfit80_l: {N.fits(80n, len) == True{} : Bool} = N.fits.more(64n, 16n, len, hfit64_l)
  +hnot_le: {Cmp.is_le(Nat.cmp(Nat.add(i, 1n), len)) == False{} : Bool} =
    (%Equal.sym(Nat, Nat.add(i, 1n), 1n+i, K.add.comm(i, 1n)) : {Nat.is_le(_, len) == False{} : Bool};
     %Equal.sym(Bool, Nat.is_le(1n+i, len), Nat.is_lt(i, len), nat.le_succ_eq_lt(i, len)) : {_ == False{} : Bool}; hlt_f)
  +hfits_f: {Ex.Wasm.fits64(N.from(64n, len), N.from(64n, i), N.from(64n, 1n)) == False{} : Bool} =
    (%Equal.sym(Word(80n), WmM.Wasm.Mem.wide(N.from(64n, i)), N.from(80n, i), N.pad(i, 64n, 16n, hfit64_i)) :
       {Cmp.is_le(Word.cmp(80n, Word.add(80n, _, WmM.Wasm.Mem.wide(N.from(64n, 1n))), WmM.Wasm.Mem.wide(N.from(64n, len)))) == False{} : Bool};
     %Equal.sym(Word(80n), WmM.Wasm.Mem.wide(N.from(64n, 1n)), N.from(80n, 1n), N.pad(1n, 64n, 16n, {==})) :
       {Cmp.is_le(Word.cmp(80n, Word.add(80n, N.from(80n, i), _), WmM.Wasm.Mem.wide(N.from(64n, len)))) == False{} : Bool};
     %Equal.sym(Word(80n), WmM.Wasm.Mem.wide(N.from(64n, len)), N.from(80n, len), N.pad(len, 64n, 16n, hfit64_l)) :
       {Cmp.is_le(Word.cmp(80n, Word.add(80n, N.from(80n, i), N.from(80n, 1n)), _)) == False{} : Bool};
     %Equal.sym(Word(80n), Word.add(80n, N.from(80n, i), N.from(80n, 1n)), N.from(80n, Nat.add(i, 1n)), N.add(i, 1n, 80n)) :
       {Cmp.is_le(Word.cmp(80n, _, N.from(80n, len))) == False{} : Bool};
     %Equal.sym(Cmp, Word.cmp(80n, N.from(80n, Nat.add(i, 1n)), N.from(80n, len)), Nat.cmp(Nat.add(i, 1n), len), Q.cmp(80n, Nat.add(i, 1n), len, hfit80_i1, hfit80_l)) :
       {Cmp.is_le(_) == False{} : Bool};
     hnot_le)
  %Equal.sym(Word(64n), Ex.Wasm.addr(Sx.Wasm.Value.i32{idx}), N.from(64n, i), haddr) :
    {Bool.pick(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.fits64(H.W64(0, U32.from_nat(len)), _, Ex.Wasm.one()), Some{Ex.Wasm.Refs.get(Tb.Refs.write(Tb.Funcs(len, 0n), 0n, Ex.Wasm.Refs.all{Sx.Wasm.Value.null{Sx.Wasm.Heaptype.func{}}}), _)}, None{}) == None{} : Maybe<&2, Sx.Wasm.Value>}
  %Equal.sym(Word(64n), H.W64(0, U32.from_nat(len)), N.from(64n, len), hsize) :
    {Bool.pick(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.fits64(_, N.from(64n, i), N.from(64n, 1n)), Some{Ex.Wasm.Refs.get(Tb.Refs.write(Tb.Funcs(len, 0n), 0n, Ex.Wasm.Refs.all{Sx.Wasm.Value.null{Sx.Wasm.Heaptype.func{}}}), N.from(64n, i))}, None{}) == None{} : Maybe<&2, Sx.Wasm.Value>}
  %Equal.sym(Bool, Ex.Wasm.fits64(N.from(64n, len), N.from(64n, i), N.from(64n, 1n)), False{}, hfits_f) :
    {Bool.pick(Maybe<&2, Sx.Wasm.Value>, _, Some{Ex.Wasm.Refs.get(Tb.Refs.write(Tb.Funcs(len, 0n), 0n, Ex.Wasm.Refs.all{Sx.Wasm.Value.null{Sx.Wasm.Heaptype.func{}}}), N.from(64n, i))}, None{}) == None{} : Maybe<&2, Sx.Wasm.Value>}
  {==}

def canon.same(+w: Nat, +x: U32, +y: U32,
  +hx: {Nat.is_lt(U32.to_nat(x), 2n+w) == True{} : Bool},
  +hy: {Nat.is_lt(U32.to_nat(y), 2n+w) == True{} : Bool}) ->
  {Ex.Wasm.is_same(Ar.Count(2n+w, 0n), x, y) == U32.is_eq(x, y) : Bool}:
  +ex: {Ex.Wasm.at(U32, Ar.Count(2n+w, 0n), x) == Some{x} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Ex.Wasm.at(U32, Ar.Count(2n+w, 0n), x), List.get(&2, U32, Ar.Count(2n+w, 0n), U32.to_nat(x)), Some{x},
      at.get(U32, Ar.Count(2n+w, 0n), x),
      Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Ar.Count(2n+w, 0n), U32.to_nat(x)), Some{U32.from_nat(Nat.add(U32.to_nat(x), 0n))}, Some{x},
        Ar.count.get(2n+w, U32.to_nat(x), 0n, hx),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.from_nat(Nat.add(U32.to_nat(x), 0n)), x,
          Equal.trans(U32, U32.from_nat(Nat.add(U32.to_nat(x), 0n)), U32.from_nat(U32.to_nat(x)), x,
            Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.add(U32.to_nat(x), 0n), U32.to_nat(x), K.add.zero(U32.to_nat(x))),
            Op.u32.from_to_nat(x)))))
  +ey: {Ex.Wasm.at(U32, Ar.Count(2n+w, 0n), y) == Some{y} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Ex.Wasm.at(U32, Ar.Count(2n+w, 0n), y), List.get(&2, U32, Ar.Count(2n+w, 0n), U32.to_nat(y)), Some{y},
      at.get(U32, Ar.Count(2n+w, 0n), y),
      Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Ar.Count(2n+w, 0n), U32.to_nat(y)), Some{U32.from_nat(Nat.add(U32.to_nat(y), 0n))}, Some{y},
        Ar.count.get(2n+w, U32.to_nat(y), 0n, hy),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.from_nat(Nat.add(U32.to_nat(y), 0n)), y,
          Equal.trans(U32, U32.from_nat(Nat.add(U32.to_nat(y), 0n)), U32.from_nat(U32.to_nat(y)), y,
            Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.add(U32.to_nat(y), 0n), U32.to_nat(y), K.add.zero(U32.to_nat(y))),
            Op.u32.from_to_nat(y)))))
  %Equal.sym(Maybe<&2, U32>, Ex.Wasm.at(U32, Ar.Count(2n+w, 0n), x), Some{x}, ex) :
    {Ex.Wasm.is_same.of(_, Ex.Wasm.at(U32, Ar.Count(2n+w, 0n), y)) == U32.is_eq(x, y) : Bool}
  %Equal.sym(Maybe<&2, U32>, Ex.Wasm.at(U32, Ar.Count(2n+w, 0n), y), Some{y}, ey) :
    {Ex.Wasm.is_same.of(Some{x}, _) == U32.is_eq(x, y) : Bool}
  {==}

def body.t_out.of_ps(b: Em.Body, hps: {Sl.Body.ps_ok(b) == True{} : Bool}) ->
  {Xe.Body.t_out(b) == Wd.Body.t(b) : U32}:
  match b hps:
    case Em.Body{+t, _, +xs} hp0:
      %Equal.sym(Bool, U32.is_lt(Ob.Depth.ps(Ob.Code.depth(xs, Ob.Depth{0, 0, 0})), 2147483648), True{}, hp0) :
        {Ob.If.u32(_, u => t, u => 4294967295) == t : U32}
      {==}

def slot.t_out_eq(s: Sl.Slot, +n: Nu.Nums, +cn: V.Cn, hi: Wd.SlotInv(s, n, cn)) ->
  {Lb.Slot.t_out(s) == Wd.Body.t(Sl.Slot.body(s)) : U32}:
  match s hi:
    case Sl.Slot.empty{} _: {==}
    case Sl.Slot.fun{+d} p: (hp, _) = p; body.t_out.of_ps(Em.Fun.put(d), hp)
    case Sl.Slot.alloc{} p: (hp, _) = p; body.t_out.of_ps(Sl.Slot.body(Sl.Slot.alloc{}), hp)
    case Sl.Slot.run{} p: (hp, _) = p; body.t_out.of_ps(Sl.Slot.body(Sl.Slot.run{}), hp)
    case Sl.Slot.save{} p: (hp, _) = p; body.t_out.of_ps(Sl.Slot.body(Sl.Slot.save{}), hp)
    case Sl.Slot.load{} p: (hp, _) = p; body.t_out.of_ps(Sl.Slot.body(Sl.Slot.load{}), hp)

# ---------------------------------------------------------------------------
# 1.4. stack_split_args & prologue.locals_match
# ---------------------------------------------------------------------------

def u32.from_nat.add(+a: Nat, +b: Nat) ->
  {U32.from_nat(Nat.add(a, b)) == U32.add(U32.from_nat(a), U32.from_nat(b)) : U32}:
  %Equal.sym(U32, U32.from_nat(Nat.add(a, b)), U32{N.from(32n, Nat.add(a, b))}, N.u32.from(Nat.add(a, b))) :
    {_ == U32.add(U32.from_nat(a), U32.from_nat(b)) : U32}
  %Equal.sym(U32, U32.from_nat(a), U32{N.from(32n, a)}, N.u32.from(a)) :
    {U32{N.from(32n, Nat.add(a, b))} == U32.add(_, U32.from_nat(b)) : U32}
  %Equal.sym(U32, U32.from_nat(b), U32{N.from(32n, b)}, N.u32.from(b)) :
    {U32{N.from(32n, Nat.add(a, b))} == U32.add(U32{N.from(32n, a)}, _) : U32}
  Equal.cong(Word(32n), U32, z => U32{z}, N.from(32n, Nat.add(a, b)), Word.add(32n, N.from(32n, a), N.from(32n, b)),
    Equal.sym(Word(32n), Word.add(32n, N.from(32n, a), N.from(32n, b)), N.from(32n, Nat.add(a, b)), N.add(a, b, 32n)))

def u32.add_zero(+a: U32) -> {U32.add(a, 0) == a : U32}:
  +e0 = Op.u32.from_to_nat(a)
  %e0 : {U32.add(_, 0) == _ : U32}
  Equal.trans(U32, U32.add(U32.from_nat(U32.to_nat(a)), 0), U32.from_nat(Nat.add(U32.to_nat(a), 0n)), U32.from_nat(U32.to_nat(a)),
    Equal.sym(U32, U32.from_nat(Nat.add(U32.to_nat(a), 0n)), U32.add(U32.from_nat(U32.to_nat(a)), 0), u32.from_nat.add(U32.to_nat(a), 0n)),
    Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.add(U32.to_nat(a), 0n), U32.to_nat(a), K.add.zero(U32.to_nat(a))))

def u32.inc.from_nat(+n: Nat) -> {U32.inc(U32.from_nat(n)) == U32.from_nat(1n+n) : U32}:
  %Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)) : {U32.inc(_) == U32.from_nat(1n+n) : U32}
  %Equal.sym(U32, U32.from_nat(1n+n), U32{Word.inc(32n, N.from(32n, n))}, N.u32.from(1n+n)) : {U32{Word.inc(32n, N.from(32n, n))} == _ : U32}
  {==}

def u32.add.inc_shift(+i: U32, +m: Nat) ->
  {U32.add(U32.inc(i), U32.from_nat(m)) == U32.add(i, U32.from_nat(1n+m)) : U32}:
  +e0 = Op.u32.from_to_nat(i)
  %e0 : {U32.add(U32.inc(_), U32.from_nat(m)) == U32.add(_, U32.from_nat(1n+m)) : U32}
  %Equal.sym(U32, U32.inc(U32.from_nat(U32.to_nat(i))), U32.from_nat(1n+U32.to_nat(i)), u32.inc.from_nat(U32.to_nat(i))) :
    {U32.add(_, U32.from_nat(m)) == U32.add(U32.from_nat(U32.to_nat(i)), U32.from_nat(1n+m)) : U32}
  Equal.trans(U32, U32.add(U32.from_nat(1n+U32.to_nat(i)), U32.from_nat(m)), U32.from_nat(Nat.add(1n+U32.to_nat(i), m)),
    U32.add(U32.from_nat(U32.to_nat(i)), U32.from_nat(1n+m)),
    Equal.sym(U32, U32.from_nat(Nat.add(1n+U32.to_nat(i), m)), U32.add(U32.from_nat(1n+U32.to_nat(i)), U32.from_nat(m)), u32.from_nat.add(1n+U32.to_nat(i), m)),
    Equal.trans(U32, U32.from_nat(Nat.add(1n+U32.to_nat(i), m)), U32.from_nat(Nat.add(U32.to_nat(i), 1n+m)),
      U32.add(U32.from_nat(U32.to_nat(i)), U32.from_nat(1n+m)),
      Equal.cong(Nat, U32, z => U32.from_nat(z), 1n+Nat.add(U32.to_nat(i), m), Nat.add(U32.to_nat(i), 1n+m), Equal.sym(Nat, Nat.add(U32.to_nat(i), 1n+m), 1n+Nat.add(U32.to_nat(i), m), K.add.succ(U32.to_nat(i), m))),
      u32.from_nat.add(U32.to_nat(i), 1n+m)))

def take.zero(xs: Vals()) -> {List.take(&2, Sx.Wasm.Value, xs, 0n) == Nil{} : Vals()}:
  match xs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def drop.zero(xs: Vals()) -> {List.drop(&2, Sx.Wasm.Value, xs, 0n) == xs : Vals()}:
  match xs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def shift_args.snoc(vs: Vals(), +rs: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx,
  +base: U32, +i: U32, +v: Sx.Wasm.Value,
  hs: Ca.ShiftArgs(rs, xb, rbp, ctx, base, i, vs),
  hv: {Iv.SlotVal(rs, xb, rbp, ctx, U32.add(base, U32.add(i, U32.from_nat(List.length(&2, Sx.Wasm.Value, vs))))) == St.Val64(v) : Word(64n)}) ->
  Ca.ShiftArgs(rs, xb, rbp, ctx, base, i, K.app(Sx.Wasm.Value, vs, [v])):
  match vs hs hv:
    case Nil{} _ hv0:
      (%u32.add_zero(i) : {Iv.SlotVal(rs, xb, rbp, ctx, U32.add(base, _)) == St.Val64(v) : Word(64n)}; hv0, Unit{})
    case Con{+x, +rest} p hv0:
      (hx, hr) = p
      +e_add: {U32.add(U32.inc(i), U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))) == U32.add(i, U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest))) : U32} =
        u32.add.inc_shift(i, List.length(&2, Sx.Wasm.Value, rest))
      (hx, shift_args.snoc(rest, rs, xb, rbp, ctx, base, U32.inc(i), v, hr,
        (%Equal.sym(U32, U32.add(U32.inc(i), U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))), U32.add(i, U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest))), e_add) :
          {Iv.SlotVal(rs, xb, rbp, ctx, U32.add(base, _)) == St.Val64(v) : Word(64n)}; hv0)))

def all_typed.snoc(vs: Vals(), +v: Sx.Wasm.Value, +tv: Bool,
  hvs: Xs.AllTyped(vs, tv), hv: Wd.ValTyped(v, tv)) ->
  Xs.AllTyped(K.app(Sx.Wasm.Value, vs, [v]), tv):
  match vs hvs:
    case Nil{} _: (hv, Unit{})
    case Con{_, +rest} p:
      (h0, hr) = p
      (h0, all_typed.snoc(rest, v, tv, hr, hv))

def all_typed.app(xs: Vals(), +ys: Vals(), +tv: Bool, hx: Xs.AllTyped(xs, tv), hy: Xs.AllTyped(ys, tv)) ->
  Xs.AllTyped(K.app(Sx.Wasm.Value, xs, ys), tv):
  match xs hx:
    case Nil{} _: hy
    case Con{_, +rest} p:
      (h0, hr) = p
      (h0, all_typed.app(rest, ys, tv, hr, hy))

def split_args.raw_res(+rs: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, +base: U32, +tv: Bool, +stk: Vals(), +p: Nat, +vs_rest: List<&2, Bool>) -> Data:
  +args = List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, p))
  +stk_rest = List.drop(&2, Sx.Wasm.Value, stk, p)
  K.P2({List.length(&2, Sx.Wasm.Value, args) == p : Nat},
  K.P2({List.length(&2, Sx.Wasm.Value, stk_rest) == U32.to_nat(base) : Nat},
  K.P2(Iv.StackRel(rs, xb, rbp, ctx, stk_rest),
  K.P2(Wd.StackTyped(stk_rest, vs_rest),
  K.P2(Xs.AllTyped(args, tv),
       Ca.ShiftArgs(rs, xb, rbp, ctx, base, 0, args))))))

def nat.pred(x: Nat) -> Nat:
  match x:
    case 0n: 0n
    case 1n+p: p

def p2.use(-A: Data, -B: Data, -R: Type, p: K.P2(A, B), k: @+a: A -> B -> R) -> R:
  (+a, b) = p
  k(a, b)

def split_args.raw.use(-R: Type, +rs: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, +base: U32, +tv: Bool, +stk: Vals(), +p: Nat, +vs_rest: List<&2, Bool>,
  res: split_args.raw_res(rs, xb, rbp, ctx, base, tv, stk, p, vs_rest),
  k: @+h1: {List.length(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, p))) == p : Nat} ->
     {List.length(&2, Sx.Wasm.Value, List.drop(&2, Sx.Wasm.Value, stk, p)) == U32.to_nat(base) : Nat} ->
     Iv.StackRel(rs, xb, rbp, ctx, List.drop(&2, Sx.Wasm.Value, stk, p)) ->
     Wd.StackTyped(List.drop(&2, Sx.Wasm.Value, stk, p), vs_rest) ->
     Xs.AllTyped(List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, p)), tv) ->
     Ca.ShiftArgs(rs, xb, rbp, ctx, base, 0, List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, p))) -> R) -> R:
  +args = List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, p))
  +sr = List.drop(&2, Sx.Wasm.Value, stk, p)
  p2.use({List.length(&2, Sx.Wasm.Value, args) == p : Nat},
    K.P2({List.length(&2, Sx.Wasm.Value, sr) == U32.to_nat(base) : Nat}, K.P2(Iv.StackRel(rs, xb, rbp, ctx, sr), K.P2(Wd.StackTyped(sr, vs_rest), K.P2(Xs.AllTyped(args, tv), Ca.ShiftArgs(rs, xb, rbp, ctx, base, 0, args))))),
    R, res, +h1 => r1 =>
    p2.use({List.length(&2, Sx.Wasm.Value, sr) == U32.to_nat(base) : Nat},
      K.P2(Iv.StackRel(rs, xb, rbp, ctx, sr), K.P2(Wd.StackTyped(sr, vs_rest), K.P2(Xs.AllTyped(args, tv), Ca.ShiftArgs(rs, xb, rbp, ctx, base, 0, args)))),
      R, r1, +h2 => r2 =>
      p2.use(Iv.StackRel(rs, xb, rbp, ctx, sr),
        K.P2(Wd.StackTyped(sr, vs_rest), K.P2(Xs.AllTyped(args, tv), Ca.ShiftArgs(rs, xb, rbp, ctx, base, 0, args))),
        R, r2, +h3 => r3 =>
        p2.use(Wd.StackTyped(sr, vs_rest),
          K.P2(Xs.AllTyped(args, tv), Ca.ShiftArgs(rs, xb, rbp, ctx, base, 0, args)),
          R, r3, +h4 => r4 =>
          p2.use(Xs.AllTyped(args, tv), Ca.ShiftArgs(rs, xb, rbp, ctx, base, 0, args),
            R, r4, +h5 => h6 => k(h1, h2, h3, h4, h5, h6))))))

def split_args.raw(p: Nat, +tv: Bool, stk: Vals(), vs: List<&2, Bool>, +vs_rest: List<&2, Bool>,
  +rs: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, +base: U32,
  +hfit_stk: {N.fits(32n, List.length(&2, Sx.Wasm.Value, stk)) == True{} : Bool},
  +ebase: {List.length(&2, Sx.Wasm.Value, stk) == Nat.add(p, U32.to_nat(base)) : Nat},
  +hpops: {V.Pops(p, tv, vs) == Some{vs_rest} : Maybe<&2, List<&2, Bool>>},
  hsr: Iv.StackRel(rs, xb, rbp, ctx, stk),
  hst: Wd.StackTyped(stk, vs)) ->
  split_args.raw_res(rs, xb, rbp, ctx, base, tv, stk, p, vs_rest):
  match p stk vs hfit_stk ebase hpops hsr hst:
    case 0n +stk0 +vs0 _ eb0 hp0 hsr0 hst0:
      +evs: {vs0 == vs_rest : List<&2, Bool>} = K.some.inj(List<&2, Bool>, vs0, vs_rest, hp0)
      %Equal.sym(Vals(), List.take(&2, Sx.Wasm.Value, stk0, 0n), Nil{}, take.zero(stk0)) :
        K.P2({List.length(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, _)) == 0n : Nat},
        K.P2({List.length(&2, Sx.Wasm.Value, List.drop(&2, Sx.Wasm.Value, stk0, 0n)) == U32.to_nat(base) : Nat},
        K.P2(Iv.StackRel(rs, xb, rbp, ctx, List.drop(&2, Sx.Wasm.Value, stk0, 0n)),
        K.P2(Wd.StackTyped(List.drop(&2, Sx.Wasm.Value, stk0, 0n), vs_rest),
        K.P2(Xs.AllTyped(List.reverse(&2, Sx.Wasm.Value, _), tv),
             Ca.ShiftArgs(rs, xb, rbp, ctx, base, 0, List.reverse(&2, Sx.Wasm.Value, _)))))))
      %Equal.sym(Vals(), List.drop(&2, Sx.Wasm.Value, stk0, 0n), stk0, drop.zero(stk0)) :
        K.P2({0n == 0n : Nat},
        K.P2({List.length(&2, Sx.Wasm.Value, _) == U32.to_nat(base) : Nat},
        K.P2(Iv.StackRel(rs, xb, rbp, ctx, _),
        K.P2(Wd.StackTyped(_, vs_rest),
        K.P2(Unit, Unit)))))
      ({==}, (eb0, (hsr0, ((%evs : Wd.StackTyped(stk0, _); hst0), (Unit{}, Unit{})))))
    case 1n++q Nil{} Nil{} _ _ hp0 _ _:
      K.none.some(List<&2, Bool>, split_args.raw_res(rs, xb, rbp, ctx, base, tv, Nil{}, 1n+q, vs_rest), vs_rest, hp0)
    case 1n++q Nil{} Con{_, _} _ _ _ _ e:
      Empty.absurd(split_args.raw_res(rs, xb, rbp, ctx, base, tv, Nil{}, 1n+q, vs_rest), e)
    case 1n++q Con{+v, +srest} Nil{} _ _ _ _ e:
      Empty.absurd(split_args.raw_res(rs, xb, rbp, ctx, base, tv, Con{v, srest}, 1n+q, vs_rest), e)
    case 1n++q Con{+v, +srest} Con{+b, +vr} hf0 eb0 hp0 hsr0 hst0:
      (+hv_slot, hsr_r) = hsr0
      (+hv_b, hst_r) = hst0
      +eb_same: {V.same(b, tv) == True{} : Bool} = pops.if.ok(V.same(b, tv), V.Pops(q, tv, vr), vs_rest, hp0)
      +hp_r: {V.Pops(q, tv, vr) == Some{vs_rest} : Maybe<&2, List<&2, Bool>>} = pops.if.r(V.same(b, tv), V.Pops(q, tv, vr), vs_rest, hp0)
      +eb_eq: {b == tv : Bool} = V.same.eq(b, tv, eb_same)
      +hv_tv: Wd.ValTyped(v, tv) = (%eb_eq : Wd.ValTyped(v, _); hv_b)
      +eb_r: {List.length(&2, Sx.Wasm.Value, srest) == Nat.add(q, U32.to_nat(base)) : Nat} =
        Equal.cong(Nat, Nat, z => nat.pred(z), 1n+List.length(&2, Sx.Wasm.Value, srest), 1n+Nat.add(q, U32.to_nat(base)), eb0)
      +hf_r: {N.fits(32n, List.length(&2, Sx.Wasm.Value, srest)) == True{} : Bool} = N.fits.pred(32n, List.length(&2, Sx.Wasm.Value, srest), hf0)
      +args_q = List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, srest, q))
      +stk_r = List.drop(&2, Sx.Wasm.Value, srest, q)
      split_args.raw.use(split_args.raw_res(rs, xb, rbp, ctx, base, tv, Con{v, srest}, 1n+q, vs_rest),
        rs, xb, rbp, ctx, base, tv, srest, q, vs_rest,
        split_args.raw(q, tv, srest, vr, vs_rest, rs, xb, rbp, ctx, base, hf_r, eb_r, hp_r, hsr_r, hst_r),
        +elen_q => eb_sr => hsr_end => hst_end => hat_q => hsh_q =>
          +erev: {K.app(Sx.Wasm.Value, args_q, [v]) == List.reverse(&2, Sx.Wasm.Value, Con{v, List.take(&2, Sx.Wasm.Value, srest, q)}) : Vals()} =
            K.rev.app(Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, srest, q), Nil{}, [v])
          +elen_app: {List.length(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, args_q, [v])) == 1n+q : Nat} =
            Equal.trans(Nat, List.length(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, args_q, [v])), Nat.add(List.length(&2, Sx.Wasm.Value, args_q), 1n), 1n+q,
              K.len.app(Sx.Wasm.Value, args_q, [v]),
              Equal.trans(Nat, Nat.add(List.length(&2, Sx.Wasm.Value, args_q), 1n), Nat.add(q, 1n), 1n+q,
                Equal.cong(Nat, Nat, z => Nat.add(z, 1n), List.length(&2, Sx.Wasm.Value, args_q), q, elen_q), K.add.comm(q, 1n)))
          +eslot: {U32.from_nat(List.length(&2, Sx.Wasm.Value, srest)) == U32.add(base, U32.add(0, U32.from_nat(List.length(&2, Sx.Wasm.Value, args_q)))) : U32} =
            Equal.trans(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, srest)), U32.from_nat(Nat.add(U32.to_nat(base), q)),
              U32.add(base, U32.add(0, U32.from_nat(List.length(&2, Sx.Wasm.Value, args_q)))),
              Equal.cong(Nat, U32, z => U32.from_nat(z), List.length(&2, Sx.Wasm.Value, srest), Nat.add(U32.to_nat(base), q),
                Equal.trans(Nat, List.length(&2, Sx.Wasm.Value, srest), Nat.add(q, U32.to_nat(base)), Nat.add(U32.to_nat(base), q), eb_r, K.add.comm(q, U32.to_nat(base)))),
              Equal.trans(U32, U32.from_nat(Nat.add(U32.to_nat(base), q)), U32.add(U32.from_nat(U32.to_nat(base)), U32.from_nat(q)),
                U32.add(base, U32.add(0, U32.from_nat(List.length(&2, Sx.Wasm.Value, args_q)))),
                u32.from_nat.add(U32.to_nat(base), q),
                Equal.trans(U32, U32.add(U32.from_nat(U32.to_nat(base)), U32.from_nat(q)), U32.add(base, U32.from_nat(q)),
                  U32.add(base, U32.add(0, U32.from_nat(List.length(&2, Sx.Wasm.Value, args_q)))),
                  Equal.cong(U32, U32, z => U32.add(z, U32.from_nat(q)), U32.from_nat(U32.to_nat(base)), base, Op.u32.from_to_nat(base)),
                  Equal.cong(U32, U32, z => U32.add(base, z), U32.from_nat(q), U32.add(0, U32.from_nat(List.length(&2, Sx.Wasm.Value, args_q))),
                    Equal.trans(U32, U32.from_nat(q), U32.from_nat(List.length(&2, Sx.Wasm.Value, args_q)), U32.add(0, U32.from_nat(List.length(&2, Sx.Wasm.Value, args_q))),
                      Equal.cong(Nat, U32, z => U32.from_nat(z), q, List.length(&2, Sx.Wasm.Value, args_q), Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, args_q), q, elen_q)),
                      Equal.sym(U32, U32.add(0, U32.from_nat(List.length(&2, Sx.Wasm.Value, args_q))), U32.from_nat(List.length(&2, Sx.Wasm.Value, args_q)), Ca.u32.zero_add(U32.from_nat(List.length(&2, Sx.Wasm.Value, args_q)))))))))
          +hsh_app = shift_args.snoc(args_q, rs, xb, rbp, ctx, base, 0, v, hsh_q,
            (%eslot : {Iv.SlotVal(rs, xb, rbp, ctx, _) == St.Val64(v) : Word(64n)}; hv_slot))
          %erev : K.P2({List.length(&2, Sx.Wasm.Value, _) == 1n+q : Nat}, K.P2({List.length(&2, Sx.Wasm.Value, stk_r) == U32.to_nat(base) : Nat}, K.P2(Iv.StackRel(rs, xb, rbp, ctx, stk_r), K.P2(Wd.StackTyped(stk_r, vs_rest), K.P2(Xs.AllTyped(_, tv), Ca.ShiftArgs(rs, xb, rbp, ctx, base, 0, _))))))
          (elen_app, (eb_sr, (hsr_end, (hst_end, (all_typed.snoc(args_q, v, tv, hat_q, hv_tv), hsh_app))))))

# --- Section 1.4b: split8, OverFit, ShiftSpillFit, SpillArgs, RegArgs, Prologue LocalsMatch ---

def take_drop.app(n: Nat, xs: Vals()) ->
  {K.app(Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, xs, n), List.drop(&2, Sx.Wasm.Value, xs, n)) == xs : Vals()}:
  match n xs:
    case 0n Nil{}: {==}
    case 0n Con{_, _}: {==}
    case 1n+_ Nil{}: {==}
    case 1n+q Con{+v, +rest}:
      Equal.cong(Vals(), Vals(), z => Con{v, z},
        K.app(Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, rest, q), List.drop(&2, Sx.Wasm.Value, rest, q)),
        rest, take_drop.app(q, rest))

def take.len(n: Nat, xs: Vals()) ->
  {List.length(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, xs, n)) == Nat.min(List.length(&2, Sx.Wasm.Value, xs), n) : Nat}:
  match n xs:
    case 0n Nil{}: {==}
    case 0n Con{_, _}: {==}
    case 1n+_ Nil{}: {==}
    case 1n+q Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z,
        List.length(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, rest, q)),
        Nat.min(List.length(&2, Sx.Wasm.Value, rest), q), take.len(q, rest))

def drop.len(n: Nat, xs: Vals()) ->
  {List.length(&2, Sx.Wasm.Value, List.drop(&2, Sx.Wasm.Value, xs, n)) == Nat.sub(List.length(&2, Sx.Wasm.Value, xs), n) : Nat}:
  match n xs:
    case 0n Nil{}: {==}
    case 0n Con{_, _}: {==}
    case 1n+_ Nil{}: {==}
    case 1n+q Con{_, +rest}: drop.len(q, rest)

def drop.nil_of_le(n: Nat, xs: Vals(), h: {Nat.is_le(List.length(&2, Sx.Wasm.Value, xs), n) == True{} : Bool}) ->
  {List.drop(&2, Sx.Wasm.Value, xs, n) == Nil{} : Vals()}:
  match n xs h:
    case 0n Nil{} _: {==}
    case 0n Con{+v, +rest} h0: K.ff({Con{v, rest} == Nil{} : Vals()}, h0)
    case 1n+_ Nil{} _: {==}
    case 1n+q Con{_, +rest} h0: drop.nil_of_le(q, rest, h0)

def nat.min.l(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.min(a, b) == a : Nat}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+_ _: {==}
    case 1n+p 0n h0: K.ff({0n == 1n+p : Nat}, h0)
    case 1n+p 1n+q h0: Equal.cong(Nat, Nat, z => 1n+z, Nat.min(p, q), p, nat.min.l(p, q, h0))

def nat.min.r(a: Nat, b: Nat, h: {Nat.is_le(b, a) == True{} : Bool}) -> {Nat.min(a, b) == b : Nat}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+q h0: K.ff({0n == 1n+q : Nat}, h0)
    case 1n+_ 0n _: {==}
    case 1n+p 1n+q h0: Equal.cong(Nat, Nat, z => 1n+z, Nat.min(p, q), q, nat.min.r(p, q, h0))

def nat.min.le_r(a: Nat, b: Nat) -> {Nat.is_le(Nat.min(a, b), b) == True{} : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: nat.min.le_r(p, q)

def u32.min.to_nat.go(lt: Bool, +x: Word(32n), +y: Word(32n),
  +e: {U32.is_lt(U32{x}, U32{y}) == lt : Bool}) ->
  {U32.to_nat(U32.min(U32{x}, U32{y})) == Nat.min(U32.to_nat(U32{x}), U32.to_nat(U32{y})) : Nat}:
  match lt e:
    case True{} e0:
      +eb_nat: {Nat.is_lt(U32.to_nat(U32{x}), U32.to_nat(U32{y})) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32{x}), U32.to_nat(U32{y})), U32.is_lt(U32{x}, U32{y}), True{},
          Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), Nat.is_lt(U32.to_nat(U32{x}), U32.to_nat(U32{y})), Wd.u32.lt.to_nat_eq(U32{x}, U32{y})), e0)
      +hle: {Nat.is_le(U32.to_nat(U32{x}), U32.to_nat(U32{y})) == True{} : Bool} = Ct.nat.lt.to_le(U32.to_nat(U32{x}), U32.to_nat(U32{y}), eb_nat)
      %Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), True{}, e0) : {U32.to_nat(Bool.pick(U32, _, U32{x}, U32{y})) == Nat.min(U32.to_nat(U32{x}), U32.to_nat(U32{y})) : Nat}
      Equal.sym(Nat, Nat.min(U32.to_nat(U32{x}), U32.to_nat(U32{y})), U32.to_nat(U32{x}), nat.min.l(U32.to_nat(U32{x}), U32.to_nat(U32{y}), hle))
    case False{} e0:
      +hle: {Nat.is_le(U32.to_nat(U32{y}), U32.to_nat(U32{x})) == True{} : Bool} =
        (%Wd.u32.le.to_nat_eq(U32{y}, U32{x}) : {_ == True{} : Bool}; Op.u32.not_lt.le.go(U32.cmp(U32{x}, U32{y}), U32{x}, U32{y}, {==}, e0))
      %Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), False{}, e0) : {U32.to_nat(Bool.pick(U32, _, U32{x}, U32{y})) == Nat.min(U32.to_nat(U32{x}), U32.to_nat(U32{y})) : Nat}
      Equal.sym(Nat, Nat.min(U32.to_nat(U32{x}), U32.to_nat(U32{y})), U32.to_nat(U32{y}), nat.min.r(U32.to_nat(U32{x}), U32.to_nat(U32{y}), hle))

def u32.min.to_nat(a: U32, b: U32) -> {U32.to_nat(U32.min(a, b)) == Nat.min(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match a b:
    case U32{+x} U32{+y}: u32.min.to_nat.go(U32.is_lt(U32{x}, U32{y}), x, y, {==})

def split8.reg_len(+args: Vals(), +k: U32, +ek: {List.length(&2, Sx.Wasm.Value, args) == U32.to_nat(k) : Nat}) ->
  {List.length(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, args, 8n)) == U32.to_nat(U32.min(k, 8)) : Nat}:
  Equal.trans(Nat, List.length(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, args, 8n)),
    Nat.min(List.length(&2, Sx.Wasm.Value, args), 8n), U32.to_nat(U32.min(k, 8)),
    take.len(8n, args),
    Equal.trans(Nat, Nat.min(List.length(&2, Sx.Wasm.Value, args), 8n), Nat.min(U32.to_nat(k), 8n), U32.to_nat(U32.min(k, 8)),
      Equal.cong(Nat, Nat, z => Nat.min(z, 8n), List.length(&2, Sx.Wasm.Value, args), U32.to_nat(k), ek),
      Equal.sym(Nat, U32.to_nat(U32.min(k, 8)), Nat.min(U32.to_nat(k), 8n), u32.min.to_nat(k, 8))))

def split8.over_len.if(gt8: Bool, +args: Vals(), +k: U32,
  +egt: {U32.is_lt(8, k) == gt8 : Bool},
  +ek: {List.length(&2, Sx.Wasm.Value, args) == U32.to_nat(k) : Nat}) ->
  Bool.pick(Data, gt8, {List.length(&2, Sx.Wasm.Value, List.drop(&2, Sx.Wasm.Value, args, 8n)) == U32.to_nat(U32.sub(k, 8)) : Nat},
                       {List.drop(&2, Sx.Wasm.Value, args, 8n) == Nil{} : Vals()}):
  match gt8 egt:
    case True{} e0:
      +h8k: {Nat.is_le(8n, U32.to_nat(k)) == True{} : Bool} =
        Ct.nat.lt.to_le(8n, U32.to_nat(k), (%Wd.u32.lt.to_nat_eq(8, k) : {_ == True{} : Bool}; e0))
      Equal.trans(Nat, List.length(&2, Sx.Wasm.Value, List.drop(&2, Sx.Wasm.Value, args, 8n)),
        Nat.sub(List.length(&2, Sx.Wasm.Value, args), 8n), U32.to_nat(U32.sub(k, 8)),
        drop.len(8n, args),
        Equal.trans(Nat, Nat.sub(List.length(&2, Sx.Wasm.Value, args), 8n), Nat.sub(U32.to_nat(k), 8n), U32.to_nat(U32.sub(k, 8)),
          Equal.cong(Nat, Nat, z => Nat.sub(z, 8n), List.length(&2, Sx.Wasm.Value, args), U32.to_nat(k), ek),
          Equal.sym(Nat, U32.to_nat(U32.sub(k, 8)), Nat.sub(U32.to_nat(k), 8n), Op.u32.sub.to_nat(k, 8, h8k))))
    case False{} e0:
      +hk8: {U32.is_le(k, 8) == True{} : Bool} = Op.u32.not_lt.le.go(U32.cmp(8, k), 8, k, {==}, e0)
      +hlen8: {Nat.is_le(List.length(&2, Sx.Wasm.Value, args), 8n) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, args), U32.to_nat(k), ek) : {Nat.is_le(_, 8n) == True{} : Bool};
         (%Wd.u32.le.to_nat_eq(k, 8) : {_ == True{} : Bool}; hk8))
      drop.nil_of_le(8n, args, hlen8)

def split8.over_len(+args: Vals(), +k: U32, +ek: {List.length(&2, Sx.Wasm.Value, args) == U32.to_nat(k) : Nat}) ->
  Bool.pick(Data, U32.is_lt(8, k), {List.length(&2, Sx.Wasm.Value, List.drop(&2, Sx.Wasm.Value, args, 8n)) == U32.to_nat(U32.sub(k, 8)) : Nat},
                                   {List.drop(&2, Sx.Wasm.Value, args, 8n) == Nil{} : Vals()}):
  split8.over_len.if(U32.is_lt(8, k), args, k, {==}, ek)

def split8.reg_len8.if(gt8: Bool, +args: Vals(), +k: U32,
  +egt: {U32.is_lt(8, k) == gt8 : Bool},
  +ek: {List.length(&2, Sx.Wasm.Value, args) == U32.to_nat(k) : Nat}) ->
  Bool.pick(Data, gt8, {U32.from_nat(List.length(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, args, 8n))) == 8 : U32}, Unit):
  match gt8 egt:
    case False{} _: Unit{}
    case True{} e0:
      +h8k: {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, args)) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, args), U32.to_nat(k), ek) : {Nat.is_le(8n, _) == True{} : Bool};
         Ct.nat.lt.to_le(8n, U32.to_nat(k), (%Wd.u32.lt.to_nat_eq(8, k) : {_ == True{} : Bool}; e0)))
      +elen: {List.length(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, args, 8n)) == 8n : Nat} =
        Equal.trans(Nat, List.length(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, args, 8n)),
          Nat.min(List.length(&2, Sx.Wasm.Value, args), 8n), 8n,
          take.len(8n, args), nat.min.r(List.length(&2, Sx.Wasm.Value, args), 8n, h8k))
      Equal.cong(Nat, U32, z => U32.from_nat(z), List.length(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, args, 8n)), 8n, elen)

def split8.reg_len8(+args: Vals(), +k: U32, +ek: {List.length(&2, Sx.Wasm.Value, args) == U32.to_nat(k) : Nat}) ->
  Bool.pick(Data, U32.is_lt(8, k), {U32.from_nat(List.length(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, args, 8n))) == 8 : U32}, Unit):
  split8.reg_len8.if(U32.is_lt(8, k), args, k, {==}, ek)

# Pure binary U32 arithmetic helpers (no big Nat literals!)
def u32.add1_eq_inc(+x: U32) -> {U32.add(x, 1) == U32.inc(x) : U32}:
  +e0 = Op.u32.from_to_nat(x)
  %e0 : {U32.add(_, 1) == U32.inc(_) : U32}
  Equal.trans(U32, U32.add(U32.from_nat(U32.to_nat(x)), 1), U32.from_nat(Nat.add(U32.to_nat(x), 1n)), U32.inc(U32.from_nat(U32.to_nat(x))),
    Equal.sym(U32, U32.from_nat(Nat.add(U32.to_nat(x), 1n)), U32.add(U32.from_nat(U32.to_nat(x)), 1), u32.from_nat.add(U32.to_nat(x), 1n)),
    Equal.trans(U32, U32.from_nat(Nat.add(U32.to_nat(x), 1n)), U32.from_nat(1n+U32.to_nat(x)), U32.inc(U32.from_nat(U32.to_nat(x))),
      Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.add(U32.to_nat(x), 1n), 1n+U32.to_nat(x), K.add.comm(U32.to_nat(x), 1n)),
      Equal.sym(U32, U32.inc(U32.from_nat(U32.to_nat(x))), U32.from_nat(1n+U32.to_nat(x)), u32.inc.from_nat(U32.to_nat(x)))))

def u32.add.comm(+a: U32, +b: U32) -> {U32.add(a, b) == U32.add(b, a) : U32}:
  %Op.u32.from_to_nat(a) : {U32.add(_, b) == U32.add(b, _) : U32}
  %Op.u32.from_to_nat(b) : {U32.add(U32.from_nat(U32.to_nat(a)), _) == U32.add(_, U32.from_nat(U32.to_nat(a))) : U32}
  Equal.trans(U32, U32.add(U32.from_nat(U32.to_nat(a)), U32.from_nat(U32.to_nat(b))), U32.from_nat(Nat.add(U32.to_nat(a), U32.to_nat(b))), U32.add(U32.from_nat(U32.to_nat(b)), U32.from_nat(U32.to_nat(a))),
    Equal.sym(U32, U32.from_nat(Nat.add(U32.to_nat(a), U32.to_nat(b))), U32.add(U32.from_nat(U32.to_nat(a)), U32.from_nat(U32.to_nat(b))), u32.from_nat.add(U32.to_nat(a), U32.to_nat(b))),
    Equal.trans(U32, U32.from_nat(Nat.add(U32.to_nat(a), U32.to_nat(b))), U32.from_nat(Nat.add(U32.to_nat(b), U32.to_nat(a))), U32.add(U32.from_nat(U32.to_nat(b)), U32.from_nat(U32.to_nat(a))),
      Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(U32.to_nat(b), U32.to_nat(a)), K.add.comm(U32.to_nat(a), U32.to_nat(b))),
      u32.from_nat.add(U32.to_nat(b), U32.to_nat(a))))

def u32.add.assoc(+a: U32, +b: U32, +c: U32) -> {U32.add(U32.add(a, b), c) == U32.add(a, U32.add(b, c)) : U32}:
  %Op.u32.from_to_nat(a) : {U32.add(U32.add(_, b), c) == U32.add(_, U32.add(b, c)) : U32}
  %Op.u32.from_to_nat(b) : {U32.add(U32.add(U32.from_nat(U32.to_nat(a)), _), c) == U32.add(U32.from_nat(U32.to_nat(a)), U32.add(_, c)) : U32}
  %Op.u32.from_to_nat(c) : {U32.add(U32.add(U32.from_nat(U32.to_nat(a)), U32.from_nat(U32.to_nat(b))), _) == U32.add(U32.from_nat(U32.to_nat(a)), U32.add(U32.from_nat(U32.to_nat(b)), _)) : U32}
  +na = U32.to_nat(a)
  +nb = U32.to_nat(b)
  +nc = U32.to_nat(c)
  +e1: {U32.add(U32.add(U32.from_nat(na), U32.from_nat(nb)), U32.from_nat(nc)) == U32.from_nat(Nat.add(Nat.add(na, nb), nc)) : U32} =
    Equal.trans(U32, U32.add(U32.add(U32.from_nat(na), U32.from_nat(nb)), U32.from_nat(nc)), U32.add(U32.from_nat(Nat.add(na, nb)), U32.from_nat(nc)), U32.from_nat(Nat.add(Nat.add(na, nb), nc)),
      Equal.cong(U32, U32, z => U32.add(z, U32.from_nat(nc)), U32.add(U32.from_nat(na), U32.from_nat(nb)), U32.from_nat(Nat.add(na, nb)), Equal.sym(U32, U32.from_nat(Nat.add(na, nb)), U32.add(U32.from_nat(na), U32.from_nat(nb)), u32.from_nat.add(na, nb))),
      Equal.sym(U32, U32.from_nat(Nat.add(Nat.add(na, nb), nc)), U32.add(U32.from_nat(Nat.add(na, nb)), U32.from_nat(nc)), u32.from_nat.add(Nat.add(na, nb), nc)))
  +e2: {U32.from_nat(Nat.add(na, Nat.add(nb, nc))) == U32.add(U32.from_nat(na), U32.add(U32.from_nat(nb), U32.from_nat(nc))) : U32} =
    Equal.trans(U32, U32.from_nat(Nat.add(na, Nat.add(nb, nc))), U32.add(U32.from_nat(na), U32.from_nat(Nat.add(nb, nc))), U32.add(U32.from_nat(na), U32.add(U32.from_nat(nb), U32.from_nat(nc))),
      u32.from_nat.add(na, Nat.add(nb, nc)),
      Equal.cong(U32, U32, z => U32.add(U32.from_nat(na), z), U32.from_nat(Nat.add(nb, nc)), U32.add(U32.from_nat(nb), U32.from_nat(nc)), u32.from_nat.add(nb, nc)))
  Equal.trans(U32, U32.add(U32.add(U32.from_nat(na), U32.from_nat(nb)), U32.from_nat(nc)), U32.from_nat(Nat.add(Nat.add(na, nb), nc)), U32.add(U32.from_nat(na), U32.add(U32.from_nat(nb), U32.from_nat(nc))), e1,
    Equal.trans(U32, U32.from_nat(Nat.add(Nat.add(na, nb), nc)), U32.from_nat(Nat.add(na, Nat.add(nb, nc))), U32.add(U32.from_nat(na), U32.add(U32.from_nat(nb), U32.from_nat(nc))),
      Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.add(Nat.add(na, nb), nc), Nat.add(na, Nat.add(nb, nc)), K.add.assoc(na, nb, nc)), e2))

def u32.add.fits_u32(+a: U32, +b: U32, hnc: {H.carry(a, b) == False{} : Bool}) ->
  {N.fits(32n, Nat.add(U32.to_nat(a), U32.to_nat(b))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(a), N.to(32n, H.bits(a)), Op.u32.to_nat.bits(a)) : {N.fits(32n, Nat.add(_, U32.to_nat(b))) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(b), N.to(32n, H.bits(b)), Op.u32.to_nat.bits(b)) : {N.fits(32n, Nat.add(N.to(32n, H.bits(a)), _)) == True{} : Bool}
  Op.u32.add.fits(a, b, hnc)

def u32.add.to_nat_u32(+a: U32, +b: U32, hnc: {H.carry(a, b) == False{} : Bool}) ->
  {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.add(a, b)), N.to(32n, H.bits(U32.add(a, b))), Op.u32.to_nat.bits(U32.add(a, b))) : {_ == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}
  %Equal.sym(Nat, U32.to_nat(a), N.to(32n, H.bits(a)), Op.u32.to_nat.bits(a)) : {N.to(32n, H.bits(U32.add(a, b))) == Nat.add(_, U32.to_nat(b)) : Nat}
  %Equal.sym(Nat, U32.to_nat(b), N.to(32n, H.bits(b)), Op.u32.to_nat.bits(b)) : {N.to(32n, H.bits(U32.add(a, b))) == Nat.add(N.to(32n, H.bits(a)), _) : Nat}
  Op.u32.add.to_nat(a, b, hnc)

def u32.fits.carry_u32(+a: U32, +b: U32, hfit: {N.fits(32n, Nat.add(U32.to_nat(a), U32.to_nat(b))) == True{} : Bool}) ->
  {H.carry(a, b) == False{} : Bool}:
  +hfit_b: {N.fits(32n, Nat.add(N.to(32n, H.bits(a)), N.to(32n, H.bits(b)))) == True{} : Bool} =
    (%Op.u32.to_nat.bits(a) : {N.fits(32n, Nat.add(_, N.to(32n, H.bits(b)))) == True{} : Bool};
     %Op.u32.to_nat.bits(b) : {N.fits(32n, Nat.add(U32.to_nat(a), _)) == True{} : Bool}; hfit)
  +h1 = U.carry(N.to(32n, H.bits(a)), N.to(32n, H.bits(b)), A.fits.to(32n, H.bits(a)), A.fits.to(32n, H.bits(b)))
  +h2: {H.carry(a, b) == Bool.not(N.fits(32n, Nat.add(N.to(32n, H.bits(a)), N.to(32n, H.bits(b))))) : Bool} =
    (%Op.u32.from_to(b) : {H.carry(a, _) == Bool.not(N.fits(32n, Nat.add(N.to(32n, H.bits(a)), N.to(32n, H.bits(b))))) : Bool};
     %Op.u32.from_to(a) : {H.carry(_, U.U(N.to(32n, H.bits(b)))) == Bool.not(N.fits(32n, Nat.add(N.to(32n, H.bits(a)), N.to(32n, H.bits(b))))) : Bool}; h1)
  %Equal.sym(Bool, H.carry(a, b), Bool.not(N.fits(32n, Nat.add(N.to(32n, H.bits(a)), N.to(32n, H.bits(b))))), h2) : {_ == False{} : Bool}
  %Equal.sym(Bool, N.fits(32n, Nat.add(N.to(32n, H.bits(a)), N.to(32n, H.bits(b)))), True{}, hfit_b) : {Bool.not(_) == False{} : Bool}
  {==}

def u32.carry.assoc(+a: U32, +b: U32, +c: U32,
  +hbc: {H.carry(b, c) == False{} : Bool},
  +habc: {H.carry(a, U32.add(b, c)) == False{} : Bool}) ->
  K.P2({H.carry(a, b) == False{} : Bool}, {H.carry(U32.add(a, b), c) == False{} : Bool}):
  +hb_le: {U32.is_le(b, U32.add(b, c)) == True{} : Bool} = Op.u32.ge.to_le(U32.add(b, c), b, XMm.u32.add.ge_l(b, c, hbc))
  +hab: {H.carry(a, b) == False{} : Bool} = Op.u32.carry.le(a, b, U32.add(b, c), hb_le, habc)
  +hfit_all: {N.fits(32n, Nat.add(U32.to_nat(a), U32.to_nat(U32.add(b, c)))) == True{} : Bool} =
    u32.add.fits_u32(a, U32.add(b, c), habc)
  +e_ab: {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat} = u32.add.to_nat_u32(a, b, hab)
  +e_bc: {U32.to_nat(U32.add(b, c)) == Nat.add(U32.to_nat(b), U32.to_nat(c)) : Nat} = u32.add.to_nat_u32(b, c, hbc)
  +e_sum: {Nat.add(U32.to_nat(U32.add(a, b)), U32.to_nat(c)) == Nat.add(U32.to_nat(a), U32.to_nat(U32.add(b, c))) : Nat} =
    Equal.trans(Nat, Nat.add(U32.to_nat(U32.add(a, b)), U32.to_nat(c)), Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(c)),
      Nat.add(U32.to_nat(a), U32.to_nat(U32.add(b, c))),
      Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(c)), U32.to_nat(U32.add(a, b)), Nat.add(U32.to_nat(a), U32.to_nat(b)), e_ab),
      Equal.trans(Nat, Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(c)), Nat.add(U32.to_nat(a), Nat.add(U32.to_nat(b), U32.to_nat(c))),
        Nat.add(U32.to_nat(a), U32.to_nat(U32.add(b, c))),
        K.add.assoc(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c)),
        Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(a), z), Nat.add(U32.to_nat(b), U32.to_nat(c)), U32.to_nat(U32.add(b, c)),
          Equal.sym(Nat, U32.to_nat(U32.add(b, c)), Nat.add(U32.to_nat(b), U32.to_nat(c)), e_bc))))
  +hfit_abc: {N.fits(32n, Nat.add(U32.to_nat(U32.add(a, b)), U32.to_nat(c))) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(U32.to_nat(U32.add(a, b)), U32.to_nat(c)), Nat.add(U32.to_nat(a), U32.to_nat(U32.add(b, c))), e_sum) : {N.fits(32n, _) == True{} : Bool}; hfit_all)
  +h_ab_c: {H.carry(U32.add(a, b), c) == False{} : Bool} = u32.fits.carry_u32(U32.add(a, b), c, hfit_abc)
  (hab, h_ab_c)

def u32.add.le_r(+a: U32, +b: U32, +c: U32,
  +hbc: {U32.is_le(b, c) == True{} : Bool},
  +hac: {H.carry(a, c) == False{} : Bool}) ->
  {U32.is_le(U32.add(a, b), U32.add(a, c)) == True{} : Bool}:
  +hab: {H.carry(a, b) == False{} : Bool} = Op.u32.carry.le(a, b, c, hbc, hac)
  %Equal.sym(Bool, U32.is_le(U32.add(a, b), U32.add(a, c)), Nat.is_le(U32.to_nat(U32.add(a, b)), U32.to_nat(U32.add(a, c))), Wd.u32.le.to_nat_eq(U32.add(a, b), U32.add(a, c))) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.add(a, b)), Nat.add(U32.to_nat(a), U32.to_nat(b)), u32.add.to_nat_u32(a, b, hab)) : {Nat.is_le(_, U32.to_nat(U32.add(a, c))) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.add(a, c)), Nat.add(U32.to_nat(a), U32.to_nat(c)), u32.add.to_nat_u32(a, c, hac)) : {Nat.is_le(Nat.add(U32.to_nat(a), U32.to_nat(b)), _) == True{} : Bool}
  K.le.mono(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), (%Wd.u32.le.to_nat_eq(b, c) : {_ == True{} : Bool}; hbc))

def locals_fit.of_u32(vs: Vals(), +idx: U32, +rem: U32, +lim: U32,
  +hlim: {U32.is_lt(lim, 4294967295) == True{} : Bool},
  +hnc: {H.carry(idx, rem) == False{} : Bool},
  +hle: {U32.is_le(U32.add(idx, rem), lim) == True{} : Bool},
  +elen: {List.length(&2, Sx.Wasm.Value, vs) == U32.to_nat(rem) : Nat}) ->
  Op.LocalsFit(idx, vs, lim):
  match vs elen:
    case Nil{} _: Unit{}
    case Con{_, +rest} el0:
      +hrem1: {Nat.is_le(1n, U32.to_nat(rem)) == True{} : Bool} = (%el0 : {Nat.is_le(1n, _) == True{} : Bool}; K.le.of_zero(List.length(&2, Sx.Wasm.Value, rest)))
      +rem1 = U32.sub(rem, 1)
      +erem1: {U32.to_nat(rem1) == List.length(&2, Sx.Wasm.Value, rest) : Nat} =
        Equal.trans(Nat, U32.to_nat(rem1), Nat.sub(U32.to_nat(rem), 1n), List.length(&2, Sx.Wasm.Value, rest),
          Op.u32.sub.to_nat(rem, 1, hrem1),
          Equal.trans(Nat, Nat.sub(U32.to_nat(rem), 1n), Nat.sub(1n+List.length(&2, Sx.Wasm.Value, rest), 1n), List.length(&2, Sx.Wasm.Value, rest),
            Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), U32.to_nat(rem), 1n+List.length(&2, Sx.Wasm.Value, rest),
              Equal.sym(Nat, 1n+List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(rem), el0)),
            K.sub.zero(List.length(&2, Sx.Wasm.Value, rest))))
      +hlt0: {U32.is_lt(0, rem) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_lt(0, rem), Nat.is_lt(0n, U32.to_nat(rem)), Wd.u32.lt.to_nat_eq(0, rem)) : {_ == True{} : Bool};
         %el0 : {Nat.is_lt(0n, _) == True{} : Bool}; {==})
      +hidx_lt_sum: {U32.is_lt(idx, U32.add(idx, rem)) == True{} : Bool} =
        (%u32.add_zero(idx) : {U32.is_lt(_, U32.add(idx, rem)) == True{} : Bool}; Op.u32.add.lt_r(idx, 0, rem, hlt0, hnc))
      +h0: {U32.is_lt(idx, lim) == True{} : Bool} = Op.u32.lt_le_lt(idx, U32.add(idx, rem), lim, hidx_lt_sum, hle)
      +hfit_rem: {N.fits(32n, Nat.add(1n, U32.to_nat(rem1))) == True{} : Bool} =
        (%Equal.trans(Nat, U32.to_nat(rem), 1n+List.length(&2, Sx.Wasm.Value, rest), 1n+U32.to_nat(rem1),
           Equal.sym(Nat, 1n+List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(rem), el0),
           Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(rem1),
             Equal.sym(Nat, U32.to_nat(rem1), List.length(&2, Sx.Wasm.Value, rest), erem1))) : {N.fits(32n, _) == True{} : Bool};
         Ca.u32.to_nat.fits32(rem))
      +hrem_pos_nc: {H.carry(1, rem1) == False{} : Bool} = u32.fits.carry_u32(1, rem1, hfit_rem)
      +erem_eq: {rem == U32.add(1, rem1) : U32} =
        Equal.trans(U32, rem, U32.from_nat(U32.to_nat(rem)), U32.add(1, rem1),
          Equal.sym(U32, U32.from_nat(U32.to_nat(rem)), rem, Op.u32.from_to_nat(rem)),
          Equal.trans(U32, U32.from_nat(U32.to_nat(rem)), U32.from_nat(Nat.add(1n, U32.to_nat(rem1))), U32.add(1, rem1),
            Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(rem), 1n+U32.to_nat(rem1),
              Equal.trans(Nat, U32.to_nat(rem), 1n+List.length(&2, Sx.Wasm.Value, rest), 1n+U32.to_nat(rem1),
                Equal.sym(Nat, 1n+List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(rem), el0),
                Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(rem1),
                  Equal.sym(Nat, U32.to_nat(rem1), List.length(&2, Sx.Wasm.Value, rest), erem1)))),
            Equal.trans(U32, U32.from_nat(Nat.add(1n, U32.to_nat(rem1))), U32.add(1, U32.from_nat(U32.to_nat(rem1))), U32.add(1, rem1),
              u32.from_nat.add(1n, U32.to_nat(rem1)),
              Equal.cong(U32, U32, z => U32.add(1, z), U32.from_nat(U32.to_nat(rem1)), rem1, Op.u32.from_to_nat(rem1)))))
      +hnc_1r: {H.carry(idx, U32.add(1, rem1)) == False{} : Bool} = (%erem_eq : {H.carry(idx, _) == False{} : Bool}; hnc)
      +hnc_next_raw: {H.carry(U32.add(idx, 1), rem1) == False{} : Bool} =
        K.p2.snd({H.carry(idx, 1) == False{} : Bool}, {H.carry(U32.add(idx, 1), rem1) == False{} : Bool},
          u32.carry.assoc(idx, 1, rem1, hrem_pos_nc, hnc_1r))
      +hnc_next: {H.carry(U32.inc(idx), rem1) == False{} : Bool} =
        (%u32.add1_eq_inc(idx) : {H.carry(_, rem1) == False{} : Bool}; hnc_next_raw)
      +esum_next: {U32.add(U32.inc(idx), rem1) == U32.add(idx, rem) : U32} =
        Equal.trans(U32, U32.add(U32.inc(idx), rem1), U32.add(U32.add(idx, 1), rem1), U32.add(idx, rem),
          Equal.cong(U32, U32, z => U32.add(z, rem1), U32.inc(idx), U32.add(idx, 1), Equal.sym(U32, U32.add(idx, 1), U32.inc(idx), u32.add1_eq_inc(idx))),
          Equal.trans(U32, U32.add(U32.add(idx, 1), rem1), U32.add(idx, U32.add(1, rem1)), U32.add(idx, rem),
            u32.add.assoc(idx, 1, rem1),
            Equal.cong(U32, U32, z => U32.add(idx, z), U32.add(1, rem1), rem, Equal.sym(U32, rem, U32.add(1, rem1), erem_eq))))
      +hle_next: {U32.is_le(U32.add(U32.inc(idx), rem1), lim) == True{} : Bool} =
        (%Equal.sym(U32, U32.add(U32.inc(idx), rem1), U32.add(idx, rem), esum_next) : {U32.is_le(_, lim) == True{} : Bool}; hle)
      (h0, locals_fit.of_u32(rest, U32.inc(idx), rem1, lim, hlim, hnc_next, hle_next, Equal.sym(Nat, U32.to_nat(rem1), List.length(&2, Sx.Wasm.Value, rest), erem1)))

def split8.reg_fit(+args: Vals(), +k: U32, +ek: {List.length(&2, Sx.Wasm.Value, args) == U32.to_nat(k) : Nat}) ->
  Op.LocalsFit(0, List.take(&2, Sx.Wasm.Value, args, 8n), 8):
  +reg = List.take(&2, Sx.Wasm.Value, args, 8n)
  +rem = U32.min(k, 8)
  +hle: {U32.is_le(U32.add(0, rem), 8) == True{} : Bool} =
    (%Equal.sym(U32, U32.add(0, rem), rem, Ca.u32.zero_add(rem)) : {U32.is_le(_, 8) == True{} : Bool}; Ca.u32.min.le_r(k, 8))
  locals_fit.of_u32(reg, 0, rem, 8, {==}, XMm.carry.zero.l(rem), hle, split8.reg_len(args, k, ek))

def split8.over_loc_fit.if(gt8: Bool, +args: Vals(), +k: U32,
  +egt: {U32.is_lt(8, k) == gt8 : Bool},
  +hk_le: {U32.is_le(k, 32770) == True{} : Bool},
  +ek: {List.length(&2, Sx.Wasm.Value, args) == U32.to_nat(k) : Nat}) ->
  Op.LocalsFit(8, List.drop(&2, Sx.Wasm.Value, args, 8n), 4294967294):
  match gt8 egt:
    case False{} e0:
      +ov = List.drop(&2, Sx.Wasm.Value, args, 8n)
      +enil: {ov == Nil{} : Vals()} = split8.over_len.if(False{}, args, k, e0, ek)
      %Equal.sym(Vals(), ov, Nil{}, enil) : Op.LocalsFit(8, _, 4294967294)
      Unit{}
    case True{} e0:
      +ov = List.drop(&2, Sx.Wasm.Value, args, 8n)
      +eov: {List.length(&2, Sx.Wasm.Value, ov) == U32.to_nat(U32.sub(k, 8)) : Nat} = split8.over_len.if(True{}, args, k, e0, ek)
      +h8k: {Nat.is_le(8n, U32.to_nat(k)) == True{} : Bool} =
        Ct.nat.lt.to_le(8n, U32.to_nat(k), (%Wd.u32.lt.to_nat_eq(8, k) : {_ == True{} : Bool}; e0))
      +hsub_le: {U32.is_le(U32.sub(k, 8), k) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_le(U32.sub(k, 8), k), Nat.is_le(U32.to_nat(U32.sub(k, 8)), U32.to_nat(k)), Wd.u32.le.to_nat_eq(U32.sub(k, 8), k)) : {_ == True{} : Bool};
         %Equal.sym(Nat, U32.to_nat(U32.sub(k, 8)), Nat.sub(U32.to_nat(k), 8n), Op.u32.sub.to_nat(k, 8, h8k)) : {Nat.is_le(_, U32.to_nat(k)) == True{} : Bool};
         Op.nat.sub.le_l(U32.to_nat(k), 8n))
      +hsub_le32k: {U32.is_le(U32.sub(k, 8), 32770) == True{} : Bool} = Op.u32.le.trans(U32.sub(k, 8), k, 32770, hsub_le, hk_le)
      +hnc: {H.carry(8, U32.sub(k, 8)) == False{} : Bool} = Op.u32.carry.le(8, U32.sub(k, 8), 32770, hsub_le32k, {==})
      +hle32778: {U32.is_le(U32.add(8, U32.sub(k, 8)), 32778) == True{} : Bool} = u32.add.le_r(8, U32.sub(k, 8), 32770, hsub_le32k, {==})
      +hle_max: {U32.is_le(U32.add(8, U32.sub(k, 8)), 4294967294) == True{} : Bool} = Op.u32.le.trans(U32.add(8, U32.sub(k, 8)), 32778, 4294967294, hle32778, {==})
      locals_fit.of_u32(ov, 8, U32.sub(k, 8), 4294967294, {==}, hnc, hle_max, eov)

def split8.over_loc_fit(+args: Vals(), +k: U32,
  +hk_le: {U32.is_le(k, 32770) == True{} : Bool},
  +ek: {List.length(&2, Sx.Wasm.Value, args) == U32.to_nat(k) : Nat}) ->
  Op.LocalsFit(8, List.drop(&2, Sx.Wasm.Value, args, 8n), 4294967294):
  split8.over_loc_fit.if(U32.is_lt(8, k), args, k, {==}, hk_le, ek)

# Binary OverFit(128, over_vs) for len(over_vs) <= 32770 (zero big Nat literals!)
def pad16.shl3(+w: Word(16n)) ->
  {U32.shln(U32{Sd.Word.pad(16n, 16n, w)}, 3n) == U32{Sd.Word.pad(19n, 13n, WCon{False{}, WCon{False{}, WCon{False{}, w}}})} : U32}:
  +e1: {Word.shl(32n, Sd.Word.pad(16n, 16n, w)) == Sd.Word.pad(17n, 15n, WCon{False{}, w}) : Word(32n)} =
    Equal.trans(Word(32n), Word.shl(32n, Sd.Word.pad(16n, 16n, w)),
      Wd.word.cast(32n, 32n, Wd.add_succ(16n, 15n), Word.shl(32n, Sd.Word.pad(16n, 16n, w))),
      Sd.Word.pad(17n, 15n, WCon{False{}, w}),
      Equal.sym(Word(32n), Wd.word.cast(32n, 32n, Wd.add_succ(16n, 15n), Word.shl(32n, Sd.Word.pad(16n, 16n, w))), Word.shl(32n, Sd.Word.pad(16n, 16n, w)),
        Wd.word.cast.refl(32n, Wd.add_succ(16n, 15n), Word.shl(32n, Sd.Word.pad(16n, 16n, w)))),
      Wd.pad.shl1(16n, 15n, w))
  +e2: {Word.shl(32n, Sd.Word.pad(17n, 15n, WCon{False{}, w})) == Sd.Word.pad(18n, 14n, WCon{False{}, WCon{False{}, w}}) : Word(32n)} =
    Equal.trans(Word(32n), Word.shl(32n, Sd.Word.pad(17n, 15n, WCon{False{}, w})),
      Wd.word.cast(32n, 32n, Wd.add_succ(17n, 14n), Word.shl(32n, Sd.Word.pad(17n, 15n, WCon{False{}, w}))),
      Sd.Word.pad(18n, 14n, WCon{False{}, WCon{False{}, w}}),
      Equal.sym(Word(32n), Wd.word.cast(32n, 32n, Wd.add_succ(17n, 14n), Word.shl(32n, Sd.Word.pad(17n, 15n, WCon{False{}, w}))), Word.shl(32n, Sd.Word.pad(17n, 15n, WCon{False{}, w})),
        Wd.word.cast.refl(32n, Wd.add_succ(17n, 14n), Word.shl(32n, Sd.Word.pad(17n, 15n, WCon{False{}, w})))),
      Wd.pad.shl1(17n, 14n, WCon{False{}, w}))
  +e3: {Word.shl(32n, Sd.Word.pad(18n, 14n, WCon{False{}, WCon{False{}, w}})) == Sd.Word.pad(19n, 13n, WCon{False{}, WCon{False{}, WCon{False{}, w}}}) : Word(32n)} =
    Equal.trans(Word(32n), Word.shl(32n, Sd.Word.pad(18n, 14n, WCon{False{}, WCon{False{}, w}})),
      Wd.word.cast(32n, 32n, Wd.add_succ(18n, 13n), Word.shl(32n, Sd.Word.pad(18n, 14n, WCon{False{}, WCon{False{}, w}}))),
      Sd.Word.pad(19n, 13n, WCon{False{}, WCon{False{}, WCon{False{}, w}}}),
      Equal.sym(Word(32n), Wd.word.cast(32n, 32n, Wd.add_succ(18n, 13n), Word.shl(32n, Sd.Word.pad(18n, 14n, WCon{False{}, WCon{False{}, w}}))), Word.shl(32n, Sd.Word.pad(18n, 14n, WCon{False{}, WCon{False{}, w}})),
        Wd.word.cast.refl(32n, Wd.add_succ(18n, 13n), Word.shl(32n, Sd.Word.pad(18n, 14n, WCon{False{}, WCon{False{}, w}})))),
      Wd.pad.shl1(18n, 13n, WCon{False{}, WCon{False{}, w}}))
  Equal.cong(Word(32n), U32, z => U32{z},
    Word.shl(32n, Word.shl(32n, Word.shl(32n, Sd.Word.pad(16n, 16n, w)))),
    Sd.Word.pad(19n, 13n, WCon{False{}, WCon{False{}, WCon{False{}, w}}}),
    Equal.trans(Word(32n), Word.shl(32n, Word.shl(32n, Word.shl(32n, Sd.Word.pad(16n, 16n, w)))),
      Word.shl(32n, Word.shl(32n, Sd.Word.pad(17n, 15n, WCon{False{}, w}))),
      Sd.Word.pad(19n, 13n, WCon{False{}, WCon{False{}, WCon{False{}, w}}}),
      Equal.cong(Word(32n), Word(32n), z => Word.shl(32n, Word.shl(32n, z)), Word.shl(32n, Sd.Word.pad(16n, 16n, w)), Sd.Word.pad(17n, 15n, WCon{False{}, w}), e1),
      Equal.trans(Word(32n), Word.shl(32n, Word.shl(32n, Sd.Word.pad(17n, 15n, WCon{False{}, w}))),
        Word.shl(32n, Sd.Word.pad(18n, 14n, WCon{False{}, WCon{False{}, w}})),
        Sd.Word.pad(19n, 13n, WCon{False{}, WCon{False{}, WCon{False{}, w}}}),
        Equal.cong(Word(32n), Word(32n), z => Word.shl(32n, z), Word.shl(32n, Sd.Word.pad(17n, 15n, WCon{False{}, w})), Sd.Word.pad(18n, 14n, WCon{False{}, WCon{False{}, w}}), e2),
        e3)))

def u32.shl3.lt_512k(+x: U32, hle: {U32.is_le(x, 32770) == True{} : Bool}) ->
  {U32.is_lt(U32.shln(x, 3n), 524288) == True{} : Bool}:
  +hfit16: {N.fits(16n, U32.to_nat(x)) == True{} : Bool} =
    N.fits.le(16n, U32.to_nat(x), 32770n,
      (%Equal.sym(Nat, U32.to_nat(32770), 32770n, u32.to_nat_32770()) : {Nat.is_le(U32.to_nat(x), _) == True{} : Bool};
       (%Wd.u32.le.to_nat_eq(x, 32770) : {_ == True{} : Bool}; hle)),
      {==})
  +w = N.from(16n, U32.to_nat(x))
  +ex: {x == U32{Sd.Word.pad(16n, 16n, w)} : U32} =
    Equal.trans(U32, x, U32.from_nat(U32.to_nat(x)), U32{Sd.Word.pad(16n, 16n, w)},
      Equal.sym(U32, U32.from_nat(U32.to_nat(x)), x, Op.u32.from_to_nat(x)),
      Equal.trans(U32, U32.from_nat(U32.to_nat(x)), U32{N.from(32n, U32.to_nat(x))}, U32{Sd.Word.pad(16n, 16n, w)},
        N.u32.from(U32.to_nat(x)),
        Equal.cong(Word(32n), U32, z => U32{z}, N.from(32n, U32.to_nat(x)), Sd.Word.pad(16n, 16n, w),
          Equal.sym(Word(32n), Sd.Word.pad(16n, 16n, w), N.from(32n, U32.to_nat(x)), N.pad(U32.to_nat(x), 16n, 16n, hfit16)))))
  +y: Word(19n) = WCon{False{}, WCon{False{}, WCon{False{}, w}}}
  +esh: {U32.shln(x, 3n) == U32{Sd.Word.pad(19n, 13n, y)} : U32} =
    Equal.trans(U32, U32.shln(x, 3n), U32.shln(U32{Sd.Word.pad(16n, 16n, w)}, 3n), U32{Sd.Word.pad(19n, 13n, y)},
      Equal.cong(U32, U32, z => U32.shln(z, 3n), x, U32{Sd.Word.pad(16n, 16n, w)}, ex), pad16.shl3(w))
  %Equal.sym(U32, U32.shln(x, 3n), U32{Sd.Word.pad(19n, 13n, y)}, esh) : {U32.is_lt(_, 524288) == True{} : Bool}
  +e512k: {H.bits(524288) == Sd.Word.cat(19n, 13n, Word.zero(19n), WCon{True{}, Word.zero(12n)}) : Word(32n)} = {==}
  %Equal.sym(Word(32n), H.bits(524288), Sd.Word.cat(19n, 13n, Word.zero(19n), WCon{True{}, Word.zero(12n)}), e512k) :
    {Cmp.is_lt(Word.cmp(32n, Sd.Word.pad(19n, 13n, y), _)) == True{} : Bool}
  %Ct.cat.zero_pad(19n, 13n, y) :
    {Cmp.is_lt(Word.cmp(32n, _, Sd.Word.cat(19n, 13n, Word.zero(19n), WCon{True{}, Word.zero(12n)}))) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, Sd.Word.cat(19n, 13n, y, Word.zero(13n)), Sd.Word.cat(19n, 13n, Word.zero(19n), WCon{True{}, Word.zero(12n)})),
    W.seq(Word.cmp(13n, Word.zero(13n), WCon{True{}, Word.zero(12n)}), Word.cmp(19n, y, Word.zero(19n))),
    W.cmp.cat(19n, 13n, y, Word.zero(19n), Word.zero(13n), WCon{True{}, Word.zero(12n)})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

def nat.double_eq_add(n: Nat) -> {Nat.double(n) == Nat.add(n, n) : Nat}:
  match n:
    case 0n: {==}
    case 1n++p:
      Equal.trans(Nat, 1n+(1n+Nat.double(p)), 1n+(1n+Nat.add(p, p)), 1n+Nat.add(p, 1n+p),
        Equal.cong(Nat, Nat, z => 1n+(1n+z), Nat.double(p), Nat.add(p, p), nat.double_eq_add(p)),
        Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(p, p), Nat.add(p, 1n+p), Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), K.add.succ(p, p))))

def u32.shl1.eq_double(+x: U32) -> {U32.shl(x) == U32.add(x, x) : U32}:
  match x:
    case U32{+w}:
      +ew = Equal.sym(Word(32n), N.from(32n, N.to(32n, w)), w, Q.inc.to(32n, w))
      Equal.cong(Word(32n), U32, z => U32{z}, Word.shl(32n, w), Word.add(32n, w, w),
        Equal.trans(Word(32n), Word.shl(32n, w), Word.shl(32n, N.from(32n, N.to(32n, w))), Word.add(32n, w, w),
          Equal.cong(Word(32n), Word(32n), z => Word.shl(32n, z), w, N.from(32n, N.to(32n, w)), ew),
          Equal.trans(Word(32n), Word.shl(32n, N.from(32n, N.to(32n, w))), N.from(32n, Nat.double(N.to(32n, w))), Word.add(32n, w, w),
            Q.shl.one(32n, N.to(32n, w)),
            Equal.trans(Word(32n), N.from(32n, Nat.double(N.to(32n, w))), N.from(32n, Nat.add(N.to(32n, w), N.to(32n, w))), Word.add(32n, w, w),
              Equal.cong(Nat, Word(32n), z => N.from(32n, z), Nat.double(N.to(32n, w)), Nat.add(N.to(32n, w), N.to(32n, w)), nat.double_eq_add(N.to(32n, w))),
              Equal.trans(Word(32n), N.from(32n, Nat.add(N.to(32n, w), N.to(32n, w))), Word.add(32n, N.from(32n, N.to(32n, w)), N.from(32n, N.to(32n, w))), Word.add(32n, w, w),
                Equal.sym(Word(32n), Word.add(32n, N.from(32n, N.to(32n, w)), N.from(32n, N.to(32n, w))), N.from(32n, Nat.add(N.to(32n, w), N.to(32n, w))), N.add(N.to(32n, w), N.to(32n, w), 32n)),
                Equal.trans(Word(32n), Word.add(32n, N.from(32n, N.to(32n, w)), N.from(32n, N.to(32n, w))), Word.add(32n, w, N.from(32n, N.to(32n, w))), Word.add(32n, w, w),
                  Equal.cong(Word(32n), Word(32n), z => Word.add(32n, z, N.from(32n, N.to(32n, w))), N.from(32n, N.to(32n, w)), w, Q.inc.to(32n, w)),
                  Equal.cong(Word(32n), Word(32n), z => Word.add(32n, w, z), N.from(32n, N.to(32n, w)), w, Q.inc.to(32n, w))))))))

def u32.shl1.add(+a: U32, +b: U32) -> {U32.shl(U32.add(a, b)) == U32.add(U32.shl(a), U32.shl(b)) : U32}:
  %Equal.sym(U32, U32.shl(U32.add(a, b)), U32.add(U32.add(a, b), U32.add(a, b)), u32.shl1.eq_double(U32.add(a, b))) : {_ == U32.add(U32.shl(a), U32.shl(b)) : U32}
  %Equal.sym(U32, U32.shl(a), U32.add(a, a), u32.shl1.eq_double(a)) : {U32.add(U32.add(a, b), U32.add(a, b)) == U32.add(_, U32.shl(b)) : U32}
  %Equal.sym(U32, U32.shl(b), U32.add(b, b), u32.shl1.eq_double(b)) : {U32.add(U32.add(a, b), U32.add(a, b)) == U32.add(U32.add(a, a), _) : U32}
  Equal.trans(U32, U32.add(U32.add(a, b), U32.add(a, b)), U32.add(a, U32.add(b, U32.add(a, b))), U32.add(U32.add(a, a), U32.add(b, b)),
    u32.add.assoc(a, b, U32.add(a, b)),
    Equal.trans(U32, U32.add(a, U32.add(b, U32.add(a, b))), U32.add(a, U32.add(a, U32.add(b, b))), U32.add(U32.add(a, a), U32.add(b, b)),
      Equal.cong(U32, U32, z => U32.add(a, z), U32.add(b, U32.add(a, b)), U32.add(a, U32.add(b, b)),
        Equal.trans(U32, U32.add(b, U32.add(a, b)), U32.add(U32.add(b, a), b), U32.add(a, U32.add(b, b)),
          Equal.sym(U32, U32.add(U32.add(b, a), b), U32.add(b, U32.add(a, b)), u32.add.assoc(b, a, b)),
          Equal.trans(U32, U32.add(U32.add(b, a), b), U32.add(U32.add(a, b), b), U32.add(a, U32.add(b, b)),
            Equal.cong(U32, U32, z => U32.add(z, b), U32.add(b, a), U32.add(a, b), u32.add.comm(b, a)),
            u32.add.assoc(a, b, b)))),
      Equal.sym(U32, U32.add(U32.add(a, a), U32.add(b, b)), U32.add(a, U32.add(a, U32.add(b, b))), u32.add.assoc(a, a, U32.add(b, b)))))

def u32.shln3.add(+a: U32, +b: U32) -> {U32.shln(U32.add(a, b), 3n) == U32.add(U32.shln(a, 3n), U32.shln(b, 3n)) : U32}:
  +e1 = u32.shl1.add(a, b)
  +e2 = u32.shl1.add(U32.shl(a), U32.shl(b))
  +e3 = u32.shl1.add(U32.shl(U32.shl(a)), U32.shl(U32.shl(b)))
  Equal.trans(U32, U32.shl(U32.shl(U32.shl(U32.add(a, b)))), U32.shl(U32.shl(U32.add(U32.shl(a), U32.shl(b)))), U32.add(U32.shln(a, 3n), U32.shln(b, 3n)),
    Equal.cong(U32, U32, z => U32.shl(U32.shl(z)), U32.shl(U32.add(a, b)), U32.add(U32.shl(a), U32.shl(b)), e1),
    Equal.trans(U32, U32.shl(U32.shl(U32.add(U32.shl(a), U32.shl(b)))), U32.shl(U32.add(U32.shl(U32.shl(a)), U32.shl(U32.shl(b)))), U32.add(U32.shln(a, 3n), U32.shln(b, 3n)),
      Equal.cong(U32, U32, z => U32.shl(z), U32.shl(U32.add(U32.shl(a), U32.shl(b))), U32.add(U32.shl(U32.shl(a)), U32.shl(U32.shl(b))), e2), e3))

def over_fit.go(vs: Vals(), +off: U32, +rem: U32,
  +hge: {U32.is_ge(off, 128) == True{} : Bool},
  +hnc: {H.carry(off, U32.shln(rem, 3n)) == False{} : Bool},
  +hle: {U32.is_le(U32.add(off, U32.shln(rem, 3n)), 1048576) == True{} : Bool},
  +hrem_le: {U32.is_le(rem, 32770) == True{} : Bool},
  +elen: {List.length(&2, Sx.Wasm.Value, vs) == U32.to_nat(rem) : Nat}) ->
  Ca.OverFit(off, vs):
  match vs elen:
    case Nil{} _: Unit{}
    case Con{_, +rest} el0:
      +hrem1: {Nat.is_le(1n, U32.to_nat(rem)) == True{} : Bool} = (%el0 : {Nat.is_le(1n, _) == True{} : Bool}; K.le.of_zero(List.length(&2, Sx.Wasm.Value, rest)))
      +rem1 = U32.sub(rem, 1)
      +erem1: {U32.to_nat(rem1) == List.length(&2, Sx.Wasm.Value, rest) : Nat} =
        Equal.trans(Nat, U32.to_nat(rem1), Nat.sub(U32.to_nat(rem), 1n), List.length(&2, Sx.Wasm.Value, rest),
          Op.u32.sub.to_nat(rem, 1, hrem1),
          Equal.trans(Nat, Nat.sub(U32.to_nat(rem), 1n), Nat.sub(1n+List.length(&2, Sx.Wasm.Value, rest), 1n), List.length(&2, Sx.Wasm.Value, rest),
            Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), U32.to_nat(rem), 1n+List.length(&2, Sx.Wasm.Value, rest),
              Equal.sym(Nat, 1n+List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(rem), el0)),
            K.sub.zero(List.length(&2, Sx.Wasm.Value, rest))))
      +h_le: {U32.is_le(rem1, rem) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_le(rem1, rem), Nat.is_le(U32.to_nat(rem1), U32.to_nat(rem)), Wd.u32.le.to_nat_eq(rem1, rem)) : {_ == True{} : Bool};
         %Equal.sym(Nat, U32.to_nat(rem1), Nat.sub(U32.to_nat(rem), 1n), Op.u32.sub.to_nat(rem, 1, hrem1)) : {Nat.is_le(_, U32.to_nat(rem)) == True{} : Bool};
         Op.nat.sub.le_l(U32.to_nat(rem), 1n))
      +hrem1_le: {U32.is_le(rem1, 32770) == True{} : Bool} = Op.u32.le.trans(rem1, rem, 32770, h_le, hrem_le)
      +erem_eq: {rem == U32.add(1, rem1) : U32} =
        Equal.trans(U32, rem, U32.from_nat(U32.to_nat(rem)), U32.add(1, rem1),
          Equal.sym(U32, U32.from_nat(U32.to_nat(rem)), rem, Op.u32.from_to_nat(rem)),
          Equal.trans(U32, U32.from_nat(U32.to_nat(rem)), U32.from_nat(Nat.add(1n, U32.to_nat(rem1))), U32.add(1, rem1),
            Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(rem), 1n+U32.to_nat(rem1),
              Equal.trans(Nat, U32.to_nat(rem), 1n+List.length(&2, Sx.Wasm.Value, rest), 1n+U32.to_nat(rem1),
                Equal.sym(Nat, 1n+List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(rem), el0),
                Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(rem1),
                  Equal.sym(Nat, U32.to_nat(rem1), List.length(&2, Sx.Wasm.Value, rest), erem1)))),
            Equal.trans(U32, U32.from_nat(Nat.add(1n, U32.to_nat(rem1))), U32.add(1, U32.from_nat(U32.to_nat(rem1))), U32.add(1, rem1),
              u32.from_nat.add(1n, U32.to_nat(rem1)),
              Equal.cong(U32, U32, z => U32.add(1, z), U32.from_nat(U32.to_nat(rem1)), rem1, Op.u32.from_to_nat(rem1)))))
      +eshl_add: {U32.shln(rem, 3n) == U32.add(8, U32.shln(rem1, 3n)) : U32} =
        Equal.trans(U32, U32.shln(rem, 3n), U32.shln(U32.add(1, rem1), 3n), U32.add(8, U32.shln(rem1, 3n)),
          Equal.cong(U32, U32, z => U32.shln(z, 3n), rem, U32.add(1, rem1), erem_eq), u32.shln3.add(1, rem1))
      +hsh1_le: {U32.is_le(U32.shln(rem1, 3n), 524288) == True{} : Bool} = Wd.u32.lt.to_le(U32.shln(rem1, 3n), 524288, u32.shl3.lt_512k(rem1, hrem1_le))
      +hnc_8sh1: {H.carry(8, U32.shln(rem1, 3n)) == False{} : Bool} = Op.u32.carry.le(8, U32.shln(rem1, 3n), 524288, hsh1_le, {==})
      +hnc_split = u32.carry.assoc(off, 8, U32.shln(rem1, 3n), hnc_8sh1, (%eshl_add : {H.carry(off, _) == False{} : Bool}; hnc))
      +hnc8: {H.carry(off, 8) == False{} : Bool} = K.p2.fst({H.carry(off, 8) == False{} : Bool}, {H.carry(U32.add(off, 8), U32.shln(rem1, 3n)) == False{} : Bool}, hnc_split)
      +hnc2: {H.carry(U32.add(off, 8), U32.shln(rem1, 3n)) == False{} : Bool} = K.p2.snd({H.carry(off, 8) == False{} : Bool}, {H.carry(U32.add(off, 8), U32.shln(rem1, 3n)) == False{} : Bool}, hnc_split)
      +esum2: {U32.add(U32.add(off, 8), U32.shln(rem1, 3n)) == U32.add(off, U32.shln(rem, 3n)) : U32} =
        Equal.trans(U32, U32.add(U32.add(off, 8), U32.shln(rem1, 3n)), U32.add(off, U32.add(8, U32.shln(rem1, 3n))), U32.add(off, U32.shln(rem, 3n)),
          u32.add.assoc(off, 8, U32.shln(rem1, 3n)),
          Equal.cong(U32, U32, z => U32.add(off, z), U32.add(8, U32.shln(rem1, 3n)), U32.shln(rem, 3n), Equal.sym(U32, U32.shln(rem, 3n), U32.add(8, U32.shln(rem1, 3n)), eshl_add)))
      +hle2: {U32.is_le(U32.add(U32.add(off, 8), U32.shln(rem1, 3n)), 1048576) == True{} : Bool} =
        (%Equal.sym(U32, U32.add(U32.add(off, 8), U32.shln(rem1, 3n)), U32.add(off, U32.shln(rem, 3n)), esum2) : {U32.is_le(_, 1048576) == True{} : Bool}; hle)
      +hle1m: {U32.is_le(U32.add(off, 8), 1048576) == True{} : Bool} =
        Op.u32.le.trans(U32.add(off, 8), U32.add(U32.add(off, 8), U32.shln(rem1, 3n)), 1048576,
          Op.u32.ge.to_le(U32.add(U32.add(off, 8), U32.shln(rem1, 3n)), U32.add(off, 8), XMm.u32.add.ge_l(U32.add(off, 8), U32.shln(rem1, 3n), hnc2)), hle2)
      +hge2: {U32.is_ge(U32.add(off, 8), 128) == True{} : Bool} =
        Op.u32.le.to_ge(U32.add(off, 8), 128,
          Op.u32.le.trans(128, off, U32.add(off, 8), Op.u32.ge.to_le(off, 128, hge), Op.u32.ge.to_le(U32.add(off, 8), off, XMm.u32.add.ge_l(off, 8, hnc8))))
      (hge, (hnc8, (hle1m, over_fit.go(rest, U32.add(off, 8), rem1, hge2, hnc2, hle2, hrem1_le, Equal.sym(Nat, U32.to_nat(rem1), List.length(&2, Sx.Wasm.Value, rest), erem1)))))

def split8.over_fit.if(gt8: Bool, +args: Vals(), +k: U32,
  +egt: {U32.is_lt(8, k) == gt8 : Bool},
  +hk_le: {U32.is_le(k, 32770) == True{} : Bool},
  +ek: {List.length(&2, Sx.Wasm.Value, args) == U32.to_nat(k) : Nat}) ->
  Ca.OverFit(128, List.drop(&2, Sx.Wasm.Value, args, 8n)):
  match gt8 egt:
    case False{} e0:
      +ov = List.drop(&2, Sx.Wasm.Value, args, 8n)
      +enil: {ov == Nil{} : Vals()} = split8.over_len.if(False{}, args, k, e0, ek)
      %Equal.sym(Vals(), ov, Nil{}, enil) : Ca.OverFit(128, _)
      Unit{}
    case True{} e0:
      +ov = List.drop(&2, Sx.Wasm.Value, args, 8n)
      +eov: {List.length(&2, Sx.Wasm.Value, ov) == U32.to_nat(U32.sub(k, 8)) : Nat} = split8.over_len.if(True{}, args, k, e0, ek)
      +h8k: {Nat.is_le(8n, U32.to_nat(k)) == True{} : Bool} =
        Ct.nat.lt.to_le(8n, U32.to_nat(k), (%Wd.u32.lt.to_nat_eq(8, k) : {_ == True{} : Bool}; e0))
      +hsub_le: {U32.is_le(U32.sub(k, 8), k) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_le(U32.sub(k, 8), k), Nat.is_le(U32.to_nat(U32.sub(k, 8)), U32.to_nat(k)), Wd.u32.le.to_nat_eq(U32.sub(k, 8), k)) : {_ == True{} : Bool};
         %Equal.sym(Nat, U32.to_nat(U32.sub(k, 8)), Nat.sub(U32.to_nat(k), 8n), Op.u32.sub.to_nat(k, 8, h8k)) : {Nat.is_le(_, U32.to_nat(k)) == True{} : Bool};
         Op.nat.sub.le_l(U32.to_nat(k), 8n))
      +hrem_le: {U32.is_le(U32.sub(k, 8), 32770) == True{} : Bool} = Op.u32.le.trans(U32.sub(k, 8), k, 32770, hsub_le, hk_le)
      +hsh_le: {U32.is_le(U32.shln(U32.sub(k, 8), 3n), 524288) == True{} : Bool} =
        Wd.u32.lt.to_le(U32.shln(U32.sub(k, 8), 3n), 524288, u32.shl3.lt_512k(U32.sub(k, 8), hrem_le))
      +hnc: {H.carry(128, U32.shln(U32.sub(k, 8), 3n)) == False{} : Bool} = Op.u32.carry.le(128, U32.shln(U32.sub(k, 8), 3n), 524288, hsh_le, {==})
      +hle1m: {U32.is_le(U32.add(128, U32.shln(U32.sub(k, 8), 3n)), 1048576) == True{} : Bool} =
        Op.u32.le.trans(U32.add(128, U32.shln(U32.sub(k, 8), 3n)), 524416, 1048576, u32.add.le_r(128, U32.shln(U32.sub(k, 8), 3n), 524288, hsh_le, {==}), {==})
      over_fit.go(ov, 128, U32.sub(k, 8), {==}, hnc, hle1m, hrem_le, eov)

def split8.over_fit(+args: Vals(), +k: U32,
  +hk_le: {U32.is_le(k, 32770) == True{} : Bool},
  +ek: {List.length(&2, Sx.Wasm.Value, args) == U32.to_nat(k) : Nat}) ->
  Ca.OverFit(128, List.drop(&2, Sx.Wasm.Value, args, 8n)):
  split8.over_fit.if(U32.is_lt(8, k), args, k, {==}, hk_le, ek)

# --- Section 1.4c: ShiftArgs split, ShiftSpillFit, SpillArgs, RegArgs, Prologue LocalsMatch ---

def shift_args.take(n: Nat, vs: Vals(), +rs: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx,
  +base: U32, +i: U32, hsa: Ca.ShiftArgs(rs, xb, rbp, ctx, base, i, vs)) ->
  Ca.ShiftArgs(rs, xb, rbp, ctx, base, i, List.take(&2, Sx.Wasm.Value, vs, n)):
  match n vs hsa:
    case 0n Nil{} _: Unit{}
    case 0n Con{_, _} _: Unit{}
    case 1n+_ Nil{} _: Unit{}
    case 1n+q Con{_, +rest} p:
      (h0, hr) = p
      (h0, shift_args.take(q, rest, rs, xb, rbp, ctx, base, U32.inc(i), hr))

def shift_args.drop(n: Nat, vs: Vals(), +rs: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx,
  +base: U32, +i: U32, hsa: Ca.ShiftArgs(rs, xb, rbp, ctx, base, i, vs)) ->
  Ca.ShiftArgs(rs, xb, rbp, ctx, base, U32.add(i, U32.from_nat(n)), List.drop(&2, Sx.Wasm.Value, vs, n)):
  match n vs hsa:
    case 0n Nil{} _: Unit{}
    case 0n Con{+v, +rest} p:
      %Equal.sym(U32, U32.add(i, 0), i, u32.add_zero(i)) : Ca.ShiftArgs(rs, xb, rbp, ctx, base, _, Con{v, rest})
      p
    case 1n+_ Nil{} _: Unit{}
    case 1n++q Con{_, +rest} p:
      (_, hr) = p
      %u32.add.inc_shift(i, q) : Ca.ShiftArgs(rs, xb, rbp, ctx, base, _, List.drop(&2, Sx.Wasm.Value, rest, q))
      shift_args.drop(q, rest, rs, xb, rbp, ctx, base, U32.inc(i), hr)

def shift_args.to_reg_args(vs: Vals(), +rs: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, +i: U32,
  hfit: Op.LocalsFit(i, vs, 8), hsa: Ca.ShiftArgs(rs, xb, rbp, ctx, 0, i, vs)) ->
  Ca.RegArgs(rs, i, vs):
  match vs hfit hsa:
    case Nil{} _ _: Unit{}
    case Con{+v, +rest} pf ps:
      (hlt8, hfr) = pf
      (h0, hsr) = ps
      +e0: {Iv.SlotVal(rs, xb, rbp, ctx, i) == St.Val64(v) : Word(64n)} =
        (%Ca.u32.zero_add(i) : {Iv.SlotVal(rs, xb, rbp, ctx, _) == St.Val64(v) : Word(64n)}; h0)
      +er: {XE.Regs.get(rs, Ob.Slot.reg(i)) == St.Val64(v) : Word(64n)} =
        (%hlt8 : {Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(i)), St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, i)))) == St.Val64(v) : Word(64n)}; e0)
      (er, shift_args.to_reg_args(rest, rs, xb, rbp, ctx, U32.inc(i), hfr, hsr))

def u32.lt_inc_of_le(+a: U32, +b: U32, +hb: {U32.is_lt(b, 4294967295) == True{} : Bool},
  hle: {U32.is_le(a, b) == True{} : Bool}) ->
  {U32.is_lt(a, U32.inc(b)) == True{} : Bool}:
  Op.u32.le_lt_lt(a, b, U32.inc(b), hle, Wd.u32.lt.inc(b, hb))

def nat.le_to_ge(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_ge(b, a) == True{} : Bool}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+_ _: {==}
    case 1n+_ 0n h0: h0
    case 1n+p 1n+q h0: nat.le_to_ge(p, q, h0)

def spill_slot.inc_eq(+ctx: Ob.Ctx, +d: U32,
  +h8d: {U32.is_le(8, d) == True{} : Bool},
  +hd_nc: {U32.is_lt(d, 4294967295) == True{} : Bool},
  +hnc: {H.carry(Op.Ctx.m(ctx), U32.sub(d, 8)) == False{} : Bool}) ->
  {U32.inc(Ob.Spill.slot(ctx, d)) == Ob.Spill.slot(ctx, U32.inc(d)) : U32}:
  match ctx hnc:
    case Ob.Ctx{+m, _} hnc0:
      +hd8_nat: {Nat.is_le(8n, U32.to_nat(d)) == True{} : Bool} = (%Wd.u32.le.to_nat_eq(8, d) : {_ == True{} : Bool}; h8d)
      +h8_inc: {Nat.is_le(8n, U32.to_nat(U32.inc(d))) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(U32.inc(d)), 1n+U32.to_nat(d), In.u32.inc.to_nat(d, hd_nc)) : {Nat.is_le(8n, _) == True{} : Bool};
         K.le.trans(8n, U32.to_nat(d), 1n+U32.to_nat(d), hd8_nat, K.le.succ(U32.to_nat(d), U32.to_nat(d), K.le.refl(U32.to_nat(d)))))
      +en1: {U32.to_nat(U32.sub(U32.inc(d), 8)) == Nat.sub(1n+U32.to_nat(d), 8n) : Nat} =
        Equal.trans(Nat, U32.to_nat(U32.sub(U32.inc(d), 8)), Nat.sub(U32.to_nat(U32.inc(d)), 8n), Nat.sub(1n+U32.to_nat(d), 8n),
          Op.u32.sub.to_nat(U32.inc(d), 8, h8_inc),
          Equal.cong(Nat, Nat, z => Nat.sub(z, 8n), U32.to_nat(U32.inc(d)), 1n+U32.to_nat(d), In.u32.inc.to_nat(d, hd_nc)))
      +esub_eq: {Nat.sub(1n+U32.to_nat(d), 8n) == 1n+Nat.sub(U32.to_nat(d), 8n) : Nat} =
        Op.nat.sub.succ_l(U32.to_nat(d), 8n, nat.le_to_ge(8n, U32.to_nat(d), hd8_nat))
      +hd8_lt: {U32.is_lt(U32.sub(d, 8), 4294967295) == True{} : Bool} =
        Op.u32.le_lt_lt(U32.sub(d, 8), d, 4294967295,
          (%Equal.sym(Bool, U32.is_le(U32.sub(d, 8), d), Nat.is_le(U32.to_nat(U32.sub(d, 8)), U32.to_nat(d)), Wd.u32.le.to_nat_eq(U32.sub(d, 8), d)) : {_ == True{} : Bool};
           %Equal.sym(Nat, U32.to_nat(U32.sub(d, 8)), Nat.sub(U32.to_nat(d), 8n), Op.u32.sub.to_nat(d, 8, hd8_nat)) : {Nat.is_le(_, U32.to_nat(d)) == True{} : Bool};
           Op.nat.sub.le_l(U32.to_nat(d), 8n)), hd_nc)
      +e_sub_inc: {U32.sub(U32.inc(d), 8) == U32.inc(U32.sub(d, 8)) : U32} =
        Equal.trans(U32, U32.sub(U32.inc(d), 8), U32.from_nat(U32.to_nat(U32.sub(U32.inc(d), 8))), U32.inc(U32.sub(d, 8)),
          Equal.sym(U32, U32.from_nat(U32.to_nat(U32.sub(U32.inc(d), 8))), U32.sub(U32.inc(d), 8), Op.u32.from_to_nat(U32.sub(U32.inc(d), 8))),
          Equal.trans(U32, U32.from_nat(U32.to_nat(U32.sub(U32.inc(d), 8))), U32.from_nat(U32.to_nat(U32.inc(U32.sub(d, 8)))), U32.inc(U32.sub(d, 8)),
            Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(U32.sub(U32.inc(d), 8)), U32.to_nat(U32.inc(U32.sub(d, 8))),
              Equal.trans(Nat, U32.to_nat(U32.sub(U32.inc(d), 8)), Nat.sub(1n+U32.to_nat(d), 8n), U32.to_nat(U32.inc(U32.sub(d, 8))), en1,
                Equal.trans(Nat, Nat.sub(1n+U32.to_nat(d), 8n), 1n+Nat.sub(U32.to_nat(d), 8n), U32.to_nat(U32.inc(U32.sub(d, 8))), esub_eq,
                  Equal.trans(Nat, 1n+Nat.sub(U32.to_nat(d), 8n), 1n+U32.to_nat(U32.sub(d, 8)), U32.to_nat(U32.inc(U32.sub(d, 8))),
                    Equal.cong(Nat, Nat, z => 1n+z, Nat.sub(U32.to_nat(d), 8n), U32.to_nat(U32.sub(d, 8)), Equal.sym(Nat, U32.to_nat(U32.sub(d, 8)), Nat.sub(U32.to_nat(d), 8n), Op.u32.sub.to_nat(d, 8, hd8_nat))),
                    Equal.sym(Nat, U32.to_nat(U32.inc(U32.sub(d, 8))), 1n+U32.to_nat(U32.sub(d, 8)), In.u32.inc.to_nat(U32.sub(d, 8), hd8_lt)))))),
            Op.u32.from_to_nat(U32.inc(U32.sub(d, 8)))))
      +e_add: {U32.inc(U32.add(m, U32.sub(d, 8))) == U32.add(m, U32.inc(U32.sub(d, 8))) : U32} =
        Equal.trans(U32, U32.inc(U32.add(m, U32.sub(d, 8))), U32.add(U32.add(m, U32.sub(d, 8)), 1), U32.add(m, U32.inc(U32.sub(d, 8))),
          Equal.sym(U32, U32.add(U32.add(m, U32.sub(d, 8)), 1), U32.inc(U32.add(m, U32.sub(d, 8))), u32.add1_eq_inc(U32.add(m, U32.sub(d, 8)))),
          Equal.trans(U32, U32.add(U32.add(m, U32.sub(d, 8)), 1), U32.add(m, U32.add(U32.sub(d, 8), 1)), U32.add(m, U32.inc(U32.sub(d, 8))),
            u32.add.assoc(m, U32.sub(d, 8), 1),
            Equal.cong(U32, U32, z => U32.add(m, z), U32.add(U32.sub(d, 8), 1), U32.inc(U32.sub(d, 8)), u32.add1_eq_inc(U32.sub(d, 8)))))
      Equal.cong(U32, U32, z => U32.inc(z), U32.inc(U32.add(m, U32.sub(d, 8))), U32.add(m, U32.sub(U32.inc(d), 8)),
        Equal.trans(U32, U32.inc(U32.add(m, U32.sub(d, 8))), U32.add(m, U32.inc(U32.sub(d, 8))), U32.add(m, U32.sub(U32.inc(d), 8)),
          e_add, Equal.cong(U32, U32, z => U32.add(m, z), U32.inc(U32.sub(d, 8)), U32.sub(U32.inc(d), 8), Equal.sym(U32, U32.sub(U32.inc(d), 8), U32.inc(U32.sub(d, 8)), e_sub_inc))))

def slot_ok.to_shift_fit(lt8: Bool, +ctx: Ob.Ctx, +d: U32,
  +elt: {U32.is_lt(d, 8) == lt8 : Bool},
  +hfs_lt: {U32.is_lt(Ob.Frame.slots(ctx), 4294967295) == True{} : Bool},
  hok: Op.SlotOk(ctx, d)) ->
  Bool.pick(Data, lt8, Unit, {U32.is_lt(Ob.Spill.slot(ctx, d), U32.inc(Ob.Frame.slots(ctx))) == True{} : Bool}):
  match lt8 elt:
    case True{} _: Unit{}
    case False{} e0:
      +hok_f: K.P2({H.carry(Op.Ctx.m(ctx), U32.sub(d, 8)) == False{} : Bool},
        K.P2({U32.is_lt(U32.add(Op.Ctx.m(ctx), U32.sub(d, 8)), 4294967295) == True{} : Bool},
             {U32.is_le(Ob.Spill.slot(ctx, d), Ob.Frame.slots(ctx)) == True{} : Bool})) =
        (%e0 : Bool.pick(Data, _, Unit, K.P2({H.carry(Op.Ctx.m(ctx), U32.sub(d, 8)) == False{} : Bool}, K.P2({U32.is_lt(U32.add(Op.Ctx.m(ctx), U32.sub(d, 8)), 4294967295) == True{} : Bool}, {U32.is_le(Ob.Spill.slot(ctx, d), Ob.Frame.slots(ctx)) == True{} : Bool}))); hok)
      +hle_fs = K.p2.snd({U32.is_lt(U32.add(Op.Ctx.m(ctx), U32.sub(d, 8)), 4294967295) == True{} : Bool},
        {U32.is_le(Ob.Spill.slot(ctx, d), Ob.Frame.slots(ctx)) == True{} : Bool},
        K.p2.snd({H.carry(Op.Ctx.m(ctx), U32.sub(d, 8)) == False{} : Bool},
          K.P2({U32.is_lt(U32.add(Op.Ctx.m(ctx), U32.sub(d, 8)), 4294967295) == True{} : Bool},
               {U32.is_le(Ob.Spill.slot(ctx, d), Ob.Frame.slots(ctx)) == True{} : Bool}), hok_f))
      u32.lt_inc_of_le(Ob.Spill.slot(ctx, d), Ob.Frame.slots(ctx), hfs_lt, hle_fs)

def shift_spill_fit.go(vs: Vals(), +ctx: Ob.Ctx, +base: U32, +i: U32, +rem: U32, +peak0: U32,
  +hsf: Op.SpillsFit(ctx, peak0),
  +hlt_ms: {U32.is_lt(U32.add(Op.Ctx.m(ctx), Op.Ctx.sp(ctx)), 4294967294) == True{} : Bool},
  +hnc_ir: {H.carry(i, rem) == False{} : Bool},
  +hnc_all: {H.carry(base, U32.add(i, rem)) == False{} : Bool},
  +hle_pk: {U32.is_le(U32.add(base, U32.add(i, rem)), peak0) == True{} : Bool},
  +elen: {List.length(&2, Sx.Wasm.Value, vs) == U32.to_nat(rem) : Nat}) ->
  Ca.ShiftSpillFit(ctx, base, i, vs, U32.inc(Ob.Frame.slots(ctx))):
  match vs elen:
    case Nil{} _: Unit{}
    case Con{_, +rest} el0:
      +hfs_lt: {U32.is_lt(Ob.Frame.slots(ctx), 4294967295) == True{} : Bool} =
        K.p2.snd({U32.is_le(U32.add(Op.Ctx.m(ctx), Op.Ctx.sp(ctx)), Ob.Frame.slots(ctx)) == True{} : Bool},
          {U32.is_lt(Ob.Frame.slots(ctx), 4294967295) == True{} : Bool}, Op.frame_slots.bounds(ctx, hlt_ms))
      +hrem1: {Nat.is_le(1n, U32.to_nat(rem)) == True{} : Bool} = (%el0 : {Nat.is_le(1n, _) == True{} : Bool}; K.le.of_zero(List.length(&2, Sx.Wasm.Value, rest)))
      +rem1 = U32.sub(rem, 1)
      +erem1: {U32.to_nat(rem1) == List.length(&2, Sx.Wasm.Value, rest) : Nat} =
        Equal.trans(Nat, U32.to_nat(rem1), Nat.sub(U32.to_nat(rem), 1n), List.length(&2, Sx.Wasm.Value, rest),
          Op.u32.sub.to_nat(rem, 1, hrem1),
          Equal.trans(Nat, Nat.sub(U32.to_nat(rem), 1n), Nat.sub(1n+List.length(&2, Sx.Wasm.Value, rest), 1n), List.length(&2, Sx.Wasm.Value, rest),
            Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), U32.to_nat(rem), 1n+List.length(&2, Sx.Wasm.Value, rest),
              Equal.sym(Nat, 1n+List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(rem), el0)),
            K.sub.zero(List.length(&2, Sx.Wasm.Value, rest))))
      +hlt0: {U32.is_lt(0, rem) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_lt(0, rem), Nat.is_lt(0n, U32.to_nat(rem)), Wd.u32.lt.to_nat_eq(0, rem)) : {_ == True{} : Bool};
         %el0 : {Nat.is_lt(0n, _) == True{} : Bool}; {==})
      +hi_lt_ir: {U32.is_lt(i, U32.add(i, rem)) == True{} : Bool} =
        (%u32.add_zero(i) : {U32.is_lt(_, U32.add(i, rem)) == True{} : Bool}; Op.u32.add.lt_r(i, 0, rem, hlt0, hnc_ir))
      +hd_lt_sum: {U32.is_lt(U32.add(base, i), U32.add(base, U32.add(i, rem))) == True{} : Bool} =
        Op.u32.add.lt_r(base, i, U32.add(i, rem), hi_lt_ir, hnc_all)
      +hd_lt_pk: {U32.is_lt(U32.add(base, i), peak0) == True{} : Bool} =
        Op.u32.lt_le_lt(U32.add(base, i), U32.add(base, U32.add(i, rem)), peak0, hd_lt_sum, hle_pk)
      +h0_ok: Op.SlotOk(ctx, U32.add(base, i)) = Op.spills_fit.slot(ctx, peak0, U32.add(base, i), hd_lt_pk, hsf)
      +h0: Bool.pick(Data, U32.is_lt(U32.add(base, i), 8), Unit, {U32.is_lt(Ob.Spill.slot(ctx, U32.add(base, i)), U32.inc(Ob.Frame.slots(ctx))) == True{} : Bool}) =
        slot_ok.to_shift_fit(U32.is_lt(U32.add(base, i), 8), ctx, U32.add(base, i), {==}, hfs_lt, h0_ok)
      +hfit_rem: {N.fits(32n, Nat.add(1n, U32.to_nat(rem1))) == True{} : Bool} =
        (%Equal.trans(Nat, U32.to_nat(rem), 1n+List.length(&2, Sx.Wasm.Value, rest), 1n+U32.to_nat(rem1),
           Equal.sym(Nat, 1n+List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(rem), el0),
           Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(rem1),
             Equal.sym(Nat, U32.to_nat(rem1), List.length(&2, Sx.Wasm.Value, rest), erem1))) : {N.fits(32n, _) == True{} : Bool};
         Ca.u32.to_nat.fits32(rem))
      +hrem_pos_nc: {H.carry(1, rem1) == False{} : Bool} = u32.fits.carry_u32(1, rem1, hfit_rem)
      +erem_eq: {rem == U32.add(1, rem1) : U32} =
        Equal.trans(U32, rem, U32.from_nat(U32.to_nat(rem)), U32.add(1, rem1),
          Equal.sym(U32, U32.from_nat(U32.to_nat(rem)), rem, Op.u32.from_to_nat(rem)),
          Equal.trans(U32, U32.from_nat(U32.to_nat(rem)), U32.from_nat(Nat.add(1n, U32.to_nat(rem1))), U32.add(1, rem1),
            Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(rem), 1n+U32.to_nat(rem1),
              Equal.trans(Nat, U32.to_nat(rem), 1n+List.length(&2, Sx.Wasm.Value, rest), 1n+U32.to_nat(rem1),
                Equal.sym(Nat, 1n+List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(rem), el0),
                Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(rem1),
                  Equal.sym(Nat, U32.to_nat(rem1), List.length(&2, Sx.Wasm.Value, rest), erem1)))),
            Equal.trans(U32, U32.from_nat(Nat.add(1n, U32.to_nat(rem1))), U32.add(1, U32.from_nat(U32.to_nat(rem1))), U32.add(1, rem1),
              u32.from_nat.add(1n, U32.to_nat(rem1)),
              Equal.cong(U32, U32, z => U32.add(1, z), U32.from_nat(U32.to_nat(rem1)), rem1, Op.u32.from_to_nat(rem1)))))
      +hnc_ir2_raw: {H.carry(U32.add(i, 1), rem1) == False{} : Bool} =
        K.p2.snd({H.carry(i, 1) == False{} : Bool}, {H.carry(U32.add(i, 1), rem1) == False{} : Bool},
          u32.carry.assoc(i, 1, rem1, hrem_pos_nc, (%erem_eq : {H.carry(i, _) == False{} : Bool}; hnc_ir)))
      +hnc_ir2: {H.carry(U32.inc(i), rem1) == False{} : Bool} = (%u32.add1_eq_inc(i) : {H.carry(_, rem1) == False{} : Bool}; hnc_ir2_raw)
      +eir_eq: {U32.add(U32.inc(i), rem1) == U32.add(i, rem) : U32} =
        Equal.trans(U32, U32.add(U32.inc(i), rem1), U32.add(U32.add(i, 1), rem1), U32.add(i, rem),
          Equal.cong(U32, U32, z => U32.add(z, rem1), U32.inc(i), U32.add(i, 1), Equal.sym(U32, U32.add(i, 1), U32.inc(i), u32.add1_eq_inc(i))),
          Equal.trans(U32, U32.add(U32.add(i, 1), rem1), U32.add(i, U32.add(1, rem1)), U32.add(i, rem),
            u32.add.assoc(i, 1, rem1),
            Equal.cong(U32, U32, z => U32.add(i, z), U32.add(1, rem1), rem, Equal.sym(U32, rem, U32.add(1, rem1), erem_eq))))
      +hnc_all2: {H.carry(base, U32.add(U32.inc(i), rem1)) == False{} : Bool} =
        (%Equal.sym(U32, U32.add(U32.inc(i), rem1), U32.add(i, rem), eir_eq) : {H.carry(base, _) == False{} : Bool}; hnc_all)
      +hle_pk2: {U32.is_le(U32.add(base, U32.add(U32.inc(i), rem1)), peak0) == True{} : Bool} =
        (%Equal.sym(U32, U32.add(U32.inc(i), rem1), U32.add(i, rem), eir_eq) : {U32.is_le(U32.add(base, _), peak0) == True{} : Bool}; hle_pk)
      (h0, shift_spill_fit.go(rest, ctx, base, U32.inc(i), rem1, peak0, hsf, hlt_ms, hnc_ir2, hnc_all2, hle_pk2, Equal.sym(Nat, U32.to_nat(rem1), List.length(&2, Sx.Wasm.Value, rest), erem1)))

def shift_args.to_spill_and_fit(vs: Vals(), +rs: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx,
  +base: U32, +i: U32, +rem: U32, +peak0: U32,
  +hsf: Op.SpillsFit(ctx, peak0),
  +hlt_ms: {U32.is_lt(U32.add(Op.Ctx.m(ctx), Op.Ctx.sp(ctx)), 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +h8i: {U32.is_le(8, i) == True{} : Bool},
  +hnc_ir: {H.carry(i, rem) == False{} : Bool},
  +hnc_all: {H.carry(base, U32.add(i, rem)) == False{} : Bool},
  +hle_pk: {U32.is_le(U32.add(base, U32.add(i, rem)), peak0) == True{} : Bool},
  +elen: {List.length(&2, Sx.Wasm.Value, vs) == U32.to_nat(rem) : Nat},
  hsa: Ca.ShiftArgs(rs, xb, rbp, ctx, base, i, vs)) ->
  K.P2(Ca.SpillArgs(xb, rbp, Ob.Spill.slot(ctx, U32.add(base, i)), vs),
       Op.LocalsFit(Ob.Spill.slot(ctx, U32.add(base, i)), vs, U32.inc(Ob.Frame.slots(ctx)))):
  match vs elen hsa:
    case Nil{} _ _: (Unit{}, Unit{})
    case Con{+v, +rest} el0 p:
      (h0_val, hsr) = p
      +hfs_lt: {U32.is_lt(Ob.Frame.slots(ctx), 4294967295) == True{} : Bool} =
        K.p2.snd({U32.is_le(U32.add(Op.Ctx.m(ctx), Op.Ctx.sp(ctx)), Ob.Frame.slots(ctx)) == True{} : Bool},
          {U32.is_lt(Ob.Frame.slots(ctx), 4294967295) == True{} : Bool}, Op.frame_slots.bounds(ctx, hlt_ms))
      +hrem1: {Nat.is_le(1n, U32.to_nat(rem)) == True{} : Bool} = (%el0 : {Nat.is_le(1n, _) == True{} : Bool}; K.le.of_zero(List.length(&2, Sx.Wasm.Value, rest)))
      +rem1 = U32.sub(rem, 1)
      +erem1: {U32.to_nat(rem1) == List.length(&2, Sx.Wasm.Value, rest) : Nat} =
        Equal.trans(Nat, U32.to_nat(rem1), Nat.sub(U32.to_nat(rem), 1n), List.length(&2, Sx.Wasm.Value, rest),
          Op.u32.sub.to_nat(rem, 1, hrem1),
          Equal.trans(Nat, Nat.sub(U32.to_nat(rem), 1n), Nat.sub(1n+List.length(&2, Sx.Wasm.Value, rest), 1n), List.length(&2, Sx.Wasm.Value, rest),
            Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), U32.to_nat(rem), 1n+List.length(&2, Sx.Wasm.Value, rest),
              Equal.sym(Nat, 1n+List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(rem), el0)),
            K.sub.zero(List.length(&2, Sx.Wasm.Value, rest))))
      +hlt0: {U32.is_lt(0, rem) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_lt(0, rem), Nat.is_lt(0n, U32.to_nat(rem)), Wd.u32.lt.to_nat_eq(0, rem)) : {_ == True{} : Bool};
         %el0 : {Nat.is_lt(0n, _) == True{} : Bool}; {==})
      +hi_lt_ir: {U32.is_lt(i, U32.add(i, rem)) == True{} : Bool} =
        (%u32.add_zero(i) : {U32.is_lt(_, U32.add(i, rem)) == True{} : Bool}; Op.u32.add.lt_r(i, 0, rem, hlt0, hnc_ir))
      +d = U32.add(base, i)
      +hd_lt_sum: {U32.is_lt(d, U32.add(base, U32.add(i, rem))) == True{} : Bool} =
        Op.u32.add.lt_r(base, i, U32.add(i, rem), hi_lt_ir, hnc_all)
      +hd_lt_pk: {U32.is_lt(d, peak0) == True{} : Bool} = Op.u32.lt_le_lt(d, U32.add(base, U32.add(i, rem)), peak0, hd_lt_sum, hle_pk)
      +hd_nc: {U32.is_lt(d, 4294967295) == True{} : Bool} = Op.u32.lt_trans(d, peak0, 4294967295, hd_lt_pk, Op.u32.lt_trans(peak0, 2147483648, 4294967295, hpk_lt, {==}))
      +hnc_bi: {H.carry(base, i) == False{} : Bool} = Op.u32.carry.le(base, i, U32.add(i, rem), Op.u32.ge.to_le(U32.add(i, rem), i, XMm.u32.add.ge_l(i, rem, hnc_ir)), hnc_all)
      +h8d: {U32.is_le(8, d) == True{} : Bool} =
        Op.u32.le.trans(8, i, d, h8i,
          (%u32.add.comm(i, base) : {U32.is_le(i, _) == True{} : Bool};
           Op.u32.ge.to_le(U32.add(i, base), i, XMm.u32.add.ge_l(i, base, (%XMm.carry.comm(base, i) : {_ == False{} : Bool}; hnc_bi)))))
      +hd_nlt8: {U32.is_lt(d, 8) == False{} : Bool} = Wd.u32.le.not_lt(8, d, h8d)
      +h0_sp: {St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d))) == St.Val64(v) : Word(64n)} =
        (%hd_nlt8 : {Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) == St.Val64(v) : Word(64n)}; h0_val)
      +hok_d: Op.SlotOk(ctx, d) = Op.spills_fit.slot(ctx, peak0, d, hd_lt_pk, hsf)
      +hok_f: K.P2({H.carry(Op.Ctx.m(ctx), U32.sub(d, 8)) == False{} : Bool},
        K.P2({U32.is_lt(U32.add(Op.Ctx.m(ctx), U32.sub(d, 8)), 4294967295) == True{} : Bool},
             {U32.is_le(Ob.Spill.slot(ctx, d), Ob.Frame.slots(ctx)) == True{} : Bool})) =
        (%hd_nlt8 : Bool.pick(Data, _, Unit, K.P2({H.carry(Op.Ctx.m(ctx), U32.sub(d, 8)) == False{} : Bool}, K.P2({U32.is_lt(U32.add(Op.Ctx.m(ctx), U32.sub(d, 8)), 4294967295) == True{} : Bool}, {U32.is_le(Ob.Spill.slot(ctx, d), Ob.Frame.slots(ctx)) == True{} : Bool}))); hok_d)
      +hnc_m = K.p2.fst({H.carry(Op.Ctx.m(ctx), U32.sub(d, 8)) == False{} : Bool},
        K.P2({U32.is_lt(U32.add(Op.Ctx.m(ctx), U32.sub(d, 8)), 4294967295) == True{} : Bool},
             {U32.is_le(Ob.Spill.slot(ctx, d), Ob.Frame.slots(ctx)) == True{} : Bool}), hok_f)
      +hle_fs = K.p2.snd({U32.is_lt(U32.add(Op.Ctx.m(ctx), U32.sub(d, 8)), 4294967295) == True{} : Bool},
        {U32.is_le(Ob.Spill.slot(ctx, d), Ob.Frame.slots(ctx)) == True{} : Bool},
        K.p2.snd({H.carry(Op.Ctx.m(ctx), U32.sub(d, 8)) == False{} : Bool},
          K.P2({U32.is_lt(U32.add(Op.Ctx.m(ctx), U32.sub(d, 8)), 4294967295) == True{} : Bool},
               {U32.is_le(Ob.Spill.slot(ctx, d), Ob.Frame.slots(ctx)) == True{} : Bool}), hok_f))
      +h0_fit: {U32.is_lt(Ob.Spill.slot(ctx, d), U32.inc(Ob.Frame.slots(ctx))) == True{} : Bool} =
        u32.lt_inc_of_le(Ob.Spill.slot(ctx, d), Ob.Frame.slots(ctx), hfs_lt, hle_fs)
      +hfit_rem: {N.fits(32n, Nat.add(1n, U32.to_nat(rem1))) == True{} : Bool} =
        (%Equal.trans(Nat, U32.to_nat(rem), 1n+List.length(&2, Sx.Wasm.Value, rest), 1n+U32.to_nat(rem1),
           Equal.sym(Nat, 1n+List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(rem), el0),
           Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(rem1),
             Equal.sym(Nat, U32.to_nat(rem1), List.length(&2, Sx.Wasm.Value, rest), erem1))) : {N.fits(32n, _) == True{} : Bool};
         Ca.u32.to_nat.fits32(rem))
      +hrem_pos_nc: {H.carry(1, rem1) == False{} : Bool} = u32.fits.carry_u32(1, rem1, hfit_rem)
      +erem_eq: {rem == U32.add(1, rem1) : U32} =
        Equal.trans(U32, rem, U32.from_nat(U32.to_nat(rem)), U32.add(1, rem1),
          Equal.sym(U32, U32.from_nat(U32.to_nat(rem)), rem, Op.u32.from_to_nat(rem)),
          Equal.trans(U32, U32.from_nat(U32.to_nat(rem)), U32.from_nat(Nat.add(1n, U32.to_nat(rem1))), U32.add(1, rem1),
            Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(rem), 1n+U32.to_nat(rem1),
              Equal.trans(Nat, U32.to_nat(rem), 1n+List.length(&2, Sx.Wasm.Value, rest), 1n+U32.to_nat(rem1),
                Equal.sym(Nat, 1n+List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(rem), el0),
                Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(rem1),
                  Equal.sym(Nat, U32.to_nat(rem1), List.length(&2, Sx.Wasm.Value, rest), erem1)))),
            Equal.trans(U32, U32.from_nat(Nat.add(1n, U32.to_nat(rem1))), U32.add(1, U32.from_nat(U32.to_nat(rem1))), U32.add(1, rem1),
              u32.from_nat.add(1n, U32.to_nat(rem1)),
              Equal.cong(U32, U32, z => U32.add(1, z), U32.from_nat(U32.to_nat(rem1)), rem1, Op.u32.from_to_nat(rem1)))))
      +hnc_i_split = u32.carry.assoc(i, 1, rem1, hrem_pos_nc, (%erem_eq : {H.carry(i, _) == False{} : Bool}; hnc_ir))
      +hnc_i1: {H.carry(i, 1) == False{} : Bool} = K.p2.fst({H.carry(i, 1) == False{} : Bool}, {H.carry(U32.add(i, 1), rem1) == False{} : Bool}, hnc_i_split)
      +hnc_ir2: {H.carry(U32.inc(i), rem1) == False{} : Bool} =
        (%u32.add1_eq_inc(i) : {H.carry(_, rem1) == False{} : Bool};
         K.p2.snd({H.carry(i, 1) == False{} : Bool}, {H.carry(U32.add(i, 1), rem1) == False{} : Bool}, hnc_i_split))
      +h8i2: {U32.is_le(8, U32.inc(i)) == True{} : Bool} =
        Op.u32.le.trans(8, i, U32.inc(i), h8i,
          (%u32.add1_eq_inc(i) : {U32.is_le(i, _) == True{} : Bool}; Op.u32.ge.to_le(U32.add(i, 1), i, XMm.u32.add.ge_l(i, 1, hnc_i1))))
      +eir_eq: {U32.add(U32.inc(i), rem1) == U32.add(i, rem) : U32} =
        Equal.trans(U32, U32.add(U32.inc(i), rem1), U32.add(U32.add(i, 1), rem1), U32.add(i, rem),
          Equal.cong(U32, U32, z => U32.add(z, rem1), U32.inc(i), U32.add(i, 1), Equal.sym(U32, U32.add(i, 1), U32.inc(i), u32.add1_eq_inc(i))),
          Equal.trans(U32, U32.add(U32.add(i, 1), rem1), U32.add(i, U32.add(1, rem1)), U32.add(i, rem),
            u32.add.assoc(i, 1, rem1),
            Equal.cong(U32, U32, z => U32.add(i, z), U32.add(1, rem1), rem, Equal.sym(U32, rem, U32.add(1, rem1), erem_eq))))
      +hnc_all2: {H.carry(base, U32.add(U32.inc(i), rem1)) == False{} : Bool} =
        (%Equal.sym(U32, U32.add(U32.inc(i), rem1), U32.add(i, rem), eir_eq) : {H.carry(base, _) == False{} : Bool}; hnc_all)
      +hle_pk2: {U32.is_le(U32.add(base, U32.add(U32.inc(i), rem1)), peak0) == True{} : Bool} =
        (%Equal.sym(U32, U32.add(U32.inc(i), rem1), U32.add(i, rem), eir_eq) : {U32.is_le(U32.add(base, _), peak0) == True{} : Bool}; hle_pk)
      +ed_inc: {U32.inc(d) == U32.add(base, U32.inc(i)) : U32} =
        Equal.trans(U32, U32.inc(U32.add(base, i)), U32.add(U32.add(base, i), 1), U32.add(base, U32.inc(i)),
          Equal.sym(U32, U32.add(U32.add(base, i), 1), U32.inc(U32.add(base, i)), u32.add1_eq_inc(U32.add(base, i))),
          Equal.trans(U32, U32.add(U32.add(base, i), 1), U32.add(base, U32.add(i, 1)), U32.add(base, U32.inc(i)),
            u32.add.assoc(base, i, 1),
            Equal.cong(U32, U32, z => U32.add(base, z), U32.add(i, 1), U32.inc(i), u32.add1_eq_inc(i))))
      +eslot_inc: {U32.inc(Ob.Spill.slot(ctx, d)) == Ob.Spill.slot(ctx, U32.add(base, U32.inc(i))) : U32} =
        Equal.trans(U32, U32.inc(Ob.Spill.slot(ctx, d)), Ob.Spill.slot(ctx, U32.inc(d)), Ob.Spill.slot(ctx, U32.add(base, U32.inc(i))),
          spill_slot.inc_eq(ctx, d, h8d, hd_nc, hnc_m),
          Equal.cong(U32, U32, z => Ob.Spill.slot(ctx, z), U32.inc(d), U32.add(base, U32.inc(i)), ed_inc))
      +rec = shift_args.to_spill_and_fit(rest, rs, xb, rbp, ctx, base, U32.inc(i), rem1, peak0, hsf, hlt_ms, hpk_lt, h8i2, hnc_ir2, hnc_all2, hle_pk2,
        Equal.sym(Nat, U32.to_nat(rem1), List.length(&2, Sx.Wasm.Value, rest), erem1), hsr)
      +hsp_r = K.p2.fst(Ca.SpillArgs(xb, rbp, Ob.Spill.slot(ctx, U32.add(base, U32.inc(i))), rest),
        Op.LocalsFit(Ob.Spill.slot(ctx, U32.add(base, U32.inc(i))), rest, U32.inc(Ob.Frame.slots(ctx))), rec)
      +hfit_r = K.p2.snd(Ca.SpillArgs(xb, rbp, Ob.Spill.slot(ctx, U32.add(base, U32.inc(i))), rest),
        Op.LocalsFit(Ob.Spill.slot(ctx, U32.add(base, U32.inc(i))), rest, U32.inc(Ob.Frame.slots(ctx))), rec)
      ((h0_sp, (%Equal.sym(U32, U32.inc(Ob.Spill.slot(ctx, d)), Ob.Spill.slot(ctx, U32.add(base, U32.inc(i))), eslot_inc) : Ca.SpillArgs(xb, rbp, _, rest); hsp_r)),
       (h0_fit, (%Equal.sym(U32, U32.inc(Ob.Spill.slot(ctx, d)), Ob.Spill.slot(ctx, U32.add(base, U32.inc(i))), eslot_inc) : Op.LocalsFit(_, rest, U32.inc(Ob.Frame.slots(ctx))); hfit_r)))

# Defaults & Slot.init_mask shape for Prologue -> LocalsMatch
def defaults.rep_len(k: Nat) ->
  {List.length(&2, Sx.Wasm.Value, Ex.Wasm.defaults(List.replicate(Sx.Wasm.Valtype, k, C.i64()))) == k : Nat}:
  match k:
    case 0n: {==}
    case 1n+q: Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Sx.Wasm.Value, Ex.Wasm.defaults(List.replicate(Sx.Wasm.Valtype, q, C.i64()))), q, defaults.rep_len(q))

def defaults.len(ls: Maybe<&2, U32>) ->
  {List.length(&2, Sx.Wasm.Value, Ex.Wasm.defaults(F.Locals.types(ls))) == Mv.Locals.count(ls) : Nat}:
  match ls:
    case None{}: {==}
    case Some{+n}:
      %Equal.sym(List<&2, Sx.Wasm.Valtype>, F.Locals.types(Some{n}), List.replicate(Sx.Wasm.Valtype, U32.to_nat(n), C.i64()), K.app.nil(Sx.Wasm.Valtype, List.replicate(Sx.Wasm.Valtype, U32.to_nat(n), C.i64()))) :
        {List.length(&2, Sx.Wasm.Value, Ex.Wasm.defaults(_)) == U32.to_nat(n) : Nat}
      defaults.rep_len(U32.to_nat(n))

def defaults.rep_typed(k: Nat) ->
  Xs.AllTyped(Ex.Wasm.defaults(List.replicate(Sx.Wasm.Valtype, k, C.i64())), True{}):
  match k:
    case 0n: Unit{}
    case 1n+q: (Unit{}, defaults.rep_typed(q))

def defaults.all_typed(ls: Maybe<&2, U32>, tw: Bool, hfine: {Mv.Locals.fine(ls, tw) == True{} : Bool}) ->
  Xs.AllTyped(Ex.Wasm.defaults(F.Locals.types(ls)), tw):
  match ls tw hfine:
    case None{} _ _: Unit{}
    case Some{+n} True{} _:
      %Equal.sym(List<&2, Sx.Wasm.Valtype>, F.Locals.types(Some{n}), List.replicate(Sx.Wasm.Valtype, U32.to_nat(n), C.i64()), K.app.nil(Sx.Wasm.Valtype, List.replicate(Sx.Wasm.Valtype, U32.to_nat(n), C.i64()))) :
        Xs.AllTyped(Ex.Wasm.defaults(_), True{})
      defaults.rep_typed(U32.to_nat(n))
    case Some{+n} False{} hf: K.ff(Xs.AllTyped(Ex.Wasm.defaults(F.Locals.types(Some{n})), False{}), hf)

def fun_body.ls_eq(r: Em.Seen, +t: U32, +w: U32, +c: Nt.Ins) ->
  {Wd.Body.ls(Em.Fun.body(r, t, w, c)) == Some{U32.add(2, U32.sub(Wd.Seen.locals(r), w))} : Maybe<&2, U32>}:
  match r:
    case Em.Seen{_, False{}}: {==}
    case Em.Seen{_, True{}}: {==}

def fun_body.t_eq(r: Em.Seen, +t: U32, +w: U32, +c: Nt.Ins) -> {Wd.Body.t(Em.Fun.body(r, t, w, c)) == t : U32}:
  match r:
    case Em.Seen{_, False{}}: {==}
    case Em.Seen{_, True{}}: {==}

def u32.sub2_add2(x: U32) -> {U32.sub(U32.add(2, x), 2) == x : U32}:
  match x:
    case U32{+wx}:
      %Equal.sym(U32, U32.add(2, U32{wx}), U32.add(U32{wx}, 2), u32.add.comm(2, U32{wx})) : {U32.sub(_, 2) == U32{wx} : U32}
      Equal.cong(Word(32n), U32, z => U32{z}, Word.sub(32n, Word.add(32n, wx, H.bits(2)), H.bits(2)), wx,
        N.add.sub(32n, wx, H.bits(2), False{}))

def u32.not_zero_of_ne0.go(z: Bool, +x: U32, +ez: {U32.is_zero(x) == z : Bool}, +hne0: {U32.is_eq(x, 0) == False{} : Bool}) ->
  {z == False{} : Bool}:
  match z ez:
    case False{} _: {==}
    case True{} ez0:
      +ex0: {x == 0 : U32} = u32.zero.of(x, ez0)
      (%ex0 : {U32.is_eq(_, 0) == False{} : Bool}; hne0)

def u32.not_zero_of_ne0(+x: U32, +hne0: {U32.is_eq(x, 0) == False{} : Bool}) -> {U32.is_zero(x) == False{} : Bool}:
  u32.not_zero_of_ne0.go(U32.is_zero(x), x, {==}, hne0)

def body_arity.of_add2(+x: U32,
  +hne_max: {U32.is_eq(U32.add(2, x), 4294967295) == False{} : Bool},
  +hne0: {U32.is_zero(U32.add(2, x)) == False{} : Bool},
  +hne1: {U32.is_eq(U32.add(2, x), 1) == False{} : Bool}) ->
  {Ob.Body.arity(U32.add(2, x)) == x : U32}:
  %Equal.sym(Bool, U32.is_eq(U32.add(2, x), 4294967295), False{}, hne_max) :
    {Ob.If.u32(_, u => 4294967295, u => Ob.If.u32(U32.is_zero(U32.add(2, x)), v => 1, v => Ob.If.u32(U32.is_eq(U32.add(2, x), 1), w0 => 2, w0 => U32.sub(U32.add(2, x), 2)))) == x : U32}
  %Equal.sym(Bool, U32.is_zero(U32.add(2, x)), False{}, hne0) :
    {Ob.If.u32(_, v => 1, v => Ob.If.u32(U32.is_eq(U32.add(2, x), 1), w0 => 2, w0 => U32.sub(U32.add(2, x), 2))) == x : U32}
  %Equal.sym(Bool, U32.is_eq(U32.add(2, x), 1), False{}, hne1) :
    {Ob.If.u32(_, w0 => 2, w0 => U32.sub(U32.add(2, x), 2)) == x : U32}
  u32.sub2_add2(x)

def ty.tw(t: It.Ty) -> Bool:
  match t:
    case It.Ty{_, tw}: tw

def slot.is_empty(s: Sl.Slot) -> Bool:
  match s:
    case Sl.Slot.empty{}: True{}
    case _: False{}

def ty_tw_ne.go(eq: Bool, +t: U32, +c: U32, +w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +p0: Nat, +p1: Nat,
  +eeq: {U32.is_eq(t, c) == eq : Bool},
  +ht: {V.Cn.type(Va.Cn(w, gs, a, r, ns), t) == Some{It.Ty{p0, True{}}} : Maybe<&2, It.Ty>},
  +hc: {V.Cn.type(Va.Cn(w, gs, a, r, ns), c) == Some{It.Ty{p1, False{}}} : Maybe<&2, It.Ty>}) ->
  {eq == False{} : Bool}:
  match eq eeq:
    case False{} _: {==}
    case True{} e0:
      +etc: {t == c : U32} = Q.eq.of(t, c, e0)
      +es: {Some{It.Ty{p0, True{}}} == Some{It.Ty{p1, False{}}} : Maybe<&2, It.Ty>} =
        Equal.trans(Maybe<&2, It.Ty>, Some{It.Ty{p0, True{}}}, V.Cn.type(Va.Cn(w, gs, a, r, ns), t), Some{It.Ty{p1, False{}}},
          Equal.sym(Maybe<&2, It.Ty>, V.Cn.type(Va.Cn(w, gs, a, r, ns), t), Some{It.Ty{p0, True{}}}, ht),
          (%Equal.sym(U32, t, c, etc) : {V.Cn.type(Va.Cn(w, gs, a, r, ns), _) == Some{It.Ty{p1, False{}}} : Maybe<&2, It.Ty>}; hc))
      +et_eq: {It.Ty{p0, True{}} == It.Ty{p1, False{}} : It.Ty} = K.some.inj(It.Ty, It.Ty{p0, True{}}, It.Ty{p1, False{}}, es)
      Equal.cong(It.Ty, Bool, z => ty.tw(z), It.Ty{p0, True{}}, It.Ty{p1, False{}}, et_eq)

def ty_tw_ne(+t: U32, +c: U32, +w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +p0: Nat, +p1: Nat,
  +ht: {V.Cn.type(Va.Cn(w, gs, a, r, ns), t) == Some{It.Ty{p0, True{}}} : Maybe<&2, It.Ty>},
  +hc: {V.Cn.type(Va.Cn(w, gs, a, r, ns), c) == Some{It.Ty{p1, False{}}} : Maybe<&2, It.Ty>}) ->
  {U32.is_eq(t, c) == False{} : Bool}:
  ty_tw_ne.go(U32.is_eq(t, c), t, c, w, gs, a, r, ns, p0, p1, {==}, ht, hc)

def slot.init_mask_shape(s: Sl.Slot, +n: Nu.Nums, +w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(),
  +p_nat: Nat, +tw: Bool,
  +hw: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool},
  +hne_emp: Bool.pick(Data, slot.is_empty(s), Empty, Unit),
  +ht: {V.Cn.type(Va.Cn(w, gs, a, r, ns), Wd.Body.t(Sl.Slot.body(s))) == Some{It.Ty{p_nat, tw}} : Maybe<&2, It.Ty>},
  +hfine: {Mv.Locals.fine(Wd.Body.ls(Sl.Slot.body(s)), tw) == True{} : Bool}) ->
  Sigma<&2, &2, U32, t_init =>
    {Wd.Slot.init_mask(s) == Wd.InitMask{Ob.Body.arity(Wd.Body.t(Sl.Slot.body(s))), t_init, False{}, False{}} : Wd.InitMask}>:
  match s hne_emp ht hfine:
    case Sl.Slot.empty{} e _ _: Empty.absurd(Sigma<&2, &2, U32, t_init => {Wd.Slot.init_mask(Sl.Slot.empty{}) == Wd.InitMask{Ob.Body.arity(Wd.Body.t(Sl.Slot.body(Sl.Slot.empty{}))), t_init, False{}, False{}} : Wd.InitMask}>, e)
    case Sl.Slot.alloc{} _ _ _: (1, {==})
    case Sl.Slot.run{} _ _ _: (2, {==})
    case Sl.Slot.save{} _ _ _: (1, {==})
    case Sl.Slot.load{} _ _ _: (1, {==})
    case Sl.Slot.fun{Nt.Fun{_, +k, +c}} _ ht0 hf0:
      +w0 = U32.from_nat(k)
      +seen = Em.Ins.seen(c, w0, Em.Seen{0, False{}})
      +et_eq: {Wd.Body.t(Em.Fun.body(seen, U32.add(2, w0), w0, c)) == U32.add(2, w0) : U32} = fun_body.t_eq(seen, U32.add(2, w0), w0, c)
      +extra = U32.add(2, U32.sub(Wd.Seen.locals(seen), w0))
      +els_eq: {Wd.Body.ls(Em.Fun.body(seen, U32.add(2, w0), w0, c)) == Some{extra} : Maybe<&2, U32>} = fun_body.ls_eq(seen, U32.add(2, w0), w0, c)
      +hf_some: {Mv.Locals.fine(Some{extra}, tw) == True{} : Bool} = (%els_eq : {Mv.Locals.fine(_, tw) == True{} : Bool}; hf0)
      +ht_w0: {V.Cn.type(Va.Cn(w, gs, a, r, ns), U32.add(2, w0)) == Some{It.Ty{p_nat, True{}}} : Maybe<&2, It.Ty>} =
        (%hf_some : {V.Cn.type(Va.Cn(w, gs, a, r, ns), U32.add(2, w0)) == Some{It.Ty{p_nat, _}} : Maybe<&2, It.Ty>};
         %et_eq : {V.Cn.type(Va.Cn(w, gs, a, r, ns), _) == Some{It.Ty{p_nat, tw}} : Maybe<&2, It.Ty>}; ht0)
      +ht_get: {List.get(&2, It.Ty, Mp.Types(w), U32.to_nat(U32.add(2, w0))) == Some{It.Ty{p_nat, True{}}} : Maybe<&2, It.Ty>} =
        Equal.trans(Maybe<&2, It.Ty>, List.get(&2, It.Ty, Mp.Types(w), U32.to_nat(U32.add(2, w0))), Vd.Wasm.at(It.Ty, Mp.Types(w), U32.add(2, w0)), Some{It.Ty{p_nat, True{}}},
          Equal.sym(Maybe<&2, It.Ty>, Vd.Wasm.at(It.Ty, Mp.Types(w), U32.add(2, w0)), List.get(&2, It.Ty, Mp.Types(w), U32.to_nat(U32.add(2, w0))), vat.get(It.Ty, Mp.Types(w), U32.add(2, w0))),
          ht_w0)
      +hlt_t: {Nat.is_lt(U32.to_nat(U32.add(2, w0)), 2n+w) == True{} : Bool} =
        K.p2.fst({Nat.is_lt(U32.to_nat(U32.add(2, w0)), 2n+w) == True{} : Bool},
          K.P2({p_nat == U32.to_nat(Ob.Body.arity(U32.add(2, w0))) : Nat},
          K.P2({Nat.is_le(p_nat, 2n+w) == True{} : Bool}, {U32.is_lt(Ob.Body.arity(U32.add(2, w0)), 4294967295) == True{} : Bool})),
          mp_types.get(w, U32.add(2, w0), p_nat, True{}, hw, ht_get))
      +hne_max: {U32.is_eq(U32.add(2, w0), 4294967295) == False{} : Bool} =
        u32.lt.ne(U32.add(2, w0), 4294967295, u32.lt_max_of_le_lim(U32.add(2, w0), w, hw, K.lt.weak(U32.to_nat(U32.add(2, w0)), 2n+w, hlt_t)))
      +hne0: {U32.is_zero(U32.add(2, w0)) == False{} : Bool} = u32.not_zero_of_ne0(U32.add(2, w0), ty_tw_ne(U32.add(2, w0), 0, w, gs, a, r, ns, p_nat, 1n, ht_w0, {==}))
      +hne1: {U32.is_eq(U32.add(2, w0), 1) == False{} : Bool} = ty_tw_ne(U32.add(2, w0), 1, w, gs, a, r, ns, p_nat, 2n, ht_w0, {==})
      +ear: {Ob.Body.arity(Wd.Body.t(Em.Fun.body(seen, U32.add(2, w0), w0, c))) == w0 : U32} =
        Equal.trans(U32, Ob.Body.arity(Wd.Body.t(Em.Fun.body(seen, U32.add(2, w0), w0, c))), Ob.Body.arity(U32.add(2, w0)), w0,
          Equal.cong(U32, U32, z => Ob.Body.arity(z), Wd.Body.t(Em.Fun.body(seen, U32.add(2, w0), w0, c)), U32.add(2, w0), et_eq),
          body_arity.of_add2(w0, hne_max, hne0, hne1))
      (Wd.Seen.locals(seen),
       Equal.cong(U32, Wd.InitMask, z => Wd.InitMask{z, Wd.Seen.locals(seen), False{}, False{}},
         w0, Ob.Body.arity(Wd.Body.t(Em.Fun.body(seen, U32.add(2, w0), w0, c))),
         Equal.sym(U32, Ob.Body.arity(Wd.Body.t(Em.Fun.body(seen, U32.add(2, w0), w0, c))), w0, ear)))

# ==============================================================================
# Section 2: Multi-frame simulation invariants, call-stack & memory preservation
# ==============================================================================

# --- 2.1: Step budget K_step(w), HiFloor(k), CallsImp, Nat/Word helpers ---

def K_step(w: Nat) -> Nat:
  Nat.add(64n, Nat.mul(12n, w))

def HiFloor(k: Nat) -> U32:
  match k:
    case 0n: 32766
    case 1n+p: U32.sub(HiFloor(p), 10)

def hi_floor.ge_28681(k: Nat, h: {Nat.is_le(k, 15n) == True{} : Bool}) ->
  {U32.is_ge(HiFloor(k), 28681) == True{} : Bool}:
  match k h:
    case 0n _: {==}
    case 1n _: {==}
    case 2n _: {==}
    case 3n _: {==}
    case 4n _: {==}
    case 5n _: {==}
    case 6n _: {==}
    case 7n _: {==}
    case 8n _: {==}
    case 9n _: {==}
    case 10n _: {==}
    case 11n _: {==}
    case 12n _: {==}
    case 13n _: {==}
    case 14n _: {==}
    case 15n _: {==}
    case 16n+q hf: K.ff({U32.is_ge(HiFloor(16n+q), 28681) == True{} : Bool}, hf)

def hi_floor.sub8_ge_28674(k: Nat, h: {Nat.is_le(k, 15n) == True{} : Bool}) ->
  {U32.is_ge(U32.sub(HiFloor(k), 8), 28674) == True{} : Bool}:
  match k h:
    case 0n _: {==}
    case 1n _: {==}
    case 2n _: {==}
    case 3n _: {==}
    case 4n _: {==}
    case 5n _: {==}
    case 6n _: {==}
    case 7n _: {==}
    case 8n _: {==}
    case 9n _: {==}
    case 10n _: {==}
    case 11n _: {==}
    case 12n _: {==}
    case 13n _: {==}
    case 14n _: {==}
    case 15n _: {==}
    case 16n+q hf: K.ff({U32.is_ge(U32.sub(HiFloor(16n+q), 8), 28674) == True{} : Bool}, hf)

def hi_floor.sub10_eq(k: Nat, h: {Nat.is_le(k, 15n) == True{} : Bool}) ->
  {U32.sub(U32.sub(U32.sub(HiFloor(k), 8), 1), 1) == HiFloor(1n+k) : U32}:
  match k h:
    case 0n _: {==}
    case 1n _: {==}
    case 2n _: {==}
    case 3n _: {==}
    case 4n _: {==}
    case 5n _: {==}
    case 6n _: {==}
    case 7n _: {==}
    case 8n _: {==}
    case 9n _: {==}
    case 10n _: {==}
    case 11n _: {==}
    case 12n _: {==}
    case 13n _: {==}
    case 14n _: {==}
    case 15n _: {==}
    case 16n+q hf: K.ff({U32.sub(U32.sub(U32.sub(HiFloor(16n+q), 8), 1), 1) == HiFloor(17n+q) : U32}, hf)

def hi_floor.ge_10(k: Nat, h: {Nat.is_le(k, 15n) == True{} : Bool}) ->
  {U32.is_ge(HiFloor(k), 10) == True{} : Bool}:
  match k h:
    case 0n _: {==}
    case 1n _: {==}
    case 2n _: {==}
    case 3n _: {==}
    case 4n _: {==}
    case 5n _: {==}
    case 6n _: {==}
    case 7n _: {==}
    case 8n _: {==}
    case 9n _: {==}
    case 10n _: {==}
    case 11n _: {==}
    case 12n _: {==}
    case 13n _: {==}
    case 14n _: {==}
    case 15n _: {==}
    case 16n+q hf: K.ff({U32.is_ge(HiFloor(16n+q), 10) == True{} : Bool}, hf)

def u32.ge.trans(+a: U32, +b: U32, +c: U32,
  hab: {U32.is_ge(a, b) == True{} : Bool}, hbc: {U32.is_ge(b, c) == True{} : Bool}) ->
  {U32.is_ge(a, c) == True{} : Bool}:
  Op.u32.le.to_ge(a, c, Op.u32.le.trans(c, b, a, Op.u32.ge.to_le(b, c, hbc), Op.u32.ge.to_le(a, b, hab)))

def nat.le.zero(x: Nat) -> {Nat.is_le(0n, x) == True{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+_: {==}

def nat.sub.mono_l(a: Nat, b: Nat, c: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(a, c), Nat.sub(b, c)) == True{} : Bool}:
  match a b c h:
    case 0n 0n 0n h0: h0
    case 0n 1n+_ 0n h0: h0
    case 1n+_ 0n 0n h0: h0
    case 1n+_ 1n+_ 0n h0: h0
    case 0n b 1n+r _: nat.le.zero(Nat.sub(b, 1n+r))
    case 1n+p 0n 1n+r h0: K.ff({Nat.is_le(Nat.sub(1n+p, 1n+r), 0n) == True{} : Bool}, h0)
    case 1n+p 1n+q 1n+r h0: nat.sub.mono_l(p, q, r, h0)

def nat.sub.anti_r(a: Nat, b: Nat, c: Nat, h: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(a, c), Nat.sub(a, b)) == True{} : Bool}:
  match a b c h:
    case 0n _ _ _: {==}
    case 1n++p 0n 0n _: K.le.refl(1n+p)
    case 1n++p 0n 1n++r _: K.le.succ(Nat.sub(p, r), p, Xs.nat.sub.le_self(p, r))
    case 1n+p 1n+q 0n h0: K.ff({Nat.is_le(1n+p, Nat.sub(1n+p, 1n+q)) == True{} : Bool}, h0)
    case 1n+p 1n+q 1n+r h0: nat.sub.anti_r(p, q, r, h0)

def u32.sub.ge_mono(+a: U32, +b: U32, +c: U32, +d: U32,
  +hab: {U32.is_ge(a, b) == True{} : Bool}, +hcd: {U32.is_le(c, d) == True{} : Bool},
  +hd_le_b: {U32.is_le(d, b) == True{} : Bool}) ->
  {U32.is_ge(U32.sub(a, c), U32.sub(b, d)) == True{} : Bool}:
  +hab_n: {Nat.is_le(U32.to_nat(b), U32.to_nat(a)) == True{} : Bool} = (%Wd.u32.le.to_nat_eq(b, a) : {_ == True{} : Bool}; Op.u32.ge.to_le(a, b, hab))
  +hcd_n: {Nat.is_le(U32.to_nat(c), U32.to_nat(d)) == True{} : Bool} = (%Wd.u32.le.to_nat_eq(c, d) : {_ == True{} : Bool}; hcd)
  +hdb_n: {Nat.is_le(U32.to_nat(d), U32.to_nat(b)) == True{} : Bool} = (%Wd.u32.le.to_nat_eq(d, b) : {_ == True{} : Bool}; hd_le_b)
  +hca_n: {Nat.is_le(U32.to_nat(c), U32.to_nat(a)) == True{} : Bool} = K.le.trans(U32.to_nat(c), U32.to_nat(d), U32.to_nat(a), hcd_n, K.le.trans(U32.to_nat(d), U32.to_nat(b), U32.to_nat(a), hdb_n, hab_n))
  +es1: {U32.to_nat(U32.sub(b, d)) == Nat.sub(U32.to_nat(b), U32.to_nat(d)) : Nat} = Op.u32.sub.to_nat(b, d, hdb_n)
  +es2: {U32.to_nat(U32.sub(a, c)) == Nat.sub(U32.to_nat(a), U32.to_nat(c)) : Nat} = Op.u32.sub.to_nat(a, c, hca_n)
  Op.u32.le.to_ge(U32.sub(a, c), U32.sub(b, d),
    (%Equal.sym(Bool, U32.is_le(U32.sub(b, d), U32.sub(a, c)), Nat.is_le(U32.to_nat(U32.sub(b, d)), U32.to_nat(U32.sub(a, c))), Wd.u32.le.to_nat_eq(U32.sub(b, d), U32.sub(a, c))) : {_ == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(U32.sub(b, d)), Nat.sub(U32.to_nat(b), U32.to_nat(d)), es1) : {Nat.is_le(_, U32.to_nat(U32.sub(a, c))) == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(U32.sub(a, c)), Nat.sub(U32.to_nat(a), U32.to_nat(c)), es2) : {Nat.is_le(Nat.sub(U32.to_nat(b), U32.to_nat(d)), _) == True{} : Bool};
     K.le.trans(Nat.sub(U32.to_nat(b), U32.to_nat(d)), Nat.sub(U32.to_nat(a), U32.to_nat(d)), Nat.sub(U32.to_nat(a), U32.to_nat(c)),
       nat.sub.mono_l(U32.to_nat(b), U32.to_nat(a), U32.to_nat(d), hab_n),
       nat.sub.anti_r(U32.to_nat(a), U32.to_nat(c), U32.to_nat(d), hcd_n))))

def minus.hi_sub8(ge: Bool, +h0: U32, +d: U32, +h: U32,
  +h8: {U32.is_ge(h, 8) == True{} : Bool},
  +hge: {U32.is_ge(h0, h) == True{} : Bool},
  +hd7: {U32.is_le(d, 7) == True{} : Bool}) ->
  {U32.is_ge(H.minus(h0, d, ge), U32.sub(h, 8)) == True{} : Bool}:
  match ge:
    case True{}:
      %Equal.sym(U32, H.minus(h0, d, True{}), U32.sub(h0, d), H.minus.t(h0, d)) : {U32.is_ge(_, U32.sub(h, 8)) == True{} : Bool}
      u32.sub.ge_mono(h0, h, d, 8, hge, Op.u32.le.trans(d, 7, 8, hd7, {==}), Op.u32.ge.to_le(h, 8, h8))
    case False{}:
      +hd_lt_max: {U32.is_lt(d, 4294967295) == True{} : Bool} = Op.u32.le_lt_lt(d, 7, 4294967295, hd7, {==})
      +hd7_n: {Nat.is_le(U32.to_nat(d), 7n) == True{} : Bool} = (%Wd.u32.le.to_nat_eq(d, 7) : {_ == True{} : Bool}; hd7)
      +hinc_le8: {U32.is_le(U32.inc(d), 8) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_le(U32.inc(d), 8), Nat.is_le(U32.to_nat(U32.inc(d)), 8n), Wd.u32.le.to_nat_eq(U32.inc(d), 8)) : {_ == True{} : Bool};
         %Equal.sym(Nat, U32.to_nat(U32.inc(d)), 1n+U32.to_nat(d), In.u32.inc.to_nat(d, hd_lt_max)) : {Nat.is_le(_, 8n) == True{} : Bool}; hd7_n)
      %Equal.sym(U32, H.minus(h0, d, False{}), U32.sub(h0, U32.inc(d)), Op.minus.f.eq(h0, d, hd7)) : {U32.is_ge(_, U32.sub(h, 8)) == True{} : Bool}
      u32.sub.ge_mono(h0, h, U32.inc(d), 8, hge, hinc_le8, Op.u32.ge.to_le(h, 8, h8))

# General Hi bound under SlotAddr (subtracts at most 8 from St.Hi) and under small subtraction (subtracts at most 1)
def slot_addr.hi_sub8(+rbp: Word(64n), +s: U32, +h: U32,
  +h8: {U32.is_ge(h, 8) == True{} : Bool},
  +hge: {U32.is_ge(St.Hi(rbp), h) == True{} : Bool}) ->
  {U32.is_ge(St.Hi(Iv.SlotAddr(rbp, s)), U32.sub(h, 8)) == True{} : Bool}:
  +e1: {Iv.SlotAddr(rbp, s) == H.W64(H.minus(St.Hi(rbp), U32.shrn(s, 29n), U32.is_ge(St.Lo(rbp), U32.shln(s, 3n))), U32.sub(St.Lo(rbp), U32.shln(s, 3n))) : Word(64n)} =
    (%H.eta(rbp) : {Word.sub(64n, _, Op.SlotOff(s)) == H.W64(H.minus(St.Hi(rbp), U32.shrn(s, 29n), U32.is_ge(St.Lo(rbp), U32.shln(s, 3n))), U32.sub(St.Lo(rbp), U32.shln(s, 3n))) : Word(64n)};
     H.sub(St.Hi(rbp), St.Lo(rbp), U32.shrn(s, 29n), U32.shln(s, 3n)))
  +eh: {St.Hi(Iv.SlotAddr(rbp, s)) == H.minus(St.Hi(rbp), U32.shrn(s, 29n), U32.is_ge(St.Lo(rbp), U32.shln(s, 3n))) : U32} =
    Equal.trans(U32, St.Hi(Iv.SlotAddr(rbp, s)),
      St.Hi(H.W64(H.minus(St.Hi(rbp), U32.shrn(s, 29n), U32.is_ge(St.Lo(rbp), U32.shln(s, 3n))), U32.sub(St.Lo(rbp), U32.shln(s, 3n)))),
      H.minus(St.Hi(rbp), U32.shrn(s, 29n), U32.is_ge(St.Lo(rbp), U32.shln(s, 3n))),
      Equal.cong(Word(64n), U32, z => St.Hi(z), Iv.SlotAddr(rbp, s),
        H.W64(H.minus(St.Hi(rbp), U32.shrn(s, 29n), U32.is_ge(St.Lo(rbp), U32.shln(s, 3n))), U32.sub(St.Lo(rbp), U32.shln(s, 3n))), e1),
      H.hi.of(H.minus(St.Hi(rbp), U32.shrn(s, 29n), U32.is_ge(St.Lo(rbp), U32.shln(s, 3n))), U32.sub(St.Lo(rbp), U32.shln(s, 3n))))
  %Equal.sym(U32, St.Hi(Iv.SlotAddr(rbp, s)), H.minus(St.Hi(rbp), U32.shrn(s, 29n), U32.is_ge(St.Lo(rbp), U32.shln(s, 3n))), eh) : {U32.is_ge(_, U32.sub(h, 8)) == True{} : Bool}
  minus.hi_sub8(U32.is_ge(St.Lo(rbp), U32.shln(s, 3n)), St.Hi(rbp), U32.shrn(s, 29n), h, h8, hge, Op.shrn29.le7(s))

def minus0.hi_sub1(ge: Bool, +h0: U32, +h: U32,
  +h1: {U32.is_ge(h, 1) == True{} : Bool},
  +hge: {U32.is_ge(h0, h) == True{} : Bool}) ->
  {U32.is_ge(H.minus(h0, 0, ge), U32.sub(h, 1)) == True{} : Bool}:
  match ge:
    case True{}:
      %Equal.sym(U32, H.minus(h0, 0, True{}), U32.sub(h0, 0), H.minus.t(h0, 0)) : {U32.is_ge(_, U32.sub(h, 1)) == True{} : Bool}
      u32.sub.ge_mono(h0, h, 0, 1, hge, {==}, Op.u32.ge.to_le(h, 1, h1))
    case False{}:
      %Equal.sym(U32, H.minus(h0, 0, False{}), U32.sub(h0, 1), Op.minus.f.eq(h0, 0, {==})) : {U32.is_ge(_, U32.sub(h, 1)) == True{} : Bool}
      u32.sub.ge_mono(h0, h, 1, 1, hge, {==}, Op.u32.ge.to_le(h, 1, h1))

def sub_nat.hi_sub1(+a: Word(64n), +k: Nat, +h: U32,
  +h1: {U32.is_ge(h, 1) == True{} : Bool},
  +hge: {U32.is_ge(St.Hi(a), h) == True{} : Bool},
  +hk: {Nat.is_le(k, 160n) == True{} : Bool}) ->
  {U32.is_ge(St.Hi(Word.sub(64n, a, XW.U64.from_nat(k))), U32.sub(h, 1)) == True{} : Bool}:
  +ku = U32.from_nat(k)
  +eq: {XW.U64.from_nat(k) == H.W64(0, ku) : Word(64n)} = Ct.u64_from_nat.eq_w64(k, N.fits.le(32n, k, 160n, hk, {==}))
  %Equal.sym(Word(64n), XW.U64.from_nat(k), H.W64(0, ku), eq) :
    {U32.is_ge(St.Hi(Word.sub(64n, a, _)), U32.sub(h, 1)) == True{} : Bool}
  +es: {Word.sub(64n, a, H.W64(0, ku)) == H.W64(H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), ku)), U32.sub(St.Lo(a), ku)) : Word(64n)} =
    (%H.eta(a) : {Word.sub(64n, _, H.W64(0, ku)) == H.W64(H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), ku)), U32.sub(St.Lo(a), ku)) : Word(64n)};
     H.sub(St.Hi(a), St.Lo(a), 0, ku))
  +eh: {St.Hi(Word.sub(64n, a, H.W64(0, ku))) == H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), ku)) : U32} =
    Equal.trans(U32, St.Hi(Word.sub(64n, a, H.W64(0, ku))),
      St.Hi(H.W64(H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), ku)), U32.sub(St.Lo(a), ku))),
      H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), ku)),
      Equal.cong(Word(64n), U32, z => St.Hi(z), Word.sub(64n, a, H.W64(0, ku)), H.W64(H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), ku)), U32.sub(St.Lo(a), ku)), es),
      H.hi.of(H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), ku)), U32.sub(St.Lo(a), ku)))
  %Equal.sym(U32, St.Hi(Word.sub(64n, a, H.W64(0, ku))), H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), ku)), eh) : {U32.is_ge(_, U32.sub(h, 1)) == True{} : Bool}
  minus0.hi_sub1(U32.is_ge(St.Lo(a), ku), St.Hi(a), h, h1, hge)

# CallsImp: cs is obtained from cs0 by 0 or more XE.Calls.tail steps (lives in Data!)
type CallsTrace<+cs0: List<&2, Nat>> is Data:
  CallsTrace.refl{}
  CallsTrace.tail{prev: CallsTrace<cs0>}

def CallsTrace.cs(+cs0: List<&2, Nat>, t: CallsTrace<cs0>) -> List<&2, Nat>:
  match t:
    case CallsTrace.refl{}: cs0
    case CallsTrace.tail{prev}: XE.Calls.tail(CallsTrace.cs(cs0, prev))

def CallsImp(+cs0: List<&2, Nat>, +cs: List<&2, Nat>) -> Data:
  Sigma<&2, &2, CallsTrace<cs0>, t => {CallsTrace.cs(cs0, t) == cs : List<&2, Nat>}>

def calls_imp.refl(+cs0: List<&2, Nat>) -> CallsImp(cs0, cs0):
  (CallsTrace.refl{}, {==})

def calls_imp.tail(+cs0: List<&2, Nat>, +cs: List<&2, Nat>, p: CallsImp(cs0, cs)) ->
  CallsImp(cs0, XE.Calls.tail(cs)):
  (t, e) = p
  (CallsTrace.tail{t}, Equal.cong(List<&2, Nat>, List<&2, Nat>, z => XE.Calls.tail(z), CallsTrace.cs(cs0, t), cs, e))

def calls_holds.tail(cs: List<&2, Nat>, h: {X86.X86.holds(cs, 16n) == True{} : Bool}) ->
  {X86.X86.holds(XE.Calls.tail(cs), 16n) == True{} : Bool}:
  match cs h:
    case Nil{} _: {==}
    case Con{+c, +rest} h0: K.and.r(Nat.is_le(16n, c), X86.X86.holds(rest, 16n), h0)

def calls_trace.holds(+cs0: List<&2, Nat>, t: CallsTrace<cs0>, h: {X86.X86.holds(cs0, 16n) == True{} : Bool}) ->
  {X86.X86.holds(CallsTrace.cs(cs0, t), 16n) == True{} : Bool}:
  match t:
    case CallsTrace.refl{}: h
    case CallsTrace.tail{+prev}: calls_holds.tail(CallsTrace.cs(cs0, prev), calls_trace.holds(cs0, prev, h))

def calls_imp.holds(+cs0: List<&2, Nat>, +cs: List<&2, Nat>, p: CallsImp(cs0, cs),
  h: {X86.X86.holds(cs0, 16n) == True{} : Bool}) -> {X86.X86.holds(cs, 16n) == True{} : Bool}:
  (t, e) = p
  %e : {X86.X86.holds(_, 16n) == True{} : Bool}
  calls_trace.holds(cs0, t, h)

def calls_holds.deny_absurd(cs: List<&2, Nat>, +k: Nat,
  +hk: {Nat.is_le(k, 16n) == True{} : Bool},
  hdeny: {XE.Calls.grant(cs, k) == False{} : Bool},
  hcs: {X86.X86.holds(cs, 16n) == True{} : Bool}) -> {True{} == False{} : Bool}:
  match cs hdeny hcs:
    case Nil{} hd _: hd
    case Con{+c, +rest} hd hc:
      +h16c: {Nat.is_le(16n, c) == True{} : Bool} = K.and.l(Nat.is_le(16n, c), X86.X86.holds(rest, 16n), hc)
      +hkc: {Nat.is_le(k, c) == True{} : Bool} = K.le.trans(k, 16n, c, hk, h16c)
      Equal.trans(Bool, True{}, Nat.is_le(k, c), False{}, Equal.sym(Bool, Nat.is_le(k, c), True{}, hkc), hd)

def calls_holds.false_of_deny.go(b: Bool, +cs0: List<&2, Nat>, +cs: List<&2, Nat>, +k: Nat,
  +eb: {X86.X86.holds(cs0, 16n) == b : Bool},
  +hk: {Nat.is_le(k, 16n) == True{} : Bool},
  +hdeny: {XE.Calls.grant(cs, k) == False{} : Bool},
  p: CallsImp(cs0, cs)) -> {b == False{} : Bool}:
  match b eb:
    case False{} _: {==}
    case True{} eb0: calls_holds.deny_absurd(cs, k, hk, hdeny, calls_imp.holds(cs0, cs, p, eb0))

def calls_holds.false_of_deny(+cs0: List<&2, Nat>, +cs: List<&2, Nat>, +k: Nat,
  +hk: {Nat.is_le(k, 16n) == True{} : Bool},
  +hdeny: {XE.Calls.grant(cs, k) == False{} : Bool},
  p: CallsImp(cs0, cs)) -> {X86.X86.holds(cs0, 16n) == False{} : Bool}:
  calls_holds.false_of_deny.go(X86.X86.holds(cs0, 16n), cs0, cs, k, {==}, hk, hdeny, p)

# --- 2.2: SimWorld & SimEnv ---

type IoState is Data:
  IoState{batch: Maybe<&2, Word(64n)>, stdin: Bs(), stdout: Bs(), mode: XE.Mode}

def Env.io(e: Mc.Env) -> IoState:
  match e:
    case Mc.Env{_, _, _, _, batch, _, _, _, _, _, _, _, stdin, stdout, mode}:
      IoState{batch, stdin, stdout, mode}

type SimWorld is Data:
  SimWorld{
    ss: List<&2, Sl.Slot>, n: Nu.Nums,
    w: Nat, a: Nat, r: Nat, ns: Bs(),
    argc: Word(64n), tab: Ex.Wasm.Tab,
    fx: Ex.Wasm.Fixed, pages: Word(64n),
    bss: U32, lo: U32, hi: U32, m0: XM.Bytes,
    xb_init: XM.Bytes, e0_calls: List<&2, Nat>,
    rbp_top: Word(64n), rsp_top: Word(64n), rip_top: Word(64n),
    bound_top: Word(64n), tw_top: Bool,
    efx_types: {Ex.Wasm.Fixed.types(fx) == It.Tys.types(Mp.Types(w)) : List<&2, Sx.Wasm.Functype>},
    efx_funcs: {Ex.Wasm.Fixed.funcs(fx) == F.Fns.funcs(Sl.Slots.fns(ss, n)) : List<&2, Sx.Wasm.Func>},
    efx_canon: {Ex.Wasm.Fixed.canon(fx) == Ar.Count(2n+w, 0n) : List<&2, U32>},
    efx_pages: {Ex.Wasm.Fixed.pages(fx) == pages : Word(64n)},
    etab: {tab == Tb.Table(List.length(&2, Sl.Slot, ss)) : Ex.Wasm.Tab},
    io_top: IoState}

def SimWorld.ss(sw: SimWorld) -> List<&2, Sl.Slot>:
  match sw:
    case SimWorld{ss, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: ss

def SimWorld.n(sw: SimWorld) -> Nu.Nums:
  match sw:
    case SimWorld{_, n, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: n

def SimWorld.w(sw: SimWorld) -> Nat:
  match sw:
    case SimWorld{_, _, w, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: w

def SimWorld.a(sw: SimWorld) -> Nat:
  match sw:
    case SimWorld{_, _, _, a, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: a

def SimWorld.r(sw: SimWorld) -> Nat:
  match sw:
    case SimWorld{_, _, _, _, r, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: r

def SimWorld.ns(sw: SimWorld) -> Bs():
  match sw:
    case SimWorld{_, _, _, _, _, ns, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: ns

def SimWorld.argc(sw: SimWorld) -> Word(64n):
  match sw:
    case SimWorld{_, _, _, _, _, _, argc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: argc

def SimWorld.tab(sw: SimWorld) -> Ex.Wasm.Tab:
  match sw:
    case SimWorld{_, _, _, _, _, _, _, tab, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: tab

def SimWorld.fx(sw: SimWorld) -> Ex.Wasm.Fixed:
  match sw:
    case SimWorld{_, _, _, _, _, _, _, _, fx, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: fx

def SimWorld.pages(sw: SimWorld) -> Word(64n):
  match sw:
    case SimWorld{_, _, _, _, _, _, _, _, _, pages, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: pages

def SimWorld.bss(sw: SimWorld) -> U32:
  match sw:
    case SimWorld{_, _, _, _, _, _, _, _, _, _, bss, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: bss

def SimWorld.lo(sw: SimWorld) -> U32:
  match sw:
    case SimWorld{_, _, _, _, _, _, _, _, _, _, _, lo, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: lo

def SimWorld.hi(sw: SimWorld) -> U32:
  match sw:
    case SimWorld{_, _, _, _, _, _, _, _, _, _, _, _, hi, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: hi

def SimWorld.m0(sw: SimWorld) -> XM.Bytes:
  match sw:
    case SimWorld{_, _, _, _, _, _, _, _, _, _, _, _, _, m0, _, _, _, _, _, _, _, _, _, _, _, _, _}: m0

def SimWorld.xb_init(sw: SimWorld) -> XM.Bytes:
  match sw:
    case SimWorld{_, _, _, _, _, _, _, _, _, _, _, _, _, _, xb_init, _, _, _, _, _, _, _, _, _, _, _, _}: xb_init

def SimWorld.e0_calls(sw: SimWorld) -> List<&2, Nat>:
  match sw:
    case SimWorld{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e0_calls, _, _, _, _, _, _, _, _, _, _, _}: e0_calls

def SimWorld.rbp_top(sw: SimWorld) -> Word(64n):
  match sw:
    case SimWorld{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rbp_top, _, _, _, _, _, _, _, _, _, _}: rbp_top

def SimWorld.rsp_top(sw: SimWorld) -> Word(64n):
  match sw:
    case SimWorld{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rsp_top, _, _, _, _, _, _, _, _, _}: rsp_top

def SimWorld.rip_top(sw: SimWorld) -> Word(64n):
  match sw:
    case SimWorld{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rip_top, _, _, _, _, _, _, _, _}: rip_top

def SimWorld.bound_top(sw: SimWorld) -> Word(64n):
  match sw:
    case SimWorld{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bound_top, _, _, _, _, _, _, _}: bound_top

def SimWorld.tw_top(sw: SimWorld) -> Bool:
  match sw:
    case SimWorld{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, tw_top, _, _, _, _, _, _}: tw_top

def SimWorld.io_top(sw: SimWorld) -> IoState:
  match sw:
    case SimWorld{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, io_top}: io_top

def SimWorld.cn(+sw: SimWorld) -> V.Cn:
  Va.Cn(SimWorld.w(sw), Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw)), SimWorld.a(sw), SimWorld.r(sw), SimWorld.ns(sw))

def SimWorld.nf(sw: SimWorld) -> U32:
  U32.from_nat(List.length(&2, Sl.Slot, SimWorld.ss(sw)))

type SimEnv<+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store> is Data:
  SimEnv{
    ebss: {Mc.Env.bss(e) == SimWorld.bss(sw) : U32},
    elo: {Mc.Env.lo(e) == SimWorld.lo(sw) : U32},
    ehi: {Mc.Env.hi(e) == SimWorld.hi(sw) : U32},
    em0: {Mc.Env.m0(e) == SimWorld.m0(sw) : XM.Bytes},
    epages: {Ct.Env.pages(e) == SimWorld.pages(sw) : Word(64n)},
    hcalls: CallsImp(SimWorld.e0_calls(sw), Ca.Env.calls(e)),
    hfw: Wd.FnWorld(e, xb, SimWorld.ss(sw), SimWorld.n(sw), SimWorld.w(sw), SimWorld.a(sw), SimWorld.r(sw), SimWorld.ns(sw)),
    hsr: Wd.StoreRel(e, xb, ws, SimWorld.nf(sw), SimWorld.argc(sw), SimWorld.tab(sw)),
    hgl_t: Xs.AllTyped(Ex.Wasm.Store.globals(ws), True{}),
    hcs: St.CodeSame(xb, SimWorld.m0(sw)),
    hmem_top: Wd.CallMemEq(SimWorld.xb_init(sw), xb, SimWorld.bound_top(sw)),
    eio: {Env.io(e) == SimWorld.io_top(sw) : IoState}}

# --- 2.3: SimLabels (intra-frame if/when label stack) ---

def OutMatches(o: T.Out, want: List<&2, Bool>) -> Data:
  match o:
    case T.Out.live{vs}: {vs == want : List<&2, Bool>}
    case T.Out.dead{}: Unit

type SimLabels<+ctx: Ob.Ctx, +m: U32, +peak0: U32, +n: Nu.Nums, +cn: V.Cn, +tw: Bool,
  +w_labels: List<&2, Ex.Wasm.Label>, +tail_bs: Bs(), +tout_cur: T.Out, +mask_cur: Wd.InitMask> is Data:
  SimLabels.nil{
    ewl: {w_labels == Nil{} : List<&2, Ex.Wasm.Label>},
    etb: {tail_bs == Xe.Pure.bytes(o => Ob.X.epilogue(o), Nil{}) : Bs()},
    hret: OutMatches(tout_cur, [tw])}

  SimLabels.if_then{
    bs_b: Bs(), rest: List<&2, Em.Instr>, outer_tail: Bs(),
    w_outer: List<&2, Ex.Wasm.Label>, h_stk: Nat,
    d_after: U32, p_after: U32, ps_after: U32,
    vs0: List<&2, Bool>, tout_outer: T.Out, mask_outer: Wd.InitMask,
    ewl: {w_labels == Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(rest, n), Nil{}), h_stk, Nil{}}, w_outer} : List<&2, Ex.Wasm.Label>},
    etb: {tail_bs == Xe.Pure.bytes(o => Ob.Out.jmp(List.length(&2, Word(8n), bs_b), o), K.app(Word(8n), bs_b, Xe.Code.bytes(rest, ctx, d_after, n, outer_tail))) : Bs()},
    hml: Wd.MaskLe(mask_outer, mask_cur),
    hmatch: OutMatches(tout_cur, Con{True{}, vs0}),
    ed_after: {U32.to_nat(d_after) == 1n+List.length(&2, Bool, vs0) : Nat},
    hd_le: {U32.is_le(d_after, p_after) == True{} : Bool},
    hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d_after, p_after, ps_after})), peak0) == True{} : Bool},
    htyp_r: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, vs0}) == Some{tout_outer} : Maybe<&2, T.Out>},
    hseen_r: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
    hdef_r: {Wd.DefInit(rest, mask_outer) == True{} : Bool},
    hca_r: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
    hmn_o: {U32.is_le(Wd.InitMask.n(mask_outer), m) == True{} : Bool},
    outer: SimLabels<ctx, m, peak0, n, cn, tw, w_outer, outer_tail, tout_outer, mask_outer>}

  SimLabels.if_else{
    rest: List<&2, Em.Instr>, outer_tail: Bs(),
    w_outer: List<&2, Ex.Wasm.Label>, h_stk: Nat,
    d_after: U32, p_after: U32, ps_after: U32,
    vs0: List<&2, Bool>, tout_outer: T.Out, mask_outer: Wd.InitMask,
    ewl: {w_labels == Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(rest, n), Nil{}), h_stk, Nil{}}, w_outer} : List<&2, Ex.Wasm.Label>},
    etb: {tail_bs == Xe.Code.bytes(rest, ctx, d_after, n, outer_tail) : Bs()},
    hml: Wd.MaskLe(mask_outer, mask_cur),
    hmatch: OutMatches(tout_cur, Con{True{}, vs0}),
    ed_after: {U32.to_nat(d_after) == 1n+List.length(&2, Bool, vs0) : Nat},
    hd_le: {U32.is_le(d_after, p_after) == True{} : Bool},
    hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d_after, p_after, ps_after})), peak0) == True{} : Bool},
    htyp_r: {T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, vs0}) == Some{tout_outer} : Maybe<&2, T.Out>},
    hseen_r: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
    hdef_r: {Wd.DefInit(rest, mask_outer) == True{} : Bool},
    hca_r: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
    hmn_o: {U32.is_le(Wd.InitMask.n(mask_outer), m) == True{} : Bool},
    outer: SimLabels<ctx, m, peak0, n, cn, tw, w_outer, outer_tail, tout_outer, mask_outer>}

  SimLabels.when{
    rest: List<&2, Em.Instr>, outer_tail: Bs(),
    w_outer: List<&2, Ex.Wasm.Label>, h_stk: Nat,
    d_after: U32, p_after: U32, ps_after: U32,
    vs0: List<&2, Bool>, tout_outer: T.Out, mask_outer: Wd.InitMask,
    ewl: {w_labels == Con{Ex.Wasm.Label{0n, None{}, C.As.code(Lo.Low.code(rest, n), Nil{}), h_stk, Nil{}}, w_outer} : List<&2, Ex.Wasm.Label>},
    etb: {tail_bs == Xe.Code.bytes(rest, ctx, d_after, n, outer_tail) : Bs()},
    hml: Wd.MaskLe(mask_outer, mask_cur),
    hmatch: OutMatches(tout_cur, vs0),
    ed_after: {U32.to_nat(d_after) == List.length(&2, Bool, vs0) : Nat},
    hd_le: {U32.is_le(d_after, p_after) == True{} : Bool},
    hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d_after, p_after, ps_after})), peak0) == True{} : Bool},
    htyp_r: {T.As.typed(Lo.Low.code(rest, n), cn, tw, vs0) == Some{tout_outer} : Maybe<&2, T.Out>},
    hseen_r: {T.As.seen(Lo.Low.code(rest, n), cn, U32.to_nat(m)) == True{} : Bool},
    hdef_r: {Wd.DefInit(rest, mask_outer) == True{} : Bool},
    hca_r: {Wd.CallArityOk(rest, n, cn) == True{} : Bool},
    hmn_o: {U32.is_le(Wd.InitMask.n(mask_outer), m) == True{} : Bool},
    outer: SimLabels<ctx, m, peak0, n, cn, tw, w_outer, outer_tail, tout_outer, mask_outer>}

def sim_labels.advance_mask(+ctx: Ob.Ctx, +m: U32, +peak0: U32, +n: Nu.Nums, +cn: V.Cn, +tw: Bool,
  +wl: List<&2, Ex.Wasm.Label>, +tb: Bs(), +to: T.Out, +m1: Wd.InitMask, +m2: Wd.InitMask,
  +h12: Wd.MaskLe(m1, m2), ls: SimLabels<ctx, m, peak0, n, cn, tw, wl, tb, to, m1>) ->
  SimLabels<ctx, m, peak0, n, cn, tw, wl, tb, to, m2>:
  match ls:
    case SimLabels.nil{ewl, etb, hret}: SimLabels.nil{ewl, etb, hret}
    case SimLabels.if_then{+bs_b, +rest, +ot, +wo, +hs, +da, +pa, +psa, +vs0, +too, +mo, ewl, etb, hml, hm, ed, hd, hp, ht, hse, hdf, hca, hmn, out}:
      SimLabels.if_then{bs_b, rest, ot, wo, hs, da, pa, psa, vs0, too, mo, ewl, etb, Wd.mask_le.trans(mo, m1, m2, hml, h12), hm, ed, hd, hp, ht, hse, hdf, hca, hmn, out}
    case SimLabels.if_else{+rest, +ot, +wo, +hs, +da, +pa, +psa, +vs0, +too, +mo, ewl, etb, hml, hm, ed, hd, hp, ht, hse, hdf, hca, hmn, out}:
      SimLabels.if_else{rest, ot, wo, hs, da, pa, psa, vs0, too, mo, ewl, etb, Wd.mask_le.trans(mo, m1, m2, hml, h12), hm, ed, hd, hp, ht, hse, hdf, hca, hmn, out}
    case SimLabels.when{+rest, +ot, +wo, +hs, +da, +pa, +psa, +vs0, +too, +mo, ewl, etb, hml, hm, ed, hd, hp, ht, hse, hdf, hca, hmn, out}:
      SimLabels.when{rest, ot, wo, hs, da, pa, psa, vs0, too, mo, ewl, etb, Wd.mask_le.trans(mo, m1, m2, hml, h12), hm, ed, hd, hp, ht, hse, hdf, hca, hmn, out}

# Total number of active Wasm labels across a caller stack (for exact lower bound on X86 steps!)
def Frame.label_count(f: Ex.Wasm.Frame) -> Nat:
  match f:
    case Ex.Wasm.Frame{_, ls, _, _, _}: List.length(&2, Ex.Wasm.Label, ls)

def Callers.label_count(cs: List<&2, Ex.Wasm.Frame>) -> Nat:
  match cs:
    case Nil{}: 0n
    case Con{f, rest}: Nat.add(Frame.label_count(f), Callers.label_count(rest))

def TotalLabels(f: Ex.Wasm.Frame, cs: List<&2, Ex.Wasm.Frame>) -> Nat:
  Nat.add(Frame.label_count(f), Callers.label_count(cs))

# --- 2.4: SimCallers (suspended callers above current rbp_cur) ---

def SavePadDist(base: U32) -> Nat:
  +sn = U32.min(base, 8)
  Nat.add(Nat.mul(8n, U32.to_nat(sn)), Bool.pick(Nat, U32.is_eq(U32.and(sn, 1), 1), 8n, 0n))

type SimCallers<+sw: SimWorld, +xb: XM.Bytes, +w_callers: List<&2, Ex.Wasm.Frame>, +rbp_cur: Word(64n), +tw_cur: Bool> is Data:
  SimCallers.top{
    ewc: {w_callers == Nil{} : List<&2, Ex.Wasm.Frame>},
    etw: {tw_cur == SimWorld.tw_top(sw) : Bool},
    erbp: {St.Bytes.load64(xb, rbp_cur) == SimWorld.rbp_top(sw) : Word(64n)},
    eret: {St.Bytes.load64(xb, Word.add(64n, rbp_cur, XW.U64.from_nat(8n))) == SimWorld.rip_top(sw) : Word(64n)},
    ersp: {Word.add(64n, Word.add(64n, rbp_cur, XW.U64.from_nat(8n)), XW.U64.from_nat(8n)) == SimWorld.rsp_top(sw) : Word(64n)},
    hrbp_top: {XW.U64.le_u(rbp_cur, SimWorld.bound_top(sw)) == True{} : Bool}}

  SimCallers.fast{
    rest: List<&2, Em.Instr>, tail_bs: Bs(), w_labels: List<&2, Ex.Wasm.Label>,
    locs: List<&2, Sx.Wasm.Value>, mask: Wd.InitMask,
    m: U32, peak0: U32, p_after: U32, ps_after: U32, tw_c: Bool, tout_c: T.Out,
    rbp_c: Word(64n), rsp_c: Word(64n), rip_ret: Word(64n),
    w_outer: List<&2, Ex.Wasm.Frame>,
    ewc: {w_callers == Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), w_labels, 1n, Nil{}, locs}, w_outer} : List<&2, Ex.Wasm.Frame>},
    erbp: {St.Bytes.load64(xb, rbp_cur) == rbp_c : Word(64n)},
    eret: {St.Bytes.load64(xb, Word.add(64n, rbp_cur, XW.U64.from_nat(8n))) == rip_ret : Word(64n)},
    ersp: {Word.add(64n, Word.add(64n, rbp_cur, XW.U64.from_nat(8n)), XW.U64.from_nat(8n)) == rsp_c : Word(64n)},
    hb_le_sp1: {XW.U64.le_u(Iv.SlotAddr(rbp_cur, 1), Word.sub(64n, rsp_c, XW.U64.from_nat(8n))) == True{} : Bool},
    hb_le_outer: {XW.U64.le_u(Iv.SlotAddr(rbp_cur, 1), Iv.SlotAddr(rbp_c, 1)) == True{} : Bool},
    hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
    hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
    hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
    hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, w_outer))) == True{} : Bool},
    hnc_c: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
    hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
    hm_c: {U32.is_lt(m, 4294967294) == True{} : Bool},
    hpk_c: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
    hlm_c: Wd.LocalsMatch(xb, rbp_c, locs, mask, 0),
    hfl_c: Op.LocalsFit(0, locs, m),
    hloc_t_c: Xs.AllTyped(locs, tw_c),
    hloc_len_c: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
    hmn_le_c: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
    hd_le_c: {U32.is_le(1, p_after) == True{} : Bool},
    hp_le_c: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{1, p_after, ps_after})), peak0) == True{} : Bool},
    htyp_c: {T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw_c, [tw_cur]) == Some{tout_c} : Maybe<&2, T.Out>},
    hseen_c: {T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
    hdef_c: {Wd.DefInit(rest, mask) == True{} : Bool},
    hca_c: {Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
    hc_ret: Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, 1, SimWorld.n(sw), tail_bs),
      SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), rip_ret),
    labels_c: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw_c, w_labels, tail_bs, tout_c, mask>,
    outer: SimCallers<sw, xb, w_outer, rbp_c, tw_c>}

  SimCallers.slow{
    rest: List<&2, Em.Instr>, tail_bs: Bs(), w_labels: List<&2, Ex.Wasm.Label>,
    locs: List<&2, Sx.Wasm.Value>, mask: Wd.InitMask,
    m: U32, peak0: U32, base: U32, p_after: U32, ps_after: U32, tw_c: Bool, tout_c: T.Out,
    rbp_c: Word(64n), rsp_c: Word(64n), rip_ret: Word(64n), rs0: XE.Regs,
    stk_rest: List<&2, Sx.Wasm.Value>, vs_rest: List<&2, Bool>,
    w_outer: List<&2, Ex.Wasm.Frame>,
    ewc: {w_callers == Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), w_labels, 1n, stk_rest, locs}, w_outer} : List<&2, Ex.Wasm.Frame>},
    erbp: {St.Bytes.load64(xb, rbp_cur) == rbp_c : Word(64n)},
    eret: {St.Bytes.load64(xb, Word.add(64n, rbp_cur, XW.U64.from_nat(8n))) == rip_ret : Word(64n)},
    ersp: {Word.add(64n, Word.add(64n, rbp_cur, XW.U64.from_nat(8n)), XW.U64.from_nat(8n)) == Word.sub(64n, rsp_c, XW.U64.from_nat(SavePadDist(base))) : Word(64n)},
    hb_le_sp1: {XW.U64.le_u(Iv.SlotAddr(rbp_cur, 1), Word.sub(64n, rsp_c, XW.U64.from_nat(8n))) == True{} : Bool},
    hb_le_call: {XW.U64.le_u(Iv.SlotAddr(rbp_cur, 1), Word.sub(64n, rsp_c, XW.U64.from_nat(Nat.add(SavePadDist(base), 8n)))) == True{} : Bool},
    hb_le_outer: {XW.U64.le_u(Iv.SlotAddr(rbp_cur, 1), Iv.SlotAddr(rbp_c, 1)) == True{} : Bool},
    hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
    hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
    hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
    hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, w_outer))) == True{} : Bool},
    hsp_c_hi: {U32.is_ge(St.Hi(rsp_c), 28673) == True{} : Bool},
    hsp_c_le: {XW.U64.le_u(rsp_c, XEl.Stack.rsp()) == True{} : Bool},
    hnc_c: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
    hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
    hm_c: {U32.is_lt(m, 4294967294) == True{} : Bool},
    hpk_c: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
    hlm_c: Wd.LocalsMatch(xb, rbp_c, locs, mask, 0),
    hfl_c: Op.LocalsFit(0, locs, m),
    hloc_t_c: Xs.AllTyped(locs, tw_c),
    hloc_len_c: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
    hmn_le_c: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
    hok_base: Op.SlotOk(Ob.Ctx{m, Ob.Spills.of(peak0)}, base),
    ebase_len: {U32.to_nat(base) == List.length(&2, Sx.Wasm.Value, stk_rest) : Nat},
    hbase_lt_max: {U32.is_lt(base, 4294967295) == True{} : Bool},
    habove: Op.AboveSpill(Iv.SlotAddr(rbp_cur, 1), rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk_rest),
    hsav: Ct.SavedAt(xb, rsp_c, 0n, Ca.SlotRegList(U32.to_nat(U32.min(base, 8)), 0), rs0),
    hstk0: Iv.StackRel(rs0, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk_rest),
    hst0: Wd.StackTyped(stk_rest, vs_rest),
    hd_le_c: {U32.is_le(U32.inc(base), p_after) == True{} : Bool},
    hp_le_c: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.inc(base), p_after, ps_after})), peak0) == True{} : Bool},
    htyp_c: {T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw_c, Con{tw_cur, vs_rest}) == Some{tout_c} : Maybe<&2, T.Out>},
    hseen_c: {T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
    hdef_c: {Wd.DefInit(rest, mask) == True{} : Bool},
    hca_c: {Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
    hc_ret: Mc.CodeSpan(K.app(Word(8n), Ca.CallSlow.resume_bs(base, Ob.Ctx{m, Ob.Spills.of(peak0)}),
      Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.inc(base), SimWorld.n(sw), tail_bs)),
      SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), rip_ret),
    labels_c: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw_c, w_labels, tail_bs, tout_c, mask>,
    outer: SimCallers<sw, xb, w_outer, rbp_c, tw_c>}

# --- 2.5: Preservation of SimCallers and SimEnv under CallMemEq ---

def slot_addr1.lt_self(+rbp: Word(64n), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +hle: {XW.U64.le_u(rbp, XEl.Stack.rsp()) == True{} : Bool}) ->
  {XW.U64.lt_u(Iv.SlotAddr(rbp, 1), rbp) == True{} : Bool}:
  +hhi73 = u32.ge.trans(St.Hi(rbp), 28681, 28673, hhi, {==})
  +es1: {Iv.SlotAddr(rbp, 1) == Word.sub(64n, rbp, H.W64(0, 8)) : Word(64n)} = {==}
  %Equal.sym(Word(64n), Iv.SlotAddr(rbp, 1), Word.sub(64n, rbp, H.W64(0, 8)), es1) : {XW.U64.lt_u(_, rbp) == True{} : Bool}
  Op.sub_small.lt(rbp, 8, hhi73, {==})

def word.adc_zero_t(w: Nat, x: Word(w)) -> {Word.adc(w, x, Word.zero(w), False{}, True{}) == Word.inc(w, x) : Word(w)}:
  match w x:
    case 0n WNil{}: {==}
    case 1n+p WCon{False{}, +t}:
      W.con.eq(p, True{}, Word.adc(p, t, Word.zero(p), False{}, False{}), t, W.adc.zero(p, t))
    case 1n+p WCon{True{}, +t}:
      W.con.eq(p, False{}, Word.adc(p, t, Word.zero(p), False{}, True{}), Word.inc(p, t), word.adc_zero_t(p, t))

def plus_zero_ge_t(h: U32) -> {H.plus(h, 0, True{}) == U32.inc(h) : U32}:
  match h:
    case U32{+wh}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, wh, H.bits(0), False{}, True{}), Word.inc(32n, wh),
        word.adc_zero_t(32n, wh))

def plus_zero_ge(c: Bool, +h: U32, +hlt: {U32.is_lt(h, 4294967295) == True{} : Bool}) ->
  {U32.is_ge(H.plus(h, 0, c), h) == True{} : Bool}:
  match c:
    case False{}:
      %Equal.sym(U32, H.plus(h, 0, False{}), U32.add(h, 0), H.plus.f(h, 0)) : {U32.is_ge(_, h) == True{} : Bool}
      %Equal.sym(U32, U32.add(h, 0), h, H.u32.add.zero(h)) : {U32.is_ge(_, h) == True{} : Bool}
      Op.u32.le.to_ge(h, h, Op.u32.le.refl(h))
    case True{}:
      %Equal.sym(U32, H.plus(h, 0, True{}), U32.inc(h), plus_zero_ge_t(h)) : {U32.is_ge(_, h) == True{} : Bool}
      Op.u32.le.to_ge(U32.inc(h), h, Wd.u32.lt.to_le(h, U32.inc(h), Wd.u32.lt.inc(h, hlt)))

def rbp.lt_rbp8(+rbp: Word(64n), +hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
  +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +hle: {XW.U64.le_u(rbp, XEl.Stack.rsp()) == True{} : Bool}) ->
  {XW.U64.lt_u(rbp, Word.add(64n, rbp, XW.U64.from_nat(8n))) == True{} : Bool}:
  (_, _) = hr8
  +r8 = Word.add(64n, rbp, XW.U64.from_nat(8n))
  +hhi_le32k: {U32.is_le(St.Hi(rbp), 32767) == True{} : Bool} = Iv.stack_hi.le_32767(rbp, hle)
  +hhi_lt_max: {U32.is_lt(St.Hi(rbp), 4294967295) == True{} : Bool} = Op.u32.le_lt_lt(St.Hi(rbp), 32767, 4294967295, hhi_le32k, {==})
  +er8_eq: {r8 == H.W64(H.plus(St.Hi(rbp), 0, H.carry(St.Lo(rbp), 8)), U32.add(St.Lo(rbp), 8)) : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, rbp, H.W64(0, 8)), Word.add(64n, H.W64(St.Hi(rbp), St.Lo(rbp)), H.W64(0, 8)),
      H.W64(H.plus(St.Hi(rbp), 0, H.carry(St.Lo(rbp), 8)), U32.add(St.Lo(rbp), 8)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, H.W64(0, 8)), rbp, H.W64(St.Hi(rbp), St.Lo(rbp)), Equal.sym(Word(64n), H.W64(St.Hi(rbp), St.Lo(rbp)), rbp, H.eta(rbp))),
      H.add(St.Hi(rbp), St.Lo(rbp), 0, 8))
  +ehi_r8: {St.Hi(r8) == H.plus(St.Hi(rbp), 0, H.carry(St.Lo(rbp), 8)) : U32} =
    Equal.trans(U32, St.Hi(r8), St.Hi(H.W64(H.plus(St.Hi(rbp), 0, H.carry(St.Lo(rbp), 8)), U32.add(St.Lo(rbp), 8))),
      H.plus(St.Hi(rbp), 0, H.carry(St.Lo(rbp), 8)),
      Equal.cong(Word(64n), U32, z => St.Hi(z), r8, H.W64(H.plus(St.Hi(rbp), 0, H.carry(St.Lo(rbp), 8)), U32.add(St.Lo(rbp), 8)), er8_eq),
      H.hi.of(H.plus(St.Hi(rbp), 0, H.carry(St.Lo(rbp), 8)), U32.add(St.Lo(rbp), 8)))
  +hr8_ge_rbp: {U32.is_ge(St.Hi(r8), St.Hi(rbp)) == True{} : Bool} =
    (%Equal.sym(U32, St.Hi(r8), H.plus(St.Hi(rbp), 0, H.carry(St.Lo(rbp), 8)), ehi_r8) : {U32.is_ge(_, St.Hi(rbp)) == True{} : Bool};
     plus_zero_ge(H.carry(St.Lo(rbp), 8), St.Hi(rbp), hhi_lt_max))
  +hr8_hi73: {U32.is_ge(St.Hi(r8), 28673) == True{} : Bool} =
    u32.ge.trans(St.Hi(r8), St.Hi(rbp), 28673, hr8_ge_rbp, u32.ge.trans(St.Hi(rbp), 28681, 28673, hhi, {==}))
  +esub: {Word.sub(64n, r8, H.W64(0, 8)) == rbp : Word(64n)} = N.add.sub(64n, rbp, H.W64(0, 8), False{})
  %esub : {XW.U64.lt_u(_, r8) == True{} : Bool}
  Op.sub_small.lt(r8, 8, hr8_hi73, {==})

def save_pad_dist.le64(+base: U32) -> {Nat.is_le(SavePadDist(base), 64n) == True{} : Bool}:
  Ca.save_pad.le64(U32.min(base, 8), Ca.u32.min.le_r(base, 8))

def nat.lt_add8(x: Nat) -> {Nat.is_lt(x, Nat.add(8n, x)) == True{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+p: nat.lt_add8(p)

def save_pad_dist.lt_call(+base: U32) ->
  {Nat.is_lt(Nat.mul(8n, List.length(&2, U32, Ca.SlotRegList(U32.to_nat(U32.min(base, 8)), 0))), Nat.add(SavePadDist(base), 8n)) == True{} : Bool}:
  +sn = U32.min(base, 8)
  +elen: {List.length(&2, U32, Ca.SlotRegList(U32.to_nat(sn), 0)) == U32.to_nat(sn) : Nat} = Ca.slot_reg_list.len(U32.to_nat(sn), 0)
  %Equal.sym(Nat, List.length(&2, U32, Ca.SlotRegList(U32.to_nat(sn), 0)), U32.to_nat(sn), elen) :
    {Nat.is_lt(Nat.mul(8n, _), Nat.add(SavePadDist(base), 8n)) == True{} : Bool}
  +a = Nat.mul(8n, U32.to_nat(sn))
  +pad = Bool.pick(Nat, U32.is_eq(U32.and(sn, 1), 1), 8n, 0n)
  +hle1: {Nat.is_le(a, Nat.add(a, pad)) == True{} : Bool} = K.le.add(a, pad)
  +hlt2: {Nat.is_lt(Nat.add(a, pad), Nat.add(Nat.add(a, pad), 8n)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(Nat.add(a, pad), 8n), Nat.add(8n, Nat.add(a, pad)), K.add.comm(Nat.add(a, pad), 8n)) : {Nat.is_lt(Nat.add(a, pad), _) == True{} : Bool};
     nat.lt_add8(Nat.add(a, pad)))
  Ca.nat.le_lt.trans(a, Nat.add(a, pad), Nat.add(Nat.add(a, pad), 8n), hle1, hlt2)

def cmp.lt_to_le.go(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_le(c) == True{} : Bool}:
  match c h:
    case LT{} _: {==}
    case EQ{} _: {==}
    case GT{} h0: h0

def w64.lt_to_le(+a: Word(64n), +b: Word(64n), h: {XW.U64.lt_u(a, b) == True{} : Bool}) ->
  {XW.U64.le_u(a, b) == True{} : Bool}:
  cmp.lt_to_le.go(Word.cmp(64n, a, b), h)

def call_mem.rbp0(+x0: XM.Bytes, +x1: XM.Bytes, +rbp0: Word(64n),
  +hal0: St.Aligned8(rbp0), +hhi0: {U32.is_ge(St.Hi(rbp0), 28681) == True{} : Bool},
  +hle0: {XW.U64.le_u(rbp0, XEl.Stack.rsp()) == True{} : Bool},
  +hc: Wd.CallMemEq(x0, x1, Iv.SlotAddr(rbp0, 1))) ->
  {St.Bytes.load64(x1, rbp0) == St.Bytes.load64(x0, rbp0) : Word(64n)}:
  +hhi0_28672: {U32.is_ge(St.Hi(rbp0), 28672) == True{} : Bool} = u32.ge.trans(St.Hi(rbp0), 28681, 28672, hhi0, {==})
  +hs1_lt_rbp: {XW.U64.lt_u(Iv.SlotAddr(rbp0, 1), rbp0) == True{} : Bool} = slot_addr1.lt_self(rbp0, hhi0, hle0)
  Wd.call_mem.load64_gt(x0, x1, Iv.SlotAddr(rbp0, 1), rbp0, hal0, hhi0_28672, hs1_lt_rbp, hc)

def call_mem.rbp8(+x0: XM.Bytes, +x1: XM.Bytes, +rbp0: Word(64n),
  +hal0: St.Aligned8(rbp0), +hhi0: {U32.is_ge(St.Hi(rbp0), 28681) == True{} : Bool},
  +hle0: {XW.U64.le_u(rbp0, XEl.Stack.rsp()) == True{} : Bool},
  +hr8_0: Iv.StackRange(Word.add(64n, rbp0, XW.U64.from_nat(8n))),
  +hc: Wd.CallMemEq(x0, x1, Iv.SlotAddr(rbp0, 1))) ->
  {St.Bytes.load64(x1, Word.add(64n, rbp0, XW.U64.from_nat(8n))) == St.Bytes.load64(x0, Word.add(64n, rbp0, XW.U64.from_nat(8n))) : Word(64n)}:
  (+hr8_hi, _) = hr8_0
  +hs1_lt_rbp: {XW.U64.lt_u(Iv.SlotAddr(rbp0, 1), rbp0) == True{} : Bool} = slot_addr1.lt_self(rbp0, hhi0, hle0)
  +r8 = Word.add(64n, rbp0, XW.U64.from_nat(8n))
  +hal8: St.Aligned8(r8) = Ct.aligned8.add(rbp0, XW.U64.from_nat(8n), hal0, ({==}, ({==}, {==})))
  +hs1_lt_r8: {XW.U64.lt_u(Iv.SlotAddr(rbp0, 1), r8) == True{} : Bool} =
    Iv.cmp.trans.lt_le(64n, Iv.SlotAddr(rbp0, 1), rbp0, r8, hs1_lt_rbp, w64.lt_to_le(rbp0, r8, rbp.lt_rbp8(rbp0, hr8_0, hhi0, hle0)))
  Wd.call_mem.load64_gt(x0, x1, Iv.SlotAddr(rbp0, 1), r8, hal8, hr8_hi, hs1_lt_r8, hc)

def fs.al(+rbp: Word(64n), +rsp: Word(64n), +ctx: Ob.Ctx, h: Op.FrameStack(rbp, rsp, ctx)) -> St.Aligned8(rbp):
  (a, _) = h
  a

def fs.hi(+rbp: Word(64n), +rsp: Word(64n), +ctx: Ob.Ctx, h: Op.FrameStack(rbp, rsp, ctx)) ->
  {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool}:
  (_, (b, _)) = h
  b

def fs.le(+rbp: Word(64n), +rsp: Word(64n), +ctx: Ob.Ctx, h: Op.FrameStack(rbp, rsp, ctx)) ->
  {XW.U64.le_u(rbp, XEl.Stack.rsp()) == True{} : Bool}:
  (_, (_, (c, _))) = h
  c

def fs.eq(+rbp: Word(64n), +rsp: Word(64n), +ctx: Ob.Ctx, h: Op.FrameStack(rbp, rsp, ctx)) ->
  {rsp == Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)) : Word(64n)}:
  (_, (_, (_, d))) = h
  d

def callers.hb_le_inc_m(+b: Word(64n), +rbpc: Word(64n), +rspc: Word(64n), +m: U32, +pk: U32,
  +hb_le_sp1: {XW.U64.le_u(b, Word.sub(64n, rspc, XW.U64.from_nat(8n))) == True{} : Bool},
  +hhi: {U32.is_ge(St.Hi(rbpc), 28681) == True{} : Bool},
  +ersp: {rspc == Iv.SlotAddr(rbpc, Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(pk)})) : Word(64n)},
  +hnc: {H.carry(m, Ob.Spills.of(pk)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(pk)), 4294967294) == True{} : Bool},
  +hm5: {U32.is_lt(m, 4294967295) == True{} : Bool}) ->
  {XW.U64.le_u(b, Iv.SlotAddr(rbpc, U32.inc(m))) == True{} : Bool}:
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(pk)}
  +fs = Ob.Frame.slots(ctx)
  +hfs_b = Op.frame_slots.bounds(ctx, hlt)
  +hfs_ge: {U32.is_le(U32.add(m, Ob.Spills.of(pk)), fs) == True{} : Bool} =
    K.p2.fst({U32.is_le(U32.add(m, Ob.Spills.of(pk)), fs) == True{} : Bool}, {U32.is_lt(fs, 4294967295) == True{} : Bool}, hfs_b)
  +hfs_lt: {U32.is_lt(fs, 4294967295) == True{} : Bool} =
    K.p2.snd({U32.is_le(U32.add(m, Ob.Spills.of(pk)), fs) == True{} : Bool}, {U32.is_lt(fs, 4294967295) == True{} : Bool}, hfs_b)
  +hle_m_fs: {U32.is_le(m, fs) == True{} : Bool} =
    Op.u32.le.trans(m, U32.add(m, Ob.Spills.of(pk)), fs, Op.u32.ge.to_le(U32.add(m, Ob.Spills.of(pk)), m, XMm.u32.add.ge_l(m, Ob.Spills.of(pk), hnc)), hfs_ge)
  +hle_inc: {U32.is_le(U32.inc(m), U32.inc(fs)) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_le(U32.inc(m), U32.inc(fs)), Nat.is_le(U32.to_nat(U32.inc(m)), U32.to_nat(U32.inc(fs))), Wd.u32.le.to_nat_eq(U32.inc(m), U32.inc(fs))) : {_ == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(U32.inc(m)), 1n+U32.to_nat(m), In.u32.inc.to_nat(m, hm5)) : {Nat.is_le(_, U32.to_nat(U32.inc(fs))) == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(U32.inc(fs)), 1n+U32.to_nat(fs), In.u32.inc.to_nat(fs, hfs_lt)) : {Nat.is_le(1n+U32.to_nat(m), _) == True{} : Bool};
     (%Wd.u32.le.to_nat_eq(m, fs) : {_ == True{} : Bool}; hle_m_fs))
  +esp1_eq: {Word.sub(64n, rspc, XW.U64.from_nat(8n)) == Iv.SlotAddr(rbpc, U32.inc(fs)) : Word(64n)} =
    Equal.trans(Word(64n), Word.sub(64n, rspc, XW.U64.from_nat(8n)),
      Word.sub(64n, Iv.SlotAddr(rbpc, fs), H.W64(0, 8)), Iv.SlotAddr(rbpc, U32.inc(fs)),
      Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, H.W64(0, 8)), rspc, Iv.SlotAddr(rbpc, fs), ersp),
      Op.slot_addr.sub8(rbpc, fs, hhi, hfs_lt))
  Iv.cmp.trans.le(64n, b, Iv.SlotAddr(rbpc, U32.inc(fs)), Iv.SlotAddr(rbpc, U32.inc(m)),
    (%esp1_eq : {XW.U64.le_u(b, _) == True{} : Bool}; hb_le_sp1),
    Op.slot_addr.le_of_ge(rbpc, U32.inc(m), U32.inc(fs), hhi, hle_inc))

def nat.succ.inj(a: Nat, b: Nat, e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, z => nat.pred(z), 1n+a, 1n+b, e)

def nat.succ_ne_zero(A: Type, a: Nat, e: {1n+a == 0n : Nat}) -> A:
  K.ff(A, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+a, 0n, e))

def callers.call_mem.go(n: Nat, +sw: SimWorld, +x0: XM.Bytes, +x1: XM.Bytes, +wc: List<&2, Ex.Wasm.Frame>, +rbp0: Word(64n), +tw0: Bool,
  +en: {List.length(&2, Ex.Wasm.Frame, wc) == n : Nat},
  +hal0: St.Aligned8(rbp0), +hhi0: {U32.is_ge(St.Hi(rbp0), 28681) == True{} : Bool},
  +hle0: {XW.U64.le_u(rbp0, XEl.Stack.rsp()) == True{} : Bool},
  +hr8_0: Iv.StackRange(Word.add(64n, rbp0, XW.U64.from_nat(8n))),
  +hc: Wd.CallMemEq(x0, x1, Iv.SlotAddr(rbp0, 1)),
  cs: SimCallers<sw, x0, wc, rbp0, tw0>) -> SimCallers<sw, x1, wc, rbp0, tw0>:
  match n cs:
    case _ SimCallers.top{ewc, etw, erbp, eret, ersp, hrbp_top}:
      +r8 = Word.add(64n, rbp0, XW.U64.from_nat(8n))
      +erbp_eq = call_mem.rbp0(x0, x1, rbp0, hal0, hhi0, hle0, hc)
      +eret_eq = call_mem.rbp8(x0, x1, rbp0, hal0, hhi0, hle0, hr8_0, hc)
      SimCallers.top{ewc, etw,
        Equal.trans(Word(64n), St.Bytes.load64(x1, rbp0), St.Bytes.load64(x0, rbp0), SimWorld.rbp_top(sw), erbp_eq, erbp),
        Equal.trans(Word(64n), St.Bytes.load64(x1, r8), St.Bytes.load64(x0, r8), SimWorld.rip_top(sw), eret_eq, eret),
        ersp, hrbp_top}
    case 0n SimCallers.fast{+rest, +tb, +wl, +locs, +mask, +m, +pk, +pa, +psa, +twc, +toc, +rbpc, +rspc, +ripr, +wo,
        ewc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      +el: {1n+List.length(&2, Ex.Wasm.Frame, wo) == 0n : Nat} =
        Equal.trans(Nat, 1n+List.length(&2, Ex.Wasm.Frame, wo), List.length(&2, Ex.Wasm.Frame, wc), 0n,
          Equal.sym(Nat, List.length(&2, Ex.Wasm.Frame, wc), 1n+List.length(&2, Ex.Wasm.Frame, wo),
            Equal.cong(List<&2, Ex.Wasm.Frame>, Nat, z => List.length(&2, Ex.Wasm.Frame, z), wc,
              Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, Nil{}, locs}, wo}, ewc)), en)
      nat.succ_ne_zero(SimCallers<sw, x1, wc, rbp0, tw0>, List.length(&2, Ex.Wasm.Frame, wo), el)
    case 1n++q SimCallers.fast{+rest, +tb, +wl, +locs, +mask, +m, +pk, +pa, +psa, +twc, +toc, +rbpc, +rspc, +ripr, +wo,
        +ewc, erbp, eret, ersp, +hb_le_sp1, +hb_le_o, hb_top_c, +hfs_c, +hr8_c, hhi_c, +hnc_c, +hlt_c, +hm_c, hpk_c,
        hlm_c, +hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, hd_le_c, hp_le_c, htyp_c, hseen_c, hdef_c, hca_c, hc_ret, labels_c, out}:
      +r8 = Word.add(64n, rbp0, XW.U64.from_nat(8n))
      +erbp_eq = call_mem.rbp0(x0, x1, rbp0, hal0, hhi0, hle0, hc)
      +eret_eq = call_mem.rbp8(x0, x1, rbp0, hal0, hhi0, hle0, hr8_0, hc)
      +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(pk)}
      +hal_c = fs.al(rbpc, rspc, ctx_c, hfs_c)
      +hhi_c_81 = fs.hi(rbpc, rspc, ctx_c, hfs_c)
      +hle_c = fs.le(rbpc, rspc, ctx_c, hfs_c)
      +ersp_c = fs.eq(rbpc, rspc, ctx_c, hfs_c)
      +hm_c5: {U32.is_lt(m, 4294967295) == True{} : Bool} = Op.u32.lt_trans(m, 4294967294, 4294967295, hm_c, {==})
      +hb_le_m1 = callers.hb_le_inc_m(Iv.SlotAddr(rbp0, 1), rbpc, rspc, m, pk, hb_le_sp1, hhi_c_81, ersp_c, hnc_c, hlt_c, hm_c5)
      +hlm_c2: Wd.LocalsMatch(x1, rbpc, locs, mask, 0) =
        Wd.locals_match.call_mem(x0, x1, Iv.SlotAddr(rbp0, 1), rbpc, m, locs, mask, 0, hal_c, hhi_c_81, hm_c5, hb_le_m1, hfl_c, hlm_c, hc)
      +hc_out: Wd.CallMemEq(x0, x1, Iv.SlotAddr(rbpc, 1)) = Wd.call_mem.widen(x0, x1, Iv.SlotAddr(rbp0, 1), Iv.SlotAddr(rbpc, 1), hb_le_o, hc)
      +eq_wo: {List.length(&2, Ex.Wasm.Frame, wo) == q : Nat} =
        nat.succ.inj(List.length(&2, Ex.Wasm.Frame, wo), q,
          Equal.trans(Nat, 1n+List.length(&2, Ex.Wasm.Frame, wo), List.length(&2, Ex.Wasm.Frame, wc), 1n+q,
            Equal.sym(Nat, List.length(&2, Ex.Wasm.Frame, wc), 1n+List.length(&2, Ex.Wasm.Frame, wo),
              Equal.cong(List<&2, Ex.Wasm.Frame>, Nat, z => List.length(&2, Ex.Wasm.Frame, z), wc,
                Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, Nil{}, locs}, wo}, ewc)), en))
      SimCallers.fast{rest, tb, wl, locs, mask, m, pk, pa, psa, twc, toc, rbpc, rspc, ripr, wo, ewc,
        Equal.trans(Word(64n), St.Bytes.load64(x1, rbp0), St.Bytes.load64(x0, rbp0), rbpc, erbp_eq, erbp),
        Equal.trans(Word(64n), St.Bytes.load64(x1, r8), St.Bytes.load64(x0, r8), ripr, eret_eq, eret),
        ersp, hb_le_sp1, hb_le_o, hb_top_c, hfs_c, hr8_c, hhi_c, hnc_c, hlt_c, hm_c, hpk_c,
        hlm_c2, hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, hd_le_c, hp_le_c, htyp_c, hseen_c, hdef_c, hca_c, hc_ret, labels_c,
        callers.call_mem.go(q, sw, x0, x1, wo, rbpc, twc, eq_wo, hal_c, hhi_c_81, hle_c, hr8_c, hc_out, out)}
    case 0n SimCallers.slow{+rest, +tb, +wl, +locs, +mask, +m, +pk, +base, +pa, +psa, +twc, +toc, +rbpc, +rspc, +ripr, +rs0, +stkr, +vsr, +wo,
        ewc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      +el: {1n+List.length(&2, Ex.Wasm.Frame, wo) == 0n : Nat} =
        Equal.trans(Nat, 1n+List.length(&2, Ex.Wasm.Frame, wo), List.length(&2, Ex.Wasm.Frame, wc), 0n,
          Equal.sym(Nat, List.length(&2, Ex.Wasm.Frame, wc), 1n+List.length(&2, Ex.Wasm.Frame, wo),
            Equal.cong(List<&2, Ex.Wasm.Frame>, Nat, z => List.length(&2, Ex.Wasm.Frame, z), wc,
              Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stkr, locs}, wo}, ewc)), en)
      nat.succ_ne_zero(SimCallers<sw, x1, wc, rbp0, tw0>, List.length(&2, Ex.Wasm.Frame, wo), el)
    case 1n++q SimCallers.slow{+rest, +tb, +wl, +locs, +mask, +m, +pk, +base, +pa, +psa, +twc, +toc, +rbpc, +rspc, +ripr, +rs0, +stkr, +vsr, +wo,
        +ewc, erbp, eret, ersp, +hb_le_sp1, +hb_le_call, +hb_le_o, hb_top_c, +hfs_c, +hr8_c, hhi_c, +hsp_c_hi, +hsp_c_le, +hnc_c, +hlt_c, +hm_c, hpk_c,
        hlm_c, +hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, hok_b, eb_len, hb_lt_m, +habove, hsav, hstk0, hst0,
        hd_le_c, hp_le_c, htyp_c, hseen_c, hdef_c, hca_c, hc_ret, labels_c, out}:
      +r8 = Word.add(64n, rbp0, XW.U64.from_nat(8n))
      +erbp_eq = call_mem.rbp0(x0, x1, rbp0, hal0, hhi0, hle0, hc)
      +eret_eq = call_mem.rbp8(x0, x1, rbp0, hal0, hhi0, hle0, hr8_0, hc)
      +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(pk)}
      +hal_c = fs.al(rbpc, rspc, ctx_c, hfs_c)
      +hhi_c_81 = fs.hi(rbpc, rspc, ctx_c, hfs_c)
      +hle_c = fs.le(rbpc, rspc, ctx_c, hfs_c)
      +ersp_c = fs.eq(rbpc, rspc, ctx_c, hfs_c)
      +hm_c5: {U32.is_lt(m, 4294967295) == True{} : Bool} = Op.u32.lt_trans(m, 4294967294, 4294967295, hm_c, {==})
      +hb_le_m1 = callers.hb_le_inc_m(Iv.SlotAddr(rbp0, 1), rbpc, rspc, m, pk, hb_le_sp1, hhi_c_81, ersp_c, hnc_c, hlt_c, hm_c5)
      +hlm_c2: Wd.LocalsMatch(x1, rbpc, locs, mask, 0) =
        Wd.locals_match.call_mem(x0, x1, Iv.SlotAddr(rbp0, 1), rbpc, m, locs, mask, 0, hal_c, hhi_c_81, hm_c5, hb_le_m1, hfl_c, hlm_c, hc)
      +hal_sp: St.Aligned8(rspc) = (%Equal.sym(Word(64n), rspc, Iv.SlotAddr(rbpc, Ob.Frame.slots(ctx_c)), ersp_c) : St.Aligned8(_); Iv.slot_addr.aligned8(rbpc, Ob.Frame.slots(ctx_c), hal_c))
      +d_call = Nat.add(SavePadDist(base), 8n)
      +hd_call_le160: {Nat.is_le(d_call, 160n) == True{} : Bool} =
        K.le.trans(d_call, 72n, 160n, Ca.nat.le.add_both(SavePadDist(base), 64n, 8n, 8n, save_pad_dist.le64(base), {==}), {==})
      +hc_call: Wd.CallMemEq(x0, x1, Word.sub(64n, rspc, XW.U64.from_nat(d_call))) =
        Wd.call_mem.widen(x0, x1, Iv.SlotAddr(rbp0, 1), Word.sub(64n, rspc, XW.U64.from_nat(d_call)), hb_le_call, hc)
      +hsav2: Ct.SavedAt(x1, rspc, 0n, Ca.SlotRegList(U32.to_nat(U32.min(base, 8)), 0), rs0) =
        Wd.call_mem.saved_at(Ca.SlotRegList(U32.to_nat(U32.min(base, 8)), 0), x0, x1, rspc, 0n, d_call, rs0,
          hal_sp, hsp_c_hi, hsp_c_le, ({==}, ({==}, {==})), hd_call_le160, save_pad_dist.lt_call(base), hc_call, hsav)
      +hstk0_2: Iv.StackRel(rs0, x1, rbpc, ctx_c, stkr) =
        Wd.call_mem.stack_rel(rs0, x0, x1, Iv.SlotAddr(rbp0, 1), rbpc, ctx_c, stkr, hal_c, hhi_c_81, habove, hc, hstk0)
      +hc_out: Wd.CallMemEq(x0, x1, Iv.SlotAddr(rbpc, 1)) = Wd.call_mem.widen(x0, x1, Iv.SlotAddr(rbp0, 1), Iv.SlotAddr(rbpc, 1), hb_le_o, hc)
      +eq_wo: {List.length(&2, Ex.Wasm.Frame, wo) == q : Nat} =
        nat.succ.inj(List.length(&2, Ex.Wasm.Frame, wo), q,
          Equal.trans(Nat, 1n+List.length(&2, Ex.Wasm.Frame, wo), List.length(&2, Ex.Wasm.Frame, wc), 1n+q,
            Equal.sym(Nat, List.length(&2, Ex.Wasm.Frame, wc), 1n+List.length(&2, Ex.Wasm.Frame, wo),
              Equal.cong(List<&2, Ex.Wasm.Frame>, Nat, z => List.length(&2, Ex.Wasm.Frame, z), wc,
                Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stkr, locs}, wo}, ewc)), en))
      SimCallers.slow{rest, tb, wl, locs, mask, m, pk, base, pa, psa, twc, toc, rbpc, rspc, ripr, rs0, stkr, vsr, wo, ewc,
        Equal.trans(Word(64n), St.Bytes.load64(x1, rbp0), St.Bytes.load64(x0, rbp0), rbpc, erbp_eq, erbp),
        Equal.trans(Word(64n), St.Bytes.load64(x1, r8), St.Bytes.load64(x0, r8), ripr, eret_eq, eret),
        ersp, hb_le_sp1, hb_le_call, hb_le_o, hb_top_c, hfs_c, hr8_c, hhi_c, hsp_c_hi, hsp_c_le, hnc_c, hlt_c, hm_c, hpk_c,
        hlm_c2, hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, hok_b, eb_len, hb_lt_m, habove, hsav2, hstk0_2, hst0,
        hd_le_c, hp_le_c, htyp_c, hseen_c, hdef_c, hca_c, hc_ret, labels_c,
        callers.call_mem.go(q, sw, x0, x1, wo, rbpc, twc, eq_wo, hal_c, hhi_c_81, hle_c, hr8_c, hc_out, out)}

def callers.call_mem(+sw: SimWorld, +x0: XM.Bytes, +x1: XM.Bytes, +wc: List<&2, Ex.Wasm.Frame>, +rbp0: Word(64n), +tw0: Bool,
  +hal0: St.Aligned8(rbp0), +hhi0: {U32.is_ge(St.Hi(rbp0), 28681) == True{} : Bool},
  +hle0: {XW.U64.le_u(rbp0, XEl.Stack.rsp()) == True{} : Bool},
  +hr8_0: Iv.StackRange(Word.add(64n, rbp0, XW.U64.from_nat(8n))),
  +hc: Wd.CallMemEq(x0, x1, Iv.SlotAddr(rbp0, 1)),
  cs: SimCallers<sw, x0, wc, rbp0, tw0>) -> SimCallers<sw, x1, wc, rbp0, tw0>:
  callers.call_mem.go(List.length(&2, Ex.Wasm.Frame, wc), sw, x0, x1, wc, rbp0, tw0, {==}, hal0, hhi0, hle0, hr8_0, hc, cs)

# --- 2.6: SimFrame & SimOut ---

type SimFrame<+sw: SimWorld, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +ws: Ex.Wasm.Store,
  +w_frame: Ex.Wasm.Frame, +w_callers: List<&2, Ex.Wasm.Frame>> is Data:
  SimFrame.normal{
    rsp: Word(64n), rbp: Word(64n), m: U32, peak0: U32,
    xs: List<&2, Em.Instr>, tail_bs: Bs(), w_labels: List<&2, Ex.Wasm.Label>,
    d: U32, p: U32, ps: U32, stk: List<&2, Sx.Wasm.Value>, locs: List<&2, Sx.Wasm.Value>, mask: Wd.InitMask,
    vs: List<&2, Bool>, tw: Bool, tout: T.Out,
    ewf: {w_frame == Ex.Wasm.Frame{C.As.code(Lo.Low.code(xs, SimWorld.n(sw)), Nil{}), w_labels, 1n, stk, locs} : Ex.Wasm.Frame},
    hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
    hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
    hhi_fl: {U32.is_ge(St.Hi(rbp), HiFloor(List.length(&2, Ex.Wasm.Frame, w_callers))) == True{} : Bool},
    hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, w_callers), 15n) == True{} : Bool},
    edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, w_callers) : Nat},
    hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
    hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
    hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
    hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
    hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
    hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
    hfl: Op.LocalsFit(0, locs, m),
    hloc_t: Xs.AllTyped(locs, tw),
    hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
    hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
    hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
    hst: Wd.StackTyped(stk, vs),
    hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
    hd_le: {U32.is_le(d, p) == True{} : Bool},
    hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(xs, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
    htyp: {T.As.typed(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), tw, vs) == Some{tout} : Maybe<&2, T.Out>},
    hseen: {T.As.seen(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
    hdef: {Wd.DefInit(xs, mask) == True{} : Bool},
    hca: {Wd.CallArityOk(xs, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
    hc: Mc.CodeSpan(Xe.Code.bytes(xs, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
      SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
    hb_top: {XW.U64.le_u(Iv.SlotAddr(rbp, 1), SimWorld.bound_top(sw)) == True{} : Bool},
    labels: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw, w_labels, tail_bs, tout, mask>,
    callers: SimCallers<sw, xb, w_callers, rbp, tw>}

  SimFrame.empty{
    locs: List<&2, Sx.Wasm.Value>,
    ewf: {w_frame == Ex.Wasm.Frame{[Sx.Wasm.Instr.unreachable{}], Nil{}, 1n, Nil{}, locs} : Ex.Wasm.Frame},
    hc: Mc.CodeSpan([Sd.Byte.from_u32(15), Sd.Byte.from_u32(11)],
      SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs))}

# Result of simulating Wasm.call.go(f_vm, n_vm, fx, Con{w_frame, w_callers}, ws, List.replicate(Nat, n_cs, 16n))
type SimOut<+sw: SimWorld, +f_vm: Nat, +n_vm: Nat, +n_cs: Nat,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>, +ws0: Ex.Wasm.Store,
  +w_frame: Ex.Wasm.Frame, +w_callers: List<&2, Ex.Wasm.Frame>> is Data:
  SimOut.done{
    k_x86: Nat, n_end: Nat, v_ret: Sx.Wasm.Value,
    e_end: Mc.Env, rs_end: XE.Regs, xb_end: XM.Bytes, bits_end: List<&2, Bool>, ws_end: Ex.Wasm.Store, cs_end: List<&2, Nat>,
    ew: {Wm.Wasm.call.go(f_vm, n_vm, SimWorld.fx(sw), Con{w_frame, w_callers}, ws0, List.replicate(Nat, n_cs, 16n)) == Wm.Wasm.Call.done{[v_ret], ws_end, cs_end, n_end} : Wm.Wasm.Call},
    hsteps: XSt.Steps(k_x86, Mc.StateOf(e0, rs0, xb0, bits0), Mc.StateOf(e_end, rs_end, xb_end, bits_end)),
    hlo: {Nat.is_le(Nat.sub(n_end, n_vm), Nat.add(k_x86, TotalLabels(w_frame, w_callers))) == True{} : Bool},
    hhi: {Nat.is_le(k_x86, Nat.mul(f_vm, K_step(SimWorld.w(sw)))) == True{} : Bool},
    hv_t: Wd.ValTyped(v_ret, SimWorld.tw_top(sw)),
    erax: {XE.Regs.get(rs_end, 0) == St.Val64(v_ret) : Word(64n)},
    erip: {XE.Regs.rip(rs_end) == SimWorld.rip_top(sw) : Word(64n)},
    hpin: Iv.PinnedRegs(rs_end, SimWorld.rsp_top(sw), SimWorld.rbp_top(sw)),
    edepth: {Mc.Env.depth(e_end) == 0n : Nat},
    senv_end: SimEnv<sw, e_end, xb_end, ws_end>}

  SimOut.trap{
    k_x86: Nat, s_pre: XE.State, ws_end: Ex.Wasm.Store, cs_end: List<&2, Nat>,
    ew: {Wm.Wasm.call.go(f_vm, n_vm, SimWorld.fx(sw), Con{w_frame, w_callers}, ws0, List.replicate(Nat, n_cs, 16n)) == Wm.Wasm.Call.trap{ws_end, cs_end} : Wm.Wasm.Call},
    hsteps: XSt.Steps(k_x86, Mc.StateOf(e0, rs0, xb0, bits0), s_pre),
    htrap: {XE.Exec.step(s_pre) == XE.Step.trap{} : XE.Step},
    hhi: {Nat.is_le(1n+k_x86, Nat.mul(f_vm, K_step(SimWorld.w(sw)))) == True{} : Bool}}

  SimOut.x86_oos{
    k_x86: Nat, s_pre: XE.State,
    hsteps: XSt.Steps(k_x86, Mc.StateOf(e0, rs0, xb0, bits0), s_pre),
    hoos: {XE.Exec.step(s_pre) == XE.Step.out_of_stack{} : XE.Step},
    hhi: {Nat.is_le(1n+k_x86, Nat.mul(f_vm, K_step(SimWorld.w(sw)))) == True{} : Bool},
    hholds_f: {X86.X86.holds(SimWorld.e0_calls(sw), 16n) == False{} : Bool}}

  SimOut.not_done{
    k_x86: Nat, s_end: XE.State,
    ew: {Wm.Wasm.call.go(f_vm, n_vm, SimWorld.fx(sw), Con{w_frame, w_callers}, ws0, List.replicate(Nat, n_cs, 16n)) == Wm.Wasm.Call.not_done{} : Wm.Wasm.Call},
    hsteps: XSt.Steps(k_x86, Mc.StateOf(e0, rs0, xb0, bits0), s_end),
    hlo: {Nat.is_le(f_vm, Nat.add(k_x86, TotalLabels(w_frame, w_callers))) == True{} : Bool}}

  SimOut.vm_oos{
    ws_end: Ex.Wasm.Store, cs_end: List<&2, Nat>,
    ew: {Wm.Wasm.call.go(f_vm, n_vm, SimWorld.fx(sw), Con{w_frame, w_callers}, ws0, List.replicate(Nat, n_cs, 16n)) == Wm.Wasm.Call.out_of_stack{ws_end, cs_end} : Wm.Wasm.Call}}

# --- 2.7: Lifting a single step into SimOut (used by every transition in Sections 3-4) ---

def nat.mul.succ_l(a: Nat, b: Nat) -> {Nat.mul(1n+a, b) == Nat.add(b, Nat.mul(a, b)) : Nat}:
  {==}

def nat.sub.le_succ_sub(a: Nat, b: Nat) -> {Nat.is_le(Nat.sub(a, b), 1n+Nat.sub(a, 1n+b)) == True{} : Bool}:
  match a b:
    case 0n _: {==}
    case 1n+0n 0n: {==}
    case 1n+(1n++p) 0n: K.le.refl(2n+p)
    case 1n+p 1n+q: nat.sub.le_succ_sub(p, q)

def sim_out.prepend(+sw: SimWorld, +f_rem: Nat, +n_vm0: Nat, +n_cs0: Nat, +n_cs_next: Nat,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>, +ws0: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc0: List<&2, Ex.Wasm.Frame>,
  +k1: Nat, +e1: Mc.Env, +rs1: XE.Regs, +xb1: XM.Bytes, +bits1: List<&2, Bool>, +ws1: Ex.Wasm.Store,
  +wf1: Ex.Wasm.Frame, +wc1: List<&2, Ex.Wasm.Frame>,
  +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm0, SimWorld.fx(sw), Con{wf0, wc0}, ws0, List.replicate(Nat, n_cs0, 16n)) ==
             Wm.Wasm.call.go(f_rem, 1n+n_vm0, SimWorld.fx(sw), Con{wf1, wc1}, ws1, List.replicate(Nat, n_cs_next, 16n)) : Wm.Wasm.Call},
  +hs1: XSt.Steps(k1, Mc.StateOf(e0, rs0, xb0, bits0), Mc.StateOf(e1, rs1, xb1, bits1)),
  +hk1_hi: {Nat.is_le(k1, K_step(SimWorld.w(sw))) == True{} : Bool},
  +hcred: {Nat.is_le(1n+TotalLabels(wf1, wc1), Nat.add(k1, TotalLabels(wf0, wc0))) == True{} : Bool},
  res: SimOut<sw, f_rem, 1n+n_vm0, n_cs_next, e1, rs1, xb1, bits1, ws1, wf1, wc1>) ->
  SimOut<sw, 1n+f_rem, n_vm0, n_cs0, e0, rs0, xb0, bits0, ws0, wf0, wc0>:
  match res:
    case SimOut.done{+k2, +n_end, +v_ret, +e_end, +rs_end, +xb_end, +bits_end, +ws_end, +cs_end,
        ew2, hs2, hlo2, hhi2, hvt, erax, erip, hpin, edep, senv_end}:
      +ks = K_step(SimWorld.w(sw))
      +tl0 = TotalLabels(wf0, wc0)
      +tl1 = TotalLabels(wf1, wc1)
      +hsub_le: {Nat.is_le(Nat.sub(n_end, n_vm0), 1n+Nat.sub(n_end, 1n+n_vm0)) == True{} : Bool} = nat.sub.le_succ_sub(n_end, n_vm0)
      +hlo_mid: {Nat.is_le(1n+Nat.sub(n_end, 1n+n_vm0), Nat.add(k2, 1n+tl1)) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(k2, 1n+tl1), 1n+Nat.add(k2, tl1), K.add.succ(k2, tl1)) : {Nat.is_le(1n+Nat.sub(n_end, 1n+n_vm0), _) == True{} : Bool}; hlo2)
      +e_rearr: {Nat.add(Nat.add(k1, k2), tl0) == Nat.add(k2, Nat.add(k1, tl0)) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(k1, k2), tl0), Nat.add(Nat.add(k2, k1), tl0), Nat.add(k2, Nat.add(k1, tl0)),
          Equal.cong(Nat, Nat, z => Nat.add(z, tl0), Nat.add(k1, k2), Nat.add(k2, k1), K.add.comm(k1, k2)),
          K.add.assoc(k2, k1, tl0))
      +hlo_sum: {Nat.is_le(Nat.add(k2, 1n+tl1), Nat.add(Nat.add(k1, k2), tl0)) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(Nat.add(k1, k2), tl0), Nat.add(k2, Nat.add(k1, tl0)), e_rearr) : {Nat.is_le(Nat.add(k2, 1n+tl1), _) == True{} : Bool};
         Ca.nat.le.add_both(k2, k2, 1n+tl1, Nat.add(k1, tl0), K.le.refl(k2), hcred))
      SimOut.done{Nat.add(k1, k2), n_end, v_ret, e_end, rs_end, xb_end, bits_end, ws_end, cs_end,
        Equal.trans(Wm.Wasm.Call, Wm.Wasm.call.go(1n+f_rem, n_vm0, SimWorld.fx(sw), Con{wf0, wc0}, ws0, List.replicate(Nat, n_cs0, 16n)),
          Wm.Wasm.call.go(f_rem, 1n+n_vm0, SimWorld.fx(sw), Con{wf1, wc1}, ws1, List.replicate(Nat, n_cs_next, 16n)),
          Wm.Wasm.Call.done{[v_ret], ws_end, cs_end, n_end}, ew_step, ew2),
        XSt.steps.trans(k1, k2, Mc.StateOf(e0, rs0, xb0, bits0), Mc.StateOf(e1, rs1, xb1, bits1), Mc.StateOf(e_end, rs_end, xb_end, bits_end), hs1, hs2),
        K.le.trans(Nat.sub(n_end, n_vm0), 1n+Nat.sub(n_end, 1n+n_vm0), Nat.add(Nat.add(k1, k2), tl0), hsub_le,
          K.le.trans(1n+Nat.sub(n_end, 1n+n_vm0), Nat.add(k2, 1n+tl1), Nat.add(Nat.add(k1, k2), tl0), hlo_mid, hlo_sum)),
        Ca.nat.le.add_both(k1, ks, k2, Nat.mul(f_rem, ks), hk1_hi, hhi2),
        hvt, erax, erip, hpin, edep, senv_end}
    case SimOut.trap{+k2, +s_pre, +ws_end, +cs_end, ew2, hs2, htrap, hhi2}:
      +ks = K_step(SimWorld.w(sw))
      +hhi_all: {Nat.is_le(1n+Nat.add(k1, k2), Nat.add(ks, Nat.mul(f_rem, ks))) == True{} : Bool} =
        (%K.add.succ(k1, k2) : {Nat.is_le(_, Nat.add(ks, Nat.mul(f_rem, ks))) == True{} : Bool};
         Ca.nat.le.add_both(k1, ks, 1n+k2, Nat.mul(f_rem, ks), hk1_hi, hhi2))
      SimOut.trap{Nat.add(k1, k2), s_pre, ws_end, cs_end,
        Equal.trans(Wm.Wasm.Call, Wm.Wasm.call.go(1n+f_rem, n_vm0, SimWorld.fx(sw), Con{wf0, wc0}, ws0, List.replicate(Nat, n_cs0, 16n)),
          Wm.Wasm.call.go(f_rem, 1n+n_vm0, SimWorld.fx(sw), Con{wf1, wc1}, ws1, List.replicate(Nat, n_cs_next, 16n)),
          Wm.Wasm.Call.trap{ws_end, cs_end}, ew_step, ew2),
        XSt.steps.trans(k1, k2, Mc.StateOf(e0, rs0, xb0, bits0), Mc.StateOf(e1, rs1, xb1, bits1), s_pre, hs1, hs2),
        htrap, hhi_all}
    case SimOut.x86_oos{+k2, +s_pre, hs2, hoos, hhi2, hhf}:
      +ks = K_step(SimWorld.w(sw))
      +hhi_all: {Nat.is_le(1n+Nat.add(k1, k2), Nat.add(ks, Nat.mul(f_rem, ks))) == True{} : Bool} =
        (%K.add.succ(k1, k2) : {Nat.is_le(_, Nat.add(ks, Nat.mul(f_rem, ks))) == True{} : Bool};
         Ca.nat.le.add_both(k1, ks, 1n+k2, Nat.mul(f_rem, ks), hk1_hi, hhi2))
      SimOut.x86_oos{Nat.add(k1, k2), s_pre,
        XSt.steps.trans(k1, k2, Mc.StateOf(e0, rs0, xb0, bits0), Mc.StateOf(e1, rs1, xb1, bits1), s_pre, hs1, hs2),
        hoos, hhi_all, hhf}
    case SimOut.not_done{+k2, +s_end, ew2, hs2, hlo2}:
      +tl0 = TotalLabels(wf0, wc0)
      +tl1 = TotalLabels(wf1, wc1)
      +hlo_mid: {Nat.is_le(1n+f_rem, Nat.add(k2, 1n+tl1)) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(k2, 1n+tl1), 1n+Nat.add(k2, tl1), K.add.succ(k2, tl1)) : {Nat.is_le(1n+f_rem, _) == True{} : Bool}; hlo2)
      +e_rearr: {Nat.add(Nat.add(k1, k2), tl0) == Nat.add(k2, Nat.add(k1, tl0)) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(k1, k2), tl0), Nat.add(Nat.add(k2, k1), tl0), Nat.add(k2, Nat.add(k1, tl0)),
          Equal.cong(Nat, Nat, z => Nat.add(z, tl0), Nat.add(k1, k2), Nat.add(k2, k1), K.add.comm(k1, k2)),
          K.add.assoc(k2, k1, tl0))
      +hlo_sum: {Nat.is_le(Nat.add(k2, 1n+tl1), Nat.add(Nat.add(k1, k2), tl0)) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(Nat.add(k1, k2), tl0), Nat.add(k2, Nat.add(k1, tl0)), e_rearr) : {Nat.is_le(Nat.add(k2, 1n+tl1), _) == True{} : Bool};
         Ca.nat.le.add_both(k2, k2, 1n+tl1, Nat.add(k1, tl0), K.le.refl(k2), hcred))
      SimOut.not_done{Nat.add(k1, k2), s_end,
        Equal.trans(Wm.Wasm.Call, Wm.Wasm.call.go(1n+f_rem, n_vm0, SimWorld.fx(sw), Con{wf0, wc0}, ws0, List.replicate(Nat, n_cs0, 16n)),
          Wm.Wasm.call.go(f_rem, 1n+n_vm0, SimWorld.fx(sw), Con{wf1, wc1}, ws1, List.replicate(Nat, n_cs_next, 16n)),
          Wm.Wasm.Call.not_done{}, ew_step, ew2),
        XSt.steps.trans(k1, k2, Mc.StateOf(e0, rs0, xb0, bits0), Mc.StateOf(e1, rs1, xb1, bits1), s_end, hs1, hs2),
        K.le.trans(1n+f_rem, Nat.add(k2, 1n+tl1), Nat.add(Nat.add(k1, k2), tl0), hlo_mid, hlo_sum)}
    case SimOut.vm_oos{+ws_end, +cs_end, ew2}:
      SimOut.vm_oos{ws_end, cs_end,
        Equal.trans(Wm.Wasm.Call, Wm.Wasm.call.go(1n+f_rem, n_vm0, SimWorld.fx(sw), Con{wf0, wc0}, ws0, List.replicate(Nat, n_cs0, 16n)),
          Wm.Wasm.call.go(f_rem, 1n+n_vm0, SimWorld.fx(sw), Con{wf1, wc1}, ws1, List.replicate(Nat, n_cs_next, 16n)),
          Wm.Wasm.Call.out_of_stack{ws_end, cs_end}, ew_step, ew2)}

# ======================================================================================
# Section 3: Non-Recursive Step Transitions (SimStep, SimEnv Updaters, Return, Enter, Control, Call)
# ======================================================================================

# --- 3.1: SimStep, SimEnv updaters, and sim.return ---

type SimStep<+sw: SimWorld, +f_rem: Nat, +n_vm0: Nat, +n_cs0: Nat,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>, +ws0: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc0: List<&2, Ex.Wasm.Frame>> is Data:
  SimStep.stop{out: SimOut<sw, 1n+f_rem, n_vm0, n_cs0, e0, rs0, xb0, bits0, ws0, wf0, wc0>}
  SimStep.next{
    k1: Nat, n_cs1: Nat, e1: Mc.Env, rs1: XE.Regs, xb1: XM.Bytes, bits1: List<&2, Bool>, ws1: Ex.Wasm.Store,
    wf1: Ex.Wasm.Frame, wc1: List<&2, Ex.Wasm.Frame>,
    hn_cs1: {Nat.is_le(f_rem, n_cs1) == True{} : Bool},
    ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm0, SimWorld.fx(sw), Con{wf0, wc0}, ws0, List.replicate(Nat, n_cs0, 16n)) ==
              Wm.Wasm.call.go(f_rem, 1n+n_vm0, SimWorld.fx(sw), Con{wf1, wc1}, ws1, List.replicate(Nat, n_cs1, 16n)) : Wm.Wasm.Call},
    hs1: XSt.Steps(k1, Mc.StateOf(e0, rs0, xb0, bits0), Mc.StateOf(e1, rs1, xb1, bits1)),
    hk1_hi: {Nat.is_le(k1, K_step(SimWorld.w(sw))) == True{} : Bool},
    hcred: {Nat.is_le(1n+TotalLabels(wf1, wc1), Nat.add(k1, TotalLabels(wf0, wc0))) == True{} : Bool},
    senv1: SimEnv<sw, e1, xb1, ws1>,
    frame1: SimFrame<sw, e1, rs1, xb1, ws1, wf1, wc1>}

def env.with_depth.eq_dc(e: Mc.Env, +d: Nat) ->
  {Mc.Env.with_depth(e, d) == Wd.Env.with_dc(e, d, Ca.Env.calls(e)) : Mc.Env}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def env.with_call.eq_dc(e: Mc.Env) ->
  {Ca.Env.with_call(e) == Wd.Env.with_dc(e, 1n+Mc.Env.depth(e), XE.Calls.tail(Ca.Env.calls(e))) : Mc.Env}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def env_dc.bss(e: Mc.Env, +d: Nat, +cs: List<&2, Nat>) -> {Mc.Env.bss(Wd.Env.with_dc(e, d, cs)) == Mc.Env.bss(e) : U32}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def env_dc.lo(e: Mc.Env, +d: Nat, +cs: List<&2, Nat>) -> {Mc.Env.lo(Wd.Env.with_dc(e, d, cs)) == Mc.Env.lo(e) : U32}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def env_dc.hi(e: Mc.Env, +d: Nat, +cs: List<&2, Nat>) -> {Mc.Env.hi(Wd.Env.with_dc(e, d, cs)) == Mc.Env.hi(e) : U32}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def env_dc.pages(e: Mc.Env, +d: Nat, +cs: List<&2, Nat>) -> {Ct.Env.pages(Wd.Env.with_dc(e, d, cs)) == Ct.Env.pages(e) : Word(64n)}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def env_dc.calls(e: Mc.Env, +d: Nat, +cs: List<&2, Nat>) -> {Ca.Env.calls(Wd.Env.with_dc(e, d, cs)) == cs : List<&2, Nat>}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def env_dc.depth(e: Mc.Env, +d: Nat, +cs: List<&2, Nat>) -> {Mc.Env.depth(Wd.Env.with_dc(e, d, cs)) == d : Nat}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def env_dc.io(e: Mc.Env, +d: Nat, +cs: List<&2, Nat>) -> {Env.io(Wd.Env.with_dc(e, d, cs)) == Env.io(e) : IoState}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def env_same.io(e1: Mc.Env, e2: Mc.Env, h: Xs.EnvSame(e1, e2)) -> {Env.io(e2) == Env.io(e1) : IoState}:
  match e1 e2 h:
    case Mc.Env{_, _, _, _, +b1, _, _, _, _, _, _, _, +si1, +so1, +m1} Mc.Env{_, _, _, _, +b2, _, _, _, _, _, _, _, +si2, +so2, +m2} h0:
      (_, (_, (_, (_, (_, (_, (_, (eb, (_, (esi, (eso, em))))))))))) = h0
      %Equal.sym(Maybe<&2, Word(64n)>, b2, b1, eb) : {IoState{_, si2, so2, m2} == IoState{b1, si1, so1, m1} : IoState}
      %Equal.sym(Bs(), si2, si1, esi) : {IoState{b1, _, so2, m2} == IoState{b1, si1, so1, m1} : IoState}
      %Equal.sym(Bs(), so2, so1, eso) : {IoState{b1, si1, _, m2} == IoState{b1, si1, so1, m1} : IoState}
      %Equal.sym(XE.Mode, m2, m1, em) : {IoState{b1, si1, so1, _} == IoState{b1, si1, so1, m1} : IoState}
      {==}

def sim_env.with_dc(+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store, +d: Nat, +cs: List<&2, Nat>,
  hc_imp: CallsImp(SimWorld.e0_calls(sw), cs),
  senv: SimEnv<sw, e, xb, ws>) -> SimEnv<sw, Wd.Env.with_dc(e, d, cs), xb, ws>:
  match senv:
    case SimEnv{ebss, elo, ehi, em0, epages, _, hfw, hsr, hgl_t, hcs, hmem_top, eio}:
      +e2 = Wd.Env.with_dc(e, d, cs)
      +ebss2 = Equal.trans(U32, Mc.Env.bss(e2), Mc.Env.bss(e), SimWorld.bss(sw), env_dc.bss(e, d, cs), ebss)
      +elo2 = Equal.trans(U32, Mc.Env.lo(e2), Mc.Env.lo(e), SimWorld.lo(sw), env_dc.lo(e, d, cs), elo)
      +ehi2 = Equal.trans(U32, Mc.Env.hi(e2), Mc.Env.hi(e), SimWorld.hi(sw), env_dc.hi(e, d, cs), ehi)
      +em0_2 = Equal.trans(XM.Bytes, Mc.Env.m0(e2), Mc.Env.m0(e), SimWorld.m0(sw), Wd.env_dc.m0(e, d, cs), em0)
      +epages2 = Equal.trans(Word(64n), Ct.Env.pages(e2), Ct.Env.pages(e), SimWorld.pages(sw), env_dc.pages(e, d, cs), epages)
      +hcalls2: CallsImp(SimWorld.e0_calls(sw), Ca.Env.calls(e2)) =
        (%Equal.sym(List<&2, Nat>, Ca.Env.calls(e2), cs, env_dc.calls(e, d, cs)) : CallsImp(SimWorld.e0_calls(sw), _); hc_imp)
      +hfw2 = Wd.fn_world.with_env(e, e2, xb, SimWorld.ss(sw), SimWorld.n(sw), SimWorld.w(sw), SimWorld.a(sw), SimWorld.r(sw), SimWorld.ns(sw),
        env_dc.bss(e, d, cs), env_dc.lo(e, d, cs), env_dc.hi(e, d, cs), Wd.env_dc.m0(e, d, cs), hfw)
      +hsr2 = Wd.store_rel.with_dc(e, d, cs, xb, ws, SimWorld.nf(sw), SimWorld.argc(sw), SimWorld.tab(sw), hsr)
      +eio2 = Equal.trans(IoState, Env.io(e2), Env.io(e), SimWorld.io_top(sw), env_dc.io(e, d, cs), eio)
      SimEnv{ebss2, elo2, ehi2, em0_2, epages2, hcalls2, hfw2, hsr2, hgl_t, hcs, hmem_top, eio2}

def sim_env.with_depth(+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store, +d: Nat,
  senv: SimEnv<sw, e, xb, ws>) -> SimEnv<sw, Mc.Env.with_depth(e, d), xb, ws>:
  match senv:
    case SimEnv{ebss, elo, ehi, em0, epages, +hcalls, hfw, hsr, hgl_t, hcs, hmem_top, eio}:
      %Equal.sym(Mc.Env, Mc.Env.with_depth(e, d), Wd.Env.with_dc(e, d, Ca.Env.calls(e)), env.with_depth.eq_dc(e, d)) :
        SimEnv<sw, _, xb, ws>
      sim_env.with_dc(sw, e, xb, ws, d, Ca.Env.calls(e), hcalls,
        SimEnv{ebss, elo, ehi, em0, epages, hcalls, hfw, hsr, hgl_t, hcs, hmem_top, eio})

def sim_env.with_call(+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store,
  senv: SimEnv<sw, e, xb, ws>) -> SimEnv<sw, Ca.Env.with_call(e), xb, ws>:
  match senv:
    case SimEnv{ebss, elo, ehi, em0, epages, +hcalls, hfw, hsr, hgl_t, hcs, hmem_top, eio}:
      %Equal.sym(Mc.Env, Ca.Env.with_call(e), Wd.Env.with_dc(e, 1n+Mc.Env.depth(e), XE.Calls.tail(Ca.Env.calls(e))), env.with_call.eq_dc(e)) :
        SimEnv<sw, _, xb, ws>
      sim_env.with_dc(sw, e, xb, ws, 1n+Mc.Env.depth(e), XE.Calls.tail(Ca.Env.calls(e)),
        calls_imp.tail(SimWorld.e0_calls(sw), Ca.Env.calls(e), hcalls),
        SimEnv{ebss, elo, ehi, em0, epages, hcalls, hfw, hsr, hgl_t, hcs, hmem_top, eio})

def sim_env.below(+sw: SimWorld, +e: Mc.Env, +xb0: XM.Bytes, +xb1: XM.Bytes, +ws: Ex.Wasm.Store, +bound: Word(64n),
  +hle: {XW.U64.le_u(bound, SimWorld.bound_top(sw)) == True{} : Bool},
  +hb: Op.BelowEq(xb0, xb1, bound),
  senv: SimEnv<sw, e, xb0, ws>) -> SimEnv<sw, e, xb1, ws>:
  match senv:
    case SimEnv{ebss, elo, ehi, em0, epages, hcalls, hfw, hsr, hgl_t, hcs, hmem_top, eio}:
      +hc: Wd.CallMemEq(xb0, xb1, bound) = Wd.call_mem.of_below(xb0, xb1, bound, hb)
      +hfw2 = Wd.fn_world.call_mem(e, xb0, xb1, bound, SimWorld.ss(sw), SimWorld.n(sw), SimWorld.w(sw), SimWorld.a(sw), SimWorld.r(sw), SimWorld.ns(sw), hc, hfw)
      +hsr2 = Wd.store_rel.below(e, xb0, xb1, bound, ws, SimWorld.nf(sw), SimWorld.argc(sw), SimWorld.tab(sw), hsr, hb)
      +hcs2 = Op.below.code_same(xb0, xb1, SimWorld.m0(sw), bound, hcs, hb)
      +hmem_top2 = Wd.call_mem.trans(SimWorld.xb_init(sw), xb0, xb1, SimWorld.bound_top(sw), hmem_top,
        Wd.call_mem.widen(xb0, xb1, bound, SimWorld.bound_top(sw), hle, hc))
      SimEnv{ebss, elo, ehi, em0, epages, hcalls, hfw2, hsr2, hgl_t, hcs2, hmem_top2, eio}

def sim_env.over(+sw: SimWorld, +e: Mc.Env, +xb0: XM.Bytes, +xb1: XM.Bytes, +ws: Ex.Wasm.Store,
  +ho: Ca.OverEq(xb0, xb1),
  senv: SimEnv<sw, e, xb0, ws>) -> SimEnv<sw, e, xb1, ws>:
  match senv:
    case SimEnv{ebss, elo, ehi, em0, epages, hcalls, hfw, hsr, hgl_t, hcs, hmem_top, eio}:
      +hc: Wd.CallMemEq(xb0, xb1, SimWorld.bound_top(sw)) = Wd.call_mem.of_over(xb0, xb1, SimWorld.bound_top(sw), ho)
      +hfw2 = Wd.fn_world.call_mem(e, xb0, xb1, SimWorld.bound_top(sw), SimWorld.ss(sw), SimWorld.n(sw), SimWorld.w(sw), SimWorld.a(sw), SimWorld.r(sw), SimWorld.ns(sw), hc, hfw)
      +hsr2 = Wd.store_rel.over(e, xb0, xb1, ws, SimWorld.nf(sw), SimWorld.argc(sw), SimWorld.tab(sw), hsr, ho)
      +hcs2 = Ca.over.code_same(xb0, xb1, SimWorld.m0(sw), ho, hcs)
      +hmem_top2 = Wd.call_mem.trans(SimWorld.xb_init(sw), xb0, xb1, SimWorld.bound_top(sw), hmem_top, hc)
      SimEnv{ebss, elo, ehi, em0, epages, hcalls, hfw2, hsr2, hgl_t, hcs2, hmem_top2, eio}

def env.calls.xs_eq(e: Mc.Env) -> {Xs.env.calls(e) == Ca.Env.calls(e) : List<&2, Nat>}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def sim_env.plain_step(+sw: SimWorld, +e0: Mc.Env, +e1: Mc.Env, +xb0: XM.Bytes, +xb1: XM.Bytes,
  +ws0: Ex.Wasm.Store, +ws1: Ex.Wasm.Store, +bound: Word(64n),
  +hle: {XW.U64.le_u(bound, SimWorld.bound_top(sw)) == True{} : Bool},
  +hc: Wd.CallMemEq(xb0, xb1, bound),
  +hsame: Xs.EnvSame(e0, e1),
  hsr1: Wd.StoreRel(e1, xb1, ws1, SimWorld.nf(sw), SimWorld.argc(sw), SimWorld.tab(sw)),
  hgl_t1: Xs.AllTyped(Ex.Wasm.Store.globals(ws1), True{}),
  senv: SimEnv<sw, e0, xb0, ws0>) -> SimEnv<sw, e1, xb1, ws1>:
  (+sbss, (+slo, (+shi, (+sm0, (_, (+scalls, (+spages, _))))))) = hsame
  match senv:
    case SimEnv{ebss0, elo0, ehi0, em0_0, epages0, hcalls0, hfw0, _, _, hcs0, hmem_top0, eio0}:
      +ebss1 = Equal.trans(U32, Mc.Env.bss(e1), Mc.Env.bss(e0), SimWorld.bss(sw), sbss, ebss0)
      +elo1 = Equal.trans(U32, Mc.Env.lo(e1), Mc.Env.lo(e0), SimWorld.lo(sw), slo, elo0)
      +ehi1 = Equal.trans(U32, Mc.Env.hi(e1), Mc.Env.hi(e0), SimWorld.hi(sw), shi, ehi0)
      +em0_1 = Equal.trans(XM.Bytes, Mc.Env.m0(e1), Mc.Env.m0(e0), SimWorld.m0(sw), sm0, em0_0)
      +epages1 = Equal.trans(Word(64n), Ct.Env.pages(e1), Ct.Env.pages(e0), SimWorld.pages(sw), spages, epages0)
      +ecalls_eq: {Ca.Env.calls(e1) == Ca.Env.calls(e0) : List<&2, Nat>} =
        Equal.trans(List<&2, Nat>, Ca.Env.calls(e1), Xs.env.calls(e1), Ca.Env.calls(e0),
          Equal.sym(List<&2, Nat>, Xs.env.calls(e1), Ca.Env.calls(e1), env.calls.xs_eq(e1)),
          Equal.trans(List<&2, Nat>, Xs.env.calls(e1), Xs.env.calls(e0), Ca.Env.calls(e0), scalls, env.calls.xs_eq(e0)))
      +hcalls1: CallsImp(SimWorld.e0_calls(sw), Ca.Env.calls(e1)) =
        (%Equal.sym(List<&2, Nat>, Ca.Env.calls(e1), Ca.Env.calls(e0), ecalls_eq) : CallsImp(SimWorld.e0_calls(sw), _); hcalls0)
      +hfw_m = Wd.fn_world.call_mem(e0, xb0, xb1, bound, SimWorld.ss(sw), SimWorld.n(sw), SimWorld.w(sw), SimWorld.a(sw), SimWorld.r(sw), SimWorld.ns(sw), hc, hfw0)
      +hfw1 = Wd.fn_world.with_env(e0, e1, xb1, SimWorld.ss(sw), SimWorld.n(sw), SimWorld.w(sw), SimWorld.a(sw), SimWorld.r(sw), SimWorld.ns(sw),
        sbss, slo, shi, sm0, hfw_m)
      +hcs1 = Wd.call_mem.code_same(xb0, xb1, SimWorld.m0(sw), bound, hcs0, hc)
      +hmem_top1 = Wd.call_mem.trans(SimWorld.xb_init(sw), xb0, xb1, SimWorld.bound_top(sw), hmem_top0,
        Wd.call_mem.widen(xb0, xb1, bound, SimWorld.bound_top(sw), hle, hc))
      +eio1 = Equal.trans(IoState, Env.io(e1), Env.io(e0), SimWorld.io_top(sw), env_same.io(e0, e1, hsame), eio0)
      SimEnv{ebss1, elo1, ehi1, em0_1, epages1, hcalls1, hfw1, hsr1, hgl_t1, hcs1, hmem_top1, eio1}

def sim_env.code_same_env(+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store,
  senv: SimEnv<sw, e, xb, ws>) -> St.CodeSame(xb, Mc.Env.m0(e)):
  match senv:
    case SimEnv{_, _, _, _, _, _, _, hsr, _, _, _, _}:
      Wd.store_rel.code_same(e, xb, ws, SimWorld.nf(sw), SimWorld.argc(sw), SimWorld.tab(sw), hsr)

def sim_env.io(+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store,
  senv: SimEnv<sw, e, xb, ws>) -> {Env.io(e) == SimWorld.io_top(sw) : IoState}:
  match senv:
    case SimEnv{_, _, _, _, _, _, _, _, _, _, _, eio}: eio

def sim_env.mem_top(+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store,
  senv: SimEnv<sw, e, xb, ws>) -> Wd.CallMemEq(SimWorld.xb_init(sw), xb, SimWorld.bound_top(sw)):
  match senv:
    case SimEnv{_, _, _, _, _, _, _, _, _, _, hmem_top, _}: hmem_top

def sim_env.store_rel(+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store,
  senv: SimEnv<sw, e, xb, ws>) -> Wd.StoreRel(e, xb, ws, SimWorld.nf(sw), SimWorld.argc(sw), SimWorld.tab(sw)):
  match senv:
    case SimEnv{_, _, _, _, _, _, _, hsr, _, _, _, _}: hsr

def w64.le.refl(+a: Word(64n)) -> {XW.U64.le_u(a, a) == True{} : Bool}:
  Equal.cong(Cmp, Bool, z => Cmp.is_le(z), Word.cmp(64n, a, a), EQ{}, X.cmp.refl(64n, a))

def nat.ge.to_le(a: Nat, b: Nat, h: {Nat.is_ge(a, b) == True{} : Bool}) -> {Nat.is_le(b, a) == True{} : Bool}:
  match a b h:
    case 0n 0n _: {==}
    case 1n+_ 0n _: {==}
    case 0n 1n+_ h0: h0
    case 1n+p 1n+q h0: nat.ge.to_le(p, q, h0)

def nat.sub_succ_self(n: Nat) -> {Nat.sub(1n+n, n) == 1n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: nat.sub_succ_self(p)

def nat.le.k_step(+w: Nat, +k: Nat, h: {Nat.is_le(k, 64n) == True{} : Bool}) ->
  {Nat.is_le(k, K_step(w)) == True{} : Bool}:
  K.le.trans(k, 64n, K_step(w), h, K.le.add(64n, Nat.mul(12n, w)))

def nat.le.mul_succ(+k: Nat, +f: Nat, +ks: Nat, h: {Nat.is_le(k, ks) == True{} : Bool}) ->
  {Nat.is_le(k, Nat.mul(1n+f, ks)) == True{} : Bool}:
  K.le.trans(k, ks, Nat.add(ks, Nat.mul(f, ks)), h, K.le.add(ks, Nat.mul(f, ks)))

def nat.sub1_succ(n: Nat) -> {Nat.sub(1n+n, 1n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: {==}

def sim.code_span.to_env(+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store,
  +bs: Bs(), +rip: Word(64n),
  senv: SimEnv<sw, e, xb, ws>,
  hc: Mc.CodeSpan(bs, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), rip)) ->
  Mc.CodeSpan(bs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip):
  match senv:
    case SimEnv{ebss, elo, ehi, em0, _, _, _, _, _, _, _, _}:
      %Equal.sym(U32, Mc.Env.bss(e), SimWorld.bss(sw), ebss) : Mc.CodeSpan(bs, _, Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip)
      %Equal.sym(U32, Mc.Env.lo(e), SimWorld.lo(sw), elo) : Mc.CodeSpan(bs, SimWorld.bss(sw), _, Mc.Env.hi(e), Mc.Env.m0(e), rip)
      %Equal.sym(U32, Mc.Env.hi(e), SimWorld.hi(sw), ehi) : Mc.CodeSpan(bs, SimWorld.bss(sw), SimWorld.lo(sw), _, Mc.Env.m0(e), rip)
      %Equal.sym(XM.Bytes, Mc.Env.m0(e), SimWorld.m0(sw), em0) : Mc.CodeSpan(bs, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), _, rip)
      hc

def sim.code_span.from_env(+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store,
  +bs: Bs(), +rip: Word(64n),
  senv: SimEnv<sw, e, xb, ws>,
  hc: Mc.CodeSpan(bs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip)) ->
  Mc.CodeSpan(bs, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), rip):
  match senv:
    case SimEnv{ebss, elo, ehi, em0, _, _, _, _, _, _, _, _}:
      %ebss : Mc.CodeSpan(bs, _, SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), rip)
      %elo : Mc.CodeSpan(bs, Mc.Env.bss(e), _, SimWorld.hi(sw), SimWorld.m0(sw), rip)
      %ehi : Mc.CodeSpan(bs, Mc.Env.bss(e), Mc.Env.lo(e), _, SimWorld.m0(sw), rip)
      %em0 : Mc.CodeSpan(bs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), _, rip)
      hc

def sim.return.slow_finish(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +rbp: Word(64n), +tw: Bool, +v_ret: Sx.Wasm.Value,
  +hv_t: Wd.ValTyped(v_ret, tw),
  +k1: Nat, +rs2: XE.Regs,
  +hk1_ge3: {Nat.is_ge(k1, 3n) == True{} : Bool},
  +hk1_le5: {Nat.is_le(k1, 5n) == True{} : Bool},
  hsteps1: XSt.Steps(k1, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(Mc.Env.with_depth(e, Nat.sub(Mc.Env.depth(e), 1n)), rs2, xb, bits)),
  +ew_done: {Ex.Wasm.step(SimWorld.fx(sw), wf, ws) == Ex.Wasm.Step.done{[v_ret], ws} : Ex.Wasm.Step},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  +rest: List<&2, Em.Instr>, +tb: Bs(), +wl: List<&2, Ex.Wasm.Label>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +m: U32, +pk: U32, +base: U32, +pa: U32, +psa: U32, +twc: Bool, +toc: T.Out,
  +rbpc: Word(64n), +rspc: Word(64n), +ripr: Word(64n), +stkr: List<&2, Sx.Wasm.Value>, +vsr: List<&2, Bool>, +wo: List<&2, Ex.Wasm.Frame>,
  +ewc: {wc == Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stkr, locs}, wo} : List<&2, Ex.Wasm.Frame>},
  +erip2: {XE.Regs.rip(rs2) == ripr : Word(64n)},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbpc, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hfs_c: Op.FrameStack(rbpc, rspc, Ob.Ctx{m, Ob.Spills.of(pk)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbpc, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbpc), HiFloor(List.length(&2, Ex.Wasm.Frame, wo))) == True{} : Bool},
  +hnc_c: {H.carry(m, Ob.Spills.of(pk)) == False{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(pk)), 4294967294) == True{} : Bool},
  +hm_c: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_c: {U32.is_lt(pk, 2147483648) == True{} : Bool},
  hlm_c: Wd.LocalsMatch(xb, rbpc, locs, mask, 0),
  +hfl_c: Op.LocalsFit(0, locs, m),
  hloc_t_c: Xs.AllTyped(locs, twc),
  +hloc_len_c: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le_c: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +eb_len: {U32.to_nat(base) == List.length(&2, Sx.Wasm.Value, stkr) : Nat},
  +hb_lt_m: {U32.is_lt(base, 4294967295) == True{} : Bool},
  hst0: Wd.StackTyped(stkr, vsr),
  +hd_le_c: {U32.is_le(U32.inc(base), pa) == True{} : Bool},
  +hp_le_c: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.inc(base), pa, psa})), pk) == True{} : Bool},
  +htyp_c: {T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), twc, Con{tw, vsr}) == Some{toc} : Maybe<&2, T.Out>},
  +hseen_c: {T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef_c: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca_c: {Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc_ret: Mc.CodeSpan(K.app(Word(8n), Ca.CallSlow.resume_bs(base, Ob.Ctx{m, Ob.Spills.of(pk)}),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(pk)}, U32.inc(base), SimWorld.n(sw), tb)),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), ripr),
  labels_c: SimLabels<Ob.Ctx{m, Ob.Spills.of(pk)}, m, pk, SimWorld.n(sw), SimWorld.cn(sw), twc, wl, tb, toc, mask>,
  out: SimCallers<sw, xb, wo, rbpc, twc>,
  senv2: SimEnv<sw, Mc.Env.with_depth(e, Nat.sub(Mc.Env.depth(e), 1n)), xb, ws>,
  qres: Ca.CallSlowResumeOk(Mc.Env.with_depth(e, Nat.sub(Mc.Env.depth(e), 1n)), rs2, xb, bits, rspc, rbpc, base, Ob.Ctx{m, Ob.Spills.of(pk)}, stkr, v_ret)) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>:
  (+k2, (+rs3, (+xb3, (+hk2_ge1, (+hk2_le12, (hsteps2, (erip3, (hpin3, (+hbel3, hstk3))))))))) = qres
  +e2 = Mc.Env.with_depth(e, Nat.sub(Mc.Env.depth(e), 1n))
  +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(pk)}
  +hal_c = fs.al(rbpc, rspc, ctx_c, hfs_c)
  +hhi_c_81 = fs.hi(rbpc, rspc, ctx_c, hfs_c)
  +hle_c = fs.le(rbpc, rspc, ctx_c, hfs_c)
  +res_bs = Ca.CallSlow.resume_bs(base, ctx_c)
  +rest_bs = Xe.Code.bytes(rest, ctx_c, U32.inc(base), SimWorld.n(sw), tb)
  +erip3_r: {XE.Regs.rip(rs3) == Word.add(64n, ripr, XW.U64.from_nat(List.length(&2, Word(8n), res_bs))) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs3), Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(List.length(&2, Word(8n), res_bs))),
      Word.add(64n, ripr, XW.U64.from_nat(List.length(&2, Word(8n), res_bs))), erip3,
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), res_bs))), XE.Regs.rip(rs2), ripr, erip2))
  +hc_rest3: Mc.CodeSpan(rest_bs, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs3)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs3), Word.add(64n, ripr, XW.U64.from_nat(List.length(&2, Word(8n), res_bs))), erip3_r) :
      Mc.CodeSpan(rest_bs, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), _);
     Mc.code_span.r(res_bs, rest_bs, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), ripr, hc_ret))
  +hm_c5: {U32.is_lt(m, 4294967295) == True{} : Bool} = Op.u32.lt_trans(m, 4294967294, 4294967295, hm_c, {==})
  +h1_le_m1: {U32.is_le(1, U32.inc(m)) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_le(1, U32.inc(m)), Nat.is_le(1n, U32.to_nat(U32.inc(m))), Wd.u32.le.to_nat_eq(1, U32.inc(m))) : {_ == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(U32.inc(m)), 1n+U32.to_nat(m), In.u32.inc.to_nat(m, hm_c5)) : {Nat.is_le(1n, _) == True{} : Bool};
     nat.le.zero(U32.to_nat(m)))
  +hm1_le_s1: {XW.U64.le_u(Iv.SlotAddr(rbpc, U32.inc(m)), Iv.SlotAddr(rbpc, 1)) == True{} : Bool} =
    Op.slot_addr.le_of_ge(rbpc, 1, U32.inc(m), hhi_c_81, h1_le_m1)
  +hm1_le_top: {XW.U64.le_u(Iv.SlotAddr(rbpc, U32.inc(m)), SimWorld.bound_top(sw)) == True{} : Bool} =
    Iv.cmp.trans.le(64n, Iv.SlotAddr(rbpc, U32.inc(m)), Iv.SlotAddr(rbpc, 1), SimWorld.bound_top(sw), hm1_le_s1, hb_top_c)
  +hcm_m1: Wd.CallMemEq(xb, xb3, Iv.SlotAddr(rbpc, U32.inc(m))) = Wd.call_mem.of_below(xb, xb3, Iv.SlotAddr(rbpc, U32.inc(m)), hbel3)
  +hcm_s1: Wd.CallMemEq(xb, xb3, Iv.SlotAddr(rbpc, 1)) = Wd.call_mem.widen(xb, xb3, Iv.SlotAddr(rbpc, U32.inc(m)), Iv.SlotAddr(rbpc, 1), hm1_le_s1, hcm_m1)
  +hlm_c3: Wd.LocalsMatch(xb3, rbpc, locs, mask, 0) =
    Wd.locals_match.call_mem(xb, xb3, Iv.SlotAddr(rbpc, U32.inc(m)), rbpc, m, locs, mask, 0, hal_c, hhi_c_81, hm_c5,
      w64.le.refl(Iv.SlotAddr(rbpc, U32.inc(m))), hfl_c, hlm_c, hcm_m1)
  +out3 = callers.call_mem(sw, xb, xb3, wo, rbpc, twc, hal_c, hhi_c_81, hle_c, hr8_c, hcm_s1, out)
  +senv3 = sim_env.below(sw, e2, xb, xb3, ws, Iv.SlotAddr(rbpc, U32.inc(m)), hm1_le_top, hbel3, senv2)
  +cs_l = List.replicate(Nat, n_cs, 16n)
  +wf_caller: Ex.Wasm.Frame = Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stkr, locs}
  +wf1: Ex.Wasm.Frame = Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, Con{v_ret, stkr}, locs}
  +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf, wc}, ws, cs_l) ==
             Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{wf1, wo}, ws, cs_l) : Wm.Wasm.Call} =
    (%Equal.sym(List<&2, Ex.Wasm.Frame>, wc, Con{wf_caller, wo}, ewc) :
      {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf, _}, ws, cs_l) ==
       Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{wf1, wo}, ws, cs_l) : Wm.Wasm.Call};
     Equal.cong(Ex.Wasm.Step, Wm.Wasm.Call,
       st => Wm.Wasm.call.stepped(st, Con{wf_caller, wo}, cs_l, 1n+n_vm, fs => st0 => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st0, c)),
       Ex.Wasm.step(SimWorld.fx(sw), wf, ws), Ex.Wasm.Step.done{[v_ret], ws}, ew_done))
  +elen_wc: {List.length(&2, Ex.Wasm.Frame, wc) == 1n+List.length(&2, Ex.Wasm.Frame, wo) : Nat} =
    Equal.cong(List<&2, Ex.Wasm.Frame>, Nat, z => List.length(&2, Ex.Wasm.Frame, z), wc, Con{wf_caller, wo}, ewc)
  +edep_e2: {Mc.Env.depth(e2) == 1n+List.length(&2, Ex.Wasm.Frame, wo) : Nat} =
    Equal.trans(Nat, Mc.Env.depth(e2), Nat.sub(Mc.Env.depth(e), 1n), 1n+List.length(&2, Ex.Wasm.Frame, wo),
      Equal.trans(Nat, Mc.Env.depth(e2), Mc.Env.depth(Wd.Env.with_dc(e, Nat.sub(Mc.Env.depth(e), 1n), Ca.Env.calls(e))), Nat.sub(Mc.Env.depth(e), 1n),
        Equal.cong(Mc.Env, Nat, z => Mc.Env.depth(z), e2, Wd.Env.with_dc(e, Nat.sub(Mc.Env.depth(e), 1n), Ca.Env.calls(e)), env.with_depth.eq_dc(e, Nat.sub(Mc.Env.depth(e), 1n))),
        env_dc.depth(e, Nat.sub(Mc.Env.depth(e), 1n), Ca.Env.calls(e))),
      Equal.trans(Nat, Nat.sub(Mc.Env.depth(e), 1n), Nat.sub(1n+List.length(&2, Ex.Wasm.Frame, wc), 1n), 1n+List.length(&2, Ex.Wasm.Frame, wo),
        Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), Mc.Env.depth(e), 1n+List.length(&2, Ex.Wasm.Frame, wc), edepth),
        Equal.trans(Nat, Nat.sub(1n+List.length(&2, Ex.Wasm.Frame, wc), 1n), List.length(&2, Ex.Wasm.Frame, wc), 1n+List.length(&2, Ex.Wasm.Frame, wo),
          nat.sub1_succ(List.length(&2, Ex.Wasm.Frame, wc)), elen_wc)))
  +hdepth_wo: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wo), 15n) == True{} : Bool} =
    K.le.trans(List.length(&2, Ex.Wasm.Frame, wo), 1n+List.length(&2, Ex.Wasm.Frame, wo), 15n,
      K.le.succ(List.length(&2, Ex.Wasm.Frame, wo), List.length(&2, Ex.Wasm.Frame, wo), K.le.refl(List.length(&2, Ex.Wasm.Frame, wo))),
      (%elen_wc : {Nat.is_le(_, 15n) == True{} : Bool}; hdepth_le))
  +ktot = Nat.add(k1, k2)
  +hktot_ge1: {Nat.is_le(1n, ktot) == True{} : Bool} =
    K.le.trans(1n, k1, ktot, K.le.trans(1n, 3n, k1, {==}, nat.ge.to_le(k1, 3n, hk1_ge3)), K.le.add(k1, k2))
  +hktot_hi: {Nat.is_le(ktot, K_step(SimWorld.w(sw))) == True{} : Bool} =
    nat.le.k_step(SimWorld.w(sw), ktot, K.le.trans(ktot, 17n, 64n, Ca.nat.le.add_both(k1, 5n, k2, 12n, hk1_le5, hk2_le12), {==}))
  +htl_le: {Nat.is_le(TotalLabels(wf1, wo), TotalLabels(wf, wc)) == True{} : Bool} =
    (%Equal.sym(List<&2, Ex.Wasm.Frame>, wc, Con{wf_caller, wo}, ewc) : {Nat.is_le(TotalLabels(wf1, wo), TotalLabels(wf, _)) == True{} : Bool};
     (%Equal.sym(Nat, Nat.add(Frame.label_count(wf), TotalLabels(wf1, wo)), Nat.add(TotalLabels(wf1, wo), Frame.label_count(wf)), K.add.comm(Frame.label_count(wf), TotalLabels(wf1, wo))) :
       {Nat.is_le(TotalLabels(wf1, wo), _) == True{} : Bool}; K.le.add(TotalLabels(wf1, wo), Frame.label_count(wf))))
  +hcred: {Nat.is_le(1n+TotalLabels(wf1, wo), Nat.add(ktot, TotalLabels(wf, wc))) == True{} : Bool} =
    Ca.nat.le.add_both(1n, ktot, TotalLabels(wf1, wo), TotalLabels(wf, wc), hktot_ge1, htl_le)
  +ed_inc: {U32.to_nat(U32.inc(base)) == 1n+List.length(&2, Sx.Wasm.Value, stkr) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.inc(base)), 1n+U32.to_nat(base), 1n+List.length(&2, Sx.Wasm.Value, stkr),
      In.u32.inc.to_nat(base, hb_lt_m), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(base), List.length(&2, Sx.Wasm.Value, stkr), eb_len))
  +hn_cs1: {Nat.is_le(f_rem, n_cs) == True{} : Bool} = K.le.trans(f_rem, 1n+f_rem, n_cs, K.le.succ(f_rem, f_rem, K.le.refl(f_rem)), hn_cs)
  +hsteps_tot = XSt.steps.trans(k1, k2, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e2, rs2, xb, bits), Mc.StateOf(e2, rs3, xb3, bits), hsteps1, hsteps2)
  +frame1: SimFrame<sw, e2, rs3, xb3, ws, wf1, wo> =
    SimFrame.normal{rspc, rbpc, m, pk, rest, tb, wl, U32.inc(base), pa, psa, Con{v_ret, stkr}, locs, mask, Con{tw, vsr}, twc, toc,
      {==}, hfs_c, hr8_c, hhi_c, hdepth_wo, edep_e2, hnc_c, hlt_c, hm_c, hpk_c, hpin3,
      hlm_c3, hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, hstk3, (hv_t, hst0), ed_inc, hd_le_c, hp_le_c,
      htyp_c, hseen_c, hdef_c, hca_c, hc_rest3, hb_top_c, labels_c, out3}
  SimStep.next{ktot, n_cs, e2, rs3, xb3, bits, ws, wf1, wo, hn_cs1, ew_step, hsteps_tot, hktot_hi, hcred, senv3, frame1}

def sim.return(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +rbp: Word(64n), +tw: Bool, +v_ret: Sx.Wasm.Value,
  +hv_t: Wd.ValTyped(v_ret, tw),
  hret: Op.OpRet(e, rs, xb, bits, rbp, v_ret),
  +ew_done: {Ex.Wasm.step(SimWorld.fx(sw), wf, ws) == Ex.Wasm.Step.done{[v_ret], ws} : Ex.Wasm.Step},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  senv: SimEnv<sw, e, xb, ws>,
  callers: SimCallers<sw, xb, wc, rbp, tw>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>:
  (+k1, (+rs2, (+hk1_ge3, (+hk1_le5, (hsteps1, (+erax, (erip, (g4, (g5, (g12, (g13, (g14, g15)))))))))))) = hret
  match callers:
    case SimCallers.top{+ewc, etw, erbp, eret, ersp, _}:
      +e2 = Mc.Env.with_depth(e, Nat.sub(Mc.Env.depth(e), 1n))
      +edep_e2: {Mc.Env.depth(e2) == 0n : Nat} =
        Equal.trans(Nat, Mc.Env.depth(e2), Nat.sub(Mc.Env.depth(e), 1n), 0n,
          Equal.trans(Nat, Mc.Env.depth(e2), Mc.Env.depth(Wd.Env.with_dc(e, Nat.sub(Mc.Env.depth(e), 1n), Ca.Env.calls(e))), Nat.sub(Mc.Env.depth(e), 1n),
            Equal.cong(Mc.Env, Nat, z => Mc.Env.depth(z), e2, Wd.Env.with_dc(e, Nat.sub(Mc.Env.depth(e), 1n), Ca.Env.calls(e)), env.with_depth.eq_dc(e, Nat.sub(Mc.Env.depth(e), 1n))),
            env_dc.depth(e, Nat.sub(Mc.Env.depth(e), 1n), Ca.Env.calls(e))),
          Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), Mc.Env.depth(e), 1n,
            Equal.trans(Nat, Mc.Env.depth(e), 1n+List.length(&2, Ex.Wasm.Frame, wc), 1n, edepth,
              Equal.cong(List<&2, Ex.Wasm.Frame>, Nat, z => 1n+List.length(&2, Ex.Wasm.Frame, z), wc, Nil{}, ewc))))
      +cs_l = List.replicate(Nat, n_cs, 16n)
      +ew_top: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf, wc}, ws, cs_l) ==
                Wm.Wasm.Call.done{[v_ret], ws, cs_l, 1n+n_vm} : Wm.Wasm.Call} =
        (%Equal.sym(List<&2, Ex.Wasm.Frame>, wc, Nil{}, ewc) :
          {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf, _}, ws, cs_l) == Wm.Wasm.Call.done{[v_ret], ws, cs_l, 1n+n_vm} : Wm.Wasm.Call};
         Equal.cong(Ex.Wasm.Step, Wm.Wasm.Call,
           st => Wm.Wasm.call.stepped(st, Nil{}, cs_l, 1n+n_vm, fs => st0 => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st0, c)),
           Ex.Wasm.step(SimWorld.fx(sw), wf, ws), Ex.Wasm.Step.done{[v_ret], ws}, ew_done))
      +hk_ge1: {Nat.is_le(1n, k1) == True{} : Bool} = K.le.trans(1n, 3n, k1, {==}, nat.ge.to_le(k1, 3n, hk1_ge3))
      +hlo: {Nat.is_le(Nat.sub(1n+n_vm, n_vm), Nat.add(k1, TotalLabels(wf, wc))) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.sub(1n+n_vm, n_vm), 1n, nat.sub_succ_self(n_vm)) : {Nat.is_le(_, Nat.add(k1, TotalLabels(wf, wc))) == True{} : Bool};
         K.le.trans(1n, k1, Nat.add(k1, TotalLabels(wf, wc)), hk_ge1, K.le.add(k1, TotalLabels(wf, wc))))
      +hhi: {Nat.is_le(k1, Nat.mul(1n+f_rem, K_step(SimWorld.w(sw)))) == True{} : Bool} =
        nat.le.mul_succ(k1, f_rem, K_step(SimWorld.w(sw)), nat.le.k_step(SimWorld.w(sw), k1, K.le.trans(k1, 5n, 64n, hk1_le5, {==})))
      +hv_top: Wd.ValTyped(v_ret, SimWorld.tw_top(sw)) = (%etw : Wd.ValTyped(v_ret, _); hv_t)
      +erip_top: {XE.Regs.rip(rs2) == SimWorld.rip_top(sw) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs2), St.Bytes.load64(xb, Word.add(64n, rbp, XW.U64.from_nat(8n))), SimWorld.rip_top(sw), erip, eret)
      +hpin_top: Iv.PinnedRegs(rs2, SimWorld.rsp_top(sw), SimWorld.rbp_top(sw)) =
        (Equal.trans(Word(64n), XE.Regs.get(rs2, 4), Word.add(64n, Word.add(64n, rbp, XW.U64.from_nat(8n)), XW.U64.from_nat(8n)), SimWorld.rsp_top(sw), g4, ersp),
        (Equal.trans(Word(64n), XE.Regs.get(rs2, 5), St.Bytes.load64(xb, rbp), SimWorld.rbp_top(sw), g5, erbp),
        (g12, (g13, (g14, g15)))))
      +senv2 = sim_env.with_depth(sw, e, xb, ws, Nat.sub(Mc.Env.depth(e), 1n), senv)
      SimStep.stop{SimOut.done{k1, 1n+n_vm, v_ret, e2, rs2, xb, bits, ws, cs_l, ew_top, hsteps1, hlo, hhi, hv_top, erax, erip_top, hpin_top, edep_e2, senv2}}

    case SimCallers.fast{+rest, +tb, +wl, +locs, +mask, +m, +pk, +pa, +psa, +twc, +toc, +rbpc, +rspc, +ripr, +wo,
        +ewc, erbp, eret, ersp, _, _, hb_top_c, +hfs_c, hr8_c, hhi_c, hnc_c, hlt_c, hm_c, hpk_c,
        hlm_c, hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, hd_le_c, hp_le_c, htyp_c, hseen_c, hdef_c, hca_c, hc_ret, labels_c, out}:
      +e2 = Mc.Env.with_depth(e, Nat.sub(Mc.Env.depth(e), 1n))
      +cs_l = List.replicate(Nat, n_cs, 16n)
      +wf_caller: Ex.Wasm.Frame = Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, Nil{}, locs}
      +wf1: Ex.Wasm.Frame = Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, [v_ret], locs}
      +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf, wc}, ws, cs_l) ==
                 Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{wf1, wo}, ws, cs_l) : Wm.Wasm.Call} =
        (%Equal.sym(List<&2, Ex.Wasm.Frame>, wc, Con{wf_caller, wo}, ewc) :
          {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf, _}, ws, cs_l) ==
           Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{wf1, wo}, ws, cs_l) : Wm.Wasm.Call};
         Equal.cong(Ex.Wasm.Step, Wm.Wasm.Call,
           st => Wm.Wasm.call.stepped(st, Con{wf_caller, wo}, cs_l, 1n+n_vm, fs => st0 => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st0, c)),
           Ex.Wasm.step(SimWorld.fx(sw), wf, ws), Ex.Wasm.Step.done{[v_ret], ws}, ew_done))
      +elen_wc: {List.length(&2, Ex.Wasm.Frame, wc) == 1n+List.length(&2, Ex.Wasm.Frame, wo) : Nat} =
        Equal.cong(List<&2, Ex.Wasm.Frame>, Nat, z => List.length(&2, Ex.Wasm.Frame, z), wc, Con{wf_caller, wo}, ewc)
      +edep_e2: {Mc.Env.depth(e2) == 1n+List.length(&2, Ex.Wasm.Frame, wo) : Nat} =
        Equal.trans(Nat, Mc.Env.depth(e2), Nat.sub(Mc.Env.depth(e), 1n), 1n+List.length(&2, Ex.Wasm.Frame, wo),
          Equal.trans(Nat, Mc.Env.depth(e2), Mc.Env.depth(Wd.Env.with_dc(e, Nat.sub(Mc.Env.depth(e), 1n), Ca.Env.calls(e))), Nat.sub(Mc.Env.depth(e), 1n),
            Equal.cong(Mc.Env, Nat, z => Mc.Env.depth(z), e2, Wd.Env.with_dc(e, Nat.sub(Mc.Env.depth(e), 1n), Ca.Env.calls(e)), env.with_depth.eq_dc(e, Nat.sub(Mc.Env.depth(e), 1n))),
            env_dc.depth(e, Nat.sub(Mc.Env.depth(e), 1n), Ca.Env.calls(e))),
          Equal.trans(Nat, Nat.sub(Mc.Env.depth(e), 1n), Nat.sub(1n+List.length(&2, Ex.Wasm.Frame, wc), 1n), 1n+List.length(&2, Ex.Wasm.Frame, wo),
            Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), Mc.Env.depth(e), 1n+List.length(&2, Ex.Wasm.Frame, wc), edepth),
            Equal.trans(Nat, Nat.sub(1n+List.length(&2, Ex.Wasm.Frame, wc), 1n), List.length(&2, Ex.Wasm.Frame, wc), 1n+List.length(&2, Ex.Wasm.Frame, wo),
              nat.sub1_succ(List.length(&2, Ex.Wasm.Frame, wc)), elen_wc)))
      +hdepth_wo: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wo), 15n) == True{} : Bool} =
        K.le.trans(List.length(&2, Ex.Wasm.Frame, wo), 1n+List.length(&2, Ex.Wasm.Frame, wo), 15n,
          K.le.succ(List.length(&2, Ex.Wasm.Frame, wo), List.length(&2, Ex.Wasm.Frame, wo), K.le.refl(List.length(&2, Ex.Wasm.Frame, wo))),
          (%elen_wc : {Nat.is_le(_, 15n) == True{} : Bool}; hdepth_le))
      +hk_ge1: {Nat.is_le(1n, k1) == True{} : Bool} = K.le.trans(1n, 3n, k1, {==}, nat.ge.to_le(k1, 3n, hk1_ge3))
      +htl_le: {Nat.is_le(TotalLabels(wf1, wo), TotalLabels(wf, wc)) == True{} : Bool} =
        (%Equal.sym(List<&2, Ex.Wasm.Frame>, wc, Con{wf_caller, wo}, ewc) : {Nat.is_le(TotalLabels(wf1, wo), TotalLabels(wf, _)) == True{} : Bool};
         (%Equal.sym(Nat, Nat.add(Frame.label_count(wf), TotalLabels(wf1, wo)), Nat.add(TotalLabels(wf1, wo), Frame.label_count(wf)), K.add.comm(Frame.label_count(wf), TotalLabels(wf1, wo))) :
           {Nat.is_le(TotalLabels(wf1, wo), _) == True{} : Bool}; K.le.add(TotalLabels(wf1, wo), Frame.label_count(wf))))
      +hcred: {Nat.is_le(1n+TotalLabels(wf1, wo), Nat.add(k1, TotalLabels(wf, wc))) == True{} : Bool} =
        Ca.nat.le.add_both(1n, k1, TotalLabels(wf1, wo), TotalLabels(wf, wc), hk_ge1, htl_le)
      +erip2: {XE.Regs.rip(rs2) == ripr : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs2), St.Bytes.load64(xb, Word.add(64n, rbp, XW.U64.from_nat(8n))), ripr, erip, eret)
      +hpin2: Iv.PinnedRegs(rs2, rspc, rbpc) =
        (Equal.trans(Word(64n), XE.Regs.get(rs2, 4), Word.add(64n, Word.add(64n, rbp, XW.U64.from_nat(8n)), XW.U64.from_nat(8n)), rspc, g4, ersp),
        (Equal.trans(Word(64n), XE.Regs.get(rs2, 5), St.Bytes.load64(xb, rbp), rbpc, g5, erbp),
        (g12, (g13, (g14, g15)))))
      +hc2: Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(pk)}, 1, SimWorld.n(sw), tb),
              SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs2)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs2), ripr, erip2) :
          Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(pk)}, 1, SimWorld.n(sw), tb), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), _); hc_ret)
      +senv2 = sim_env.with_depth(sw, e, xb, ws, Nat.sub(Mc.Env.depth(e), 1n), senv)
      +hn_cs1: {Nat.is_le(f_rem, n_cs) == True{} : Bool} = K.le.trans(f_rem, 1n+f_rem, n_cs, K.le.succ(f_rem, f_rem, K.le.refl(f_rem)), hn_cs)
      +frame1: SimFrame<sw, e2, rs2, xb, ws, wf1, wo> =
        SimFrame.normal{rspc, rbpc, m, pk, rest, tb, wl, 1, pa, psa, [v_ret], locs, mask, [tw], twc, toc,
          {==}, hfs_c, hr8_c, hhi_c, hdepth_wo, edep_e2, hnc_c, hlt_c, hm_c, hpk_c, hpin2,
          hlm_c, hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, (erax, Unit{}), (hv_t, Unit{}), {==}, hd_le_c, hp_le_c,
          htyp_c, hseen_c, hdef_c, hca_c, hc2, hb_top_c, labels_c, out}
      SimStep.next{k1, n_cs, e2, rs2, xb, bits, ws, wf1, wo, hn_cs1, ew_step, hsteps1,
        nat.le.k_step(SimWorld.w(sw), k1, K.le.trans(k1, 5n, 64n, hk1_le5, {==})), hcred, senv2, frame1}

    case SimCallers.slow{+rest, +tb, +wl, +locs, +mask, +m, +pk, +base, +pa, +psa, +twc, +toc, +rbpc, +rspc, +ripr, +rs0, +stkr, +vsr, +wo,
        ewc, erbp, eret, ersp, _, _, _, +hb_top_c, +hfs_c, +hr8_c, hhi_c, hsp_c_hi, hsp_c_le, hnc_c, hlt_c, +hm_c, hpk_c,
        hlm_c, +hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, hok_b, +eb_len, +hb_lt_m, _, hsav, hstk0, hst0,
        hd_le_c, hp_le_c, htyp_c, hseen_c, hdef_c, hca_c, +hc_ret, labels_c, out}:
      +e2 = Mc.Env.with_depth(e, Nat.sub(Mc.Env.depth(e), 1n))
      +senv2 = sim_env.with_depth(sw, e, xb, ws, Nat.sub(Mc.Env.depth(e), 1n), senv)
      +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(pk)}
      +erip2: {XE.Regs.rip(rs2) == ripr : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs2), St.Bytes.load64(xb, Word.add(64n, rbp, XW.U64.from_nat(8n))), ripr, erip, eret)
      +ersp2: {XE.Regs.get(rs2, 4) == Word.sub(64n, rspc, XW.U64.from_nat(SavePadDist(base))) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs2, 4), Word.add(64n, Word.add(64n, rbp, XW.U64.from_nat(8n)), XW.U64.from_nat(8n)),
          Word.sub(64n, rspc, XW.U64.from_nat(SavePadDist(base))), g4, ersp)
      +erbp2: {XE.Regs.get(rs2, 5) == rbpc : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs2, 5), St.Bytes.load64(xb, rbp), rbpc, g5, erbp)
      +ed_b: {U32.from_nat(List.length(&2, Sx.Wasm.Value, stkr)) == base : U32} =
        Equal.trans(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, stkr)), U32.from_nat(U32.to_nat(base)), base,
          Equal.cong(Nat, U32, z => U32.from_nat(z), List.length(&2, Sx.Wasm.Value, stkr), U32.to_nat(base), Equal.sym(Nat, U32.to_nat(base), List.length(&2, Sx.Wasm.Value, stkr), eb_len)),
          Op.u32.from_to_nat(base))
      +hlen_b: {Nat.is_le(List.length(&2, Sx.Wasm.Value, stkr), U32.to_nat(base)) == True{} : Bool} =
        (%eb_len : {Nat.is_le(_, U32.to_nat(base)) == True{} : Bool}; K.le.refl(U32.to_nat(base)))
      +res_bs = Ca.CallSlow.resume_bs(base, ctx_c)
      +rest_bs = Xe.Code.bytes(rest, ctx_c, U32.inc(base), SimWorld.n(sw), tb)
      +hc_all_e2 = sim.code_span.to_env(sw, e2, xb, ws, K.app(Word(8n), res_bs, rest_bs), ripr, senv2, hc_ret)
      +hc_res_e2: Mc.CodeSpan(res_bs, Mc.Env.bss(e2), Mc.Env.lo(e2), Mc.Env.hi(e2), Mc.Env.m0(e2), XE.Regs.rip(rs2)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs2), ripr, erip2) : Mc.CodeSpan(res_bs, Mc.Env.bss(e2), Mc.Env.lo(e2), Mc.Env.hi(e2), Mc.Env.m0(e2), _);
         Mc.code_span.l(res_bs, rest_bs, Mc.Env.bss(e2), Mc.Env.lo(e2), Mc.Env.hi(e2), Mc.Env.m0(e2), ripr, hc_all_e2))
      +hcs_e2: St.CodeSame(xb, Mc.Env.m0(e2)) = sim_env.code_same_env(sw, e2, xb, ws, senv2)
      +qres = Ca.step.call_slow_resume(e2, rs2, xb, bits, rs0, rspc, rbpc, base, ctx_c, stkr, v_ret,
        erax, ersp2, erbp2, g12, g13, g14, g15, hsp_c_hi, hsp_c_le, hfs_c, hok_b, ed_b, hlen_b, hsav, hstk0, hcs_e2, hc_res_e2)
      sim.return.slow_finish(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc, rbp, tw, v_ret, hv_t,
        k1, rs2, hk1_ge3, hk1_le5, hsteps1, ew_done, edepth, hdepth_le, hn_cs,
        rest, tb, wl, locs, mask, m, pk, base, pa, psa, twc, toc, rbpc, rspc, ripr, stkr, vsr, wo,
        ewc, erip2, hb_top_c, hfs_c, hr8_c, hhi_c, hnc_c, hlt_c, hm_c, hpk_c,
        hlm_c, hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, eb_len, hb_lt_m, hst0,
        hd_le_c, hp_le_c, htyp_c, hseen_c, hdef_c, hca_c, hc_ret, labels_c, out, senv2, qres)

# --- 3.2: Control-flow transitions (sim.step.nil, sim.step.if, sim.step.when) ---

def stack_typed.one(stk: List<&2, Sx.Wasm.Value>, +b: Bool, h: Wd.StackTyped(stk, [b])) ->
  Sigma<&2, &2, Sx.Wasm.Value, v => K.P2({stk == [v] : List<&2, Sx.Wasm.Value>}, Wd.ValTyped(v, b))>:
  match stk h:
    case Nil{} hf: Empty.absurd(Sigma<&2, &2, Sx.Wasm.Value, v => K.P2({Nil{} == [v] : List<&2, Sx.Wasm.Value>}, Wd.ValTyped(v, b))>, hf)
    case Con{v, Nil{}} hp:
      (hv, _) = hp
      (v, ({==}, hv))
    case Con{v, Con{v2, rest}} hp:
      (_, hf) = hp
      Empty.absurd(Sigma<&2, &2, Sx.Wasm.Value, v0 => K.P2({Con{v, Con{v2, rest}} == [v0] : List<&2, Sx.Wasm.Value>}, Wd.ValTyped(v0, b))>, hf)

def val_typed.i32(v: Sx.Wasm.Value, h: Wd.ValTyped(v, False{})) ->
  Sigma<&2, &2, U32, c => {v == Sx.Wasm.Value.i32{c} : Sx.Wasm.Value}>:
  match v h:
    case Sx.Wasm.Value.i32{c} _: (c, {==})
    case Sx.Wasm.Value.i64{w} hf: Empty.absurd(Sigma<&2, &2, U32, c => {Sx.Wasm.Value.i64{w} == Sx.Wasm.Value.i32{c} : Sx.Wasm.Value}>, hf)
    case Sx.Wasm.Value.f32{w} hf: Empty.absurd(Sigma<&2, &2, U32, c => {Sx.Wasm.Value.f32{w} == Sx.Wasm.Value.i32{c} : Sx.Wasm.Value}>, hf)
    case Sx.Wasm.Value.f64{w} hf: Empty.absurd(Sigma<&2, &2, U32, c => {Sx.Wasm.Value.f64{w} == Sx.Wasm.Value.i32{c} : Sx.Wasm.Value}>, hf)
    case Sx.Wasm.Value.v128{w} hf: Empty.absurd(Sigma<&2, &2, U32, c => {Sx.Wasm.Value.v128{w} == Sx.Wasm.Value.i32{c} : Sx.Wasm.Value}>, hf)
    case Sx.Wasm.Value.null{t} hf: Empty.absurd(Sigma<&2, &2, U32, c => {Sx.Wasm.Value.null{t} == Sx.Wasm.Value.i32{c} : Sx.Wasm.Value}>, hf)
    case Sx.Wasm.Value.func{a} hf: Empty.absurd(Sigma<&2, &2, U32, c => {Sx.Wasm.Value.func{a} == Sx.Wasm.Value.i32{c} : Sx.Wasm.Value}>, hf)
    case Sx.Wasm.Value.extern{a} hf: Empty.absurd(Sigma<&2, &2, U32, c => {Sx.Wasm.Value.extern{a} == Sx.Wasm.Value.i32{c} : Sx.Wasm.Value}>, hf)
    case Sx.Wasm.Value.exn{a} hf: Empty.absurd(Sigma<&2, &2, U32, c => {Sx.Wasm.Value.exn{a} == Sx.Wasm.Value.i32{c} : Sx.Wasm.Value}>, hf)

def stack_typed.con_i32.go(v: Sx.Wasm.Value, rest: List<&2, Sx.Wasm.Value>, +us: List<&2, Bool>,
  pv: Sigma<&2, &2, U32, c => {v == Sx.Wasm.Value.i32{c} : Sx.Wasm.Value}>, hr: Wd.StackTyped(rest, us)) ->
  Sigma<&2, &2, U32, c =>
  Sigma<&2, &2, List<&2, Sx.Wasm.Value>, r =>
    K.P2({Con{v, rest} == Con{Sx.Wasm.Value.i32{c}, r} : List<&2, Sx.Wasm.Value>}, Wd.StackTyped(r, us))>>:
  (c, ev) = pv
  (c, (rest, (Equal.cong(Sx.Wasm.Value, List<&2, Sx.Wasm.Value>, z => Con{z, rest}, v, Sx.Wasm.Value.i32{c}, ev), hr)))

def stack_typed.con_i32(stk: List<&2, Sx.Wasm.Value>, +us: List<&2, Bool>, h: Wd.StackTyped(stk, Con{False{}, us})) ->
  Sigma<&2, &2, U32, c =>
  Sigma<&2, &2, List<&2, Sx.Wasm.Value>, rest =>
    K.P2({stk == Con{Sx.Wasm.Value.i32{c}, rest} : List<&2, Sx.Wasm.Value>}, Wd.StackTyped(rest, us))>>:
  match stk h:
    case Nil{} hf:
      Empty.absurd(Sigma<&2, &2, U32, c => Sigma<&2, &2, List<&2, Sx.Wasm.Value>, rest =>
        K.P2({Nil{} == Con{Sx.Wasm.Value.i32{c}, rest} : List<&2, Sx.Wasm.Value>}, Wd.StackTyped(rest, us))>>, hf)
    case Con{+v, rest} hp:
      (hv, hr) = hp
      stack_typed.con_i32.go(v, rest, us, val_typed.i32(v, hv), hr)

def maybe.get_or(-A: Data, a: A, m: Maybe<&2, A>) -> A:
  match m:
    case Some{x}: x
    case None{}: a

def some.inj(-A: Data, a: A, b: A, e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => maybe.get_or(A, a, m), Some{a}, Some{b}, e)

def out.get_or(a: List<&2, Bool>, o: T.Out) -> List<&2, Bool>:
  match o:
    case T.Out.live{xs}: xs
    case T.Out.dead{}: a

def out_live.inj(a: List<&2, Bool>, b: List<&2, Bool>, e: {T.Out.live{a} == T.Out.live{b} : T.Out}) -> {a == b : List<&2, Bool>}:
  Equal.cong(T.Out, List<&2, Bool>, o => out.get_or(a, o), T.Out.live{a}, T.Out.live{b}, e)

def out_matches.live(+tout: T.Out, +vs: List<&2, Bool>, +want: List<&2, Bool>,
  +elive: {tout == T.Out.live{vs} : T.Out}, hm: OutMatches(tout, want)) -> {vs == want : List<&2, Bool>}:
  %elive : OutMatches(_, want)
  hm

def out_matches.app(o: T.Out, +want: List<&2, Bool>, +us: List<&2, Bool>, hm: OutMatches(o, want)) ->
  OutMatches(Out.app(o, us), K.app(Bool, want, us)):
  match o hm:
    case T.Out.dead{} _: Unit{}
    case T.Out.live{xs} e: Equal.cong(List<&2, Bool>, List<&2, Bool>, z => K.app(Bool, z, us), xs, want, e)

def v_same.eq(a: Bool, b: Bool, h: {V.same(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b h:
    case True{} True{} _: {==}
    case False{} False{} _: {==}
    case True{} False{} hf: K.ff({True{} == False{} : Bool}, hf)
    case False{} True{} hf: K.ff({False{} == True{} : Bool}, hf)

def ends_one.extract(r: Maybe<&2, T.Out>, +w: Bool, h: {T.Ends.one(r, w) == True{} : Bool}) ->
  Sigma<&2, &2, T.Out, o => K.P2({r == Some{o} : Maybe<&2, T.Out>}, OutMatches(o, [w]))>:
  match r h:
    case None{} hf: K.ff(Sigma<&2, &2, T.Out, o => K.P2({None{} == Some{o} : Maybe<&2, T.Out>}, OutMatches(o, [w]))>, hf)
    case Some{T.Out.dead{}} _: (T.Out.dead{}, ({==}, Unit{}))
    case Some{T.Out.live{Nil{}}} hf:
      K.ff(Sigma<&2, &2, T.Out, o => K.P2({Some{T.Out.live{Nil{}}} == Some{o} : Maybe<&2, T.Out>}, OutMatches(o, [w]))>, hf)
    case Some{T.Out.live{Con{+b, Nil{}}}} hs:
      (T.Out.live{[b]}, ({==}, Equal.cong(Bool, List<&2, Bool>, z => [z], b, w, v_same.eq(b, w, hs))))
    case Some{T.Out.live{Con{b, Con{b2, rs}}}} hf:
      K.ff(Sigma<&2, &2, T.Out, o => K.P2({Some{T.Out.live{Con{b, Con{b2, rs}}}} == Some{o} : Maybe<&2, T.Out>}, OutMatches(o, [w]))>, hf)

def ends_none.extract(r: Maybe<&2, T.Out>, h: {T.Ends.none(r) == True{} : Bool}) ->
  Sigma<&2, &2, T.Out, o => K.P2({r == Some{o} : Maybe<&2, T.Out>}, OutMatches(o, Nil{}))>:
  match r h:
    case None{} hf: K.ff(Sigma<&2, &2, T.Out, o => K.P2({None{} == Some{o} : Maybe<&2, T.Out>}, OutMatches(o, Nil{}))>, hf)
    case Some{T.Out.dead{}} _: (T.Out.dead{}, ({==}, Unit{}))
    case Some{T.Out.live{Nil{}}} _: (T.Out.live{Nil{}}, ({==}, {==}))
    case Some{T.Out.live{Con{b, rs}}} hf:
      K.ff(Sigma<&2, &2, T.Out, o => K.P2({Some{T.Out.live{Con{b, rs}}} == Some{o} : Maybe<&2, T.Out>}, OutMatches(o, Nil{}))>, hf)

def sim.step.nil.ret(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +w_labels: List<&2, Ex.Wasm.Label>, +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +tw: Bool,
  +ewf: {wf == Ex.Wasm.Frame{Nil{}, w_labels, 1n, stk, locs} : Ex.Wasm.Frame},
  +ewl: {w_labels == Nil{} : List<&2, Ex.Wasm.Label>},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hc_ep_sw: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.X.epilogue(o), Nil{}), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  +hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  pone: Sigma<&2, &2, Sx.Wasm.Value, v => K.P2({stk == [v] : List<&2, Sx.Wasm.Value>}, Wd.ValTyped(v, tw))>,
  callers: SimCallers<sw, xb, wc, rbp, tw>,
  +senv: SimEnv<sw, e, xb, ws>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>:
  (+v_ret, (+estk, hv_t)) = pone
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +hstk1: Iv.StackRel(rs, xb, rbp, ctx, [v_ret]) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +hc_ep_e = sim.code_span.to_env(sw, e, xb, ws, Xe.Pure.bytes(o => Ob.X.epilogue(o), Nil{}), XE.Regs.rip(rs), senv, hc_ep_sw)
  +hc_ret_e: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.op(Em.Opcode.return{}, ctx, 1, o), Xe.pure.op(Em.Opcode.return{}, ctx, 1)),
               Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) =
    Xs.code_span.pure.fst(o => Ob.Emit.op(Em.Opcode.return{}, ctx, 1, o), Xe.pure.op(Em.Opcode.return{}, ctx, 1), Nil{},
      Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc_ep_e)
  +hcs_e = sim_env.code_same_env(sw, e, xb, ws, senv)
  +hret = Op.step.op.return(e, rs, xb, bits, ctx, 1, rsp, rbp, v_ret, Nil{}, {==}, hfs, hr8, hp_reg, hstk1, hcs_e, hc_ret_e)
  +ew_done: {Ex.Wasm.step(SimWorld.fx(sw), wf, ws) == Ex.Wasm.Step.done{[v_ret], ws} : Ex.Wasm.Step} =
    (%Equal.sym(Ex.Wasm.Frame, wf, Ex.Wasm.Frame{Nil{}, w_labels, 1n, stk, locs}, ewf) : {Ex.Wasm.step(SimWorld.fx(sw), _, ws) == Ex.Wasm.Step.done{[v_ret], ws} : Ex.Wasm.Step};
     %Equal.sym(List<&2, Ex.Wasm.Label>, w_labels, Nil{}, ewl) : {Ex.Wasm.step.end(_, 1n, stk, locs, ws) == Ex.Wasm.Step.done{[v_ret], ws} : Ex.Wasm.Step};
     %Equal.sym(List<&2, Sx.Wasm.Value>, stk, [v_ret], estk) : {Ex.Wasm.Step.done{Ex.Wasm.results(_, 1n), ws} == Ex.Wasm.Step.done{[v_ret], ws} : Ex.Wasm.Step}; {==})
  sim.return(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc, rbp, tw, v_ret, hv_t, hret, ew_done, edepth, hdepth_le, hn_cs, senv, callers)

def sim.step.nil.if_then_finish(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +w_labels: List<&2, Ex.Wasm.Label>, +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +tw: Bool, +bs_b: Bs(), +rest: List<&2, Em.Instr>, +outer_tail: Bs(),
  +w_outer: List<&2, Ex.Wasm.Label>, +h_stk: Nat,
  +d_after: U32, +p_after: U32, +ps_after: U32, +vs0: List<&2, Bool>, +tout_outer: T.Out, +mask_outer: Wd.InitMask,
  +ewf: {wf == Ex.Wasm.Frame{Nil{}, w_labels, 1n, stk, locs} : Ex.Wasm.Frame},
  +ewl: {w_labels == Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), h_stk, Nil{}}, w_outer} : List<&2, Ex.Wasm.Label>},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
  +hhi_fl: {U32.is_ge(St.Hi(rbp), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  hlm2: Wd.LocalsMatch(xb, rbp, locs, mask_outer, 0),
  hfl: Op.LocalsFit(0, locs, m),
  hloc_t: Xs.AllTyped(locs, tw),
  +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_o: {U32.is_le(Wd.InitMask.n(mask_outer), m) == True{} : Bool},
  hst2: Wd.StackTyped(stk, Con{True{}, vs0}),
  +ed_len2: {U32.to_nat(d_after) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d_after, p_after) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d_after, p_after, ps_after})), peak0) == True{} : Bool},
  +htyp_r: {T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw, Con{True{}, vs0}) == Some{tout_outer} : Maybe<&2, T.Out>},
  +hseen_r: {T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef_r: {Wd.DefInit(rest, mask_outer) == True{} : Bool},
  +hca_r: {Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc_after: Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d_after, SimWorld.n(sw), outer_tail),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw),
    Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Out.jmp(List.length(&2, Word(8n), bs_b), o), Xe.pure.jmp(List.length(&2, Word(8n), bs_b)))))),
      XW.U64.from_nat(List.length(&2, Word(8n), bs_b)))),
  +hb_top: {XW.U64.le_u(Iv.SlotAddr(rbp, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  outer: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw, w_outer, outer_tail, tout_outer, mask_outer>,
  callers: SimCallers<sw, xb, wc, rbp, tw>,
  senv: SimEnv<sw, e, xb, ws>,
  qjmp: Ct.BranchOk(e, rs, xb, bits, rsp, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)},
    Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Out.jmp(List.length(&2, Word(8n), bs_b), o), Xe.pure.jmp(List.length(&2, Word(8n), bs_b)))))),
      XW.U64.from_nat(List.length(&2, Word(8n), bs_b))), stk)) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>:
  (+k1, (+rs2, (_, (+hk_le5, (hs1, (erip2, (hp2, hstk2))))))) = qjmp
  +wf1: Ex.Wasm.Frame = Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), w_outer, 1n, stk, locs}
  +cs_l = List.replicate(Nat, n_cs, 16n)
  +ew_end: {Ex.Wasm.step(SimWorld.fx(sw), wf, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step} =
    (%Equal.sym(Ex.Wasm.Frame, wf, Ex.Wasm.Frame{Nil{}, w_labels, 1n, stk, locs}, ewf) : {Ex.Wasm.step(SimWorld.fx(sw), _, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step};
     %Equal.sym(List<&2, Ex.Wasm.Label>, w_labels, Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), h_stk, Nil{}}, w_outer}, ewl) :
       {Ex.Wasm.step.end(_, 1n, stk, locs, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step}; {==})
  +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf, wc}, ws, cs_l) ==
             Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{wf1, wc}, ws, cs_l) : Wm.Wasm.Call} =
    Equal.cong(Ex.Wasm.Step, Wm.Wasm.Call,
      st => Wm.Wasm.call.stepped(st, wc, cs_l, 1n+n_vm, fs => st0 => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st0, c)),
      Ex.Wasm.step(SimWorld.fx(sw), wf, ws), Ex.Wasm.Step.next{wf1, ws}, ew_end)
  +etl: {TotalLabels(wf, wc) == 1n+TotalLabels(wf1, wc) : Nat} =
    (%Equal.sym(Ex.Wasm.Frame, wf, Ex.Wasm.Frame{Nil{}, w_labels, 1n, stk, locs}, ewf) : {TotalLabels(_, wc) == 1n+TotalLabels(wf1, wc) : Nat};
     %Equal.sym(List<&2, Ex.Wasm.Label>, w_labels, Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), h_stk, Nil{}}, w_outer}, ewl) :
       {Nat.add(List.length(&2, Ex.Wasm.Label, _), Callers.label_count(wc)) == 1n+TotalLabels(wf1, wc) : Nat}; {==})
  +hcred: {Nat.is_le(1n+TotalLabels(wf1, wc), Nat.add(k1, TotalLabels(wf, wc))) == True{} : Bool} =
    (%Equal.sym(Nat, TotalLabels(wf, wc), 1n+TotalLabels(wf1, wc), etl) : {Nat.is_le(1n+TotalLabels(wf1, wc), Nat.add(k1, _)) == True{} : Bool};
     %Equal.sym(Nat, Nat.add(k1, 1n+TotalLabels(wf1, wc)), Nat.add(1n+TotalLabels(wf1, wc), k1), K.add.comm(k1, 1n+TotalLabels(wf1, wc))) :
       {Nat.is_le(1n+TotalLabels(wf1, wc), _) == True{} : Bool}; K.le.add(1n+TotalLabels(wf1, wc), k1))
  +hc2: Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d_after, SimWorld.n(sw), outer_tail),
          SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs2)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs2),
       Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Out.jmp(List.length(&2, Word(8n), bs_b), o), Xe.pure.jmp(List.length(&2, Word(8n), bs_b)))))),
         XW.U64.from_nat(List.length(&2, Word(8n), bs_b))), erip2) :
       Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d_after, SimWorld.n(sw), outer_tail), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), _); hc_after)
  +hn_cs1: {Nat.is_le(f_rem, n_cs) == True{} : Bool} = K.le.trans(f_rem, 1n+f_rem, n_cs, K.le.succ(f_rem, f_rem, K.le.refl(f_rem)), hn_cs)
  +frame1: SimFrame<sw, e, rs2, xb, ws, wf1, wc> =
    SimFrame.normal{rsp, rbp, m, peak0, rest, outer_tail, w_outer, d_after, p_after, ps_after, stk, locs, mask_outer, Con{True{}, vs0}, tw, tout_outer,
      {==}, hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hp2,
      hlm2, hfl, hloc_t, hloc_len, hmn_o, hstk2, hst2, ed_len2, hd_le, hp_le, htyp_r, hseen_r, hdef_r, hca_r, hc2, hb_top, outer, callers}
  SimStep.next{k1, n_cs, e, rs2, xb, bits, ws, wf1, wc, hn_cs1, ew_step, hs1,
    nat.le.k_step(SimWorld.w(sw), k1, K.le.trans(k1, 5n, 64n, hk_le5, {==})), hcred, senv, frame1}

def sim.step.nil(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +tail_bs: Bs(), +w_labels: List<&2, Ex.Wasm.Label>,
  +d: U32, +p: U32, +ps: U32, +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +vs: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +ewf: {wf == Ex.Wasm.Frame{Nil{}, w_labels, 1n, stk, locs} : Ex.Wasm.Frame},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
  +hhi_fl: {U32.is_ge(St.Hi(rbp), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  hfl: Op.LocalsFit(0, locs, m),
  hloc_t: Xs.AllTyped(locs, tw),
  +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  hst: Wd.StackTyped(stk, vs),
  +htyp: {T.As.typed(Nil{}, SimWorld.cn(sw), tw, vs) == Some{tout} : Maybe<&2, T.Out>},
  +hc: Mc.CodeSpan(tail_bs, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  +hb_top: {XW.U64.le_u(Iv.SlotAddr(rbp, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  labels: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw, w_labels, tail_bs, tout, mask>,
  callers: SimCallers<sw, xb, wc, rbp, tw>,
  +senv: SimEnv<sw, e, xb, ws>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>:
  match labels:
    case SimLabels.nil{ewl, etb, hret_m}:
      +elive: {tout == T.Out.live{vs} : T.Out} = Equal.sym(T.Out, T.Out.live{vs}, tout, some.inj(T.Out, T.Out.live{vs}, tout, htyp))
      +evs: {vs == [tw] : List<&2, Bool>} = out_matches.live(tout, vs, [tw], elive, hret_m)
      +hst1: Wd.StackTyped(stk, [tw]) = (%evs : Wd.StackTyped(stk, _); hst)
      +hc_ep_sw: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.X.epilogue(o), Nil{}), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)) =
        (%etb : Mc.CodeSpan(_, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)); hc)
      sim.step.nil.ret(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc, rsp, rbp, m, peak0,
        w_labels, stk, locs, tw, ewf, ewl, hfs, hr8, hdepth_le, edepth, hp_reg, hstk, hc_ep_sw, hn_cs,
        stack_typed.one(stk, tw, hst1), callers, senv)

    case SimLabels.if_then{+bs_b, +rest, +outer_tail, +w_outer, +h_stk, +d_after, +p_after, +ps_after, +vs0, +tout_outer, +mask_outer,
        ewl, etb, hml, hmatch, ed_after, hd_le, hp_le, htyp_r, hseen_r, hdef_r, hca_r, hmn_o, outer}:
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +elive: {tout == T.Out.live{vs} : T.Out} = Equal.sym(T.Out, T.Out.live{vs}, tout, some.inj(T.Out, T.Out.live{vs}, tout, htyp))
      +evs: {vs == Con{True{}, vs0} : List<&2, Bool>} = out_matches.live(tout, vs, Con{True{}, vs0}, elive, hmatch)
      +hst2: Wd.StackTyped(stk, Con{True{}, vs0}) = (%evs : Wd.StackTyped(stk, _); hst)
      +ed_len2: {U32.to_nat(d_after) == List.length(&2, Sx.Wasm.Value, stk) : Nat} =
        Equal.trans(Nat, U32.to_nat(d_after), 1n+List.length(&2, Bool, vs0), List.length(&2, Sx.Wasm.Value, stk), ed_after,
          Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, stk), 1n+List.length(&2, Bool, vs0), Wd.stack_typed.len(stk, Con{True{}, vs0}, hst2)))
      +hlm2: Wd.LocalsMatch(xb, rbp, locs, mask_outer, 0) = Wd.locals_match.weaken(xb, rbp, locs, mask_outer, mask, 0, hml, hlm)
      +sb = List.length(&2, Word(8n), bs_b)
      +bs_rest = Xe.Code.bytes(rest, ctx, d_after, SimWorld.n(sw), outer_tail)
      +hc_tb: Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Out.jmp(sb, o), K.app(Word(8n), bs_b, bs_rest)),
                SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)) =
        (%etb : Mc.CodeSpan(_, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)); hc)
      +bs_jmp = Xe.pure.bs(o => Ob.Out.jmp(sb, o), Xe.pure.jmp(sb))
      +hc_jmp_sw = Xs.code_span.pure.fst(o => Ob.Out.jmp(sb, o), Xe.pure.jmp(sb), K.app(Word(8n), bs_b, bs_rest),
                     SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs), hc_tb)
      +hc_br_sw = Xs.code_span.pure.snd(o => Ob.Out.jmp(sb, o), Xe.pure.jmp(sb), K.app(Word(8n), bs_b, bs_rest),
                    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs), hc_tb)
      +hc_after = Mc.code_span.r(bs_b, bs_rest, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw),
                    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_jmp))), hc_br_sw)
      +hc_jmp_e = sim.code_span.to_env(sw, e, xb, ws, bs_jmp, XE.Regs.rip(rs), senv, hc_jmp_sw)
      +hcs_e = sim_env.code_same_env(sw, e, xb, ws, senv)
      +qjmp = Ct.step.out_jmp(e, rs, xb, bits, rsp, rbp, ctx, sb, stk, hp_reg, hstk, hcs_e, hc_jmp_e)
      sim.step.nil.if_then_finish(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc, rsp, rbp, m, peak0,
        w_labels, stk, locs, mask, tw, bs_b, rest, outer_tail, w_outer, h_stk, d_after, p_after, ps_after, vs0, tout_outer, mask_outer,
        ewf, ewl, hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hlm2, hfl, hloc_t, hloc_len, hmn_o,
        hst2, ed_len2, hd_le, hp_le, htyp_r, hseen_r, hdef_r, hca_r, hc_after, hb_top, hn_cs, outer, callers, senv, qjmp)

    case SimLabels.if_else{+rest, +outer_tail, +w_outer, +h_stk, +d_after, +p_after, +ps_after, +vs0, +tout_outer, +mask_outer,
        +ewl, etb, hml, hmatch, ed_after, hd_le, hp_le, htyp_r, hseen_r, hdef_r, hca_r, hmn_o, outer}:
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +elive: {tout == T.Out.live{vs} : T.Out} = Equal.sym(T.Out, T.Out.live{vs}, tout, some.inj(T.Out, T.Out.live{vs}, tout, htyp))
      +evs: {vs == Con{True{}, vs0} : List<&2, Bool>} = out_matches.live(tout, vs, Con{True{}, vs0}, elive, hmatch)
      +hst2: Wd.StackTyped(stk, Con{True{}, vs0}) = (%evs : Wd.StackTyped(stk, _); hst)
      +ed_len2: {U32.to_nat(d_after) == List.length(&2, Sx.Wasm.Value, stk) : Nat} =
        Equal.trans(Nat, U32.to_nat(d_after), 1n+List.length(&2, Bool, vs0), List.length(&2, Sx.Wasm.Value, stk), ed_after,
          Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, stk), 1n+List.length(&2, Bool, vs0), Wd.stack_typed.len(stk, Con{True{}, vs0}, hst2)))
      +hlm2: Wd.LocalsMatch(xb, rbp, locs, mask_outer, 0) = Wd.locals_match.weaken(xb, rbp, locs, mask_outer, mask, 0, hml, hlm)
      +hc2: Mc.CodeSpan(Xe.Code.bytes(rest, ctx, d_after, SimWorld.n(sw), outer_tail),
              SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)) =
        (%etb : Mc.CodeSpan(_, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)); hc)
      +wf1: Ex.Wasm.Frame = Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), w_outer, 1n, stk, locs}
      +cs_l = List.replicate(Nat, n_cs, 16n)
      +ew_end: {Ex.Wasm.step(SimWorld.fx(sw), wf, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step} =
        (%Equal.sym(Ex.Wasm.Frame, wf, Ex.Wasm.Frame{Nil{}, w_labels, 1n, stk, locs}, ewf) : {Ex.Wasm.step(SimWorld.fx(sw), _, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step};
         %Equal.sym(List<&2, Ex.Wasm.Label>, w_labels, Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), h_stk, Nil{}}, w_outer}, ewl) :
           {Ex.Wasm.step.end(_, 1n, stk, locs, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step}; {==})
      +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf, wc}, ws, cs_l) ==
                 Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{wf1, wc}, ws, cs_l) : Wm.Wasm.Call} =
        Equal.cong(Ex.Wasm.Step, Wm.Wasm.Call,
          st => Wm.Wasm.call.stepped(st, wc, cs_l, 1n+n_vm, fs => st0 => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st0, c)),
          Ex.Wasm.step(SimWorld.fx(sw), wf, ws), Ex.Wasm.Step.next{wf1, ws}, ew_end)
      +etl: {TotalLabels(wf, wc) == 1n+TotalLabels(wf1, wc) : Nat} =
        (%Equal.sym(Ex.Wasm.Frame, wf, Ex.Wasm.Frame{Nil{}, w_labels, 1n, stk, locs}, ewf) : {TotalLabels(_, wc) == 1n+TotalLabels(wf1, wc) : Nat};
         %Equal.sym(List<&2, Ex.Wasm.Label>, w_labels, Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), h_stk, Nil{}}, w_outer}, ewl) :
           {Nat.add(List.length(&2, Ex.Wasm.Label, _), Callers.label_count(wc)) == 1n+TotalLabels(wf1, wc) : Nat}; {==})
      +hcred: {Nat.is_le(1n+TotalLabels(wf1, wc), Nat.add(0n, TotalLabels(wf, wc))) == True{} : Bool} =
        (%Equal.sym(Nat, TotalLabels(wf, wc), 1n+TotalLabels(wf1, wc), etl) : {Nat.is_le(1n+TotalLabels(wf1, wc), _) == True{} : Bool}; K.le.refl(1n+TotalLabels(wf1, wc)))
      +hn_cs1: {Nat.is_le(f_rem, n_cs) == True{} : Bool} = K.le.trans(f_rem, 1n+f_rem, n_cs, K.le.succ(f_rem, f_rem, K.le.refl(f_rem)), hn_cs)
      +frame1: SimFrame<sw, e, rs, xb, ws, wf1, wc> =
        SimFrame.normal{rsp, rbp, m, peak0, rest, outer_tail, w_outer, d_after, p_after, ps_after, stk, locs, mask_outer, Con{True{}, vs0}, tw, tout_outer,
          {==}, hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hp_reg,
          hlm2, hfl, hloc_t, hloc_len, hmn_o, hstk, hst2, ed_len2, hd_le, hp_le, htyp_r, hseen_r, hdef_r, hca_r, hc2, hb_top, outer, callers}
      SimStep.next{0n, n_cs, e, rs, xb, bits, ws, wf1, wc, hn_cs1, ew_step, {==},
        nat.le.zero(K_step(SimWorld.w(sw))), hcred, senv, frame1}

    case SimLabels.when{+rest, +outer_tail, +w_outer, +h_stk, +d_after, +p_after, +ps_after, +vs0, +tout_outer, +mask_outer,
        +ewl, etb, hml, hmatch, ed_after, hd_le, hp_le, htyp_r, hseen_r, hdef_r, hca_r, hmn_o, outer}:
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +elive: {tout == T.Out.live{vs} : T.Out} = Equal.sym(T.Out, T.Out.live{vs}, tout, some.inj(T.Out, T.Out.live{vs}, tout, htyp))
      +evs: {vs == vs0 : List<&2, Bool>} = out_matches.live(tout, vs, vs0, elive, hmatch)
      +hst2: Wd.StackTyped(stk, vs0) = (%evs : Wd.StackTyped(stk, _); hst)
      +ed_len2: {U32.to_nat(d_after) == List.length(&2, Sx.Wasm.Value, stk) : Nat} =
        Equal.trans(Nat, U32.to_nat(d_after), List.length(&2, Bool, vs0), List.length(&2, Sx.Wasm.Value, stk), ed_after,
          Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, stk), List.length(&2, Bool, vs0), Wd.stack_typed.len(stk, vs0, hst2)))
      +hlm2: Wd.LocalsMatch(xb, rbp, locs, mask_outer, 0) = Wd.locals_match.weaken(xb, rbp, locs, mask_outer, mask, 0, hml, hlm)
      +hc2: Mc.CodeSpan(Xe.Code.bytes(rest, ctx, d_after, SimWorld.n(sw), outer_tail),
              SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)) =
        (%etb : Mc.CodeSpan(_, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)); hc)
      +wf1: Ex.Wasm.Frame = Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), w_outer, 1n, stk, locs}
      +cs_l = List.replicate(Nat, n_cs, 16n)
      +ew_end: {Ex.Wasm.step(SimWorld.fx(sw), wf, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step} =
        (%Equal.sym(Ex.Wasm.Frame, wf, Ex.Wasm.Frame{Nil{}, w_labels, 1n, stk, locs}, ewf) : {Ex.Wasm.step(SimWorld.fx(sw), _, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step};
         %Equal.sym(List<&2, Ex.Wasm.Label>, w_labels, Con{Ex.Wasm.Label{0n, None{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), h_stk, Nil{}}, w_outer}, ewl) :
           {Ex.Wasm.step.end(_, 1n, stk, locs, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step}; {==})
      +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf, wc}, ws, cs_l) ==
                 Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{wf1, wc}, ws, cs_l) : Wm.Wasm.Call} =
        Equal.cong(Ex.Wasm.Step, Wm.Wasm.Call,
          st => Wm.Wasm.call.stepped(st, wc, cs_l, 1n+n_vm, fs => st0 => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st0, c)),
          Ex.Wasm.step(SimWorld.fx(sw), wf, ws), Ex.Wasm.Step.next{wf1, ws}, ew_end)
      +etl: {TotalLabels(wf, wc) == 1n+TotalLabels(wf1, wc) : Nat} =
        (%Equal.sym(Ex.Wasm.Frame, wf, Ex.Wasm.Frame{Nil{}, w_labels, 1n, stk, locs}, ewf) : {TotalLabels(_, wc) == 1n+TotalLabels(wf1, wc) : Nat};
         %Equal.sym(List<&2, Ex.Wasm.Label>, w_labels, Con{Ex.Wasm.Label{0n, None{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), h_stk, Nil{}}, w_outer}, ewl) :
           {Nat.add(List.length(&2, Ex.Wasm.Label, _), Callers.label_count(wc)) == 1n+TotalLabels(wf1, wc) : Nat}; {==})
      +hcred: {Nat.is_le(1n+TotalLabels(wf1, wc), Nat.add(0n, TotalLabels(wf, wc))) == True{} : Bool} =
        (%Equal.sym(Nat, TotalLabels(wf, wc), 1n+TotalLabels(wf1, wc), etl) : {Nat.is_le(1n+TotalLabels(wf1, wc), _) == True{} : Bool}; K.le.refl(1n+TotalLabels(wf1, wc)))
      +hn_cs1: {Nat.is_le(f_rem, n_cs) == True{} : Bool} = K.le.trans(f_rem, 1n+f_rem, n_cs, K.le.succ(f_rem, f_rem, K.le.refl(f_rem)), hn_cs)
      +frame1: SimFrame<sw, e, rs, xb, ws, wf1, wc> =
        SimFrame.normal{rsp, rbp, m, peak0, rest, outer_tail, w_outer, d_after, p_after, ps_after, stk, locs, mask_outer, vs0, tw, tout_outer,
          {==}, hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hp_reg,
          hlm2, hfl, hloc_t, hloc_len, hmn_o, hstk, hst2, ed_len2, hd_le, hp_le, htyp_r, hseen_r, hdef_r, hca_r, hc2, hb_top, outer, callers}
      SimStep.next{0n, n_cs, e, rs, xb, bits, ws, wf1, wc, hn_cs1, ew_step, {==},
        nat.le.zero(K_step(SimWorld.w(sw))), hcred, senv, frame1}

def nat.ge2_add(+a: Nat, +b: Nat, ha: {Nat.is_ge(a, 1n) == True{} : Bool}, hb: {Nat.is_ge(b, 1n) == True{} : Bool}) ->
  {Nat.is_le(2n, Nat.add(a, b)) == True{} : Bool}:
  Ca.nat.le.add_both(1n, a, 1n, b, nat.ge.to_le(a, 1n, ha), nat.ge.to_le(b, 1n, hb))

def u32.max.ge_l(a: U32, b: U32) -> {U32.is_le(a, U32.max(a, b)) == True{} : Bool}:
  Wd.u32.max.ge_l(a, b)

def u32.max.ge_r(a: U32, b: U32) -> {U32.is_le(b, U32.max(a, b)) == True{} : Bool}:
  Wd.u32.max.ge_r(a, b)

def sim.step.if.finish(zf: Bool, +sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +a: List<&2, Em.Instr>, +b: List<&2, Em.Instr>, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_labels: List<&2, Ex.Wasm.Label>, +d: U32, +p: U32, +ps: U32,
  +c: U32, +stk_r: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out, +ta: T.Out, +tb_out: T.Out,
  +ezf: {U32.is_zero(c) == zf : Bool},
  +ewf: {wf == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.if{a, b}, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, Con{Sx.Wasm.Value.i32{c}, stk_r}, locs} : Ex.Wasm.Frame},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
  +hhi_fl: {U32.is_ge(St.Hi(rbp), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  hfl: Op.LocalsFit(0, locs, m),
  hloc_t: Xs.AllTyped(locs, tw),
  +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hst_r: Wd.StackTyped(stk_r, us),
  +hd_len: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, stk_r) : Nat},
  +ed0_len: {U32.to_nat(U32.sub(d, 1)) == List.length(&2, Sx.Wasm.Value, stk_r) : Nat},
  +hd0_le_p: {U32.is_le(U32.sub(d, 1), p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.if{a, b}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +hta_w: {T.As.typed(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), tw, us) == Some{Out.app(ta, us)} : Maybe<&2, T.Out>},
  +htb_w: {T.As.typed(Lo.Low.code(b, SimWorld.n(sw)), SimWorld.cn(sw), tw, us) == Some{Out.app(tb_out, us)} : Maybe<&2, T.Out>},
  +hma: OutMatches(Out.app(ta, us), Con{True{}, us}),
  +hmb: OutMatches(Out.app(tb_out, us), Con{True{}, us}),
  +htyp_r: {T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw, Con{True{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen_a: {T.As.seen(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hseen_b: {T.As.seen(Lo.Low.code(b, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hseen_r: {T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef_a: {Wd.DefInit(a, mask) == True{} : Bool},
  +hdef_b: {Wd.DefInit(b, mask) == True{} : Bool},
  +hdef_r: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca_a: {Wd.CallArityOk(a, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hca_b: {Wd.CallArityOk(b, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hca_r: {Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +k1: Nat, +rs1: XE.Regs,
  +hk1_ge1: {Nat.is_ge(k1, 1n) == True{} : Bool},
  +hk1_le3: {Nat.is_le(k1, 3n) == True{} : Bool},
  hs1: XSt.Steps(k1, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits)),
  +rip_a: Word(64n),
  +erip_a: {Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Out.je(Nat.add(List.length(&2, Word(8n), Xe.Code.bytes(a, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})), Ob.Jmp.len(List.length(&2, Word(8n), Xe.Code.bytes(b, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})))), o), Xe.pure.je(Nat.add(List.length(&2, Word(8n), Xe.Code.bytes(a, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})), Ob.Jmp.len(List.length(&2, Word(8n), Xe.Code.bytes(b, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{}))))))))) == rip_a : Word(64n)},
  +hc_a_full: Mc.CodeSpan(Xe.Code.bytes(a, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw),
    Xe.Pure.bytes(o => Ob.Out.jmp(List.length(&2, Word(8n), Xe.Code.bytes(b, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})), o),
      Xe.Code.bytes(b, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs)))),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), rip_a),
  +hb_top: {XW.U64.le_u(Iv.SlotAddr(rbp, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  labels: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw, w_labels, tail_bs, tout, mask>,
  callers: SimCallers<sw, xb, wc, rbp, tw>,
  senv: SimEnv<sw, e, xb, ws>,
  qje: Ct.BranchOk(e, rs1, xb, bits, rsp, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)},
    Bool.pick(Word(64n), zf,
      Word.add(64n, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Out.je(Nat.add(List.length(&2, Word(8n), Xe.Code.bytes(a, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})), Ob.Jmp.len(List.length(&2, Word(8n), Xe.Code.bytes(b, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})))), o), Xe.pure.je(Nat.add(List.length(&2, Word(8n), Xe.Code.bytes(a, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})), Ob.Jmp.len(List.length(&2, Word(8n), Xe.Code.bytes(b, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{}))))))))),
        XW.U64.from_nat(Nat.add(List.length(&2, Word(8n), Xe.Code.bytes(a, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})), Ob.Jmp.len(List.length(&2, Word(8n), Xe.Code.bytes(b, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})))))),
      Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Out.je(Nat.add(List.length(&2, Word(8n), Xe.Code.bytes(a, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})), Ob.Jmp.len(List.length(&2, Word(8n), Xe.Code.bytes(b, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})))), o), Xe.pure.je(Nat.add(List.length(&2, Word(8n), Xe.Code.bytes(a, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})), Ob.Jmp.len(List.length(&2, Word(8n), Xe.Code.bytes(b, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})))))))))), stk_r)) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>:
  match zf ezf qje:
    case False{} ezf_f q0:
      (+k2, (+rs2, (+hk2_ge1, (+hk2_le5, (hs2, (erip2, (hp2, hstk2))))))) = q0
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +d0 = U32.sub(d, 1)
      +s1 = Ob.Code.depth(a, Ob.Depth{d0, p, ps})
      +s2 = Ob.Code.depth(b, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})
      +p_after = U32.max(d, Ob.Depth.peak(s2))
      +ps_after = Ob.Depth.ps(s2)
      +hp_s2_le: {U32.is_le(Ob.Depth.peak(s2), peak0) == True{} : Bool} =
        Op.u32.le.trans(Ob.Depth.peak(s2), p_after, peak0, u32.max.ge_r(d, Ob.Depth.peak(s2)),
          Op.u32.le.trans(p_after, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p_after, ps_after})), peak0,
            Wd.depth.peak.mono(rest, Ob.Depth{d, p_after, ps_after}), hp_le))
      +hp_a_le: {U32.is_le(Ob.Depth.peak(s1), peak0) == True{} : Bool} =
        Op.u32.le.trans(Ob.Depth.peak(s1), Ob.Depth.peak(s2), peak0, Wd.depth.peak.mono(b, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}), hp_s2_le)
      +bs_b = Xe.Code.bytes(b, ctx, d0, SimWorld.n(sw), Nil{})
      +sb = List.length(&2, Word(8n), bs_b)
      +bs_rest = Xe.Code.bytes(rest, ctx, d, SimWorld.n(sw), tail_bs)
      +tail_a = Xe.Pure.bytes(o => Ob.Out.jmp(sb, o), Xe.Code.bytes(b, ctx, d0, SimWorld.n(sw), bs_rest))
      +etb_a: {tail_a == Xe.Pure.bytes(o => Ob.Out.jmp(sb, o), K.app(Word(8n), bs_b, bs_rest)) : Bs()} =
        Equal.cong(Bs(), Bs(), z => Xe.Pure.bytes(o => Ob.Out.jmp(sb, o), z),
          Xe.Code.bytes(b, ctx, d0, SimWorld.n(sw), bs_rest), K.app(Word(8n), bs_b, bs_rest), Xe.code.bytes.app(b, ctx, d0, SimWorld.n(sw), bs_rest))
      +sa = List.length(&2, Word(8n), Xe.Code.bytes(a, ctx, d0, SimWorld.n(sw), Nil{}))
      +bs_je = Xe.pure.bs(o => Ob.Out.je(Nat.add(sa, Ob.Jmp.len(sb)), o), Xe.pure.je(Nat.add(sa, Ob.Jmp.len(sb))))
      +erip2_a: {XE.Regs.rip(rs2) == rip_a : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), bs_je))), rip_a, erip2, erip_a)
      +hc2: Mc.CodeSpan(Xe.Code.bytes(a, ctx, d0, SimWorld.n(sw), tail_a), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs2)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip_a, erip2_a) : Mc.CodeSpan(Xe.Code.bytes(a, ctx, d0, SimWorld.n(sw), tail_a), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), _); hc_a_full)
      +ed_after: {U32.to_nat(d) == 1n+List.length(&2, Bool, us) : Nat} =
        Equal.trans(Nat, U32.to_nat(d), 1n+List.length(&2, Sx.Wasm.Value, stk_r), 1n+List.length(&2, Bool, us), hd_len,
          Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Sx.Wasm.Value, stk_r), List.length(&2, Bool, us), Wd.stack_typed.len(stk_r, us, hst_r)))
      +wl1: List<&2, Ex.Wasm.Label> = Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, stk_r), 0n), Nil{}}, w_labels}
      +wf1: Ex.Wasm.Frame = Ex.Wasm.Frame{C.As.code(Lo.Low.code(a, SimWorld.n(sw)), Nil{}), wl1, 1n, stk_r, locs}
      +cs_l = List.replicate(Nat, n_cs, 16n)
      +ew_if: {Ex.Wasm.step(SimWorld.fx(sw), wf, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step} =
        (%Equal.sym(Ex.Wasm.Frame, wf, Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.if{a, b}, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, Con{Sx.Wasm.Value.i32{c}, stk_r}, locs}, ewf) :
          {Ex.Wasm.step(SimWorld.fx(sw), _, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step};
         %Equal.sym(Bool, U32.is_zero(c), False{}, ezf_f) :
           {Ex.Wasm.step.block(Some{Sx.Wasm.Functype{Nil{}, [C.i64()]}}, None{}, Nil{},
              Bool.pick(List<&2, Sx.Wasm.Instr>, _, C.As.code(Lo.Low.code(b, SimWorld.n(sw)), Nil{}), C.As.code(Lo.Low.code(a, SimWorld.n(sw)), Nil{})),
              C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), w_labels, 1n, stk_r, locs, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step}; {==})
      +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf, wc}, ws, cs_l) ==
                 Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{wf1, wc}, ws, cs_l) : Wm.Wasm.Call} =
        Equal.cong(Ex.Wasm.Step, Wm.Wasm.Call,
          st => Wm.Wasm.call.stepped(st, wc, cs_l, 1n+n_vm, fs => st0 => c0 => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st0, c0)),
          Ex.Wasm.step(SimWorld.fx(sw), wf, ws), Ex.Wasm.Step.next{wf1, ws}, ew_if)
      +ktot = Nat.add(k1, k2)
      +hktot_ge2 = nat.ge2_add(k1, k2, hk1_ge1, hk2_ge1)
      +hktot_hi = nat.le.k_step(SimWorld.w(sw), ktot, K.le.trans(ktot, 8n, 64n, Ca.nat.le.add_both(k1, 3n, k2, 5n, hk1_le3, hk2_le5), {==}))
      +etl: {TotalLabels(wf1, wc) == 1n+TotalLabels(wf, wc) : Nat} =
        (%Equal.sym(Ex.Wasm.Frame, wf, Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.if{a, b}, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, Con{Sx.Wasm.Value.i32{c}, stk_r}, locs}, ewf) :
          {TotalLabels(wf1, wc) == 1n+TotalLabels(_, wc) : Nat}; {==})
      +hcred: {Nat.is_le(1n+TotalLabels(wf1, wc), Nat.add(ktot, TotalLabels(wf, wc))) == True{} : Bool} =
        (%Equal.sym(Nat, TotalLabels(wf1, wc), 1n+TotalLabels(wf, wc), etl) : {Nat.is_le(1n+_, Nat.add(ktot, TotalLabels(wf, wc))) == True{} : Bool};
         Ca.nat.le.add_both(2n, ktot, TotalLabels(wf, wc), TotalLabels(wf, wc), hktot_ge2, K.le.refl(TotalLabels(wf, wc))))
      +labels1: SimLabels<ctx, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw, wl1, tail_a, Out.app(ta, us), mask> =
        SimLabels.if_then{bs_b, rest, tail_bs, w_labels, Nat.sub(List.length(&2, Sx.Wasm.Value, stk_r), 0n), d, p_after, ps_after, us, tout, mask,
          {==}, etb_a, Wd.mask_le.refl(mask), hma, ed_after, u32.max.ge_l(d, Ob.Depth.peak(s2)), hp_le, htyp_r, hseen_r, hdef_r, hca_r, hmn_le, labels}
      +hn_cs1: {Nat.is_le(f_rem, n_cs) == True{} : Bool} = K.le.trans(f_rem, 1n+f_rem, n_cs, K.le.succ(f_rem, f_rem, K.le.refl(f_rem)), hn_cs)
      +hs_tot = XSt.steps.trans(k1, k2, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, xb, bits), hs1, hs2)
      +frame1: SimFrame<sw, e, rs2, xb, ws, wf1, wc> =
        SimFrame.normal{rsp, rbp, m, peak0, a, tail_a, wl1, d0, p, ps, stk_r, locs, mask, us, tw, Out.app(ta, us),
          {==}, hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hp2,
          hlm, hfl, hloc_t, hloc_len, hmn_le, hstk2, hst_r, ed0_len, hd0_le_p, hp_a_le, hta_w, hseen_a, hdef_a, hca_a, hc2, hb_top, labels1, callers}
      SimStep.next{ktot, n_cs, e, rs2, xb, bits, ws, wf1, wc, hn_cs1, ew_step, hs_tot, hktot_hi, hcred, senv, frame1}

    case True{} ezf_t q0:
      (+k2, (+rs2, (+hk2_ge1, (+hk2_le5, (hs2, (erip2, (hp2, hstk2))))))) = q0
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +d0 = U32.sub(d, 1)
      +s1 = Ob.Code.depth(a, Ob.Depth{d0, p, ps})
      +s2 = Ob.Code.depth(b, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})
      +p_after = U32.max(d, Ob.Depth.peak(s2))
      +ps_after = Ob.Depth.ps(s2)
      +hp_s2_le: {U32.is_le(Ob.Depth.peak(s2), peak0) == True{} : Bool} =
        Op.u32.le.trans(Ob.Depth.peak(s2), p_after, peak0, u32.max.ge_r(d, Ob.Depth.peak(s2)),
          Op.u32.le.trans(p_after, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d, p_after, ps_after})), peak0,
            Wd.depth.peak.mono(rest, Ob.Depth{d, p_after, ps_after}), hp_le))
      +hd0_le_p1: {U32.is_le(d0, Ob.Depth.peak(s1)) == True{} : Bool} =
        Op.u32.le.trans(d0, p, Ob.Depth.peak(s1), hd0_le_p, Wd.depth.peak.mono(a, Ob.Depth{d0, p, ps}))
      +bs_a = Xe.Code.bytes(a, ctx, d0, SimWorld.n(sw), Nil{})
      +sa = List.length(&2, Word(8n), bs_a)
      +bs_b = Xe.Code.bytes(b, ctx, d0, SimWorld.n(sw), Nil{})
      +sb = List.length(&2, Word(8n), bs_b)
      +bs_rest = Xe.Code.bytes(rest, ctx, d, SimWorld.n(sw), tail_bs)
      +bs_b_full = Xe.Code.bytes(b, ctx, d0, SimWorld.n(sw), bs_rest)
      +tail_a = Xe.Pure.bytes(o => Ob.Out.jmp(sb, o), bs_b_full)
      +hc_tail_a = Mc.code_span.r(bs_a, tail_a, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), rip_a,
        (%Xe.code.bytes.app(a, ctx, d0, SimWorld.n(sw), tail_a) : Mc.CodeSpan(_, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), rip_a); hc_a_full))
      +bs_jmp = Xe.pure.bs(o => Ob.Out.jmp(sb, o), Xe.pure.jmp(sb))
      +hc_b_raw = Xs.code_span.pure.snd(o => Ob.Out.jmp(sb, o), Xe.pure.jmp(sb), bs_b_full,
        SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), Word.add(64n, rip_a, XW.U64.from_nat(sa)), hc_tail_a)
      +rip_b_target = Word.add(64n, rip_a, XW.U64.from_nat(Nat.add(sa, Ob.Jmp.len(sb))))
      +erip_b_eq: {Word.add(64n, Word.add(64n, rip_a, XW.U64.from_nat(sa)), XW.U64.from_nat(List.length(&2, Word(8n), bs_jmp))) == rip_b_target : Word(64n)} =
        Equal.trans(Word(64n), Word.add(64n, Word.add(64n, rip_a, XW.U64.from_nat(sa)), XW.U64.from_nat(List.length(&2, Word(8n), bs_jmp))),
          Word.add(64n, Word.add(64n, rip_a, XW.U64.from_nat(sa)), XW.U64.from_nat(Ob.Jmp.len(sb))), rip_b_target,
          Equal.cong(Nat, Word(64n), z => Word.add(64n, Word.add(64n, rip_a, XW.U64.from_nat(sa)), XW.U64.from_nat(z)),
            List.length(&2, Word(8n), bs_jmp), Ob.Jmp.len(sb), Ct.len.out_jmp(sb)),
          Mc.add.rip.assoc(rip_a, sa, Ob.Jmp.len(sb)))
      +bs_je = Xe.pure.bs(o => Ob.Out.je(Nat.add(sa, Ob.Jmp.len(sb)), o), Xe.pure.je(Nat.add(sa, Ob.Jmp.len(sb))))
      +rip_after_je = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), bs_je)))
      +erip2_b: {XE.Regs.rip(rs2) == rip_b_target : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, rip_after_je, XW.U64.from_nat(Nat.add(sa, Ob.Jmp.len(sb)))), rip_b_target, erip2,
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(Nat.add(sa, Ob.Jmp.len(sb)))), rip_after_je, rip_a, erip_a))
      +hc2: Mc.CodeSpan(bs_b_full, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs2)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip_b_target, erip2_b) : Mc.CodeSpan(bs_b_full, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), _);
         %erip_b_eq : Mc.CodeSpan(bs_b_full, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), _); hc_b_raw)
      +ed_after: {U32.to_nat(d) == 1n+List.length(&2, Bool, us) : Nat} =
        Equal.trans(Nat, U32.to_nat(d), 1n+List.length(&2, Sx.Wasm.Value, stk_r), 1n+List.length(&2, Bool, us), hd_len,
          Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Sx.Wasm.Value, stk_r), List.length(&2, Bool, us), Wd.stack_typed.len(stk_r, us, hst_r)))
      +wl1: List<&2, Ex.Wasm.Label> = Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, stk_r), 0n), Nil{}}, w_labels}
      +wf1: Ex.Wasm.Frame = Ex.Wasm.Frame{C.As.code(Lo.Low.code(b, SimWorld.n(sw)), Nil{}), wl1, 1n, stk_r, locs}
      +cs_l = List.replicate(Nat, n_cs, 16n)
      +ew_if: {Ex.Wasm.step(SimWorld.fx(sw), wf, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step} =
        (%Equal.sym(Ex.Wasm.Frame, wf, Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.if{a, b}, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, Con{Sx.Wasm.Value.i32{c}, stk_r}, locs}, ewf) :
          {Ex.Wasm.step(SimWorld.fx(sw), _, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step};
         %Equal.sym(Bool, U32.is_zero(c), True{}, ezf_t) :
           {Ex.Wasm.step.block(Some{Sx.Wasm.Functype{Nil{}, [C.i64()]}}, None{}, Nil{},
              Bool.pick(List<&2, Sx.Wasm.Instr>, _, C.As.code(Lo.Low.code(b, SimWorld.n(sw)), Nil{}), C.As.code(Lo.Low.code(a, SimWorld.n(sw)), Nil{})),
              C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), w_labels, 1n, stk_r, locs, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step}; {==})
      +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf, wc}, ws, cs_l) ==
                 Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{wf1, wc}, ws, cs_l) : Wm.Wasm.Call} =
        Equal.cong(Ex.Wasm.Step, Wm.Wasm.Call,
          st => Wm.Wasm.call.stepped(st, wc, cs_l, 1n+n_vm, fs => st0 => c0 => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st0, c0)),
          Ex.Wasm.step(SimWorld.fx(sw), wf, ws), Ex.Wasm.Step.next{wf1, ws}, ew_if)
      +ktot = Nat.add(k1, k2)
      +hktot_ge2 = nat.ge2_add(k1, k2, hk1_ge1, hk2_ge1)
      +hktot_hi = nat.le.k_step(SimWorld.w(sw), ktot, K.le.trans(ktot, 8n, 64n, Ca.nat.le.add_both(k1, 3n, k2, 5n, hk1_le3, hk2_le5), {==}))
      +etl: {TotalLabels(wf1, wc) == 1n+TotalLabels(wf, wc) : Nat} =
        (%Equal.sym(Ex.Wasm.Frame, wf, Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.if{a, b}, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, Con{Sx.Wasm.Value.i32{c}, stk_r}, locs}, ewf) :
          {TotalLabels(wf1, wc) == 1n+TotalLabels(_, wc) : Nat}; {==})
      +hcred: {Nat.is_le(1n+TotalLabels(wf1, wc), Nat.add(ktot, TotalLabels(wf, wc))) == True{} : Bool} =
        (%Equal.sym(Nat, TotalLabels(wf1, wc), 1n+TotalLabels(wf, wc), etl) : {Nat.is_le(1n+_, Nat.add(ktot, TotalLabels(wf, wc))) == True{} : Bool};
         Ca.nat.le.add_both(2n, ktot, TotalLabels(wf, wc), TotalLabels(wf, wc), hktot_ge2, K.le.refl(TotalLabels(wf, wc))))
      +labels1: SimLabels<ctx, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw, wl1, bs_rest, Out.app(tb_out, us), mask> =
        SimLabels.if_else{rest, tail_bs, w_labels, Nat.sub(List.length(&2, Sx.Wasm.Value, stk_r), 0n), d, p_after, ps_after, us, tout, mask,
          {==}, {==}, Wd.mask_le.refl(mask), hmb, ed_after, u32.max.ge_l(d, Ob.Depth.peak(s2)), hp_le, htyp_r, hseen_r, hdef_r, hca_r, hmn_le, labels}
      +hn_cs1: {Nat.is_le(f_rem, n_cs) == True{} : Bool} = K.le.trans(f_rem, 1n+f_rem, n_cs, K.le.succ(f_rem, f_rem, K.le.refl(f_rem)), hn_cs)
      +hs_tot = XSt.steps.trans(k1, k2, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, xb, bits), hs1, hs2)
      +frame1: SimFrame<sw, e, rs2, xb, ws, wf1, wc> =
        SimFrame.normal{rsp, rbp, m, peak0, b, bs_rest, wl1, d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1), stk_r, locs, mask, us, tw, Out.app(tb_out, us),
          {==}, hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hp2,
          hlm, hfl, hloc_t, hloc_len, hmn_le, hstk2, hst_r, ed0_len, hd0_le_p1, hp_s2_le, htb_w, hseen_b, hdef_b, hca_b, hc2, hb_top, labels1, callers}
      SimStep.next{ktot, n_cs, e, rs2, xb, bits, ws, wf1, wc, hn_cs1, ew_step, hs_tot, hktot_hi, hcred, senv, frame1}

def sim.step.if.after_test(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +a: List<&2, Em.Instr>, +b: List<&2, Em.Instr>, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_labels: List<&2, Ex.Wasm.Label>, +d: U32, +p: U32, +ps: U32,
  +c: U32, +stk_r: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out, +ta: T.Out, +tb_out: T.Out,
  +ewf: {wf == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.if{a, b}, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, Con{Sx.Wasm.Value.i32{c}, stk_r}, locs} : Ex.Wasm.Frame},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
  +hhi_fl: {U32.is_ge(St.Hi(rbp), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  hfl: Op.LocalsFit(0, locs, m),
  hloc_t: Xs.AllTyped(locs, tw),
  +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  hst_r: Wd.StackTyped(stk_r, us),
  +hd_len: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, stk_r) : Nat},
  +ed0_len: {U32.to_nat(U32.sub(d, 1)) == List.length(&2, Sx.Wasm.Value, stk_r) : Nat},
  +hd0_le_p: {U32.is_le(U32.sub(d, 1), p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.if{a, b}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +hta_w: {T.As.typed(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), tw, us) == Some{Out.app(ta, us)} : Maybe<&2, T.Out>},
  +htb_w: {T.As.typed(Lo.Low.code(b, SimWorld.n(sw)), SimWorld.cn(sw), tw, us) == Some{Out.app(tb_out, us)} : Maybe<&2, T.Out>},
  +hma: OutMatches(Out.app(ta, us), Con{True{}, us}),
  +hmb: OutMatches(Out.app(tb_out, us), Con{True{}, us}),
  +htyp_r: {T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw, Con{True{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen_a: {T.As.seen(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hseen_b: {T.As.seen(Lo.Low.code(b, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hseen_r: {T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef_a: {Wd.DefInit(a, mask) == True{} : Bool},
  +hdef_b: {Wd.DefInit(b, mask) == True{} : Bool},
  +hdef_r: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca_a: {Wd.CallArityOk(a, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hca_b: {Wd.CallArityOk(b, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hca_r: {Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc_after_test: Mc.CodeSpan(
    Xe.Pure.bytes(o => Ob.Out.je(Nat.add(List.length(&2, Word(8n), Xe.Code.bytes(a, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})), Ob.Jmp.len(List.length(&2, Word(8n), Xe.Code.bytes(b, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})))), o),
      Xe.Code.bytes(a, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw),
        Xe.Pure.bytes(o => Ob.Out.jmp(List.length(&2, Word(8n), Xe.Code.bytes(b, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})), o),
          Xe.Code.bytes(b, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs))))),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.rr32(133, 11, 11, Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11, o)),
      Xe.pure.then(o => Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11, o), o => Ob.X.rr32(133, 11, 11, o),
        Xe.pure.load_slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11), Xe.pure.rr32(133, 11, 11))))))),
  +hb_top: {XW.U64.le_u(Iv.SlotAddr(rbp, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  labels: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw, w_labels, tail_bs, tout, mask>,
  callers: SimCallers<sw, xb, wc, rbp, tw>,
  +senv: SimEnv<sw, e, xb, ws>,
  qt: Ct.BranchTestOk(e, rs, xb, bits, rsp, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)},
    Xe.pure.bs(o => Ob.X.rr32(133, 11, 11, Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11, o)),
      Xe.pure.then(o => Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11, o), o => Ob.X.rr32(133, 11, 11, o),
        Xe.pure.load_slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11), Xe.pure.rr32(133, 11, 11))),
    c, stk_r)) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>:
  (+k1, (+rs1, (+hk1_ge1, (+hk1_le3, (hs1, (+erip1, (+ezf, (hp1, hstk1)))))))) = qt
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +d0 = U32.sub(d, 1)
  +sa = List.length(&2, Word(8n), Xe.Code.bytes(a, ctx, d0, SimWorld.n(sw), Nil{}))
  +sb = List.length(&2, Word(8n), Xe.Code.bytes(b, ctx, d0, SimWorld.n(sw), Nil{}))
  +off = Nat.add(sa, Ob.Jmp.len(sb))
  +bs_a_full = Xe.Code.bytes(a, ctx, d0, SimWorld.n(sw), Xe.Pure.bytes(o => Ob.Out.jmp(sb, o),
                 Xe.Code.bytes(b, ctx, d0, SimWorld.n(sw), Xe.Code.bytes(rest, ctx, d, SimWorld.n(sw), tail_bs))))
  +bs_je = Xe.pure.bs(o => Ob.Out.je(off, o), Xe.pure.je(off))
  +bs_test = Xe.pure.bs(o => Ob.X.rr32(133, 11, 11, Ob.Load.slot(ctx, d0, 11, o)),
    Xe.pure.then(o => Ob.Load.slot(ctx, d0, 11, o), o => Ob.X.rr32(133, 11, 11, o), Xe.pure.load_slot(ctx, d0, 11), Xe.pure.rr32(133, 11, 11)))
  +rip_after_test = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_test)))
  +hc_je_sw = Xs.code_span.pure.fst(o => Ob.Out.je(off, o), Xe.pure.je(off), bs_a_full,
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs1),
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip_after_test, erip1) : Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Out.je(off, o), bs_a_full), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), _); hc_after_test))
  +hc_a_full = Xs.code_span.pure.snd(o => Ob.Out.je(off, o), Xe.pure.je(off), bs_a_full,
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs1),
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip_after_test, erip1) : Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Out.je(off, o), bs_a_full), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), _); hc_after_test))
  +hc_je_e = sim.code_span.to_env(sw, e, xb, ws, bs_je, XE.Regs.rip(rs1), senv, hc_je_sw)
  +hcs_e = sim_env.code_same_env(sw, e, xb, ws, senv)
  +qje = Ct.step.out_je(e, rs1, xb, bits, rsp, rbp, ctx, off, stk_r, U32.is_zero(c), ezf, hp1, hstk1, hcs_e, hc_je_e)
  sim.step.if.finish(U32.is_zero(c), sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc, rsp, rbp, m, peak0,
    a, b, rest, tail_bs, w_labels, d, p, ps, c, stk_r, locs, mask, us, tw, tout, ta, tb_out, {==}, ewf,
    hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hlm, hfl, hloc_t, hloc_len, hmn_le, hst_r,
    hd_len, ed0_len, hd0_le_p, hp_le, hta_w, htb_w, hma, hmb, htyp_r, hseen_a, hseen_b, hseen_r,
    hdef_a, hdef_b, hdef_r, hca_a, hca_b, hca_r, k1, rs1, hk1_ge1, hk1_le3, hs1,
    Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), bs_je))), {==}, hc_a_full,
    hb_top, hn_cs, labels, callers, senv, qje)

def sim.step.if.unpacked(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +a: List<&2, Em.Instr>, +b: List<&2, Em.Instr>, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_labels: List<&2, Ex.Wasm.Label>, +d: U32, +p: U32, +ps: U32,
  +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +ewf: {wf == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.if{a, b}, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, stk, locs} : Ex.Wasm.Frame},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
  +hhi_fl: {U32.is_ge(St.Hi(rbp), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  hfl: Op.LocalsFit(0, locs, m),
  hloc_t: Xs.AllTyped(locs, tw),
  +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.if{a, b}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp_r: {T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw, Con{True{}, us}) == Some{tout} : Maybe<&2, T.Out>},
  +hseen_a: {T.As.seen(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hseen_b: {T.As.seen(Lo.Low.code(b, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hseen_r: {T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef_a: {Wd.DefInit(a, mask) == True{} : Bool},
  +hdef_b: {Wd.DefInit(b, mask) == True{} : Bool},
  +hdef_r: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca_a: {Wd.CallArityOk(a, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hca_b: {Wd.CallArityOk(b, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hca_r: {Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.if{a, b}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  +hb_top: {XW.U64.le_u(Iv.SlotAddr(rbp, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  pa_e: Sigma<&2, &2, T.Out, o => K.P2({T.As.typed(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nil{}) == Some{o} : Maybe<&2, T.Out>}, OutMatches(o, [True{}]))>,
  pb_e: Sigma<&2, &2, T.Out, o => K.P2({T.As.typed(Lo.Low.code(b, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nil{}) == Some{o} : Maybe<&2, T.Out>}, OutMatches(o, [True{}]))>,
  pstk: Sigma<&2, &2, U32, c => Sigma<&2, &2, List<&2, Sx.Wasm.Value>, stk_r =>
    K.P2({stk == Con{Sx.Wasm.Value.i32{c}, stk_r} : List<&2, Sx.Wasm.Value>}, Wd.StackTyped(stk_r, us))>>,
  labels: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw, w_labels, tail_bs, tout, mask>,
  callers: SimCallers<sw, xb, wc, rbp, tw>,
  +senv: SimEnv<sw, e, xb, ws>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>:
  (+ta, (eta, hma0)) = pa_e
  (+tb_out, (etb, hmb0)) = pb_e
  (+c, (+stk_r, (+estk, hst_r))) = pstk
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +d0 = U32.sub(d, 1)
  +hd_len1: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, stk_r) : Nat} =
    (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +s1 = Op.u32.sub1.nat(d, List.length(&2, Sx.Wasm.Value, stk_r), hd_len1)
  +ed0_len: {U32.to_nat(d0) == List.length(&2, Sx.Wasm.Value, stk_r) : Nat} =
    K.p2.fst({U32.to_nat(d0) == List.length(&2, Sx.Wasm.Value, stk_r) : Nat}, K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, stk_r)) == d0 : U32}, {U32.is_lt(d0, d) == True{} : Bool}), s1)
  +hd0_lt_d: {U32.is_lt(d0, d) == True{} : Bool} =
    K.p2.snd({U32.from_nat(List.length(&2, Sx.Wasm.Value, stk_r)) == d0 : U32}, {U32.is_lt(d0, d) == True{} : Bool},
      K.p2.snd({U32.to_nat(d0) == List.length(&2, Sx.Wasm.Value, stk_r) : Nat}, K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, stk_r)) == d0 : U32}, {U32.is_lt(d0, d) == True{} : Bool}), s1))
  +hd0_le_p: {U32.is_le(d0, p) == True{} : Bool} = Op.u32.le.trans(d0, d, p, Wd.u32.lt.to_le(d0, d, hd0_lt_d), hd_le)
  +hta_w = typed.weaken(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nil{}, us, ta, eta)
  +htb_w = typed.weaken(Lo.Low.code(b, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nil{}, us, tb_out, etb)
  +hma = out_matches.app(ta, [True{}], us, hma0)
  +hmb = out_matches.app(tb_out, [True{}], us, hmb0)
  +ewf1: {wf == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.if{a, b}, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, Con{Sx.Wasm.Value.i32{c}, stk_r}, locs} : Ex.Wasm.Frame} =
    (%estk : {wf == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.if{a, b}, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, _, locs} : Ex.Wasm.Frame}; ewf)
  +hstk1: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{c}, stk_r}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +sa = List.length(&2, Word(8n), Xe.Code.bytes(a, ctx, d0, SimWorld.n(sw), Nil{}))
  +sb = List.length(&2, Word(8n), Xe.Code.bytes(b, ctx, d0, SimWorld.n(sw), Nil{}))
  +r_after_test = Xe.Pure.bytes(o => Ob.Out.je(Nat.add(sa, Ob.Jmp.len(sb)), o),
    Xe.Code.bytes(a, ctx, d0, SimWorld.n(sw), Xe.Pure.bytes(o => Ob.Out.jmp(sb, o),
      Xe.Code.bytes(b, ctx, d0, SimWorld.n(sw), Xe.Code.bytes(rest, ctx, d, SimWorld.n(sw), tail_bs)))))
  +hc_test_sw = Xs.code_span.pure.fst(o => Ob.X.rr32(133, 11, 11, Ob.Load.slot(ctx, d0, 11, o)),
    Xe.pure.then(o => Ob.Load.slot(ctx, d0, 11, o), o => Ob.X.rr32(133, 11, 11, o), Xe.pure.load_slot(ctx, d0, 11), Xe.pure.rr32(133, 11, 11)), r_after_test,
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs), hc)
  +hc_after_test = Xs.code_span.pure.snd(o => Ob.X.rr32(133, 11, 11, Ob.Load.slot(ctx, d0, 11, o)),
    Xe.pure.then(o => Ob.Load.slot(ctx, d0, 11, o), o => Ob.X.rr32(133, 11, 11, o), Xe.pure.load_slot(ctx, d0, 11), Xe.pure.rr32(133, 11, 11)), r_after_test,
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs), hc)
  +hc_test_e = sim.code_span.to_env(sw, e, xb, ws, Xe.pure.bs(o => Ob.X.rr32(133, 11, 11, Ob.Load.slot(ctx, d0, 11, o)),
    Xe.pure.then(o => Ob.Load.slot(ctx, d0, 11, o), o => Ob.X.rr32(133, 11, 11, o), Xe.pure.load_slot(ctx, d0, 11), Xe.pure.rr32(133, 11, 11))), XE.Regs.rip(rs), senv, hc_test_sw)
  +hcs_e = sim_env.code_same_env(sw, e, xb, ws, senv)
  +qt = Ct.step.branch_test(e, rs, xb, bits, ctx, d0, rsp, rbp, c, stk_r, ed0_len, hfs, hp_reg, hstk1, hcs_e, hc_test_e)
  sim.step.if.after_test(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc, rsp, rbp, m, peak0,
    a, b, rest, tail_bs, w_labels, d, p, ps, c, stk_r, locs, mask, us, tw, tout, ta, tb_out, ewf1,
    hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hlm, hfl, hloc_t, hloc_len, hmn_le, hst_r,
    hd_len1, ed0_len, hd0_le_p, hp_le, hta_w, htb_w, hma, hmb, htyp_r, hseen_a, hseen_b, hseen_r,
    hdef_a, hdef_b, hdef_r, hca_a, hca_b, hca_r, hc_after_test, hb_top, hn_cs, labels, callers, senv, qt)

def sim.step.if(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +a: List<&2, Em.Instr>, +b: List<&2, Em.Instr>, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_labels: List<&2, Ex.Wasm.Label>, +d: U32, +p: U32, +ps: U32,
  +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  vs: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +ewf: {wf == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.if{a, b}, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, stk, locs} : Ex.Wasm.Frame},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
  +hhi_fl: {U32.is_ge(St.Hi(rbp), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  hfl: Op.LocalsFit(0, locs, m),
  hloc_t: Xs.AllTyped(locs, tw),
  +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.if{a, b}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(Con{Em.Instr.if{a, b}, rest}, SimWorld.n(sw)), SimWorld.cn(sw), tw, vs) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(Con{Em.Instr.if{a, b}, rest}, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(Con{Em.Instr.if{a, b}, rest}, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(Con{Em.Instr.if{a, b}, rest}, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.if{a, b}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  +hb_top: {XW.U64.le_u(Iv.SlotAddr(rbp, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  labels: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw, w_labels, tail_bs, tout, mask>,
  callers: SimCallers<sw, xb, wc, rbp, tw>,
  +senv: SimEnv<sw, e, xb, ws>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>:
  match vs hst htyp:
    case Nil{} _ ht0: K.none.some(T.Out, SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>, tout, ht0)
    case Con{True{}, _} _ ht0: K.none.some(T.Out, SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>, tout, ht0)
    case Con{False{}, +us} hst0 +ht0:
      +oa = T.Ends.one(T.As.typed(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nil{}), True{})
      +ob = T.Ends.one(T.As.typed(Lo.Low.code(b, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nil{}), True{})
      +tr = T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw, Con{True{}, us})
      +hoa = T.when.ok(oa, T.when(ob, tr), tout, ht0)
      +h2 = T.when.r(oa, T.when(ob, tr), tout, ht0)
      +hob = T.when.ok(ob, tr, tout, h2)
      +htyp_r = T.when.r(ob, tr, tout, h2)
      +hseen_a = K.and.l(T.As.seen(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)),
                   Bool.and(T.As.seen(Lo.Low.code(b, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)), T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m))), hseen)
      +hseen_br = K.and.r(T.As.seen(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)),
                    Bool.and(T.As.seen(Lo.Low.code(b, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)), T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m))), hseen)
      +hseen_b = K.and.l(T.As.seen(Lo.Low.code(b, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)), T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)), hseen_br)
      +hseen_r = K.and.r(T.As.seen(Lo.Low.code(b, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)), T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)), hseen_br)
      +hdef_a = K.and.l(Wd.DefInit(a, mask), Bool.and(Wd.DefInit(b, mask), Wd.DefInit(rest, mask)), hdef)
      +hdef_br = K.and.r(Wd.DefInit(a, mask), Bool.and(Wd.DefInit(b, mask), Wd.DefInit(rest, mask)), hdef)
      +hdef_b = K.and.l(Wd.DefInit(b, mask), Wd.DefInit(rest, mask), hdef_br)
      +hdef_r = K.and.r(Wd.DefInit(b, mask), Wd.DefInit(rest, mask), hdef_br)
      +hca_a = K.and.l(Wd.CallArityOk(a, SimWorld.n(sw), SimWorld.cn(sw)), Bool.and(Wd.CallArityOk(b, SimWorld.n(sw), SimWorld.cn(sw)), Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw))), hca)
      +hca_br = K.and.r(Wd.CallArityOk(a, SimWorld.n(sw), SimWorld.cn(sw)), Bool.and(Wd.CallArityOk(b, SimWorld.n(sw), SimWorld.cn(sw)), Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw))), hca)
      +hca_b = K.and.l(Wd.CallArityOk(b, SimWorld.n(sw), SimWorld.cn(sw)), Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)), hca_br)
      +hca_r = K.and.r(Wd.CallArityOk(b, SimWorld.n(sw), SimWorld.cn(sw)), Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)), hca_br)
      sim.step.if.unpacked(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc, rsp, rbp, m, peak0,
        a, b, rest, tail_bs, w_labels, d, p, ps, stk, locs, mask, us, tw, tout, ewf,
        hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hp_reg, hlm, hfl, hloc_t, hloc_len, hmn_le, hstk,
        hd_len, hd_le, hp_le, htyp_r, hseen_a, hseen_b, hseen_r, hdef_a, hdef_b, hdef_r, hca_a, hca_b, hca_r, hc, hb_top, hn_cs,
        ends_one.extract(T.As.typed(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nil{}), True{}, hoa),
        ends_one.extract(T.As.typed(Lo.Low.code(b, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nil{}), True{}, hob),
        stack_typed.con_i32(stk, us, hst0), labels, callers, senv)

def sim.step.when.finish(zf: Bool, +sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +a: List<&2, Em.Instr>, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_labels: List<&2, Ex.Wasm.Label>, +d: U32, +p: U32, +ps: U32,
  +c: U32, +stk_r: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out, +ta: T.Out,
  +ezf: {U32.is_zero(c) == zf : Bool},
  +ewf: {wf == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.when{a}, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, Con{Sx.Wasm.Value.i32{c}, stk_r}, locs} : Ex.Wasm.Frame},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
  +hhi_fl: {U32.is_ge(St.Hi(rbp), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  hfl: Op.LocalsFit(0, locs, m),
  hloc_t: Xs.AllTyped(locs, tw),
  +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hst_r: Wd.StackTyped(stk_r, us),
  +ed0_len: {U32.to_nat(U32.sub(d, 1)) == List.length(&2, Sx.Wasm.Value, stk_r) : Nat},
  +hd0_le_p: {U32.is_le(U32.sub(d, 1), p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.when{a}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +hta_w: {T.As.typed(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), tw, us) == Some{Out.app(ta, us)} : Maybe<&2, T.Out>},
  +hma: OutMatches(Out.app(ta, us), us),
  +htyp_r: {T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw, us) == Some{tout} : Maybe<&2, T.Out>},
  +hseen_a: {T.As.seen(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hseen_r: {T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef_a: {Wd.DefInit(a, mask) == True{} : Bool},
  +hdef_r: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca_a: {Wd.CallArityOk(a, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hca_r: {Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +k1: Nat, +rs1: XE.Regs,
  +hk1_ge1: {Nat.is_ge(k1, 1n) == True{} : Bool},
  +hk1_le3: {Nat.is_le(k1, 3n) == True{} : Bool},
  hs1: XSt.Steps(k1, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits)),
  +rip_a: Word(64n),
  +erip_a: {Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Out.je(List.length(&2, Word(8n), Xe.Code.bytes(a, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})), o), Xe.pure.je(List.length(&2, Word(8n), Xe.Code.bytes(a, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{}))))))) == rip_a : Word(64n)},
  +hc_a_full: Mc.CodeSpan(Xe.Code.bytes(a, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), tail_bs)),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), rip_a),
  +hb_top: {XW.U64.le_u(Iv.SlotAddr(rbp, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  labels: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw, w_labels, tail_bs, tout, mask>,
  callers: SimCallers<sw, xb, wc, rbp, tw>,
  senv: SimEnv<sw, e, xb, ws>,
  qje: Ct.BranchOk(e, rs1, xb, bits, rsp, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)},
    Bool.pick(Word(64n), zf,
      Word.add(64n, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Out.je(List.length(&2, Word(8n), Xe.Code.bytes(a, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})), o), Xe.pure.je(List.length(&2, Word(8n), Xe.Code.bytes(a, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{}))))))),
        XW.U64.from_nat(List.length(&2, Word(8n), Xe.Code.bytes(a, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})))),
      Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Out.je(List.length(&2, Word(8n), Xe.Code.bytes(a, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})), o), Xe.pure.je(List.length(&2, Word(8n), Xe.Code.bytes(a, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})))))))), stk_r)) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>:
  match zf ezf qje:
    case False{} ezf_f q0:
      (+k2, (+rs2, (+hk2_ge1, (+hk2_le5, (hs2, (erip2, (hp2, hstk2))))))) = q0
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +d0 = U32.sub(d, 1)
      +s1 = Ob.Code.depth(a, Ob.Depth{d0, p, ps})
      +hp_a_le: {U32.is_le(Ob.Depth.peak(s1), peak0) == True{} : Bool} =
        Op.u32.le.trans(Ob.Depth.peak(s1), Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})), peak0,
          Wd.depth.peak.mono(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}), hp_le)
      +hd0_le_p1: {U32.is_le(d0, Ob.Depth.peak(s1)) == True{} : Bool} =
        Op.u32.le.trans(d0, p, Ob.Depth.peak(s1), hd0_le_p, Wd.depth.peak.mono(a, Ob.Depth{d0, p, ps}))
      +sa = List.length(&2, Word(8n), Xe.Code.bytes(a, ctx, d0, SimWorld.n(sw), Nil{}))
      +bs_je = Xe.pure.bs(o => Ob.Out.je(sa, o), Xe.pure.je(sa))
      +bs_rest = Xe.Code.bytes(rest, ctx, d0, SimWorld.n(sw), tail_bs)
      +erip2_a: {XE.Regs.rip(rs2) == rip_a : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), bs_je))), rip_a, erip2, erip_a)
      +hc2: Mc.CodeSpan(Xe.Code.bytes(a, ctx, d0, SimWorld.n(sw), bs_rest), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs2)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip_a, erip2_a) : Mc.CodeSpan(Xe.Code.bytes(a, ctx, d0, SimWorld.n(sw), bs_rest), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), _); hc_a_full)
      +ed_after: {U32.to_nat(d0) == List.length(&2, Bool, us) : Nat} =
        Equal.trans(Nat, U32.to_nat(d0), List.length(&2, Sx.Wasm.Value, stk_r), List.length(&2, Bool, us), ed0_len, Wd.stack_typed.len(stk_r, us, hst_r))
      +wl1: List<&2, Ex.Wasm.Label> = Con{Ex.Wasm.Label{0n, None{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, stk_r), 0n), Nil{}}, w_labels}
      +wf1: Ex.Wasm.Frame = Ex.Wasm.Frame{C.As.code(Lo.Low.code(a, SimWorld.n(sw)), Nil{}), wl1, 1n, stk_r, locs}
      +cs_l = List.replicate(Nat, n_cs, 16n)
      +ew_if: {Ex.Wasm.step(SimWorld.fx(sw), wf, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step} =
        (%Equal.sym(Ex.Wasm.Frame, wf, Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.when{a}, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, Con{Sx.Wasm.Value.i32{c}, stk_r}, locs}, ewf) :
          {Ex.Wasm.step(SimWorld.fx(sw), _, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step};
         %Equal.sym(Bool, U32.is_zero(c), False{}, ezf_f) :
           {Ex.Wasm.step.block(Some{Sx.Wasm.Functype{Nil{}, Nil{}}}, None{}, Nil{},
              Bool.pick(List<&2, Sx.Wasm.Instr>, _, Nil{}, C.As.code(Lo.Low.code(a, SimWorld.n(sw)), Nil{})),
              C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), w_labels, 1n, stk_r, locs, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step}; {==})
      +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf, wc}, ws, cs_l) ==
                 Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{wf1, wc}, ws, cs_l) : Wm.Wasm.Call} =
        Equal.cong(Ex.Wasm.Step, Wm.Wasm.Call,
          st => Wm.Wasm.call.stepped(st, wc, cs_l, 1n+n_vm, fs => st0 => c0 => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st0, c0)),
          Ex.Wasm.step(SimWorld.fx(sw), wf, ws), Ex.Wasm.Step.next{wf1, ws}, ew_if)
      +ktot = Nat.add(k1, k2)
      +hktot_ge2 = nat.ge2_add(k1, k2, hk1_ge1, hk2_ge1)
      +hktot_hi = nat.le.k_step(SimWorld.w(sw), ktot, K.le.trans(ktot, 8n, 64n, Ca.nat.le.add_both(k1, 3n, k2, 5n, hk1_le3, hk2_le5), {==}))
      +etl: {TotalLabels(wf1, wc) == 1n+TotalLabels(wf, wc) : Nat} =
        (%Equal.sym(Ex.Wasm.Frame, wf, Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.when{a}, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, Con{Sx.Wasm.Value.i32{c}, stk_r}, locs}, ewf) :
          {TotalLabels(wf1, wc) == 1n+TotalLabels(_, wc) : Nat}; {==})
      +hcred: {Nat.is_le(1n+TotalLabels(wf1, wc), Nat.add(ktot, TotalLabels(wf, wc))) == True{} : Bool} =
        (%Equal.sym(Nat, TotalLabels(wf1, wc), 1n+TotalLabels(wf, wc), etl) : {Nat.is_le(1n+_, Nat.add(ktot, TotalLabels(wf, wc))) == True{} : Bool};
         Ca.nat.le.add_both(2n, ktot, TotalLabels(wf, wc), TotalLabels(wf, wc), hktot_ge2, K.le.refl(TotalLabels(wf, wc))))
      +labels1: SimLabels<ctx, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw, wl1, bs_rest, Out.app(ta, us), mask> =
        SimLabels.when{rest, tail_bs, w_labels, Nat.sub(List.length(&2, Sx.Wasm.Value, stk_r), 0n), d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1), us, tout, mask,
          {==}, {==}, Wd.mask_le.refl(mask), hma, ed_after, hd0_le_p1, hp_le, htyp_r, hseen_r, hdef_r, hca_r, hmn_le, labels}
      +hn_cs1: {Nat.is_le(f_rem, n_cs) == True{} : Bool} = K.le.trans(f_rem, 1n+f_rem, n_cs, K.le.succ(f_rem, f_rem, K.le.refl(f_rem)), hn_cs)
      +hs_tot = XSt.steps.trans(k1, k2, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, xb, bits), hs1, hs2)
      +frame1: SimFrame<sw, e, rs2, xb, ws, wf1, wc> =
        SimFrame.normal{rsp, rbp, m, peak0, a, bs_rest, wl1, d0, p, ps, stk_r, locs, mask, us, tw, Out.app(ta, us),
          {==}, hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hp2,
          hlm, hfl, hloc_t, hloc_len, hmn_le, hstk2, hst_r, ed0_len, hd0_le_p, hp_a_le, hta_w, hseen_a, hdef_a, hca_a, hc2, hb_top, labels1, callers}
      SimStep.next{ktot, n_cs, e, rs2, xb, bits, ws, wf1, wc, hn_cs1, ew_step, hs_tot, hktot_hi, hcred, senv, frame1}

    case True{} ezf_t q0:
      (+k2, (+rs2, (+hk2_ge1, (+hk2_le5, (hs2, (erip2, (hp2, hstk2))))))) = q0
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +d0 = U32.sub(d, 1)
      +s1 = Ob.Code.depth(a, Ob.Depth{d0, p, ps})
      +hp_a_le: {U32.is_le(Ob.Depth.peak(s1), peak0) == True{} : Bool} =
        Op.u32.le.trans(Ob.Depth.peak(s1), Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})), peak0,
          Wd.depth.peak.mono(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}), hp_le)
      +hd0_le_p1: {U32.is_le(d0, Ob.Depth.peak(s1)) == True{} : Bool} =
        Op.u32.le.trans(d0, p, Ob.Depth.peak(s1), hd0_le_p, Wd.depth.peak.mono(a, Ob.Depth{d0, p, ps}))
      +bs_a = Xe.Code.bytes(a, ctx, d0, SimWorld.n(sw), Nil{})
      +sa = List.length(&2, Word(8n), bs_a)
      +bs_rest = Xe.Code.bytes(rest, ctx, d0, SimWorld.n(sw), tail_bs)
      +hc_rest = Mc.code_span.r(bs_a, bs_rest, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), rip_a,
        (%Xe.code.bytes.app(a, ctx, d0, SimWorld.n(sw), bs_rest) : Mc.CodeSpan(_, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), rip_a); hc_a_full))
      +bs_je = Xe.pure.bs(o => Ob.Out.je(sa, o), Xe.pure.je(sa))
      +rip_after_je = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), bs_je)))
      +erip2_r: {XE.Regs.rip(rs2) == Word.add(64n, rip_a, XW.U64.from_nat(sa)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, rip_after_je, XW.U64.from_nat(sa)), Word.add(64n, rip_a, XW.U64.from_nat(sa)), erip2,
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(sa)), rip_after_je, rip_a, erip_a))
      +hc2: Mc.CodeSpan(bs_rest, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs2)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs2), Word.add(64n, rip_a, XW.U64.from_nat(sa)), erip2_r) :
          Mc.CodeSpan(bs_rest, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), _); hc_rest)
      +ed_after: {U32.to_nat(d0) == List.length(&2, Bool, us) : Nat} =
        Equal.trans(Nat, U32.to_nat(d0), List.length(&2, Sx.Wasm.Value, stk_r), List.length(&2, Bool, us), ed0_len, Wd.stack_typed.len(stk_r, us, hst_r))
      +wl1: List<&2, Ex.Wasm.Label> = Con{Ex.Wasm.Label{0n, None{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, stk_r), 0n), Nil{}}, w_labels}
      +wf1: Ex.Wasm.Frame = Ex.Wasm.Frame{Nil{}, wl1, 1n, stk_r, locs}
      +cs_l = List.replicate(Nat, n_cs, 16n)
      +ew_if: {Ex.Wasm.step(SimWorld.fx(sw), wf, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step} =
        (%Equal.sym(Ex.Wasm.Frame, wf, Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.when{a}, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, Con{Sx.Wasm.Value.i32{c}, stk_r}, locs}, ewf) :
          {Ex.Wasm.step(SimWorld.fx(sw), _, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step};
         %Equal.sym(Bool, U32.is_zero(c), True{}, ezf_t) :
           {Ex.Wasm.step.block(Some{Sx.Wasm.Functype{Nil{}, Nil{}}}, None{}, Nil{},
              Bool.pick(List<&2, Sx.Wasm.Instr>, _, Nil{}, C.As.code(Lo.Low.code(a, SimWorld.n(sw)), Nil{})),
              C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), w_labels, 1n, stk_r, locs, ws) == Ex.Wasm.Step.next{wf1, ws} : Ex.Wasm.Step}; {==})
      +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf, wc}, ws, cs_l) ==
                 Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{wf1, wc}, ws, cs_l) : Wm.Wasm.Call} =
        Equal.cong(Ex.Wasm.Step, Wm.Wasm.Call,
          st => Wm.Wasm.call.stepped(st, wc, cs_l, 1n+n_vm, fs => st0 => c0 => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st0, c0)),
          Ex.Wasm.step(SimWorld.fx(sw), wf, ws), Ex.Wasm.Step.next{wf1, ws}, ew_if)
      +ktot = Nat.add(k1, k2)
      +hktot_ge2 = nat.ge2_add(k1, k2, hk1_ge1, hk2_ge1)
      +hktot_hi = nat.le.k_step(SimWorld.w(sw), ktot, K.le.trans(ktot, 8n, 64n, Ca.nat.le.add_both(k1, 3n, k2, 5n, hk1_le3, hk2_le5), {==}))
      +etl: {TotalLabels(wf1, wc) == 1n+TotalLabels(wf, wc) : Nat} =
        (%Equal.sym(Ex.Wasm.Frame, wf, Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.when{a}, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, Con{Sx.Wasm.Value.i32{c}, stk_r}, locs}, ewf) :
          {TotalLabels(wf1, wc) == 1n+TotalLabels(_, wc) : Nat}; {==})
      +hcred: {Nat.is_le(1n+TotalLabels(wf1, wc), Nat.add(ktot, TotalLabels(wf, wc))) == True{} : Bool} =
        (%Equal.sym(Nat, TotalLabels(wf1, wc), 1n+TotalLabels(wf, wc), etl) : {Nat.is_le(1n+_, Nat.add(ktot, TotalLabels(wf, wc))) == True{} : Bool};
         Ca.nat.le.add_both(2n, ktot, TotalLabels(wf, wc), TotalLabels(wf, wc), hktot_ge2, K.le.refl(TotalLabels(wf, wc))))
      +labels1: SimLabels<ctx, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw, wl1, bs_rest, T.Out.live{us}, mask> =
        SimLabels.when{rest, tail_bs, w_labels, Nat.sub(List.length(&2, Sx.Wasm.Value, stk_r), 0n), d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1), us, tout, mask,
          {==}, {==}, Wd.mask_le.refl(mask), {==}, ed_after, hd0_le_p1, hp_le, htyp_r, hseen_r, hdef_r, hca_r, hmn_le, labels}
      +hn_cs1: {Nat.is_le(f_rem, n_cs) == True{} : Bool} = K.le.trans(f_rem, 1n+f_rem, n_cs, K.le.succ(f_rem, f_rem, K.le.refl(f_rem)), hn_cs)
      +hs_tot = XSt.steps.trans(k1, k2, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, xb, bits), hs1, hs2)
      +frame1: SimFrame<sw, e, rs2, xb, ws, wf1, wc> =
        SimFrame.normal{rsp, rbp, m, peak0, Nil{}, bs_rest, wl1, d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1), stk_r, locs, mask, us, tw, T.Out.live{us},
          {==}, hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hp2,
          hlm, hfl, hloc_t, hloc_len, hmn_le, hstk2, hst_r, ed0_len, hd0_le_p1, hp_a_le, {==}, {==}, {==}, {==}, hc2, hb_top, labels1, callers}
      SimStep.next{ktot, n_cs, e, rs2, xb, bits, ws, wf1, wc, hn_cs1, ew_step, hs_tot, hktot_hi, hcred, senv, frame1}

def sim.step.when.after_test(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +a: List<&2, Em.Instr>, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_labels: List<&2, Ex.Wasm.Label>, +d: U32, +p: U32, +ps: U32,
  +c: U32, +stk_r: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out, +ta: T.Out,
  +ewf: {wf == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.when{a}, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, Con{Sx.Wasm.Value.i32{c}, stk_r}, locs} : Ex.Wasm.Frame},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
  +hhi_fl: {U32.is_ge(St.Hi(rbp), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  hfl: Op.LocalsFit(0, locs, m),
  hloc_t: Xs.AllTyped(locs, tw),
  +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  hst_r: Wd.StackTyped(stk_r, us),
  +ed0_len: {U32.to_nat(U32.sub(d, 1)) == List.length(&2, Sx.Wasm.Value, stk_r) : Nat},
  +hd0_le_p: {U32.is_le(U32.sub(d, 1), p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.when{a}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +hta_w: {T.As.typed(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), tw, us) == Some{Out.app(ta, us)} : Maybe<&2, T.Out>},
  +hma: OutMatches(Out.app(ta, us), us),
  +htyp_r: {T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw, us) == Some{tout} : Maybe<&2, T.Out>},
  +hseen_a: {T.As.seen(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hseen_r: {T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef_a: {Wd.DefInit(a, mask) == True{} : Bool},
  +hdef_r: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca_a: {Wd.CallArityOk(a, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hca_r: {Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc_after_test: Mc.CodeSpan(
    Xe.Pure.bytes(o => Ob.Out.je(List.length(&2, Word(8n), Xe.Code.bytes(a, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), Nil{})), o),
      Xe.Code.bytes(a, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw),
        Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), SimWorld.n(sw), tail_bs))),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.rr32(133, 11, 11, Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11, o)),
      Xe.pure.then(o => Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11, o), o => Ob.X.rr32(133, 11, 11, o),
        Xe.pure.load_slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11), Xe.pure.rr32(133, 11, 11))))))),
  +hb_top: {XW.U64.le_u(Iv.SlotAddr(rbp, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  labels: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw, w_labels, tail_bs, tout, mask>,
  callers: SimCallers<sw, xb, wc, rbp, tw>,
  +senv: SimEnv<sw, e, xb, ws>,
  qt: Ct.BranchTestOk(e, rs, xb, bits, rsp, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)},
    Xe.pure.bs(o => Ob.X.rr32(133, 11, 11, Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11, o)),
      Xe.pure.then(o => Ob.Load.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11, o), o => Ob.X.rr32(133, 11, 11, o),
        Xe.pure.load_slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), 11), Xe.pure.rr32(133, 11, 11))),
    c, stk_r)) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>:
  (+k1, (+rs1, (+hk1_ge1, (+hk1_le3, (hs1, (+erip1, (+ezf, (hp1, hstk1)))))))) = qt
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +d0 = U32.sub(d, 1)
  +sa = List.length(&2, Word(8n), Xe.Code.bytes(a, ctx, d0, SimWorld.n(sw), Nil{}))
  +bs_a_full = Xe.Code.bytes(a, ctx, d0, SimWorld.n(sw), Xe.Code.bytes(rest, ctx, d0, SimWorld.n(sw), tail_bs))
  +bs_je = Xe.pure.bs(o => Ob.Out.je(sa, o), Xe.pure.je(sa))
  +bs_test = Xe.pure.bs(o => Ob.X.rr32(133, 11, 11, Ob.Load.slot(ctx, d0, 11, o)),
    Xe.pure.then(o => Ob.Load.slot(ctx, d0, 11, o), o => Ob.X.rr32(133, 11, 11, o), Xe.pure.load_slot(ctx, d0, 11), Xe.pure.rr32(133, 11, 11)))
  +rip_after_test = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_test)))
  +hc_je_sw = Xs.code_span.pure.fst(o => Ob.Out.je(sa, o), Xe.pure.je(sa), bs_a_full,
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs1),
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip_after_test, erip1) : Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Out.je(sa, o), bs_a_full), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), _); hc_after_test))
  +hc_a_full = Xs.code_span.pure.snd(o => Ob.Out.je(sa, o), Xe.pure.je(sa), bs_a_full,
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs1),
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip_after_test, erip1) : Mc.CodeSpan(Xe.Pure.bytes(o => Ob.Out.je(sa, o), bs_a_full), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), _); hc_after_test))
  +hc_je_e = sim.code_span.to_env(sw, e, xb, ws, bs_je, XE.Regs.rip(rs1), senv, hc_je_sw)
  +hcs_e = sim_env.code_same_env(sw, e, xb, ws, senv)
  +qje = Ct.step.out_je(e, rs1, xb, bits, rsp, rbp, ctx, sa, stk_r, U32.is_zero(c), ezf, hp1, hstk1, hcs_e, hc_je_e)
  sim.step.when.finish(U32.is_zero(c), sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc, rsp, rbp, m, peak0,
    a, rest, tail_bs, w_labels, d, p, ps, c, stk_r, locs, mask, us, tw, tout, ta, {==}, ewf,
    hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hlm, hfl, hloc_t, hloc_len, hmn_le, hst_r,
    ed0_len, hd0_le_p, hp_le, hta_w, hma, htyp_r, hseen_a, hseen_r,
    hdef_a, hdef_r, hca_a, hca_r, k1, rs1, hk1_ge1, hk1_le3, hs1,
    Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), bs_je))), {==}, hc_a_full,
    hb_top, hn_cs, labels, callers, senv, qje)

def sim.step.when.unpacked(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +a: List<&2, Em.Instr>, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_labels: List<&2, Ex.Wasm.Label>, +d: U32, +p: U32, +ps: U32,
  +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  +us: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +ewf: {wf == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.when{a}, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, stk, locs} : Ex.Wasm.Frame},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
  +hhi_fl: {U32.is_ge(St.Hi(rbp), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  hfl: Op.LocalsFit(0, locs, m),
  hloc_t: Xs.AllTyped(locs, tw),
  +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.when{a}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp_r: {T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw, us) == Some{tout} : Maybe<&2, T.Out>},
  +hseen_a: {T.As.seen(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hseen_r: {T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef_a: {Wd.DefInit(a, mask) == True{} : Bool},
  +hdef_r: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca_a: {Wd.CallArityOk(a, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hca_r: {Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.when{a}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  +hb_top: {XW.U64.le_u(Iv.SlotAddr(rbp, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  pa_e: Sigma<&2, &2, T.Out, o => K.P2({T.As.typed(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nil{}) == Some{o} : Maybe<&2, T.Out>}, OutMatches(o, Nil{}))>,
  pstk: Sigma<&2, &2, U32, c => Sigma<&2, &2, List<&2, Sx.Wasm.Value>, stk_r =>
    K.P2({stk == Con{Sx.Wasm.Value.i32{c}, stk_r} : List<&2, Sx.Wasm.Value>}, Wd.StackTyped(stk_r, us))>>,
  labels: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw, w_labels, tail_bs, tout, mask>,
  callers: SimCallers<sw, xb, wc, rbp, tw>,
  +senv: SimEnv<sw, e, xb, ws>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>:
  (+ta, (eta, hma0)) = pa_e
  (+c, (+stk_r, (+estk, hst_r))) = pstk
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +d0 = U32.sub(d, 1)
  +hd_len1: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, stk_r) : Nat} =
    (%estk : {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, _) : Nat}; hd_len)
  +s1 = Op.u32.sub1.nat(d, List.length(&2, Sx.Wasm.Value, stk_r), hd_len1)
  +ed0_len: {U32.to_nat(d0) == List.length(&2, Sx.Wasm.Value, stk_r) : Nat} =
    K.p2.fst({U32.to_nat(d0) == List.length(&2, Sx.Wasm.Value, stk_r) : Nat}, K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, stk_r)) == d0 : U32}, {U32.is_lt(d0, d) == True{} : Bool}), s1)
  +hd0_lt_d: {U32.is_lt(d0, d) == True{} : Bool} =
    K.p2.snd({U32.from_nat(List.length(&2, Sx.Wasm.Value, stk_r)) == d0 : U32}, {U32.is_lt(d0, d) == True{} : Bool},
      K.p2.snd({U32.to_nat(d0) == List.length(&2, Sx.Wasm.Value, stk_r) : Nat}, K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, stk_r)) == d0 : U32}, {U32.is_lt(d0, d) == True{} : Bool}), s1))
  +hd0_le_p: {U32.is_le(d0, p) == True{} : Bool} = Op.u32.le.trans(d0, d, p, Wd.u32.lt.to_le(d0, d, hd0_lt_d), hd_le)
  +hta_w = typed.weaken(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nil{}, us, ta, eta)
  +hma = out_matches.app(ta, Nil{}, us, hma0)
  +ewf1: {wf == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.when{a}, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, Con{Sx.Wasm.Value.i32{c}, stk_r}, locs} : Ex.Wasm.Frame} =
    (%estk : {wf == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.when{a}, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, _, locs} : Ex.Wasm.Frame}; ewf)
  +hstk1: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{c}, stk_r}) = (%estk : Iv.StackRel(rs, xb, rbp, ctx, _); hstk)
  +sa = List.length(&2, Word(8n), Xe.Code.bytes(a, ctx, d0, SimWorld.n(sw), Nil{}))
  +r_after_test = Xe.Pure.bytes(o => Ob.Out.je(sa, o), Xe.Code.bytes(a, ctx, d0, SimWorld.n(sw), Xe.Code.bytes(rest, ctx, d0, SimWorld.n(sw), tail_bs)))
  +hc_test_sw = Xs.code_span.pure.fst(o => Ob.X.rr32(133, 11, 11, Ob.Load.slot(ctx, d0, 11, o)),
    Xe.pure.then(o => Ob.Load.slot(ctx, d0, 11, o), o => Ob.X.rr32(133, 11, 11, o), Xe.pure.load_slot(ctx, d0, 11), Xe.pure.rr32(133, 11, 11)), r_after_test,
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs), hc)
  +hc_after_test = Xs.code_span.pure.snd(o => Ob.X.rr32(133, 11, 11, Ob.Load.slot(ctx, d0, 11, o)),
    Xe.pure.then(o => Ob.Load.slot(ctx, d0, 11, o), o => Ob.X.rr32(133, 11, 11, o), Xe.pure.load_slot(ctx, d0, 11), Xe.pure.rr32(133, 11, 11)), r_after_test,
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs), hc)
  +hc_test_e = sim.code_span.to_env(sw, e, xb, ws, Xe.pure.bs(o => Ob.X.rr32(133, 11, 11, Ob.Load.slot(ctx, d0, 11, o)),
    Xe.pure.then(o => Ob.Load.slot(ctx, d0, 11, o), o => Ob.X.rr32(133, 11, 11, o), Xe.pure.load_slot(ctx, d0, 11), Xe.pure.rr32(133, 11, 11))), XE.Regs.rip(rs), senv, hc_test_sw)
  +hcs_e = sim_env.code_same_env(sw, e, xb, ws, senv)
  +qt = Ct.step.branch_test(e, rs, xb, bits, ctx, d0, rsp, rbp, c, stk_r, ed0_len, hfs, hp_reg, hstk1, hcs_e, hc_test_e)
  sim.step.when.after_test(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc, rsp, rbp, m, peak0,
    a, rest, tail_bs, w_labels, d, p, ps, c, stk_r, locs, mask, us, tw, tout, ta, ewf1,
    hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hlm, hfl, hloc_t, hloc_len, hmn_le, hst_r,
    ed0_len, hd0_le_p, hp_le, hta_w, hma, htyp_r, hseen_a, hseen_r,
    hdef_a, hdef_r, hca_a, hca_r, hc_after_test, hb_top, hn_cs, labels, callers, senv, qt)

def sim.step.when(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +a: List<&2, Em.Instr>, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_labels: List<&2, Ex.Wasm.Label>, +d: U32, +p: U32, +ps: U32,
  +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +mask: Wd.InitMask,
  vs: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +ewf: {wf == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.when{a}, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, stk, locs} : Ex.Wasm.Frame},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
  +hhi_fl: {U32.is_ge(St.Hi(rbp), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  hfl: Op.LocalsFit(0, locs, m),
  hloc_t: Xs.AllTyped(locs, tw),
  +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.when{a}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(Con{Em.Instr.when{a}, rest}, SimWorld.n(sw)), SimWorld.cn(sw), tw, vs) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(Con{Em.Instr.when{a}, rest}, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(Con{Em.Instr.when{a}, rest}, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(Con{Em.Instr.when{a}, rest}, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.when{a}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  +hb_top: {XW.U64.le_u(Iv.SlotAddr(rbp, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  labels: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw, w_labels, tail_bs, tout, mask>,
  callers: SimCallers<sw, xb, wc, rbp, tw>,
  +senv: SimEnv<sw, e, xb, ws>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>:
  match vs hst htyp:
    case Nil{} _ ht0: K.none.some(T.Out, SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>, tout, ht0)
    case Con{True{}, _} _ ht0: K.none.some(T.Out, SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>, tout, ht0)
    case Con{False{}, +us} hst0 +ht0:
      +oa = T.Ends.none(T.As.typed(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nil{}))
      +tr = T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw, us)
      +hoa = T.when.ok(oa, tr, tout, ht0)
      +htyp_r = T.when.r(oa, tr, tout, ht0)
      +hseen_a = K.and.l(T.As.seen(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)), T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)), hseen)
      +hseen_r = K.and.r(T.As.seen(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)), T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)), hseen)
      +hdef_a = K.and.l(Wd.DefInit(a, mask), Wd.DefInit(rest, mask), hdef)
      +hdef_r = K.and.r(Wd.DefInit(a, mask), Wd.DefInit(rest, mask), hdef)
      +hca_a = K.and.l(Wd.CallArityOk(a, SimWorld.n(sw), SimWorld.cn(sw)), Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)), hca)
      +hca_r = K.and.r(Wd.CallArityOk(a, SimWorld.n(sw), SimWorld.cn(sw)), Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)), hca)
      sim.step.when.unpacked(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc, rsp, rbp, m, peak0,
        a, rest, tail_bs, w_labels, d, p, ps, stk, locs, mask, us, tw, tout, ewf,
        hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hp_reg, hlm, hfl, hloc_t, hloc_len, hmn_le, hstk,
        hd_len, hd_le, hp_le, htyp_r, hseen_a, hseen_r, hdef_a, hdef_r, hca_a, hca_r, hc, hb_top, hn_cs,
        ends_none.extract(T.As.typed(Lo.Low.code(a, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nil{}), hoa),
        stack_typed.con_i32(stk, us, hst0), labels, callers, senv)

# --- 3.3: Preserving SimCallers across tail-call prologue & sim.enter_slot ---

def w64.sub8_of_add8(+a: Word(64n), +b: Word(64n), e: {Word.add(64n, a, XW.U64.from_nat(8n)) == b : Word(64n)}) ->
  {a == Word.sub(64n, b, XW.U64.from_nat(8n)) : Word(64n)}:
  Equal.trans(Word(64n), a, Word.sub(64n, Word.add(64n, a, XW.U64.from_nat(8n)), XW.U64.from_nat(8n)), Word.sub(64n, b, XW.U64.from_nat(8n)),
    Equal.sym(Word(64n), Word.sub(64n, Word.add(64n, a, XW.U64.from_nat(8n)), XW.U64.from_nat(8n)), a, N.add.sub(64n, a, XW.U64.from_nat(8n), False{})),
    Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(8n)), Word.add(64n, a, XW.U64.from_nat(8n)), b, e))

def callers.below_rbp.go(+sw: SimWorld, +x0: XM.Bytes, +x1: XM.Bytes, +wc: List<&2, Ex.Wasm.Frame>, +rbp0: Word(64n), +tw0: Bool,
  +hal0: St.Aligned8(rbp0), +hhi0: {U32.is_ge(St.Hi(rbp0), 28681) == True{} : Bool},
  +hle0: {XW.U64.le_u(rbp0, XEl.Stack.rsp()) == True{} : Bool},
  +hr8_0: Iv.StackRange(Word.add(64n, rbp0, XW.U64.from_nat(8n))),
  +hb: Op.BelowEq(x0, x1, rbp0),
  +erbp_same: {St.Bytes.load64(x1, rbp0) == St.Bytes.load64(x0, rbp0) : Word(64n)},
  +hlt_r8: {XW.U64.lt_u(rbp0, Word.add(64n, rbp0, XW.U64.from_nat(8n))) == True{} : Bool},
  +eret_same: {St.Bytes.load64(x1, Word.add(64n, rbp0, XW.U64.from_nat(8n))) == St.Bytes.load64(x0, Word.add(64n, rbp0, XW.U64.from_nat(8n))) : Word(64n)},
  +hc0: Wd.CallMemEq(x0, x1, rbp0),
  cs: SimCallers<sw, x0, wc, rbp0, tw0>) -> SimCallers<sw, x1, wc, rbp0, tw0>:
  match cs:
    case SimCallers.top{ewc, etw, erbp, eret, ersp, hrbp_top}:
      +r8 = Word.add(64n, rbp0, XW.U64.from_nat(8n))
      SimCallers.top{ewc, etw,
        Equal.trans(Word(64n), St.Bytes.load64(x1, rbp0), St.Bytes.load64(x0, rbp0), SimWorld.rbp_top(sw), erbp_same, erbp),
        Equal.trans(Word(64n), St.Bytes.load64(x1, r8), St.Bytes.load64(x0, r8), SimWorld.rip_top(sw), eret_same, eret),
        ersp, hrbp_top}
    case SimCallers.fast{+rest, +tb, +wl, +locs, +mask, +m, +pk, +pa, +psa, +twc, +tc, +rbpc, +rspc, +ripr, +wo,
        ewc, erbp, eret, +ersp, hb_le_sp1, hb_le_o, hb_top_c, +hfs_c, +hr8_c, +hhi_c, +hnc_c, +hlt_c, +hm_c, +hpk_c,
        hlm_c, +hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, hd_le_c, hp_le_c, htyp_c, hseen_c, hdef_c, hca_c, hc_ret, labels_c, out}:
      +r8 = Word.add(64n, rbp0, XW.U64.from_nat(8n))
      +er8_sp8: {r8 == Word.sub(64n, rspc, XW.U64.from_nat(8n)) : Word(64n)} = w64.sub8_of_add8(r8, rspc, ersp)
      +hrbp_le_sp8: {XW.U64.le_u(rbp0, Word.sub(64n, rspc, XW.U64.from_nat(8n))) == True{} : Bool} =
        w64.lt_to_le(rbp0, Word.sub(64n, rspc, XW.U64.from_nat(8n)), (%er8_sp8 : {XW.U64.lt_u(rbp0, _) == True{} : Bool}; hlt_r8))
      +hhi_c_81 = fs.hi(rbpc, rspc, Ob.Ctx{m, Ob.Spills.of(pk)}, hfs_c)
      +hal_c = fs.al(rbpc, rspc, Ob.Ctx{m, Ob.Spills.of(pk)}, hfs_c)
      +hle_c = fs.le(rbpc, rspc, Ob.Ctx{m, Ob.Spills.of(pk)}, hfs_c)
      +ersp_c = fs.eq(rbpc, rspc, Ob.Ctx{m, Ob.Spills.of(pk)}, hfs_c)
      +hm5_c = Op.u32.lt_trans(m, 4294967294, 4294967295, hm_c, {==})
      +hrbp_le_m1 = callers.hb_le_inc_m(rbp0, rbpc, rspc, m, pk, hrbp_le_sp8, hhi_c_81, ersp_c, hnc_c, hlt_c, hm5_c)
      +hrbp_le_1: {XW.U64.le_u(rbp0, Iv.SlotAddr(rbpc, 1)) == True{} : Bool} =
        Iv.cmp.trans.le(64n, rbp0, Iv.SlotAddr(rbpc, U32.inc(m)), Iv.SlotAddr(rbpc, 1), hrbp_le_m1,
          Op.slot_addr.le_of_ge(rbpc, 1, U32.inc(m), hhi_c_81,
            (%Equal.sym(Bool, U32.is_le(1, U32.inc(m)), Nat.is_le(1n, U32.to_nat(U32.inc(m))), Wd.u32.le.to_nat_eq(1, U32.inc(m))) : {_ == True{} : Bool};
             %Equal.sym(Nat, U32.to_nat(U32.inc(m)), 1n+U32.to_nat(m), In.u32.inc.to_nat(m, hm5_c)) : {Nat.is_le(1n, _) == True{} : Bool};
             K.le.of_zero(U32.to_nat(m)))))
      +hlm_c2 = Wd.locals_match.call_mem(x0, x1, rbp0, rbpc, m, locs, mask, 0, hal_c, hhi_c_81,
        hm5_c, hrbp_le_m1, hfl_c, hlm_c, hc0)
      +hc_out = Wd.call_mem.widen(x0, x1, rbp0, Iv.SlotAddr(rbpc, 1), hrbp_le_1, hc0)
      SimCallers.fast{rest, tb, wl, locs, mask, m, pk, pa, psa, twc, tc, rbpc, rspc, ripr, wo, ewc,
        Equal.trans(Word(64n), St.Bytes.load64(x1, rbp0), St.Bytes.load64(x0, rbp0), rbpc, erbp_same, erbp),
        Equal.trans(Word(64n), St.Bytes.load64(x1, r8), St.Bytes.load64(x0, r8), ripr, eret_same, eret),
        ersp, hb_le_sp1, hb_le_o, hb_top_c, hfs_c, hr8_c, hhi_c, hnc_c, hlt_c, hm_c, hpk_c,
        hlm_c2, hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, hd_le_c, hp_le_c, htyp_c, hseen_c, hdef_c, hca_c, hc_ret, labels_c,
        callers.call_mem(sw, x0, x1, wo, rbpc, twc, hal_c, hhi_c_81, hle_c, hr8_c, hc_out, out)}
    case SimCallers.slow{+rest, +tb, +wl, +locs, +mask, +m, +pk, +base, +pa, +psa, +twc, +tc, +rbpc, +rspc, +ripr, +rs0, +stkr, +vsr, +wo,
        ewc, erbp, eret, +ersp, hb_le_sp1, hb_le_call, hb_le_o, hb_top_c, +hfs_c, +hr8_c, +hhi_c, +hsp_c_hi, +hsp_c_le, +hnc_c, +hlt_c, +hm_c, +hpk_c,
        hlm_c, +hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, hok_b, +eb_len, +hb_lt_m, habove, hsav, hstk0, hst0,
        +hd_le_c, +hp_le_c, htyp_c, hseen_c, hdef_c, hca_c, hc_ret, labels_c, out}:
      +r8 = Word.add(64n, rbp0, XW.U64.from_nat(8n))
      +d_pad = SavePadDist(base)
      +d_call = Nat.add(d_pad, 8n)
      +er8_call: {r8 == Word.sub(64n, rspc, XW.U64.from_nat(d_call)) : Word(64n)} =
        Equal.trans(Word(64n), r8, Word.sub(64n, Word.sub(64n, rspc, XW.U64.from_nat(d_pad)), XW.U64.from_nat(8n)), Word.sub(64n, rspc, XW.U64.from_nat(d_call)),
          w64.sub8_of_add8(r8, Word.sub(64n, rspc, XW.U64.from_nat(d_pad)), ersp),
          Ct.word.sub.sub_nat(rspc, d_pad, 8n))
      +hrbp_lt_call: {XW.U64.lt_u(rbp0, Word.sub(64n, rspc, XW.U64.from_nat(d_call))) == True{} : Bool} =
        (%er8_call : {XW.U64.lt_u(rbp0, _) == True{} : Bool}; hlt_r8)
      +hrbp_le_call: {XW.U64.le_u(rbp0, Word.sub(64n, rspc, XW.U64.from_nat(d_call))) == True{} : Bool} =
        w64.lt_to_le(rbp0, Word.sub(64n, rspc, XW.U64.from_nat(d_call)), hrbp_lt_call)
      +hcall_le_sp8: {XW.U64.le_u(Word.sub(64n, rspc, XW.U64.from_nat(d_call)), Word.sub(64n, rspc, XW.U64.from_nat(8n))) == True{} : Bool} =
        Ca.w64.sub_lt_le(rspc, d_pad, hsp_c_hi, save_pad_dist.le64(base))
      +hrbp_le_sp8: {XW.U64.le_u(rbp0, Word.sub(64n, rspc, XW.U64.from_nat(8n))) == True{} : Bool} =
        Iv.cmp.trans.le(64n, rbp0, Word.sub(64n, rspc, XW.U64.from_nat(d_call)), Word.sub(64n, rspc, XW.U64.from_nat(8n)), hrbp_le_call, hcall_le_sp8)
      +hrbp_lt_rspc: {XW.U64.lt_u(rbp0, rspc) == True{} : Bool} =
        XMm.cmp.trans.le_lt(64n, rbp0, Word.sub(64n, rspc, XW.U64.from_nat(8n)), rspc, hrbp_le_sp8, Op.sub_small.lt(rspc, 8, hsp_c_hi, {==}))
      +hhi_c_81 = fs.hi(rbpc, rspc, Ob.Ctx{m, Ob.Spills.of(pk)}, hfs_c)
      +hal_c = fs.al(rbpc, rspc, Ob.Ctx{m, Ob.Spills.of(pk)}, hfs_c)
      +hle_c = fs.le(rbpc, rspc, Ob.Ctx{m, Ob.Spills.of(pk)}, hfs_c)
      +ersp_c = fs.eq(rbpc, rspc, Ob.Ctx{m, Ob.Spills.of(pk)}, hfs_c)
      +hm5_c = Op.u32.lt_trans(m, 4294967294, 4294967295, hm_c, {==})
      +hrbp_le_m1 = callers.hb_le_inc_m(rbp0, rbpc, rspc, m, pk, hrbp_le_sp8, hhi_c_81, ersp_c, hnc_c, hlt_c, hm5_c)
      +hrbp_le_1: {XW.U64.le_u(rbp0, Iv.SlotAddr(rbpc, 1)) == True{} : Bool} =
        Iv.cmp.trans.le(64n, rbp0, Iv.SlotAddr(rbpc, U32.inc(m)), Iv.SlotAddr(rbpc, 1), hrbp_le_m1,
          Op.slot_addr.le_of_ge(rbpc, 1, U32.inc(m), hhi_c_81,
            (%Equal.sym(Bool, U32.is_le(1, U32.inc(m)), Nat.is_le(1n, U32.to_nat(U32.inc(m))), Wd.u32.le.to_nat_eq(1, U32.inc(m))) : {_ == True{} : Bool};
             %Equal.sym(Nat, U32.to_nat(U32.inc(m)), 1n+U32.to_nat(m), In.u32.inc.to_nat(m, Op.u32.lt_trans(m, 4294967294, 4294967295, hm_c, {==}))) : {Nat.is_le(1n, _) == True{} : Bool};
             K.le.of_zero(U32.to_nat(m)))))
      +hlm_c2 = Wd.locals_match.call_mem(x0, x1, rbp0, rbpc, m, locs, mask, 0, hal_c, hhi_c_81,
        Op.u32.lt_trans(m, 4294967294, 4294967295, hm_c, {==}), hrbp_le_m1, hfl_c, hlm_c, hc0)
      +hsp_c_al: St.Aligned8(rspc) =
        (%Equal.sym(Word(64n), rspc, Iv.SlotAddr(rbpc, Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(pk)})), ersp_c) : St.Aligned8(_);
         Iv.slot_addr.aligned8(rbpc, Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(pk)}), hal_c))
      +hd_call_le160: {Nat.is_le(d_call, 160n) == True{} : Bool} =
        K.le.trans(d_call, 72n, 160n, Ca.nat.le.add_both(d_pad, 64n, 8n, 8n, save_pad_dist.le64(base), {==}), {==})
      +hc_call: Wd.CallMemEq(x0, x1, Word.sub(64n, rspc, XW.U64.from_nat(d_call))) =
        Wd.call_mem.widen(x0, x1, rbp0, Word.sub(64n, rspc, XW.U64.from_nat(d_call)), hrbp_le_call, hc0)
      +hsav2 = Wd.call_mem.saved_at(Ca.SlotRegList(U32.to_nat(U32.min(base, 8)), 0), x0, x1, rspc, 0n, d_call, rs0,
        hsp_c_al, hsp_c_hi, hsp_c_le, ({==}, ({==}, {==})), hd_call_le160, save_pad_dist.lt_call(base), hc_call, hsav)
      +hp_c_le: {U32.is_le(U32.inc(base), pk) == True{} : Bool} =
        Op.u32.le.trans(U32.inc(base), pa, pk, hd_le_c,
          Op.u32.le.trans(pa, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.inc(base), pa, psa})), pk,
            Wd.depth.peak.mono(rest, Ob.Depth{U32.inc(base), pa, psa}), hp_le_c))
      +hb_le_pk: {U32.is_le(base, pk) == True{} : Bool} =
        Op.u32.le.trans(base, U32.inc(base), pk, Wd.u32.lt.to_le(base, U32.inc(base), Wd.u32.lt.inc(base, hb_lt_m)), hp_c_le)
      +hlen_stkr_le: {Nat.is_le(List.length(&2, Sx.Wasm.Value, stkr), U32.to_nat(pk)) == True{} : Bool} =
        (%eb_len : {Nat.is_le(_, U32.to_nat(pk)) == True{} : Bool};
         %Wd.u32.le.to_nat_eq(base, pk) : {_ == True{} : Bool}; hb_le_pk)
      +hsf_c: Op.SpillsFit(Ob.Ctx{m, Ob.Spills.of(pk)}, pk) = (hnc_c, (hlt_c, Op.u32.le.refl(Ob.Spills.of(pk))))
      +hab_rbp0 = Op.above_spill.of_lt_rsp(rbp0, rbpc, rspc, Ob.Ctx{m, Ob.Spills.of(pk)}, pk, stkr, hhi_c_81, ersp_c, hrbp_lt_rspc, hsf_c, hlen_stkr_le)
      +hstk0_2 = Op.stack_rel.below(rs0, x0, x1, rbpc, Ob.Ctx{m, Ob.Spills.of(pk)}, stkr, rbp0, hal_c, hab_rbp0, hb, hstk0)
      +hc_out = Wd.call_mem.widen(x0, x1, rbp0, Iv.SlotAddr(rbpc, 1), hrbp_le_1, hc0)
      SimCallers.slow{rest, tb, wl, locs, mask, m, pk, base, pa, psa, twc, tc, rbpc, rspc, ripr, rs0, stkr, vsr, wo, ewc,
        Equal.trans(Word(64n), St.Bytes.load64(x1, rbp0), St.Bytes.load64(x0, rbp0), rbpc, erbp_same, erbp),
        Equal.trans(Word(64n), St.Bytes.load64(x1, r8), St.Bytes.load64(x0, r8), ripr, eret_same, eret),
        ersp, hb_le_sp1, hb_le_call, hb_le_o, hb_top_c, hfs_c, hr8_c, hhi_c, hsp_c_hi, hsp_c_le, hnc_c, hlt_c, hm_c, hpk_c,
        hlm_c2, hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, hok_b, eb_len, hb_lt_m, habove, hsav2, hstk0_2, hst0,
        hd_le_c, hp_le_c, htyp_c, hseen_c, hdef_c, hca_c, hc_ret, labels_c,
        callers.call_mem(sw, x0, x1, wo, rbpc, twc, hal_c, hhi_c_81, hle_c, hr8_c, hc_out, out)}

def callers.below_rbp(+sw: SimWorld, +x0: XM.Bytes, +x1: XM.Bytes, +wc: List<&2, Ex.Wasm.Frame>, +rbp0: Word(64n), +tw0: Bool,
  +hal0: St.Aligned8(rbp0), +hhi0: {U32.is_ge(St.Hi(rbp0), 28681) == True{} : Bool},
  +hle0: {XW.U64.le_u(rbp0, XEl.Stack.rsp()) == True{} : Bool},
  +hr8_0: Iv.StackRange(Word.add(64n, rbp0, XW.U64.from_nat(8n))),
  +hb: Op.BelowEq(x0, x1, rbp0),
  +erbp_same: {St.Bytes.load64(x1, rbp0) == St.Bytes.load64(x0, rbp0) : Word(64n)},
  cs: SimCallers<sw, x0, wc, rbp0, tw0>) -> SimCallers<sw, x1, wc, rbp0, tw0>:
  +r8 = Word.add(64n, rbp0, XW.U64.from_nat(8n))
  +hal_r8: St.Aligned8(r8) = Ct.aligned8.add(rbp0, XW.U64.from_nat(8n), hal0, ({==}, ({==}, {==})))
  +hlt_r8: {XW.U64.lt_u(rbp0, r8) == True{} : Bool} = rbp.lt_rbp8(rbp0, hr8_0, hhi0, hle0)
  +eret_same: {St.Bytes.load64(x1, r8) == St.Bytes.load64(x0, r8) : Word(64n)} =
    Op.below.load64_gt(x0, x1, rbp0, r8, hal_r8, hlt_r8, hb)
  +hc0: Wd.CallMemEq(x0, x1, rbp0) = Wd.call_mem.of_below(x0, x1, rbp0, hb)
  callers.below_rbp.go(sw, x0, x1, wc, rbp0, tw0, hal0, hhi0, hle0, hr8_0, hb, erbp_same, hlt_r8, eret_same, hc0, cs)

def CalleeFrame(+s: Sl.Slot, +n: Nu.Nums, +args: Vals()) -> Ex.Wasm.Frame:
  +b = Sl.Slot.body(s)
  Ex.Wasm.Frame{C.As.code(Lo.Low.code(Wd.Body.xs(b), n), Nil{}), Nil{}, 1n, Nil{},
    K.app(Sx.Wasm.Value, args, Ex.Wasm.defaults(F.Locals.types(Wd.Body.ls(b))))}

def SlotBodyInv(+s: Sl.Slot, +n: Nu.Nums, +cn: V.Cn) -> Data:
  +b = Sl.Slot.body(s)
  +ctx = Wd.Body.ctx(b)
  K.P2({Sl.Body.ps_ok(b) == True{} : Bool},
  K.P2({Mv.Fn.valid(Lo.Low.fn(b, n), cn) == True{} : Bool},
  K.P2({Wd.DefInit(Wd.Body.xs(b), Wd.Slot.init_mask(s)) == True{} : Bool},
  K.P2({Wd.CallArityOk(Wd.Body.xs(b), n, cn) == True{} : Bool},
  K.P2({H.carry(Op.Ctx.m(ctx), Op.Ctx.sp(ctx)) == False{} : Bool},
  K.P2({U32.is_lt(U32.add(Op.Ctx.m(ctx), Op.Ctx.sp(ctx)), 4294967294) == True{} : Bool},
  K.P2({U32.is_lt(Op.Ctx.m(ctx), 4294967294) == True{} : Bool},
       {U32.to_nat(Op.Ctx.m(ctx)) == Nat.add(U32.to_nat(Ob.Body.arity(Wd.Body.t(b))), Mv.Locals.count(Wd.Body.ls(b))) : Nat})))))))

def slot.inv_unpack(s: Sl.Slot, +n: Nu.Nums, +cn: V.Cn,
  hne: Bool.pick(Data, slot.is_empty(s), Empty, Unit),
  hi: Wd.SlotInv(s, n, cn)) -> SlotBodyInv(s, n, cn):
  match s hne hi:
    case Sl.Slot.empty{} e _: Empty.absurd(SlotBodyInv(Sl.Slot.empty{}, n, cn), e)
    case Sl.Slot.fun{_} _ h: h
    case Sl.Slot.alloc{} _ h: h
    case Sl.Slot.run{} _ h: h
    case Sl.Slot.save{} _ h: h
    case Sl.Slot.load{} _ h: h

def slot.code_eq_body(s: Sl.Slot, +n: Nu.Nums, hne: Bool.pick(Data, slot.is_empty(s), Empty, Unit)) ->
  {Wd.Slot.code(s, n) == Xe.Body.bytes(Sl.Slot.body(s), n, Nil{}) : Bs()}:
  match s hne:
    case Sl.Slot.empty{} e: Empty.absurd({Wd.Slot.code(Sl.Slot.empty{}, n) == Xe.Body.bytes(Sl.Slot.body(Sl.Slot.empty{}), n, Nil{}) : Bs()}, e)
    case Sl.Slot.fun{_} _: {==}
    case Sl.Slot.alloc{} _: {==}
    case Sl.Slot.run{} _: {==}
    case Sl.Slot.save{} _: {==}
    case Sl.Slot.load{} _: {==}

def prol_over_steps.le.if(gt8: Bool, +over_vs: Vals()) ->
  {Nat.is_le(Bool.pick(Nat, gt8, Nat.add(3n, Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))), 0n), Nat.add(3n, Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs)))) == True{} : Bool}:
  match gt8:
    case True{}: K.le.refl(Nat.add(3n, Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))
    case False{}: nat.le.zero(Nat.add(3n, Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))

def prol_over_steps.le(p: U32, +over_vs: Vals()) ->
  {Nat.is_le(Ca.ProlOverSteps(p, over_vs), Nat.add(3n, Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs)))) == True{} : Bool}:
  prol_over_steps.le.if(U32.is_lt(8, p), over_vs)

def nat.add4_3_rearr(+a: Nat, +b: Nat) ->
  {Nat.add(4n, Nat.add(a, Nat.add(3n, b))) == Nat.add(7n, Nat.add(a, b)) : Nat}:
  Equal.trans(Nat, Nat.add(4n, Nat.add(a, Nat.add(3n, b))), Nat.add(4n, Nat.add(3n, Nat.add(a, b))), Nat.add(7n, Nat.add(a, b)),
    Equal.cong(Nat, Nat, z => Nat.add(4n, z), Nat.add(a, Nat.add(3n, b)), Nat.add(3n, Nat.add(a, b)),
      Equal.trans(Nat, Nat.add(a, Nat.add(3n, b)), Nat.add(Nat.add(a, 3n), b), Nat.add(3n, Nat.add(a, b)),
        Equal.sym(Nat, Nat.add(Nat.add(a, 3n), b), Nat.add(a, Nat.add(3n, b)), K.add.assoc(a, 3n, b)),
        Equal.trans(Nat, Nat.add(Nat.add(a, 3n), b), Nat.add(Nat.add(3n, a), b), Nat.add(3n, Nat.add(a, b)),
          Equal.cong(Nat, Nat, z => Nat.add(z, b), Nat.add(a, 3n), Nat.add(3n, a), K.add.comm(a, 3n)),
          K.add.assoc(3n, a, b)))),
    Equal.sym(Nat, Nat.add(7n, Nat.add(a, b)), Nat.add(4n, Nat.add(3n, Nat.add(a, b))), K.add.assoc(4n, 3n, Nat.add(a, b))))

type EnterOk<+sw: SimWorld, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Sl.Slot, +reg_vs: Vals(), +over_vs: Vals(), +tw: Bool> is Data:
  EnterOk.empty{
    es: {s == Sl.Slot.empty{} : Sl.Slot},
    hc: Mc.CodeSpan([Sd.Byte.from_u32(15), Sd.Byte.from_u32(11)],
      SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs))}

  EnterOk.body{
    k: Nat, rs2: XE.Regs, xb2: XM.Bytes,
    m: U32, peak0: U32, xs: List<&2, Em.Instr>, locs: Vals(), mask: Wd.InitMask, tout: T.Out,
    hk_ge3: {Nat.is_ge(k, 3n) == True{} : Bool},
    hk_le: {Nat.is_le(k, Nat.add(7n, Nat.add(List.length(&2, Sx.Wasm.Value, reg_vs), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))) == True{} : Bool},
    hs: XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits)),
    hbelow: Op.BelowEq(xb, xb2, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))),
    erbp_mem: {St.Bytes.load64(xb2, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))) == XE.Regs.get(rs, 5) : Word(64n)},
    ecal: {CalleeFrame(s, SimWorld.n(sw), K.app(Sx.Wasm.Value, reg_vs, over_vs)) ==
           Ex.Wasm.Frame{C.As.code(Lo.Low.code(xs, SimWorld.n(sw)), Nil{}), Nil{}, 1n, Nil{}, locs} : Ex.Wasm.Frame},
    hfs: Op.FrameStack(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)),
           Iv.SlotAddr(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(peak0)})),
           Ob.Ctx{m, Ob.Spills.of(peak0)}),
    hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
    hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
    hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
    hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
    hp_reg: Iv.PinnedRegs(rs2,
              Iv.SlotAddr(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(peak0)})),
              Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))),
    hlm: Wd.LocalsMatch(xb2, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), locs, mask, 0),
    hfl: Op.LocalsFit(0, locs, m),
    hloc_t: Xs.AllTyped(locs, tw),
    hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
    hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
    hpk_ge: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(xs, Ob.Depth{0, 0, 0})), peak0) == True{} : Bool},
    htyp: {T.As.typed(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nil{}) == Some{tout} : Maybe<&2, T.Out>},
    hseen: {T.As.seen(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
    hdef: {Wd.DefInit(xs, mask) == True{} : Bool},
    hca: {Wd.CallArityOk(xs, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
    hc: Mc.CodeSpan(Xe.Code.bytes(xs, Ob.Ctx{m, Ob.Spills.of(peak0)}, 0, SimWorld.n(sw), Xe.Pure.bytes(o => Ob.X.epilogue(o), Nil{})),
      SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs2)),
    hret: OutMatches(tout, [tw])}

def sim.enter_slot.body.finish(+sw: SimWorld, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Sl.Slot, +t: U32, +ls: Maybe<&2, U32>, +xs: List<&2, Em.Instr>, +reg_vs: Vals(), +over_vs: Vals(), +tw: Bool,
  +p: U32, +m: U32, +peak0: U32, +t_init: U32, +tout: T.Out,
  +ebody: {Sl.Slot.body(s) == Em.Body{t, ls, xs} : Em.Body},
  +ep_ar: {Ob.Body.arity(t) == p : U32},
  +em_eq: {Ob.Locals.total(p, ls) == m : U32},
  +epk_eq: {Ob.Depth.peak(Ob.Code.depth(xs, Ob.Depth{0, 0, 0})) == peak0 : U32},
  +emask: {Wd.Slot.init_mask(s) == Wd.InitMask{p, t_init, False{}, False{}} : Wd.InitMask},
  +er12: {XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)},
  +er13: {XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hal_sp: St.Aligned8(XE.Regs.get(rs, 4)),
  +hhi_rbp1: {U32.is_ge(St.Hi(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))), 28681) == True{} : Bool},
  +hle_rbp1: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), XEl.Stack.rsp()) == True{} : Bool},
  +hargs_len: {List.length(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, reg_vs, over_vs)) == U32.to_nat(p) : Nat},
  hargs_t: Xs.AllTyped(K.app(Sx.Wasm.Value, reg_vs, over_vs), tw),
  +hfine: {Mv.Locals.fine(ls, tw) == True{} : Bool},
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +em_len: {U32.to_nat(m) == Nat.add(U32.to_nat(p), Mv.Locals.count(ls)) : Nat},
  +htyp: {T.As.typed(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nil{}) == Some{tout} : Maybe<&2, T.Out>},
  +hret: OutMatches(tout, [tw]),
  +hseen: {T.As.seen(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(xs, Wd.Slot.init_mask(s)) == True{} : Bool},
  +hca: {Wd.CallArityOk(xs, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc_body: Mc.CodeSpan(Xe.Code.bytes(xs, Ob.Ctx{m, Ob.Spills.of(peak0)}, 0, SimWorld.n(sw), Xe.Pure.bytes(o => Ob.X.epilogue(o), Nil{})),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Out.prologue(p, Ob.Ctx{m, Ob.Spills.of(peak0)}, o), Xe.pure.prologue(p, Ob.Ctx{m, Ob.Spills.of(peak0)})))))),
  qp: Ca.PrologueOk(e, rs, xb, bits, p, Ob.Ctx{m, Ob.Spills.of(peak0)}, reg_vs, over_vs)) ->
  EnterOk<sw, e, rs, xb, bits, s, reg_vs, over_vs, tw>:
  (+k, (+rs2, (+xb2, (hk_ge3, (hk_le0, (hs, (+erip2, (erbp2, (ersp2, (er12_2, (er13_2, (er14_2, (er15_2, (hbelow, (erbp_mem, hloc_rel))))))))))))))) = qp
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +rbp1 = Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))
  +args = K.app(Sx.Wasm.Value, reg_vs, over_vs)
  +extra = Ex.Wasm.defaults(F.Locals.types(ls))
  +locs = K.app(Sx.Wasm.Value, args, extra)
  +nr = List.length(&2, Sx.Wasm.Value, reg_vs)
  +no = List.length(&2, Sx.Wasm.Value, over_vs)
  +hk_le: {Nat.is_le(k, Nat.add(7n, Nat.add(nr, Nat.mul(6n, no)))) == True{} : Bool} =
    K.le.trans(k, Nat.add(4n, Nat.add(nr, Ca.ProlOverSteps(p, over_vs))), Nat.add(7n, Nat.add(nr, Nat.mul(6n, no))), hk_le0,
      (%nat.add4_3_rearr(nr, Nat.mul(6n, no)) : {Nat.is_le(Nat.add(4n, Nat.add(nr, Ca.ProlOverSteps(p, over_vs))), _) == True{} : Bool};
       Ca.nat.le.add_both(4n, 4n, Nat.add(nr, Ca.ProlOverSteps(p, over_vs)), Nat.add(nr, Nat.add(3n, Nat.mul(6n, no))), {==},
         Ca.nat.le.add_both(nr, nr, Ca.ProlOverSteps(p, over_vs), Nat.add(3n, Nat.mul(6n, no)), K.le.refl(nr), prol_over_steps.le(p, over_vs)))))
  +hal_rbp1: St.Aligned8(rbp1) = Ct.aligned8.sub(XE.Regs.get(rs, 4), XW.U64.from_nat(8n), hal_sp, ({==}, ({==}, {==})))
  +hfs: Op.FrameStack(rbp1, Iv.SlotAddr(rbp1, Ob.Frame.slots(ctx)), ctx) = (hal_rbp1, (hhi_rbp1, (hle_rbp1, {==})))
  +hp_reg: Iv.PinnedRegs(rs2, Iv.SlotAddr(rbp1, Ob.Frame.slots(ctx)), rbp1) =
    (ersp2, (erbp2,
      (Equal.trans(Word(64n), XE.Regs.get(rs2, 12), XE.Regs.get(rs, 12), St.Heap.va(), er12_2, er12),
      (Equal.trans(Word(64n), XE.Regs.get(rs2, 13), XE.Regs.get(rs, 13), St.Flat.va(), er13_2, er13),
      (Equal.trans(Word(64n), XE.Regs.get(rs2, 14), XE.Regs.get(rs, 14), St.FnTab.va(), er14_2, er14),
       Equal.trans(Word(64n), XE.Regs.get(rs2, 15), XE.Regs.get(rs, 15), St.Data.va(), er15_2, er15))))))
  +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat} =
    Equal.trans(Nat, List.length(&2, Sx.Wasm.Value, locs), Nat.add(List.length(&2, Sx.Wasm.Value, args), List.length(&2, Sx.Wasm.Value, extra)), U32.to_nat(m),
      K.len.app(Sx.Wasm.Value, args, extra),
      Equal.trans(Nat, Nat.add(List.length(&2, Sx.Wasm.Value, args), List.length(&2, Sx.Wasm.Value, extra)), Nat.add(U32.to_nat(p), Mv.Locals.count(ls)), U32.to_nat(m),
        Equal.trans(Nat, Nat.add(List.length(&2, Sx.Wasm.Value, args), List.length(&2, Sx.Wasm.Value, extra)), Nat.add(U32.to_nat(p), List.length(&2, Sx.Wasm.Value, extra)), Nat.add(U32.to_nat(p), Mv.Locals.count(ls)),
          Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, Sx.Wasm.Value, extra)), List.length(&2, Sx.Wasm.Value, args), U32.to_nat(p), hargs_len),
          Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(p), z), List.length(&2, Sx.Wasm.Value, extra), Mv.Locals.count(ls), defaults.len(ls))),
        Equal.sym(Nat, U32.to_nat(m), Nat.add(U32.to_nat(p), Mv.Locals.count(ls)), em_len)))
  +hfl: Op.LocalsFit(0, locs, m) =
    locals_fit.of_u32(locs, 0, m, m, Op.u32.lt_trans(m, 4294967294, 4294967295, hm, {==}), u32.fits.carry_u32(0, m, Ca.u32.to_nat.fits32(m)),
      (%Equal.sym(U32, U32.add(0, m), m, Ca.u32.zero_add(m)) : {U32.is_le(_, m) == True{} : Bool}; Op.u32.le.refl(m)), hloc_len)
  +hloc_t: Xs.AllTyped(locs, tw) = all_typed.app(args, extra, tw, hargs_t, defaults.all_typed(ls, tw, hfine))
  +hlm_m: Wd.LocalsMatch(xb2, rbp1, locs, Wd.InitMask{p, t_init, False{}, False{}}, 0) =
    Wd.locals_match.entry(xb2, rbp1, args, extra, p, t_init, 0, m, Op.u32.lt_trans(m, 4294967294, 4294967295, hm, {==}),
      Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, args), U32.to_nat(p), hargs_len), hfl, hloc_rel)
  +hlm: Wd.LocalsMatch(xb2, rbp1, locs, Wd.Slot.init_mask(s), 0) =
    (%Equal.sym(Wd.InitMask, Wd.Slot.init_mask(s), Wd.InitMask{p, t_init, False{}, False{}}, emask) : Wd.LocalsMatch(xb2, rbp1, locs, _, 0); hlm_m)
  +hp_le_m: {U32.is_le(p, m) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_le(p, m), Nat.is_le(U32.to_nat(p), U32.to_nat(m)), Wd.u32.le.to_nat_eq(p, m)) : {_ == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(m), Nat.add(U32.to_nat(p), Mv.Locals.count(ls)), em_len) : {Nat.is_le(U32.to_nat(p), _) == True{} : Bool};
     K.le.add(U32.to_nat(p), Mv.Locals.count(ls)))
  +hmn_le: {U32.is_le(Wd.InitMask.n(Wd.Slot.init_mask(s)), m) == True{} : Bool} =
    (%Equal.sym(Wd.InitMask, Wd.Slot.init_mask(s), Wd.InitMask{p, t_init, False{}, False{}}, emask) : {U32.is_le(Wd.InitMask.n(_), m) == True{} : Bool}; hp_le_m)
  +hpk_ge: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(xs, Ob.Depth{0, 0, 0})), peak0) == True{} : Bool} =
    (%Equal.sym(U32, Ob.Depth.peak(Ob.Code.depth(xs, Ob.Depth{0, 0, 0})), peak0, epk_eq) : {U32.is_le(_, peak0) == True{} : Bool}; Op.u32.le.refl(peak0))
  +bs_p = Xe.pure.bs(o => Ob.Out.prologue(p, ctx, o), Xe.pure.prologue(p, ctx))
  +hc2: Mc.CodeSpan(Xe.Code.bytes(xs, ctx, 0, SimWorld.n(sw), Xe.Pure.bytes(o => Ob.X.epilogue(o), Nil{})),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs2)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_p))), erip2) :
      Mc.CodeSpan(Xe.Code.bytes(xs, ctx, 0, SimWorld.n(sw), Xe.Pure.bytes(o => Ob.X.epilogue(o), Nil{})), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), _); hc_body)
  +ecal: {CalleeFrame(s, SimWorld.n(sw), args) == Ex.Wasm.Frame{C.As.code(Lo.Low.code(xs, SimWorld.n(sw)), Nil{}), Nil{}, 1n, Nil{}, locs} : Ex.Wasm.Frame} =
    (%Equal.sym(Em.Body, Sl.Slot.body(s), Em.Body{t, ls, xs}, ebody) :
      {Ex.Wasm.Frame{C.As.code(Lo.Low.code(Wd.Body.xs(_), SimWorld.n(sw)), Nil{}), Nil{}, 1n, Nil{}, K.app(Sx.Wasm.Value, args, Ex.Wasm.defaults(F.Locals.types(Wd.Body.ls(_))))} ==
       Ex.Wasm.Frame{C.As.code(Lo.Low.code(xs, SimWorld.n(sw)), Nil{}), Nil{}, 1n, Nil{}, locs} : Ex.Wasm.Frame}; {==})
  EnterOk.body{k, rs2, xb2, m, peak0, xs, locs, Wd.Slot.init_mask(s), tout,
    hk_ge3, hk_le, hs, hbelow, erbp_mem, ecal, hfs, hnc, hlt, hm, hpk_lt, hp_reg,
    hlm, hfl, hloc_t, hloc_len, hmn_le, hpk_ge, htyp, hseen, hdef, hca, hc2, hret}

def sim.enter_slot.body.unpacked(+sw: SimWorld, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +s: Sl.Slot, +t: U32, +ls: Maybe<&2, U32>, +xs: List<&2, Em.Instr>, +reg_vs: Vals(), +over_vs: Vals(), +p_ar: U32, +tw: Bool,
  +hne: Bool.pick(Data, slot.is_empty(s), Empty, Unit),
  +ebody: {Sl.Slot.body(s) == Em.Body{t, ls, xs} : Em.Body},
  +ht_cal: {V.Cn.type(SimWorld.cn(sw), t) == Some{It.Ty{U32.to_nat(p_ar), tw}} : Maybe<&2, It.Ty>},
  +er12: {XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)},
  +er13: {XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hal_sp: St.Aligned8(XE.Regs.get(rs, 4)),
  +hhi_rbp1: {U32.is_ge(St.Hi(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))), 28681) == True{} : Bool},
  +hle_rbp1: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), XEl.Stack.rsp()) == True{} : Bool},
  +hargs_len: {List.length(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, reg_vs, over_vs)) == U32.to_nat(p_ar) : Nat},
  +erlen: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(p_ar, 8)) : Nat},
  +eolen: Bool.pick(Data, U32.is_lt(8, p_ar), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(p_ar, 8)) : Nat}, {over_vs == Nil{} : Vals()}),
  +erlen8: Bool.pick(Data, U32.is_lt(8, p_ar), {U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs)) == 8 : U32}, Unit),
  +hreg_fit: Op.LocalsFit(0, reg_vs, 8),
  hreg: Ca.RegArgs(rs, 0, reg_vs),
  hov_loc: Op.LocalsFit(8, over_vs, 4294967294),
  hov_fit: Ca.OverFit(128, over_vs),
  hov: Ca.OverArgs(xb, 128, over_vs),
  hargs_t: Xs.AllTyped(K.app(Sx.Wasm.Value, reg_vs, over_vs), tw),
  +hps: {Sl.Body.ps_ok(Em.Body{t, ls, xs}) == True{} : Bool},
  +hval: {Mv.Fn.valid(Lo.Low.fn(Em.Body{t, ls, xs}, SimWorld.n(sw)), SimWorld.cn(sw)) == True{} : Bool},
  +hdef: {Wd.DefInit(xs, Wd.Slot.init_mask(s)) == True{} : Bool},
  +hca: {Wd.CallArityOk(xs, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hnc: {H.carry(Ob.Locals.total(Ob.Body.arity(t), ls), Ob.Spills.of(Ob.Depth.peak(Ob.Code.depth(xs, Ob.Depth{0, 0, 0})))) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(Ob.Locals.total(Ob.Body.arity(t), ls), Ob.Spills.of(Ob.Depth.peak(Ob.Code.depth(xs, Ob.Depth{0, 0, 0})))), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(Ob.Locals.total(Ob.Body.arity(t), ls), 4294967294) == True{} : Bool},
  +em_len: {U32.to_nat(Ob.Locals.total(Ob.Body.arity(t), ls)) == Nat.add(U32.to_nat(Ob.Body.arity(t)), Mv.Locals.count(ls)) : Nat},
  +hc_slot: Mc.CodeSpan(Xe.Body.bytes(Em.Body{t, ls, xs}, SimWorld.n(sw), Nil{}),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  +senv: SimEnv<sw, e, xb, ws>,
  ptout: Sigma<&2, &2, T.Out, o => K.P2({T.As.typed(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nil{}) == Some{o} : Maybe<&2, T.Out>}, OutMatches(o, [tw]))>,
  pmask: Sigma<&2, &2, U32, ti => {Wd.Slot.init_mask(s) == Wd.InitMask{Ob.Body.arity(t), ti, False{}, False{}} : Wd.InitMask}>,
  +ep_eq: {p_ar == Ob.Body.arity(t) : U32},
  +hfine: {Mv.Locals.fine(ls, tw) == True{} : Bool},
  +hseen: {T.As.seen(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(Ob.Locals.total(Ob.Body.arity(t), ls))) == True{} : Bool},
  +hbss: {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  +hw: {Nat.is_le(SimWorld.w(sw), Nt.Fun.limit()) == True{} : Bool}) ->
  EnterOk<sw, e, rs, xb, bits, s, reg_vs, over_vs, tw>:
  (+tout, (+htyp, hret)) = ptout
  (+t_init, emask) = pmask
  +p = Ob.Body.arity(t)
  +m = Ob.Locals.total(p, ls)
  +peak0 = Ob.Depth.peak(Ob.Code.depth(xs, Ob.Depth{0, 0, 0}))
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool} =
    body.peak_lt2g(Em.Body{t, ls, xs}, SimWorld.n(sw), SimWorld.cn(sw), tw, tout, hps, htyp, hca)
  +body_tail = Xe.Code.bytes(xs, ctx, 0, SimWorld.n(sw), Xe.Pure.bytes(o => Ob.X.epilogue(o), Nil{}))
  +hc_prol_sw = Xs.code_span.pure.fst(o => Ob.Out.prologue(p, ctx, o), Xe.pure.prologue(p, ctx), body_tail,
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs), hc_slot)
  +hc_body = Xs.code_span.pure.snd(o => Ob.Out.prologue(p, ctx, o), Xe.pure.prologue(p, ctx), body_tail,
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs), hc_slot)
  +hc_prol_e = sim.code_span.to_env(sw, e, xb, ws, Xe.pure.bs(o => Ob.Out.prologue(p, ctx, o), Xe.pure.prologue(p, ctx)), XE.Regs.rip(rs), senv, hc_prol_sw)
  +hcs_e = sim_env.code_same_env(sw, e, xb, ws, senv)
  +erlen_p: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(p, 8)) : Nat} =
    (%ep_eq : {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(_, 8)) : Nat}; erlen)
  +eolen_p: Bool.pick(Data, U32.is_lt(8, p), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(p, 8)) : Nat}, {over_vs == Nil{} : Vals()}) =
    (%ep_eq : Bool.pick(Data, U32.is_lt(8, _), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(_, 8)) : Nat}, {over_vs == Nil{} : Vals()}); eolen)
  +erlen8_p: Bool.pick(Data, U32.is_lt(8, p), {U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs)) == 8 : U32}, Unit) =
    (%ep_eq : Bool.pick(Data, U32.is_lt(8, _), {U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs)) == 8 : U32}, Unit); erlen8)
  +hargs_len_p: {List.length(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, reg_vs, over_vs)) == U32.to_nat(p) : Nat} =
    (%ep_eq : {List.length(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, reg_vs, over_vs)) == U32.to_nat(_) : Nat}; hargs_len)
  +qp = Ca.step.prologue(e, rs, xb, bits, p, ctx, reg_vs, over_vs, er15, hal_sp, hhi_rbp1, hle_rbp1, hbss,
    erlen_p, eolen_p, erlen8_p, hreg_fit, hreg, hov_loc, hov_fit, hov, hcs_e, hc_prol_e)
  sim.enter_slot.body.finish(sw, e, rs, xb, bits, s, t, ls, xs, reg_vs, over_vs, tw, p, m, peak0, t_init, tout,
    ebody, {==}, {==}, {==}, emask, er12, er13, er14, er15, hal_sp, hhi_rbp1, hle_rbp1,
    hargs_len_p, hargs_t, hfine, hnc, hlt, hm, hpk_lt, em_len, htyp, hret, hseen, hdef, hca, hc_body, qp)

def sim_env.fn_world(+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store,
  senv: SimEnv<sw, e, xb, ws>) ->
  Wd.FnWorld(e, xb, SimWorld.ss(sw), SimWorld.n(sw), SimWorld.w(sw), SimWorld.a(sw), SimWorld.r(sw), SimWorld.ns(sw)):
  match senv:
    case SimEnv{_, _, _, _, _, _, hfw, _, _, _, _, _}: hfw

def sim_env.hw(+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store,
  senv: SimEnv<sw, e, xb, ws>) -> {Nat.is_le(SimWorld.w(sw), Nt.Fun.limit()) == True{} : Bool}:
  match senv:
    case SimEnv{_, _, _, _, _, _, (_, (hw, _)), _, _, _, _, _}: hw

def sim_env.hbss(+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store,
  senv: SimEnv<sw, e, xb, ws>) -> {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool}:
  match senv:
    case SimEnv{_, _, _, _, _, _, (_, (_, (hbss, _))), _, _, _, _, _}: hbss

def sim.enter_slot.body.go(+sw: SimWorld, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +s: Sl.Slot, +t: U32, +ls: Maybe<&2, U32>, +xs: List<&2, Em.Instr>, +reg_vs: Vals(), +over_vs: Vals(), +p_ar: U32, +tw: Bool,
  +hne: Bool.pick(Data, slot.is_empty(s), Empty, Unit),
  +eb0: {Sl.Slot.body(s) == Em.Body{t, ls, xs} : Em.Body},
  +ht0: {V.Cn.type(SimWorld.cn(sw), t) == Some{It.Ty{U32.to_nat(p_ar), tw}} : Maybe<&2, It.Ty>},
  +er12: {XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)},
  +er13: {XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hal_sp: St.Aligned8(XE.Regs.get(rs, 4)),
  +hhi_rbp1: {U32.is_ge(St.Hi(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))), 28681) == True{} : Bool},
  +hle_rbp1: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), XEl.Stack.rsp()) == True{} : Bool},
  +hargs_len: {List.length(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, reg_vs, over_vs)) == U32.to_nat(p_ar) : Nat},
  +erlen: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(p_ar, 8)) : Nat},
  +eolen: Bool.pick(Data, U32.is_lt(8, p_ar), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(p_ar, 8)) : Nat}, {over_vs == Nil{} : Vals()}),
  +erlen8: Bool.pick(Data, U32.is_lt(8, p_ar), {U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs)) == 8 : U32}, Unit),
  +hreg_fit: Op.LocalsFit(0, reg_vs, 8),
  hreg: Ca.RegArgs(rs, 0, reg_vs),
  hov_loc: Op.LocalsFit(8, over_vs, 4294967294),
  hov_fit: Ca.OverFit(128, over_vs),
  hov: Ca.OverArgs(xb, 128, over_vs),
  hargs_t: Xs.AllTyped(K.app(Sx.Wasm.Value, reg_vs, over_vs), tw),
  hinv_b: K.P2({Sl.Body.ps_ok(Em.Body{t, ls, xs}) == True{} : Bool},
          K.P2({Mv.Fn.valid(Lo.Low.fn(Em.Body{t, ls, xs}, SimWorld.n(sw)), SimWorld.cn(sw)) == True{} : Bool},
          K.P2({Wd.DefInit(xs, Wd.Slot.init_mask(s)) == True{} : Bool},
          K.P2({Wd.CallArityOk(xs, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
          K.P2({H.carry(Op.Ctx.m(Wd.Body.ctx(Em.Body{t, ls, xs})), Op.Ctx.sp(Wd.Body.ctx(Em.Body{t, ls, xs}))) == False{} : Bool},
          K.P2({U32.is_lt(U32.add(Op.Ctx.m(Wd.Body.ctx(Em.Body{t, ls, xs})), Op.Ctx.sp(Wd.Body.ctx(Em.Body{t, ls, xs}))), 4294967294) == True{} : Bool},
          K.P2({U32.is_lt(Op.Ctx.m(Wd.Body.ctx(Em.Body{t, ls, xs})), 4294967294) == True{} : Bool},
               {U32.to_nat(Op.Ctx.m(Wd.Body.ctx(Em.Body{t, ls, xs}))) == Nat.add(U32.to_nat(Ob.Body.arity(t)), Mv.Locals.count(ls)) : Nat}))))))),
  +hc_slot: Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  +senv: SimEnv<sw, e, xb, ws>) ->
  EnterOk<sw, e, rs, xb, bits, s, reg_vs, over_vs, tw>:
  (+hps, (+hval, (+hdef, (+hca, (+hnc, (+hlt, (+hm, em_len0))))))) = hinv_b
  +em_len: {U32.to_nat(Ob.Locals.total(Ob.Body.arity(t), ls)) == Nat.add(U32.to_nat(Ob.Body.arity(t)), Mv.Locals.count(ls)) : Nat} = em_len0
  +hw = sim_env.hw(sw, e, xb, ws, senv)
  +hbss = sim_env.hbss(sw, e, xb, ws, senv)
  +ht_get: {List.get(&2, It.Ty, Mp.Types(SimWorld.w(sw)), U32.to_nat(t)) == Some{It.Ty{U32.to_nat(p_ar), tw}} : Maybe<&2, It.Ty>} =
    Equal.trans(Maybe<&2, It.Ty>, List.get(&2, It.Ty, Mp.Types(SimWorld.w(sw)), U32.to_nat(t)), Vd.Wasm.at(It.Ty, Mp.Types(SimWorld.w(sw)), t), Some{It.Ty{U32.to_nat(p_ar), tw}},
      Equal.sym(Maybe<&2, It.Ty>, Vd.Wasm.at(It.Ty, Mp.Types(SimWorld.w(sw)), t), List.get(&2, It.Ty, Mp.Types(SimWorld.w(sw)), U32.to_nat(t)), vat.get(It.Ty, Mp.Types(SimWorld.w(sw)), t)), ht0)
  +hmp = mp_types.get(SimWorld.w(sw), t, U32.to_nat(p_ar), tw, hw, ht_get)
  +ep_nat: {U32.to_nat(p_ar) == U32.to_nat(Ob.Body.arity(t)) : Nat} =
    K.p2.fst({U32.to_nat(p_ar) == U32.to_nat(Ob.Body.arity(t)) : Nat},
      K.P2({Nat.is_le(U32.to_nat(p_ar), 2n+SimWorld.w(sw)) == True{} : Bool}, {U32.is_lt(Ob.Body.arity(t), 4294967295) == True{} : Bool}),
      K.p2.snd({Nat.is_lt(U32.to_nat(t), 2n+SimWorld.w(sw)) == True{} : Bool},
        K.P2({U32.to_nat(p_ar) == U32.to_nat(Ob.Body.arity(t)) : Nat},
        K.P2({Nat.is_le(U32.to_nat(p_ar), 2n+SimWorld.w(sw)) == True{} : Bool}, {U32.is_lt(Ob.Body.arity(t), 4294967295) == True{} : Bool})), hmp))
  +ep_eq: {p_ar == Ob.Body.arity(t) : U32} = Ca.u32.to_nat.inj(p_ar, Ob.Body.arity(t), ep_nat)
  +hsig: {Bool.and(Mv.Locals.fine(ls, tw), Mv.Code.valid(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nat.add(U32.to_nat(p_ar), Mv.Locals.count(ls)))) == True{} : Bool} =
    (%ht0 : {Mv.Sig.valid(_, ls, Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw)) == True{} : Bool}; hval)
  +hfine: {Mv.Locals.fine(ls, tw) == True{} : Bool} =
    K.and.l(Mv.Locals.fine(ls, tw), Mv.Code.valid(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nat.add(U32.to_nat(p_ar), Mv.Locals.count(ls))), hsig)
  +hcv: {Bool.and(T.Ends.one(T.As.typed(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nil{}), tw), T.As.seen(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), Nat.add(U32.to_nat(p_ar), Mv.Locals.count(ls)))) == True{} : Bool} =
    K.and.r(Mv.Locals.fine(ls, tw), Mv.Code.valid(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nat.add(U32.to_nat(p_ar), Mv.Locals.count(ls))), hsig)
  +hend: {T.Ends.one(T.As.typed(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nil{}), tw) == True{} : Bool} =
    K.and.l(T.Ends.one(T.As.typed(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nil{}), tw), T.As.seen(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), Nat.add(U32.to_nat(p_ar), Mv.Locals.count(ls))), hcv)
  +hseen0: {T.As.seen(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), Nat.add(U32.to_nat(p_ar), Mv.Locals.count(ls))) == True{} : Bool} =
    K.and.r(T.Ends.one(T.As.typed(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nil{}), tw), T.As.seen(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), Nat.add(U32.to_nat(p_ar), Mv.Locals.count(ls))), hcv)
  +em_sum: {Nat.add(U32.to_nat(p_ar), Mv.Locals.count(ls)) == U32.to_nat(Ob.Locals.total(Ob.Body.arity(t), ls)) : Nat} =
    Equal.trans(Nat, Nat.add(U32.to_nat(p_ar), Mv.Locals.count(ls)), Nat.add(U32.to_nat(Ob.Body.arity(t)), Mv.Locals.count(ls)), U32.to_nat(Ob.Locals.total(Ob.Body.arity(t), ls)),
      Equal.cong(Nat, Nat, z => Nat.add(z, Mv.Locals.count(ls)), U32.to_nat(p_ar), U32.to_nat(Ob.Body.arity(t)), ep_nat),
      Equal.sym(Nat, U32.to_nat(Ob.Locals.total(Ob.Body.arity(t), ls)), Nat.add(U32.to_nat(Ob.Body.arity(t)), Mv.Locals.count(ls)), em_len))
  +hseen: {T.As.seen(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(Ob.Locals.total(Ob.Body.arity(t), ls))) == True{} : Bool} =
    (%em_sum : {T.As.seen(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), _) == True{} : Bool}; hseen0)
  +ptout = ends_one.extract(T.As.typed(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), tw, Nil{}), tw, hend)
  +pmask_raw = slot.init_mask_shape(s, SimWorld.n(sw), SimWorld.w(sw), Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw)), SimWorld.a(sw), SimWorld.r(sw), SimWorld.ns(sw), U32.to_nat(p_ar), tw, hw, hne,
    (%Equal.sym(Em.Body, Sl.Slot.body(s), Em.Body{t, ls, xs}, eb0) : {V.Cn.type(SimWorld.cn(sw), Wd.Body.t(_)) == Some{It.Ty{U32.to_nat(p_ar), tw}} : Maybe<&2, It.Ty>}; ht0),
    (%Equal.sym(Em.Body, Sl.Slot.body(s), Em.Body{t, ls, xs}, eb0) : {Mv.Locals.fine(Wd.Body.ls(_), tw) == True{} : Bool}; hfine))
  +pmask: Sigma<&2, &2, U32, ti => {Wd.Slot.init_mask(s) == Wd.InitMask{Ob.Body.arity(t), ti, False{}, False{}} : Wd.InitMask}> =
    (%eb0 : Sigma<&2, &2, U32, ti => {Wd.Slot.init_mask(s) == Wd.InitMask{Ob.Body.arity(Wd.Body.t(_)), ti, False{}, False{}} : Wd.InitMask}>; pmask_raw)
  +hc_b: Mc.CodeSpan(Xe.Body.bytes(Em.Body{t, ls, xs}, SimWorld.n(sw), Nil{}),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)) =
    (%eb0 : Mc.CodeSpan(Xe.Body.bytes(_, SimWorld.n(sw), Nil{}), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs));
     %slot.code_eq_body(s, SimWorld.n(sw), hne) : Mc.CodeSpan(_, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)); hc_slot)
  sim.enter_slot.body.unpacked(sw, e, rs, xb, bits, ws, s, t, ls, xs, reg_vs, over_vs, p_ar, tw, hne, eb0, ht0,
    er12, er13, er14, er15, hal_sp, hhi_rbp1, hle_rbp1, hargs_len, erlen, eolen, erlen8, hreg_fit, hreg, hov_loc, hov_fit, hov, hargs_t,
    hps, hval, hdef, hca, hnc, hlt, hm, em_len, hc_b, senv, ptout, pmask, ep_eq, hfine, hseen, hbss, hw)

def sim.enter_slot.body(+sw: SimWorld, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +s: Sl.Slot, +b: Em.Body, +reg_vs: Vals(), +over_vs: Vals(), +p_ar: U32, +tw: Bool,
  +hne: Bool.pick(Data, slot.is_empty(s), Empty, Unit),
  +ebody: {Sl.Slot.body(s) == b : Em.Body},
  +ht_cal: {V.Cn.type(SimWorld.cn(sw), Wd.Body.t(b)) == Some{It.Ty{U32.to_nat(p_ar), tw}} : Maybe<&2, It.Ty>},
  +er12: {XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)},
  +er13: {XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hal_sp: St.Aligned8(XE.Regs.get(rs, 4)),
  +hhi_rbp1: {U32.is_ge(St.Hi(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))), 28681) == True{} : Bool},
  +hle_rbp1: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), XEl.Stack.rsp()) == True{} : Bool},
  +hargs_len: {List.length(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, reg_vs, over_vs)) == U32.to_nat(p_ar) : Nat},
  +erlen: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(p_ar, 8)) : Nat},
  +eolen: Bool.pick(Data, U32.is_lt(8, p_ar), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(p_ar, 8)) : Nat}, {over_vs == Nil{} : Vals()}),
  +erlen8: Bool.pick(Data, U32.is_lt(8, p_ar), {U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs)) == 8 : U32}, Unit),
  +hreg_fit: Op.LocalsFit(0, reg_vs, 8),
  hreg: Ca.RegArgs(rs, 0, reg_vs),
  hov_loc: Op.LocalsFit(8, over_vs, 4294967294),
  hov_fit: Ca.OverFit(128, over_vs),
  hov: Ca.OverArgs(xb, 128, over_vs),
  hargs_t: Xs.AllTyped(K.app(Sx.Wasm.Value, reg_vs, over_vs), tw),
  +hinv: SlotBodyInv(s, SimWorld.n(sw), SimWorld.cn(sw)),
  +hc_slot: Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  +senv: SimEnv<sw, e, xb, ws>) ->
  EnterOk<sw, e, rs, xb, bits, s, reg_vs, over_vs, tw>:
  match b ebody ht_cal:
    case Em.Body{+t, +ls, +xs} eb0 ht0:
      sim.enter_slot.body.go(sw, e, rs, xb, bits, ws, s, t, ls, xs, reg_vs, over_vs, p_ar, tw, hne, eb0, ht0,
        er12, er13, er14, er15, hal_sp, hhi_rbp1, hle_rbp1, hargs_len, erlen, eolen, erlen8, hreg_fit, hreg, hov_loc, hov_fit, hov, hargs_t,
        (%eb0 :
          K.P2({Sl.Body.ps_ok(_) == True{} : Bool},
          K.P2({Mv.Fn.valid(Lo.Low.fn(_, SimWorld.n(sw)), SimWorld.cn(sw)) == True{} : Bool},
          K.P2({Wd.DefInit(Wd.Body.xs(_), Wd.Slot.init_mask(s)) == True{} : Bool},
          K.P2({Wd.CallArityOk(Wd.Body.xs(_), SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
          K.P2({H.carry(Op.Ctx.m(Wd.Body.ctx(_)), Op.Ctx.sp(Wd.Body.ctx(_))) == False{} : Bool},
          K.P2({U32.is_lt(U32.add(Op.Ctx.m(Wd.Body.ctx(_)), Op.Ctx.sp(Wd.Body.ctx(_))), 4294967294) == True{} : Bool},
          K.P2({U32.is_lt(Op.Ctx.m(Wd.Body.ctx(_)), 4294967294) == True{} : Bool},
               {U32.to_nat(Op.Ctx.m(Wd.Body.ctx(_))) == Nat.add(U32.to_nat(Ob.Body.arity(Wd.Body.t(_))), Mv.Locals.count(Wd.Body.ls(_))) : Nat}))))))); hinv),
        hc_slot, senv)

def sim.enter_slot(+sw: SimWorld, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  s: Sl.Slot, +reg_vs: Vals(), +over_vs: Vals(), +p_ar: U32, +tw: Bool,
  +ht_cal: {V.Cn.type(SimWorld.cn(sw), Wd.Body.t(Sl.Slot.body(s))) == Some{It.Ty{U32.to_nat(p_ar), tw}} : Maybe<&2, It.Ty>},
  +er12: {XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)},
  +er13: {XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hal_sp: St.Aligned8(XE.Regs.get(rs, 4)),
  +hhi_rbp1: {U32.is_ge(St.Hi(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))), 28681) == True{} : Bool},
  +hle_rbp1: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), XEl.Stack.rsp()) == True{} : Bool},
  +hargs_len: {List.length(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, reg_vs, over_vs)) == U32.to_nat(p_ar) : Nat},
  +erlen: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(p_ar, 8)) : Nat},
  +eolen: Bool.pick(Data, U32.is_lt(8, p_ar), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(p_ar, 8)) : Nat}, {over_vs == Nil{} : Vals()}),
  +erlen8: Bool.pick(Data, U32.is_lt(8, p_ar), {U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs)) == 8 : U32}, Unit),
  +hreg_fit: Op.LocalsFit(0, reg_vs, 8),
  hreg: Ca.RegArgs(rs, 0, reg_vs),
  hov_loc: Op.LocalsFit(8, over_vs, 4294967294),
  hov_fit: Ca.OverFit(128, over_vs),
  hov: Ca.OverArgs(xb, 128, over_vs),
  hargs_t: Xs.AllTyped(K.app(Sx.Wasm.Value, reg_vs, over_vs), tw),
  +hinv: Wd.SlotInv(s, SimWorld.n(sw), SimWorld.cn(sw)),
  +hc_slot: Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  +senv: SimEnv<sw, e, xb, ws>) ->
  EnterOk<sw, e, rs, xb, bits, s, reg_vs, over_vs, tw>:
  match s ht_cal hinv hc_slot:
    case Sl.Slot.empty{} _ _ hc0:
      EnterOk.empty{{==}, hc0}
    case Sl.Slot.fun{+d} ht0 hi0 hc0:
      sim.enter_slot.body(sw, e, rs, xb, bits, ws, Sl.Slot.fun{d}, Sl.Slot.body(Sl.Slot.fun{d}), reg_vs, over_vs, p_ar, tw, Unit{}, {==}, ht0,
        er12, er13, er14, er15, hal_sp, hhi_rbp1, hle_rbp1, hargs_len, erlen, eolen, erlen8, hreg_fit, hreg, hov_loc, hov_fit, hov, hargs_t, hi0, hc0, senv)
    case Sl.Slot.alloc{} ht0 hi0 hc0:
      sim.enter_slot.body(sw, e, rs, xb, bits, ws, Sl.Slot.alloc{}, Sl.Slot.body(Sl.Slot.alloc{}), reg_vs, over_vs, p_ar, tw, Unit{}, {==}, ht0,
        er12, er13, er14, er15, hal_sp, hhi_rbp1, hle_rbp1, hargs_len, erlen, eolen, erlen8, hreg_fit, hreg, hov_loc, hov_fit, hov, hargs_t, hi0, hc0, senv)
    case Sl.Slot.run{} ht0 hi0 hc0:
      sim.enter_slot.body(sw, e, rs, xb, bits, ws, Sl.Slot.run{}, Sl.Slot.body(Sl.Slot.run{}), reg_vs, over_vs, p_ar, tw, Unit{}, {==}, ht0,
        er12, er13, er14, er15, hal_sp, hhi_rbp1, hle_rbp1, hargs_len, erlen, eolen, erlen8, hreg_fit, hreg, hov_loc, hov_fit, hov, hargs_t, hi0, hc0, senv)
    case Sl.Slot.save{} ht0 hi0 hc0:
      sim.enter_slot.body(sw, e, rs, xb, bits, ws, Sl.Slot.save{}, Sl.Slot.body(Sl.Slot.save{}), reg_vs, over_vs, p_ar, tw, Unit{}, {==}, ht0,
        er12, er13, er14, er15, hal_sp, hhi_rbp1, hle_rbp1, hargs_len, erlen, eolen, erlen8, hreg_fit, hreg, hov_loc, hov_fit, hov, hargs_t, hi0, hc0, senv)
    case Sl.Slot.load{} ht0 hi0 hc0:
      sim.enter_slot.body(sw, e, rs, xb, bits, ws, Sl.Slot.load{}, Sl.Slot.body(Sl.Slot.load{}), reg_vs, over_vs, p_ar, tw, Unit{}, {==}, ht0,
        er12, er13, er14, er15, hal_sp, hhi_rbp1, hle_rbp1, hargs_len, erlen, eolen, erlen8, hreg_fit, hreg, hov_loc, hov_fit, hov, hargs_t, hi0, hc0, senv)

# --- 3.4A: FnTab index bounds, SlotLookup, PrepArgs, and step-bound lemmas ---

def word.out_ones.true_of_k(n: Nat, a: Word(n)) -> {W.out(n, a, W.ones(n), False{}, True{}) == True{} : Bool}:
  match n a:
    case 0n WNil{}: {==}
    case 1n+p WCon{False{}, +ta}: word.out_ones.true_of_k(p, ta)
    case 1n+p WCon{True{}, +ta}: word.out_ones.true_of_k(p, ta)

def word.out_ones.false_zero(n: Nat, a: Word(n), h: {W.out(n, a, W.ones(n), False{}, False{}) == False{} : Bool}) ->
  {a == Word.zero(n) : Word(n)}:
  match n a h:
    case 0n WNil{} _: {==}
    case 1n++p WCon{False{}, +ta} h0: W.con.eq(p, False{}, ta, Word.zero(p), word.out_ones.false_zero(p, ta, h0))
    case 1n++p WCon{True{}, +ta} h0:
      K.ft({WCon{True{}, ta} == Word.zero(1n+p) : Word(1n+p)},
        Equal.trans(Bool, True{}, W.out(p, ta, W.ones(p), False{}, True{}), False{},
          Equal.sym(Bool, W.out(p, ta, W.ones(p), False{}, True{}), True{}, word.out_ones.true_of_k(p, ta)), h0))

def word.inc.of_not_full(n: Nat, w: Word(n), h: {N.full(n, w) == False{} : Bool}) ->
  {Word.inc(Nat.add(n, 1n), Sd.Word.pad(n, 1n, w)) == Sd.Word.pad(n, 1n, Word.inc(n, w)) : Word(Nat.add(n, 1n))}:
  match n w h:
    case 0n WNil{} h0: K.ft({Word.inc(1n, WCon{False{}, WNil{}}) == WCon{False{}, WNil{}} : Word(1n)}, h0)
    case 1n++p WCon{False{}, +tw} _: {==}
    case 1n++p WCon{True{}, +tw} h0:
      W.con.eq(Nat.add(p, 1n), False{}, Word.inc(Nat.add(p, 1n), Sd.Word.pad(p, 1n, tw)), Sd.Word.pad(p, 1n, Word.inc(p, tw)),
        word.inc.of_not_full(p, tw, h0))

def word.inc.of_full(n: Nat, w: Word(n), h: {N.full(n, w) == True{} : Bool}) ->
  {Word.inc(Nat.add(n, 1n), Sd.Word.pad(n, 1n, w)) == Sd.Word.cat(n, 1n, Word.zero(n), WCon{True{}, WNil{}}) : Word(Nat.add(n, 1n))}:
  match n w h:
    case 0n WNil{} _: {==}
    case 1n++p WCon{False{}, +tw} h0:
      K.ff({Word.inc(Nat.add(1n+p, 1n), Sd.Word.pad(1n+p, 1n, WCon{False{}, tw})) == Sd.Word.cat(1n+p, 1n, Word.zero(1n+p), WCon{True{}, WNil{}}) : Word(Nat.add(1n+p, 1n))}, h0)
    case 1n++p WCon{True{}, +tw} h0:
      W.con.eq(Nat.add(p, 1n), False{}, Word.inc(Nat.add(p, 1n), Sd.Word.pad(p, 1n, tw)), Sd.Word.cat(p, 1n, Word.zero(p), WCon{True{}, WNil{}}),
        word.inc.of_full(p, tw, h0))

def word.cmp.pad(+n: Nat, +m: Nat, +a: Word(n), +b: Word(n)) ->
  {Word.cmp(Nat.add(n, m), Sd.Word.pad(n, m, a), Sd.Word.pad(n, m, b)) == Word.cmp(n, a, b) : Cmp}:
  %Equal.sym(Word(Nat.add(n, m)), Sd.Word.pad(n, m, a), Sd.Word.cat(n, m, a, Word.zero(m)), W.pad.cat(n, m, a)) :
    {Word.cmp(Nat.add(n, m), _, Sd.Word.pad(n, m, b)) == Word.cmp(n, a, b) : Cmp}
  %Equal.sym(Word(Nat.add(n, m)), Sd.Word.pad(n, m, b), Sd.Word.cat(n, m, b, Word.zero(m)), W.pad.cat(n, m, b)) :
    {Word.cmp(Nat.add(n, m), Sd.Word.cat(n, m, a, Word.zero(m)), _) == Word.cmp(n, a, b) : Cmp}
  Equal.trans(Cmp,
    Word.cmp(Nat.add(n, m), Sd.Word.cat(n, m, a, Word.zero(m)), Sd.Word.cat(n, m, b, Word.zero(m))),
    W.seq(Word.cmp(m, Word.zero(m), Word.zero(m)), Word.cmp(n, a, b)),
    Word.cmp(n, a, b),
    W.cmp.cat(n, m, a, b, Word.zero(m), Word.zero(m)),
    (%Equal.sym(Cmp, Word.cmp(m, Word.zero(m), Word.zero(m)), EQ{}, W.cmp.same(m, Word.zero(m))) : {W.seq(_, Word.cmp(n, a, b)) == Word.cmp(n, a, b) : Cmp}; {==}))

def word.cmp.prepend_zero(+k: Nat, +n: Nat, +a: Word(n), +b: Word(n)) ->
  {Word.cmp(Nat.add(k, n), Sd.Word.cat(k, n, Word.zero(k), a), Sd.Word.cat(k, n, Word.zero(k), b)) == Word.cmp(n, a, b) : Cmp}:
  Equal.trans(Cmp,
    Word.cmp(Nat.add(k, n), Sd.Word.cat(k, n, Word.zero(k), a), Sd.Word.cat(k, n, Word.zero(k), b)),
    W.seq(Word.cmp(n, a, b), Word.cmp(k, Word.zero(k), Word.zero(k))),
    Word.cmp(n, a, b),
    W.cmp.cat(k, n, Word.zero(k), Word.zero(k), a, b),
    (%Equal.sym(Cmp, Word.cmp(k, Word.zero(k), Word.zero(k)), EQ{}, W.cmp.same(k, Word.zero(k))) : {W.seq(Word.cmp(n, a, b), _) == Word.cmp(n, a, b) : Cmp};
     Equal.sym(Cmp, Word.cmp(n, a, b), W.seq(Word.cmp(n, a, b), EQ{}), W.cmp.cat.nil(Word.cmp(n, a, b)))))

def pad27.lt_28(+w: Word(27n)) -> {U32.is_lt(U32{Sd.Word.pad(27n, 5n, w)}, 268435456) == True{} : Bool}:
  +hi28: Word(5n) = WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}
  +e28: {H.bits(268435456) == Sd.Word.cat(27n, 5n, Word.zero(27n), hi28) : Word(32n)} = {==}
  +ew: {Sd.Word.pad(27n, 5n, w) == Sd.Word.cat(27n, 5n, w, Word.zero(5n)) : Word(32n)} = W.pad.cat(27n, 5n, w)
  +ec: {Word.cmp(32n, Sd.Word.pad(27n, 5n, w), H.bits(268435456)) == LT{} : Cmp} =
    (%Equal.sym(Word(32n), Sd.Word.pad(27n, 5n, w), Sd.Word.cat(27n, 5n, w, Word.zero(5n)), ew) : {Word.cmp(32n, _, H.bits(268435456)) == LT{} : Cmp};
     %Equal.sym(Word(32n), H.bits(268435456), Sd.Word.cat(27n, 5n, Word.zero(27n), hi28), e28) : {Word.cmp(32n, Sd.Word.cat(27n, 5n, w, Word.zero(5n)), _) == LT{} : Cmp};
     Equal.trans(Cmp,
       Word.cmp(32n, Sd.Word.cat(27n, 5n, w, Word.zero(5n)), Sd.Word.cat(27n, 5n, Word.zero(27n), hi28)),
       W.seq(Word.cmp(5n, Word.zero(5n), hi28), Word.cmp(27n, w, Word.zero(27n))), LT{},
       W.cmp.cat(27n, 5n, w, Word.zero(27n), Word.zero(5n), hi28), {==}))
  %Equal.sym(Cmp, Word.cmp(32n, Sd.Word.pad(27n, 5n, w), H.bits(268435456)), LT{}, ec) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

def pad31.add16(+w: Word(27n), hnf: {N.full(27n, w) == False{} : Bool}) ->
  {U32.add(U32{Sd.Word.pad(31n, 1n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}})}, 8) ==
   U32{Sd.Word.pad(31n, 1n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.inc(27n, w)}}}})} : U32}:
  +e1: {Word.adc(28n, Sd.Word.pad(27n, 1n, w), Word.zero(28n), False{}, True{}) == Sd.Word.pad(27n, 1n, Word.inc(27n, w)) : Word(28n)} =
    Equal.trans(Word(28n),
      Word.adc(28n, Sd.Word.pad(27n, 1n, w), Word.zero(28n), False{}, True{}),
      Word.inc(28n, Sd.Word.pad(27n, 1n, w)),
      Sd.Word.pad(27n, 1n, Word.inc(27n, w)),
      word.adc_zero_t(28n, Sd.Word.pad(27n, 1n, w)),
      word.inc.of_not_full(27n, w, hnf))
  Equal.cong(Word(28n), U32, z => U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, z}}}}},
    Word.adc(28n, Sd.Word.pad(27n, 1n, w), Word.zero(28n), False{}, True{}),
    Sd.Word.pad(27n, 1n, Word.inc(27n, w)), e1)

def word.cmp.fin_tf_lt(c: Cmp, h: {Word.cmp.fin(True{}, False{}, c) == LT{} : Cmp}) -> {c == LT{} : Cmp}:
  match c h:
    case LT{} _: {==}
    case EQ{} h0: K.ff({EQ{} == LT{} : Cmp}, Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), GT{}, LT{}, h0))
    case GT{} h0: K.ff({GT{} == LT{} : Cmp}, Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), GT{}, LT{}, h0))

def word.cmp.fin_tt_lt(c: Cmp, h: {Word.cmp.fin(True{}, True{}, c) == LT{} : Cmp}) -> {c == LT{} : Cmp}:
  match c h:
    case LT{} _: {==}
    case EQ{} h0: K.ff({EQ{} == LT{} : Cmp}, Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), EQ{}, LT{}, h0))
    case GT{} h0: K.ff({GT{} == LT{} : Cmp}, Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), GT{}, LT{}, h0))

def word.full.not_of_lt2(n: Nat, a: Word(n), b: Word(n), h: {Word.cmp(n, a, b) == LT{} : Cmp}) ->
  {N.full(n, a) == False{} : Bool}:
  match n a b h:
    case 0n WNil{} WNil{} h0: K.ff({True{} == False{} : Bool}, Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), EQ{}, LT{}, h0))
    case 1n++p WCon{False{}, _} WCon{_, _} _: {==}
    case 1n+p WCon{True{}, +ta} WCon{False{}, +tb} h0: word.full.not_of_lt2(p, ta, tb, word.cmp.fin_tf_lt(Word.cmp(p, ta, tb), h0))
    case 1n+p WCon{True{}, +ta} WCon{True{}, +tb} h0: word.full.not_of_lt2(p, ta, tb, word.cmp.fin_tt_lt(Word.cmp(p, ta, tb), h0))

def align4k.hi20_carry(full: Bool, +hi: Word(19n), efull: {N.full(19n, hi) == full : Bool}) ->
  {W.out(20n, Sd.Word.high(12n, 20n, H.bits(1048576)), Word.inc(20n, Sd.Word.pad(19n, 1n, hi)), False{}, False{}) == False{} : Bool}:
  match full efull:
    case True{} ef:
      +e1: {Word.inc(20n, Sd.Word.pad(19n, 1n, hi)) == Sd.Word.cat(19n, 1n, Word.zero(19n), WCon{True{}, WNil{}}) : Word(20n)} =
        word.inc.of_full(19n, hi, ef)
      %Equal.sym(Word(20n), Word.inc(20n, Sd.Word.pad(19n, 1n, hi)), Sd.Word.cat(19n, 1n, Word.zero(19n), WCon{True{}, WNil{}}), e1) :
        {W.out(20n, Sd.Word.high(12n, 20n, H.bits(1048576)), _, False{}, False{}) == False{} : Bool}
      {==}
    case False{} ef:
      +e1: {Word.inc(20n, Sd.Word.pad(19n, 1n, hi)) == Sd.Word.pad(19n, 1n, Word.inc(19n, hi)) : Word(20n)} =
        word.inc.of_not_full(19n, hi, ef)
      +e2: {Sd.Word.pad(19n, 1n, Word.inc(19n, hi)) == Sd.Word.cat(19n, 1n, Word.inc(19n, hi), WCon{False{}, WNil{}}) : Word(20n)} =
        W.pad.cat(19n, 1n, Word.inc(19n, hi))
      +e1m: {Sd.Word.high(12n, 20n, H.bits(1048576)) == Sd.Word.cat(19n, 1n, Sd.Word.low(19n, 1n, Sd.Word.high(12n, 20n, H.bits(1048576))), WCon{False{}, WNil{}}) : Word(20n)} = {==}
      %Equal.sym(Word(20n), Word.inc(20n, Sd.Word.pad(19n, 1n, hi)), Sd.Word.cat(19n, 1n, Word.inc(19n, hi), WCon{False{}, WNil{}}),
        Equal.trans(Word(20n), Word.inc(20n, Sd.Word.pad(19n, 1n, hi)), Sd.Word.pad(19n, 1n, Word.inc(19n, hi)), Sd.Word.cat(19n, 1n, Word.inc(19n, hi), WCon{False{}, WNil{}}), e1, e2)) :
        {W.out(20n, Sd.Word.high(12n, 20n, H.bits(1048576)), _, False{}, False{}) == False{} : Bool}
      %Equal.sym(Word(20n), Sd.Word.high(12n, 20n, H.bits(1048576)), Sd.Word.cat(19n, 1n, Sd.Word.low(19n, 1n, Sd.Word.high(12n, 20n, H.bits(1048576))), WCon{False{}, WNil{}}), e1m) :
        {W.out(20n, _, Sd.Word.cat(19n, 1n, Word.inc(19n, hi), WCon{False{}, WNil{}}), False{}, False{}) == False{} : Bool}
      XMm.out.msb_false(19n, Sd.Word.low(19n, 1n, Sd.Word.high(12n, 20n, H.bits(1048576))), Word.inc(19n, hi), False{})

def align4k.ge_and_carry.if(c: Bool, +lo: Word(12n), +hi: Word(19n),
  ec: {W.out(12n, lo, W.ones(12n), False{}, False{}) == c : Bool}) ->
  K.P2({U32.is_le(U32{Sd.Word.cat(12n, 20n, lo, Sd.Word.pad(19n, 1n, hi))},
                  U32{Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, Sd.Word.pad(19n, 1n, hi), Word.zero(20n), False{}, c))}) == True{} : Bool},
       {H.carry(1048576, U32{Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, Sd.Word.pad(19n, 1n, hi), Word.zero(20n), False{}, c))}) == False{} : Bool}):
  match c ec:
    case False{} ec0:
      +h20 = Sd.Word.pad(19n, 1n, hi)
      +e1m: {H.bits(1048576) == Sd.Word.cat(12n, 20n, Word.zero(12n), Sd.Word.high(12n, 20n, H.bits(1048576))) : Word(32n)} = {==}
      +elo: {lo == Word.zero(12n) : Word(12n)} = word.out_ones.false_zero(12n, lo, ec0)
      +ehi: {Word.adc(20n, h20, Word.zero(20n), False{}, False{}) == h20 : Word(20n)} = W.adc.zero(20n, h20)
      +eq: {U32{Sd.Word.cat(12n, 20n, lo, h20)} == U32{Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, False{}))} : U32} =
        Equal.cong(Word(32n), U32, z => U32{z}, Sd.Word.cat(12n, 20n, lo, h20), Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, False{})),
          (%Equal.sym(Word(12n), lo, Word.zero(12n), elo) : {Sd.Word.cat(12n, 20n, _, h20) == Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, False{})) : Word(32n)};
           %Equal.sym(Word(20n), Word.adc(20n, h20, Word.zero(20n), False{}, False{}), h20, ehi) : {Sd.Word.cat(12n, 20n, Word.zero(12n), h20) == Sd.Word.cat(12n, 20n, Word.zero(12n), _) : Word(32n)}; {==}))
      +hle: {U32.is_le(U32{Sd.Word.cat(12n, 20n, lo, h20)}, U32{Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, False{}))}) == True{} : Bool} =
        (%Equal.sym(U32, U32{Sd.Word.cat(12n, 20n, lo, h20)}, U32{Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, False{}))}, eq) :
           {U32.is_le(_, U32{Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, False{}))}) == True{} : Bool};
         Op.u32.le.refl(U32{Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, False{}))}))
      +hnc: {H.carry(1048576, U32{Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, False{}))}) == False{} : Bool} =
        (%Equal.sym(Word(20n), Word.adc(20n, h20, Word.zero(20n), False{}, False{}), h20, ehi) : {H.carry(1048576, U32{Sd.Word.cat(12n, 20n, Word.zero(12n), _)}) == False{} : Bool};
         %Equal.sym(Word(32n), H.bits(1048576), Sd.Word.cat(12n, 20n, Word.zero(12n), Sd.Word.high(12n, 20n, H.bits(1048576))), e1m) :
           {W.out(32n, _, Sd.Word.cat(12n, 20n, Word.zero(12n), h20), False{}, False{}) == False{} : Bool};
         Equal.trans(Bool,
           W.out(32n, Sd.Word.cat(12n, 20n, Word.zero(12n), Sd.Word.high(12n, 20n, H.bits(1048576))), Sd.Word.cat(12n, 20n, Word.zero(12n), h20), False{}, False{}),
           W.out(20n, Sd.Word.high(12n, 20n, H.bits(1048576)), h20, False{}, False{}), False{},
           XMm.out.cat(12n, 20n, Word.zero(12n), Word.zero(12n), Sd.Word.high(12n, 20n, H.bits(1048576)), h20, False{}),
           (%Equal.sym(Word(20n), h20, Sd.Word.cat(19n, 1n, hi, WCon{False{}, WNil{}}), W.pad.cat(19n, 1n, hi)) :
              {W.out(20n, Sd.Word.high(12n, 20n, H.bits(1048576)), _, False{}, False{}) == False{} : Bool};
            XMm.out.msb_false(19n, Sd.Word.low(19n, 1n, Sd.Word.high(12n, 20n, H.bits(1048576))), hi, False{}))))
      (hle, hnc)
    case True{} _:
      +h20 = Sd.Word.pad(19n, 1n, hi)
      +e1m: {H.bits(1048576) == Sd.Word.cat(12n, 20n, Word.zero(12n), Sd.Word.high(12n, 20n, H.bits(1048576))) : Word(32n)} = {==}
      +ehi: {Word.adc(20n, h20, Word.zero(20n), False{}, True{}) == Word.inc(20n, h20) : Word(20n)} = word.adc_zero_t(20n, h20)
      +hlt20: {Word.cmp(20n, h20, Word.inc(20n, h20)) == LT{} : Cmp} = XMm.word.lt.inc(20n, h20, pad.not_full(19n, hi))
      +ecmp: {Word.cmp(32n, Sd.Word.cat(12n, 20n, lo, h20), Sd.Word.cat(12n, 20n, Word.zero(12n), Word.inc(20n, h20))) == LT{} : Cmp} =
        Equal.trans(Cmp,
          Word.cmp(32n, Sd.Word.cat(12n, 20n, lo, h20), Sd.Word.cat(12n, 20n, Word.zero(12n), Word.inc(20n, h20))),
          W.seq(Word.cmp(20n, h20, Word.inc(20n, h20)), Word.cmp(12n, lo, Word.zero(12n))), LT{},
          W.cmp.cat(12n, 20n, lo, Word.zero(12n), h20, Word.inc(20n, h20)),
          (%Equal.sym(Cmp, Word.cmp(20n, h20, Word.inc(20n, h20)), LT{}, hlt20) : {W.seq(_, Word.cmp(12n, lo, Word.zero(12n))) == LT{} : Cmp}; {==}))
      +hle: {U32.is_le(U32{Sd.Word.cat(12n, 20n, lo, h20)}, U32{Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, True{}))}) == True{} : Bool} =
        (%Equal.sym(Word(20n), Word.adc(20n, h20, Word.zero(20n), False{}, True{}), Word.inc(20n, h20), ehi) :
           {Cmp.is_le(Word.cmp(32n, Sd.Word.cat(12n, 20n, lo, h20), Sd.Word.cat(12n, 20n, Word.zero(12n), _))) == True{} : Bool};
         %Equal.sym(Cmp, Word.cmp(32n, Sd.Word.cat(12n, 20n, lo, h20), Sd.Word.cat(12n, 20n, Word.zero(12n), Word.inc(20n, h20))), LT{}, ecmp) : {Cmp.is_le(_) == True{} : Bool}; {==})
      +hnc: {H.carry(1048576, U32{Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, True{}))}) == False{} : Bool} =
        (%Equal.sym(Word(20n), Word.adc(20n, h20, Word.zero(20n), False{}, True{}), Word.inc(20n, h20), ehi) :
           {H.carry(1048576, U32{Sd.Word.cat(12n, 20n, Word.zero(12n), _)}) == False{} : Bool};
         %Equal.sym(Word(32n), H.bits(1048576), Sd.Word.cat(12n, 20n, Word.zero(12n), Sd.Word.high(12n, 20n, H.bits(1048576))), e1m) :
           {W.out(32n, _, Sd.Word.cat(12n, 20n, Word.zero(12n), Word.inc(20n, h20)), False{}, False{}) == False{} : Bool};
         Equal.trans(Bool,
           W.out(32n, Sd.Word.cat(12n, 20n, Word.zero(12n), Sd.Word.high(12n, 20n, H.bits(1048576))), Sd.Word.cat(12n, 20n, Word.zero(12n), Word.inc(20n, h20)), False{}, False{}),
           W.out(20n, Sd.Word.high(12n, 20n, H.bits(1048576)), Word.inc(20n, h20), False{}, False{}), False{},
           XMm.out.cat(12n, 20n, Word.zero(12n), Word.zero(12n), Sd.Word.high(12n, 20n, H.bits(1048576)), Word.inc(20n, h20), False{}),
           align4k.hi20_carry(N.full(19n, hi), hi, {==})))
      (hle, hnc)

def pad.cat_assoc(lo: Word(12n), +hi: Word(19n)) ->
  {Sd.Word.pad(31n, 1n, Sd.Word.cat(12n, 19n, lo, hi)) == Sd.Word.cat(12n, 20n, lo, Sd.Word.pad(19n, 1n, hi)) : Word(32n)}:
  match lo:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}: {==}

def align4k.ge_and_carry(+x: Word(31n)) ->
  K.P2({U32.is_le(U32{Sd.Word.pad(31n, 1n, x)}, U32.and(U32.add(U32{Sd.Word.pad(31n, 1n, x)}, 4095), 4294963200)) == True{} : Bool},
       {H.carry(1048576, U32.and(U32.add(U32{Sd.Word.pad(31n, 1n, x)}, 4095), 4294963200)) == False{} : Bool}):
  +lo = Sd.Word.low(12n, 19n, x)
  +hi = Sd.Word.high(12n, 19n, x)
  +h20 = Sd.Word.pad(19n, 1n, hi)
  +ex: {Sd.Word.pad(31n, 1n, x) == Sd.Word.cat(12n, 20n, lo, h20) : Word(32n)} =
    Equal.trans(Word(32n), Sd.Word.pad(31n, 1n, x), Sd.Word.pad(31n, 1n, Sd.Word.cat(12n, 19n, lo, hi)), Sd.Word.cat(12n, 20n, lo, h20),
      Equal.cong(Word(31n), Word(32n), z => Sd.Word.pad(31n, 1n, z), x, Sd.Word.cat(12n, 19n, lo, hi), Equal.sym(Word(31n), Sd.Word.cat(12n, 19n, lo, hi), x, W.cat.eta(12n, 19n, x))),
      pad.cat_assoc(lo, hi))
  +c = W.out(12n, lo, W.ones(12n), False{}, False{})
  +e4095: {H.bits(4095) == Sd.Word.cat(12n, 20n, W.ones(12n), Word.zero(20n)) : Word(32n)} = {==}
  +emask: {H.bits(4294963200) == Sd.Word.cat(12n, 20n, Word.zero(12n), W.ones(20n)) : Word(32n)} = {==}
  +eadd: {Word.adc(32n, Sd.Word.cat(12n, 20n, lo, h20), H.bits(4095), False{}, False{}) ==
          Sd.Word.cat(12n, 20n, Word.adc(12n, lo, W.ones(12n), False{}, False{}), Word.adc(20n, h20, Word.zero(20n), False{}, c)) : Word(32n)} =
    (%Equal.sym(Word(32n), H.bits(4095), Sd.Word.cat(12n, 20n, W.ones(12n), Word.zero(20n)), e4095) :
       {Word.adc(32n, Sd.Word.cat(12n, 20n, lo, h20), _, False{}, False{}) ==
        Sd.Word.cat(12n, 20n, Word.adc(12n, lo, W.ones(12n), False{}, False{}), Word.adc(20n, h20, Word.zero(20n), False{}, c)) : Word(32n)};
     W.adc.cat(12n, 20n, lo, W.ones(12n), h20, Word.zero(20n), False{}, False{}))
  +eand: {Word.and(32n, Word.adc(32n, Sd.Word.cat(12n, 20n, lo, h20), H.bits(4095), False{}, False{}), H.bits(4294963200)) ==
          Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, c)) : Word(32n)} =
    (%Equal.sym(Word(32n), Word.adc(32n, Sd.Word.cat(12n, 20n, lo, h20), H.bits(4095), False{}, False{}),
       Sd.Word.cat(12n, 20n, Word.adc(12n, lo, W.ones(12n), False{}, False{}), Word.adc(20n, h20, Word.zero(20n), False{}, c)), eadd) :
       {Word.and(32n, _, H.bits(4294963200)) == Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, c)) : Word(32n)};
     %Equal.sym(Word(32n), H.bits(4294963200), Sd.Word.cat(12n, 20n, Word.zero(12n), W.ones(20n)), emask) :
       {Word.and(32n, Sd.Word.cat(12n, 20n, Word.adc(12n, lo, W.ones(12n), False{}, False{}), Word.adc(20n, h20, Word.zero(20n), False{}, c)), _) ==
        Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, c)) : Word(32n)};
     Equal.trans(Word(32n),
       Word.and(32n, Sd.Word.cat(12n, 20n, Word.adc(12n, lo, W.ones(12n), False{}, False{}), Word.adc(20n, h20, Word.zero(20n), False{}, c)), Sd.Word.cat(12n, 20n, Word.zero(12n), W.ones(20n))),
       Sd.Word.cat(12n, 20n, Word.and(12n, Word.adc(12n, lo, W.ones(12n), False{}, False{}), Word.zero(12n)), Word.and(20n, Word.adc(20n, h20, Word.zero(20n), False{}, c), W.ones(20n))),
       Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, c)),
       W.and.cat(12n, 20n, Word.adc(12n, lo, W.ones(12n), False{}, False{}), Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, c), W.ones(20n)),
       (%Equal.sym(Word(12n), Word.and(12n, Word.adc(12n, lo, W.ones(12n), False{}, False{}), Word.zero(12n)), Word.zero(12n), W.and.zero(12n, Word.adc(12n, lo, W.ones(12n), False{}, False{}))) :
          {Sd.Word.cat(12n, 20n, _, Word.and(20n, Word.adc(20n, h20, Word.zero(20n), False{}, c), W.ones(20n))) ==
           Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, c)) : Word(32n)};
        %Equal.sym(Word(20n), Word.and(20n, Word.adc(20n, h20, Word.zero(20n), False{}, c), W.ones(20n)), Word.adc(20n, h20, Word.zero(20n), False{}, c), W.and.ones(20n, Word.adc(20n, h20, Word.zero(20n), False{}, c))) :
          {Sd.Word.cat(12n, 20n, Word.zero(12n), _) == Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, c)) : Word(32n)}; {==})))
  +e_al: {U32.and(U32.add(U32{Sd.Word.pad(31n, 1n, x)}, 4095), 4294963200) ==
          U32{Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, c))} : U32} =
    (%Equal.sym(Word(32n), Sd.Word.pad(31n, 1n, x), Sd.Word.cat(12n, 20n, lo, h20), ex) :
       {U32.and(U32.add(U32{_}, 4095), 4294963200) == U32{Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, c))} : U32};
     Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, Word.adc(32n, Sd.Word.cat(12n, 20n, lo, h20), H.bits(4095), False{}, False{}), H.bits(4294963200)),
       Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, c)), eand))
  %Equal.sym(Word(32n), Sd.Word.pad(31n, 1n, x), Sd.Word.cat(12n, 20n, lo, h20), ex) :
    K.P2({U32.is_le(U32{_}, U32.and(U32.add(U32{Sd.Word.pad(31n, 1n, x)}, 4095), 4294963200)) == True{} : Bool},
         {H.carry(1048576, U32.and(U32.add(U32{Sd.Word.pad(31n, 1n, x)}, 4095), 4294963200)) == False{} : Bool})
  %Equal.sym(U32, U32.and(U32.add(U32{Sd.Word.pad(31n, 1n, x)}, 4095), 4294963200),
     U32{Sd.Word.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, Word.zero(20n), False{}, c))}, e_al) :
    K.P2({U32.is_le(U32{Sd.Word.cat(12n, 20n, lo, h20)}, _) == True{} : Bool}, {H.carry(1048576, _) == False{} : Bool})
  align4k.ge_and_carry.if(c, lo, hi, {==})

def fntab.idx_bounds(+idx: U32, +nf_nat: Nat, +bss: U32,
  +hnf27: {N.fits(27n, nf_nat) == True{} : Bool},
  +hlt_nf: {U32.is_lt(idx, U32.from_nat(nf_nat)) == True{} : Bool},
  +hbss_memsz: {U32.is_le(Md.Bss.memsz(U32.from_nat(nf_nat)), bss) == True{} : Bool}) ->
  K.P2({U32.is_lt(idx, 268435456) == True{} : Bool},
  K.P2({H.carry(1048576, U32.shln(idx, 4n)) == False{} : Bool},
  K.P2({H.carry(U32.add(1048576, U32.shln(idx, 4n)), 8) == False{} : Bool},
  K.P2({H.carry(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), 8) == False{} : Bool},
  K.P2({U32.is_le(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), bss) == True{} : Bool},
       {U32.is_le(U32.add(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), 8), bss) == True{} : Bool}))))):
  +nf = U32.from_nat(nf_nat)
  +hnf32: {N.fits(32n, nf_nat) == True{} : Bool} = N.fits.more(27n, 5n, nf_nat, hnf27)
  +enf_nat: {U32.to_nat(nf) == nf_nat : Nat} = I.to.from(nf_nat, hnf32)
  +hlt_n: {Nat.is_lt(U32.to_nat(idx), nf_nat) == True{} : Bool} =
    (%enf_nat : {Nat.is_lt(U32.to_nat(idx), _) == True{} : Bool};
     (%Wd.u32.lt.to_nat_eq(idx, nf) : {_ == True{} : Bool}; hlt_nf))
  +hi27: {N.fits(27n, U32.to_nat(idx)) == True{} : Bool} = N.fits.le(27n, U32.to_nat(idx), nf_nat, Ct.nat.lt.to_le(U32.to_nat(idx), nf_nat, hlt_n), hnf27)
  +wi = N.from(27n, U32.to_nat(idx))
  +wn = N.from(27n, nf_nat)
  +ei: {idx == U32{Sd.Word.pad(27n, 5n, wi)} : U32} =
    Equal.trans(U32, idx, U32.from_nat(U32.to_nat(idx)), U32{Sd.Word.pad(27n, 5n, wi)},
      Equal.sym(U32, U32.from_nat(U32.to_nat(idx)), idx, Op.u32.from_to_nat(idx)),
      Equal.trans(U32, U32.from_nat(U32.to_nat(idx)), U32{N.from(32n, U32.to_nat(idx))}, U32{Sd.Word.pad(27n, 5n, wi)},
        N.u32.from(U32.to_nat(idx)),
        Equal.cong(Word(32n), U32, z => U32{z}, N.from(32n, U32.to_nat(idx)), Sd.Word.pad(27n, 5n, wi),
          Equal.sym(Word(32n), Sd.Word.pad(27n, 5n, wi), N.from(32n, U32.to_nat(idx)), N.pad(U32.to_nat(idx), 27n, 5n, hi27)))))
  +en: {nf == U32{Sd.Word.pad(27n, 5n, wn)} : U32} =
    Equal.trans(U32, nf, U32{N.from(32n, nf_nat)}, U32{Sd.Word.pad(27n, 5n, wn)},
      N.u32.from(nf_nat),
      Equal.cong(Word(32n), U32, z => U32{z}, N.from(32n, nf_nat), Sd.Word.pad(27n, 5n, wn),
        Equal.sym(Word(32n), Sd.Word.pad(27n, 5n, wn), N.from(32n, nf_nat), N.pad(nf_nat, 27n, 5n, hnf27))))
  +hlt28: {U32.is_lt(idx, 268435456) == True{} : Bool} =
    (%Equal.sym(U32, idx, U32{Sd.Word.pad(27n, 5n, wi)}, ei) : {U32.is_lt(_, 268435456) == True{} : Bool}; pad27.lt_28(wi))
  +ecmp_pad: {Word.cmp(32n, Sd.Word.pad(27n, 5n, wi), Sd.Word.pad(27n, 5n, wn)) == LT{} : Cmp} =
    XMm.u32.lt.cmp(U32{Sd.Word.pad(27n, 5n, wi)}, U32{Sd.Word.pad(27n, 5n, wn)},
      (%ei : {U32.is_lt(_, U32{Sd.Word.pad(27n, 5n, wn)}) == True{} : Bool};
       %en : {U32.is_lt(idx, _) == True{} : Bool}; hlt_nf))
  +ecmp27: {Word.cmp(27n, wi, wn) == LT{} : Cmp} =
    Equal.trans(Cmp, Word.cmp(27n, wi, wn), Word.cmp(32n, Sd.Word.pad(27n, 5n, wi), Sd.Word.pad(27n, 5n, wn)), LT{},
      Equal.sym(Cmp, Word.cmp(32n, Sd.Word.pad(27n, 5n, wi), Sd.Word.pad(27n, 5n, wn)), Word.cmp(27n, wi, wn), word.cmp.pad(27n, 5n, wi, wn)),
      ecmp_pad)
  +hnot_full: {N.full(27n, wi) == False{} : Bool} = word.full.not_of_lt2(27n, wi, wn, ecmp27)
  +hle_inc27: {Cmp.is_le(Word.cmp(27n, Word.inc(27n, wi), wn)) == True{} : Bool} = XMm.word.lt.inc_lt.tf.le(27n, wi, wn, ecmp27)
  +off = U32.shln(idx, 4n)
  +fb = U32.shln(nf, 4n)
  +x0: Word(31n) = WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, wi}}}}
  +x1: Word(31n) = WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, wi}}}}
  +x2: Word(31n) = WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.inc(27n, wi)}}}}
  +xf: Word(31n) = WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, wn}}}}
  +eoff: {off == U32{Sd.Word.pad(31n, 1n, x0)} : U32} =
    Equal.trans(U32, off, U32.shln(U32{Sd.Word.pad(27n, 5n, wi)}, 4n), U32{Sd.Word.pad(31n, 1n, x0)},
      Equal.cong(U32, U32, z => U32.shln(z, 4n), idx, U32{Sd.Word.pad(27n, 5n, wi)}, ei), Wd.pad27.shl4(wi))
  +efb: {fb == U32{Sd.Word.pad(31n, 1n, xf)} : U32} =
    Equal.trans(U32, fb, U32.shln(U32{Sd.Word.pad(27n, 5n, wn)}, 4n), U32{Sd.Word.pad(31n, 1n, xf)},
      Equal.cong(U32, U32, z => U32.shln(z, 4n), nf, U32{Sd.Word.pad(27n, 5n, wn)}, en), Wd.pad27.shl4(wn))
  +eoff8: {U32.add(off, 8) == U32{Sd.Word.pad(31n, 1n, x1)} : U32} =
    Equal.trans(U32, U32.add(off, 8), U32.add(U32{Sd.Word.pad(31n, 1n, x0)}, 8), U32{Sd.Word.pad(31n, 1n, x1)},
      Equal.cong(U32, U32, z => U32.add(z, 8), off, U32{Sd.Word.pad(31n, 1n, x0)}, eoff), Wd.pad31.add8(wi))
  +eoff16: {U32.add(U32.add(off, 8), 8) == U32{Sd.Word.pad(31n, 1n, x2)} : U32} =
    Equal.trans(U32, U32.add(U32.add(off, 8), 8), U32.add(U32{Sd.Word.pad(31n, 1n, x1)}, 8), U32{Sd.Word.pad(31n, 1n, x2)},
      Equal.cong(U32, U32, z => U32.add(z, 8), U32.add(off, 8), U32{Sd.Word.pad(31n, 1n, x1)}, eoff8), pad31.add16(wi, hnot_full))
  +hnc_o8: {H.carry(off, 8) == False{} : Bool} =
    (%Equal.sym(U32, off, U32{Sd.Word.pad(31n, 1n, x0)}, eoff) : {H.carry(_, 8) == False{} : Bool};
     %Ct.cat.zero_pad(31n, 1n, x0) : {W.out(32n, _, H.bits(8), False{}, False{}) == False{} : Bool};
     XMm.out.msb_false(31n, x0, Sd.Word.low(31n, 1n, H.bits(8)), False{}))
  +hnc_o88: {H.carry(U32.add(off, 8), 8) == False{} : Bool} =
    (%Equal.sym(U32, U32.add(off, 8), U32{Sd.Word.pad(31n, 1n, x1)}, eoff8) : {H.carry(_, 8) == False{} : Bool};
     %Ct.cat.zero_pad(31n, 1n, x1) : {W.out(32n, _, H.bits(8), False{}, False{}) == False{} : Bool};
     XMm.out.msb_false(31n, x1, Sd.Word.low(31n, 1n, H.bits(8)), False{}))
  +hnc_1m_o16: {H.carry(1048576, U32.add(U32.add(off, 8), 8)) == False{} : Bool} =
    (%Equal.sym(U32, U32.add(U32.add(off, 8), 8), U32{Sd.Word.pad(31n, 1n, x2)}, eoff16) : {H.carry(1048576, _) == False{} : Bool};
     Wd.carry_1m_pad31(x2))
  +hc_split1 = u32.carry.assoc(1048576, U32.add(off, 8), 8, hnc_o88, hnc_1m_o16)
  +hnc_1m_o8: {H.carry(1048576, U32.add(off, 8)) == False{} : Bool} =
    K.p2.fst({H.carry(1048576, U32.add(off, 8)) == False{} : Bool}, {H.carry(U32.add(1048576, U32.add(off, 8)), 8) == False{} : Bool}, hc_split1)
  +hnc_1m_o8_8: {H.carry(U32.add(1048576, U32.add(off, 8)), 8) == False{} : Bool} =
    K.p2.snd({H.carry(1048576, U32.add(off, 8)) == False{} : Bool}, {H.carry(U32.add(1048576, U32.add(off, 8)), 8) == False{} : Bool}, hc_split1)
  +hc_split2 = u32.carry.assoc(1048576, off, 8, hnc_o8, hnc_1m_o8)
  +hnc: {H.carry(1048576, off) == False{} : Bool} =
    K.p2.fst({H.carry(1048576, off) == False{} : Bool}, {H.carry(U32.add(1048576, off), 8) == False{} : Bool}, hc_split2)
  +hnc8: {H.carry(U32.add(1048576, off), 8) == False{} : Bool} =
    K.p2.snd({H.carry(1048576, off) == False{} : Bool}, {H.carry(U32.add(1048576, off), 8) == False{} : Bool}, hc_split2)
  +hnc16: {H.carry(U32.add(U32.add(1048576, off), 8), 8) == False{} : Bool} =
    (%Equal.sym(U32, U32.add(U32.add(1048576, off), 8), U32.add(1048576, U32.add(off, 8)), u32.add.assoc(1048576, off, 8)) : {H.carry(_, 8) == False{} : Bool};
     hnc_1m_o8_8)
  +hle_x2_xf: {U32.is_le(U32.add(U32.add(off, 8), 8), fb) == True{} : Bool} =
    (%Equal.sym(U32, U32.add(U32.add(off, 8), 8), U32{Sd.Word.pad(31n, 1n, x2)}, eoff16) : {U32.is_le(_, fb) == True{} : Bool};
     %Equal.sym(U32, fb, U32{Sd.Word.pad(31n, 1n, xf)}, efb) : {U32.is_le(U32{Sd.Word.pad(31n, 1n, x2)}, _) == True{} : Bool};
     %Equal.sym(Cmp, Word.cmp(32n, Sd.Word.pad(31n, 1n, x2), Sd.Word.pad(31n, 1n, xf)), Word.cmp(31n, x2, xf), word.cmp.pad(31n, 1n, x2, xf)) : {Cmp.is_le(_) == True{} : Bool};
     %Equal.sym(Cmp, Word.cmp(31n, x2, xf), Word.cmp(27n, Word.inc(27n, wi), wn), word.cmp.prepend_zero(4n, 27n, Word.inc(27n, wi), wn)) : {Cmp.is_le(_) == True{} : Bool};
     hle_inc27)
  +al_pair = align4k.ge_and_carry(xf)
  +aligned = U32.and(U32.add(fb, 4095), 4294963200)
  +hle_fb_al: {U32.is_le(fb, aligned) == True{} : Bool} =
    (%Equal.sym(U32, fb, U32{Sd.Word.pad(31n, 1n, xf)}, efb) : {U32.is_le(_, U32.and(U32.add(_, 4095), 4294963200)) == True{} : Bool};
     K.p2.fst({U32.is_le(U32{Sd.Word.pad(31n, 1n, xf)}, U32.and(U32.add(U32{Sd.Word.pad(31n, 1n, xf)}, 4095), 4294963200)) == True{} : Bool},
              {H.carry(1048576, U32.and(U32.add(U32{Sd.Word.pad(31n, 1n, xf)}, 4095), 4294963200)) == False{} : Bool}, al_pair))
  +hnc_1m_al: {H.carry(1048576, aligned) == False{} : Bool} =
    (%Equal.sym(U32, fb, U32{Sd.Word.pad(31n, 1n, xf)}, efb) : {H.carry(1048576, U32.and(U32.add(_, 4095), 4294963200)) == False{} : Bool};
     K.p2.snd({U32.is_le(U32{Sd.Word.pad(31n, 1n, xf)}, U32.and(U32.add(U32{Sd.Word.pad(31n, 1n, xf)}, 4095), 4294963200)) == True{} : Bool},
              {H.carry(1048576, U32.and(U32.add(U32{Sd.Word.pad(31n, 1n, xf)}, 4095), 4294963200)) == False{} : Bool}, al_pair))
  +hle_o16_al: {U32.is_le(U32.add(U32.add(off, 8), 8), aligned) == True{} : Bool} =
    Op.u32.le.trans(U32.add(U32.add(off, 8), 8), fb, aligned, hle_x2_xf, hle_fb_al)
  +hle_memsz: {U32.is_le(U32.add(1048576, U32.add(U32.add(off, 8), 8)), Md.Bss.memsz(nf)) == True{} : Bool} =
    u32.add.le_r(1048576, U32.add(U32.add(off, 8), 8), aligned, hle_o16_al, hnc_1m_al)
  +e_assoc16: {U32.add(U32.add(U32.add(1048576, off), 8), 8) == U32.add(1048576, U32.add(U32.add(off, 8), 8)) : U32} =
    Equal.trans(U32, U32.add(U32.add(U32.add(1048576, off), 8), 8), U32.add(U32.add(1048576, U32.add(off, 8)), 8), U32.add(1048576, U32.add(U32.add(off, 8), 8)),
      Equal.cong(U32, U32, z => U32.add(z, 8), U32.add(U32.add(1048576, off), 8), U32.add(1048576, U32.add(off, 8)), u32.add.assoc(1048576, off, 8)),
      u32.add.assoc(1048576, U32.add(off, 8), 8))
  +hle_bss16: {U32.is_le(U32.add(U32.add(U32.add(1048576, off), 8), 8), bss) == True{} : Bool} =
    Op.u32.le.trans(U32.add(U32.add(U32.add(1048576, off), 8), 8), Md.Bss.memsz(nf), bss,
      (%Equal.sym(U32, U32.add(U32.add(U32.add(1048576, off), 8), 8), U32.add(1048576, U32.add(U32.add(off, 8), 8)), e_assoc16) : {U32.is_le(_, Md.Bss.memsz(nf)) == True{} : Bool}; hle_memsz),
      hbss_memsz)
  +hle_bss8: {U32.is_le(U32.add(U32.add(1048576, off), 8), bss) == True{} : Bool} =
    Op.u32.le.trans(U32.add(U32.add(1048576, off), 8), U32.add(U32.add(U32.add(1048576, off), 8), 8), bss,
      Op.u32.ge.to_le(U32.add(U32.add(U32.add(1048576, off), 8), 8), U32.add(U32.add(1048576, off), 8), XMm.u32.add.ge_l(U32.add(U32.add(1048576, off), 8), 8, hnc16)),
      hle_bss16)
  (hlt28, (hnc, (hnc8, (hnc16, (hle_bss8, hle_bss16)))))

# SlotLookup: everything needed to invoke slot `idx < nf`
type SlotLookup<+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +idx: U32> is Data:
  SlotLookup{
    s: Sl.Slot, code_va: Word(64n),
    hat: {Sl.At(SimWorld.ss(sw), U32.to_nat(idx)) == Some{s} : Maybe<&2, Sl.Slot>},
    efn: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), idx) == Some{F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), SimWorld.n(sw)))} : Maybe<&2, Sx.Wasm.Func>},
    et_fn: {List.get(&2, U32, F.Fns.types(Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw))), U32.to_nat(idx)) == Some{Wd.Body.t(Sl.Slot.body(s))} : Maybe<&2, U32>},
    hfe: Iv.FnEntry(xb, idx, code_va, Lb.Slot.t_out(s)),
    et_out: {Lb.Slot.t_out(s) == Wd.Body.t(Sl.Slot.body(s)) : U32},
    hcs: Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), code_va),
    hinv: Wd.SlotInv(s, SimWorld.n(sw), SimWorld.cn(sw)),
    hlt28: {U32.is_lt(idx, 268435456) == True{} : Bool},
    hnc: {H.carry(1048576, U32.shln(idx, 4n)) == False{} : Bool},
    hnc8: {H.carry(U32.add(1048576, U32.shln(idx, 4n)), 8) == False{} : Bool},
    hnc16: {H.carry(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), 8) == False{} : Bool},
    hle_bss8: {U32.is_le(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), Mc.Env.bss(e)) == True{} : Bool},
    hle_bss16: {U32.is_le(U32.add(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), 8), Mc.Env.bss(e)) == True{} : Bool}}

def SimWorld.efx_types(sw: SimWorld) ->
  {Ex.Wasm.Fixed.types(SimWorld.fx(sw)) == It.Tys.types(Mp.Types(SimWorld.w(sw))) : List<&2, Sx.Wasm.Functype>}:
  match sw:
    case SimWorld{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, et, _, _, _, _, _}: et

def SimWorld.efx_funcs(sw: SimWorld) ->
  {Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)) == F.Fns.funcs(Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw))) : List<&2, Sx.Wasm.Func>}:
  match sw:
    case SimWorld{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ef, _, _, _, _}: ef

def SimWorld.efx_canon(sw: SimWorld) ->
  {Ex.Wasm.Fixed.canon(SimWorld.fx(sw)) == Ar.Count(2n+SimWorld.w(sw), 0n) : List<&2, U32>}:
  match sw:
    case SimWorld{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ec, _, _, _}: ec

def SimWorld.etab(sw: SimWorld) ->
  {SimWorld.tab(sw) == Tb.Table(List.length(&2, Sl.Slot, SimWorld.ss(sw))) : Ex.Wasm.Tab}:
  match sw:
    case SimWorld{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, et, _}: et

def sim_env.slot_lookup.fin(+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store, +idx: U32,
  +s: Sl.Slot, +hat: {Sl.At(SimWorld.ss(sw), U32.to_nat(idx)) == Some{s} : Maybe<&2, Sl.Slot>},
  +senv: SimEnv<sw, e, xb, ws>,
  +hsinv: Wd.SlotsInv(SimWorld.ss(sw), SimWorld.n(sw), SimWorld.cn(sw)),
  p_get: Sigma<&2, &2, Word(64n), code_va =>
    K.P2(Iv.FnEntry(xb, U32.from_nat(Nat.add(0n, U32.to_nat(idx))), code_va, Lb.Slot.t_out(s)),
         Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), code_va))>,
  p_bnd: K.P2({U32.is_lt(idx, 268435456) == True{} : Bool},
         K.P2({H.carry(1048576, U32.shln(idx, 4n)) == False{} : Bool},
         K.P2({H.carry(U32.add(1048576, U32.shln(idx, 4n)), 8) == False{} : Bool},
         K.P2({H.carry(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), 8) == False{} : Bool},
         K.P2({U32.is_le(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), Mc.Env.bss(e)) == True{} : Bool},
              {U32.is_le(U32.add(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), 8), Mc.Env.bss(e)) == True{} : Bool})))))) ->
  SlotLookup<sw, e, xb, idx>:
  (+code_va, (+hfe0, +hcs_e)) = p_get
  (+hlt28, (+hnc, (+hnc8, (+hnc16, (+hle_bss8, hle_bss16))))) = p_bnd
  +ss = SimWorld.ss(sw)
  +hfe: Iv.FnEntry(xb, idx, code_va, Lb.Slot.t_out(s)) =
    (%Op.u32.from_to_nat(idx) : Iv.FnEntry(xb, _, code_va, Lb.Slot.t_out(s)); hfe0)
  +hcs: Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), code_va) =
    sim.code_span.from_env(sw, e, xb, ws, Wd.Slot.code(s, SimWorld.n(sw)), code_va, senv, hcs_e)
  +hinv: Wd.SlotInv(s, SimWorld.n(sw), SimWorld.cn(sw)) = Wd.slots_inv.get(ss, U32.to_nat(idx), s, SimWorld.n(sw), SimWorld.cn(sw), hat, hsinv)
  +et_out: {Lb.Slot.t_out(s) == Wd.Body.t(Sl.Slot.body(s)) : U32} = slot.t_out_eq(s, SimWorld.n(sw), SimWorld.cn(sw), hinv)
  +fpair = funcs.at.get(ss, U32.to_nat(idx), s, SimWorld.n(sw), hat)
  +efn_get = K.p2.fst({List.get(&2, Sx.Wasm.Func, F.Fns.funcs(Sl.Slots.fns(ss, SimWorld.n(sw))), U32.to_nat(idx)) == Some{F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), SimWorld.n(sw)))} : Maybe<&2, Sx.Wasm.Func>},
    {List.get(&2, U32, F.Fns.types(Sl.Slots.fns(ss, SimWorld.n(sw))), U32.to_nat(idx)) == Some{Wd.Body.t(Sl.Slot.body(s))} : Maybe<&2, U32>}, fpair)
  +et_fn = K.p2.snd({List.get(&2, Sx.Wasm.Func, F.Fns.funcs(Sl.Slots.fns(ss, SimWorld.n(sw))), U32.to_nat(idx)) == Some{F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), SimWorld.n(sw)))} : Maybe<&2, Sx.Wasm.Func>},
    {List.get(&2, U32, F.Fns.types(Sl.Slots.fns(ss, SimWorld.n(sw))), U32.to_nat(idx)) == Some{Wd.Body.t(Sl.Slot.body(s))} : Maybe<&2, U32>}, fpair)
  +efx_funcs: {Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)) == F.Fns.funcs(Sl.Slots.fns(ss, SimWorld.n(sw))) : List<&2, Sx.Wasm.Func>} =
    SimWorld.efx_funcs(sw)
  +efn: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), idx) == Some{F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), SimWorld.n(sw)))} : Maybe<&2, Sx.Wasm.Func>} =
    (%Equal.sym(List<&2, Sx.Wasm.Func>, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), F.Fns.funcs(Sl.Slots.fns(ss, SimWorld.n(sw))), efx_funcs) :
       {Ex.Wasm.at(Sx.Wasm.Func, _, idx) == Some{F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), SimWorld.n(sw)))} : Maybe<&2, Sx.Wasm.Func>};
     Equal.trans(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, F.Fns.funcs(Sl.Slots.fns(ss, SimWorld.n(sw))), idx),
       List.get(&2, Sx.Wasm.Func, F.Fns.funcs(Sl.Slots.fns(ss, SimWorld.n(sw))), U32.to_nat(idx)),
       Some{F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), SimWorld.n(sw)))}, at.get(Sx.Wasm.Func, F.Fns.funcs(Sl.Slots.fns(ss, SimWorld.n(sw))), idx), efn_get))
  SlotLookup{s, code_va, hat, efn, et_fn, hfe, et_out, hcs, hinv, hlt28, hnc, hnc8, hnc16, hle_bss8, hle_bss16}

def sim_env.slot_lookup.at(+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store, +idx: U32,
  +hlt_nf: {U32.is_lt(idx, SimWorld.nf(sw)) == True{} : Bool},
  +senv: SimEnv<sw, e, xb, ws>,
  +hnf27: {N.fits(27n, List.length(&2, Sl.Slot, SimWorld.ss(sw))) == True{} : Bool},
  +hbss_memsz: {U32.is_le(Md.Bss.memsz(SimWorld.nf(sw)), Mc.Env.bss(e)) == True{} : Bool},
  +hsat: Wd.SlotsAt(e, xb, SimWorld.ss(sw), SimWorld.n(sw), St.Slots.va(), 0),
  +hsinv: Wd.SlotsInv(SimWorld.ss(sw), SimWorld.n(sw), SimWorld.cn(sw)),
  p_at: Sigma<&2, &2, Sl.Slot, s => {Sl.At(SimWorld.ss(sw), U32.to_nat(idx)) == Some{s} : Maybe<&2, Sl.Slot>}>) ->
  SlotLookup<sw, e, xb, idx>:
  (+s, +hat) = p_at
  +ss = SimWorld.ss(sw)
  +hfit_idx: {N.fits(32n, U32.to_nat(idx)) == True{} : Bool} = Ca.u32.to_nat.fits32(idx)
  sim_env.slot_lookup.fin(sw, e, xb, ws, idx, s, hat, senv, hsinv,
    Wd.slots_at.get(e, xb, ss, U32.to_nat(idx), s, SimWorld.n(sw), St.Slots.va(), 0, hfit_idx, hat, hsat),
    fntab.idx_bounds(idx, List.length(&2, Sl.Slot, ss), Mc.Env.bss(e), hnf27, hlt_nf, hbss_memsz))

def sim_env.slot_lookup.go(+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store, +idx: U32,
  +hlt_nf: {U32.is_lt(idx, SimWorld.nf(sw)) == True{} : Bool},
  +senv: SimEnv<sw, e, xb, ws>,
  +hnf27: {N.fits(27n, List.length(&2, Sl.Slot, SimWorld.ss(sw))) == True{} : Bool},
  +hbss_memsz: {U32.is_le(Md.Bss.memsz(SimWorld.nf(sw)), Mc.Env.bss(e)) == True{} : Bool},
  +hsat: Wd.SlotsAt(e, xb, SimWorld.ss(sw), SimWorld.n(sw), St.Slots.va(), 0),
  +hsinv: Wd.SlotsInv(SimWorld.ss(sw), SimWorld.n(sw), SimWorld.cn(sw))) ->
  SlotLookup<sw, e, xb, idx>:
  +ss = SimWorld.ss(sw)
  +nf_nat = List.length(&2, Sl.Slot, ss)
  +hnf32: {N.fits(32n, nf_nat) == True{} : Bool} = N.fits.more(27n, 5n, nf_nat, hnf27)
  +enf_nat: {U32.to_nat(SimWorld.nf(sw)) == nf_nat : Nat} = I.to.from(nf_nat, hnf32)
  +hlt_n: {Nat.is_lt(U32.to_nat(idx), nf_nat) == True{} : Bool} =
    (%enf_nat : {Nat.is_lt(U32.to_nat(idx), _) == True{} : Bool};
     (%Wd.u32.lt.to_nat_eq(idx, SimWorld.nf(sw)) : {_ == True{} : Bool}; hlt_nf))
  sim_env.slot_lookup.at(sw, e, xb, ws, idx, hlt_nf, senv, hnf27, hbss_memsz, hsat, hsinv, slots.at_of_lt(ss, U32.to_nat(idx), hlt_n))

def sim_env.slot_lookup(+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store, +idx: U32,
  +hlt_nf: {U32.is_lt(idx, SimWorld.nf(sw)) == True{} : Bool},
  +senv: SimEnv<sw, e, xb, ws>) ->
  SlotLookup<sw, e, xb, idx>:
  match senv:
    case SimEnv{_, _, _, _, _, _, (+hnf27, (_, (_, (+hbss_memsz, (_, (_, (_, (_, (_, (+hsat, (+hsinv, _))))))))))), _, _, _, _, _}:
      sim_env.slot_lookup.go(sw, e, xb, ws, idx, hlt_nf, senv, hnf27, hbss_memsz, hsat, hsinv)

# PrepArgs: bundles argument splitting for call (fast/slow), jump, and goto
type PrepArgs<+rs: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx,
  +d: U32, +k: U32, +tv: Bool, +stk: Vals(), +vs_rest: List<&2, Bool>, +w: Nat> is Data:
  PrepArgs{
    args: Vals(), stk_rest: Vals(), reg_vs: Vals(), over_vs: Vals(),
    eargs: {args == List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k))) : Vals()},
    estk_rest: {stk_rest == List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(k)) : Vals()},
    eapp: {K.app(Sx.Wasm.Value, reg_vs, over_vs) == args : Vals()},
    hargs_len: {List.length(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, reg_vs, over_vs)) == U32.to_nat(k) : Nat},
    ebase_len: {List.length(&2, Sx.Wasm.Value, stk_rest) == U32.to_nat(U32.sub(d, k)) : Nat},
    hbase_le_d: {U32.is_le(U32.sub(d, k), d) == True{} : Bool},
    hbase_lt2g: {U32.is_lt(U32.sub(d, k), 2147483648) == True{} : Bool},
    hstk_rest: Iv.StackRel(rs, xb, rbp, ctx, stk_rest),
    hst_rest: Wd.StackTyped(stk_rest, vs_rest),
    hargs_t: Xs.AllTyped(K.app(Sx.Wasm.Value, reg_vs, over_vs), tv),
    erlen: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(k, 8)) : Nat},
    eolen: Bool.pick(Data, U32.is_lt(8, k), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(k, 8)) : Nat}, {over_vs == Nil{} : Vals()}),
    erlen8: Bool.pick(Data, U32.is_lt(8, k), {U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs)) == 8 : U32}, Unit),
    hreg_fit: Op.LocalsFit(0, reg_vs, 8),
    hov_loc: Op.LocalsFit(8, over_vs, 4294967294),
    hov_fit: Ca.OverFit(128, over_vs),
    hsh_reg: Ca.ShiftArgs(rs, xb, rbp, ctx, U32.sub(d, k), 0, reg_vs),
    hsh_fit: Ca.ShiftSpillFit(ctx, U32.sub(d, k), 0, reg_vs, U32.inc(Ob.Frame.slots(ctx))),
    hsp_ov: Ca.SpillArgs(xb, rbp, Ob.Spill.slot(ctx, U32.add(U32.sub(d, k), 8)), over_vs),
    hsp_ov_fit: Op.LocalsFit(Ob.Spill.slot(ctx, U32.add(U32.sub(d, k), 8)), over_vs, U32.inc(Ob.Frame.slots(ctx))),
    hr_le8: {Nat.is_le(List.length(&2, Sx.Wasm.Value, reg_vs), 8n) == True{} : Bool},
    ho_le_w: {Nat.is_le(List.length(&2, Sx.Wasm.Value, over_vs), w) == True{} : Bool}}

def pops.len_ge(p: Nat, +tv: Bool, vs: List<&2, Bool>, +vs_rest: List<&2, Bool>,
  h: {V.Pops(p, tv, vs) == Some{vs_rest} : Maybe<&2, List<&2, Bool>>}) ->
  {Nat.is_le(p, List.length(&2, Bool, vs)) == True{} : Bool}:
  match p vs h:
    case 0n +vs0 _: nat.le.zero(List.length(&2, Bool, vs0))
    case 1n++q Nil{} h0: K.none.some(List<&2, Bool>, {Nat.is_le(1n+q, 0n) == True{} : Bool}, vs_rest, h0)
    case 1n+q Con{+b, +vr} h0:
      pops.len_ge(q, tv, vr, vs_rest, pops.if.r(V.same(b, tv), V.Pops(q, tv, vr), vs_rest, h0))

def nat.add_sub(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b h:
    case 0n +b0 _: K.sub.zero(b0)
    case 1n+p 0n h0: K.ff({1n+Nat.add(p, 0n) == 0n : Nat}, h0)
    case 1n+p 1n+q h0: Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, Nat.sub(q, p)), q, nat.add_sub(p, q, h0))

def nat.sub.le_of_le_add2(a: Nat, w: Nat, h: {Nat.is_le(a, 2n+w) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(a, 8n), w) == True{} : Bool}:
  match a h:
    case 0n _: nat.le.zero(w)
    case 1n+0n _: nat.le.zero(w)
    case 1n+(1n+0n) _: nat.le.zero(w)
    case 1n+(1n+(1n+0n)) _: nat.le.zero(w)
    case 1n+(1n+(1n+(1n+0n))) _: nat.le.zero(w)
    case 1n+(1n+(1n+(1n+(1n+0n)))) _: nat.le.zero(w)
    case 1n+(1n+(1n+(1n+(1n+(1n+0n))))) _: nat.le.zero(w)
    case 1n+(1n+(1n+(1n+(1n+(1n+(1n+0n)))))) _: nat.le.zero(w)
    case 1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n++r))))))) h0:
      %Equal.sym(Nat, Nat.sub(r, 0n), r, K.sub.zero(r)) : {Nat.is_le(_, w) == True{} : Bool}
      K.le.trans(r, 6n+r, w, (%K.add.comm(r, 6n) : {Nat.is_le(r, _) == True{} : Bool}; K.le.add(r, 6n)), h0)

def u32.sub.add_eq(+d: U32, +k: U32, +hkle: {Nat.is_le(U32.to_nat(k), U32.to_nat(d)) == True{} : Bool}) ->
  K.P2({H.carry(U32.sub(d, k), k) == False{} : Bool}, {U32.add(U32.sub(d, k), k) == d : U32}):
  +base = U32.sub(d, k)
  +eb_nat: {U32.to_nat(base) == Nat.sub(U32.to_nat(d), U32.to_nat(k)) : Nat} = Op.u32.sub.to_nat(d, k, hkle)
  +esum: {Nat.add(U32.to_nat(base), U32.to_nat(k)) == U32.to_nat(d) : Nat} =
    Equal.trans(Nat, Nat.add(U32.to_nat(base), U32.to_nat(k)), Nat.add(Nat.sub(U32.to_nat(d), U32.to_nat(k)), U32.to_nat(k)), U32.to_nat(d),
      Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(k)), U32.to_nat(base), Nat.sub(U32.to_nat(d), U32.to_nat(k)), eb_nat),
      Equal.trans(Nat, Nat.add(Nat.sub(U32.to_nat(d), U32.to_nat(k)), U32.to_nat(k)), Nat.add(U32.to_nat(k), Nat.sub(U32.to_nat(d), U32.to_nat(k))), U32.to_nat(d),
        K.add.comm(Nat.sub(U32.to_nat(d), U32.to_nat(k)), U32.to_nat(k)), nat.add_sub(U32.to_nat(k), U32.to_nat(d), hkle)))
  +hfit: {N.fits(32n, Nat.add(U32.to_nat(base), U32.to_nat(k))) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(U32.to_nat(base), U32.to_nat(k)), U32.to_nat(d), esum) : {N.fits(32n, _) == True{} : Bool}; Ca.u32.to_nat.fits32(d))
  +hnc: {H.carry(base, k) == False{} : Bool} = u32.fits.carry_u32(base, k, hfit)
  +eeq: {U32.add(base, k) == d : U32} =
    Ca.u32.to_nat.inj(U32.add(base, k), d,
      Equal.trans(Nat, U32.to_nat(U32.add(base, k)), Nat.add(U32.to_nat(base), U32.to_nat(k)), U32.to_nat(d), u32.add.to_nat_u32(base, k, hnc), esum))
  (hnc, eeq)

def prep_args.over.if(gt8: Bool, +rs: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx,
  +base: U32, +k: U32, +peak0: U32, +args: Vals(),
  +egt8: {U32.is_lt(8, k) == gt8 : Bool},
  +hsf: Op.SpillsFit(ctx, peak0),
  +hlt_ms: {U32.is_lt(U32.add(Op.Ctx.m(ctx), Op.Ctx.sp(ctx)), 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hnc_bk: {H.carry(base, k) == False{} : Bool},
  +hle_pk: {U32.is_le(U32.add(base, k), peak0) == True{} : Bool},
  +eargs_len: {List.length(&2, Sx.Wasm.Value, args) == U32.to_nat(k) : Nat},
  hsa: Ca.ShiftArgs(rs, xb, rbp, ctx, base, 0, args)) ->
  K.P2(Ca.SpillArgs(xb, rbp, Ob.Spill.slot(ctx, U32.add(base, 8)), List.drop(&2, Sx.Wasm.Value, args, 8n)),
       Op.LocalsFit(Ob.Spill.slot(ctx, U32.add(base, 8)), List.drop(&2, Sx.Wasm.Value, args, 8n), U32.inc(Ob.Frame.slots(ctx)))):
  match gt8 egt8:
    case False{} eg:
      +ov = List.drop(&2, Sx.Wasm.Value, args, 8n)
      +hle8: {Nat.is_le(U32.to_nat(k), 8n) == True{} : Bool} =
        Wd.nat.not_lt.le(8n, U32.to_nat(k), (%Wd.u32.lt.to_nat_eq(8, k) : {_ == False{} : Bool}; eg))
      +enil: {ov == Nil{} : Vals()} = drop.nil_of_le(8n, args, (%Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, args), U32.to_nat(k), eargs_len) : {Nat.is_le(_, 8n) == True{} : Bool}; hle8))
      %Equal.sym(Vals(), ov, Nil{}, enil) :
        K.P2(Ca.SpillArgs(xb, rbp, Ob.Spill.slot(ctx, U32.add(base, 8)), _), Op.LocalsFit(Ob.Spill.slot(ctx, U32.add(base, 8)), _, U32.inc(Ob.Frame.slots(ctx))))
      (Unit{}, Unit{})
    case True{} eg:
      +ov = List.drop(&2, Sx.Wasm.Value, args, 8n)
      +h8k: {Nat.is_le(8n, U32.to_nat(k)) == True{} : Bool} = Ct.nat.lt.to_le(8n, U32.to_nat(k), (%Wd.u32.lt.to_nat_eq(8, k) : {_ == True{} : Bool}; eg))
      +p8r = u32.sub.add_eq(k, 8, h8k)
      +hnc_8r = K.p2.fst({H.carry(U32.sub(k, 8), 8) == False{} : Bool}, {U32.add(U32.sub(k, 8), 8) == k : U32}, p8r)
      +e8r = K.p2.snd({H.carry(U32.sub(k, 8), 8) == False{} : Bool}, {U32.add(U32.sub(k, 8), 8) == k : U32}, p8r)
      +hnc_8r_c: {H.carry(8, U32.sub(k, 8)) == False{} : Bool} = (%XMm.carry.comm(U32.sub(k, 8), 8) : {_ == False{} : Bool}; hnc_8r)
      +e8r_c: {U32.add(8, U32.sub(k, 8)) == k : U32} = Equal.trans(U32, U32.add(8, U32.sub(k, 8)), U32.add(U32.sub(k, 8), 8), k, u32.add.comm(8, U32.sub(k, 8)), e8r)
      +hnc_all: {H.carry(base, U32.add(8, U32.sub(k, 8))) == False{} : Bool} = (%Equal.sym(U32, U32.add(8, U32.sub(k, 8)), k, e8r_c) : {H.carry(base, _) == False{} : Bool}; hnc_bk)
      +hle_pk8: {U32.is_le(U32.add(base, U32.add(8, U32.sub(k, 8))), peak0) == True{} : Bool} = (%Equal.sym(U32, U32.add(8, U32.sub(k, 8)), k, e8r_c) : {U32.is_le(U32.add(base, _), peak0) == True{} : Bool}; hle_pk)
      +eov_len: {List.length(&2, Sx.Wasm.Value, ov) == U32.to_nat(U32.sub(k, 8)) : Nat} =
        Equal.trans(Nat, List.length(&2, Sx.Wasm.Value, ov), Nat.sub(List.length(&2, Sx.Wasm.Value, args), 8n), U32.to_nat(U32.sub(k, 8)),
          drop.len(8n, args),
          Equal.trans(Nat, Nat.sub(List.length(&2, Sx.Wasm.Value, args), 8n), Nat.sub(U32.to_nat(k), 8n), U32.to_nat(U32.sub(k, 8)),
            Equal.cong(Nat, Nat, z => Nat.sub(z, 8n), List.length(&2, Sx.Wasm.Value, args), U32.to_nat(k), eargs_len),
            Equal.sym(Nat, U32.to_nat(U32.sub(k, 8)), Nat.sub(U32.to_nat(k), 8n), Op.u32.sub.to_nat(k, 8, h8k))))
      +hsa_ov: Ca.ShiftArgs(rs, xb, rbp, ctx, base, 8, ov) =
        (%Ca.u32.zero_add(8) : Ca.ShiftArgs(rs, xb, rbp, ctx, base, _, ov); shift_args.drop(8n, args, rs, xb, rbp, ctx, base, 0, hsa))
      shift_args.to_spill_and_fit(ov, rs, xb, rbp, ctx, base, 8, U32.sub(k, 8), peak0, hsf, hlt_ms, hpk_lt, {==}, hnc_8r_c, hnc_all, hle_pk8, eov_len, hsa_ov)

def prep_args(+rs: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +m: U32, +peak0: U32,
  +d: U32, +k: U32, +tv: Bool, +stk: Vals(), +vs: List<&2, Bool>, +vs_rest: List<&2, Bool>, +w: Nat,
  +hpops: {V.Pops(U32.to_nat(k), tv, vs) == Some{vs_rest} : Maybe<&2, List<&2, Bool>>},
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le_pk: {U32.is_le(d, peak0) == True{} : Bool},
  +hk_le_w: {Nat.is_le(U32.to_nat(k), 2n+w) == True{} : Bool},
  +hw: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool},
  hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst: Wd.StackTyped(stk, vs)) ->
  PrepArgs<rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, k, tv, stk, vs_rest, w>:
  +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +base = U32.sub(d, k)
  +elen_sv: {List.length(&2, Sx.Wasm.Value, stk) == List.length(&2, Bool, vs) : Nat} = Wd.stack_typed.len(stk, vs, hst)
  +hkle_d: {Nat.is_le(U32.to_nat(k), U32.to_nat(d)) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(d), List.length(&2, Sx.Wasm.Value, stk), hd_len) : {Nat.is_le(U32.to_nat(k), _) == True{} : Bool};
     %Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, stk), List.length(&2, Bool, vs), elen_sv) : {Nat.is_le(U32.to_nat(k), _) == True{} : Bool};
     pops.len_ge(U32.to_nat(k), tv, vs, vs_rest, hpops))
  +pbk = u32.sub.add_eq(d, k, hkle_d)
  +hnc_bk = K.p2.fst({H.carry(base, k) == False{} : Bool}, {U32.add(base, k) == d : U32}, pbk)
  +ebk_eq = K.p2.snd({H.carry(base, k) == False{} : Bool}, {U32.add(base, k) == d : U32}, pbk)
  +hbase_le_d: {U32.is_le(base, d) == True{} : Bool} =
    (%ebk_eq : {U32.is_le(base, _) == True{} : Bool}; Op.u32.ge.to_le(U32.add(base, k), base, XMm.u32.add.ge_l(base, k, hnc_bk)))
  +hbase_lt2g: {U32.is_lt(base, 2147483648) == True{} : Bool} =
    Op.u32.le_lt_lt(base, peak0, 2147483648, Op.u32.le.trans(base, d, peak0, hbase_le_d, hd_le_pk), hpk_lt)
  +ebase_stk: {List.length(&2, Sx.Wasm.Value, stk) == Nat.add(U32.to_nat(k), U32.to_nat(base)) : Nat} =
    Equal.trans(Nat, List.length(&2, Sx.Wasm.Value, stk), U32.to_nat(d), Nat.add(U32.to_nat(k), U32.to_nat(base)),
      Equal.sym(Nat, U32.to_nat(d), List.length(&2, Sx.Wasm.Value, stk), hd_len),
      Equal.trans(Nat, U32.to_nat(d), Nat.add(U32.to_nat(base), U32.to_nat(k)), Nat.add(U32.to_nat(k), U32.to_nat(base)),
        Equal.trans(Nat, U32.to_nat(d), U32.to_nat(U32.add(base, k)), Nat.add(U32.to_nat(base), U32.to_nat(k)),
          Equal.cong(U32, Nat, z => U32.to_nat(z), d, U32.add(base, k), Equal.sym(U32, U32.add(base, k), d, ebk_eq)),
          u32.add.to_nat_u32(base, k, hnc_bk)),
        K.add.comm(U32.to_nat(base), U32.to_nat(k))))
  +hfit_stk: {N.fits(32n, List.length(&2, Sx.Wasm.Value, stk)) == True{} : Bool} =
    (%hd_len : {N.fits(32n, _) == True{} : Bool}; Ca.u32.to_nat.fits32(d))
  +raw = split_args.raw(U32.to_nat(k), tv, stk, vs, vs_rest, rs, xb, rbp, ctx, base, hfit_stk, ebase_stk, hpops, hstk, hst)
  +args = List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k)))
  +stk_rest = List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(k))
  +reg_vs = List.take(&2, Sx.Wasm.Value, args, 8n)
  +over_vs = List.drop(&2, Sx.Wasm.Value, args, 8n)
  +eapp: {K.app(Sx.Wasm.Value, reg_vs, over_vs) == args : Vals()} = take_drop.app(8n, args)
  +hk_le32k: {U32.is_le(k, 32770) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_le(k, 32770), Nat.is_le(U32.to_nat(k), U32.to_nat(32770)), Wd.u32.le.to_nat_eq(k, 32770)) : {_ == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(32770), 2n+U32.to_nat(32768), u32.to_nat_32770()) : {Nat.is_le(U32.to_nat(k), _) == True{} : Bool};
     K.le.trans(U32.to_nat(k), 2n+w, 2n+Nt.Fun.limit(), hk_le_w, hw))
  +hsf: Op.SpillsFit(ctx, peak0) = (hnc, (hlt, Op.u32.le.refl(Ob.Spills.of(peak0))))
  +hle_bk_pk: {U32.is_le(U32.add(base, k), peak0) == True{} : Bool} = (%Equal.sym(U32, U32.add(base, k), d, ebk_eq) : {U32.is_le(_, peak0) == True{} : Bool}; hd_le_pk)
  split_args.raw.use(PrepArgs<rs, xb, rbp, ctx, d, k, tv, stk, vs_rest, w>, rs, xb, rbp, ctx, base, tv, stk, U32.to_nat(k), vs_rest, raw,
    +hargs_len0 => ebase_len => hstk_rest => hst_rest => hargs_t0 => +hsa =>
      +hargs_len: {List.length(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, reg_vs, over_vs)) == U32.to_nat(k) : Nat} =
        (%Equal.sym(Vals(), K.app(Sx.Wasm.Value, reg_vs, over_vs), args, eapp) : {List.length(&2, Sx.Wasm.Value, _) == U32.to_nat(k) : Nat}; hargs_len0)
      +hargs_t: Xs.AllTyped(K.app(Sx.Wasm.Value, reg_vs, over_vs), tv) =
        (%Equal.sym(Vals(), K.app(Sx.Wasm.Value, reg_vs, over_vs), args, eapp) : Xs.AllTyped(_, tv); hargs_t0)
      +erlen = split8.reg_len(args, k, hargs_len0)
      +eolen = split8.over_len(args, k, hargs_len0)
      +erlen8 = split8.reg_len8(args, k, hargs_len0)
      +hreg_fit = split8.reg_fit(args, k, hargs_len0)
      +hov_loc = split8.over_loc_fit(args, k, hk_le32k, hargs_len0)
      +hov_fit = split8.over_fit(args, k, hk_le32k, hargs_len0)
      +hsh_reg = shift_args.take(8n, args, rs, xb, rbp, ctx, base, 0, hsa)
      +hmin_le_k: {U32.is_le(U32.min(k, 8), k) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_le(U32.min(k, 8), k), Nat.is_le(U32.to_nat(U32.min(k, 8)), U32.to_nat(k)), Wd.u32.le.to_nat_eq(U32.min(k, 8), k)) : {_ == True{} : Bool};
         %Equal.sym(Nat, U32.to_nat(U32.min(k, 8)), Nat.min(U32.to_nat(k), 8n), u32.min.to_nat(k, 8)) : {Nat.is_le(_, U32.to_nat(k)) == True{} : Bool};
         (%Equal.trans(Nat, List.length(&2, Sx.Wasm.Value, reg_vs), Nat.min(List.length(&2, Sx.Wasm.Value, args), 8n), Nat.min(U32.to_nat(k), 8n),
            take.len(8n, args), Equal.cong(Nat, Nat, z => Nat.min(z, 8n), List.length(&2, Sx.Wasm.Value, args), U32.to_nat(k), hargs_len0)) : {Nat.is_le(_, U32.to_nat(k)) == True{} : Bool};
          %hargs_len0 : {Nat.is_le(List.length(&2, Sx.Wasm.Value, reg_vs), _) == True{} : Bool};
          %Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, args), Nat.add(List.length(&2, Sx.Wasm.Value, reg_vs), List.length(&2, Sx.Wasm.Value, over_vs)),
            Equal.trans(Nat, List.length(&2, Sx.Wasm.Value, args), List.length(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, reg_vs, over_vs)), Nat.add(List.length(&2, Sx.Wasm.Value, reg_vs), List.length(&2, Sx.Wasm.Value, over_vs)),
              Equal.cong(Vals(), Nat, z => List.length(&2, Sx.Wasm.Value, z), args, K.app(Sx.Wasm.Value, reg_vs, over_vs), Equal.sym(Vals(), K.app(Sx.Wasm.Value, reg_vs, over_vs), args, eapp)),
              K.len.app(Sx.Wasm.Value, reg_vs, over_vs))) : {Nat.is_le(List.length(&2, Sx.Wasm.Value, reg_vs), _) == True{} : Bool};
          K.le.add(List.length(&2, Sx.Wasm.Value, reg_vs), List.length(&2, Sx.Wasm.Value, over_vs))))
      +hnc_0m: {H.carry(0, U32.min(k, 8)) == False{} : Bool} = XMm.carry.zero.l(U32.min(k, 8))
      +hnc_b0m: {H.carry(base, U32.add(0, U32.min(k, 8))) == False{} : Bool} =
        (%Equal.sym(U32, U32.add(0, U32.min(k, 8)), U32.min(k, 8), Ca.u32.zero_add(U32.min(k, 8))) : {H.carry(base, _) == False{} : Bool};
         Op.u32.carry.le(base, U32.min(k, 8), k, hmin_le_k, hnc_bk))
      +hle_b0m_pk: {U32.is_le(U32.add(base, U32.add(0, U32.min(k, 8))), peak0) == True{} : Bool} =
        (%Equal.sym(U32, U32.add(0, U32.min(k, 8)), U32.min(k, 8), Ca.u32.zero_add(U32.min(k, 8))) : {U32.is_le(U32.add(base, _), peak0) == True{} : Bool};
         Op.u32.le.trans(U32.add(base, U32.min(k, 8)), U32.add(base, k), peak0, u32.add.le_r(base, U32.min(k, 8), k, hmin_le_k, hnc_bk), hle_bk_pk))
      +hsh_fit = shift_spill_fit.go(reg_vs, ctx, base, 0, U32.min(k, 8), peak0, hsf, hlt, hnc_0m, hnc_b0m, hle_b0m_pk, erlen)
      +pov = prep_args.over.if(U32.is_lt(8, k), rs, xb, rbp, ctx, base, k, peak0, args, {==}, hsf, hlt, hpk_lt, hnc_bk, hle_bk_pk, hargs_len0, hsa)
      +hsp_ov = K.p2.fst(Ca.SpillArgs(xb, rbp, Ob.Spill.slot(ctx, U32.add(base, 8)), over_vs),
        Op.LocalsFit(Ob.Spill.slot(ctx, U32.add(base, 8)), over_vs, U32.inc(Ob.Frame.slots(ctx))), pov)
      +hsp_ov_fit = K.p2.snd(Ca.SpillArgs(xb, rbp, Ob.Spill.slot(ctx, U32.add(base, 8)), over_vs),
        Op.LocalsFit(Ob.Spill.slot(ctx, U32.add(base, 8)), over_vs, U32.inc(Ob.Frame.slots(ctx))), pov)
      +hr_le8: {Nat.is_le(List.length(&2, Sx.Wasm.Value, reg_vs), 8n) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, reg_vs), Nat.min(List.length(&2, Sx.Wasm.Value, args), 8n), take.len(8n, args)) : {Nat.is_le(_, 8n) == True{} : Bool};
         nat.min.le_r(List.length(&2, Sx.Wasm.Value, args), 8n))
      +ho_le_w: {Nat.is_le(List.length(&2, Sx.Wasm.Value, over_vs), w) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, over_vs), Nat.sub(List.length(&2, Sx.Wasm.Value, args), 8n), drop.len(8n, args)) : {Nat.is_le(_, w) == True{} : Bool};
         %Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, args), U32.to_nat(k), hargs_len0) : {Nat.is_le(Nat.sub(_, 8n), w) == True{} : Bool};
         nat.sub.le_of_le_add2(U32.to_nat(k), w, hk_le_w))
      PrepArgs{args, stk_rest, reg_vs, over_vs, {==}, {==}, eapp, hargs_len, ebase_len, hbase_le_d, hbase_lt2g,
        hstk_rest, hst_rest, hargs_t, erlen, eolen, erlen8, hreg_fit, hov_loc, hov_fit, hsh_reg, hsh_fit, hsp_ov, hsp_ov_fit, hr_le8, ho_le_w})

# Step-bound arithmetic for Section 3.4: caller + prologue <= K_step(w) = 64 + 12*w
def nat.mul.mono_r(c: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(c, a), Nat.mul(c, b)) == True{} : Bool}:
  match c:
    case 0n: {==}
    case 1n++p: Ca.nat.le.add_both(a, b, Nat.mul(p, a), Nat.mul(p, b), h, nat.mul.mono_r(p, a, b, h))

def nat.mul.add_l(a: Nat, +b: Nat, +x: Nat) -> {Nat.add(Nat.mul(a, x), Nat.mul(b, x)) == Nat.mul(Nat.add(a, b), x) : Nat}:
  match a:
    case 0n: {==}
    case 1n++p:
      Equal.trans(Nat, Nat.add(Nat.add(x, Nat.mul(p, x)), Nat.mul(b, x)),
        Nat.add(x, Nat.add(Nat.mul(p, x), Nat.mul(b, x))),
        Nat.add(x, Nat.mul(Nat.add(p, b), x)),
        K.add.assoc(x, Nat.mul(p, x), Nat.mul(b, x)),
        Equal.cong(Nat, Nat, z => Nat.add(x, z), Nat.add(Nat.mul(p, x), Nat.mul(b, x)), Nat.mul(Nat.add(p, b), x), nat.mul.add_l(p, b, x)))

def nat.mul6_add6(+x: Nat) -> {Nat.add(Nat.mul(6n, x), Nat.mul(6n, x)) == Nat.mul(12n, x) : Nat}:
  nat.mul.add_l(6n, 6n, x)

def call_steps.le_k_step(+k1: Nat, +k2: Nat, +c1: Nat, +nr: Nat, +no: Nat, +w: Nat,
  +hc1: {Nat.is_le(c1, 21n) == True{} : Bool},
  +hr8: {Nat.is_le(nr, 8n) == True{} : Bool},
  +how: {Nat.is_le(no, w) == True{} : Bool},
  +hk1: {Nat.is_le(k1, Nat.add(c1, Nat.add(Nat.mul(2n, nr), Nat.mul(6n, no)))) == True{} : Bool},
  +hk2: {Nat.is_le(k2, Nat.add(7n, Nat.add(nr, Nat.mul(6n, no)))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(k1, k2), K_step(w)) == True{} : Bool}:
  +h1: {Nat.is_le(k1, Nat.add(37n, Nat.mul(6n, w))) == True{} : Bool} =
    K.le.trans(k1, Nat.add(c1, Nat.add(Nat.mul(2n, nr), Nat.mul(6n, no))), Nat.add(37n, Nat.mul(6n, w)), hk1,
      (%K.add.assoc(21n, 16n, Nat.mul(6n, w)) : {Nat.is_le(Nat.add(c1, Nat.add(Nat.mul(2n, nr), Nat.mul(6n, no))), _) == True{} : Bool};
       Ca.nat.le.add_both(c1, 21n, Nat.add(Nat.mul(2n, nr), Nat.mul(6n, no)), Nat.add(16n, Nat.mul(6n, w)), hc1,
         Ca.nat.le.add_both(Nat.mul(2n, nr), 16n, Nat.mul(6n, no), Nat.mul(6n, w), nat.mul.mono_r(2n, nr, 8n, hr8), nat.mul.mono_r(6n, no, w, how)))))
  +h2: {Nat.is_le(k2, Nat.add(15n, Nat.mul(6n, w))) == True{} : Bool} =
    K.le.trans(k2, Nat.add(7n, Nat.add(nr, Nat.mul(6n, no))), Nat.add(15n, Nat.mul(6n, w)), hk2,
      (%K.add.assoc(7n, 8n, Nat.mul(6n, w)) : {Nat.is_le(Nat.add(7n, Nat.add(nr, Nat.mul(6n, no))), _) == True{} : Bool};
       Ca.nat.le.add_both(7n, 7n, Nat.add(nr, Nat.mul(6n, no)), Nat.add(8n, Nat.mul(6n, w)), {==},
         Ca.nat.le.add_both(nr, 8n, Nat.mul(6n, no), Nat.mul(6n, w), hr8, nat.mul.mono_r(6n, no, w, how)))))
  +esum: {Nat.add(Nat.add(37n, Nat.mul(6n, w)), Nat.add(15n, Nat.mul(6n, w))) == Nat.add(52n, Nat.mul(12n, w)) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(37n, Nat.mul(6n, w)), Nat.add(15n, Nat.mul(6n, w))),
      Nat.add(37n, Nat.add(Nat.mul(6n, w), Nat.add(15n, Nat.mul(6n, w)))),
      Nat.add(52n, Nat.mul(12n, w)),
      K.add.assoc(37n, Nat.mul(6n, w), Nat.add(15n, Nat.mul(6n, w))),
      Equal.trans(Nat, Nat.add(37n, Nat.add(Nat.mul(6n, w), Nat.add(15n, Nat.mul(6n, w)))),
        Nat.add(37n, Nat.add(15n, Nat.add(Nat.mul(6n, w), Nat.mul(6n, w)))),
        Nat.add(52n, Nat.mul(12n, w)),
        Equal.cong(Nat, Nat, z => Nat.add(37n, z), Nat.add(Nat.mul(6n, w), Nat.add(15n, Nat.mul(6n, w))), Nat.add(15n, Nat.add(Nat.mul(6n, w), Nat.mul(6n, w))),
          Equal.trans(Nat, Nat.add(Nat.mul(6n, w), Nat.add(15n, Nat.mul(6n, w))), Nat.add(Nat.add(Nat.mul(6n, w), 15n), Nat.mul(6n, w)), Nat.add(15n, Nat.add(Nat.mul(6n, w), Nat.mul(6n, w))),
            Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(6n, w), 15n), Nat.mul(6n, w)), Nat.add(Nat.mul(6n, w), Nat.add(15n, Nat.mul(6n, w))), K.add.assoc(Nat.mul(6n, w), 15n, Nat.mul(6n, w))),
            Equal.trans(Nat, Nat.add(Nat.add(Nat.mul(6n, w), 15n), Nat.mul(6n, w)), Nat.add(Nat.add(15n, Nat.mul(6n, w)), Nat.mul(6n, w)), Nat.add(15n, Nat.add(Nat.mul(6n, w), Nat.mul(6n, w))),
              Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(6n, w)), Nat.add(Nat.mul(6n, w), 15n), Nat.add(15n, Nat.mul(6n, w)), K.add.comm(Nat.mul(6n, w), 15n)),
              K.add.assoc(15n, Nat.mul(6n, w), Nat.mul(6n, w))))),
        Equal.trans(Nat, Nat.add(37n, Nat.add(15n, Nat.add(Nat.mul(6n, w), Nat.mul(6n, w)))),
          Nat.add(52n, Nat.add(Nat.mul(6n, w), Nat.mul(6n, w))),
          Nat.add(52n, Nat.mul(12n, w)),
          Equal.sym(Nat, Nat.add(52n, Nat.add(Nat.mul(6n, w), Nat.mul(6n, w))), Nat.add(37n, Nat.add(15n, Nat.add(Nat.mul(6n, w), Nat.mul(6n, w)))),
            K.add.assoc(37n, 15n, Nat.add(Nat.mul(6n, w), Nat.mul(6n, w)))),
          Equal.cong(Nat, Nat, z => Nat.add(52n, z), Nat.add(Nat.mul(6n, w), Nat.mul(6n, w)), Nat.mul(12n, w), nat.mul6_add6(w)))))
  K.le.trans(Nat.add(k1, k2), Nat.add(52n, Nat.mul(12n, w)), K_step(w),
    (%esum : {Nat.is_le(Nat.add(k1, k2), _) == True{} : Bool};
     Ca.nat.le.add_both(k1, Nat.add(37n, Nat.mul(6n, w)), k2, Nat.add(15n, Nat.mul(6n, w)), h1, h2)),
    Ca.nat.le.add_both(52n, 64n, Nat.mul(12n, w), Nat.mul(12n, w), {==}, K.le.refl(Nat.mul(12n, w))))

def call_stop_steps.le_k_step(+k1: Nat, +c1: Nat, +nr: Nat, +no: Nat, +w: Nat,
  +hc1: {Nat.is_le(c1, 21n) == True{} : Bool},
  +hr8: {Nat.is_le(nr, 8n) == True{} : Bool},
  +how: {Nat.is_le(no, w) == True{} : Bool},
  +hk1: {Nat.is_le(k1, Nat.add(c1, Nat.add(Nat.mul(2n, nr), Nat.mul(6n, no)))) == True{} : Bool}) ->
  {Nat.is_le(1n+k1, K_step(w)) == True{} : Bool}:
  +h1: {Nat.is_le(k1, Nat.add(37n, Nat.mul(6n, w))) == True{} : Bool} =
    K.le.trans(k1, Nat.add(c1, Nat.add(Nat.mul(2n, nr), Nat.mul(6n, no))), Nat.add(37n, Nat.mul(6n, w)), hk1,
      (%K.add.assoc(21n, 16n, Nat.mul(6n, w)) : {Nat.is_le(Nat.add(c1, Nat.add(Nat.mul(2n, nr), Nat.mul(6n, no))), _) == True{} : Bool};
       Ca.nat.le.add_both(c1, 21n, Nat.add(Nat.mul(2n, nr), Nat.mul(6n, no)), Nat.add(16n, Nat.mul(6n, w)), hc1,
         Ca.nat.le.add_both(Nat.mul(2n, nr), 16n, Nat.mul(6n, no), Nat.mul(6n, w), nat.mul.mono_r(2n, nr, 8n, hr8), nat.mul.mono_r(6n, no, w, how)))))
  +h6_12: {Nat.is_le(Nat.mul(6n, w), Nat.mul(12n, w)) == True{} : Bool} =
    (%nat.mul6_add6(w) : {Nat.is_le(Nat.mul(6n, w), _) == True{} : Bool};
     K.le.add(Nat.mul(6n, w), Nat.mul(6n, w)))
  K.le.trans(1n+k1, Nat.add(38n, Nat.mul(6n, w)), K_step(w), h1,
    Ca.nat.le.add_both(38n, 64n, Nat.mul(6n, w), Nat.mul(12n, w), {==}, h6_12))

# --- 3.4B: Signature/invoke bridges and sim.step.call (fast & slow) ---

def cred.of_ge1(+k: Nat, +tl1: Nat, +tl0: Nat,
  hk: {Nat.is_ge(k, 1n) == True{} : Bool},
  htl: {Nat.is_le(tl1, tl0) == True{} : Bool}) ->
  {Nat.is_le(1n+tl1, Nat.add(k, tl0)) == True{} : Bool}:
  Ca.nat.le.add_both(1n, k, tl1, tl0, nat.ge.to_le(k, 1n, hk), htl)

def list.get_lt_len(-A: Data, xs: List<&2, A>, i: Nat, +x: A,
  h: {List.get(&2, A, xs, i) == Some{x} : Maybe<&2, A>}) ->
  {Nat.is_lt(i, List.length(&2, A, xs)) == True{} : Bool}:
  match xs i h:
    case Nil{} +j h0: K.none.some(A, {Nat.is_lt(j, 0n) == True{} : Bool}, x, h0)
    case Con{_, _} 0n _: {==}
    case Con{_, +rest} 1n+j h0: list.get_lt_len(A, rest, j, x, h0)

def fns.types_len(fs: List<&2, F.Fn>) ->
  {List.length(&2, U32, F.Fns.types(fs)) == List.length(&2, F.Fn, fs) : Nat}:
  match fs:
    case Nil{}: {==}
    case Con{_, +rest}: Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, F.Fns.types(rest)), List.length(&2, F.Fn, rest), fns.types_len(rest))

def sig_of.unpack(mt: Maybe<&2, U32>, +ts: List<&2, It.Ty>, +ty: It.Ty,
  h: {V.Sig.of(ts, mt) == Some{ty} : Maybe<&2, It.Ty>}) ->
  Sigma<&2, &2, U32, t => K.P2({mt == Some{t} : Maybe<&2, U32>}, {Vd.Wasm.at(It.Ty, ts, t) == Some{ty} : Maybe<&2, It.Ty>})>:
  match mt h:
    case None{} h0: K.none.some(It.Ty, Sigma<&2, &2, U32, t => K.P2({None{} == Some{t} : Maybe<&2, U32>}, {Vd.Wasm.at(It.Ty, ts, t) == Some{ty} : Maybe<&2, It.Ty>})>, ty, h0)
    case Some{+t} h0: (t, ({==}, h0))

def cn_sig.unpack.go(+sw: SimWorld, +u: U32, +p_nat: Nat, +tw_cal: Bool,
  +hnf27: {N.fits(27n, List.length(&2, Sl.Slot, SimWorld.ss(sw))) == True{} : Bool},
  p: Sigma<&2, &2, U32, t => K.P2({Vd.Wasm.at(U32, F.Fns.types(Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw))), u) == Some{t} : Maybe<&2, U32>},
                                  {V.Cn.type(SimWorld.cn(sw), t) == Some{It.Ty{p_nat, tw_cal}} : Maybe<&2, It.Ty>})>) ->
  Sigma<&2, &2, U32, t =>
    K.P2({U32.is_lt(u, SimWorld.nf(sw)) == True{} : Bool},
    K.P2({List.get(&2, U32, F.Fns.types(Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw))), U32.to_nat(u)) == Some{t} : Maybe<&2, U32>},
         {V.Cn.type(SimWorld.cn(sw), t) == Some{It.Ty{p_nat, tw_cal}} : Maybe<&2, It.Ty>}))>:
  (+t, (+e_at, ht)) = p
  +ss = SimWorld.ss(sw)
  +fs = Sl.Slots.fns(ss, SimWorld.n(sw))
  +eget: {List.get(&2, U32, F.Fns.types(fs), U32.to_nat(u)) == Some{t} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, F.Fns.types(fs), U32.to_nat(u)), Vd.Wasm.at(U32, F.Fns.types(fs), u), Some{t},
      Equal.sym(Maybe<&2, U32>, Vd.Wasm.at(U32, F.Fns.types(fs), u), List.get(&2, U32, F.Fns.types(fs), U32.to_nat(u)), vat.get(U32, F.Fns.types(fs), u)), e_at)
  +hlt_ft: {Nat.is_lt(U32.to_nat(u), List.length(&2, U32, F.Fns.types(fs))) == True{} : Bool} =
    list.get_lt_len(U32, F.Fns.types(fs), U32.to_nat(u), t, eget)
  +elen: {List.length(&2, U32, F.Fns.types(fs)) == List.length(&2, Sl.Slot, ss) : Nat} =
    Equal.trans(Nat, List.length(&2, U32, F.Fns.types(fs)), List.length(&2, F.Fn, fs), List.length(&2, Sl.Slot, ss),
      fns.types_len(fs), slots.fns.len(ss, SimWorld.n(sw)))
  +enf_nat: {U32.to_nat(SimWorld.nf(sw)) == List.length(&2, Sl.Slot, ss) : Nat} =
    I.to.from(List.length(&2, Sl.Slot, ss), N.fits.more(27n, 5n, List.length(&2, Sl.Slot, ss), hnf27))
  +hlt_nf: {U32.is_lt(u, SimWorld.nf(sw)) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_lt(u, SimWorld.nf(sw)), Nat.is_lt(U32.to_nat(u), U32.to_nat(SimWorld.nf(sw))), Wd.u32.lt.to_nat_eq(u, SimWorld.nf(sw))) : {_ == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(SimWorld.nf(sw)), List.length(&2, Sl.Slot, ss), enf_nat) : {Nat.is_lt(U32.to_nat(u), _) == True{} : Bool};
     %elen : {Nat.is_lt(U32.to_nat(u), _) == True{} : Bool}; hlt_ft)
  (t, (hlt_nf, (eget, ht)))

def cn_sig.unpack(+sw: SimWorld, +u: U32, +p_nat: Nat, +tw_cal: Bool,
  +hnf27: {N.fits(27n, List.length(&2, Sl.Slot, SimWorld.ss(sw))) == True{} : Bool},
  +h: {V.Cn.sig(SimWorld.cn(sw), u) == Some{It.Ty{p_nat, tw_cal}} : Maybe<&2, It.Ty>}) ->
  Sigma<&2, &2, U32, t =>
    K.P2({U32.is_lt(u, SimWorld.nf(sw)) == True{} : Bool},
    K.P2({List.get(&2, U32, F.Fns.types(Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw))), U32.to_nat(u)) == Some{t} : Maybe<&2, U32>},
         {V.Cn.type(SimWorld.cn(sw), t) == Some{It.Ty{p_nat, tw_cal}} : Maybe<&2, It.Ty>}))>:
  cn_sig.unpack.go(sw, u, p_nat, tw_cal, hnf27,
    sig_of.unpack(Vd.Wasm.at(U32, F.Fns.types(Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw))), u), Mp.Types(SimWorld.w(sw)), It.Ty{p_nat, tw_cal}, h))

def call_after.unpack(mp: Maybe<&2, List<&2, Bool>>, +v: Bool, +rest: List<&2, C.As>, +cn: V.Cn, +tw: Bool, +tout: T.Out,
  h: {T.Call.after(mp, v, r => T.As.typed(rest, cn, tw, r)) == Some{tout} : Maybe<&2, T.Out>}) ->
  Sigma<&2, &2, List<&2, Bool>, vs_r =>
    K.P2({mp == Some{vs_r} : Maybe<&2, List<&2, Bool>>},
         {T.As.typed(rest, cn, tw, Con{v, vs_r}) == Some{tout} : Maybe<&2, T.Out>})>:
  match mp h:
    case None{} h0:
      K.none.some(T.Out, Sigma<&2, &2, List<&2, Bool>, vs_r => K.P2({None{} == Some{vs_r} : Maybe<&2, List<&2, Bool>>}, {T.As.typed(rest, cn, tw, Con{v, vs_r}) == Some{tout} : Maybe<&2, T.Out>})>, tout, h0)
    case Some{+vr} h0: (vr, ({==}, h0))

def call_typed.unpack.after(+p: Nat, +v: Bool, +vs: List<&2, Bool>, +rest: List<&2, C.As>, +cn: V.Cn, +tw: Bool, +tout: T.Out,
  q: Sigma<&2, &2, List<&2, Bool>, vs_r => K.P2({V.Pops(p, v, vs) == Some{vs_r} : Maybe<&2, List<&2, Bool>>}, {T.As.typed(rest, cn, tw, Con{v, vs_r}) == Some{tout} : Maybe<&2, T.Out>})>) ->
  Sigma<&2, &2, Nat, p0 =>
  Sigma<&2, &2, Bool, v0 =>
  Sigma<&2, &2, List<&2, Bool>, vs_r =>
    K.P2({Some{It.Ty{p, v}} == Some{It.Ty{p0, v0}} : Maybe<&2, It.Ty>},
    K.P2({V.Pops(p0, v0, vs) == Some{vs_r} : Maybe<&2, List<&2, Bool>>},
         {T.As.typed(rest, cn, tw, Con{v0, vs_r}) == Some{tout} : Maybe<&2, T.Out>}))>>>:
  (+vr, (ep, ht)) = q
  (p, (v, (vr, ({==}, (ep, ht)))))

def call_typed.unpack.go(ms: Maybe<&2, It.Ty>, +vs: List<&2, Bool>, +rest: List<&2, C.As>, +cn: V.Cn, +tw: Bool, +tout: T.Out,
  h: {T.Call.typed(ms, vs, r => T.As.typed(rest, cn, tw, r)) == Some{tout} : Maybe<&2, T.Out>}) ->
  Sigma<&2, &2, Nat, p =>
  Sigma<&2, &2, Bool, v =>
  Sigma<&2, &2, List<&2, Bool>, vs_r =>
    K.P2({ms == Some{It.Ty{p, v}} : Maybe<&2, It.Ty>},
    K.P2({V.Pops(p, v, vs) == Some{vs_r} : Maybe<&2, List<&2, Bool>>},
         {T.As.typed(rest, cn, tw, Con{v, vs_r}) == Some{tout} : Maybe<&2, T.Out>}))>>>:
  match ms h:
    case None{} h0:
      K.none.some(T.Out, Sigma<&2, &2, Nat, p => Sigma<&2, &2, Bool, v => Sigma<&2, &2, List<&2, Bool>, vs_r =>
        K.P2({None{} == Some{It.Ty{p, v}} : Maybe<&2, It.Ty>}, K.P2({V.Pops(p, v, vs) == Some{vs_r} : Maybe<&2, List<&2, Bool>>}, {T.As.typed(rest, cn, tw, Con{v, vs_r}) == Some{tout} : Maybe<&2, T.Out>}))>>>, tout, h0)
    case Some{It.Ty{+p, +v}} h0:
      call_typed.unpack.after(p, v, vs, rest, cn, tw, tout, call_after.unpack(V.Pops(p, v, vs), v, rest, cn, tw, tout, h0))

def ty_arity_eq.eq(+ms: Maybe<&2, It.Ty>, +p: Nat, +v: Bool, +k: U32,
  +ems: {ms == Some{It.Ty{p, v}} : Maybe<&2, It.Ty>},
  h: {Wd.Ty.arity_eq(ms, k) == True{} : Bool}) -> {p == U32.to_nat(k) : Nat}:
  +heq: {Nat.is_eq(p, U32.to_nat(k)) == True{} : Bool} = (%ems : {Wd.Ty.arity_eq(_, k) == True{} : Bool}; h)
  K.eq.nat(p, U32.to_nat(k), heq)

def body.func_eq(b: Em.Body, +n: Nu.Nums) ->
  {F.Fn.func(Lo.Low.fn(b, n)) == Sx.Wasm.Func{Wd.Body.t(b), F.Locals.types(Wd.Body.ls(b)), C.As.code(Lo.Low.code(Wd.Body.xs(b), n), Nil{})} : Sx.Wasm.Func}:
  match b:
    case Em.Body{_, _, _}: {==}

def list.rep_len(-A: Data, k: Nat, +x: A) -> {List.length(&2, A, List.replicate(A, k, x)) == k : Nat}:
  match k:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.replicate(A, p, x)), p, list.rep_len(A, p, x))

def list.drop0(-A: Data, xs: List<&2, A>) -> {List.drop(&2, A, xs, 0n) == xs : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def invoke.step_eq(+sw: SimWorld, +idx: U32, +s: Sl.Slot, +tail: Bool, +rest: List<&2, Sx.Wasm.Instr>,
  +wl: List<&2, Ex.Wasm.Label>, +stk: Vals(), +locs: Vals(), +ws: Ex.Wasm.Store,
  +p_ar: U32, +tw_cal: Bool,
  +efn: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), idx) == Some{F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), SimWorld.n(sw)))} : Maybe<&2, Sx.Wasm.Func>},
  +ht_cal: {V.Cn.type(SimWorld.cn(sw), Wd.Body.t(Sl.Slot.body(s))) == Some{It.Ty{U32.to_nat(p_ar), tw_cal}} : Maybe<&2, It.Ty>}) ->
  {Ex.Wasm.step.invoke(SimWorld.fx(sw), Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), idx), tail, rest, wl, 1n, stk, locs, ws) ==
   Ex.Wasm.step.called(tail,
     CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(p_ar)))),
     Ex.Wasm.Frame{rest, wl, 1n, List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(p_ar)), locs}, ws) : Ex.Wasm.Step}:
  +b = Sl.Slot.body(s)
  +t_cal = Wd.Body.t(b)
  +efn2: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), idx) ==
          Some{Sx.Wasm.Func{t_cal, F.Locals.types(Wd.Body.ls(b)), C.As.code(Lo.Low.code(Wd.Body.xs(b), SimWorld.n(sw)), Nil{})}} : Maybe<&2, Sx.Wasm.Func>} =
    Equal.trans(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), idx),
      Some{F.Fn.func(Lo.Low.fn(b, SimWorld.n(sw)))},
      Some{Sx.Wasm.Func{t_cal, F.Locals.types(Wd.Body.ls(b)), C.As.code(Lo.Low.code(Wd.Body.xs(b), SimWorld.n(sw)), Nil{})}},
      efn, Equal.cong(Sx.Wasm.Func, Maybe<&2, Sx.Wasm.Func>, z => Some{z}, F.Fn.func(Lo.Low.fn(b, SimWorld.n(sw))),
        Sx.Wasm.Func{t_cal, F.Locals.types(Wd.Body.ls(b)), C.As.code(Lo.Low.code(Wd.Body.xs(b), SimWorld.n(sw)), Nil{})}, body.func_eq(b, SimWorld.n(sw))))
  +ht_get: {List.get(&2, It.Ty, Mp.Types(SimWorld.w(sw)), U32.to_nat(t_cal)) == Some{It.Ty{U32.to_nat(p_ar), tw_cal}} : Maybe<&2, It.Ty>} =
    Equal.trans(Maybe<&2, It.Ty>, List.get(&2, It.Ty, Mp.Types(SimWorld.w(sw)), U32.to_nat(t_cal)), Vd.Wasm.at(It.Ty, Mp.Types(SimWorld.w(sw)), t_cal), Some{It.Ty{U32.to_nat(p_ar), tw_cal}},
      Equal.sym(Maybe<&2, It.Ty>, Vd.Wasm.at(It.Ty, Mp.Types(SimWorld.w(sw)), t_cal), List.get(&2, It.Ty, Mp.Types(SimWorld.w(sw)), U32.to_nat(t_cal)), vat.get(It.Ty, Mp.Types(SimWorld.w(sw)), t_cal)), ht_cal)
  +eft: {Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(SimWorld.fx(sw)), t_cal) == Some{It.Ty.type(It.Ty{U32.to_nat(p_ar), tw_cal})} : Maybe<&2, Sx.Wasm.Functype>} =
    (%Equal.sym(List<&2, Sx.Wasm.Functype>, Ex.Wasm.Fixed.types(SimWorld.fx(sw)), It.Tys.types(Mp.Types(SimWorld.w(sw))), SimWorld.efx_types(sw)) :
       {Ex.Wasm.at(Sx.Wasm.Functype, _, t_cal) == Some{It.Ty.type(It.Ty{U32.to_nat(p_ar), tw_cal})} : Maybe<&2, Sx.Wasm.Functype>};
     Equal.trans(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, It.Tys.types(Mp.Types(SimWorld.w(sw))), t_cal),
       List.get(&2, Sx.Wasm.Functype, It.Tys.types(Mp.Types(SimWorld.w(sw))), U32.to_nat(t_cal)),
       Some{It.Ty.type(It.Ty{U32.to_nat(p_ar), tw_cal})},
       at.get(Sx.Wasm.Functype, It.Tys.types(Mp.Types(SimWorld.w(sw))), t_cal),
       tys.types.get(Mp.Types(SimWorld.w(sw)), U32.to_nat(t_cal), It.Ty{U32.to_nat(p_ar), tw_cal}, ht_get)))
  %Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), idx),
     Some{Sx.Wasm.Func{t_cal, F.Locals.types(Wd.Body.ls(b)), C.As.code(Lo.Low.code(Wd.Body.xs(b), SimWorld.n(sw)), Nil{})}}, efn2) :
    {Ex.Wasm.step.invoke(SimWorld.fx(sw), _, tail, rest, wl, 1n, stk, locs, ws) ==
     Ex.Wasm.step.called(tail, CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(p_ar)))),
       Ex.Wasm.Frame{rest, wl, 1n, List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(p_ar)), locs}, ws) : Ex.Wasm.Step}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(SimWorld.fx(sw)), t_cal), Some{It.Ty.type(It.Ty{U32.to_nat(p_ar), tw_cal})}, eft) :
    {Ex.Wasm.step.invoke.of(_, F.Locals.types(Wd.Body.ls(b)), C.As.code(Lo.Low.code(Wd.Body.xs(b), SimWorld.n(sw)), Nil{}), tail, rest, wl, 1n, stk, locs, ws) ==
     Ex.Wasm.step.called(tail, CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(p_ar)))),
       Ex.Wasm.Frame{rest, wl, 1n, List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(p_ar)), locs}, ws) : Ex.Wasm.Step}
  %Equal.sym(Nat, List.length(&2, Sx.Wasm.Valtype, List.replicate(Sx.Wasm.Valtype, U32.to_nat(p_ar), It.Width.type(tw_cal))), U32.to_nat(p_ar),
     list.rep_len(Sx.Wasm.Valtype, U32.to_nat(p_ar), It.Width.type(tw_cal))) :
    {Ex.Wasm.step.called(tail,
       Ex.Wasm.Frame{C.As.code(Lo.Low.code(Wd.Body.xs(b), SimWorld.n(sw)), Nil{}), Nil{}, 1n, Nil{},
         K.app(Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, _)), Ex.Wasm.defaults(F.Locals.types(Wd.Body.ls(b))))},
       Ex.Wasm.Frame{rest, wl, 1n, List.drop(&2, Sx.Wasm.Value, stk, _), locs}, ws) ==
     Ex.Wasm.step.called(tail, CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(p_ar)))),
       Ex.Wasm.Frame{rest, wl, 1n, List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(p_ar)), locs}, ws) : Ex.Wasm.Step}
  {==}

def sim_env.hnf27(+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store,
  senv: SimEnv<sw, e, xb, ws>) -> {N.fits(27n, List.length(&2, Sl.Slot, SimWorld.ss(sw))) == True{} : Bool}:
  match senv:
    case SimEnv{_, _, _, _, _, _, (h, _), _, _, _, _, _}: h

def sim_env.hcalls(+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store,
  senv: SimEnv<sw, e, xb, ws>) -> CallsImp(SimWorld.e0_calls(sw), Ca.Env.calls(e)):
  match senv:
    case SimEnv{_, _, _, _, _, h, _, _, _, _, _, _}: h

def u32.pos_of_not_zero.go(n: Nat, +x: U32, +en: {U32.to_nat(x) == n : Nat}, h: {U32.is_zero(x) == False{} : Bool}) ->
  {U32.is_lt(0, x) == True{} : Bool}:
  match n en:
    case 0n e0:
      +ex0: {x == 0 : U32} =
        Equal.trans(U32, x, U32.from_nat(U32.to_nat(x)), 0, Equal.sym(U32, U32.from_nat(U32.to_nat(x)), x, Op.u32.from_to_nat(x)),
          Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(x), 0n, e0))
      K.ft({U32.is_lt(0, x) == True{} : Bool}, (%ex0 : {U32.is_zero(_) == False{} : Bool}; h))
    case 1n+p ep:
      %Equal.sym(Bool, U32.is_lt(0, x), Nat.is_lt(0n, U32.to_nat(x)), Wd.u32.lt.to_nat_eq(0, x)) : {_ == True{} : Bool}
      %Equal.sym(Nat, U32.to_nat(x), 1n+p, ep) : {Nat.is_lt(0n, _) == True{} : Bool}
      {==}

def sp1.le_slot1(+rbp: Word(64n), +rsp: Word(64n), +ctx: Ob.Ctx,
  +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +ersp: {rsp == Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)) : Word(64n)},
  +hlt: {U32.is_lt(U32.add(Op.Ctx.m(ctx), Op.Ctx.sp(ctx)), 4294967294) == True{} : Bool}) ->
  {XW.U64.le_u(Word.sub(64n, rsp, XW.U64.from_nat(8n)), Iv.SlotAddr(rbp, 1)) == True{} : Bool}:
  +fs = Ob.Frame.slots(ctx)
  +hfs_lt: {U32.is_lt(fs, 4294967295) == True{} : Bool} =
    K.p2.snd({U32.is_le(U32.add(Op.Ctx.m(ctx), Op.Ctx.sp(ctx)), fs) == True{} : Bool}, {U32.is_lt(fs, 4294967295) == True{} : Bool}, Op.frame_slots.bounds(ctx, hlt))
  +esp1: {Word.sub(64n, rsp, XW.U64.from_nat(8n)) == Iv.SlotAddr(rbp, U32.inc(fs)) : Word(64n)} =
    Equal.trans(Word(64n), Word.sub(64n, rsp, H.W64(0, 8)), Word.sub(64n, Iv.SlotAddr(rbp, fs), H.W64(0, 8)), Iv.SlotAddr(rbp, U32.inc(fs)),
      Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, H.W64(0, 8)), rsp, Iv.SlotAddr(rbp, fs), ersp),
      Op.slot_addr.sub8(rbp, fs, hhi, hfs_lt))
  +h1_le: {U32.is_le(1, U32.inc(fs)) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_le(1, U32.inc(fs)), Nat.is_le(1n, U32.to_nat(U32.inc(fs))), Wd.u32.le.to_nat_eq(1, U32.inc(fs))) : {_ == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(U32.inc(fs)), 1n+U32.to_nat(fs), In.u32.inc.to_nat(fs, hfs_lt)) : {Nat.is_le(1n, _) == True{} : Bool};
     K.le.of_zero(U32.to_nat(fs)))
  %Equal.sym(Word(64n), Word.sub(64n, rsp, XW.U64.from_nat(8n)), Iv.SlotAddr(rbp, U32.inc(fs)), esp1) : {XW.U64.le_u(_, Iv.SlotAddr(rbp, 1)) == True{} : Bool}
  Op.slot_addr.le_of_ge(rbp, 1, U32.inc(fs), hhi, h1_le)

def nat.sub1.le(n: Nat) -> {Nat.is_le(Nat.sub(n, 1n), n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.sub(p, 0n), p, K.sub.zero(p)) : {Nat.is_le(_, 1n+p) == True{} : Bool}
      %K.add.comm(p, 1n) : {Nat.is_le(p, _) == True{} : Bool}
      K.le.add(p, 1n)

def u32.ge_sub1(+x: U32, +h1: {U32.is_ge(x, 1) == True{} : Bool}) -> {U32.is_ge(x, U32.sub(x, 1)) == True{} : Bool}:
  +h1_le: {Nat.is_le(1n, U32.to_nat(x)) == True{} : Bool} =
    (%Wd.u32.le.to_nat_eq(1, x) : {_ == True{} : Bool}; Op.u32.ge.to_le(x, 1, h1))
  +es: {U32.to_nat(U32.sub(x, 1)) == Nat.sub(U32.to_nat(x), 1n) : Nat} = Op.u32.sub.to_nat(x, 1, h1_le)
  Op.u32.le.to_ge(x, U32.sub(x, 1),
    (%Equal.sym(Bool, U32.is_le(U32.sub(x, 1), x), Nat.is_le(U32.to_nat(U32.sub(x, 1)), U32.to_nat(x)), Wd.u32.le.to_nat_eq(U32.sub(x, 1), x)) : {_ == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(U32.sub(x, 1)), Nat.sub(U32.to_nat(x), 1n), es) : {Nat.is_le(_, U32.to_nat(x)) == True{} : Bool};
     nat.sub1.le(U32.to_nat(x))))

def sub_nat.sub10_floor(+rbp: Word(64n), +rsp: Word(64n), +ctx: Ob.Ctx, +k: Nat, +d_sub: Nat,
  +hhi_fl: {U32.is_ge(St.Hi(rbp), HiFloor(k)) == True{} : Bool},
  +hk14: {Nat.is_le(k, 14n) == True{} : Bool},
  +ersp: {rsp == Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)) : Word(64n)},
  +hd: {Nat.is_le(d_sub, 160n) == True{} : Bool}) ->
  K.P2({U32.is_ge(St.Hi(rsp), 28674) == True{} : Bool},
       {U32.is_ge(St.Hi(Word.sub(64n, rsp, XW.U64.from_nat(d_sub))), HiFloor(1n+k)) == True{} : Bool}):
  +hk15: {Nat.is_le(k, 15n) == True{} : Bool} = K.le.trans(k, 14n, 15n, hk14, {==})
  +hfl10: {U32.is_ge(HiFloor(k), 10) == True{} : Bool} = hi_floor.ge_10(k, hk15)
  +hfl8: {U32.is_ge(HiFloor(k), 8) == True{} : Bool} = u32.ge.trans(HiFloor(k), 10, 8, hfl10, {==})
  +hsp_fl: {U32.is_ge(St.Hi(rsp), U32.sub(HiFloor(k), 8)) == True{} : Bool} =
    (%Equal.sym(Word(64n), rsp, Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)), ersp) : {U32.is_ge(St.Hi(_), U32.sub(HiFloor(k), 8)) == True{} : Bool};
     slot_addr.hi_sub8(rbp, Ob.Frame.slots(ctx), HiFloor(k), hfl8, hhi_fl))
  +hsp74: {U32.is_ge(St.Hi(rsp), 28674) == True{} : Bool} =
    u32.ge.trans(St.Hi(rsp), U32.sub(HiFloor(k), 8), 28674, hsp_fl, hi_floor.sub8_ge_28674(k, hk15))
  +hsub8_ge1: {U32.is_ge(U32.sub(HiFloor(k), 8), 1) == True{} : Bool} =
    u32.ge.trans(U32.sub(HiFloor(k), 8), 28674, 1, hi_floor.sub8_ge_28674(k, hk15), {==})
  +hsub9: {U32.is_ge(St.Hi(Word.sub(64n, rsp, XW.U64.from_nat(d_sub))), U32.sub(U32.sub(HiFloor(k), 8), 1)) == True{} : Bool} =
    sub_nat.hi_sub1(rsp, d_sub, U32.sub(HiFloor(k), 8), hsub8_ge1, hsp_fl, hd)
  +hsub9_ge1: {U32.is_ge(U32.sub(U32.sub(HiFloor(k), 8), 1), 1) == True{} : Bool} =
    Op.u32.le.to_ge(U32.sub(U32.sub(HiFloor(k), 8), 1), 1,
      (%Equal.sym(Bool, U32.is_le(1, U32.sub(U32.sub(HiFloor(k), 8), 1)),
          Nat.is_le(1n, U32.to_nat(U32.sub(U32.sub(HiFloor(k), 8), 1))),
          Wd.u32.le.to_nat_eq(1, U32.sub(U32.sub(HiFloor(k), 8), 1))) : {_ == True{} : Bool};
       %Equal.sym(Nat, U32.to_nat(U32.sub(U32.sub(HiFloor(k), 8), 1)), Nat.sub(U32.to_nat(U32.sub(HiFloor(k), 8)), 1n),
          Op.u32.sub.to_nat(U32.sub(HiFloor(k), 8), 1, (%Wd.u32.le.to_nat_eq(1, U32.sub(HiFloor(k), 8)) : {_ == True{} : Bool}; Op.u32.ge.to_le(U32.sub(HiFloor(k), 8), 1, hsub8_ge1)))) :
          {Nat.is_le(1n, _) == True{} : Bool};
       nat.sub.mono_l(2n, U32.to_nat(U32.sub(HiFloor(k), 8)), 1n,
         (%Wd.u32.le.to_nat_eq(2, U32.sub(HiFloor(k), 8)) : {_ == True{} : Bool}; Op.u32.ge.to_le(U32.sub(HiFloor(k), 8), 2, u32.ge.trans(U32.sub(HiFloor(k), 8), 28674, 2, hi_floor.sub8_ge_28674(k, hk15), {==}))))))
  +hsub10: {U32.is_ge(St.Hi(Word.sub(64n, rsp, XW.U64.from_nat(d_sub))), HiFloor(1n+k)) == True{} : Bool} =
    (%hi_floor.sub10_eq(k, hk15) : {U32.is_ge(St.Hi(Word.sub(64n, rsp, XW.U64.from_nat(d_sub))), _) == True{} : Bool};
     u32.ge.trans(St.Hi(Word.sub(64n, rsp, XW.U64.from_nat(d_sub))), U32.sub(U32.sub(HiFloor(k), 8), 1), U32.sub(U32.sub(U32.sub(HiFloor(k), 8), 1), 1),
       hsub9, u32.ge_sub1(U32.sub(U32.sub(HiFloor(k), 8), 1), hsub9_ge1)))
  (hsp74, hsub10)

def vals.nil_of_len0(xs: Vals(), h: {List.length(&2, Sx.Wasm.Value, xs) == 0n : Nat}) -> {xs == Nil{} : Vals()}:
  match xs h:
    case Nil{} _: {==}
    case Con{+v, +sr} e0: nat.succ_ne_zero({Con{v, sr} == Nil{} : Vals()}, List.length(&2, Sx.Wasm.Value, sr), e0)

def stack_typed.nil_r(vs: List<&2, Bool>, h: Wd.StackTyped(Nil{}, vs)) -> {vs == Nil{} : List<&2, Bool>}:
  match vs h:
    case Nil{} _: {==}
    case Con{+b, +vr} h0: Empty.absurd({Con{b, vr} == Nil{} : List<&2, Bool>}, h0)

def pin.r4(+rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n), h: Iv.PinnedRegs(rs, rsp, rbp)) -> {XE.Regs.get(rs, 4) == rsp : Word(64n)}:
  (r, _) = h
  r

def pin.r5(+rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n), h: Iv.PinnedRegs(rs, rsp, rbp)) -> {XE.Regs.get(rs, 5) == rbp : Word(64n)}:
  (_, (r, _)) = h
  r

def pin.r12(+rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n), h: Iv.PinnedRegs(rs, rsp, rbp)) -> {XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)}:
  (_, (_, (r, _))) = h
  r

def pin.r13(+rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n), h: Iv.PinnedRegs(rs, rsp, rbp)) -> {XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)}:
  (_, (_, (_, (r, _)))) = h
  r

def pin.r14(+rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n), h: Iv.PinnedRegs(rs, rsp, rbp)) -> {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)}:
  (_, (_, (_, (_, (r, _))))) = h
  r

def pin.r15(+rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n), h: Iv.PinnedRegs(rs, rsp, rbp)) -> {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)}:
  (_, (_, (_, (_, (_, r))))) = h
  r

def fn_entry.code(+xb: XM.Bytes, +u: U32, +va: Word(64n), +t: U32, h: Iv.FnEntry(xb, u, va, t)) ->
  {St.Bytes.load64(xb, H.W64(256, U32.add(1048576, U32.shln(u, 4n)))) == va : Word(64n)}:
  (r, _) = h
  r

def call_fast.bound_lift(+k1: Nat, +nr: Nat, +no: Nat,
  h: {Nat.is_le(k1, Nat.add(12n, Nat.mul(6n, no))) == True{} : Bool}) ->
  {Nat.is_le(k1, Nat.add(21n, Nat.add(Nat.mul(2n, nr), Nat.mul(6n, no)))) == True{} : Bool}:
  K.le.trans(k1, Nat.add(12n, Nat.mul(6n, no)), Nat.add(21n, Nat.add(Nat.mul(2n, nr), Nat.mul(6n, no))), h,
    Ca.nat.le.add_both(12n, 21n, Nat.mul(6n, no), Nat.add(Nat.mul(2n, nr), Nat.mul(6n, no)), {==},
      (%K.add.comm(Nat.mul(6n, no), Nat.mul(2n, nr)) : {Nat.is_le(Nat.mul(6n, no), _) == True{} : Bool}; K.le.add(Nat.mul(6n, no), Nat.mul(2n, nr)))))

# Fast call: finish after sim.enter_slot
def sim.step.call.fast_finish(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs0: Nat, +q_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(), +wl: List<&2, Ex.Wasm.Label>,
  +p_after: U32, +ps_after: U32, +locs: Vals(), +mask: Wd.InitMask,
  +tw_c: Bool, +tout_c: T.Out, +s: Sl.Slot, +tw_cal: Bool,
  +reg_vs: Vals(), +over_vs: Vals(), +args: Vals(),
  +k1: Nat, +rs_end: XE.Regs, +xb_post: XM.Bytes, +bits2: List<&2, Bool>, +rip_ret: Word(64n),
  +hn_cs_q: {Nat.is_le(f_rem, q_cs) == True{} : Bool},
  +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs0, 16n)) ==
             Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), args), Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, Nil{}, locs}, wc}}, ws, List.replicate(Nat, q_cs, 16n)) : Wm.Wasm.Call},
  +etl0: {TotalLabels(wf0, wc) == Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)) : Nat},
  +eapp: {K.app(Sx.Wasm.Value, reg_vs, over_vs) == args : Vals()},
  +hk1_ge1: {Nat.is_ge(k1, 1n) == True{} : Bool},
  +hk1_le: {Nat.is_le(k1, Nat.add(21n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))) == True{} : Bool},
  +hr_le8: {Nat.is_le(List.length(&2, Sx.Wasm.Value, reg_vs), 8n) == True{} : Bool},
  +ho_le_w: {Nat.is_le(List.length(&2, Sx.Wasm.Value, over_vs), SimWorld.w(sw)) == True{} : Bool},
  +hs1: XSt.Steps(k1, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(Ca.Env.with_call(e), rs_end, xb_post, bits2)),
  +hc_post: Wd.CallMemEq(xb, xb_post, Word.sub(64n, rsp_c, XW.U64.from_nat(8n))),
  +ersp_end: {XE.Regs.get(rs_end, 4) == Word.sub(64n, rsp_c, XW.U64.from_nat(8n)) : Word(64n)},
  +erbp_end: {XE.Regs.get(rs_end, 5) == rbp_c : Word(64n)},
  +eret_post: {St.Bytes.load64(xb_post, Word.sub(64n, rsp_c, XW.U64.from_nat(8n))) == rip_ret : Word(64n)},
  +hdepth_cal: {Nat.is_le(1n+List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hhi_rbp1_fl: {U32.is_ge(St.Hi(Word.sub(64n, Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), XW.U64.from_nat(8n))), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hr_sp1: Iv.StackRange(Word.sub(64n, rsp_c, XW.U64.from_nat(8n))),
  +hsp1_le_s1: {XW.U64.le_u(Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), Iv.SlotAddr(rbp_c, 1)) == True{} : Bool},
  +hsp_hi73: {U32.is_ge(St.Hi(rsp_c), 28673) == True{} : Bool},
  +hsp_le: {XW.U64.le_u(rsp_c, XEl.Stack.rsp()) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hnc_c: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm_c: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_c: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hlm_c: Wd.LocalsMatch(xb, rbp_c, locs, mask, 0),
  +hfl_c: Op.LocalsFit(0, locs, m),
  +hloc_t_c: Xs.AllTyped(locs, tw_c),
  +hloc_len_c: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le_c: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hd_le_c: {U32.is_le(1, p_after) == True{} : Bool},
  +hp_le_c: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{1, p_after, ps_after})), peak0) == True{} : Bool},
  +htyp_c: {T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw_c, [tw_cal]) == Some{tout_c} : Maybe<&2, T.Out>},
  +hseen_c: {T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef_c: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca_c: {Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc_ret: Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, 1, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), rip_ret),
  labels_c: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw_c, wl, tail_bs, tout_c, mask>,
  outer: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  senv_post: SimEnv<sw, Ca.Env.with_call(e), xb_post, ws>,
  ent: EnterOk<sw, Ca.Env.with_call(e), rs_end, xb_post, bits2, s, reg_vs, over_vs, tw_cal>) ->
  SimStep<sw, f_rem, n_vm, n_cs0, e, rs, xb, bits, ws, wf0, wc>:
  match ent:
    case EnterOk.empty{+es_empty, hc_u}:
      +caller_f: Ex.Wasm.Frame = Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, Nil{}, locs}
      +wc1: List<&2, Ex.Wasm.Frame> = Con{caller_f, wc}
      +wf1: Ex.Wasm.Frame = CalleeFrame(s, SimWorld.n(sw), args)
      +ewf1: {wf1 == Ex.Wasm.Frame{[Sx.Wasm.Instr.unreachable{}], Nil{}, 1n, Nil{}, K.app(Sx.Wasm.Value, args, Nil{})} : Ex.Wasm.Frame} =
        (%Equal.sym(Sl.Slot, s, Sl.Slot.empty{}, es_empty) :
          {CalleeFrame(_, SimWorld.n(sw), args) == Ex.Wasm.Frame{[Sx.Wasm.Instr.unreachable{}], Nil{}, 1n, Nil{}, K.app(Sx.Wasm.Value, args, Nil{})} : Ex.Wasm.Frame}; {==})
      +hk1_ks: {Nat.is_le(k1, K_step(SimWorld.w(sw))) == True{} : Bool} =
        K.le.trans(k1, 1n+k1, K_step(SimWorld.w(sw)), (%K.add.comm(k1, 1n) : {Nat.is_le(k1, _) == True{} : Bool}; K.le.add(k1, 1n)),
          call_stop_steps.le_k_step(k1, 21n, List.length(&2, Sx.Wasm.Value, reg_vs), List.length(&2, Sx.Wasm.Value, over_vs), SimWorld.w(sw), {==}, hr_le8, ho_le_w, hk1_le))
      +hcred: {Nat.is_le(1n+TotalLabels(wf1, wc1), Nat.add(k1, TotalLabels(wf0, wc))) == True{} : Bool} =
        (%Equal.sym(Nat, TotalLabels(wf0, wc), Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)), etl0) :
          {Nat.is_le(1n+Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)), Nat.add(k1, _)) == True{} : Bool};
         cred.of_ge1(k1, Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)), Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)), hk1_ge1,
           K.le.refl(Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)))))
      SimStep.next{k1, q_cs, Ca.Env.with_call(e), rs_end, xb_post, bits2, ws, wf1, wc1,
        hn_cs_q, ew_step, hs1, hk1_ks, hcred, senv_post, SimFrame.empty{K.app(Sx.Wasm.Value, args, Nil{}), ewf1, hc_u}}
    case EnterOk.body{+k2, +rs2, +xb2, +m2, +pk2, +xs2, +locs2, +mask2, +tout2,
        +hk2_ge3, +hk2_le, hs2, +hb2, +erbp_mem, +ecal, +hfs2, hnc2, hlt2, hm2, hpk2, +hpin2,
        hlm2, hfl2, hloc_t2, hloc_len2, hmn2, hpk_ge2, htyp2, hseen2, hdef2, hca2, hc2, hret2}:
      +sp1 = Word.sub(64n, rsp_c, XW.U64.from_nat(8n))
      +rbp1_raw = Word.sub(64n, XE.Regs.get(rs_end, 4), XW.U64.from_nat(8n))
      +rbp1 = Word.sub(64n, sp1, XW.U64.from_nat(8n))
      +erbp1_eq: {rbp1_raw == rbp1 : Word(64n)} = Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs_end, 4), sp1, ersp_end)
      +hhi_rbp1_fl_raw: {U32.is_ge(St.Hi(rbp1_raw), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool} =
        (%Equal.sym(Word(64n), rbp1_raw, rbp1, erbp1_eq) : {U32.is_ge(St.Hi(_), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool}; hhi_rbp1_fl)
      +hhi_rbp1_81: {U32.is_ge(St.Hi(rbp1_raw), 28681) == True{} : Bool} =
        u32.ge.trans(St.Hi(rbp1_raw), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc)), 28681, hhi_rbp1_fl_raw, hi_floor.ge_28681(1n+List.length(&2, Ex.Wasm.Frame, wc), hdepth_cal))
      +hrbp1_le_sp1: {XW.U64.le_u(rbp1_raw, sp1) == True{} : Bool} =
        (%Equal.sym(Word(64n), rbp1_raw, rbp1, erbp1_eq) : {XW.U64.le_u(_, sp1) == True{} : Bool};
         w64.lt_to_le(rbp1, sp1, Op.sub_small.lt(sp1, 8, Ca.hi.sub_nat_ge28673(rsp_c, 8n,
           K.p2.fst({U32.is_ge(St.Hi(rsp_c), 28674) == True{} : Bool}, {U32.is_ge(St.Hi(Word.sub(64n, rsp_c, XW.U64.from_nat(16n))), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
             sub_nat.sub10_floor(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, List.length(&2, Ex.Wasm.Frame, wc), 16n, hhi_c,
               hdepth_cal, fs.eq(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, hfs_c), {==})), {==}), {==})))
      +hrbp1_le: {XW.U64.le_u(rbp1_raw, XEl.Stack.rsp()) == True{} : Bool} =
        Iv.cmp.trans.le(64n, rbp1_raw, sp1, XEl.Stack.rsp(), hrbp1_le_sp1,
          Iv.cmp.trans.le(64n, sp1, rsp_c, XEl.Stack.rsp(), w64.lt_to_le(sp1, rsp_c, Op.sub_small.lt(rsp_c, 8, hsp_hi73, {==})), hsp_le))
      +hs1_lt_rbp1: {XW.U64.lt_u(Iv.SlotAddr(rbp1_raw, 1), rbp1_raw) == True{} : Bool} = slot_addr1.lt_self(rbp1_raw, hhi_rbp1_81, hrbp1_le)
      +hb1_le_sp1: {XW.U64.le_u(Iv.SlotAddr(rbp1_raw, 1), sp1) == True{} : Bool} =
        Iv.cmp.trans.le(64n, Iv.SlotAddr(rbp1_raw, 1), rbp1_raw, sp1, w64.lt_to_le(Iv.SlotAddr(rbp1_raw, 1), rbp1_raw, hs1_lt_rbp1), hrbp1_le_sp1)
      +hb1_le_outer: {XW.U64.le_u(Iv.SlotAddr(rbp1_raw, 1), Iv.SlotAddr(rbp_c, 1)) == True{} : Bool} =
        Iv.cmp.trans.le(64n, Iv.SlotAddr(rbp1_raw, 1), sp1, Iv.SlotAddr(rbp_c, 1), hb1_le_sp1, hsp1_le_s1)
      +hb1_top: {XW.U64.le_u(Iv.SlotAddr(rbp1_raw, 1), SimWorld.bound_top(sw)) == True{} : Bool} =
        Iv.cmp.trans.le(64n, Iv.SlotAddr(rbp1_raw, 1), Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw), hb1_le_outer, hb_top_c)
      +hrbp1_le_top: {XW.U64.le_u(rbp1_raw, SimWorld.bound_top(sw)) == True{} : Bool} =
        Iv.cmp.trans.le(64n, rbp1_raw, Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw),
          Iv.cmp.trans.le(64n, rbp1_raw, sp1, Iv.SlotAddr(rbp_c, 1), hrbp1_le_sp1, hsp1_le_s1), hb_top_c)
      +erbp1_8: {Word.add(64n, rbp1_raw, XW.U64.from_nat(8n)) == sp1 : Word(64n)} =
        Equal.trans(Word(64n), Word.add(64n, rbp1_raw, H.W64(0, 8)), Word.add(64n, Word.sub(64n, sp1, H.W64(0, 8)), H.W64(0, 8)), sp1,
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, H.W64(0, 8)), rbp1_raw, Word.sub(64n, sp1, H.W64(0, 8)), erbp1_eq),
          N.sub.add(64n, sp1, H.W64(0, 8), True{}))
      +hr8_1: Iv.StackRange(Word.add(64n, rbp1_raw, XW.U64.from_nat(8n))) =
        (%Equal.sym(Word(64n), Word.add(64n, rbp1_raw, XW.U64.from_nat(8n)), sp1, erbp1_8) : Iv.StackRange(_); hr_sp1)
      +erbp1_mem: {St.Bytes.load64(xb2, rbp1_raw) == rbp_c : Word(64n)} =
        Equal.trans(Word(64n), St.Bytes.load64(xb2, rbp1_raw), XE.Regs.get(rs_end, 5), rbp_c, erbp_mem, erbp_end)
      +hal_sp1: St.Aligned8(sp1) = Ct.aligned8.sub(rsp_c, H.W64(0, 8),
        (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(peak0)})), fs.eq(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, hfs_c)) : St.Aligned8(_);
         Iv.slot_addr.aligned8(rbp_c, Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(peak0)}), fs.al(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, hfs_c))), ({==}, ({==}, {==})))
      +hrbp1_lt_sp1: {XW.U64.lt_u(rbp1_raw, sp1) == True{} : Bool} =
        (%Equal.sym(Word(64n), rbp1_raw, rbp1, erbp1_eq) : {XW.U64.lt_u(_, sp1) == True{} : Bool};
         Op.sub_small.lt(sp1, 8, Ca.hi.sub_nat_ge28673(rsp_c, 8n,
           K.p2.fst({U32.is_ge(St.Hi(rsp_c), 28674) == True{} : Bool}, {U32.is_ge(St.Hi(Word.sub(64n, rsp_c, XW.U64.from_nat(16n))), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
             sub_nat.sub10_floor(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, List.length(&2, Ex.Wasm.Frame, wc), 16n, hhi_c,
               hdepth_cal, fs.eq(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, hfs_c), {==})), {==}), {==}))
      +eret1: {St.Bytes.load64(xb2, Word.add(64n, rbp1_raw, XW.U64.from_nat(8n))) == rip_ret : Word(64n)} =
        (%Equal.sym(Word(64n), Word.add(64n, rbp1_raw, XW.U64.from_nat(8n)), sp1, erbp1_8) : {St.Bytes.load64(xb2, _) == rip_ret : Word(64n)};
         Equal.trans(Word(64n), St.Bytes.load64(xb2, sp1), St.Bytes.load64(xb_post, sp1), rip_ret,
           Op.below.load64_gt(xb_post, xb2, rbp1_raw, sp1, hal_sp1, hrbp1_lt_sp1, hb2), eret_post))
      +ersp1_ret: {Word.add(64n, Word.add(64n, rbp1_raw, XW.U64.from_nat(8n)), XW.U64.from_nat(8n)) == rsp_c : Word(64n)} =
        Equal.trans(Word(64n), Word.add(64n, Word.add(64n, rbp1_raw, H.W64(0, 8)), H.W64(0, 8)), Word.add(64n, sp1, H.W64(0, 8)), rsp_c,
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, H.W64(0, 8)), Word.add(64n, rbp1_raw, H.W64(0, 8)), sp1, erbp1_8),
          N.sub.add(64n, rsp_c, H.W64(0, 8), True{}))
      +hc_all_sp1: Wd.CallMemEq(xb, xb2, sp1) =
        Wd.call_mem.trans(xb, xb_post, xb2, sp1, hc_post,
          Wd.call_mem.widen(xb_post, xb2, rbp1_raw, sp1, hrbp1_le_sp1, Wd.call_mem.of_below(xb_post, xb2, rbp1_raw, hb2)))
      +hc_all_outer: Wd.CallMemEq(xb, xb2, Iv.SlotAddr(rbp_c, 1)) =
        Wd.call_mem.widen(xb, xb2, sp1, Iv.SlotAddr(rbp_c, 1), hsp1_le_s1, hc_all_sp1)
      +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +hal_c = fs.al(rbp_c, rsp_c, ctx_c, hfs_c)
      +hhi_c81 = fs.hi(rbp_c, rsp_c, ctx_c, hfs_c)
      +hle_c = fs.le(rbp_c, rsp_c, ctx_c, hfs_c)
      +ersp_c = fs.eq(rbp_c, rsp_c, ctx_c, hfs_c)
      +hm_c5: {U32.is_lt(m, 4294967295) == True{} : Bool} = Op.u32.lt_trans(m, 4294967294, 4294967295, hm_c, {==})
      +hb_le_m1 = callers.hb_le_inc_m(sp1, rbp_c, rsp_c, m, peak0, w64.le.refl(sp1), hhi_c81, ersp_c, hnc_c, hlt_c, hm_c5)
      +hlm_c2 = Wd.locals_match.call_mem(xb, xb2, sp1, rbp_c, m, locs, mask, 0, hal_c, hhi_c81, hm_c5, hb_le_m1, hfl_c, hlm_c, hc_all_sp1)
      +outer2 = callers.call_mem(sw, xb, xb2, wc, rbp_c, tw_c, hal_c, hhi_c81, hle_c, hr8_c, hc_all_outer, outer)
      +senv2 = sim_env.below(sw, Ca.Env.with_call(e), xb_post, xb2, ws, rbp1_raw, hrbp1_le_top, hb2, senv_post)
      +caller_f: Ex.Wasm.Frame = Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, Nil{}, locs}
      +wc1: List<&2, Ex.Wasm.Frame> = Con{caller_f, wc}
      +wf1: Ex.Wasm.Frame = CalleeFrame(s, SimWorld.n(sw), args)
      +ewf1: {wf1 == Ex.Wasm.Frame{C.As.code(Lo.Low.code(xs2, SimWorld.n(sw)), Nil{}), Nil{}, 1n, Nil{}, locs2} : Ex.Wasm.Frame} =
        (%eapp : {CalleeFrame(s, SimWorld.n(sw), _) == Ex.Wasm.Frame{C.As.code(Lo.Low.code(xs2, SimWorld.n(sw)), Nil{}), Nil{}, 1n, Nil{}, locs2} : Ex.Wasm.Frame}; ecal)
      +callers1: SimCallers<sw, xb2, wc1, rbp1_raw, tw_cal> =
        SimCallers.fast{rest, tail_bs, wl, locs, mask, m, peak0, p_after, ps_after, tw_c, tout_c, rbp_c, rsp_c, rip_ret, wc, {==},
          erbp1_mem, eret1, ersp1_ret, hb1_le_sp1, hb1_le_outer, hb_top_c, hfs_c, hr8_c, hhi_c, hnc_c, hlt_c, hm_c, hpk_c,
          hlm_c2, hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, hd_le_c, hp_le_c, htyp_c, hseen_c, hdef_c, hca_c, hc_ret, labels_c, outer2}
      +edepth2: {Mc.Env.depth(Ca.Env.with_call(e)) == 1n+List.length(&2, Ex.Wasm.Frame, wc1) : Nat} =
        Equal.trans(Nat, Mc.Env.depth(Ca.Env.with_call(e)), 1n+Mc.Env.depth(e), 1n+List.length(&2, Ex.Wasm.Frame, wc1),
          Equal.trans(Nat, Mc.Env.depth(Ca.Env.with_call(e)), Mc.Env.depth(Wd.Env.with_dc(e, 1n+Mc.Env.depth(e), XE.Calls.tail(Ca.Env.calls(e)))), 1n+Mc.Env.depth(e),
            Equal.cong(Mc.Env, Nat, z => Mc.Env.depth(z), Ca.Env.with_call(e), Wd.Env.with_dc(e, 1n+Mc.Env.depth(e), XE.Calls.tail(Ca.Env.calls(e))), env.with_call.eq_dc(e)),
            env_dc.depth(e, 1n+Mc.Env.depth(e), XE.Calls.tail(Ca.Env.calls(e)))),
          Equal.cong(Nat, Nat, z => 1n+z, Mc.Env.depth(e), 1n+List.length(&2, Ex.Wasm.Frame, wc), edepth))
      +hk_le_ks: {Nat.is_le(Nat.add(k1, k2), K_step(SimWorld.w(sw))) == True{} : Bool} =
        call_steps.le_k_step(k1, k2, 21n, List.length(&2, Sx.Wasm.Value, reg_vs), List.length(&2, Sx.Wasm.Value, over_vs), SimWorld.w(sw),
          {==}, hr_le8, ho_le_w, hk1_le, hk2_le)
      +hk_ge1: {Nat.is_ge(Nat.add(k1, k2), 1n) == True{} : Bool} =
        Ca.nat.ge1.add_r(k1, k2, nat.le_to_ge(1n, k2, K.le.trans(1n, 3n, k2, {==}, nat.ge.to_le(k2, 3n, hk2_ge3))))
      +hcred: {Nat.is_le(1n+TotalLabels(wf1, wc1), Nat.add(Nat.add(k1, k2), TotalLabels(wf0, wc))) == True{} : Bool} =
        (%Equal.sym(Nat, TotalLabels(wf0, wc), Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)), etl0) :
          {Nat.is_le(1n+Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)), Nat.add(Nat.add(k1, k2), _)) == True{} : Bool};
         cred.of_ge1(Nat.add(k1, k2), Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)), Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)), hk_ge1,
           K.le.refl(Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)))))
      +frame1: SimFrame<sw, Ca.Env.with_call(e), rs2, xb2, ws, wf1, wc1> =
        SimFrame.normal{Iv.SlotAddr(rbp1_raw, Ob.Frame.slots(Ob.Ctx{m2, Ob.Spills.of(pk2)})), rbp1_raw, m2, pk2, xs2, Xe.Pure.bytes(o => Ob.X.epilogue(o), Nil{}), Nil{},
          0, 0, 0, Nil{}, locs2, mask2, Nil{}, tw_cal, tout2, ewf1, hfs2, hr8_1, hhi_rbp1_fl_raw, hdepth_cal, edepth2,
          hnc2, hlt2, hm2, hpk2, hpin2, hlm2, hfl2, hloc_t2, hloc_len2, hmn2, Unit{}, Unit{}, {==}, {==}, hpk_ge2,
          htyp2, hseen2, hdef2, hca2, hc2, hb1_top, SimLabels.nil{{==}, {==}, hret2}, callers1}
      SimStep.next{Nat.add(k1, k2), q_cs, Ca.Env.with_call(e), rs2, xb2, bits2, ws, wf1, wc1,
        hn_cs_q, ew_step, XSt.steps.trans(k1, k2, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(Ca.Env.with_call(e), rs_end, xb_post, bits2), Mc.StateOf(Ca.Env.with_call(e), rs2, xb2, bits2), hs1, hs2),
        hk_le_ks, hcred, senv2, frame1}

# Fast call: unpack Ca.CallFastEnterOk and invoke sim.enter_slot
def sim.step.call.fast_enter_ok(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs0: Nat, +q_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +u: U32, +k: U32, +d: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(), +wl: List<&2, Ex.Wasm.Label>,
  +p_after: U32, +ps_after: U32, +locs: Vals(), +mask: Wd.InitMask,
  +tw_c: Bool, +tout_c: T.Out, +s: Sl.Slot, +code_va: Word(64n), +tw_cal: Bool,
  +reg_vs: Vals(), +over_vs: Vals(), +args: Vals(),
  +ez: {U32.is_zero(U32.sub(d, k)) == True{} : Bool},
  +hn_cs_q: {Nat.is_le(f_rem, q_cs) == True{} : Bool},
  +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs0, 16n)) ==
             Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), args), Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, Nil{}, locs}, wc}}, ws, List.replicate(Nat, q_cs, 16n)) : Wm.Wasm.Call},
  +etl0: {TotalLabels(wf0, wc) == Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)) : Nat},
  +eapp: {K.app(Sx.Wasm.Value, reg_vs, over_vs) == args : Vals()},
  +hargs_len: {List.length(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, reg_vs, over_vs)) == U32.to_nat(k) : Nat},
  +erlen: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(k, 8)) : Nat},
  +eolen: Bool.pick(Data, U32.is_lt(8, k), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(k, 8)) : Nat}, {over_vs == Nil{} : Vals()}),
  +erlen8: Bool.pick(Data, U32.is_lt(8, k), {U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs)) == 8 : U32}, Unit),
  +hreg_fit: Op.LocalsFit(0, reg_vs, 8),
  +hov_loc: Op.LocalsFit(8, over_vs, 4294967294),
  +hov_fit: Ca.OverFit(128, over_vs),
  +hargs_t: Xs.AllTyped(K.app(Sx.Wasm.Value, reg_vs, over_vs), tw_cal),
  +hsh_reg: Ca.ShiftArgs(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, k), 0, reg_vs),
  +hr_le8: {Nat.is_le(List.length(&2, Sx.Wasm.Value, reg_vs), 8n) == True{} : Bool},
  +ho_le_w: {Nat.is_le(List.length(&2, Sx.Wasm.Value, over_vs), SimWorld.w(sw)) == True{} : Bool},
  +ht_cal: {V.Cn.type(SimWorld.cn(sw), Wd.Body.t(Sl.Slot.body(s))) == Some{It.Ty{U32.to_nat(k), tw_cal}} : Maybe<&2, It.Ty>},
  +hfe: Iv.FnEntry(xb, u, code_va, Lb.Slot.t_out(s)),
  +hcs_slot: Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), code_va),
  +hinv_s: Wd.SlotInv(s, SimWorld.n(sw), SimWorld.cn(sw)),
  +hdepth_cal: {Nat.is_le(1n+List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hnc_c: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm_c: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_c: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hlm_c: Wd.LocalsMatch(xb, rbp_c, locs, mask, 0),
  +hfl_c: Op.LocalsFit(0, locs, m),
  +hloc_t_c: Xs.AllTyped(locs, tw_c),
  +hloc_len_c: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le_c: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hd_le_c: {U32.is_le(1, p_after) == True{} : Bool},
  +hp_le_c: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{1, p_after, ps_after})), peak0) == True{} : Bool},
  +htyp_c: {T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw_c, [tw_cal]) == Some{tout_c} : Maybe<&2, T.Out>},
  +hseen_c: {T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef_c: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca_c: {Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc_ret: Mc.CodeSpan(Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, 1, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Emit.call(u, k, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, o), Xe.pure.call(u, k, Ob.Ctx{m, Ob.Spills.of(peak0)}, d)))))),
  labels_c: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw_c, wl, tail_bs, tout_c, mask>,
  outer: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  senv: SimEnv<sw, e, xb, ws>,
  p_cf: Ca.CallFastEnterOk(e, rs, xb, bits, u, k, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, over_vs)) ->
  SimStep<sw, f_rem, n_vm, n_cs0, e, rs, xb, bits, ws, wf0, wc>:
  (+k1, (+rs_end, (+xb1, (+xb2_ov, (+bits2, (+hk1_ge1, (+hk1_le0, (+hs1, (+erip_end0, (+er4_end0, (+er5_end0, (+er12_end0, (+er13_end0, (+er14_end, (+er15_end, (+hsl, (+hb1, (+ho2, hov_post)))))))))))))))))) = p_cf
  +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +er4_0 = pin.r4(rs, rsp_c, rbp_c, hpin)
  +er5_0 = pin.r5(rs, rsp_c, rbp_c, hpin)
  +er12_0 = pin.r12(rs, rsp_c, rbp_c, hpin)
  +er13_0 = pin.r13(rs, rsp_c, rbp_c, hpin)
  +sp1 = Word.sub(64n, rsp_c, XW.U64.from_nat(8n))
  +bs_call = Xe.pure.bs(o => Ob.Emit.call(u, k, ctx_c, d, o), Xe.pure.call(u, k, ctx_c, d))
  +rip_ret = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_call)))
  +xb_post = St.Bytes.store64(xb2_ov, sp1, rip_ret)
  +er4_end: {XE.Regs.get(rs_end, 4) == sp1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs_end, 4), Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), sp1,
      er4_end0, Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs, 4), rsp_c, er4_0))
  +er5_end: {XE.Regs.get(rs_end, 5) == rbp_c : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs_end, 5), XE.Regs.get(rs, 5), rbp_c, er5_end0, er5_0)
  +er12_end: {XE.Regs.get(rs_end, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs_end, 12), XE.Regs.get(rs, 12), St.Heap.va(), er12_end0, er12_0)
  +er13_end: {XE.Regs.get(rs_end, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs_end, 13), XE.Regs.get(rs, 13), St.Flat.va(), er13_end0, er13_0)
  +efe_code = fn_entry.code(xb, u, code_va, Lb.Slot.t_out(s), hfe)
  +erip_end: {XE.Regs.rip(rs_end) == code_va : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs_end), St.Bytes.load64(xb, H.W64(256, U32.add(1048576, U32.shln(u, 4n)))), code_va, erip_end0, efe_code)
  +hfl_pair = sub_nat.sub10_floor(rbp_c, rsp_c, ctx_c, List.length(&2, Ex.Wasm.Frame, wc), 16n, hhi_c, hdepth_cal, fs.eq(rbp_c, rsp_c, ctx_c, hfs_c), {==})
  +hsp74 = K.p2.fst({U32.is_ge(St.Hi(rsp_c), 28674) == True{} : Bool}, {U32.is_ge(St.Hi(Word.sub(64n, rsp_c, XW.U64.from_nat(16n))), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool}, hfl_pair)
  +hhi_rbp1_16 = K.p2.snd({U32.is_ge(St.Hi(rsp_c), 28674) == True{} : Bool}, {U32.is_ge(St.Hi(Word.sub(64n, rsp_c, XW.U64.from_nat(16n))), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool}, hfl_pair)
  +hhi_rbp1_fl: {U32.is_ge(St.Hi(Word.sub(64n, sp1, XW.U64.from_nat(8n))), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool} =
    (%Equal.sym(Word(64n), Word.sub(64n, sp1, XW.U64.from_nat(8n)), Word.sub(64n, rsp_c, XW.U64.from_nat(16n)), Ct.word.sub.sub_nat(rsp_c, 8n, 8n)) :
       {U32.is_ge(St.Hi(_), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool}; hhi_rbp1_16)
  +hsp_hi73: {U32.is_ge(St.Hi(rsp_c), 28673) == True{} : Bool} = u32.ge.trans(St.Hi(rsp_c), 28674, 28673, hsp74, {==})
  +hsp_le: {XW.U64.le_u(rsp_c, XEl.Stack.rsp()) == True{} : Bool} =
    Iv.cmp.trans.le(64n, rsp_c, rbp_c, XEl.Stack.rsp(),
      (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), fs.eq(rbp_c, rsp_c, ctx_c, hfs_c)) : {XW.U64.le_u(_, rbp_c) == True{} : Bool};
       Op.slot_addr.le_rbp(rbp_c, Ob.Frame.slots(ctx_c), fs.hi(rbp_c, rsp_c, ctx_c, hfs_c))),
      fs.le(rbp_c, rsp_c, ctx_c, hfs_c))
  +hr_sp1: Iv.StackRange(sp1) = Ca.sub_nat.sr(rsp_c, 8n, hsp_hi73, hsp_le, {==})
  +hal_sp1: St.Aligned8(sp1) = Ct.aligned8.sub(rsp_c, H.W64(0, 8),
    (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), fs.eq(rbp_c, rsp_c, ctx_c, hfs_c)) : St.Aligned8(_);
     Iv.slot_addr.aligned8(rbp_c, Ob.Frame.slots(ctx_c), fs.al(rbp_c, rsp_c, ctx_c, hfs_c))), ({==}, ({==}, {==})))
  +hsp1_le_s1: {XW.U64.le_u(sp1, Iv.SlotAddr(rbp_c, 1)) == True{} : Bool} = sp1.le_slot1(rbp_c, rsp_c, ctx_c, fs.hi(rbp_c, rsp_c, ctx_c, hfs_c), fs.eq(rbp_c, rsp_c, ctx_c, hfs_c), hlt_c)
  +hsp1_le_top: {XW.U64.le_u(sp1, SimWorld.bound_top(sw)) == True{} : Bool} = Iv.cmp.trans.le(64n, sp1, Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw), hsp1_le_s1, hb_top_c)
  +hb1_c: Op.BelowEq(xb, xb1, sp1) = (%Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs, 4), rsp_c, er4_0) : Op.BelowEq(xb, xb1, _); hb1)
  +hb_st: Op.BelowEq(xb2_ov, xb_post, sp1) = Op.below.store(xb2_ov, xb2_ov, sp1, sp1, rip_ret, Op.below.refl(xb2_ov, sp1), hal_sp1, hr_sp1, w64.le.refl(sp1))
  +hc_post: Wd.CallMemEq(xb, xb_post, sp1) =
    Wd.call_mem.trans(xb, xb2_ov, xb_post, sp1,
      Wd.call_mem.trans(xb, xb1, xb2_ov, sp1, Wd.call_mem.of_below(xb, xb1, sp1, hb1_c), Wd.call_mem.of_over(xb1, xb2_ov, sp1, ho2)),
      Wd.call_mem.of_below(xb2_ov, xb_post, sp1, hb_st))
  +senv1 = sim_env.below(sw, e, xb, xb1, ws, sp1, hsp1_le_top, hb1_c, senv)
  +senv2 = sim_env.over(sw, e, xb1, xb2_ov, ws, ho2, senv1)
  +senv3 = sim_env.below(sw, e, xb2_ov, xb_post, ws, sp1, hsp1_le_top, hb_st, senv2)
  +senv_post = sim_env.with_call(sw, e, xb_post, ws, senv3)
  +hs1_c: XSt.Steps(k1, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(Ca.Env.with_call(e), rs_end, xb_post, bits2)) =
    (%Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs, 4), rsp_c, er4_0) :
       XSt.Steps(k1, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(Ca.Env.with_call(e), rs_end, St.Bytes.store64(xb2_ov, _, rip_ret), bits2)); hs1)
  +hov_post_c: Ca.OverArgs(xb_post, 128, over_vs) =
    (%Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs, 4), rsp_c, er4_0) :
       Ca.OverArgs(St.Bytes.store64(xb2_ov, _, rip_ret), 128, over_vs); hov_post)
  +ebase0: {U32.sub(d, k) == 0 : U32} = u32.zero.of(U32.sub(d, k), ez)
  +hreg0: Ca.RegArgs(rs, 0, reg_vs) = shift_args.to_reg_args(reg_vs, rs, xb, rbp_c, ctx_c, 0, hreg_fit, (%ebase0 : Ca.ShiftArgs(rs, xb, rbp_c, ctx_c, _, 0, reg_vs); hsh_reg))
  +hreg_end: Ca.RegArgs(rs_end, 0, reg_vs) = Ca.reg_args.of_slot_eq(reg_vs, rs, rs_end, 0, hreg_fit, hsl, hreg0)
  +hhi_rbp1_81: {U32.is_ge(St.Hi(Word.sub(64n, XE.Regs.get(rs_end, 4), XW.U64.from_nat(8n))), 28681) == True{} : Bool} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs_end, 4), sp1, er4_end) : {U32.is_ge(St.Hi(Word.sub(64n, _, XW.U64.from_nat(8n))), 28681) == True{} : Bool};
     u32.ge.trans(St.Hi(Word.sub(64n, sp1, XW.U64.from_nat(8n))), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc)), 28681, hhi_rbp1_fl, hi_floor.ge_28681(1n+List.length(&2, Ex.Wasm.Frame, wc), hdepth_cal)))
  +hle_rbp1: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs_end, 4), XW.U64.from_nat(8n)), XEl.Stack.rsp()) == True{} : Bool} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs_end, 4), sp1, er4_end) : {XW.U64.le_u(Word.sub(64n, _, XW.U64.from_nat(8n)), XEl.Stack.rsp()) == True{} : Bool};
     Iv.cmp.trans.le(64n, Word.sub(64n, sp1, XW.U64.from_nat(8n)), rsp_c, XEl.Stack.rsp(),
       (%Equal.sym(Word(64n), Word.sub(64n, sp1, XW.U64.from_nat(8n)), Word.sub(64n, rsp_c, XW.U64.from_nat(16n)), Ct.word.sub.sub_nat(rsp_c, 8n, 8n)) : {XW.U64.le_u(_, rsp_c) == True{} : Bool};
        Ca.sub_nat.le(rsp_c, 16n, hsp_hi73, hsp_le, {==})), hsp_le))
  +hal_sp_end: St.Aligned8(XE.Regs.get(rs_end, 4)) = (%Equal.sym(Word(64n), XE.Regs.get(rs_end, 4), sp1, er4_end) : St.Aligned8(_); hal_sp1)
  +hcs_rip: Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs_end)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs_end), code_va, erip_end) : Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), _); hcs_slot)
  +ent = sim.enter_slot(sw, Ca.Env.with_call(e), rs_end, xb_post, bits2, ws, s, reg_vs, over_vs, k, tw_cal, ht_cal,
    er12_end, er13_end, er14_end, er15_end, hal_sp_end, hhi_rbp1_81, hle_rbp1, hargs_len, erlen, eolen, erlen8,
    hreg_fit, hreg_end, hov_loc, hov_fit, hov_post_c, hargs_t, hinv_s, hcs_rip, senv_post)
  sim.step.call.fast_finish(sw, f_rem, n_vm, n_cs0, q_cs, e, rs, xb, bits, ws, wf0, wc,
    rsp_c, rbp_c, m, peak0, rest, tail_bs, wl, p_after, ps_after, locs, mask, tw_c, tout_c, s, tw_cal,
    reg_vs, over_vs, args, k1, rs_end, xb_post, bits2, rip_ret, hn_cs_q, ew_step, etl0, eapp, hk1_ge1,
    call_fast.bound_lift(k1, List.length(&2, Sx.Wasm.Value, reg_vs), List.length(&2, Sx.Wasm.Value, over_vs), hk1_le0),
    hr_le8, ho_le_w, hs1_c, hc_post, er4_end, er5_end, St.load64.store64.eq(xb2_ov, sp1, rip_ret),
    hdepth_cal, edepth, hhi_rbp1_fl, hr_sp1, hsp1_le_s1, hsp_hi73, hsp_le, hb_top_c, hfs_c, hr8_c, hhi_c,
    hnc_c, hlt_c, hm_c, hpk_c, hlm_c, hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, hd_le_c, hp_le_c, htyp_c, hseen_c, hdef_c, hca_c, hc_ret,
    labels_c, outer, senv_post, ent)

# Slow call: finish after sim.enter_slot
def sim.step.call.slow_finish(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs0: Nat, +q_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32, +base: U32,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(), +wl: List<&2, Ex.Wasm.Label>,
  +p_after: U32, +ps_after: U32, +locs: Vals(), +mask: Wd.InitMask,
  +stk_rest: Vals(), +vs_rest: List<&2, Bool>,
  +tw_c: Bool, +tout_c: T.Out, +s: Sl.Slot, +tw_cal: Bool,
  +reg_vs: Vals(), +over_vs: Vals(), +args: Vals(),
  +k1: Nat, +rs_end: XE.Regs, +xb_post: XM.Bytes, +bits2: List<&2, Bool>, +rip_ret: Word(64n),
  +hn_cs_q: {Nat.is_le(f_rem, q_cs) == True{} : Bool},
  +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs0, 16n)) ==
             Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), args), Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk_rest, locs}, wc}}, ws, List.replicate(Nat, q_cs, 16n)) : Wm.Wasm.Call},
  +etl0: {TotalLabels(wf0, wc) == Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)) : Nat},
  +eapp: {K.app(Sx.Wasm.Value, reg_vs, over_vs) == args : Vals()},
  +hk1_ge1: {Nat.is_ge(k1, 1n) == True{} : Bool},
  +hk1_le: {Nat.is_le(k1, Nat.add(21n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))) == True{} : Bool},
  +hr_le8: {Nat.is_le(List.length(&2, Sx.Wasm.Value, reg_vs), 8n) == True{} : Bool},
  +ho_le_w: {Nat.is_le(List.length(&2, Sx.Wasm.Value, over_vs), SimWorld.w(sw)) == True{} : Bool},
  +hs1: XSt.Steps(k1, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(Ca.Env.with_call(e), rs_end, xb_post, bits2)),
  +hc_post: Wd.CallMemEq(xb, xb_post, Word.sub(64n, rsp_c, XW.U64.from_nat(8n))),
  +ersp_end: {XE.Regs.get(rs_end, 4) == Word.sub(64n, rsp_c, XW.U64.from_nat(Nat.add(SavePadDist(base), 8n))) : Word(64n)},
  +erbp_end: {XE.Regs.get(rs_end, 5) == rbp_c : Word(64n)},
  +eret_post: {St.Bytes.load64(xb_post, Word.sub(64n, rsp_c, XW.U64.from_nat(Nat.add(SavePadDist(base), 8n)))) == rip_ret : Word(64n)},
  +hsav_post: Ct.SavedAt(xb_post, rsp_c, 0n, Ca.SlotRegList(U32.to_nat(U32.min(base, 8)), 0), rs),
  +hdepth_cal: {Nat.is_le(1n+List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hhi_rbp1_fl: {U32.is_ge(St.Hi(Word.sub(64n, Word.sub(64n, rsp_c, XW.U64.from_nat(Nat.add(SavePadDist(base), 8n))), XW.U64.from_nat(8n))), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hr_rsp_call: Iv.StackRange(Word.sub(64n, rsp_c, XW.U64.from_nat(Nat.add(SavePadDist(base), 8n)))),
  +hsp1_le_s1: {XW.U64.le_u(Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), Iv.SlotAddr(rbp_c, 1)) == True{} : Bool},
  +hsp_hi74: {U32.is_ge(St.Hi(rsp_c), 28674) == True{} : Bool},
  +hsp_le: {XW.U64.le_u(rsp_c, XEl.Stack.rsp()) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hnc_c: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm_c: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_c: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hlm_c: Wd.LocalsMatch(xb, rbp_c, locs, mask, 0),
  +hfl_c: Op.LocalsFit(0, locs, m),
  +hloc_t_c: Xs.AllTyped(locs, tw_c),
  +hloc_len_c: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le_c: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hok_base: Op.SlotOk(Ob.Ctx{m, Ob.Spills.of(peak0)}, base),
  +ebase_len: {U32.to_nat(base) == List.length(&2, Sx.Wasm.Value, stk_rest) : Nat},
  +hbase_le_pk: {U32.is_le(base, peak0) == True{} : Bool},
  +hbase_lt_max: {U32.is_lt(base, 4294967295) == True{} : Bool},
  +hstk_rest: Iv.StackRel(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk_rest),
  +hst_rest: Wd.StackTyped(stk_rest, vs_rest),
  +hd_le_c: {U32.is_le(U32.inc(base), p_after) == True{} : Bool},
  +hp_le_c: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.inc(base), p_after, ps_after})), peak0) == True{} : Bool},
  +htyp_c: {T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw_c, Con{tw_cal, vs_rest}) == Some{tout_c} : Maybe<&2, T.Out>},
  +hseen_c: {T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef_c: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca_c: {Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc_ret: Mc.CodeSpan(K.app(Word(8n), Ca.CallSlow.resume_bs(base, Ob.Ctx{m, Ob.Spills.of(peak0)}),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.inc(base), SimWorld.n(sw), tail_bs)),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), rip_ret),
  labels_c: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw_c, wl, tail_bs, tout_c, mask>,
  outer: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  senv_post: SimEnv<sw, Ca.Env.with_call(e), xb_post, ws>,
  ent: EnterOk<sw, Ca.Env.with_call(e), rs_end, xb_post, bits2, s, reg_vs, over_vs, tw_cal>) ->
  SimStep<sw, f_rem, n_vm, n_cs0, e, rs, xb, bits, ws, wf0, wc>:
  match ent:
    case EnterOk.empty{+es_empty, hc_u}:
      +caller_f: Ex.Wasm.Frame = Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk_rest, locs}
      +wc1: List<&2, Ex.Wasm.Frame> = Con{caller_f, wc}
      +wf1: Ex.Wasm.Frame = CalleeFrame(s, SimWorld.n(sw), args)
      +ewf1: {wf1 == Ex.Wasm.Frame{[Sx.Wasm.Instr.unreachable{}], Nil{}, 1n, Nil{}, K.app(Sx.Wasm.Value, args, Nil{})} : Ex.Wasm.Frame} =
        (%Equal.sym(Sl.Slot, s, Sl.Slot.empty{}, es_empty) :
          {CalleeFrame(_, SimWorld.n(sw), args) == Ex.Wasm.Frame{[Sx.Wasm.Instr.unreachable{}], Nil{}, 1n, Nil{}, K.app(Sx.Wasm.Value, args, Nil{})} : Ex.Wasm.Frame}; {==})
      +hk1_ks: {Nat.is_le(k1, K_step(SimWorld.w(sw))) == True{} : Bool} =
        K.le.trans(k1, 1n+k1, K_step(SimWorld.w(sw)), (%K.add.comm(k1, 1n) : {Nat.is_le(k1, _) == True{} : Bool}; K.le.add(k1, 1n)),
          call_stop_steps.le_k_step(k1, 21n, List.length(&2, Sx.Wasm.Value, reg_vs), List.length(&2, Sx.Wasm.Value, over_vs), SimWorld.w(sw), {==}, hr_le8, ho_le_w, hk1_le))
      +hcred: {Nat.is_le(1n+TotalLabels(wf1, wc1), Nat.add(k1, TotalLabels(wf0, wc))) == True{} : Bool} =
        (%Equal.sym(Nat, TotalLabels(wf0, wc), Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)), etl0) :
          {Nat.is_le(1n+Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)), Nat.add(k1, _)) == True{} : Bool};
         cred.of_ge1(k1, Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)), Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)), hk1_ge1,
           K.le.refl(Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)))))
      SimStep.next{k1, q_cs, Ca.Env.with_call(e), rs_end, xb_post, bits2, ws, wf1, wc1,
        hn_cs_q, ew_step, hs1, hk1_ks, hcred, senv_post, SimFrame.empty{K.app(Sx.Wasm.Value, args, Nil{}), ewf1, hc_u}}
    case EnterOk.body{+k2, +rs2, +xb2, +m2, +pk2, +xs2, +locs2, +mask2, +tout2,
        +hk2_ge3, +hk2_le, hs2, +hb2, +erbp_mem, +ecal, +hfs2, hnc2, hlt2, hm2, hpk2, +hpin2,
        hlm2, hfl2, hloc_t2, hloc_len2, hmn2, hpk_ge2, htyp2, hseen2, hdef2, hca2, hc2, hret2}:
      +d_pad = SavePadDist(base)
      +d_call = Nat.add(d_pad, 8n)
      +rsp_call = Word.sub(64n, rsp_c, XW.U64.from_nat(d_call))
      +sp1 = Word.sub(64n, rsp_c, XW.U64.from_nat(8n))
      +rbp1_raw = Word.sub(64n, XE.Regs.get(rs_end, 4), XW.U64.from_nat(8n))
      +rbp1 = Word.sub(64n, rsp_call, XW.U64.from_nat(8n))
      +erbp1_eq: {rbp1_raw == rbp1 : Word(64n)} = Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs_end, 4), rsp_call, ersp_end)
      +hhi_rbp1_fl_raw: {U32.is_ge(St.Hi(rbp1_raw), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool} =
        (%Equal.sym(Word(64n), rbp1_raw, rbp1, erbp1_eq) : {U32.is_ge(St.Hi(_), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool}; hhi_rbp1_fl)
      +hhi_rbp1_81: {U32.is_ge(St.Hi(rbp1_raw), 28681) == True{} : Bool} =
        u32.ge.trans(St.Hi(rbp1_raw), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc)), 28681, hhi_rbp1_fl_raw, hi_floor.ge_28681(1n+List.length(&2, Ex.Wasm.Frame, wc), hdepth_cal))
      +hd_pad64: {Nat.is_le(d_pad, 64n) == True{} : Bool} = save_pad_dist.le64(base)
      +hd_call72: {Nat.is_le(d_call, 72n) == True{} : Bool} = Ca.nat.le.add_both(d_pad, 64n, 8n, 8n, hd_pad64, {==})
      +hd_call128: {Nat.is_le(d_call, 128n) == True{} : Bool} = K.le.trans(d_call, 72n, 128n, hd_call72, {==})
      +hd_call160: {Nat.is_le(d_call, 160n) == True{} : Bool} = K.le.trans(d_call, 72n, 160n, hd_call72, {==})
      +hsp_hi73: {U32.is_ge(St.Hi(rsp_c), 28673) == True{} : Bool} = u32.ge.trans(St.Hi(rsp_c), 28674, 28673, hsp_hi74, {==})
      +hrsp_call_hi73: {U32.is_ge(St.Hi(rsp_call), 28673) == True{} : Bool} = Ca.hi.sub_nat_ge28673(rsp_c, d_call, hsp_hi74, hd_call128)
      +hrbp1_lt_rc: {XW.U64.lt_u(rbp1_raw, rsp_call) == True{} : Bool} =
        (%Equal.sym(Word(64n), rbp1_raw, rbp1, erbp1_eq) : {XW.U64.lt_u(_, rsp_call) == True{} : Bool}; Op.sub_small.lt(rsp_call, 8, hrsp_call_hi73, {==}))
      +hrbp1_le_rc: {XW.U64.le_u(rbp1_raw, rsp_call) == True{} : Bool} = w64.lt_to_le(rbp1_raw, rsp_call, hrbp1_lt_rc)
      +hrc_le_sp1: {XW.U64.le_u(rsp_call, sp1) == True{} : Bool} =
        Ca.w64.sub_lt_le(rsp_c, d_pad, hsp_hi73, hd_pad64)
      +hrc_le_rsp: {XW.U64.le_u(rsp_call, rsp_c) == True{} : Bool} = Ca.sub_nat.le(rsp_c, d_call, hsp_hi73, hsp_le, hd_call128)
      +hrbp1_le_sp1: {XW.U64.le_u(rbp1_raw, sp1) == True{} : Bool} = Iv.cmp.trans.le(64n, rbp1_raw, rsp_call, sp1, hrbp1_le_rc, hrc_le_sp1)
      +hrbp1_le: {XW.U64.le_u(rbp1_raw, XEl.Stack.rsp()) == True{} : Bool} =
        Iv.cmp.trans.le(64n, rbp1_raw, rsp_call, XEl.Stack.rsp(), hrbp1_le_rc, Iv.cmp.trans.le(64n, rsp_call, rsp_c, XEl.Stack.rsp(), hrc_le_rsp, hsp_le))
      +hs1_lt_rbp1: {XW.U64.lt_u(Iv.SlotAddr(rbp1_raw, 1), rbp1_raw) == True{} : Bool} = slot_addr1.lt_self(rbp1_raw, hhi_rbp1_81, hrbp1_le)
      +hb1_le_call: {XW.U64.le_u(Iv.SlotAddr(rbp1_raw, 1), rsp_call) == True{} : Bool} =
        Iv.cmp.trans.le(64n, Iv.SlotAddr(rbp1_raw, 1), rbp1_raw, rsp_call, w64.lt_to_le(Iv.SlotAddr(rbp1_raw, 1), rbp1_raw, hs1_lt_rbp1), hrbp1_le_rc)
      +hb1_le_sp1: {XW.U64.le_u(Iv.SlotAddr(rbp1_raw, 1), sp1) == True{} : Bool} = Iv.cmp.trans.le(64n, Iv.SlotAddr(rbp1_raw, 1), rsp_call, sp1, hb1_le_call, hrc_le_sp1)
      +hb1_le_outer: {XW.U64.le_u(Iv.SlotAddr(rbp1_raw, 1), Iv.SlotAddr(rbp_c, 1)) == True{} : Bool} = Iv.cmp.trans.le(64n, Iv.SlotAddr(rbp1_raw, 1), sp1, Iv.SlotAddr(rbp_c, 1), hb1_le_sp1, hsp1_le_s1)
      +hb1_top: {XW.U64.le_u(Iv.SlotAddr(rbp1_raw, 1), SimWorld.bound_top(sw)) == True{} : Bool} = Iv.cmp.trans.le(64n, Iv.SlotAddr(rbp1_raw, 1), Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw), hb1_le_outer, hb_top_c)
      +hrbp1_le_top: {XW.U64.le_u(rbp1_raw, SimWorld.bound_top(sw)) == True{} : Bool} =
        Iv.cmp.trans.le(64n, rbp1_raw, Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw), Iv.cmp.trans.le(64n, rbp1_raw, sp1, Iv.SlotAddr(rbp_c, 1), hrbp1_le_sp1, hsp1_le_s1), hb_top_c)
      +erbp1_8: {Word.add(64n, rbp1_raw, XW.U64.from_nat(8n)) == rsp_call : Word(64n)} =
        Equal.trans(Word(64n), Word.add(64n, rbp1_raw, H.W64(0, 8)), Word.add(64n, Word.sub(64n, rsp_call, H.W64(0, 8)), H.W64(0, 8)), rsp_call,
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, H.W64(0, 8)), rbp1_raw, Word.sub(64n, rsp_call, H.W64(0, 8)), erbp1_eq),
          N.sub.add(64n, rsp_call, H.W64(0, 8), True{}))
      +hr8_1: Iv.StackRange(Word.add(64n, rbp1_raw, XW.U64.from_nat(8n))) =
        (%Equal.sym(Word(64n), Word.add(64n, rbp1_raw, XW.U64.from_nat(8n)), rsp_call, erbp1_8) : Iv.StackRange(_); hr_rsp_call)
      +erbp1_mem: {St.Bytes.load64(xb2, rbp1_raw) == rbp_c : Word(64n)} =
        Equal.trans(Word(64n), St.Bytes.load64(xb2, rbp1_raw), XE.Regs.get(rs_end, 5), rbp_c, erbp_mem, erbp_end)
      +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +hal_c = fs.al(rbp_c, rsp_c, ctx_c, hfs_c)
      +hhi_c81 = fs.hi(rbp_c, rsp_c, ctx_c, hfs_c)
      +hle_c = fs.le(rbp_c, rsp_c, ctx_c, hfs_c)
      +ersp_c = fs.eq(rbp_c, rsp_c, ctx_c, hfs_c)
      +hal_sp: St.Aligned8(rsp_c) = (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c) : St.Aligned8(_); Iv.slot_addr.aligned8(rbp_c, Ob.Frame.slots(ctx_c), hal_c))
      +hal_rc: St.Aligned8(rsp_call) =
        (%Ct.word.sub.sub_nat(rsp_c, d_pad, 8n) : St.Aligned8(_);
         Ct.aligned8.sub(Word.sub(64n, rsp_c, XW.U64.from_nat(d_pad)), H.W64(0, 8),
           Ct.aligned8.sub(rsp_c, XW.U64.from_nat(d_pad), hal_sp, Ca.aligned8.save_pad(U32.min(base, 8), Ca.u32.min.le_r(base, 8))), ({==}, ({==}, {==}))))
      +eret1: {St.Bytes.load64(xb2, Word.add(64n, rbp1_raw, XW.U64.from_nat(8n))) == rip_ret : Word(64n)} =
        (%Equal.sym(Word(64n), Word.add(64n, rbp1_raw, XW.U64.from_nat(8n)), rsp_call, erbp1_8) : {St.Bytes.load64(xb2, _) == rip_ret : Word(64n)};
         Equal.trans(Word(64n), St.Bytes.load64(xb2, rsp_call), St.Bytes.load64(xb_post, rsp_call), rip_ret,
           Op.below.load64_gt(xb_post, xb2, rbp1_raw, rsp_call, hal_rc, hrbp1_lt_rc, hb2), eret_post))
      +ersp1_ret: {Word.add(64n, Word.add(64n, rbp1_raw, XW.U64.from_nat(8n)), XW.U64.from_nat(8n)) == Word.sub(64n, rsp_c, XW.U64.from_nat(d_pad)) : Word(64n)} =
        Equal.trans(Word(64n), Word.add(64n, Word.add(64n, rbp1_raw, H.W64(0, 8)), H.W64(0, 8)),
          Word.add(64n, Word.sub(64n, Word.sub(64n, rsp_c, XW.U64.from_nat(d_pad)), H.W64(0, 8)), H.W64(0, 8)),
          Word.sub(64n, rsp_c, XW.U64.from_nat(d_pad)),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, H.W64(0, 8)), Word.add(64n, rbp1_raw, H.W64(0, 8)),
            Word.sub(64n, Word.sub(64n, rsp_c, XW.U64.from_nat(d_pad)), H.W64(0, 8)),
            Equal.trans(Word(64n), Word.add(64n, rbp1_raw, H.W64(0, 8)), rsp_call, Word.sub(64n, Word.sub(64n, rsp_c, XW.U64.from_nat(d_pad)), H.W64(0, 8)),
              erbp1_8, Equal.sym(Word(64n), Word.sub(64n, Word.sub(64n, rsp_c, XW.U64.from_nat(d_pad)), H.W64(0, 8)), rsp_call, Ct.word.sub.sub_nat(rsp_c, d_pad, 8n)))),
          N.sub.add(64n, Word.sub(64n, rsp_c, XW.U64.from_nat(d_pad)), H.W64(0, 8), True{}))
      +hc_prol_rc: Wd.CallMemEq(xb_post, xb2, rsp_call) = Wd.call_mem.widen(xb_post, xb2, rbp1_raw, rsp_call, hrbp1_le_rc, Wd.call_mem.of_below(xb_post, xb2, rbp1_raw, hb2))
      +hc_all_sp1: Wd.CallMemEq(xb, xb2, sp1) = Wd.call_mem.trans(xb, xb_post, xb2, sp1, hc_post, Wd.call_mem.widen(xb_post, xb2, rsp_call, sp1, hrc_le_sp1, hc_prol_rc))
      +hc_all_outer: Wd.CallMemEq(xb, xb2, Iv.SlotAddr(rbp_c, 1)) = Wd.call_mem.widen(xb, xb2, sp1, Iv.SlotAddr(rbp_c, 1), hsp1_le_s1, hc_all_sp1)
      +hm_c5: {U32.is_lt(m, 4294967295) == True{} : Bool} = Op.u32.lt_trans(m, 4294967294, 4294967295, hm_c, {==})
      +hb_le_m1 = callers.hb_le_inc_m(sp1, rbp_c, rsp_c, m, peak0, w64.le.refl(sp1), hhi_c81, ersp_c, hnc_c, hlt_c, hm_c5)
      +hlm_c2 = Wd.locals_match.call_mem(xb, xb2, sp1, rbp_c, m, locs, mask, 0, hal_c, hhi_c81, hm_c5, hb_le_m1, hfl_c, hlm_c, hc_all_sp1)
      +hsf_c: Op.SpillsFit(ctx_c, peak0) = (hnc_c, (hlt_c, Op.u32.le.refl(Ob.Spills.of(peak0))))
      +hlen_stkr: {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk_rest), U32.to_nat(peak0)) == True{} : Bool} =
        (%ebase_len : {Nat.is_le(_, U32.to_nat(peak0)) == True{} : Bool}; (%Wd.u32.le.to_nat_eq(base, peak0) : {_ == True{} : Bool}; hbase_le_pk))
      +hsp1_lt_rsp: {XW.U64.lt_u(sp1, rsp_c) == True{} : Bool} = Op.sub_small.lt(rsp_c, 8, hsp_hi73, {==})
      +habove_sp1: Op.AboveSpill(sp1, rbp_c, ctx_c, stk_rest) = Op.above_spill.of_lt_rsp(sp1, rbp_c, rsp_c, ctx_c, peak0, stk_rest, hhi_c81, ersp_c, hsp1_lt_rsp, hsf_c, hlen_stkr)
      +habove_b1: Op.AboveSpill(Iv.SlotAddr(rbp1_raw, 1), rbp_c, ctx_c, stk_rest) =
        Op.above_spill.of_lt_rsp(Iv.SlotAddr(rbp1_raw, 1), rbp_c, rsp_c, ctx_c, peak0, stk_rest, hhi_c81, ersp_c,
          XMm.cmp.trans.le_lt(64n, Iv.SlotAddr(rbp1_raw, 1), sp1, rsp_c, hb1_le_sp1, hsp1_lt_rsp), hsf_c, hlen_stkr)
      +hstk0_2: Iv.StackRel(rs, xb2, rbp_c, ctx_c, stk_rest) = Wd.call_mem.stack_rel(rs, xb, xb2, sp1, rbp_c, ctx_c, stk_rest, hal_c, hhi_c81, habove_sp1, hc_all_sp1, hstk_rest)
      +hsav2: Ct.SavedAt(xb2, rsp_c, 0n, Ca.SlotRegList(U32.to_nat(U32.min(base, 8)), 0), rs) =
        Wd.call_mem.saved_at(Ca.SlotRegList(U32.to_nat(U32.min(base, 8)), 0), xb_post, xb2, rsp_c, 0n, d_call, rs,
          hal_sp, hsp_hi73, hsp_le, ({==}, ({==}, {==})), hd_call160, save_pad_dist.lt_call(base), hc_prol_rc, hsav_post)
      +outer2 = callers.call_mem(sw, xb, xb2, wc, rbp_c, tw_c, hal_c, hhi_c81, hle_c, hr8_c, hc_all_outer, outer)
      +senv2 = sim_env.below(sw, Ca.Env.with_call(e), xb_post, xb2, ws, rbp1_raw, hrbp1_le_top, hb2, senv_post)
      +caller_f: Ex.Wasm.Frame = Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk_rest, locs}
      +wc1: List<&2, Ex.Wasm.Frame> = Con{caller_f, wc}
      +wf1: Ex.Wasm.Frame = CalleeFrame(s, SimWorld.n(sw), args)
      +ewf1: {wf1 == Ex.Wasm.Frame{C.As.code(Lo.Low.code(xs2, SimWorld.n(sw)), Nil{}), Nil{}, 1n, Nil{}, locs2} : Ex.Wasm.Frame} =
        (%eapp : {CalleeFrame(s, SimWorld.n(sw), _) == Ex.Wasm.Frame{C.As.code(Lo.Low.code(xs2, SimWorld.n(sw)), Nil{}), Nil{}, 1n, Nil{}, locs2} : Ex.Wasm.Frame}; ecal)
      +callers1: SimCallers<sw, xb2, wc1, rbp1_raw, tw_cal> =
        SimCallers.slow{rest, tail_bs, wl, locs, mask, m, peak0, base, p_after, ps_after, tw_c, tout_c, rbp_c, rsp_c, rip_ret, rs, stk_rest, vs_rest, wc, {==},
          erbp1_mem, eret1, ersp1_ret, hb1_le_sp1, hb1_le_call, hb1_le_outer, hb_top_c, hfs_c, hr8_c, hhi_c, hsp_hi73, hsp_le, hnc_c, hlt_c, hm_c, hpk_c,
          hlm_c2, hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, hok_base, ebase_len, hbase_lt_max, habove_b1, hsav2, hstk0_2, hst_rest,
          hd_le_c, hp_le_c, htyp_c, hseen_c, hdef_c, hca_c, hc_ret, labels_c, outer2}
      +edepth2: {Mc.Env.depth(Ca.Env.with_call(e)) == 1n+List.length(&2, Ex.Wasm.Frame, wc1) : Nat} =
        Equal.trans(Nat, Mc.Env.depth(Ca.Env.with_call(e)), 1n+Mc.Env.depth(e), 1n+List.length(&2, Ex.Wasm.Frame, wc1),
          Equal.trans(Nat, Mc.Env.depth(Ca.Env.with_call(e)), Mc.Env.depth(Wd.Env.with_dc(e, 1n+Mc.Env.depth(e), XE.Calls.tail(Ca.Env.calls(e)))), 1n+Mc.Env.depth(e),
            Equal.cong(Mc.Env, Nat, z => Mc.Env.depth(z), Ca.Env.with_call(e), Wd.Env.with_dc(e, 1n+Mc.Env.depth(e), XE.Calls.tail(Ca.Env.calls(e))), env.with_call.eq_dc(e)),
            env_dc.depth(e, 1n+Mc.Env.depth(e), XE.Calls.tail(Ca.Env.calls(e)))),
          Equal.cong(Nat, Nat, z => 1n+z, Mc.Env.depth(e), 1n+List.length(&2, Ex.Wasm.Frame, wc), edepth))
      +hk_le_ks: {Nat.is_le(Nat.add(k1, k2), K_step(SimWorld.w(sw))) == True{} : Bool} =
        call_steps.le_k_step(k1, k2, 21n, List.length(&2, Sx.Wasm.Value, reg_vs), List.length(&2, Sx.Wasm.Value, over_vs), SimWorld.w(sw),
          {==}, hr_le8, ho_le_w, hk1_le, hk2_le)
      +hk_ge1: {Nat.is_ge(Nat.add(k1, k2), 1n) == True{} : Bool} =
        Ca.nat.ge1.add_r(k1, k2, nat.le_to_ge(1n, k2, K.le.trans(1n, 3n, k2, {==}, nat.ge.to_le(k2, 3n, hk2_ge3))))
      +hcred: {Nat.is_le(1n+TotalLabels(wf1, wc1), Nat.add(Nat.add(k1, k2), TotalLabels(wf0, wc))) == True{} : Bool} =
        (%Equal.sym(Nat, TotalLabels(wf0, wc), Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)), etl0) :
          {Nat.is_le(1n+Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)), Nat.add(Nat.add(k1, k2), _)) == True{} : Bool};
         cred.of_ge1(Nat.add(k1, k2), Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)), Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)), hk_ge1,
           K.le.refl(Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)))))
      +frame1: SimFrame<sw, Ca.Env.with_call(e), rs2, xb2, ws, wf1, wc1> =
        SimFrame.normal{Iv.SlotAddr(rbp1_raw, Ob.Frame.slots(Ob.Ctx{m2, Ob.Spills.of(pk2)})), rbp1_raw, m2, pk2, xs2, Xe.Pure.bytes(o => Ob.X.epilogue(o), Nil{}), Nil{},
          0, 0, 0, Nil{}, locs2, mask2, Nil{}, tw_cal, tout2, ewf1, hfs2, hr8_1, hhi_rbp1_fl_raw, hdepth_cal, edepth2,
          hnc2, hlt2, hm2, hpk2, hpin2, hlm2, hfl2, hloc_t2, hloc_len2, hmn2, Unit{}, Unit{}, {==}, {==}, hpk_ge2,
          htyp2, hseen2, hdef2, hca2, hc2, hb1_top, SimLabels.nil{{==}, {==}, hret2}, callers1}
      SimStep.next{Nat.add(k1, k2), q_cs, Ca.Env.with_call(e), rs2, xb2, bits2, ws, wf1, wc1,
        hn_cs_q, ew_step, XSt.steps.trans(k1, k2, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(Ca.Env.with_call(e), rs_end, xb_post, bits2), Mc.StateOf(Ca.Env.with_call(e), rs2, xb2, bits2), hs1, hs2),
        hk_le_ks, hcred, senv2, frame1}

# Slow call: unpack Ca.CallSlowEnterOk and invoke sim.enter_slot
def sim.step.call.slow_enter_ok(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs0: Nat, +q_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +u: U32, +k: U32, +base: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(), +wl: List<&2, Ex.Wasm.Label>,
  +p_after: U32, +ps_after: U32, +locs: Vals(), +mask: Wd.InitMask,
  +stk_rest: Vals(), +vs_rest: List<&2, Bool>,
  +tw_c: Bool, +tout_c: T.Out, +s: Sl.Slot, +code_va: Word(64n), +tw_cal: Bool,
  +reg_vs: Vals(), +over_vs: Vals(), +args: Vals(),
  +hn_cs_q: {Nat.is_le(f_rem, q_cs) == True{} : Bool},
  +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs0, 16n)) ==
             Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), args), Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk_rest, locs}, wc}}, ws, List.replicate(Nat, q_cs, 16n)) : Wm.Wasm.Call},
  +etl0: {TotalLabels(wf0, wc) == Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)) : Nat},
  +eapp: {K.app(Sx.Wasm.Value, reg_vs, over_vs) == args : Vals()},
  +hargs_len: {List.length(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, reg_vs, over_vs)) == U32.to_nat(k) : Nat},
  +erlen: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(k, 8)) : Nat},
  +eolen: Bool.pick(Data, U32.is_lt(8, k), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(k, 8)) : Nat}, {over_vs == Nil{} : Vals()}),
  +erlen8: Bool.pick(Data, U32.is_lt(8, k), {U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs)) == 8 : U32}, Unit),
  +hreg_fit: Op.LocalsFit(0, reg_vs, 8),
  +hov_loc: Op.LocalsFit(8, over_vs, 4294967294),
  +hov_fit: Ca.OverFit(128, over_vs),
  +hargs_t: Xs.AllTyped(K.app(Sx.Wasm.Value, reg_vs, over_vs), tw_cal),
  +hr_le8: {Nat.is_le(List.length(&2, Sx.Wasm.Value, reg_vs), 8n) == True{} : Bool},
  +ho_le_w: {Nat.is_le(List.length(&2, Sx.Wasm.Value, over_vs), SimWorld.w(sw)) == True{} : Bool},
  +ht_cal: {V.Cn.type(SimWorld.cn(sw), Wd.Body.t(Sl.Slot.body(s))) == Some{It.Ty{U32.to_nat(k), tw_cal}} : Maybe<&2, It.Ty>},
  +hfe: Iv.FnEntry(xb, u, code_va, Lb.Slot.t_out(s)),
  +hcs_slot: Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), code_va),
  +hinv_s: Wd.SlotInv(s, SimWorld.n(sw), SimWorld.cn(sw)),
  +hdepth_cal: {Nat.is_le(1n+List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hnc_c: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm_c: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_c: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hlm_c: Wd.LocalsMatch(xb, rbp_c, locs, mask, 0),
  +hfl_c: Op.LocalsFit(0, locs, m),
  +hloc_t_c: Xs.AllTyped(locs, tw_c),
  +hloc_len_c: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le_c: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hok_base: Op.SlotOk(Ob.Ctx{m, Ob.Spills.of(peak0)}, base),
  +ebase_len: {U32.to_nat(base) == List.length(&2, Sx.Wasm.Value, stk_rest) : Nat},
  +hbase_le_pk: {U32.is_le(base, peak0) == True{} : Bool},
  +hbase_lt_max: {U32.is_lt(base, 4294967295) == True{} : Bool},
  +hstk_rest: Iv.StackRel(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk_rest),
  +hst_rest: Wd.StackTyped(stk_rest, vs_rest),
  +hd_le_c: {U32.is_le(U32.inc(base), p_after) == True{} : Bool},
  +hp_le_c: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.inc(base), p_after, ps_after})), peak0) == True{} : Bool},
  +htyp_c: {T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw_c, Con{tw_cal, vs_rest}) == Some{tout_c} : Maybe<&2, T.Out>},
  +hseen_c: {T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef_c: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca_c: {Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc_ret: Mc.CodeSpan(K.app(Word(8n), Ca.CallSlow.resume_bs(base, Ob.Ctx{m, Ob.Spills.of(peak0)}),
    Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.inc(base), SimWorld.n(sw), tail_bs)),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Ca.CallSlow.enter_bs(u, k, base, Ob.Ctx{m, Ob.Spills.of(peak0)}))))),
  labels_c: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw_c, wl, tail_bs, tout_c, mask>,
  outer: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  senv: SimEnv<sw, e, xb, ws>,
  p_cs: Ca.CallSlowEnterOk(e, rs, xb, bits, u, k, base, Ob.Ctx{m, Ob.Spills.of(peak0)}, reg_vs, over_vs)) ->
  SimStep<sw, f_rem, n_vm, n_cs0, e, rs, xb, bits, ws, wf0, wc>:
  (+k1, (+rs_end, (+xb2, (+xb3, (+bits2, (+hk1_ge1, (+hk1_le, (+hs1, (+erip_end0, (+er4_end0, (+er5_end0, (+er12_end0, (+er13_end0, (+er14_end, (+er15_end, (+hreg_end, (+hb1, (+ho3, (+hsav_post0, hov_post))))))))))))))))))) = p_cs
  +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +er4_0 = pin.r4(rs, rsp_c, rbp_c, hpin)
  +er5_0 = pin.r5(rs, rsp_c, rbp_c, hpin)
  +er12_0 = pin.r12(rs, rsp_c, rbp_c, hpin)
  +er13_0 = pin.r13(rs, rsp_c, rbp_c, hpin)
  +d_pad = SavePadDist(base)
  +d_call = Nat.add(d_pad, 8n)
  +rsp_call = Word.sub(64n, rsp_c, XW.U64.from_nat(d_call))
  +sp1 = Word.sub(64n, rsp_c, XW.U64.from_nat(8n))
  +rip_ret = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Ca.CallSlow.enter_bs(u, k, base, ctx_c))))
  +xb_post = St.Bytes.store64(xb3, rsp_call, rip_ret)
  +erc_eq: {Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(d_call)) == rsp_call : Word(64n)} =
    Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(d_call)), XE.Regs.get(rs, 4), rsp_c, er4_0)
  +er4_end: {XE.Regs.get(rs_end, 4) == rsp_call : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs_end, 4), Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(d_call)), rsp_call, er4_end0, erc_eq)
  +er5_end: {XE.Regs.get(rs_end, 5) == rbp_c : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs_end, 5), XE.Regs.get(rs, 5), rbp_c, er5_end0, er5_0)
  +er12_end: {XE.Regs.get(rs_end, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs_end, 12), XE.Regs.get(rs, 12), St.Heap.va(), er12_end0, er12_0)
  +er13_end: {XE.Regs.get(rs_end, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs_end, 13), XE.Regs.get(rs, 13), St.Flat.va(), er13_end0, er13_0)
  +efe_code = fn_entry.code(xb, u, code_va, Lb.Slot.t_out(s), hfe)
  +erip_end: {XE.Regs.rip(rs_end) == code_va : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs_end), St.Bytes.load64(xb, H.W64(256, U32.add(1048576, U32.shln(u, 4n)))), code_va, erip_end0, efe_code)
  +hd_pad64: {Nat.is_le(d_pad, 64n) == True{} : Bool} = save_pad_dist.le64(base)
  +hd_call72: {Nat.is_le(d_call, 72n) == True{} : Bool} = Ca.nat.le.add_both(d_pad, 64n, 8n, 8n, hd_pad64, {==})
  +hd_call128: {Nat.is_le(d_call, 128n) == True{} : Bool} = K.le.trans(d_call, 72n, 128n, hd_call72, {==})
  +hd_all160: {Nat.is_le(Nat.add(d_call, 8n), 160n) == True{} : Bool} = K.le.trans(Nat.add(d_call, 8n), 80n, 160n, Ca.nat.le.add_both(d_call, 72n, 8n, 8n, hd_call72, {==}), {==})
  +hfl_pair = sub_nat.sub10_floor(rbp_c, rsp_c, ctx_c, List.length(&2, Ex.Wasm.Frame, wc), Nat.add(d_call, 8n), hhi_c, hdepth_cal, fs.eq(rbp_c, rsp_c, ctx_c, hfs_c), hd_all160)
  +hsp74 = K.p2.fst({U32.is_ge(St.Hi(rsp_c), 28674) == True{} : Bool}, {U32.is_ge(St.Hi(Word.sub(64n, rsp_c, XW.U64.from_nat(Nat.add(d_call, 8n)))), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool}, hfl_pair)
  +hhi_rbp1_dc = K.p2.snd({U32.is_ge(St.Hi(rsp_c), 28674) == True{} : Bool}, {U32.is_ge(St.Hi(Word.sub(64n, rsp_c, XW.U64.from_nat(Nat.add(d_call, 8n)))), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool}, hfl_pair)
  +hhi_rbp1_fl: {U32.is_ge(St.Hi(Word.sub(64n, rsp_call, XW.U64.from_nat(8n))), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool} =
    (%Equal.sym(Word(64n), Word.sub(64n, rsp_call, XW.U64.from_nat(8n)), Word.sub(64n, rsp_c, XW.U64.from_nat(Nat.add(d_call, 8n))), Ct.word.sub.sub_nat(rsp_c, d_call, 8n)) :
       {U32.is_ge(St.Hi(_), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool}; hhi_rbp1_dc)
  +hsp_hi73: {U32.is_ge(St.Hi(rsp_c), 28673) == True{} : Bool} = u32.ge.trans(St.Hi(rsp_c), 28674, 28673, hsp74, {==})
  +hsp_le: {XW.U64.le_u(rsp_c, XEl.Stack.rsp()) == True{} : Bool} =
    Iv.cmp.trans.le(64n, rsp_c, rbp_c, XEl.Stack.rsp(),
      (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), fs.eq(rbp_c, rsp_c, ctx_c, hfs_c)) : {XW.U64.le_u(_, rbp_c) == True{} : Bool};
       Op.slot_addr.le_rbp(rbp_c, Ob.Frame.slots(ctx_c), fs.hi(rbp_c, rsp_c, ctx_c, hfs_c))),
      fs.le(rbp_c, rsp_c, ctx_c, hfs_c))
  +hr_rc: Iv.StackRange(rsp_call) = Ca.sub_nat.sr(rsp_c, d_call, hsp_hi73, hsp_le, hd_call128)
  +hal_sp: St.Aligned8(rsp_c) =
    (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), fs.eq(rbp_c, rsp_c, ctx_c, hfs_c)) : St.Aligned8(_);
     Iv.slot_addr.aligned8(rbp_c, Ob.Frame.slots(ctx_c), fs.al(rbp_c, rsp_c, ctx_c, hfs_c)))
  +hal_rc: St.Aligned8(rsp_call) =
    (%Ct.word.sub.sub_nat(rsp_c, d_pad, 8n) : St.Aligned8(_);
     Ct.aligned8.sub(Word.sub(64n, rsp_c, XW.U64.from_nat(d_pad)), H.W64(0, 8),
       Ct.aligned8.sub(rsp_c, XW.U64.from_nat(d_pad), hal_sp, Ca.aligned8.save_pad(U32.min(base, 8), Ca.u32.min.le_r(base, 8))), ({==}, ({==}, {==}))))
  +hsp1_le_s1: {XW.U64.le_u(sp1, Iv.SlotAddr(rbp_c, 1)) == True{} : Bool} = sp1.le_slot1(rbp_c, rsp_c, ctx_c, fs.hi(rbp_c, rsp_c, ctx_c, hfs_c), fs.eq(rbp_c, rsp_c, ctx_c, hfs_c), hlt_c)
  +hsp1_le_top: {XW.U64.le_u(sp1, SimWorld.bound_top(sw)) == True{} : Bool} = Iv.cmp.trans.le(64n, sp1, Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw), hsp1_le_s1, hb_top_c)
  +hrc_le_sp1: {XW.U64.le_u(rsp_call, sp1) == True{} : Bool} = Ca.w64.sub_lt_le(rsp_c, d_pad, hsp_hi73, hd_pad64)
  +hrc_le_top: {XW.U64.le_u(rsp_call, SimWorld.bound_top(sw)) == True{} : Bool} = Iv.cmp.trans.le(64n, rsp_call, sp1, SimWorld.bound_top(sw), hrc_le_sp1, hsp1_le_top)
  +hb1_c: Op.BelowEq(xb, xb2, sp1) = (%Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs, 4), rsp_c, er4_0) : Op.BelowEq(xb, xb2, _); hb1)
  +hb_st: Op.BelowEq(xb3, xb_post, rsp_call) = Op.below.store(xb3, xb3, rsp_call, rsp_call, rip_ret, Op.below.refl(xb3, rsp_call), hal_rc, hr_rc, w64.le.refl(rsp_call))
  +hc_post: Wd.CallMemEq(xb, xb_post, sp1) =
    Wd.call_mem.trans(xb, xb3, xb_post, sp1,
      Wd.call_mem.trans(xb, xb2, xb3, sp1, Wd.call_mem.of_below(xb, xb2, sp1, hb1_c), Wd.call_mem.of_over(xb2, xb3, sp1, ho3)),
      Wd.call_mem.widen(xb3, xb_post, rsp_call, sp1, hrc_le_sp1, Wd.call_mem.of_below(xb3, xb_post, rsp_call, hb_st)))
  +senv1 = sim_env.below(sw, e, xb, xb2, ws, sp1, hsp1_le_top, hb1_c, senv)
  +senv2 = sim_env.over(sw, e, xb2, xb3, ws, ho3, senv1)
  +senv3 = sim_env.below(sw, e, xb3, xb_post, ws, rsp_call, hrc_le_top, hb_st, senv2)
  +senv_post = sim_env.with_call(sw, e, xb_post, ws, senv3)
  +hs1_c: XSt.Steps(k1, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(Ca.Env.with_call(e), rs_end, xb_post, bits2)) =
    (%erc_eq : XSt.Steps(k1, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(Ca.Env.with_call(e), rs_end, St.Bytes.store64(xb3, _, rip_ret), bits2)); hs1)
  +hov_post_c: Ca.OverArgs(xb_post, 128, over_vs) = (%erc_eq : Ca.OverArgs(St.Bytes.store64(xb3, _, rip_ret), 128, over_vs); hov_post)
  +hsav_post: Ct.SavedAt(xb_post, rsp_c, 0n, Ca.SlotRegList(U32.to_nat(U32.min(base, 8)), 0), rs) =
    (%erc_eq : Ct.SavedAt(St.Bytes.store64(xb3, _, rip_ret), rsp_c, 0n, Ca.SlotRegList(U32.to_nat(U32.min(base, 8)), 0), rs);
     %er4_0 : Ct.SavedAt(St.Bytes.store64(xb3, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(d_call)), rip_ret), _, 0n, Ca.SlotRegList(U32.to_nat(U32.min(base, 8)), 0), rs); hsav_post0)
  +hhi_rbp1_81: {U32.is_ge(St.Hi(Word.sub(64n, XE.Regs.get(rs_end, 4), XW.U64.from_nat(8n))), 28681) == True{} : Bool} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs_end, 4), rsp_call, er4_end) : {U32.is_ge(St.Hi(Word.sub(64n, _, XW.U64.from_nat(8n))), 28681) == True{} : Bool};
     u32.ge.trans(St.Hi(Word.sub(64n, rsp_call, XW.U64.from_nat(8n))), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc)), 28681, hhi_rbp1_fl, hi_floor.ge_28681(1n+List.length(&2, Ex.Wasm.Frame, wc), hdepth_cal)))
  +hle_rbp1: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs_end, 4), XW.U64.from_nat(8n)), XEl.Stack.rsp()) == True{} : Bool} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs_end, 4), rsp_call, er4_end) : {XW.U64.le_u(Word.sub(64n, _, XW.U64.from_nat(8n)), XEl.Stack.rsp()) == True{} : Bool};
     Iv.cmp.trans.le(64n, Word.sub(64n, rsp_call, XW.U64.from_nat(8n)), rsp_c, XEl.Stack.rsp(),
       (%Equal.sym(Word(64n), Word.sub(64n, rsp_call, XW.U64.from_nat(8n)), Word.sub(64n, rsp_c, XW.U64.from_nat(Nat.add(d_call, 8n))), Ct.word.sub.sub_nat(rsp_c, d_call, 8n)) : {XW.U64.le_u(_, rsp_c) == True{} : Bool};
        Ca.sub_nat.le(rsp_c, Nat.add(d_call, 8n), hsp_hi73, hsp_le, K.le.trans(Nat.add(d_call, 8n), 80n, 128n, Ca.nat.le.add_both(d_call, 72n, 8n, 8n, hd_call72, {==}), {==}))), hsp_le))
  +hal_sp_end: St.Aligned8(XE.Regs.get(rs_end, 4)) = (%Equal.sym(Word(64n), XE.Regs.get(rs_end, 4), rsp_call, er4_end) : St.Aligned8(_); hal_rc)
  +hcs_rip: Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs_end)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs_end), code_va, erip_end) : Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), _); hcs_slot)
  +ent = sim.enter_slot(sw, Ca.Env.with_call(e), rs_end, xb_post, bits2, ws, s, reg_vs, over_vs, k, tw_cal, ht_cal,
    er12_end, er13_end, er14_end, er15_end, hal_sp_end, hhi_rbp1_81, hle_rbp1, hargs_len, erlen, eolen, erlen8,
    hreg_fit, hreg_end, hov_loc, hov_fit, hov_post_c, hargs_t, hinv_s, hcs_rip, senv_post)
  sim.step.call.slow_finish(sw, f_rem, n_vm, n_cs0, q_cs, e, rs, xb, bits, ws, wf0, wc,
    rsp_c, rbp_c, m, peak0, base, rest, tail_bs, wl, p_after, ps_after, locs, mask, stk_rest, vs_rest, tw_c, tout_c, s, tw_cal,
    reg_vs, over_vs, args, k1, rs_end, xb_post, bits2, rip_ret, hn_cs_q, ew_step, etl0, eapp, hk1_ge1, hk1_le, hr_le8, ho_le_w,
    hs1_c, hc_post, er4_end, er5_end, St.load64.store64.eq(xb3, rsp_call, rip_ret), hsav_post,
    hdepth_cal, edepth, hhi_rbp1_fl, hr_rc, hsp1_le_s1, hsp74, hsp_le, hb_top_c, hfs_c, hr8_c, hhi_c,
    hnc_c, hlt_c, hm_c, hpk_c, hlm_c, hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, hok_base, ebase_len, hbase_le_pk, hbase_lt_max,
    hstk_rest, hst_rest, hd_le_c, hp_le_c, htyp_c, hseen_c, hdef_c, hca_c, hc_ret, labels_c, outer, senv_post, ent)

# OOS unpacker for CallOosOk
def sim.step.call.oos_unpack(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs0: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>, +bnd: Nat,
  +hbnd_le: {Nat.is_le(1n+bnd, K_step(SimWorld.w(sw))) == True{} : Bool},
  +hholds_f: {X86.X86.holds(SimWorld.e0_calls(sw), 16n) == False{} : Bool},
  p_oos: Ca.CallOosOk(e, rs, xb, bits, bnd)) ->
  SimStep<sw, f_rem, n_vm, n_cs0, e, rs, xb, bits, ws, wf0, wc>:
  (+k1, (+s_pre, (+hk_le, (+hs1, hoos)))) = p_oos
  +h1k: {Nat.is_le(1n+k1, K_step(SimWorld.w(sw))) == True{} : Bool} = K.le.trans(1n+k1, 1n+bnd, K_step(SimWorld.w(sw)), hk_le, hbnd_le)
  SimStep.stop{SimOut.x86_oos{k1, s_pre, hs1, hoos, nat.le.mul_succ(1n+k1, f_rem, K_step(SimWorld.w(sw)), h1k), hholds_f}}

# Dispatch fast vs slow & X86 grant vs deny
def sim.step.call.dispatch(is_z: Bool, grant: Bool,
  +sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs0: Nat, +q_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +u: U32, +k: U32, +d: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(), +wl: List<&2, Ex.Wasm.Label>,
  +p_after: U32, +ps_after: U32, +locs: Vals(), +mask: Wd.InitMask,
  +tw_c: Bool, +tout_c: T.Out, +s: Sl.Slot, +code_va: Word(64n), +tw_cal: Bool,
  +stk: Vals(), +vs_rest: List<&2, Bool>,
  +ez: {U32.is_zero(U32.sub(d, k)) == is_z : Bool},
  +egrant: {XE.Calls.grant(Ca.Env.calls(e), 1n+Mc.Env.depth(e)) == grant : Bool},
  +hn_cs_q: {Nat.is_le(f_rem, q_cs) == True{} : Bool},
  +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs0, 16n)) ==
             Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw),
               Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k)))),
                   Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(k)), locs}, wc}},
               ws, List.replicate(Nat, q_cs, 16n)) : Wm.Wasm.Call},
  +etl0: {TotalLabels(wf0, wc) == Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)) : Nat},
  +ht_cal: {V.Cn.type(SimWorld.cn(sw), Wd.Body.t(Sl.Slot.body(s))) == Some{It.Ty{U32.to_nat(k), tw_cal}} : Maybe<&2, It.Ty>},
  +hfe: Iv.FnEntry(xb, u, code_va, Lb.Slot.t_out(s)),
  +hcs_slot: Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), code_va),
  +hinv_s: Wd.SlotInv(s, SimWorld.n(sw), SimWorld.cn(sw)),
  +hu_lt: {U32.is_lt(u, 268435456) == True{} : Bool},
  +hnc_u: {H.carry(1048576, U32.shln(u, 4n)) == False{} : Bool},
  +hnc8_u: {H.carry(U32.add(1048576, U32.shln(u, 4n)), 8) == False{} : Bool},
  +hle_bss_u: {U32.is_le(U32.add(U32.add(1048576, U32.shln(u, 4n)), 8), Mc.Env.bss(e)) == True{} : Bool},
  +hdepth_cal: {Nat.is_le(1n+List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hnc_c: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm_c: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_c: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hlm_c: Wd.LocalsMatch(xb, rbp_c, locs, mask, 0),
  +hfl_c: Op.LocalsFit(0, locs, m),
  +hloc_t_c: Xs.AllTyped(locs, tw_c),
  +hloc_len_c: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le_c: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hd_le_pk: {U32.is_le(d, peak0) == True{} : Bool},
  +hd_le_c: {U32.is_le(U32.inc(U32.sub(d, k)), p_after) == True{} : Bool},
  +hp_le_c: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.inc(U32.sub(d, k)), p_after, ps_after})), peak0) == True{} : Bool},
  +htyp_c: {T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw_c, Con{tw_cal, vs_rest}) == Some{tout_c} : Maybe<&2, T.Out>},
  +hseen_c: {T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef_c: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca_c: {Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc_all: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.call{u, k}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  labels_c: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw_c, wl, tail_bs, tout_c, mask>,
  outer: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  +senv: SimEnv<sw, e, xb, ws>,
  pa: PrepArgs<rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, k, tw_cal, stk, vs_rest, SimWorld.w(sw)>) ->
  SimStep<sw, f_rem, n_vm, n_cs0, e, rs, xb, bits, ws, wf0, wc>:
  match is_z grant ez egrant pa:
    case True{} True{} ez0 egr0 PrepArgs{+args, +stk_rest, +reg_vs, +over_vs, +eargs, +estk_rest, eapp, hargs_len, +ebase_len, _, _, _, +hst_rest, hargs_t, erlen, +eolen, erlen8, hreg_fit, hov_loc, +hov_fit, hsh_reg, _, +hsp_ov, +hsp_ov_fit, hr_le8, ho_le_w}:
      +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +base = U32.sub(d, k)
      +eb0: {base == 0 : U32} = u32.zero.of(base, ez0)
      +enil_stkr: {stk_rest == Nil{} : Vals()} =
        vals.nil_of_len0(stk_rest, (%eb0 : {List.length(&2, Sx.Wasm.Value, stk_rest) == U32.to_nat(_) : Nat}; ebase_len))
      +enil_vsr: {vs_rest == Nil{} : List<&2, Bool>} =
        stack_typed.nil_r(vs_rest, (%enil_stkr : Wd.StackTyped(_, vs_rest); hst_rest))
      +er4_0 = pin.r4(rs, rsp_c, rbp_c, hpin)
      +er5_0 = pin.r5(rs, rsp_c, rbp_c, hpin)
      +er14_0 = pin.r14(rs, rsp_c, rbp_c, hpin)
      +er15_0 = pin.r15(rs, rsp_c, rbp_c, hpin)
      +hal_c = fs.al(rbp_c, rsp_c, ctx_c, hfs_c)
      +hhi_c81 = fs.hi(rbp_c, rsp_c, ctx_c, hfs_c)
      +hle_c = fs.le(rbp_c, rsp_c, ctx_c, hfs_c)
      +ersp_c = fs.eq(rbp_c, rsp_c, ctx_c, hfs_c)
      +hfl_pair = sub_nat.sub10_floor(rbp_c, rsp_c, ctx_c, List.length(&2, Ex.Wasm.Frame, wc), 16n, hhi_c, hdepth_cal, ersp_c, {==})
      +hsp74 = K.p2.fst({U32.is_ge(St.Hi(rsp_c), 28674) == True{} : Bool}, {U32.is_ge(St.Hi(Word.sub(64n, rsp_c, XW.U64.from_nat(16n))), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool}, hfl_pair)
      +hsp_hi73: {U32.is_ge(St.Hi(rsp_c), 28673) == True{} : Bool} = u32.ge.trans(St.Hi(rsp_c), 28674, 28673, hsp74, {==})
      +hsp_le: {XW.U64.le_u(rsp_c, XEl.Stack.rsp()) == True{} : Bool} =
        Iv.cmp.trans.le(64n, rsp_c, rbp_c, XEl.Stack.rsp(),
          (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c) : {XW.U64.le_u(_, rbp_c) == True{} : Bool}; Op.slot_addr.le_rbp(rbp_c, Ob.Frame.slots(ctx_c), hhi_c81)), hle_c)
      +hal_sp: St.Aligned8(rsp_c) = (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c) : St.Aligned8(_); Iv.slot_addr.aligned8(rbp_c, Ob.Frame.slots(ctx_c), hal_c))
      +lim = U32.inc(Ob.Frame.slots(ctx_c))
      +hfs_lt: {U32.is_lt(Ob.Frame.slots(ctx_c), 4294967295) == True{} : Bool} =
        K.p2.snd({U32.is_le(U32.add(m, Ob.Spills.of(peak0)), Ob.Frame.slots(ctx_c)) == True{} : Bool}, {U32.is_lt(Ob.Frame.slots(ctx_c), 4294967295) == True{} : Bool}, Op.frame_slots.bounds(ctx_c, hlt_c))
      +esp_lim: {Word.sub(64n, rsp_c, XW.U64.from_nat(8n)) == Iv.SlotAddr(rbp_c, lim) : Word(64n)} =
        Equal.trans(Word(64n), Word.sub(64n, rsp_c, H.W64(0, 8)), Word.sub(64n, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), H.W64(0, 8)), Iv.SlotAddr(rbp_c, lim),
          Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, H.W64(0, 8)), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c),
          Op.slot_addr.sub8(rbp_c, Ob.Frame.slots(ctx_c), hhi_c81, hfs_lt))
      +hsp_below: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {XW.U64.le_u(Word.sub(64n, _, XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool};
         %Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {XW.U64.le_u(Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), Iv.SlotAddr(_, lim)) == True{} : Bool};
         %Equal.sym(Word(64n), Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), Iv.SlotAddr(rbp_c, lim), esp_lim) : {XW.U64.le_u(_, Iv.SlotAddr(rbp_c, lim)) == True{} : Bool};
         w64.le.refl(Iv.SlotAddr(rbp_c, lim)))
      +e8_eq: {U32.add(base, 8) == 8 : U32} = (%Equal.sym(U32, base, 0, eb0) : {U32.add(_, 8) == 8 : U32}; {==})
      +hfit_ov8: Op.LocalsFit(Ob.Spill.slot(ctx_c, 8), over_vs, lim) = (%e8_eq : Op.LocalsFit(Ob.Spill.slot(ctx_c, _), over_vs, lim); hsp_ov_fit)
      +hsp_ov8: Ca.SpillArgs(xb, XE.Regs.get(rs, 5), Ob.Spill.slot(ctx_c, 8), over_vs) =
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : Ca.SpillArgs(xb, _, Ob.Spill.slot(ctx_c, 8), over_vs);
         %e8_eq : Ca.SpillArgs(xb, rbp_c, Ob.Spill.slot(ctx_c, _), over_vs); hsp_ov)
      +hc_call_sw = Xs.code_span.pure.fst(o => Ob.Emit.call(u, k, ctx_c, d, o), Xe.pure.call(u, k, ctx_c, d),
        Xe.Code.bytes(rest, ctx_c, U32.inc(base), SimWorld.n(sw), tail_bs), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs), hc_all)
      +hc_rest_sw = Xs.code_span.pure.snd(o => Ob.Emit.call(u, k, ctx_c, d, o), Xe.pure.call(u, k, ctx_c, d),
        Xe.Code.bytes(rest, ctx_c, U32.inc(base), SimWorld.n(sw), tail_bs), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs), hc_all)
      +hc_call_e = sim.code_span.to_env(sw, e, xb, ws, Xe.pure.bs(o => Ob.Emit.call(u, k, ctx_c, d, o), Xe.pure.call(u, k, ctx_c, d)), XE.Regs.rip(rs), senv, hc_call_sw)
      +p_cf = Ca.step.call_fast_enter(e, rs, xb, bits, u, k, ctx_c, d, lim, over_vs, ez0, er14_0, er15_0,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : St.Aligned8(_); hal_sp),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {U32.is_ge(St.Hi(_), 28673) == True{} : Bool}; hsp_hi73),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hsp_le),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : St.Aligned8(_); hal_c),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi_c81),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle_c),
        sim_env.hbss(sw, e, xb, ws, senv), hu_lt, hnc_u, hnc8_u, hle_bss_u, egr0, hsp_below, eolen, hfit_ov8, hov_fit, hsp_ov8,
        sim_env.code_same_env(sw, e, xb, ws, senv), hc_call_e)
      +ew_step2: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs0, 16n)) ==
                  Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), args), Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, Nil{}, locs}, wc}}, ws, List.replicate(Nat, q_cs, 16n)) : Wm.Wasm.Call} =
        (%Equal.sym(Vals(), args, List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k))), eargs) :
          {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs0, 16n)) ==
           Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), _), Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, Nil{}, locs}, wc}}, ws, List.replicate(Nat, q_cs, 16n)) : Wm.Wasm.Call};
         %Equal.trans(Vals(), List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(k)), stk_rest, Nil{},
           Equal.sym(Vals(), stk_rest, List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(k)), estk_rest), enil_stkr) :
           {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs0, 16n)) ==
            Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k)))),
              Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, _, locs}, wc}}, ws, List.replicate(Nat, q_cs, 16n)) : Wm.Wasm.Call}; ew_step)
      +hd1: {U32.is_le(1, p_after) == True{} : Bool} = (%eb0 : {U32.is_le(U32.inc(_), p_after) == True{} : Bool}; hd_le_c)
      +hp1: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{1, p_after, ps_after})), peak0) == True{} : Bool} =
        (%eb0 : {U32.is_le(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.inc(_), p_after, ps_after})), peak0) == True{} : Bool}; hp_le_c)
      +ht1: {T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw_c, [tw_cal]) == Some{tout_c} : Maybe<&2, T.Out>} =
        (%enil_vsr : {T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw_c, Con{tw_cal, _}) == Some{tout_c} : Maybe<&2, T.Out>}; htyp_c)
      +hc_ret1: Mc.CodeSpan(Xe.Code.bytes(rest, ctx_c, 1, SimWorld.n(sw), tail_bs), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw),
        Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Emit.call(u, k, ctx_c, d, o), Xe.pure.call(u, k, ctx_c, d)))))) =
        (%eb0 : Mc.CodeSpan(Xe.Code.bytes(rest, ctx_c, U32.inc(_), SimWorld.n(sw), tail_bs), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw),
          Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Emit.call(u, k, ctx_c, d, o), Xe.pure.call(u, k, ctx_c, d)))))); hc_rest_sw)
      sim.step.call.fast_enter_ok(sw, f_rem, n_vm, n_cs0, q_cs, e, rs, xb, bits, ws, wf0, wc,
        u, k, d, rsp_c, rbp_c, m, peak0, rest, tail_bs, wl, p_after, ps_after, locs, mask, tw_c, tout_c, s, code_va, tw_cal,
        reg_vs, over_vs, args, ez0, hn_cs_q, ew_step2, etl0, eapp, hargs_len, erlen, eolen, erlen8, hreg_fit, hov_loc, hov_fit, hargs_t,
        hsh_reg, hr_le8, ho_le_w, ht_cal, hfe, hcs_slot, hinv_s, hdepth_cal, edepth, hpin, hfs_c, hr8_c, hhi_c,
        hnc_c, hlt_c, hm_c, hpk_c, hb_top_c, hlm_c, hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, hd1, hp1, ht1, hseen_c, hdef_c, hca_c, hc_ret1,
        labels_c, outer, senv, p_cf)
    case True{} False{} ez0 egr0 PrepArgs{_, _, +reg_vs, +over_vs, _, _, _, _, _, _, _, _, _, _, _, eolen, _, _, _, hov_fit, _, _, +hsp_ov, +hsp_ov_fit, hr_le8, ho_le_w}:
      +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +base = U32.sub(d, k)
      +eb0: {base == 0 : U32} = u32.zero.of(base, ez0)
      +er4_0 = pin.r4(rs, rsp_c, rbp_c, hpin)
      +er5_0 = pin.r5(rs, rsp_c, rbp_c, hpin)
      +er14_0 = pin.r14(rs, rsp_c, rbp_c, hpin)
      +er15_0 = pin.r15(rs, rsp_c, rbp_c, hpin)
      +hal_c = fs.al(rbp_c, rsp_c, ctx_c, hfs_c)
      +hhi_c81 = fs.hi(rbp_c, rsp_c, ctx_c, hfs_c)
      +hle_c = fs.le(rbp_c, rsp_c, ctx_c, hfs_c)
      +ersp_c = fs.eq(rbp_c, rsp_c, ctx_c, hfs_c)
      +hfl_pair = sub_nat.sub10_floor(rbp_c, rsp_c, ctx_c, List.length(&2, Ex.Wasm.Frame, wc), 16n, hhi_c, hdepth_cal, ersp_c, {==})
      +hsp74 = K.p2.fst({U32.is_ge(St.Hi(rsp_c), 28674) == True{} : Bool}, {U32.is_ge(St.Hi(Word.sub(64n, rsp_c, XW.U64.from_nat(16n))), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool}, hfl_pair)
      +hsp_hi73: {U32.is_ge(St.Hi(rsp_c), 28673) == True{} : Bool} = u32.ge.trans(St.Hi(rsp_c), 28674, 28673, hsp74, {==})
      +hsp_le: {XW.U64.le_u(rsp_c, XEl.Stack.rsp()) == True{} : Bool} =
        Iv.cmp.trans.le(64n, rsp_c, rbp_c, XEl.Stack.rsp(),
          (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c) : {XW.U64.le_u(_, rbp_c) == True{} : Bool}; Op.slot_addr.le_rbp(rbp_c, Ob.Frame.slots(ctx_c), hhi_c81)), hle_c)
      +hal_sp: St.Aligned8(rsp_c) = (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c) : St.Aligned8(_); Iv.slot_addr.aligned8(rbp_c, Ob.Frame.slots(ctx_c), hal_c))
      +lim = U32.inc(Ob.Frame.slots(ctx_c))
      +hfs_lt: {U32.is_lt(Ob.Frame.slots(ctx_c), 4294967295) == True{} : Bool} =
        K.p2.snd({U32.is_le(U32.add(m, Ob.Spills.of(peak0)), Ob.Frame.slots(ctx_c)) == True{} : Bool}, {U32.is_lt(Ob.Frame.slots(ctx_c), 4294967295) == True{} : Bool}, Op.frame_slots.bounds(ctx_c, hlt_c))
      +esp_lim: {Word.sub(64n, rsp_c, XW.U64.from_nat(8n)) == Iv.SlotAddr(rbp_c, lim) : Word(64n)} =
        Equal.trans(Word(64n), Word.sub(64n, rsp_c, H.W64(0, 8)), Word.sub(64n, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), H.W64(0, 8)), Iv.SlotAddr(rbp_c, lim),
          Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, H.W64(0, 8)), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c),
          Op.slot_addr.sub8(rbp_c, Ob.Frame.slots(ctx_c), hhi_c81, hfs_lt))
      +hsp_below: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {XW.U64.le_u(Word.sub(64n, _, XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool};
         %Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {XW.U64.le_u(Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), Iv.SlotAddr(_, lim)) == True{} : Bool};
         %Equal.sym(Word(64n), Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), Iv.SlotAddr(rbp_c, lim), esp_lim) : {XW.U64.le_u(_, Iv.SlotAddr(rbp_c, lim)) == True{} : Bool};
         w64.le.refl(Iv.SlotAddr(rbp_c, lim)))
      +e8_eq: {U32.add(base, 8) == 8 : U32} = (%Equal.sym(U32, base, 0, eb0) : {U32.add(_, 8) == 8 : U32}; {==})
      +hfit_ov8: Op.LocalsFit(Ob.Spill.slot(ctx_c, 8), over_vs, lim) = (%e8_eq : Op.LocalsFit(Ob.Spill.slot(ctx_c, _), over_vs, lim); hsp_ov_fit)
      +hsp_ov8: Ca.SpillArgs(xb, XE.Regs.get(rs, 5), Ob.Spill.slot(ctx_c, 8), over_vs) =
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : Ca.SpillArgs(xb, _, Ob.Spill.slot(ctx_c, 8), over_vs);
         %e8_eq : Ca.SpillArgs(xb, rbp_c, Ob.Spill.slot(ctx_c, _), over_vs); hsp_ov)
      +hc_call_sw = Xs.code_span.pure.fst(o => Ob.Emit.call(u, k, ctx_c, d, o), Xe.pure.call(u, k, ctx_c, d),
        Xe.Code.bytes(rest, ctx_c, U32.inc(base), SimWorld.n(sw), tail_bs), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs), hc_all)
      +hc_call_e = sim.code_span.to_env(sw, e, xb, ws, Xe.pure.bs(o => Ob.Emit.call(u, k, ctx_c, d, o), Xe.pure.call(u, k, ctx_c, d)), XE.Regs.rip(rs), senv, hc_call_sw)
      +p_oos = Ca.step.call_fast_oos(e, rs, xb, bits, u, k, ctx_c, d, lim, over_vs, ez0, er14_0, er15_0,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : St.Aligned8(_); hal_sp),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {U32.is_ge(St.Hi(_), 28673) == True{} : Bool}; hsp_hi73),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hsp_le),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : St.Aligned8(_); hal_c),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi_c81),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle_c),
        sim_env.hbss(sw, e, xb, ws, senv), hu_lt, hnc_u, hnc8_u, hle_bss_u, egr0, hsp_below, eolen, hfit_ov8, hov_fit, hsp_ov8,
        sim_env.code_same_env(sw, e, xb, ws, senv), hc_call_e)
      +hd16: {Nat.is_le(1n+Mc.Env.depth(e), 16n) == True{} : Bool} = (%Equal.sym(Nat, Mc.Env.depth(e), 1n+List.length(&2, Ex.Wasm.Frame, wc), edepth) : {Nat.is_le(1n+_, 16n) == True{} : Bool}; hdepth_cal)
      +hholds_f = calls_holds.false_of_deny(SimWorld.e0_calls(sw), Ca.Env.calls(e), 1n+Mc.Env.depth(e), hd16, egr0, sim_env.hcalls(sw, e, xb, ws, senv))
      +bnd = Nat.add(11n, Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs)))
      +hbnd_le: {Nat.is_le(1n+bnd, K_step(SimWorld.w(sw))) == True{} : Bool} =
        call_stop_steps.le_k_step(bnd, 21n, List.length(&2, Sx.Wasm.Value, reg_vs), List.length(&2, Sx.Wasm.Value, over_vs), SimWorld.w(sw), {==}, hr_le8, ho_le_w,
          call_fast.bound_lift(bnd, List.length(&2, Sx.Wasm.Value, reg_vs), List.length(&2, Sx.Wasm.Value, over_vs),
            Ca.nat.le.add_both(11n, 12n, Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs)), {==}, K.le.refl(Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))))
      sim.step.call.oos_unpack(sw, f_rem, n_vm, n_cs0, e, rs, xb, bits, ws, wf0, wc, bnd, hbnd_le, hholds_f, p_oos)
    case False{} True{} ez0 egr0 PrepArgs{+args, +stk_rest, +reg_vs, +over_vs, +eargs, +estk_rest, eapp, hargs_len, +ebase_len, +hbase_le_d, +hbase_lt2g, hstk_rest, hst_rest, hargs_t, +erlen, +eolen, erlen8, +hreg_fit, hov_loc, +hov_fit, hsh_reg, hsh_fit, +hsp_ov, +hsp_ov_fit, hr_le8, ho_le_w}:
      +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +base = U32.sub(d, k)
      +hpos: {U32.is_lt(0, base) == True{} : Bool} = u32.pos_of_not_zero.go(U32.to_nat(base), base, {==}, ez0)
      +hbase_le_pk: {U32.is_le(base, peak0) == True{} : Bool} = Op.u32.le.trans(base, d, peak0, hbase_le_d, hd_le_pk)
      +hbase_lt_max: {U32.is_lt(base, 4294967295) == True{} : Bool} = Op.u32.lt_trans(base, 2147483648, 4294967295, hbase_lt2g, {==})
      +hsf_c: Op.SpillsFit(ctx_c, peak0) = (hnc_c, (hlt_c, Op.u32.le.refl(Ob.Spills.of(peak0))))
      +hbase_lt_pk: {U32.is_lt(base, peak0) == True{} : Bool} =
        Op.u32.lt_le_lt(base, U32.inc(base), peak0, Wd.u32.lt.inc(base, hbase_lt_max),
          Op.u32.le.trans(U32.inc(base), p_after, peak0, hd_le_c,
            Op.u32.le.trans(p_after, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.inc(base), p_after, ps_after})), peak0,
              Wd.depth.peak.mono(rest, Ob.Depth{U32.inc(base), p_after, ps_after}), hp_le_c)))
      +hok_base: Op.SlotOk(ctx_c, base) = Op.spills_fit.slot(ctx_c, peak0, base, hbase_lt_pk, hsf_c)
      +er4_0 = pin.r4(rs, rsp_c, rbp_c, hpin)
      +er5_0 = pin.r5(rs, rsp_c, rbp_c, hpin)
      +er14_0 = pin.r14(rs, rsp_c, rbp_c, hpin)
      +er15_0 = pin.r15(rs, rsp_c, rbp_c, hpin)
      +hal_c = fs.al(rbp_c, rsp_c, ctx_c, hfs_c)
      +hhi_c81 = fs.hi(rbp_c, rsp_c, ctx_c, hfs_c)
      +hle_c = fs.le(rbp_c, rsp_c, ctx_c, hfs_c)
      +ersp_c = fs.eq(rbp_c, rsp_c, ctx_c, hfs_c)
      +hfl_pair = sub_nat.sub10_floor(rbp_c, rsp_c, ctx_c, List.length(&2, Ex.Wasm.Frame, wc), 16n, hhi_c, hdepth_cal, ersp_c, {==})
      +hsp74 = K.p2.fst({U32.is_ge(St.Hi(rsp_c), 28674) == True{} : Bool}, {U32.is_ge(St.Hi(Word.sub(64n, rsp_c, XW.U64.from_nat(16n))), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool}, hfl_pair)
      +hsp_le: {XW.U64.le_u(rsp_c, XEl.Stack.rsp()) == True{} : Bool} =
        Iv.cmp.trans.le(64n, rsp_c, rbp_c, XEl.Stack.rsp(),
          (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c) : {XW.U64.le_u(_, rbp_c) == True{} : Bool}; Op.slot_addr.le_rbp(rbp_c, Ob.Frame.slots(ctx_c), hhi_c81)), hle_c)
      +hal_sp: St.Aligned8(rsp_c) = (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c) : St.Aligned8(_); Iv.slot_addr.aligned8(rbp_c, Ob.Frame.slots(ctx_c), hal_c))
      +lim = U32.inc(Ob.Frame.slots(ctx_c))
      +hfs_lt: {U32.is_lt(Ob.Frame.slots(ctx_c), 4294967295) == True{} : Bool} =
        K.p2.snd({U32.is_le(U32.add(m, Ob.Spills.of(peak0)), Ob.Frame.slots(ctx_c)) == True{} : Bool}, {U32.is_lt(Ob.Frame.slots(ctx_c), 4294967295) == True{} : Bool}, Op.frame_slots.bounds(ctx_c, hlt_c))
      +esp_lim: {Word.sub(64n, rsp_c, XW.U64.from_nat(8n)) == Iv.SlotAddr(rbp_c, lim) : Word(64n)} =
        Equal.trans(Word(64n), Word.sub(64n, rsp_c, H.W64(0, 8)), Word.sub(64n, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), H.W64(0, 8)), Iv.SlotAddr(rbp_c, lim),
          Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, H.W64(0, 8)), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c),
          Op.slot_addr.sub8(rbp_c, Ob.Frame.slots(ctx_c), hhi_c81, hfs_lt))
      +hsp_below: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {XW.U64.le_u(Word.sub(64n, _, XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool};
         %Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {XW.U64.le_u(Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), Iv.SlotAddr(_, lim)) == True{} : Bool};
         %Equal.sym(Word(64n), Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), Iv.SlotAddr(rbp_c, lim), esp_lim) : {XW.U64.le_u(_, Iv.SlotAddr(rbp_c, lim)) == True{} : Bool};
         w64.le.refl(Iv.SlotAddr(rbp_c, lim)))
      +bs_all = Xe.pure.bs(o => Ob.Emit.call(u, k, ctx_c, d, o), Xe.pure.call(u, k, ctx_c, d))
      +bs_ent = Ca.CallSlow.enter_bs(u, k, base, ctx_c)
      +bs_res = Ca.CallSlow.resume_bs(base, ctx_c)
      +bs_tail = Xe.Code.bytes(rest, ctx_c, U32.inc(base), SimWorld.n(sw), tail_bs)
      +hc_app_sw: Mc.CodeSpan(K.app(Word(8n), bs_all, bs_tail), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)) =
        (%Xe.pure.bytes.of(o => Ob.Emit.call(u, k, ctx_c, d, o), Xe.pure.call(u, k, ctx_c, d), bs_tail) :
          Mc.CodeSpan(_, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)); hc_all)
      +ebs = Ca.call_slow.bs_eq(u, k, ctx_c, d, ez0)
      +hc_reassoc: Mc.CodeSpan(K.app(Word(8n), bs_ent, K.app(Word(8n), bs_res, bs_tail)), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)) =
        (%K.app.assoc(Word(8n), bs_ent, bs_res, bs_tail) : Mc.CodeSpan(_, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs));
         %ebs : Mc.CodeSpan(K.app(Word(8n), _, bs_tail), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)); hc_app_sw)
      +hc_ent_sw = Mc.code_span.l(bs_ent, K.app(Word(8n), bs_res, bs_tail), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs), hc_reassoc)
      +hc_ret_sw = Mc.code_span.r(bs_ent, K.app(Word(8n), bs_res, bs_tail), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs), hc_reassoc)
      +hc_ent_e = sim.code_span.to_env(sw, e, xb, ws, bs_ent, XE.Regs.rip(rs), senv, hc_ent_sw)
      +p_cs = Ca.step.call_slow_enter(e, rs, xb, bits, u, k, base, ctx_c, lim, reg_vs, over_vs, hpos, hbase_lt2g, er14_0, er15_0,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : St.Aligned8(_); hal_sp),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {U32.is_ge(St.Hi(_), 28674) == True{} : Bool}; hsp74),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hsp_le),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : St.Aligned8(_); hal_c),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi_c81),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle_c),
        sim_env.hbss(sw, e, xb, ws, senv), hu_lt, hnc_u, hnc8_u, hle_bss_u, egr0, hsp_below, eolen, hsp_ov_fit, hov_fit,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : Ca.SpillArgs(xb, _, Ob.Spill.slot(ctx_c, U32.add(base, 8)), over_vs); hsp_ov),
        erlen, hreg_fit, hsh_fit,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : Ca.ShiftArgs(rs, xb, _, ctx_c, base, 0, reg_vs); hsh_reg),
        sim_env.code_same_env(sw, e, xb, ws, senv), hc_ent_e)
      +ew_step2: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs0, 16n)) ==
                  Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), args), Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk_rest, locs}, wc}}, ws, List.replicate(Nat, q_cs, 16n)) : Wm.Wasm.Call} =
        (%Equal.sym(Vals(), args, List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k))), eargs) :
          {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs0, 16n)) ==
           Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), _), Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk_rest, locs}, wc}}, ws, List.replicate(Nat, q_cs, 16n)) : Wm.Wasm.Call};
         %Equal.sym(Vals(), stk_rest, List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(k)), estk_rest) :
           {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs0, 16n)) ==
            Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k)))),
              Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, _, locs}, wc}}, ws, List.replicate(Nat, q_cs, 16n)) : Wm.Wasm.Call}; ew_step)
      sim.step.call.slow_enter_ok(sw, f_rem, n_vm, n_cs0, q_cs, e, rs, xb, bits, ws, wf0, wc,
        u, k, base, rsp_c, rbp_c, m, peak0, rest, tail_bs, wl, p_after, ps_after, locs, mask, stk_rest, vs_rest, tw_c, tout_c, s, code_va, tw_cal,
        reg_vs, over_vs, args, hn_cs_q, ew_step2, etl0, eapp, hargs_len, erlen, eolen, erlen8, hreg_fit, hov_loc, hov_fit, hargs_t, hr_le8, ho_le_w,
        ht_cal, hfe, hcs_slot, hinv_s, hdepth_cal, edepth, hpin, hfs_c, hr8_c, hhi_c, hnc_c, hlt_c, hm_c, hpk_c, hb_top_c, hlm_c, hfl_c, hloc_t_c, hloc_len_c, hmn_le_c,
        hok_base, Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, stk_rest), U32.to_nat(base), ebase_len), hbase_le_pk, hbase_lt_max,
        hstk_rest, hst_rest, hd_le_c, hp_le_c, htyp_c, hseen_c, hdef_c, hca_c, hc_ret_sw, labels_c, outer, senv, p_cs)
    case False{} False{} ez0 egr0 PrepArgs{_, _, +reg_vs, +over_vs, _, _, _, _, _, _, +hbase_lt2g, _, _, _, erlen, eolen, _, hreg_fit, _, hov_fit, hsh_reg, hsh_fit, +hsp_ov, +hsp_ov_fit, hr_le8, ho_le_w}:
      +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +base = U32.sub(d, k)
      +hpos: {U32.is_lt(0, base) == True{} : Bool} = u32.pos_of_not_zero.go(U32.to_nat(base), base, {==}, ez0)
      +er4_0 = pin.r4(rs, rsp_c, rbp_c, hpin)
      +er5_0 = pin.r5(rs, rsp_c, rbp_c, hpin)
      +er14_0 = pin.r14(rs, rsp_c, rbp_c, hpin)
      +er15_0 = pin.r15(rs, rsp_c, rbp_c, hpin)
      +hal_c = fs.al(rbp_c, rsp_c, ctx_c, hfs_c)
      +hhi_c81 = fs.hi(rbp_c, rsp_c, ctx_c, hfs_c)
      +hle_c = fs.le(rbp_c, rsp_c, ctx_c, hfs_c)
      +ersp_c = fs.eq(rbp_c, rsp_c, ctx_c, hfs_c)
      +hfl_pair = sub_nat.sub10_floor(rbp_c, rsp_c, ctx_c, List.length(&2, Ex.Wasm.Frame, wc), 16n, hhi_c, hdepth_cal, ersp_c, {==})
      +hsp74 = K.p2.fst({U32.is_ge(St.Hi(rsp_c), 28674) == True{} : Bool}, {U32.is_ge(St.Hi(Word.sub(64n, rsp_c, XW.U64.from_nat(16n))), HiFloor(1n+List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool}, hfl_pair)
      +hsp_le: {XW.U64.le_u(rsp_c, XEl.Stack.rsp()) == True{} : Bool} =
        Iv.cmp.trans.le(64n, rsp_c, rbp_c, XEl.Stack.rsp(),
          (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c) : {XW.U64.le_u(_, rbp_c) == True{} : Bool}; Op.slot_addr.le_rbp(rbp_c, Ob.Frame.slots(ctx_c), hhi_c81)), hle_c)
      +hal_sp: St.Aligned8(rsp_c) = (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c) : St.Aligned8(_); Iv.slot_addr.aligned8(rbp_c, Ob.Frame.slots(ctx_c), hal_c))
      +lim = U32.inc(Ob.Frame.slots(ctx_c))
      +hfs_lt: {U32.is_lt(Ob.Frame.slots(ctx_c), 4294967295) == True{} : Bool} =
        K.p2.snd({U32.is_le(U32.add(m, Ob.Spills.of(peak0)), Ob.Frame.slots(ctx_c)) == True{} : Bool}, {U32.is_lt(Ob.Frame.slots(ctx_c), 4294967295) == True{} : Bool}, Op.frame_slots.bounds(ctx_c, hlt_c))
      +esp_lim: {Word.sub(64n, rsp_c, XW.U64.from_nat(8n)) == Iv.SlotAddr(rbp_c, lim) : Word(64n)} =
        Equal.trans(Word(64n), Word.sub(64n, rsp_c, H.W64(0, 8)), Word.sub(64n, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), H.W64(0, 8)), Iv.SlotAddr(rbp_c, lim),
          Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, H.W64(0, 8)), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c),
          Op.slot_addr.sub8(rbp_c, Ob.Frame.slots(ctx_c), hhi_c81, hfs_lt))
      +hsp_below: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {XW.U64.le_u(Word.sub(64n, _, XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool};
         %Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {XW.U64.le_u(Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), Iv.SlotAddr(_, lim)) == True{} : Bool};
         %Equal.sym(Word(64n), Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), Iv.SlotAddr(rbp_c, lim), esp_lim) : {XW.U64.le_u(_, Iv.SlotAddr(rbp_c, lim)) == True{} : Bool};
         w64.le.refl(Iv.SlotAddr(rbp_c, lim)))
      +bs_ent = Ca.CallSlow.enter_bs(u, k, base, ctx_c)
      +bs_res = Ca.CallSlow.resume_bs(base, ctx_c)
      +bs_tail = Xe.Code.bytes(rest, ctx_c, U32.inc(base), SimWorld.n(sw), tail_bs)
      +hc_call_sw = Xs.code_span.pure.fst(o => Ob.Emit.call(u, k, ctx_c, d, o), Xe.pure.call(u, k, ctx_c, d), bs_tail, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs), hc_all)
      +hc_split: Mc.CodeSpan(K.app(Word(8n), bs_ent, bs_res), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)) =
        (%Ca.call_slow.bs_eq(u, k, ctx_c, d, ez0) : Mc.CodeSpan(_, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)); hc_call_sw)
      +hc_ent_e = sim.code_span.to_env(sw, e, xb, ws, bs_ent, XE.Regs.rip(rs), senv,
        Mc.code_span.l(bs_ent, bs_res, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs), hc_split))
      +p_oos = Ca.step.call_slow_oos(e, rs, xb, bits, u, k, base, ctx_c, lim, reg_vs, over_vs, hpos, hbase_lt2g, er14_0, er15_0,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : St.Aligned8(_); hal_sp),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {U32.is_ge(St.Hi(_), 28674) == True{} : Bool}; hsp74),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hsp_le),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : St.Aligned8(_); hal_c),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi_c81),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle_c),
        sim_env.hbss(sw, e, xb, ws, senv), hu_lt, hnc_u, hnc8_u, hle_bss_u, egr0, hsp_below, eolen, hsp_ov_fit, hov_fit,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : Ca.SpillArgs(xb, _, Ob.Spill.slot(ctx_c, U32.add(base, 8)), over_vs); hsp_ov),
        erlen, hreg_fit, hsh_fit,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : Ca.ShiftArgs(rs, xb, _, ctx_c, base, 0, reg_vs); hsh_reg),
        sim_env.code_same_env(sw, e, xb, ws, senv), hc_ent_e)
      +hd16: {Nat.is_le(1n+Mc.Env.depth(e), 16n) == True{} : Bool} = (%Equal.sym(Nat, Mc.Env.depth(e), 1n+List.length(&2, Ex.Wasm.Frame, wc), edepth) : {Nat.is_le(1n+_, 16n) == True{} : Bool}; hdepth_cal)
      +hholds_f = calls_holds.false_of_deny(SimWorld.e0_calls(sw), Ca.Env.calls(e), 1n+Mc.Env.depth(e), hd16, egr0, sim_env.hcalls(sw, e, xb, ws, senv))
      +bnd = Nat.add(21n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))
      +hbnd_le: {Nat.is_le(1n+bnd, K_step(SimWorld.w(sw))) == True{} : Bool} =
        call_stop_steps.le_k_step(bnd, 21n, List.length(&2, Sx.Wasm.Value, reg_vs), List.length(&2, Sx.Wasm.Value, over_vs), SimWorld.w(sw), {==}, hr_le8, ho_le_w, K.le.refl(bnd))
      sim.step.call.oos_unpack(sw, f_rem, n_vm, n_cs0, e, rs, xb, bits, ws, wf0, wc, bnd, hbnd_le, hholds_f, p_oos)

# VM call grant check + SlotLookup unpack + PrepArgs
def sim.step.call.granted(vm_ok: Bool,
  +sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +q_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +u: U32, +k: U32, +d: U32, +p: U32, +ps: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(), +wl: List<&2, Ex.Wasm.Label>,
  +stk: Vals(), +locs: Vals(), +mask: Wd.InitMask, +vs: List<&2, Bool>, +vs_rest: List<&2, Bool>,
  +tw_c: Bool, +tout_c: T.Out, +tw_cal: Bool, +t_u: U32,
  +evm_ok: {Nat.is_le(2n+List.length(&2, Ex.Wasm.Frame, wc), 16n) == vm_ok : Bool},
  +hn_cs_q: {Nat.is_le(f_rem, q_cs) == True{} : Bool},
  +ewf: {wf0 == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.call{u, k}, rest}, SimWorld.n(sw)), Nil{}), wl, 1n, stk, locs} : Ex.Wasm.Frame},
  +et_u: {List.get(&2, U32, F.Fns.types(Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw))), U32.to_nat(u)) == Some{t_u} : Maybe<&2, U32>},
  +ht_u: {V.Cn.type(SimWorld.cn(sw), t_u) == Some{It.Ty{U32.to_nat(k), tw_cal}} : Maybe<&2, It.Ty>},
  +hpops: {V.Pops(U32.to_nat(k), tw_cal, vs) == Some{vs_rest} : Maybe<&2, List<&2, Bool>>},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hnc_c: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm_c: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_c: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hlm_c: Wd.LocalsMatch(xb, rbp_c, locs, mask, 0),
  +hfl_c: Op.LocalsFit(0, locs, m),
  +hloc_t_c: Xs.AllTyped(locs, tw_c),
  +hloc_len_c: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le_c: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.call{u, k}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp_r: {T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw_c, Con{tw_cal, vs_rest}) == Some{tout_c} : Maybe<&2, T.Out>},
  +hseen_r: {T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef_r: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca_r: {Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc_all: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.call{u, k}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  labels_c: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw_c, wl, tail_bs, tout_c, mask>,
  outer: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  +senv: SimEnv<sw, e, xb, ws>,
  sl: SlotLookup<sw, e, xb, u>) ->
  SimStep<sw, f_rem, n_vm, 1n+q_cs, e, rs, xb, bits, ws, wf0, wc>:
  match vm_ok evm_ok sl:
    case False{} evf SlotLookup{+s, _, _, +efn, +et_fn, _, _, _, _, _, _, _, _, _, _}:
      +et_eq: {t_u == Wd.Body.t(Sl.Slot.body(s)) : U32} =
        K.some.inj(U32, t_u, Wd.Body.t(Sl.Slot.body(s)), Equal.trans(Maybe<&2, U32>, Some{t_u}, List.get(&2, U32, F.Fns.types(Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw))), U32.to_nat(u)), Some{Wd.Body.t(Sl.Slot.body(s))},
          Equal.sym(Maybe<&2, U32>, List.get(&2, U32, F.Fns.types(Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw))), U32.to_nat(u)), Some{t_u}, et_u), et_fn))
      +ht_cal: {V.Cn.type(SimWorld.cn(sw), Wd.Body.t(Sl.Slot.body(s))) == Some{It.Ty{U32.to_nat(k), tw_cal}} : Maybe<&2, It.Ty>} =
        (%et_eq : {V.Cn.type(SimWorld.cn(sw), _) == Some{It.Ty{U32.to_nat(k), tw_cal}} : Maybe<&2, It.Ty>}; ht_u)
      +einv = invoke.step_eq(sw, u, s, False{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, stk, locs, ws, k, tw_cal, efn, ht_cal)
      +ew: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, 1n+q_cs, 16n)) ==
            Wm.Wasm.Call.out_of_stack{ws, List.replicate(Nat, q_cs, 16n)} : Wm.Wasm.Call} =
        (%Equal.sym(Ex.Wasm.Frame, wf0, Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.call{u, k}, rest}, SimWorld.n(sw)), Nil{}), wl, 1n, stk, locs}, ewf) :
          {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{_, wc}, ws, List.replicate(Nat, 1n+q_cs, 16n)) == Wm.Wasm.Call.out_of_stack{ws, List.replicate(Nat, q_cs, 16n)} : Wm.Wasm.Call};
         %Equal.sym(Ex.Wasm.Step, Ex.Wasm.step.invoke(SimWorld.fx(sw), Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), u), False{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk, locs, ws),
           Ex.Wasm.Step.call{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k)))),
             Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(k)), locs}, ws}, einv) :
          {Wm.Wasm.call.stepped(_, wc, List.replicate(Nat, 1n+q_cs, 16n), 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st, c)) == Wm.Wasm.Call.out_of_stack{ws, List.replicate(Nat, q_cs, 16n)} : Wm.Wasm.Call};
         %Equal.sym(List<&2, Nat>, List.drop(&2, Nat, List.replicate(Nat, q_cs, 16n), 0n), List.replicate(Nat, q_cs, 16n), list.drop0(Nat, List.replicate(Nat, q_cs, 16n))) :
          {Wm.Wasm.call.pushed(Nat.is_le(2n+List.length(&2, Ex.Wasm.Frame, wc), 16n),
            Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k)))), Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(k)), locs}, wc}},
            ws, _, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st, c)) == Wm.Wasm.Call.out_of_stack{ws, List.replicate(Nat, q_cs, 16n)} : Wm.Wasm.Call};
         %Equal.sym(Bool, Nat.is_le(2n+List.length(&2, Ex.Wasm.Frame, wc), 16n), False{}, evf) :
          {Wm.Wasm.call.pushed(_, Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k)))), Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(k)), locs}, wc}},
            ws, List.replicate(Nat, q_cs, 16n), fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st, c)) == Wm.Wasm.Call.out_of_stack{ws, List.replicate(Nat, q_cs, 16n)} : Wm.Wasm.Call}; {==})
      SimStep.stop{SimOut.vm_oos{ws, List.replicate(Nat, q_cs, 16n), ew}}
    case True{} evt SlotLookup{+s, +code_va, _, +efn, +et_fn, hfe, _, hcs_slot, hinv_s, hu_lt, hnc_u, hnc8_u, _, hle_bss_u, _}:
      +et_eq: {t_u == Wd.Body.t(Sl.Slot.body(s)) : U32} =
        K.some.inj(U32, t_u, Wd.Body.t(Sl.Slot.body(s)), Equal.trans(Maybe<&2, U32>, Some{t_u}, List.get(&2, U32, F.Fns.types(Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw))), U32.to_nat(u)), Some{Wd.Body.t(Sl.Slot.body(s))},
          Equal.sym(Maybe<&2, U32>, List.get(&2, U32, F.Fns.types(Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw))), U32.to_nat(u)), Some{t_u}, et_u), et_fn))
      +ht_cal: {V.Cn.type(SimWorld.cn(sw), Wd.Body.t(Sl.Slot.body(s))) == Some{It.Ty{U32.to_nat(k), tw_cal}} : Maybe<&2, It.Ty>} =
        (%et_eq : {V.Cn.type(SimWorld.cn(sw), _) == Some{It.Ty{U32.to_nat(k), tw_cal}} : Maybe<&2, It.Ty>}; ht_u)
      +hw = sim_env.hw(sw, e, xb, ws, senv)
      +ht_get: {List.get(&2, It.Ty, Mp.Types(SimWorld.w(sw)), U32.to_nat(t_u)) == Some{It.Ty{U32.to_nat(k), tw_cal}} : Maybe<&2, It.Ty>} =
        Equal.trans(Maybe<&2, It.Ty>, List.get(&2, It.Ty, Mp.Types(SimWorld.w(sw)), U32.to_nat(t_u)), Vd.Wasm.at(It.Ty, Mp.Types(SimWorld.w(sw)), t_u), Some{It.Ty{U32.to_nat(k), tw_cal}},
          Equal.sym(Maybe<&2, It.Ty>, Vd.Wasm.at(It.Ty, Mp.Types(SimWorld.w(sw)), t_u), List.get(&2, It.Ty, Mp.Types(SimWorld.w(sw)), U32.to_nat(t_u)), vat.get(It.Ty, Mp.Types(SimWorld.w(sw)), t_u)), ht_u)
      +hmp = mp_types.get(SimWorld.w(sw), t_u, U32.to_nat(k), tw_cal, hw, ht_get)
      +hk_le_w: {Nat.is_le(U32.to_nat(k), 2n+SimWorld.w(sw)) == True{} : Bool} =
        K.p2.fst({Nat.is_le(U32.to_nat(k), 2n+SimWorld.w(sw)) == True{} : Bool}, {U32.is_lt(Ob.Body.arity(t_u), 4294967295) == True{} : Bool},
          K.p2.snd({U32.to_nat(k) == U32.to_nat(Ob.Body.arity(t_u)) : Nat},
            K.P2({Nat.is_le(U32.to_nat(k), 2n+SimWorld.w(sw)) == True{} : Bool}, {U32.is_lt(Ob.Body.arity(t_u), 4294967295) == True{} : Bool}),
            K.p2.snd({Nat.is_lt(U32.to_nat(t_u), 2n+SimWorld.w(sw)) == True{} : Bool},
              K.P2({U32.to_nat(k) == U32.to_nat(Ob.Body.arity(t_u)) : Nat},
              K.P2({Nat.is_le(U32.to_nat(k), 2n+SimWorld.w(sw)) == True{} : Bool}, {U32.is_lt(Ob.Body.arity(t_u), 4294967295) == True{} : Bool})), hmp)))
      +base = U32.sub(d, k)
      +p_after = U32.max(U32.inc(base), p)
      +ps_after = Ob.Ps.inc(ps)
      +hp_mono: {U32.is_le(p, peak0) == True{} : Bool} =
        Op.u32.le.trans(p, p_after, peak0, Wd.u32.max.ge_r(U32.inc(base), p),
          Op.u32.le.trans(p_after, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{U32.inc(base), p_after, ps_after})), peak0,
            Wd.depth.peak.mono(rest, Ob.Depth{U32.inc(base), p_after, ps_after}), hp_le))
      +hd_le_pk: {U32.is_le(d, peak0) == True{} : Bool} = Op.u32.le.trans(d, p, peak0, hd_le, hp_mono)
      +hd_le_c: {U32.is_le(U32.inc(base), p_after) == True{} : Bool} = Wd.u32.max.ge_l(U32.inc(base), p)
      +einv = invoke.step_eq(sw, u, s, False{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, stk, locs, ws, k, tw_cal, efn, ht_cal)
      +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, 1n+q_cs, 16n)) ==
                 Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw),
                   Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k)))),
                       Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(k)), locs}, wc}},
                   ws, List.replicate(Nat, q_cs, 16n)) : Wm.Wasm.Call} =
        (%Equal.sym(Ex.Wasm.Frame, wf0, Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.call{u, k}, rest}, SimWorld.n(sw)), Nil{}), wl, 1n, stk, locs}, ewf) :
          {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{_, wc}, ws, List.replicate(Nat, 1n+q_cs, 16n)) ==
           Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k)))),
             Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(k)), locs}, wc}}, ws, List.replicate(Nat, q_cs, 16n)) : Wm.Wasm.Call};
         %Equal.sym(Ex.Wasm.Step, Ex.Wasm.step.invoke(SimWorld.fx(sw), Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), u), False{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk, locs, ws),
           Ex.Wasm.Step.call{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k)))),
             Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(k)), locs}, ws}, einv) :
          {Wm.Wasm.call.stepped(_, wc, List.replicate(Nat, 1n+q_cs, 16n), 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st, c)) ==
           Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k)))),
             Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(k)), locs}, wc}}, ws, List.replicate(Nat, q_cs, 16n)) : Wm.Wasm.Call};
         %Equal.sym(List<&2, Nat>, List.drop(&2, Nat, List.replicate(Nat, q_cs, 16n), 0n), List.replicate(Nat, q_cs, 16n), list.drop0(Nat, List.replicate(Nat, q_cs, 16n))) :
          {Wm.Wasm.call.pushed(Nat.is_le(2n+List.length(&2, Ex.Wasm.Frame, wc), 16n),
            Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k)))), Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(k)), locs}, wc}},
            ws, _, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st, c)) ==
           Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k)))),
             Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(k)), locs}, wc}}, ws, List.replicate(Nat, q_cs, 16n)) : Wm.Wasm.Call};
         %Equal.sym(Bool, Nat.is_le(2n+List.length(&2, Ex.Wasm.Frame, wc), 16n), True{}, evt) :
          {Wm.Wasm.call.pushed(_, Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k)))), Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(k)), locs}, wc}},
            ws, List.replicate(Nat, q_cs, 16n), fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st, c)) ==
           Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k)))),
             Con{Ex.Wasm.Frame{C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, List.drop(&2, Sx.Wasm.Value, stk, U32.to_nat(k)), locs}, wc}}, ws, List.replicate(Nat, q_cs, 16n)) : Wm.Wasm.Call}; {==})
      +etl0: {TotalLabels(wf0, wc) == Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)) : Nat} =
        Equal.cong(Ex.Wasm.Frame, Nat, z => TotalLabels(z, wc), wf0, Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.call{u, k}, rest}, SimWorld.n(sw)), Nil{}), wl, 1n, stk, locs}, ewf)
      +pa = prep_args(rs, xb, rbp_c, m, peak0, d, k, tw_cal, stk, vs, vs_rest, SimWorld.w(sw), hpops, hnc_c, hlt_c, hpk_c, hd_len, hd_le_pk, hk_le_w, hw, hstk, hst)
      sim.step.call.dispatch(U32.is_zero(base), XE.Calls.grant(Ca.Env.calls(e), 1n+Mc.Env.depth(e)),
        sw, f_rem, n_vm, 1n+q_cs, q_cs, e, rs, xb, bits, ws, wf0, wc,
        u, k, d, rsp_c, rbp_c, m, peak0, rest, tail_bs, wl, p_after, ps_after, locs, mask, tw_c, tout_c, s, code_va, tw_cal,
        stk, vs_rest, {==}, {==}, hn_cs_q, ew_step, etl0, ht_cal, hfe, hcs_slot, hinv_s, hu_lt, hnc_u, hnc8_u, hle_bss_u,
        evt, edepth, hpin, hfs_c, hr8_c, hhi_c, hnc_c, hlt_c, hm_c, hpk_c, hb_top_c, hlm_c, hfl_c, hloc_t_c, hloc_len_c, hmn_le_c,
        hd_le_pk, hd_le_c, hp_le, htyp_r, hseen_r, hdef_r, hca_r, hc_all, labels_c, outer, senv, pa)

# Unpack cn_sig + call_typed for sim.step.call
def sim.step.call.sig(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +q_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +u: U32, +k: U32, +d: U32, +p: U32, +ps: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(), +wl: List<&2, Ex.Wasm.Label>,
  +stk: Vals(), +locs: Vals(), +mask: Wd.InitMask, +vs: List<&2, Bool>, +vs_rest: List<&2, Bool>,
  +tw_c: Bool, +tout_c: T.Out, +tw_cal: Bool,
  +hn_cs_q: {Nat.is_le(f_rem, q_cs) == True{} : Bool},
  +ewf: {wf0 == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.call{u, k}, rest}, SimWorld.n(sw)), Nil{}), wl, 1n, stk, locs} : Ex.Wasm.Frame},
  +hpops: {V.Pops(U32.to_nat(k), tw_cal, vs) == Some{vs_rest} : Maybe<&2, List<&2, Bool>>},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hnc_c: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm_c: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_c: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hlm_c: Wd.LocalsMatch(xb, rbp_c, locs, mask, 0),
  +hfl_c: Op.LocalsFit(0, locs, m),
  +hloc_t_c: Xs.AllTyped(locs, tw_c),
  +hloc_len_c: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le_c: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.call{u, k}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp_r: {T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw_c, Con{tw_cal, vs_rest}) == Some{tout_c} : Maybe<&2, T.Out>},
  +hseen_r: {T.As.seen(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef_r: {Wd.DefInit(rest, mask) == True{} : Bool},
  +hca_r: {Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc_all: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.call{u, k}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  labels_c: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw_c, wl, tail_bs, tout_c, mask>,
  outer: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  +senv: SimEnv<sw, e, xb, ws>,
  psig: Sigma<&2, &2, U32, t =>
    K.P2({U32.is_lt(u, SimWorld.nf(sw)) == True{} : Bool},
    K.P2({List.get(&2, U32, F.Fns.types(Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw))), U32.to_nat(u)) == Some{t} : Maybe<&2, U32>},
         {V.Cn.type(SimWorld.cn(sw), t) == Some{It.Ty{U32.to_nat(k), tw_cal}} : Maybe<&2, It.Ty>}))>) ->
  SimStep<sw, f_rem, n_vm, 1n+q_cs, e, rs, xb, bits, ws, wf0, wc>:
  (+t_u, (+hlt_nf, (+et_u, ht_u))) = psig
  +sl = sim_env.slot_lookup(sw, e, xb, ws, u, hlt_nf, senv)
  sim.step.call.granted(Nat.is_le(2n+List.length(&2, Ex.Wasm.Frame, wc), 16n),
    sw, f_rem, n_vm, q_cs, e, rs, xb, bits, ws, wf0, wc,
    u, k, d, p, ps, rsp_c, rbp_c, m, peak0, rest, tail_bs, wl, stk, locs, mask, vs, vs_rest, tw_c, tout_c, tw_cal, t_u,
    {==}, hn_cs_q, ewf, et_u, ht_u, hpops, edepth, hpin, hfs_c, hr8_c, hhi_c, hnc_c, hlt_c, hm_c, hpk_c, hb_top_c,
    hlm_c, hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, hstk, hst, hd_len, hd_le, hp_le, htyp_r, hseen_r, hdef_r, hca_r, hc_all, labels_c, outer, senv, sl)

def sim.step.call.unpacked(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +q_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +u: U32, +k: U32, +d: U32, +p: U32, +ps: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(), +wl: List<&2, Ex.Wasm.Label>,
  +stk: Vals(), +locs: Vals(), +mask: Wd.InitMask, +vs: List<&2, Bool>, +tw_c: Bool, +tout_c: T.Out,
  +hn_cs_q: {Nat.is_le(f_rem, q_cs) == True{} : Bool},
  +ewf: {wf0 == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.call{u, k}, rest}, SimWorld.n(sw)), Nil{}), wl, 1n, stk, locs} : Ex.Wasm.Frame},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hnc_c: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm_c: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_c: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hlm_c: Wd.LocalsMatch(xb, rbp_c, locs, mask, 0),
  +hfl_c: Op.LocalsFit(0, locs, m),
  +hloc_t_c: Xs.AllTyped(locs, tw_c),
  +hloc_len_c: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le_c: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.call{u, k}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +hseen: {T.As.seen(Lo.Low.code(Con{Em.Instr.call{u, k}, rest}, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(Con{Em.Instr.call{u, k}, rest}, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(Con{Em.Instr.call{u, k}, rest}, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc_all: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.call{u, k}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  labels_c: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw_c, wl, tail_bs, tout_c, mask>,
  outer: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  +senv: SimEnv<sw, e, xb, ws>,
  pct: Sigma<&2, &2, Nat, p_nat => Sigma<&2, &2, Bool, v => Sigma<&2, &2, List<&2, Bool>, vs_r =>
    K.P2({V.Cn.sig(SimWorld.cn(sw), u) == Some{It.Ty{p_nat, v}} : Maybe<&2, It.Ty>},
    K.P2({V.Pops(p_nat, v, vs) == Some{vs_r} : Maybe<&2, List<&2, Bool>>},
         {T.As.typed(Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw_c, Con{v, vs_r}) == Some{tout_c} : Maybe<&2, T.Out>}))>>>) ->
  SimStep<sw, f_rem, n_vm, 1n+q_cs, e, rs, xb, bits, ws, wf0, wc>:
  (+p_nat, (+tw_cal, (+vs_rest, (+esig, (+hpops0, htyp_r))))) = pct
  +har: {Wd.Ty.arity_eq(V.Cn.sig(SimWorld.cn(sw), u), k) == True{} : Bool} =
    K.and.l(Wd.Ty.arity_eq(V.Cn.sig(SimWorld.cn(sw), u), k), Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)), hca)
  +hca_r: {Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool} =
    K.and.r(Wd.Ty.arity_eq(V.Cn.sig(SimWorld.cn(sw), u), k), Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)), hca)
  +epk: {p_nat == U32.to_nat(k) : Nat} = ty_arity_eq.eq(V.Cn.sig(SimWorld.cn(sw), u), p_nat, tw_cal, k, esig, har)
  +esig_k: {V.Cn.sig(SimWorld.cn(sw), u) == Some{It.Ty{U32.to_nat(k), tw_cal}} : Maybe<&2, It.Ty>} =
    (%epk : {V.Cn.sig(SimWorld.cn(sw), u) == Some{It.Ty{_, tw_cal}} : Maybe<&2, It.Ty>}; esig)
  +hpops: {V.Pops(U32.to_nat(k), tw_cal, vs) == Some{vs_rest} : Maybe<&2, List<&2, Bool>>} =
    (%epk : {V.Pops(_, tw_cal, vs) == Some{vs_rest} : Maybe<&2, List<&2, Bool>>}; hpops0)
  +psig = cn_sig.unpack(sw, u, U32.to_nat(k), tw_cal, sim_env.hnf27(sw, e, xb, ws, senv), esig_k)
  sim.step.call.sig(sw, f_rem, n_vm, q_cs, e, rs, xb, bits, ws, wf0, wc,
    u, k, d, p, ps, rsp_c, rbp_c, m, peak0, rest, tail_bs, wl, stk, locs, mask, vs, vs_rest, tw_c, tout_c, tw_cal,
    hn_cs_q, ewf, hpops, edepth, hpin, hfs_c, hr8_c, hhi_c, hnc_c, hlt_c, hm_c, hpk_c, hb_top_c,
    hlm_c, hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, hstk, hst, hd_len, hd_le, hp_le, htyp_r, hseen, hdef, hca_r, hc_all, labels_c, outer, senv, psig)

def sim.step.call(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +u: U32, +k: U32, +d: U32, +p: U32, +ps: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(), +wl: List<&2, Ex.Wasm.Label>,
  +stk: Vals(), +locs: Vals(), +mask: Wd.InitMask, +vs: List<&2, Bool>, +tw_c: Bool, +tout_c: T.Out,
  hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  +ewf: {wf0 == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.call{u, k}, rest}, SimWorld.n(sw)), Nil{}), wl, 1n, stk, locs} : Ex.Wasm.Frame},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hnc_c: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm_c: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_c: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hlm_c: Wd.LocalsMatch(xb, rbp_c, locs, mask, 0),
  +hfl_c: Op.LocalsFit(0, locs, m),
  +hloc_t_c: Xs.AllTyped(locs, tw_c),
  +hloc_len_c: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le_c: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.call{u, k}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(Con{Em.Instr.call{u, k}, rest}, SimWorld.n(sw)), SimWorld.cn(sw), tw_c, vs) == Some{tout_c} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(Con{Em.Instr.call{u, k}, rest}, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(Con{Em.Instr.call{u, k}, rest}, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(Con{Em.Instr.call{u, k}, rest}, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc_all: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.call{u, k}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  labels_c: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw_c, wl, tail_bs, tout_c, mask>,
  outer: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  senv: SimEnv<sw, e, xb, ws>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  match n_cs hn_cs:
    case 0n h0: K.ff(SimStep<sw, f_rem, n_vm, 0n, e, rs, xb, bits, ws, wf0, wc>, h0)
    case 1n+q hq:
      +pct = call_typed.unpack.go(V.Cn.sig(SimWorld.cn(sw), u), vs, Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw_c, tout_c, htyp)
      sim.step.call.unpacked(sw, f_rem, n_vm, q, e, rs, xb, bits, ws, wf0, wc,
        u, k, d, p, ps, rsp_c, rbp_c, m, peak0, rest, tail_bs, wl, stk, locs, mask, vs, tw_c, tout_c,
        hq, ewf, edepth, hpin, hfs_c, hr8_c, hhi_c, hnc_c, hlt_c, hm_c, hpk_c, hb_top_c,
        hlm_c, hfl_c, hloc_t_c, hloc_len_c, hmn_le_c, hstk, hst, hd_len, hd_le, hp_le, hseen, hdef, hca, hc_all, labels_c, outer, senv, pct)



# --- 3.4C: Tail calls (sim.step.jump and sim.step.goto) ---

def callers.rbp_le_top(+sw: SimWorld, +xb: XM.Bytes, +wc: List<&2, Ex.Wasm.Frame>, +rbp_cur: Word(64n), +tw_cur: Bool,
  +hhi: {U32.is_ge(St.Hi(rbp_cur), 28681) == True{} : Bool},
  +hle: {XW.U64.le_u(rbp_cur, XEl.Stack.rsp()) == True{} : Bool},
  +hr8: Iv.StackRange(Word.add(64n, rbp_cur, XW.U64.from_nat(8n))),
  cs: SimCallers<sw, xb, wc, rbp_cur, tw_cur>) ->
  {XW.U64.le_u(rbp_cur, SimWorld.bound_top(sw)) == True{} : Bool}:
  match cs:
    case SimCallers.top{_, _, _, _, _, hrbp_top}: hrbp_top
    case SimCallers.fast{_, _, _, _, _, +m, +pk, _, _, _, _, +rbpc, +rspc, _, _,
        _, _, _, +ersp, _, _, hb_top_c, +hfs_c, _, _, _, +hlt_c, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      +r8 = Word.add(64n, rbp_cur, XW.U64.from_nat(8n))
      +sp1 = Word.sub(64n, rspc, XW.U64.from_nat(8n))
      +er8: {r8 == sp1 : Word(64n)} = w64.sub8_of_add8(r8, rspc, ersp)
      +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(pk)}
      +hr_lt_r8: {XW.U64.le_u(rbp_cur, sp1) == True{} : Bool} =
        (%er8 : {XW.U64.le_u(rbp_cur, _) == True{} : Bool}; w64.lt_to_le(rbp_cur, r8, rbp.lt_rbp8(rbp_cur, hr8, hhi, hle)))
      +hsp1_s1: {XW.U64.le_u(sp1, Iv.SlotAddr(rbpc, 1)) == True{} : Bool} =
        sp1.le_slot1(rbpc, rspc, ctx_c, fs.hi(rbpc, rspc, ctx_c, hfs_c), fs.eq(rbpc, rspc, ctx_c, hfs_c), hlt_c)
      Iv.cmp.trans.le(64n, rbp_cur, Iv.SlotAddr(rbpc, 1), SimWorld.bound_top(sw),
        Iv.cmp.trans.le(64n, rbp_cur, sp1, Iv.SlotAddr(rbpc, 1), hr_lt_r8, hsp1_s1), hb_top_c)
    case SimCallers.slow{_, _, _, _, _, +m, +pk, +base, _, _, _, _, +rbpc, +rspc, _, _, _, _, _,
        _, _, _, +ersp, _, _, _, hb_top_c, +hfs_c, _, _, +hsp_hi, _, _, +hlt_c, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      +r8 = Word.add(64n, rbp_cur, XW.U64.from_nat(8n))
      +d_pad = SavePadDist(base)
      +rsp_call = Word.sub(64n, rspc, XW.U64.from_nat(Nat.add(d_pad, 8n)))
      +sp1 = Word.sub(64n, rspc, XW.U64.from_nat(8n))
      +er8: {r8 == rsp_call : Word(64n)} =
        Equal.trans(Word(64n), r8, Word.sub(64n, Word.sub(64n, rspc, XW.U64.from_nat(d_pad)), XW.U64.from_nat(8n)), rsp_call,
          w64.sub8_of_add8(r8, Word.sub(64n, rspc, XW.U64.from_nat(d_pad)), ersp),
          Ct.word.sub.sub_nat(rspc, d_pad, 8n))
      +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(pk)}
      +hr_le_rc: {XW.U64.le_u(rbp_cur, rsp_call) == True{} : Bool} =
        (%er8 : {XW.U64.le_u(rbp_cur, _) == True{} : Bool}; w64.lt_to_le(rbp_cur, r8, rbp.lt_rbp8(rbp_cur, hr8, hhi, hle)))
      +hrc_sp1: {XW.U64.le_u(rsp_call, sp1) == True{} : Bool} =
        Ca.w64.sub_lt_le(rspc, d_pad, hsp_hi, save_pad_dist.le64(base))
      +hsp1_s1: {XW.U64.le_u(sp1, Iv.SlotAddr(rbpc, 1)) == True{} : Bool} =
        sp1.le_slot1(rbpc, rspc, ctx_c, fs.hi(rbpc, rspc, ctx_c, hfs_c), fs.eq(rbpc, rspc, ctx_c, hfs_c), hlt_c)
      Iv.cmp.trans.le(64n, rbp_cur, Iv.SlotAddr(rbpc, 1), SimWorld.bound_top(sw),
        Iv.cmp.trans.le(64n, rbp_cur, sp1, Iv.SlotAddr(rbpc, 1),
          Iv.cmp.trans.le(64n, rbp_cur, rsp_call, sp1, hr_le_rc, hrc_sp1), hsp1_s1), hb_top_c)

def fn_entry.tag(+xb: XM.Bytes, +u: U32, +va: Word(64n), +t: U32, h: Iv.FnEntry(xb, u, va, t)) ->
  {St.Bytes.load64(xb, H.W64(256, U32.add(U32.add(1048576, U32.shln(u, 4n)), 8))) == H.W64(0, t) : Word(64n)}:
  (_, r) = h
  %Equal.sym(U32, U32.add(U32.add(1048576, U32.shln(u, 4n)), 8), U32.add(1048576, U32.add(U32.shln(u, 4n), 8)), u32.add.assoc(1048576, U32.shln(u, 4n), 8)) :
    {St.Bytes.load64(xb, H.W64(256, _)) == H.W64(0, t) : Word(64n)}
  r

def sim_env.nf_mem(+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store,
  senv: SimEnv<sw, e, xb, ws>) -> {St.Bytes.load64(xb, H.W64(256, 80)) == H.W64(0, SimWorld.nf(sw)) : Word(64n)}:
  match senv:
    case SimEnv{_, _, _, _, _, _, _, hsr, _, _, _, _}:
      (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (hgl, _))))))))))))))))) = hsr
      (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (hnf, _))))))))))) = hgl
      hnf

def sim_env.tab_at0(+sw: SimWorld, +e: Mc.Env, +xb: XM.Bytes, +ws: Ex.Wasm.Store,
  senv: SimEnv<sw, e, xb, ws>) ->
  {Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(ws), 0) == Some{Tb.Table(List.length(&2, Sl.Slot, SimWorld.ss(sw)))} : Maybe<&2, Ex.Wasm.Tab>}:
  match senv:
    case SimEnv{_, _, _, _, _, _, _, hsr, _, _, _, _}:
      (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (etabs, _)))))))))))))) = hsr
      %Equal.sym(List<&2, Ex.Wasm.Tab>, Ex.Wasm.Store.tables(ws), [SimWorld.tab(sw)], etabs) :
        {Ex.Wasm.at(Ex.Wasm.Tab, _, 0) == Some{Tb.Table(List.length(&2, Sl.Slot, SimWorld.ss(sw)))} : Maybe<&2, Ex.Wasm.Tab>}
      %Equal.sym(Ex.Wasm.Tab, SimWorld.tab(sw), Tb.Table(List.length(&2, Sl.Slot, SimWorld.ss(sw))), SimWorld.etab(sw)) :
        {Some{_} == Some{Tb.Table(List.length(&2, Sl.Slot, SimWorld.ss(sw)))} : Maybe<&2, Ex.Wasm.Tab>}
      {==}

def val64.i32_eq(u: U32) -> {St.Val64(Sx.Wasm.Value.i32{u}) == H.W64(0, u) : Word(64n)}:
  match u:
    case U32{+w}: W.pad.cat(32n, 32n, w)

def bool.same_eq(a: Bool, b: Bool, h: {V.same(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b h:
    case False{} False{} _: {==}
    case False{} True{} h0: K.ff({False{} == True{} : Bool}, h0)
    case True{} False{} h0: K.ff({True{} == False{} : Bool}, h0)
    case True{} True{} _: {==}

def tail_after.unpack(mp: Maybe<&2, List<&2, Bool>>, +tout: T.Out,
  h: {T.Tail.after(mp) == Some{tout} : Maybe<&2, T.Out>}) ->
  Sigma<&2, &2, List<&2, Bool>, vr => {mp == Some{vr} : Maybe<&2, List<&2, Bool>>}>:
  match mp h:
    case None{} h0: K.none.some(T.Out, Sigma<&2, &2, List<&2, Bool>, vr => {None{} == Some{vr} : Maybe<&2, List<&2, Bool>>}>, tout, h0)
    case Some{+vr} _: (vr, {==})

def tail_typed.unpack.when.fin(+p: Nat, +v: Bool, +w: Bool, +vs: List<&2, Bool>,
  +evw: {v == w : Bool},
  q: Sigma<&2, &2, List<&2, Bool>, vr => {V.Pops(p, v, vs) == Some{vr} : Maybe<&2, List<&2, Bool>>}>) ->
  Sigma<&2, &2, List<&2, Bool>, vr => K.P2({v == w : Bool}, {V.Pops(p, w, vs) == Some{vr} : Maybe<&2, List<&2, Bool>>})>:
  (+vr, hp) = q
  (vr, (evw, (%evw : {V.Pops(p, _, vs) == Some{vr} : Maybe<&2, List<&2, Bool>>}; hp)))

def tail_typed.unpack.when(b: Bool, +p: Nat, +v: Bool, +w: Bool, +vs: List<&2, Bool>, +tout: T.Out,
  eb: {V.same(v, w) == b : Bool},
  h: {T.when(b, T.Tail.after(V.Pops(p, v, vs))) == Some{tout} : Maybe<&2, T.Out>}) ->
  Sigma<&2, &2, List<&2, Bool>, vr => K.P2({v == w : Bool}, {V.Pops(p, w, vs) == Some{vr} : Maybe<&2, List<&2, Bool>>})>:
  match b eb h:
    case False{} _ h0:
      K.none.some(T.Out, Sigma<&2, &2, List<&2, Bool>, vr => K.P2({v == w : Bool}, {V.Pops(p, w, vs) == Some{vr} : Maybe<&2, List<&2, Bool>>})>, tout, h0)
    case True{} eb0 h0:
      +evw: {v == w : Bool} = bool.same_eq(v, w, eb0)
      +q = tail_after.unpack(V.Pops(p, v, vs), tout, h0)
      tail_typed.unpack.when.fin(p, v, w, vs, evw, q)

def tail_typed.unpack.fin(+p: Nat, +v: Bool, +w: Bool, +vs: List<&2, Bool>,
  q: Sigma<&2, &2, List<&2, Bool>, vr => K.P2({v == w : Bool}, {V.Pops(p, w, vs) == Some{vr} : Maybe<&2, List<&2, Bool>>})>) ->
  Sigma<&2, &2, Nat, p0 => Sigma<&2, &2, List<&2, Bool>, vr =>
    K.P2({Some{It.Ty{p, v}} == Some{It.Ty{p0, w}} : Maybe<&2, It.Ty>},
         {V.Pops(p0, w, vs) == Some{vr} : Maybe<&2, List<&2, Bool>>})>>:
  (+vr, (+evw, hp)) = q
  (p, (vr, (Equal.cong(Bool, Maybe<&2, It.Ty>, z => Some{It.Ty{p, z}}, v, w, evw), hp)))

def tail_typed.unpack(ms: Maybe<&2, It.Ty>, +w: Bool, +vs: List<&2, Bool>, +tout: T.Out,
  h: {T.Tail.typed(ms, w, vs) == Some{tout} : Maybe<&2, T.Out>}) ->
  Sigma<&2, &2, Nat, p => Sigma<&2, &2, List<&2, Bool>, vr =>
    K.P2({ms == Some{It.Ty{p, w}} : Maybe<&2, It.Ty>},
         {V.Pops(p, w, vs) == Some{vr} : Maybe<&2, List<&2, Bool>>})>>:
  match ms h:
    case None{} h0:
      K.none.some(T.Out, Sigma<&2, &2, Nat, p => Sigma<&2, &2, List<&2, Bool>, vr =>
        K.P2({None{} == Some{It.Ty{p, w}} : Maybe<&2, It.Ty>}, {V.Pops(p, w, vs) == Some{vr} : Maybe<&2, List<&2, Bool>>})>>, tout, h0)
    case Some{It.Ty{+p, +v}} h0:
      tail_typed.unpack.fin(p, v, w, vs, tail_typed.unpack.when(V.same(v, w), p, v, w, vs, tout, {==}, h0))

def as_typed.tail_nil(b: Bool, +u: U32, rest: List<&2, C.As>, +cn: V.Cn, +w: Bool, +vs: List<&2, Bool>, +tout: T.Out,
  h: {T.As.typed(Con{C.As.tail{b, u}, rest}, cn, w, vs) == Some{tout} : Maybe<&2, T.Out>}) ->
  K.P2({rest == Nil{} : List<&2, C.As>}, {T.Tail.typed(V.Cn.sig(cn, u), w, vs) == Some{tout} : Maybe<&2, T.Out>}):
  match rest h:
    case Nil{} h0: ({==}, h0)
    case Con{+x, +xs} h0:
      K.none.some(T.Out, K.P2({Con{x, xs} == Nil{} : List<&2, C.As>}, {T.Tail.typed(V.Cn.sig(cn, u), w, vs) == Some{tout} : Maybe<&2, T.Out>}), tout, h0)

def as_typed.goto_nil(+t: U32, rest: List<&2, C.As>, vs: List<&2, Bool>, +cn: V.Cn, +w: Bool, +tout: T.Out,
  h: {T.As.typed(Con{C.As.goto{t}, rest}, cn, w, vs) == Some{tout} : Maybe<&2, T.Out>}) ->
  Sigma<&2, &2, List<&2, Bool>, us =>
    K.P2({rest == Nil{} : List<&2, C.As>},
    K.P2({vs == Con{False{}, us} : List<&2, Bool>},
         {T.Tail.typed(V.Cn.type(cn, t), w, us) == Some{tout} : Maybe<&2, T.Out>}))>:
  match rest vs h:
    case Nil{} Con{False{}, +us} h0: (us, ({==}, ({==}, h0)))
    case Nil{} Nil{} h0:
      K.none.some(T.Out, Sigma<&2, &2, List<&2, Bool>, us => K.P2({Nil{} == Nil{} : List<&2, C.As>}, K.P2({Nil{} == Con{False{}, us} : List<&2, Bool>}, {T.Tail.typed(V.Cn.type(cn, t), w, us) == Some{tout} : Maybe<&2, T.Out>}))>, tout, h0)
    case Nil{} Con{True{}, +us0} h0:
      K.none.some(T.Out, Sigma<&2, &2, List<&2, Bool>, us => K.P2({Nil{} == Nil{} : List<&2, C.As>}, K.P2({Con{True{}, us0} == Con{False{}, us} : List<&2, Bool>}, {T.Tail.typed(V.Cn.type(cn, t), w, us) == Some{tout} : Maybe<&2, T.Out>}))>, tout, h0)
    case Con{+x, +xs} +vs0 h0:
      K.none.some(T.Out, Sigma<&2, &2, List<&2, Bool>, us => K.P2({Con{x, xs} == Nil{} : List<&2, C.As>}, K.P2({vs0 == Con{False{}, us} : List<&2, Bool>}, {T.Tail.typed(V.Cn.type(cn, t), w, us) == Some{tout} : Maybe<&2, T.Out>}))>, tout, h0)

def low.jump.eq(f: Nt.Fn, +n: Nu.Nums) ->
  Sigma<&2, &2, Bool, b => K.P2({Lo.Low.jump(f, n) == C.As.tail{b, Ca.JumpFnId(f, n)} : C.As}, {Wd.Jump.idx(f, n) == Ca.JumpFnId(f, n) : U32})>:
  match f:
    case Nt.Fn.def{_, _, _}: (True{}, ({==}, {==}))
    case Nt.Fn.rt{_}: (False{}, ({==}, {==}))

def tail.bound_lift(+k1: Nat, +c: Nat, +nr: Nat, +no: Nat,
  hc: {Nat.is_le(c, 21n) == True{} : Bool},
  h: {Nat.is_le(k1, Nat.add(c, Nat.add(Nat.mul(2n, nr), Nat.mul(6n, no)))) == True{} : Bool}) ->
  {Nat.is_le(k1, Nat.add(21n, Nat.add(Nat.mul(2n, nr), Nat.mul(6n, no)))) == True{} : Bool}:
  K.le.trans(k1, Nat.add(c, Nat.add(Nat.mul(2n, nr), Nat.mul(6n, no))), Nat.add(21n, Nat.add(Nat.mul(2n, nr), Nat.mul(6n, no))), h,
    Ca.nat.le.add_both(c, 21n, Nat.add(Nat.mul(2n, nr), Nat.mul(6n, no)), Nat.add(Nat.mul(2n, nr), Nat.mul(6n, no)), hc,
      K.le.refl(Nat.add(Nat.mul(2n, nr), Nat.mul(6n, no)))))

def rsp_hi73.of_frame(+rbp_c: Word(64n), +rsp_c: Word(64n), +ctx_c: Ob.Ctx, +k: Nat,
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(k)) == True{} : Bool},
  +hk15: {Nat.is_le(k, 15n) == True{} : Bool},
  +ersp: {rsp_c == Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)) : Word(64n)}) ->
  {U32.is_ge(St.Hi(rsp_c), 28673) == True{} : Bool}:
  +hfl8: {U32.is_ge(HiFloor(k), 8) == True{} : Bool} = u32.ge.trans(HiFloor(k), 10, 8, hi_floor.ge_10(k, hk15), {==})
  +hsp_fl: {U32.is_ge(St.Hi(rsp_c), U32.sub(HiFloor(k), 8)) == True{} : Bool} =
    (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp) : {U32.is_ge(St.Hi(_), U32.sub(HiFloor(k), 8)) == True{} : Bool};
     slot_addr.hi_sub8(rbp_c, Ob.Frame.slots(ctx_c), HiFloor(k), hfl8, hhi_c))
  u32.ge.trans(St.Hi(rsp_c), U32.sub(HiFloor(k), 8), 28673, hsp_fl,
    u32.ge.trans(U32.sub(HiFloor(k), 8), 28674, 28673, hi_floor.sub8_ge_28674(k, hk15), {==}))

# Shared tail-call finish after sim.enter_slot (used by both sim.step.jump and sim.step.goto)
def sim.step.tail_finish(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +wl: List<&2, Ex.Wasm.Label>, +tw_c: Bool, +s: Sl.Slot,
  +reg_vs: Vals(), +over_vs: Vals(), +args: Vals(),
  +k1: Nat, +rs_end: XE.Regs, +xb2: XM.Bytes, +bits2: List<&2, Bool>,
  +hn_cs: {Nat.is_le(f_rem, n_cs) == True{} : Bool},
  +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
             Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), args), wc}, ws, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call},
  +etl0: {TotalLabels(wf0, wc) == Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)) : Nat},
  +eapp: {K.app(Sx.Wasm.Value, reg_vs, over_vs) == args : Vals()},
  +hk1_ge1: {Nat.is_ge(k1, 1n) == True{} : Bool},
  +hk1_le: {Nat.is_le(k1, Nat.add(21n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))) == True{} : Bool},
  +hr_le8: {Nat.is_le(List.length(&2, Sx.Wasm.Value, reg_vs), 8n) == True{} : Bool},
  +ho_le_w: {Nat.is_le(List.length(&2, Sx.Wasm.Value, over_vs), SimWorld.w(sw)) == True{} : Bool},
  +hs1: XSt.Steps(k1, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs_end, xb2, bits2)),
  +hc_outer: Wd.CallMemEq(xb, xb2, Iv.SlotAddr(rbp_c, 1)),
  +er4_end: {XE.Regs.get(rs_end, 4) == Word.add(64n, rbp_c, XW.U64.from_nat(8n)) : Word(64n)},
  +er5_end: {XE.Regs.get(rs_end, 5) == St.Bytes.load64(xb, rbp_c) : Word(64n)},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +callers: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  senv2: SimEnv<sw, e, xb2, ws>,
  ent: EnterOk<sw, e, rs_end, xb2, bits2, s, reg_vs, over_vs, tw_c>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  match ent:
    case EnterOk.empty{+es_empty, hc_u}:
      +wf1: Ex.Wasm.Frame = CalleeFrame(s, SimWorld.n(sw), args)
      +ewf1: {wf1 == Ex.Wasm.Frame{[Sx.Wasm.Instr.unreachable{}], Nil{}, 1n, Nil{}, K.app(Sx.Wasm.Value, args, Nil{})} : Ex.Wasm.Frame} =
        (%Equal.sym(Sl.Slot, s, Sl.Slot.empty{}, es_empty) :
          {CalleeFrame(_, SimWorld.n(sw), args) == Ex.Wasm.Frame{[Sx.Wasm.Instr.unreachable{}], Nil{}, 1n, Nil{}, K.app(Sx.Wasm.Value, args, Nil{})} : Ex.Wasm.Frame}; {==})
      +hk1_ks: {Nat.is_le(k1, K_step(SimWorld.w(sw))) == True{} : Bool} =
        K.le.trans(k1, 1n+k1, K_step(SimWorld.w(sw)), (%K.add.comm(k1, 1n) : {Nat.is_le(k1, _) == True{} : Bool}; K.le.add(k1, 1n)),
          call_stop_steps.le_k_step(k1, 21n, List.length(&2, Sx.Wasm.Value, reg_vs), List.length(&2, Sx.Wasm.Value, over_vs), SimWorld.w(sw), {==}, hr_le8, ho_le_w, hk1_le))
      +hcred: {Nat.is_le(1n+TotalLabels(wf1, wc), Nat.add(k1, TotalLabels(wf0, wc))) == True{} : Bool} =
        (%Equal.sym(Nat, TotalLabels(wf0, wc), Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)), etl0) :
          {Nat.is_le(1n+Callers.label_count(wc), Nat.add(k1, _)) == True{} : Bool};
         cred.of_ge1(k1, Callers.label_count(wc), Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)), hk1_ge1,
           (%K.add.comm(Callers.label_count(wc), List.length(&2, Ex.Wasm.Label, wl)) : {Nat.is_le(Callers.label_count(wc), _) == True{} : Bool};
            K.le.add(Callers.label_count(wc), List.length(&2, Ex.Wasm.Label, wl)))))
      SimStep.next{k1, n_cs, e, rs_end, xb2, bits2, ws, wf1, wc,
        hn_cs, ew_step, hs1, hk1_ks, hcred, senv2, SimFrame.empty{K.app(Sx.Wasm.Value, args, Nil{}), ewf1, hc_u}}
    case EnterOk.body{+k2, +rs3, +xb3, +m2, +pk2, +xs2, +locs2, +mask2, +tout2,
        +hk2_ge3, +hk2_le, hs2, +hb2, +erbp_mem, +ecal, +hfs2, hnc2, hlt2, hm2, hpk2, +hpin2,
        hlm2, hfl2, hloc_t2, hloc_len2, hmn2, hpk_ge2, htyp2, hseen2, hdef2, hca2, hc2, hret2}:
      +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +hal_c = fs.al(rbp_c, rsp_c, ctx_c, hfs_c)
      +hhi_c81 = fs.hi(rbp_c, rsp_c, ctx_c, hfs_c)
      +hle_c = fs.le(rbp_c, rsp_c, ctx_c, hfs_c)
      +rbp1_raw = Word.sub(64n, XE.Regs.get(rs_end, 4), XW.U64.from_nat(8n))
      +erbp1_eq: {rbp1_raw == rbp_c : Word(64n)} =
        Equal.sym(Word(64n), rbp_c, rbp1_raw, w64.sub8_of_add8(rbp_c, XE.Regs.get(rs_end, 4), Equal.sym(Word(64n), XE.Regs.get(rs_end, 4), Word.add(64n, rbp_c, XW.U64.from_nat(8n)), er4_end)))
      +hb2_c: Op.BelowEq(xb2, xb3, rbp_c) = (%erbp1_eq : Op.BelowEq(xb2, xb3, _); hb2)
      +hrbp_le_top: {XW.U64.le_u(rbp_c, SimWorld.bound_top(sw)) == True{} : Bool} =
        callers.rbp_le_top(sw, xb, wc, rbp_c, tw_c, hhi_c81, hle_c, hr8_c, callers)
      +senv3 = sim_env.below(sw, e, xb2, xb3, ws, rbp_c, hrbp_le_top, hb2_c, senv2)
      +callers2 = callers.call_mem(sw, xb, xb2, wc, rbp_c, tw_c, hal_c, hhi_c81, hle_c, hr8_c, hc_outer, callers)
      +erbp_xb2: {St.Bytes.load64(xb2, rbp_c) == St.Bytes.load64(xb, rbp_c) : Word(64n)} =
        call_mem.rbp0(xb, xb2, rbp_c, hal_c, hhi_c81, hle_c, hc_outer)
      +erbp_same: {St.Bytes.load64(xb3, rbp_c) == St.Bytes.load64(xb2, rbp_c) : Word(64n)} =
        Equal.trans(Word(64n), St.Bytes.load64(xb3, rbp_c), St.Bytes.load64(xb, rbp_c), St.Bytes.load64(xb2, rbp_c),
          Equal.trans(Word(64n), St.Bytes.load64(xb3, rbp_c), XE.Regs.get(rs_end, 5), St.Bytes.load64(xb, rbp_c),
            (%erbp1_eq : {St.Bytes.load64(xb3, _) == XE.Regs.get(rs_end, 5) : Word(64n)}; erbp_mem), er5_end),
          Equal.sym(Word(64n), St.Bytes.load64(xb2, rbp_c), St.Bytes.load64(xb, rbp_c), erbp_xb2))
      +callers3 = callers.below_rbp(sw, xb2, xb3, wc, rbp_c, tw_c, hal_c, hhi_c81, hle_c, hr8_c, hb2_c, erbp_same, callers2)
      +wf1: Ex.Wasm.Frame = CalleeFrame(s, SimWorld.n(sw), args)
      +ewf1: {wf1 == Ex.Wasm.Frame{C.As.code(Lo.Low.code(xs2, SimWorld.n(sw)), Nil{}), Nil{}, 1n, Nil{}, locs2} : Ex.Wasm.Frame} =
        (%eapp : {CalleeFrame(s, SimWorld.n(sw), _) == Ex.Wasm.Frame{C.As.code(Lo.Low.code(xs2, SimWorld.n(sw)), Nil{}), Nil{}, 1n, Nil{}, locs2} : Ex.Wasm.Frame}; ecal)
      +hfs2_c: Op.FrameStack(rbp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(Ob.Ctx{m2, Ob.Spills.of(pk2)})), Ob.Ctx{m2, Ob.Spills.of(pk2)}) =
        (%erbp1_eq : Op.FrameStack(_, Iv.SlotAddr(_, Ob.Frame.slots(Ob.Ctx{m2, Ob.Spills.of(pk2)})), Ob.Ctx{m2, Ob.Spills.of(pk2)}); hfs2)
      +hpin2_c: Iv.PinnedRegs(rs3, Iv.SlotAddr(rbp_c, Ob.Frame.slots(Ob.Ctx{m2, Ob.Spills.of(pk2)})), rbp_c) =
        (%erbp1_eq : Iv.PinnedRegs(rs3, Iv.SlotAddr(_, Ob.Frame.slots(Ob.Ctx{m2, Ob.Spills.of(pk2)})), _); hpin2)
      +hlm2_c: Wd.LocalsMatch(xb3, rbp_c, locs2, mask2, 0) = (%erbp1_eq : Wd.LocalsMatch(xb3, _, locs2, mask2, 0); hlm2)
      +hk_le_ks: {Nat.is_le(Nat.add(k1, k2), K_step(SimWorld.w(sw))) == True{} : Bool} =
        call_steps.le_k_step(k1, k2, 21n, List.length(&2, Sx.Wasm.Value, reg_vs), List.length(&2, Sx.Wasm.Value, over_vs), SimWorld.w(sw),
          {==}, hr_le8, ho_le_w, hk1_le, hk2_le)
      +hk_ge1: {Nat.is_ge(Nat.add(k1, k2), 1n) == True{} : Bool} =
        Ca.nat.ge1.add_r(k1, k2, nat.le_to_ge(1n, k2, K.le.trans(1n, 3n, k2, {==}, nat.ge.to_le(k2, 3n, hk2_ge3))))
      +hcred: {Nat.is_le(1n+TotalLabels(wf1, wc), Nat.add(Nat.add(k1, k2), TotalLabels(wf0, wc))) == True{} : Bool} =
        (%Equal.sym(Nat, TotalLabels(wf0, wc), Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)), etl0) :
          {Nat.is_le(1n+Callers.label_count(wc), Nat.add(Nat.add(k1, k2), _)) == True{} : Bool};
         cred.of_ge1(Nat.add(k1, k2), Callers.label_count(wc), Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)), hk_ge1,
           (%K.add.comm(Callers.label_count(wc), List.length(&2, Ex.Wasm.Label, wl)) : {Nat.is_le(Callers.label_count(wc), _) == True{} : Bool};
            K.le.add(Callers.label_count(wc), List.length(&2, Ex.Wasm.Label, wl)))))
      +frame1: SimFrame<sw, e, rs3, xb3, ws, wf1, wc> =
        SimFrame.normal{Iv.SlotAddr(rbp_c, Ob.Frame.slots(Ob.Ctx{m2, Ob.Spills.of(pk2)})), rbp_c, m2, pk2, xs2, Xe.Pure.bytes(o => Ob.X.epilogue(o), Nil{}), Nil{},
          0, 0, 0, Nil{}, locs2, mask2, Nil{}, tw_c, tout2, ewf1, hfs2_c, hr8_c, hhi_c, hdepth_le, edepth,
          hnc2, hlt2, hm2, hpk2, hpin2_c, hlm2_c, hfl2, hloc_t2, hloc_len2, hmn2, Unit{}, Unit{}, {==}, {==}, hpk_ge2,
          htyp2, hseen2, hdef2, hca2, hc2, hb_top_c, SimLabels.nil{{==}, {==}, hret2}, callers3}
      SimStep.next{Nat.add(k1, k2), n_cs, e, rs3, xb3, bits2, ws, wf1, wc,
        hn_cs, ew_step, XSt.steps.trans(k1, k2, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs_end, xb2, bits2), Mc.StateOf(e, rs3, xb3, bits2), hs1, hs2),
        hk_le_ks, hcred, senv3, frame1}

def sim.step.tail_enter_ok(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +u: U32, +k: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +wl: List<&2, Ex.Wasm.Label>, +tw_c: Bool, +s: Sl.Slot, +code_va: Word(64n),
  +reg_vs: Vals(), +over_vs: Vals(), +args: Vals(),
  +k1: Nat, +rs_end: XE.Regs, +xb1: XM.Bytes, +xb2: XM.Bytes, +bits2: List<&2, Bool>,
  +hn_cs: {Nat.is_le(f_rem, n_cs) == True{} : Bool},
  +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
             Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), args), wc}, ws, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call},
  +etl0: {TotalLabels(wf0, wc) == Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)) : Nat},
  +eapp: {K.app(Sx.Wasm.Value, reg_vs, over_vs) == args : Vals()},
  +hargs_len: {List.length(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, reg_vs, over_vs)) == U32.to_nat(k) : Nat},
  +erlen: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(k, 8)) : Nat},
  +eolen: Bool.pick(Data, U32.is_lt(8, k), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(k, 8)) : Nat}, {over_vs == Nil{} : Vals()}),
  +erlen8: Bool.pick(Data, U32.is_lt(8, k), {U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs)) == 8 : U32}, Unit),
  +hreg_fit: Op.LocalsFit(0, reg_vs, 8),
  +hov_loc: Op.LocalsFit(8, over_vs, 4294967294),
  +hov_fit: Ca.OverFit(128, over_vs),
  +hargs_t: Xs.AllTyped(K.app(Sx.Wasm.Value, reg_vs, over_vs), tw_c),
  +hr_le8: {Nat.is_le(List.length(&2, Sx.Wasm.Value, reg_vs), 8n) == True{} : Bool},
  +ho_le_w: {Nat.is_le(List.length(&2, Sx.Wasm.Value, over_vs), SimWorld.w(sw)) == True{} : Bool},
  +ht_cal: {V.Cn.type(SimWorld.cn(sw), Wd.Body.t(Sl.Slot.body(s))) == Some{It.Ty{U32.to_nat(k), tw_c}} : Maybe<&2, It.Ty>},
  +hfe: Iv.FnEntry(xb, u, code_va, Lb.Slot.t_out(s)),
  +hcs_slot: Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), code_va),
  +hinv_s: Wd.SlotInv(s, SimWorld.n(sw), SimWorld.cn(sw)),
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hk1_ge1: {Nat.is_ge(k1, 1n) == True{} : Bool},
  +hk1_le: {Nat.is_le(k1, Nat.add(21n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))) == True{} : Bool},
  +hs1: XSt.Steps(k1, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs_end, xb2, bits2)),
  +erip_end0: {XE.Regs.rip(rs_end) == St.Bytes.load64(xb, H.W64(256, U32.add(1048576, U32.shln(u, 4n)))) : Word(64n)},
  +er4_end0: {XE.Regs.get(rs_end, 4) == Word.add(64n, XE.Regs.get(rs, 5), XW.U64.from_nat(8n)) : Word(64n)},
  +er5_end0: {XE.Regs.get(rs_end, 5) == St.Bytes.load64(xb, XE.Regs.get(rs, 5)) : Word(64n)},
  +er12_end0: {XE.Regs.get(rs_end, 12) == XE.Regs.get(rs, 12) : Word(64n)},
  +er13_end0: {XE.Regs.get(rs_end, 13) == XE.Regs.get(rs, 13) : Word(64n)},
  +er14_end: {XE.Regs.get(rs_end, 14) == St.FnTab.va() : Word(64n)},
  +er15_end: {XE.Regs.get(rs_end, 15) == St.Data.va() : Word(64n)},
  hreg_end: Ca.RegArgs(rs_end, 0, reg_vs),
  +hb1: Op.BelowEq(xb, xb1, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))),
  +ho2: Ca.OverEq(xb1, xb2),
  hov2: Ca.OverArgs(xb2, 128, over_vs),
  callers: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  senv: SimEnv<sw, e, xb, ws>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +er4_0 = pin.r4(rs, rsp_c, rbp_c, hpin)
  +er5_0 = pin.r5(rs, rsp_c, rbp_c, hpin)
  +er12_0 = pin.r12(rs, rsp_c, rbp_c, hpin)
  +er13_0 = pin.r13(rs, rsp_c, rbp_c, hpin)
  +hal_c = fs.al(rbp_c, rsp_c, ctx_c, hfs_c)
  +hhi_c81 = fs.hi(rbp_c, rsp_c, ctx_c, hfs_c)
  +hle_c = fs.le(rbp_c, rsp_c, ctx_c, hfs_c)
  +ersp_c = fs.eq(rbp_c, rsp_c, ctx_c, hfs_c)
  +sp1 = Word.sub(64n, rsp_c, XW.U64.from_nat(8n))
  +er4_end: {XE.Regs.get(rs_end, 4) == Word.add(64n, rbp_c, XW.U64.from_nat(8n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs_end, 4), Word.add(64n, XE.Regs.get(rs, 5), XW.U64.from_nat(8n)), Word.add(64n, rbp_c, XW.U64.from_nat(8n)),
      er4_end0, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs, 5), rbp_c, er5_0))
  +er5_end: {XE.Regs.get(rs_end, 5) == St.Bytes.load64(xb, rbp_c) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs_end, 5), St.Bytes.load64(xb, XE.Regs.get(rs, 5)), St.Bytes.load64(xb, rbp_c),
      er5_end0, Equal.cong(Word(64n), Word(64n), z => St.Bytes.load64(xb, z), XE.Regs.get(rs, 5), rbp_c, er5_0))
  +er12_end: {XE.Regs.get(rs_end, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs_end, 12), XE.Regs.get(rs, 12), St.Heap.va(), er12_end0, er12_0)
  +er13_end: {XE.Regs.get(rs_end, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs_end, 13), XE.Regs.get(rs, 13), St.Flat.va(), er13_end0, er13_0)
  +erip_end: {XE.Regs.rip(rs_end) == code_va : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs_end), St.Bytes.load64(xb, H.W64(256, U32.add(1048576, U32.shln(u, 4n)))), code_va, erip_end0, fn_entry.code(xb, u, code_va, Lb.Slot.t_out(s), hfe))
  +hsp1_le_s1: {XW.U64.le_u(sp1, Iv.SlotAddr(rbp_c, 1)) == True{} : Bool} = sp1.le_slot1(rbp_c, rsp_c, ctx_c, hhi_c81, ersp_c, hlt_c)
  +hsp1_le_top: {XW.U64.le_u(sp1, SimWorld.bound_top(sw)) == True{} : Bool} = Iv.cmp.trans.le(64n, sp1, Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw), hsp1_le_s1, hb_top_c)
  +hb1_c: Op.BelowEq(xb, xb1, sp1) = (%Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs, 4), rsp_c, er4_0) : Op.BelowEq(xb, xb1, _); hb1)
  +hc_outer: Wd.CallMemEq(xb, xb2, Iv.SlotAddr(rbp_c, 1)) =
    Wd.call_mem.trans(xb, xb1, xb2, Iv.SlotAddr(rbp_c, 1),
      Wd.call_mem.widen(xb, xb1, sp1, Iv.SlotAddr(rbp_c, 1), hsp1_le_s1, Wd.call_mem.of_below(xb, xb1, sp1, hb1_c)),
      Wd.call_mem.of_over(xb1, xb2, Iv.SlotAddr(rbp_c, 1), ho2))
  +senv1 = sim_env.below(sw, e, xb, xb1, ws, sp1, hsp1_le_top, hb1_c, senv)
  +senv2 = sim_env.over(sw, e, xb1, xb2, ws, ho2, senv1)
  +erbp1_eq: {Word.sub(64n, XE.Regs.get(rs_end, 4), XW.U64.from_nat(8n)) == rbp_c : Word(64n)} =
    Equal.sym(Word(64n), rbp_c, Word.sub(64n, XE.Regs.get(rs_end, 4), XW.U64.from_nat(8n)),
      w64.sub8_of_add8(rbp_c, XE.Regs.get(rs_end, 4), Equal.sym(Word(64n), XE.Regs.get(rs_end, 4), Word.add(64n, rbp_c, XW.U64.from_nat(8n)), er4_end)))
  +hal_sp_end: St.Aligned8(XE.Regs.get(rs_end, 4)) =
    (%Equal.sym(Word(64n), XE.Regs.get(rs_end, 4), Word.add(64n, rbp_c, XW.U64.from_nat(8n)), er4_end) : St.Aligned8(_);
     Ct.aligned8.add(rbp_c, H.W64(0, 8), hal_c, ({==}, ({==}, {==}))))
  +hhi_rbp1_81: {U32.is_ge(St.Hi(Word.sub(64n, XE.Regs.get(rs_end, 4), XW.U64.from_nat(8n))), 28681) == True{} : Bool} =
    (%Equal.sym(Word(64n), Word.sub(64n, XE.Regs.get(rs_end, 4), XW.U64.from_nat(8n)), rbp_c, erbp1_eq) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi_c81)
  +hle_rbp1: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs_end, 4), XW.U64.from_nat(8n)), XEl.Stack.rsp()) == True{} : Bool} =
    (%Equal.sym(Word(64n), Word.sub(64n, XE.Regs.get(rs_end, 4), XW.U64.from_nat(8n)), rbp_c, erbp1_eq) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle_c)
  +hcs_rip: Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs_end)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs_end), code_va, erip_end) : Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), _); hcs_slot)
  +ent = sim.enter_slot(sw, e, rs_end, xb2, bits2, ws, s, reg_vs, over_vs, k, tw_c, ht_cal,
    er12_end, er13_end, er14_end, er15_end, hal_sp_end, hhi_rbp1_81, hle_rbp1, hargs_len, erlen, eolen, erlen8,
    hreg_fit, hreg_end, hov_loc, hov_fit, hov2, hargs_t, hinv_s, hcs_rip, senv2)
  sim.step.tail_finish(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc,
    rsp_c, rbp_c, m, peak0, wl, tw_c, s, reg_vs, over_vs, args, k1, rs_end, xb2, bits2,
    hn_cs, ew_step, etl0, eapp, hk1_ge1, hk1_le, hr_le8, ho_le_w, hs1, hc_outer, er4_end, er5_end,
    hdepth_le, edepth, hfs_c, hr8_c, hhi_c, hb_top_c, callers, senv2, ent)

# --- sim.step.jump ---

def sim.step.jump.enter(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +u: U32, +k: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +wl: List<&2, Ex.Wasm.Label>, +tw_c: Bool, +s: Sl.Slot, +code_va: Word(64n),
  +reg_vs: Vals(), +over_vs: Vals(), +args: Vals(),
  +hn_cs: {Nat.is_le(f_rem, n_cs) == True{} : Bool},
  +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
             Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), args), wc}, ws, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call},
  +etl0: {TotalLabels(wf0, wc) == Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)) : Nat},
  +eapp: {K.app(Sx.Wasm.Value, reg_vs, over_vs) == args : Vals()},
  +hargs_len: {List.length(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, reg_vs, over_vs)) == U32.to_nat(k) : Nat},
  +erlen: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(k, 8)) : Nat},
  +eolen: Bool.pick(Data, U32.is_lt(8, k), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(k, 8)) : Nat}, {over_vs == Nil{} : Vals()}),
  +erlen8: Bool.pick(Data, U32.is_lt(8, k), {U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs)) == 8 : U32}, Unit),
  +hreg_fit: Op.LocalsFit(0, reg_vs, 8),
  +hov_loc: Op.LocalsFit(8, over_vs, 4294967294),
  +hov_fit: Ca.OverFit(128, over_vs),
  +hargs_t: Xs.AllTyped(K.app(Sx.Wasm.Value, reg_vs, over_vs), tw_c),
  +hr_le8: {Nat.is_le(List.length(&2, Sx.Wasm.Value, reg_vs), 8n) == True{} : Bool},
  +ho_le_w: {Nat.is_le(List.length(&2, Sx.Wasm.Value, over_vs), SimWorld.w(sw)) == True{} : Bool},
  +ht_cal: {V.Cn.type(SimWorld.cn(sw), Wd.Body.t(Sl.Slot.body(s))) == Some{It.Ty{U32.to_nat(k), tw_c}} : Maybe<&2, It.Ty>},
  +hfe: Iv.FnEntry(xb, u, code_va, Lb.Slot.t_out(s)),
  +hcs_slot: Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), code_va),
  +hinv_s: Wd.SlotInv(s, SimWorld.n(sw), SimWorld.cn(sw)),
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  callers: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  senv: SimEnv<sw, e, xb, ws>,
  p_je: Ca.JumpEnterOk(e, rs, xb, bits, u, reg_vs, over_vs)) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  (+k1, (+rs_end, (+xb1, (+xb2, (+bits2, (+hk1_ge1, (+hk1_le0, (+hs1, (+erip_end0, (+er4_end0, (+er5_end0, (+er12_end0, (+er13_end0, (+er14_end, (+er15_end, (hreg_end, (+hb1, (+ho2, hov2)))))))))))))))))) = p_je
  +hk1_le = tail.bound_lift(k1, 14n, List.length(&2, Sx.Wasm.Value, reg_vs), List.length(&2, Sx.Wasm.Value, over_vs), {==}, hk1_le0)
  sim.step.tail_enter_ok(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc,
    u, k, rsp_c, rbp_c, m, peak0, wl, tw_c, s, code_va, reg_vs, over_vs, args, k1, rs_end, xb1, xb2, bits2,
    hn_cs, ew_step, etl0, eapp, hargs_len, erlen, eolen, erlen8, hreg_fit, hov_loc, hov_fit, hargs_t, hr_le8, ho_le_w,
    ht_cal, hfe, hcs_slot, hinv_s, hdepth_le, edepth, hpin, hfs_c, hr8_c, hhi_c, hlt_c, hb_top_c,
    hk1_ge1, hk1_le, hs1, erip_end0, er4_end0, er5_end0, er12_end0, er13_end0, er14_end, er15_end, hreg_end, hb1, ho2, hov2,
    callers, senv)

def sim.step.jump.pa(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +f: Nt.Fn, +k: U32, +d: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(), +wl: List<&2, Ex.Wasm.Label>, +stk: Vals(), +vs_rest: List<&2, Bool>,
  +tw_c: Bool, +s: Sl.Slot, +code_va: Word(64n),
  +hn_cs: {Nat.is_le(f_rem, n_cs) == True{} : Bool},
  +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
             Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k)))), wc}, ws, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call},
  +etl0: {TotalLabels(wf0, wc) == Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)) : Nat},
  +ht_cal: {V.Cn.type(SimWorld.cn(sw), Wd.Body.t(Sl.Slot.body(s))) == Some{It.Ty{U32.to_nat(k), tw_c}} : Maybe<&2, It.Ty>},
  +hfe: Iv.FnEntry(xb, Ca.JumpFnId(f, SimWorld.n(sw)), code_va, Lb.Slot.t_out(s)),
  +hcs_slot: Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), code_va),
  +hinv_s: Wd.SlotInv(s, SimWorld.n(sw), SimWorld.cn(sw)),
  +hu_lt: {U32.is_lt(Ca.JumpFnId(f, SimWorld.n(sw)), 268435456) == True{} : Bool},
  +hnc_u: {H.carry(1048576, U32.shln(Ca.JumpFnId(f, SimWorld.n(sw)), 4n)) == False{} : Bool},
  +hnc8_u: {H.carry(U32.add(1048576, U32.shln(Ca.JumpFnId(f, SimWorld.n(sw)), 4n)), 8) == False{} : Bool},
  +hle_bss_u: {U32.is_le(U32.add(U32.add(1048576, U32.shln(Ca.JumpFnId(f, SimWorld.n(sw)), 4n)), 8), Mc.Env.bss(e)) == True{} : Bool},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hc_all: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.jump{f, k}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  callers: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  +senv: SimEnv<sw, e, xb, ws>,
  pa: PrepArgs<rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, k, tw_c, stk, vs_rest, SimWorld.w(sw)>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  match pa:
    case PrepArgs{+args, _, +reg_vs, +over_vs, +eargs, _, eapp, hargs_len, _, _, +hbase_lt2g, _, _, hargs_t, +erlen, +eolen, erlen8, +hreg_fit, hov_loc, +hov_fit, hsh_reg, hsh_fit, +hsp_ov, +hsp_ov_fit, hr_le8, ho_le_w}:
      +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +base = U32.sub(d, k)
      +er4_0 = pin.r4(rs, rsp_c, rbp_c, hpin)
      +er5_0 = pin.r5(rs, rsp_c, rbp_c, hpin)
      +er14_0 = pin.r14(rs, rsp_c, rbp_c, hpin)
      +er15_0 = pin.r15(rs, rsp_c, rbp_c, hpin)
      +hal_c = fs.al(rbp_c, rsp_c, ctx_c, hfs_c)
      +hhi_c81 = fs.hi(rbp_c, rsp_c, ctx_c, hfs_c)
      +hle_c = fs.le(rbp_c, rsp_c, ctx_c, hfs_c)
      +ersp_c = fs.eq(rbp_c, rsp_c, ctx_c, hfs_c)
      +hsp_hi73 = rsp_hi73.of_frame(rbp_c, rsp_c, ctx_c, List.length(&2, Ex.Wasm.Frame, wc), hhi_c, hdepth_le, ersp_c)
      +hsp_le: {XW.U64.le_u(rsp_c, XEl.Stack.rsp()) == True{} : Bool} =
        Iv.cmp.trans.le(64n, rsp_c, rbp_c, XEl.Stack.rsp(),
          (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c) : {XW.U64.le_u(_, rbp_c) == True{} : Bool}; Op.slot_addr.le_rbp(rbp_c, Ob.Frame.slots(ctx_c), hhi_c81)), hle_c)
      +hal_sp: St.Aligned8(rsp_c) = (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c) : St.Aligned8(_); Iv.slot_addr.aligned8(rbp_c, Ob.Frame.slots(ctx_c), hal_c))
      +lim = U32.inc(Ob.Frame.slots(ctx_c))
      +hfs_lt: {U32.is_lt(Ob.Frame.slots(ctx_c), 4294967295) == True{} : Bool} =
        K.p2.snd({U32.is_le(U32.add(m, Ob.Spills.of(peak0)), Ob.Frame.slots(ctx_c)) == True{} : Bool}, {U32.is_lt(Ob.Frame.slots(ctx_c), 4294967295) == True{} : Bool}, Op.frame_slots.bounds(ctx_c, hlt_c))
      +esp_lim: {Word.sub(64n, rsp_c, XW.U64.from_nat(8n)) == Iv.SlotAddr(rbp_c, lim) : Word(64n)} =
        Equal.trans(Word(64n), Word.sub(64n, rsp_c, H.W64(0, 8)), Word.sub(64n, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), H.W64(0, 8)), Iv.SlotAddr(rbp_c, lim),
          Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, H.W64(0, 8)), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c),
          Op.slot_addr.sub8(rbp_c, Ob.Frame.slots(ctx_c), hhi_c81, hfs_lt))
      +hsp_below: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {XW.U64.le_u(Word.sub(64n, _, XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool};
         %Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {XW.U64.le_u(Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), Iv.SlotAddr(_, lim)) == True{} : Bool};
         %Equal.sym(Word(64n), Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), Iv.SlotAddr(rbp_c, lim), esp_lim) : {XW.U64.le_u(_, Iv.SlotAddr(rbp_c, lim)) == True{} : Bool};
         w64.le.refl(Iv.SlotAddr(rbp_c, lim)))
      +hsp_lt_bp: {XW.U64.lt_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), XE.Regs.get(rs, 5)) == True{} : Bool} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {XW.U64.lt_u(Word.sub(64n, _, XW.U64.from_nat(8n)), XE.Regs.get(rs, 5)) == True{} : Bool};
         %Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {XW.U64.lt_u(Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), _) == True{} : Bool};
         XMm.cmp.trans.le_lt(64n, Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), Iv.SlotAddr(rbp_c, 1), rbp_c,
           sp1.le_slot1(rbp_c, rsp_c, ctx_c, hhi_c81, ersp_c, hlt_c), slot_addr1.lt_self(rbp_c, hhi_c81, hle_c)))
      +bs_rest = Xe.Code.bytes(rest, ctx_c, 0, SimWorld.n(sw), tail_bs)
      +hc_app: Mc.CodeSpan(K.app(Word(8n), Ca.Jump.bs(f, k, base, ctx_c, SimWorld.n(sw)), bs_rest), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)) =
        (%Ca.jump.code_bytes_eq(f, k, base, ctx_c, SimWorld.n(sw), bs_rest) : Mc.CodeSpan(_, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)); hc_all)
      +hc_j_e = sim.code_span.to_env(sw, e, xb, ws, Ca.Jump.bs(f, k, base, ctx_c, SimWorld.n(sw)), XE.Regs.rip(rs), senv,
        Mc.code_span.l(Ca.Jump.bs(f, k, base, ctx_c, SimWorld.n(sw)), bs_rest, SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs), hc_app))
      +p_je = Ca.step.jump_enter(e, rs, xb, bits, f, k, base, ctx_c, SimWorld.n(sw), lim, reg_vs, over_vs, hbase_lt2g, er14_0, er15_0,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : St.Aligned8(_); hal_sp),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {U32.is_ge(St.Hi(_), 28673) == True{} : Bool}; hsp_hi73),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hsp_le),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : St.Aligned8(_); hal_c),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi_c81),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle_c),
        hsp_lt_bp, sim_env.hbss(sw, e, xb, ws, senv), hu_lt, hnc_u, hnc8_u, hle_bss_u, hsp_below, eolen, hsp_ov_fit, hov_fit,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : Ca.SpillArgs(xb, _, Ob.Spill.slot(ctx_c, U32.add(base, 8)), over_vs); hsp_ov),
        erlen, hreg_fit, hsh_fit,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : Ca.ShiftArgs(rs, xb, _, ctx_c, base, 0, reg_vs); hsh_reg),
        sim_env.code_same_env(sw, e, xb, ws, senv), hc_j_e)
      +ew_step2: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
                  Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), args), wc}, ws, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call} =
        (%Equal.sym(Vals(), args, List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k))), eargs) :
          {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
           Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), _), wc}, ws, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call}; ew_step)
      sim.step.jump.enter(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc,
        Ca.JumpFnId(f, SimWorld.n(sw)), k, rsp_c, rbp_c, m, peak0, wl, tw_c, s, code_va, reg_vs, over_vs, args,
        hn_cs, ew_step2, etl0, eapp, hargs_len, erlen, eolen, erlen8, hreg_fit, hov_loc, hov_fit, hargs_t, hr_le8, ho_le_w,
        ht_cal, hfe, hcs_slot, hinv_s, hdepth_le, edepth, hpin, hfs_c, hr8_c, hhi_c, hlt_c, hb_top_c, callers, senv, p_je)

def sim.step.jump.sl(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +f: Nt.Fn, +k: U32, +d: U32, +p: U32, +ps: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(), +wl: List<&2, Ex.Wasm.Label>,
  +stk: Vals(), +locs: Vals(), +vs: List<&2, Bool>, +vs_rest: List<&2, Bool>,
  +tw_c: Bool, +t_u: U32, +b_low: Bool,
  +hn_cs: {Nat.is_le(f_rem, n_cs) == True{} : Bool},
  +ewf: {wf0 == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.jump{f, k}, rest}, SimWorld.n(sw)), Nil{}), wl, 1n, stk, locs} : Ex.Wasm.Frame},
  +elj: {Lo.Low.jump(f, SimWorld.n(sw)) == C.As.tail{b_low, Ca.JumpFnId(f, SimWorld.n(sw))} : C.As},
  +et_u: {List.get(&2, U32, F.Fns.types(Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw))), U32.to_nat(Ca.JumpFnId(f, SimWorld.n(sw)))) == Some{t_u} : Maybe<&2, U32>},
  +ht_u: {V.Cn.type(SimWorld.cn(sw), t_u) == Some{It.Ty{U32.to_nat(k), tw_c}} : Maybe<&2, It.Ty>},
  +hpops: {V.Pops(U32.to_nat(k), tw_c, vs) == Some{vs_rest} : Maybe<&2, List<&2, Bool>>},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hnc_c: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hpk_c: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.jump{f, k}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +hc_all: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.jump{f, k}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  callers: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  +senv: SimEnv<sw, e, xb, ws>,
  sl: SlotLookup<sw, e, xb, Ca.JumpFnId(f, SimWorld.n(sw))>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  match sl:
    case SlotLookup{+s, +code_va, _, +efn, +et_fn, hfe, _, hcs_slot, hinv_s, hu_lt, hnc_u, hnc8_u, _, hle_bss_u, _}:
      +u = Ca.JumpFnId(f, SimWorld.n(sw))
      +et_eq: {t_u == Wd.Body.t(Sl.Slot.body(s)) : U32} =
        K.some.inj(U32, t_u, Wd.Body.t(Sl.Slot.body(s)), Equal.trans(Maybe<&2, U32>, Some{t_u}, List.get(&2, U32, F.Fns.types(Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw))), U32.to_nat(u)), Some{Wd.Body.t(Sl.Slot.body(s))},
          Equal.sym(Maybe<&2, U32>, List.get(&2, U32, F.Fns.types(Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw))), U32.to_nat(u)), Some{t_u}, et_u), et_fn))
      +ht_cal: {V.Cn.type(SimWorld.cn(sw), Wd.Body.t(Sl.Slot.body(s))) == Some{It.Ty{U32.to_nat(k), tw_c}} : Maybe<&2, It.Ty>} =
        (%et_eq : {V.Cn.type(SimWorld.cn(sw), _) == Some{It.Ty{U32.to_nat(k), tw_c}} : Maybe<&2, It.Ty>}; ht_u)
      +hw = sim_env.hw(sw, e, xb, ws, senv)
      +ht_get: {List.get(&2, It.Ty, Mp.Types(SimWorld.w(sw)), U32.to_nat(t_u)) == Some{It.Ty{U32.to_nat(k), tw_c}} : Maybe<&2, It.Ty>} =
        Equal.trans(Maybe<&2, It.Ty>, List.get(&2, It.Ty, Mp.Types(SimWorld.w(sw)), U32.to_nat(t_u)), Vd.Wasm.at(It.Ty, Mp.Types(SimWorld.w(sw)), t_u), Some{It.Ty{U32.to_nat(k), tw_c}},
          Equal.sym(Maybe<&2, It.Ty>, Vd.Wasm.at(It.Ty, Mp.Types(SimWorld.w(sw)), t_u), List.get(&2, It.Ty, Mp.Types(SimWorld.w(sw)), U32.to_nat(t_u)), vat.get(It.Ty, Mp.Types(SimWorld.w(sw)), t_u)), ht_u)
      +hmp = mp_types.get(SimWorld.w(sw), t_u, U32.to_nat(k), tw_c, hw, ht_get)
      +hk_le_w: {Nat.is_le(U32.to_nat(k), 2n+SimWorld.w(sw)) == True{} : Bool} =
        K.p2.fst({Nat.is_le(U32.to_nat(k), 2n+SimWorld.w(sw)) == True{} : Bool}, {U32.is_lt(Ob.Body.arity(t_u), 4294967295) == True{} : Bool},
          K.p2.snd({U32.to_nat(k) == U32.to_nat(Ob.Body.arity(t_u)) : Nat},
            K.P2({Nat.is_le(U32.to_nat(k), 2n+SimWorld.w(sw)) == True{} : Bool}, {U32.is_lt(Ob.Body.arity(t_u), 4294967295) == True{} : Bool}),
            K.p2.snd({Nat.is_lt(U32.to_nat(t_u), 2n+SimWorld.w(sw)) == True{} : Bool},
              K.P2({U32.to_nat(k) == U32.to_nat(Ob.Body.arity(t_u)) : Nat},
              K.P2({Nat.is_le(U32.to_nat(k), 2n+SimWorld.w(sw)) == True{} : Bool}, {U32.is_lt(Ob.Body.arity(t_u), 4294967295) == True{} : Bool})), hmp)))
      +hd_le_pk: {U32.is_le(d, peak0) == True{} : Bool} =
        Op.u32.le.trans(d, p, peak0, hd_le,
          Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{0, p, ps})), peak0, Wd.depth.peak.mono(rest, Ob.Depth{0, p, ps}), hp_le))
      +einv = invoke.step_eq(sw, u, s, True{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, stk, locs, ws, k, tw_c, efn, ht_cal)
      +ewf_c: {wf0 == Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call{u}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})}, wl, 1n, stk, locs} : Ex.Wasm.Frame} =
        (%elj : {wf0 == Ex.Wasm.Frame{C.As.code(Con{_, Lo.Low.code(rest, SimWorld.n(sw))}, Nil{}), wl, 1n, stk, locs} : Ex.Wasm.Frame}; ewf)
      +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
                 Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k)))), wc}, ws, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call} =
        (%Equal.sym(Ex.Wasm.Frame, wf0, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call{u}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})}, wl, 1n, stk, locs}, ewf_c) :
          {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{_, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
           Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k)))), wc}, ws, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call};
         %Equal.sym(Ex.Wasm.Step, Ex.Wasm.step.invoke(SimWorld.fx(sw), Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), u), True{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk, locs, ws),
           Ex.Wasm.Step.tail{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k)))), ws}, einv) :
          {Wm.Wasm.call.stepped(_, wc, List.replicate(Nat, n_cs, 16n), 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st, c)) ==
           Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, U32.to_nat(k)))), wc}, ws, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call}; {==})
      +etl0: {TotalLabels(wf0, wc) == Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)) : Nat} =
        Equal.cong(Ex.Wasm.Frame, Nat, z => TotalLabels(z, wc), wf0, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call{u}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})}, wl, 1n, stk, locs}, ewf_c)
      +pa = prep_args(rs, xb, rbp_c, m, peak0, d, k, tw_c, stk, vs, vs_rest, SimWorld.w(sw), hpops, hnc_c, hlt_c, hpk_c, hd_len, hd_le_pk, hk_le_w, hw, hstk, hst)
      sim.step.jump.pa(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc,
        f, k, d, rsp_c, rbp_c, m, peak0, rest, tail_bs, wl, stk, vs_rest, tw_c, s, code_va,
        hn_cs, ew_step, etl0, ht_cal, hfe, hcs_slot, hinv_s, hu_lt, hnc_u, hnc8_u, hle_bss_u,
        hdepth_le, edepth, hpin, hfs_c, hr8_c, hhi_c, hlt_c, hb_top_c, hc_all, callers, senv, pa)

def sim.step.jump.sig(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +f: Nt.Fn, +k: U32, +d: U32, +p: U32, +ps: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(), +wl: List<&2, Ex.Wasm.Label>,
  +stk: Vals(), +locs: Vals(), +vs: List<&2, Bool>, +vs_rest: List<&2, Bool>,
  +tw_c: Bool, +b_low: Bool,
  +hn_cs: {Nat.is_le(f_rem, n_cs) == True{} : Bool},
  +ewf: {wf0 == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.jump{f, k}, rest}, SimWorld.n(sw)), Nil{}), wl, 1n, stk, locs} : Ex.Wasm.Frame},
  +elj: {Lo.Low.jump(f, SimWorld.n(sw)) == C.As.tail{b_low, Ca.JumpFnId(f, SimWorld.n(sw))} : C.As},
  +hpops: {V.Pops(U32.to_nat(k), tw_c, vs) == Some{vs_rest} : Maybe<&2, List<&2, Bool>>},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hnc_c: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hpk_c: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.jump{f, k}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +hc_all: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.jump{f, k}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  callers: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  +senv: SimEnv<sw, e, xb, ws>,
  psig: Sigma<&2, &2, U32, t =>
    K.P2({U32.is_lt(Ca.JumpFnId(f, SimWorld.n(sw)), SimWorld.nf(sw)) == True{} : Bool},
    K.P2({List.get(&2, U32, F.Fns.types(Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw))), U32.to_nat(Ca.JumpFnId(f, SimWorld.n(sw)))) == Some{t} : Maybe<&2, U32>},
         {V.Cn.type(SimWorld.cn(sw), t) == Some{It.Ty{U32.to_nat(k), tw_c}} : Maybe<&2, It.Ty>}))>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  (+t_u, (+hlt_nf, (+et_u, ht_u))) = psig
  +sl = sim_env.slot_lookup(sw, e, xb, ws, Ca.JumpFnId(f, SimWorld.n(sw)), hlt_nf, senv)
  sim.step.jump.sl(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc,
    f, k, d, p, ps, rsp_c, rbp_c, m, peak0, rest, tail_bs, wl, stk, locs, vs, vs_rest, tw_c, t_u, b_low,
    hn_cs, ewf, elj, et_u, ht_u, hpops, hdepth_le, edepth, hpin, hfs_c, hr8_c, hhi_c, hnc_c, hlt_c, hpk_c, hb_top_c,
    hstk, hst, hd_len, hd_le, hp_le, hc_all, callers, senv, sl)

def sim.step.jump.unpacked(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +f: Nt.Fn, +k: U32, +d: U32, +p: U32, +ps: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(), +wl: List<&2, Ex.Wasm.Label>,
  +stk: Vals(), +locs: Vals(), +vs: List<&2, Bool>, +tw_c: Bool, +b_low: Bool,
  +hn_cs: {Nat.is_le(f_rem, n_cs) == True{} : Bool},
  +ewf: {wf0 == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.jump{f, k}, rest}, SimWorld.n(sw)), Nil{}), wl, 1n, stk, locs} : Ex.Wasm.Frame},
  +elj: {Lo.Low.jump(f, SimWorld.n(sw)) == C.As.tail{b_low, Ca.JumpFnId(f, SimWorld.n(sw))} : C.As},
  +eidx: {Wd.Jump.idx(f, SimWorld.n(sw)) == Ca.JumpFnId(f, SimWorld.n(sw)) : U32},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hnc_c: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hpk_c: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.jump{f, k}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +hca: {Wd.CallArityOk(Con{Em.Instr.jump{f, k}, rest}, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc_all: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.jump{f, k}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  callers: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  +senv: SimEnv<sw, e, xb, ws>,
  ptt: Sigma<&2, &2, Nat, p_nat => Sigma<&2, &2, List<&2, Bool>, vs_r =>
    K.P2({V.Cn.sig(SimWorld.cn(sw), Ca.JumpFnId(f, SimWorld.n(sw))) == Some{It.Ty{p_nat, tw_c}} : Maybe<&2, It.Ty>},
         {V.Pops(p_nat, tw_c, vs) == Some{vs_r} : Maybe<&2, List<&2, Bool>>})>>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  (+p_nat, (+vs_rest, (+esig, hpops0))) = ptt
  +u = Ca.JumpFnId(f, SimWorld.n(sw))
  +har0: {Wd.Ty.arity_eq(V.Cn.sig(SimWorld.cn(sw), Wd.Jump.idx(f, SimWorld.n(sw))), k) == True{} : Bool} =
    K.and.l(Wd.Ty.arity_eq(V.Cn.sig(SimWorld.cn(sw), Wd.Jump.idx(f, SimWorld.n(sw))), k), Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)), hca)
  +har: {Wd.Ty.arity_eq(V.Cn.sig(SimWorld.cn(sw), u), k) == True{} : Bool} =
    (%eidx : {Wd.Ty.arity_eq(V.Cn.sig(SimWorld.cn(sw), _), k) == True{} : Bool}; har0)
  +epk: {p_nat == U32.to_nat(k) : Nat} = ty_arity_eq.eq(V.Cn.sig(SimWorld.cn(sw), u), p_nat, tw_c, k, esig, har)
  +esig_k: {V.Cn.sig(SimWorld.cn(sw), u) == Some{It.Ty{U32.to_nat(k), tw_c}} : Maybe<&2, It.Ty>} =
    (%epk : {V.Cn.sig(SimWorld.cn(sw), u) == Some{It.Ty{_, tw_c}} : Maybe<&2, It.Ty>}; esig)
  +hpops: {V.Pops(U32.to_nat(k), tw_c, vs) == Some{vs_rest} : Maybe<&2, List<&2, Bool>>} =
    (%epk : {V.Pops(_, tw_c, vs) == Some{vs_rest} : Maybe<&2, List<&2, Bool>>}; hpops0)
  +psig = cn_sig.unpack(sw, u, U32.to_nat(k), tw_c, sim_env.hnf27(sw, e, xb, ws, senv), esig_k)
  sim.step.jump.sig(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc,
    f, k, d, p, ps, rsp_c, rbp_c, m, peak0, rest, tail_bs, wl, stk, locs, vs, vs_rest, tw_c, b_low,
    hn_cs, ewf, elj, hpops, hdepth_le, edepth, hpin, hfs_c, hr8_c, hhi_c, hnc_c, hlt_c, hpk_c, hb_top_c,
    hstk, hst, hd_len, hd_le, hp_le, hc_all, callers, senv, psig)

def sim.step.jump.low(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +f: Nt.Fn, +k: U32, +d: U32, +p: U32, +ps: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(), +wl: List<&2, Ex.Wasm.Label>,
  +stk: Vals(), +locs: Vals(), +vs: List<&2, Bool>, +tw_c: Bool, +tout_c: T.Out,
  +hn_cs: {Nat.is_le(f_rem, n_cs) == True{} : Bool},
  +ewf: {wf0 == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.jump{f, k}, rest}, SimWorld.n(sw)), Nil{}), wl, 1n, stk, locs} : Ex.Wasm.Frame},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hnc_c: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hpk_c: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.jump{f, k}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(Con{Em.Instr.jump{f, k}, rest}, SimWorld.n(sw)), SimWorld.cn(sw), tw_c, vs) == Some{tout_c} : Maybe<&2, T.Out>},
  +hca: {Wd.CallArityOk(Con{Em.Instr.jump{f, k}, rest}, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc_all: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.jump{f, k}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  callers: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  +senv: SimEnv<sw, e, xb, ws>,
  plj: Sigma<&2, &2, Bool, b => K.P2({Lo.Low.jump(f, SimWorld.n(sw)) == C.As.tail{b, Ca.JumpFnId(f, SimWorld.n(sw))} : C.As}, {Wd.Jump.idx(f, SimWorld.n(sw)) == Ca.JumpFnId(f, SimWorld.n(sw)) : U32})>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  (+b_low, (+elj, eidx)) = plj
  +htyp_t: {T.As.typed(Con{C.As.tail{b_low, Ca.JumpFnId(f, SimWorld.n(sw))}, Lo.Low.code(rest, SimWorld.n(sw))}, SimWorld.cn(sw), tw_c, vs) == Some{tout_c} : Maybe<&2, T.Out>} =
    (%elj : {T.As.typed(Con{_, Lo.Low.code(rest, SimWorld.n(sw))}, SimWorld.cn(sw), tw_c, vs) == Some{tout_c} : Maybe<&2, T.Out>}; htyp)
  +htt = K.p2.snd({Lo.Low.code(rest, SimWorld.n(sw)) == Nil{} : List<&2, C.As>},
    {T.Tail.typed(V.Cn.sig(SimWorld.cn(sw), Ca.JumpFnId(f, SimWorld.n(sw))), tw_c, vs) == Some{tout_c} : Maybe<&2, T.Out>},
    as_typed.tail_nil(b_low, Ca.JumpFnId(f, SimWorld.n(sw)), Lo.Low.code(rest, SimWorld.n(sw)), SimWorld.cn(sw), tw_c, vs, tout_c, htyp_t))
  +ptt = tail_typed.unpack(V.Cn.sig(SimWorld.cn(sw), Ca.JumpFnId(f, SimWorld.n(sw))), tw_c, vs, tout_c, htt)
  sim.step.jump.unpacked(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc,
    f, k, d, p, ps, rsp_c, rbp_c, m, peak0, rest, tail_bs, wl, stk, locs, vs, tw_c, b_low,
    hn_cs, ewf, elj, eidx, hdepth_le, edepth, hpin, hfs_c, hr8_c, hhi_c, hnc_c, hlt_c, hpk_c, hb_top_c,
    hstk, hst, hd_len, hd_le, hp_le, hca, hc_all, callers, senv, ptt)

def sim.step.jump(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +f: Nt.Fn, +k: U32, +d: U32, +p: U32, +ps: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(), +wl: List<&2, Ex.Wasm.Label>,
  +stk: Vals(), +locs: Vals(), +vs: List<&2, Bool>, +tw_c: Bool, +tout_c: T.Out,
  +hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  +ewf: {wf0 == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.jump{f, k}, rest}, SimWorld.n(sw)), Nil{}), wl, 1n, stk, locs} : Ex.Wasm.Frame},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hnc_c: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hpk_c: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.jump{f, k}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(Con{Em.Instr.jump{f, k}, rest}, SimWorld.n(sw)), SimWorld.cn(sw), tw_c, vs) == Some{tout_c} : Maybe<&2, T.Out>},
  +hca: {Wd.CallArityOk(Con{Em.Instr.jump{f, k}, rest}, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc_all: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.jump{f, k}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  callers: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  +senv: SimEnv<sw, e, xb, ws>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  +hn_cs_f: {Nat.is_le(f_rem, n_cs) == True{} : Bool} =
    K.le.trans(f_rem, 1n+f_rem, n_cs, (%K.add.comm(f_rem, 1n) : {Nat.is_le(f_rem, _) == True{} : Bool}; K.le.add(f_rem, 1n)), hn_cs)
  sim.step.jump.low(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc,
    f, k, d, p, ps, rsp_c, rbp_c, m, peak0, rest, tail_bs, wl, stk, locs, vs, tw_c, tout_c,
    hn_cs_f, ewf, hdepth_le, edepth, hpin, hfs_c, hr8_c, hhi_c, hnc_c, hlt_c, hpk_c, hb_top_c,
    hstk, hst, hd_len, hd_le, hp_le, htyp, hca, hc_all, callers, senv, low.jump.eq(f, SimWorld.n(sw)))

# --- sim.step.goto helpers & implementation ---

def u32.is_zero.false_of_gt0(t: U32, h: {U32.is_lt(0, t) == True{} : Bool}) -> {U32.is_zero(t) == False{} : Bool}:
  match t h:
    case U32{+w} h0: u32.gt.ne(U32{w}, 0, h0)

def arity.of_ge2(+t: U32, +hge2: {U32.is_le(2, t) == True{} : Bool}, +hlt_max: {U32.is_lt(t, 4294967295) == True{} : Bool}) ->
  {Ob.Body.arity(t) == U32.sub(t, 2) : U32}:
  +hne_max: {U32.is_eq(t, 4294967295) == False{} : Bool} = u32.lt.ne(t, 4294967295, hlt_max)
  +h0_lt: {U32.is_lt(0, t) == True{} : Bool} = Op.u32.lt_le_lt(0, 2, t, {==}, hge2)
  +h1_lt: {U32.is_lt(1, t) == True{} : Bool} = Op.u32.lt_le_lt(1, 2, t, {==}, hge2)
  +hne0: {U32.is_zero(t) == False{} : Bool} = u32.is_zero.false_of_gt0(t, h0_lt)
  +hne1: {U32.is_eq(t, 1) == False{} : Bool} = u32.gt.ne(t, 1, h1_lt)
  %Equal.sym(Bool, U32.is_eq(t, 4294967295), False{}, hne_max) :
    {Ob.If.u32(_, u => 4294967295, u => Ob.If.u32(U32.is_zero(t), v => 1, v => Ob.If.u32(U32.is_eq(t, 1), w => 2, w => U32.sub(t, 2)))) == U32.sub(t, 2) : U32}
  %Equal.sym(Bool, U32.is_zero(t), False{}, hne0) :
    {Ob.If.u32(_, v => 1, v => Ob.If.u32(U32.is_eq(t, 1), w => 2, w => U32.sub(t, 2))) == U32.sub(t, 2) : U32}
  %Equal.sym(Bool, U32.is_eq(t, 1), False{}, hne1) :
    {Ob.If.u32(_, w => 2, w => U32.sub(t, 2)) == U32.sub(t, 2) : U32}
  {==}

def fit_idx.of_slot_ok.if(b: Bool, +ctx: Ob.Ctx, +d0: U32, +eb: {U32.is_lt(d0, 8) == b : Bool},
  hok: Bool.pick(Data, b, Unit,
    K.P2({H.carry(Op.Ctx.m(ctx), U32.sub(d0, 8)) == False{} : Bool},
    K.P2({U32.is_lt(U32.add(Op.Ctx.m(ctx), U32.sub(d0, 8)), 4294967295) == True{} : Bool},
         {U32.is_le(Ob.Spill.slot(ctx, d0), Ob.Frame.slots(ctx)) == True{} : Bool}))),
  +hfs_lt: {U32.is_lt(Ob.Frame.slots(ctx), 4294967295) == True{} : Bool}) ->
  Bool.pick(Data, b, Unit, {U32.is_lt(Ob.Spill.slot(ctx, d0), U32.inc(Ob.Frame.slots(ctx))) == True{} : Bool}):
  match b hok:
    case True{} _: Unit{}
    case False{} h0:
      (_, (_, hle)) = h0
      Op.u32.le_lt_lt(Ob.Spill.slot(ctx, d0), Ob.Frame.slots(ctx), U32.inc(Ob.Frame.slots(ctx)), hle, Wd.u32.lt.inc(Ob.Frame.slots(ctx), hfs_lt))

def fit_idx.of_slot_ok(+ctx: Ob.Ctx, +d0: U32, hok: Op.SlotOk(ctx, d0),
  +hfs_lt: {U32.is_lt(Ob.Frame.slots(ctx), 4294967295) == True{} : Bool}) ->
  Bool.pick(Data, U32.is_lt(d0, 8), Unit, {U32.is_lt(Ob.Spill.slot(ctx, d0), U32.inc(Ob.Frame.slots(ctx))) == True{} : Bool}):
  fit_idx.of_slot_ok.if(U32.is_lt(d0, 8), ctx, d0, {==}, hok, hfs_lt)

def fn_valid.type_some(mt: Maybe<&2, It.Ty>, +ls: Maybe<&2, U32>, +xs: List<&2, C.As>, +cn: V.Cn,
  +h: {Mv.Sig.valid(mt, ls, xs, cn) == True{} : Bool}) ->
  Sigma<&2, &2, It.Ty, ty => {mt == Some{ty} : Maybe<&2, It.Ty>}>:
  match mt h:
    case None{} h0: K.ff(Sigma<&2, &2, It.Ty, ty => {None{} == Some{ty} : Maybe<&2, It.Ty>}>, h0)
    case Some{+ty} _: (ty, {==})

def slot_inv.t_lt.ty(+sw: SimWorld, +t: U32, +hw: {Nat.is_le(SimWorld.w(sw), Nt.Fun.limit()) == True{} : Bool},
  ty: It.Ty, ht: {V.Cn.type(SimWorld.cn(sw), t) == Some{ty} : Maybe<&2, It.Ty>}) ->
  {Nat.is_lt(U32.to_nat(t), 2n+SimWorld.w(sw)) == True{} : Bool}:
  match ty ht:
    case It.Ty{+p0, +v0} ht0:
      +eget: {List.get(&2, It.Ty, Mp.Types(SimWorld.w(sw)), U32.to_nat(t)) == Some{It.Ty{p0, v0}} : Maybe<&2, It.Ty>} =
        Equal.trans(Maybe<&2, It.Ty>, List.get(&2, It.Ty, Mp.Types(SimWorld.w(sw)), U32.to_nat(t)), Vd.Wasm.at(It.Ty, Mp.Types(SimWorld.w(sw)), t), Some{It.Ty{p0, v0}},
          Equal.sym(Maybe<&2, It.Ty>, Vd.Wasm.at(It.Ty, Mp.Types(SimWorld.w(sw)), t), List.get(&2, It.Ty, Mp.Types(SimWorld.w(sw)), U32.to_nat(t)), vat.get(It.Ty, Mp.Types(SimWorld.w(sw)), t)), ht0)
      K.p2.fst({Nat.is_lt(U32.to_nat(t), 2n+SimWorld.w(sw)) == True{} : Bool},
        K.P2({p0 == U32.to_nat(Ob.Body.arity(t)) : Nat},
        K.P2({Nat.is_le(p0, 2n+SimWorld.w(sw)) == True{} : Bool}, {U32.is_lt(Ob.Body.arity(t), 4294967295) == True{} : Bool})),
        mp_types.get(SimWorld.w(sw), t, p0, v0, hw, eget))

def slot_inv.t_lt.unpack(+sw: SimWorld, +t: U32, +hw: {Nat.is_le(SimWorld.w(sw), Nt.Fun.limit()) == True{} : Bool},
  p: Sigma<&2, &2, It.Ty, ty => {V.Cn.type(SimWorld.cn(sw), t) == Some{ty} : Maybe<&2, It.Ty>}>) ->
  {Nat.is_lt(U32.to_nat(t), 2n+SimWorld.w(sw)) == True{} : Bool}:
  (+ty, ht) = p
  slot_inv.t_lt.ty(sw, t, hw, ty, ht)

def slot_inv.t_lt.body(+sw: SimWorld, +hw: {Nat.is_le(SimWorld.w(sw), Nt.Fun.limit()) == True{} : Bool}, b: Em.Body,
  +hval: {Mv.Fn.valid(Lo.Low.fn(b, SimWorld.n(sw)), SimWorld.cn(sw)) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(Wd.Body.t(b)), 2n+SimWorld.w(sw)) == True{} : Bool}:
  match b hval:
    case Em.Body{+t, +ls, +xs} hv:
      slot_inv.t_lt.unpack(sw, t, hw, fn_valid.type_some(V.Cn.type(SimWorld.cn(sw), t), ls, Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), hv))

def slot_inv.t_lt(+sw: SimWorld, +hw: {Nat.is_le(SimWorld.w(sw), Nt.Fun.limit()) == True{} : Bool}, s: Sl.Slot,
  hinv: Wd.SlotInv(s, SimWorld.n(sw), SimWorld.cn(sw))) ->
  {Nat.is_lt(U32.to_nat(Wd.Body.t(Sl.Slot.body(s))), 2n+SimWorld.w(sw)) == True{} : Bool}:
  match s hinv:
    case Sl.Slot.empty{} _: {==}
    case Sl.Slot.fun{+d} h0:
      (_, (hv, _)) = h0
      slot_inv.t_lt.body(sw, hw, Sl.Slot.body(Sl.Slot.fun{d}), hv)
    case Sl.Slot.alloc{} h0:
      (_, (hv, _)) = h0
      slot_inv.t_lt.body(sw, hw, Sl.Slot.body(Sl.Slot.alloc{}), hv)
    case Sl.Slot.run{} h0:
      (_, (hv, _)) = h0
      slot_inv.t_lt.body(sw, hw, Sl.Slot.body(Sl.Slot.run{}), hv)
    case Sl.Slot.save{} h0:
      (_, (hv, _)) = h0
      slot_inv.t_lt.body(sw, hw, Sl.Slot.body(Sl.Slot.save{}), hv)
    case Sl.Slot.load{} h0:
      (_, (hv, _)) = h0
      slot_inv.t_lt.body(sw, hw, Sl.Slot.body(Sl.Slot.load{}), hv)

def sim.step.goto.trap_unpack(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>, +bnd: Nat,
  +hbnd_le: {Nat.is_le(1n+bnd, K_step(SimWorld.w(sw))) == True{} : Bool},
  +ew_trap: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
             Wm.Wasm.Call.trap{ws, List.replicate(Nat, n_cs, 16n)} : Wm.Wasm.Call},
  p_tr: Ca.GotoTrapOk(e, rs, xb, bits, bnd)) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  (+k1, (+s_pre, (+hk_le, (+hs1, htr)))) = p_tr
  +h1k: {Nat.is_le(1n+k1, K_step(SimWorld.w(sw))) == True{} : Bool} = K.le.trans(1n+k1, 1n+bnd, K_step(SimWorld.w(sw)), hk_le, hbnd_le)
  SimStep.stop{SimOut.trap{k1, s_pre, ws, List.replicate(Nat, n_cs, 16n), ew_trap, hs1, htr, nat.le.mul_succ(1n+k1, f_rem, K_step(SimWorld.w(sw)), h1k)}}

def sim.step.goto.enter(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +idx: U32, +k: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +wl: List<&2, Ex.Wasm.Label>, +tw_c: Bool, +s: Sl.Slot, +code_va: Word(64n),
  +reg_vs: Vals(), +over_vs: Vals(), +args: Vals(),
  +hn_cs: {Nat.is_le(f_rem, n_cs) == True{} : Bool},
  +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
             Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), args), wc}, ws, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call},
  +etl0: {TotalLabels(wf0, wc) == Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)) : Nat},
  +eapp: {K.app(Sx.Wasm.Value, reg_vs, over_vs) == args : Vals()},
  +hargs_len: {List.length(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, reg_vs, over_vs)) == U32.to_nat(k) : Nat},
  +erlen: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(k, 8)) : Nat},
  +eolen: Bool.pick(Data, U32.is_lt(8, k), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(k, 8)) : Nat}, {over_vs == Nil{} : Vals()}),
  +erlen8: Bool.pick(Data, U32.is_lt(8, k), {U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs)) == 8 : U32}, Unit),
  +hreg_fit: Op.LocalsFit(0, reg_vs, 8),
  +hov_loc: Op.LocalsFit(8, over_vs, 4294967294),
  +hov_fit: Ca.OverFit(128, over_vs),
  +hargs_t: Xs.AllTyped(K.app(Sx.Wasm.Value, reg_vs, over_vs), tw_c),
  +hr_le8: {Nat.is_le(List.length(&2, Sx.Wasm.Value, reg_vs), 8n) == True{} : Bool},
  +ho_le_w: {Nat.is_le(List.length(&2, Sx.Wasm.Value, over_vs), SimWorld.w(sw)) == True{} : Bool},
  +ht_cal: {V.Cn.type(SimWorld.cn(sw), Wd.Body.t(Sl.Slot.body(s))) == Some{It.Ty{U32.to_nat(k), tw_c}} : Maybe<&2, It.Ty>},
  +hfe: Iv.FnEntry(xb, idx, code_va, Lb.Slot.t_out(s)),
  +hcs_slot: Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), code_va),
  +hinv_s: Wd.SlotInv(s, SimWorld.n(sw), SimWorld.cn(sw)),
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  callers: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  senv: SimEnv<sw, e, xb, ws>,
  p_ge: Ca.GotoEnterOk(e, rs, xb, bits, idx, reg_vs, over_vs)) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  (+k1, (+rs_end, (+xb1, (+xb2, (+bits2, (+hk1_ge1, (+hk1_le0, (+hs1, (+erip_end0, (+er4_end0, (+er5_end0, (+er12_end0, (+er13_end0, (+er14_end, (+er15_end, (hreg_end, (+hb1, (+ho2, hov2)))))))))))))))))) = p_ge
  +hk1_le = tail.bound_lift(k1, 20n, List.length(&2, Sx.Wasm.Value, reg_vs), List.length(&2, Sx.Wasm.Value, over_vs), {==}, hk1_le0)
  sim.step.tail_enter_ok(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc,
    idx, k, rsp_c, rbp_c, m, peak0, wl, tw_c, s, code_va, reg_vs, over_vs, args, k1, rs_end, xb1, xb2, bits2,
    hn_cs, ew_step, etl0, eapp, hargs_len, erlen, eolen, erlen8, hreg_fit, hov_loc, hov_fit, hargs_t, hr_le8, ho_le_w,
    ht_cal, hfe, hcs_slot, hinv_s, hdepth_le, edepth, hpin, hfs_c, hr8_c, hhi_c, hlt_c, hb_top_c,
    hk1_ge1, hk1_le, hs1, erip_end0, er4_end0, er5_end0, er12_end0, er13_end0, er14_end, er15_end, hreg_end, hb1, ho2, hov2,
    callers, senv)

def sim.step.goto.checked(ar_ok: Bool,
  +sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +t: U32, +d: U32, +idx: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +wl: List<&2, Ex.Wasm.Label>, +stk_u: Vals(), +locs: Vals(),
  +tw_c: Bool, +s: Sl.Slot, +code_va: Word(64n),
  +reg_vs: Vals(), +over_vs: Vals(), +args: Vals(),
  +ear_ok: {U32.is_eq(Lb.Slot.t_out(s), t) == ar_ok : Bool},
  +hn_cs: {Nat.is_le(f_rem, n_cs) == True{} : Bool},
  +ewf: {wf0 == Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call_indirect{0, t}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})}, wl, 1n, Con{Sx.Wasm.Value.i32{idx}, stk_u}, locs} : Ex.Wasm.Frame},
  +etl0: {TotalLabels(wf0, wc) == Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)) : Nat},
  +eargs: {args == List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk_u, U32.to_nat(U32.sub(t, 2)))) : Vals()},
  +eapp: {K.app(Sx.Wasm.Value, reg_vs, over_vs) == args : Vals()},
  +hargs_len: {List.length(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, reg_vs, over_vs)) == U32.to_nat(U32.sub(t, 2)) : Nat},
  +erlen: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(U32.sub(t, 2), 8)) : Nat},
  +eolen: Bool.pick(Data, U32.is_lt(8, U32.sub(t, 2)), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(U32.sub(t, 2), 8)) : Nat}, {over_vs == Nil{} : Vals()}),
  +erlen8: Bool.pick(Data, U32.is_lt(8, U32.sub(t, 2)), {U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs)) == 8 : U32}, Unit),
  +hreg_fit: Op.LocalsFit(0, reg_vs, 8),
  +hov_loc: Op.LocalsFit(8, over_vs, 4294967294),
  +hov_fit: Ca.OverFit(128, over_vs),
  +hargs_t: Xs.AllTyped(K.app(Sx.Wasm.Value, reg_vs, over_vs), tw_c),
  +hsh_reg: Ca.ShiftArgs(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 0, reg_vs),
  +hsh_fit: Ca.ShiftSpillFit(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 0, reg_vs, U32.inc(Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(peak0)}))),
  +hsp_ov: Ca.SpillArgs(xb, rbp_c, Ob.Spill.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.add(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 8)), over_vs),
  +hsp_ov_fit: Op.LocalsFit(Ob.Spill.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.add(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 8)), over_vs, U32.inc(Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(peak0)}))),
  +hr_le8: {Nat.is_le(List.length(&2, Sx.Wasm.Value, reg_vs), 8n) == True{} : Bool},
  +ho_le_w: {Nat.is_le(List.length(&2, Sx.Wasm.Value, over_vs), SimWorld.w(sw)) == True{} : Bool},
  +hbase_lt2g: {U32.is_lt(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 2147483648) == True{} : Bool},
  +ht_t: {V.Cn.type(SimWorld.cn(sw), t) == Some{It.Ty{U32.to_nat(U32.sub(t, 2)), tw_c}} : Maybe<&2, It.Ty>},
  +ht_lt_w: {Nat.is_lt(U32.to_nat(t), 2n+SimWorld.w(sw)) == True{} : Bool},
  +ht_lt2g: {U32.is_lt(t, 2147483648) == True{} : Bool},
  +eidx: {Iv.SlotVal(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1)) == H.W64(0, idx) : Word(64n)},
  +hfit_idx: Bool.pick(Data, U32.is_lt(U32.sub(d, 1), 8), Unit, {U32.is_lt(Ob.Spill.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1)), U32.inc(Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(peak0)}))) == True{} : Bool}),
  +hlt_nf: {U32.is_lt(idx, SimWorld.nf(sw)) == True{} : Bool},
  +efn: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), idx) == Some{F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), SimWorld.n(sw)))} : Maybe<&2, Sx.Wasm.Func>},
  +hfe: Iv.FnEntry(xb, idx, code_va, Lb.Slot.t_out(s)),
  +et_out: {Lb.Slot.t_out(s) == Wd.Body.t(Sl.Slot.body(s)) : U32},
  +hcs_slot: Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), code_va),
  +hinv_s: Wd.SlotInv(s, SimWorld.n(sw), SimWorld.cn(sw)),
  +hidx_lt: {U32.is_lt(idx, 268435456) == True{} : Bool},
  +hnc_i: {H.carry(1048576, U32.shln(idx, 4n)) == False{} : Bool},
  +hnc8_i: {H.carry(U32.add(1048576, U32.shln(idx, 4n)), 8) == False{} : Bool},
  +hnc16_i: {H.carry(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), 8) == False{} : Bool},
  +hle_bss16: {U32.is_le(U32.add(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), 8), Mc.Env.bss(e)) == True{} : Bool},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hc_goto_e: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.goto(t, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, o), Xe.pure.goto(t, Ob.Ctx{m, Ob.Spills.of(peak0)}, d)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  callers: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  +senv: SimEnv<sw, e, xb, ws>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  match ar_ok ear_ok:
    case False{} ear_f:
      +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +er4_0 = pin.r4(rs, rsp_c, rbp_c, hpin)
      +er5_0 = pin.r5(rs, rsp_c, rbp_c, hpin)
      +er14_0 = pin.r14(rs, rsp_c, rbp_c, hpin)
      +er15_0 = pin.r15(rs, rsp_c, rbp_c, hpin)
      +hal_c = fs.al(rbp_c, rsp_c, ctx_c, hfs_c)
      +hhi_c81 = fs.hi(rbp_c, rsp_c, ctx_c, hfs_c)
      +hle_c = fs.le(rbp_c, rsp_c, ctx_c, hfs_c)
      +ersp_c = fs.eq(rbp_c, rsp_c, ctx_c, hfs_c)
      +hsp_hi73 = rsp_hi73.of_frame(rbp_c, rsp_c, ctx_c, List.length(&2, Ex.Wasm.Frame, wc), hhi_c, hdepth_le, ersp_c)
      +hsp_le: {XW.U64.le_u(rsp_c, XEl.Stack.rsp()) == True{} : Bool} =
        Iv.cmp.trans.le(64n, rsp_c, rbp_c, XEl.Stack.rsp(),
          (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c) : {XW.U64.le_u(_, rbp_c) == True{} : Bool}; Op.slot_addr.le_rbp(rbp_c, Ob.Frame.slots(ctx_c), hhi_c81)), hle_c)
      +hal_sp: St.Aligned8(rsp_c) = (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c) : St.Aligned8(_); Iv.slot_addr.aligned8(rbp_c, Ob.Frame.slots(ctx_c), hal_c))
      +lim = U32.inc(Ob.Frame.slots(ctx_c))
      +hfs_lt: {U32.is_lt(Ob.Frame.slots(ctx_c), 4294967295) == True{} : Bool} =
        K.p2.snd({U32.is_le(U32.add(m, Ob.Spills.of(peak0)), Ob.Frame.slots(ctx_c)) == True{} : Bool}, {U32.is_lt(Ob.Frame.slots(ctx_c), 4294967295) == True{} : Bool}, Op.frame_slots.bounds(ctx_c, hlt_c))
      +esp_lim: {Word.sub(64n, rsp_c, XW.U64.from_nat(8n)) == Iv.SlotAddr(rbp_c, lim) : Word(64n)} =
        Equal.trans(Word(64n), Word.sub(64n, rsp_c, H.W64(0, 8)), Word.sub(64n, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), H.W64(0, 8)), Iv.SlotAddr(rbp_c, lim),
          Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, H.W64(0, 8)), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c),
          Op.slot_addr.sub8(rbp_c, Ob.Frame.slots(ctx_c), hhi_c81, hfs_lt))
      +hsp_below: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {XW.U64.le_u(Word.sub(64n, _, XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool};
         %Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {XW.U64.le_u(Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), Iv.SlotAddr(_, lim)) == True{} : Bool};
         %Equal.sym(Word(64n), Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), Iv.SlotAddr(rbp_c, lim), esp_lim) : {XW.U64.le_u(_, Iv.SlotAddr(rbp_c, lim)) == True{} : Bool};
         w64.le.refl(Iv.SlotAddr(rbp_c, lim)))
      +p_tr = Ca.step.goto_enter.bad_arity(e, rs, xb, bits, t, ctx_c, d, lim, idx, SimWorld.nf(sw), Lb.Slot.t_out(s), reg_vs, over_vs,
        ht_lt2g, hbase_lt2g, er14_0, er15_0,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : St.Aligned8(_); hal_sp),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {U32.is_ge(St.Hi(_), 28673) == True{} : Bool}; hsp_hi73),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hsp_le),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : St.Aligned8(_); hal_c),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi_c81),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle_c),
        sim_env.hbss(sw, e, xb, ws, senv), hsp_below,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {Iv.SlotVal(rs, xb, _, ctx_c, U32.sub(d, 1)) == H.W64(0, idx) : Word(64n)}; eidx),
        hfit_idx, sim_env.nf_mem(sw, e, xb, ws, senv), hlt_nf, hidx_lt, hnc_i, hnc8_i, hnc16_i, hle_bss16,
        fn_entry.tag(xb, idx, code_va, Lb.Slot.t_out(s), hfe), ear_f, eolen, hsp_ov_fit, hov_fit,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : Ca.SpillArgs(xb, _, Ob.Spill.slot(ctx_c, U32.add(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 8)), over_vs); hsp_ov),
        erlen, hreg_fit, hsh_fit,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : Ca.ShiftArgs(rs, xb, _, ctx_c, U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 0, reg_vs); hsh_reg),
        sim_env.code_same_env(sw, e, xb, ws, senv), hc_goto_e)
      +b = Sl.Slot.body(s)
      +etab_ent = table.entry.ok(List.length(&2, Sl.Slot, SimWorld.ss(sw)), idx, sim_env.hnf27(sw, e, xb, ws, senv), hlt_nf)
      +hs_lt: {Nat.is_lt(U32.to_nat(Wd.Body.t(b)), 2n+SimWorld.w(sw)) == True{} : Bool} = slot_inv.t_lt(sw, sim_env.hw(sw, e, xb, ws, senv), s, hinv_s)
      +esame_f: {Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(SimWorld.fx(sw)), Wd.Body.t(b), t) == False{} : Bool} =
        (%Equal.sym(List<&2, U32>, Ex.Wasm.Fixed.canon(SimWorld.fx(sw)), Ar.Count(2n+SimWorld.w(sw), 0n), SimWorld.efx_canon(sw)) :
          {Ex.Wasm.is_same(_, Wd.Body.t(b), t) == False{} : Bool};
         Equal.trans(Bool, Ex.Wasm.is_same(Ar.Count(2n+SimWorld.w(sw), 0n), Wd.Body.t(b), t), U32.is_eq(Wd.Body.t(b), t), False{},
           canon.same(SimWorld.w(sw), Wd.Body.t(b), t, hs_lt, ht_lt_w),
           (%et_out : {U32.is_eq(_, t) == False{} : Bool}; ear_f)))
      +efn2: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), idx) ==
              Some{Sx.Wasm.Func{Wd.Body.t(b), F.Locals.types(Wd.Body.ls(b)), C.As.code(Lo.Low.code(Wd.Body.xs(b), SimWorld.n(sw)), Nil{})}} : Maybe<&2, Sx.Wasm.Func>} =
        Equal.trans(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), idx),
          Some{F.Fn.func(Lo.Low.fn(b, SimWorld.n(sw)))},
          Some{Sx.Wasm.Func{Wd.Body.t(b), F.Locals.types(Wd.Body.ls(b)), C.As.code(Lo.Low.code(Wd.Body.xs(b), SimWorld.n(sw)), Nil{})}},
          efn, Equal.cong(Sx.Wasm.Func, Maybe<&2, Sx.Wasm.Func>, z => Some{z}, F.Fn.func(Lo.Low.fn(b, SimWorld.n(sw))),
            Sx.Wasm.Func{Wd.Body.t(b), F.Locals.types(Wd.Body.ls(b)), C.As.code(Lo.Low.code(Wd.Body.xs(b), SimWorld.n(sw)), Nil{})}, body.func_eq(b, SimWorld.n(sw))))
      +ew_trap: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
                 Wm.Wasm.Call.trap{ws, List.replicate(Nat, n_cs, 16n)} : Wm.Wasm.Call} =
        (%Equal.sym(Ex.Wasm.Frame, wf0, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call_indirect{0, t}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})}, wl, 1n, Con{Sx.Wasm.Value.i32{idx}, stk_u}, locs}, ewf) :
          {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{_, wc}, ws, List.replicate(Nat, n_cs, 16n)) == Wm.Wasm.Call.trap{ws, List.replicate(Nat, n_cs, 16n)} : Wm.Wasm.Call};
         %Equal.sym(Maybe<&2, Ex.Wasm.Tab>, Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(ws), 0), Some{Tb.Table(List.length(&2, Sl.Slot, SimWorld.ss(sw)))}, sim_env.tab_at0(sw, e, xb, ws, senv)) :
          {Wm.Wasm.call.stepped(Ex.Wasm.step.indirect(SimWorld.fx(sw), Ex.Wasm.table.entry(_, Ex.Wasm.addr(Sx.Wasm.Value.i32{idx})), t, True{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk_u, locs, ws), wc, List.replicate(Nat, n_cs, 16n), 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st, c)) == Wm.Wasm.Call.trap{ws, List.replicate(Nat, n_cs, 16n)} : Wm.Wasm.Call};
         %Equal.sym(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.table.entry(Some{Tb.Table(List.length(&2, Sl.Slot, SimWorld.ss(sw)))}, Ex.Wasm.addr(Sx.Wasm.Value.i32{idx})), Some{Sx.Wasm.Value.func{idx}}, etab_ent) :
          {Wm.Wasm.call.stepped(Ex.Wasm.step.indirect(SimWorld.fx(sw), _, t, True{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk_u, locs, ws), wc, List.replicate(Nat, n_cs, 16n), 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st, c)) == Wm.Wasm.Call.trap{ws, List.replicate(Nat, n_cs, 16n)} : Wm.Wasm.Call};
         %Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), idx), Some{Sx.Wasm.Func{Wd.Body.t(b), F.Locals.types(Wd.Body.ls(b)), C.As.code(Lo.Low.code(Wd.Body.xs(b), SimWorld.n(sw)), Nil{})}}, efn2) :
          {Wm.Wasm.call.stepped(Ex.Wasm.step.checked(SimWorld.fx(sw), _, t, True{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk_u, locs, ws), wc, List.replicate(Nat, n_cs, 16n), 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st, c)) == Wm.Wasm.Call.trap{ws, List.replicate(Nat, n_cs, 16n)} : Wm.Wasm.Call};
         %Equal.sym(Bool, Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(SimWorld.fx(sw)), Wd.Body.t(b), t), False{}, esame_f) :
          {Wm.Wasm.call.stepped(Ex.Wasm.step.checked.if(_, ws, s2 => Ex.Wasm.step.invoke.of(Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(SimWorld.fx(sw)), Wd.Body.t(b)), F.Locals.types(Wd.Body.ls(b)), C.As.code(Lo.Low.code(Wd.Body.xs(b), SimWorld.n(sw)), Nil{}), True{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk_u, locs, s2)), wc, List.replicate(Nat, n_cs, 16n), 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st, c)) == Wm.Wasm.Call.trap{ws, List.replicate(Nat, n_cs, 16n)} : Wm.Wasm.Call}; {==})
      +bnd = Nat.add(20n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))
      +hbnd_le: {Nat.is_le(1n+bnd, K_step(SimWorld.w(sw))) == True{} : Bool} =
        call_stop_steps.le_k_step(bnd, 20n, List.length(&2, Sx.Wasm.Value, reg_vs), List.length(&2, Sx.Wasm.Value, over_vs), SimWorld.w(sw), {==}, hr_le8, ho_le_w, K.le.refl(bnd))
      sim.step.goto.trap_unpack(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc, bnd, hbnd_le, ew_trap, p_tr)
    case True{} ear_t:
      +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +er4_0 = pin.r4(rs, rsp_c, rbp_c, hpin)
      +er5_0 = pin.r5(rs, rsp_c, rbp_c, hpin)
      +er14_0 = pin.r14(rs, rsp_c, rbp_c, hpin)
      +er15_0 = pin.r15(rs, rsp_c, rbp_c, hpin)
      +hal_c = fs.al(rbp_c, rsp_c, ctx_c, hfs_c)
      +hhi_c81 = fs.hi(rbp_c, rsp_c, ctx_c, hfs_c)
      +hle_c = fs.le(rbp_c, rsp_c, ctx_c, hfs_c)
      +ersp_c = fs.eq(rbp_c, rsp_c, ctx_c, hfs_c)
      +hsp_hi73 = rsp_hi73.of_frame(rbp_c, rsp_c, ctx_c, List.length(&2, Ex.Wasm.Frame, wc), hhi_c, hdepth_le, ersp_c)
      +hsp_le: {XW.U64.le_u(rsp_c, XEl.Stack.rsp()) == True{} : Bool} =
        Iv.cmp.trans.le(64n, rsp_c, rbp_c, XEl.Stack.rsp(),
          (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c) : {XW.U64.le_u(_, rbp_c) == True{} : Bool}; Op.slot_addr.le_rbp(rbp_c, Ob.Frame.slots(ctx_c), hhi_c81)), hle_c)
      +hal_sp: St.Aligned8(rsp_c) = (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c) : St.Aligned8(_); Iv.slot_addr.aligned8(rbp_c, Ob.Frame.slots(ctx_c), hal_c))
      +lim = U32.inc(Ob.Frame.slots(ctx_c))
      +hfs_lt: {U32.is_lt(Ob.Frame.slots(ctx_c), 4294967295) == True{} : Bool} =
        K.p2.snd({U32.is_le(U32.add(m, Ob.Spills.of(peak0)), Ob.Frame.slots(ctx_c)) == True{} : Bool}, {U32.is_lt(Ob.Frame.slots(ctx_c), 4294967295) == True{} : Bool}, Op.frame_slots.bounds(ctx_c, hlt_c))
      +esp_lim: {Word.sub(64n, rsp_c, XW.U64.from_nat(8n)) == Iv.SlotAddr(rbp_c, lim) : Word(64n)} =
        Equal.trans(Word(64n), Word.sub(64n, rsp_c, H.W64(0, 8)), Word.sub(64n, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), H.W64(0, 8)), Iv.SlotAddr(rbp_c, lim),
          Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, H.W64(0, 8)), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c),
          Op.slot_addr.sub8(rbp_c, Ob.Frame.slots(ctx_c), hhi_c81, hfs_lt))
      +hsp_below: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {XW.U64.le_u(Word.sub(64n, _, XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool};
         %Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {XW.U64.le_u(Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), Iv.SlotAddr(_, lim)) == True{} : Bool};
         %Equal.sym(Word(64n), Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), Iv.SlotAddr(rbp_c, lim), esp_lim) : {XW.U64.le_u(_, Iv.SlotAddr(rbp_c, lim)) == True{} : Bool};
         w64.le.refl(Iv.SlotAddr(rbp_c, lim)))
      +hsp_lt_bp: {XW.U64.lt_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), XE.Regs.get(rs, 5)) == True{} : Bool} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {XW.U64.lt_u(Word.sub(64n, _, XW.U64.from_nat(8n)), XE.Regs.get(rs, 5)) == True{} : Bool};
         %Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {XW.U64.lt_u(Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), _) == True{} : Bool};
         XMm.cmp.trans.le_lt(64n, Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), Iv.SlotAddr(rbp_c, 1), rbp_c,
           sp1.le_slot1(rbp_c, rsp_c, ctx_c, hhi_c81, ersp_c, hlt_c), slot_addr1.lt_self(rbp_c, hhi_c81, hle_c)))
      +et_out_eq: {Lb.Slot.t_out(s) == t : U32} = Q.eq.of(Lb.Slot.t_out(s), t, ear_t)
      +eb = Sl.Slot.body(s)
      +ebt_eq: {Wd.Body.t(eb) == t : U32} = Equal.trans(U32, Wd.Body.t(eb), Lb.Slot.t_out(s), t, Equal.sym(U32, Lb.Slot.t_out(s), Wd.Body.t(eb), et_out), et_out_eq)
      +ht_cal: {V.Cn.type(SimWorld.cn(sw), Wd.Body.t(eb)) == Some{It.Ty{U32.to_nat(U32.sub(t, 2)), tw_c}} : Maybe<&2, It.Ty>} =
        (%Equal.sym(U32, Wd.Body.t(eb), t, ebt_eq) : {V.Cn.type(SimWorld.cn(sw), _) == Some{It.Ty{U32.to_nat(U32.sub(t, 2)), tw_c}} : Maybe<&2, It.Ty>}; ht_t)
      +ear_t_mem: {St.Bytes.load64(xb, H.W64(256, U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8))) == H.W64(0, t) : Word(64n)} =
        (%et_out_eq : {St.Bytes.load64(xb, H.W64(256, U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8))) == H.W64(0, _) : Word(64n)}; fn_entry.tag(xb, idx, code_va, Lb.Slot.t_out(s), hfe))
      +p_ge = Ca.step.goto_enter.ok(e, rs, xb, bits, t, ctx_c, d, lim, idx, SimWorld.nf(sw), reg_vs, over_vs,
        ht_lt2g, hbase_lt2g, er14_0, er15_0,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : St.Aligned8(_); hal_sp),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {U32.is_ge(St.Hi(_), 28673) == True{} : Bool}; hsp_hi73),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hsp_le),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : St.Aligned8(_); hal_c),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi_c81),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle_c),
        hsp_lt_bp, sim_env.hbss(sw, e, xb, ws, senv), hsp_below,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {Iv.SlotVal(rs, xb, _, ctx_c, U32.sub(d, 1)) == H.W64(0, idx) : Word(64n)}; eidx),
        hfit_idx, sim_env.nf_mem(sw, e, xb, ws, senv), hlt_nf, hidx_lt, hnc_i, hnc8_i, hnc16_i, hle_bss16,
        ear_t_mem, eolen, hsp_ov_fit, hov_fit,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : Ca.SpillArgs(xb, _, Ob.Spill.slot(ctx_c, U32.add(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 8)), over_vs); hsp_ov),
        erlen, hreg_fit, hsh_fit,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : Ca.ShiftArgs(rs, xb, _, ctx_c, U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 0, reg_vs); hsh_reg),
        sim_env.code_same_env(sw, e, xb, ws, senv), hc_goto_e)
      +etab_ent = table.entry.ok(List.length(&2, Sl.Slot, SimWorld.ss(sw)), idx, sim_env.hnf27(sw, e, xb, ws, senv), hlt_nf)
      +esame_t: {Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(SimWorld.fx(sw)), Wd.Body.t(eb), t) == True{} : Bool} =
        (%Equal.sym(List<&2, U32>, Ex.Wasm.Fixed.canon(SimWorld.fx(sw)), Ar.Count(2n+SimWorld.w(sw), 0n), SimWorld.efx_canon(sw)) :
          {Ex.Wasm.is_same(_, Wd.Body.t(eb), t) == True{} : Bool};
         Equal.trans(Bool, Ex.Wasm.is_same(Ar.Count(2n+SimWorld.w(sw), 0n), Wd.Body.t(eb), t), U32.is_eq(Wd.Body.t(eb), t), True{},
           canon.same(SimWorld.w(sw), Wd.Body.t(eb), t, (%Equal.sym(U32, Wd.Body.t(eb), t, ebt_eq) : {Nat.is_lt(U32.to_nat(_), 2n+SimWorld.w(sw)) == True{} : Bool}; ht_lt_w), ht_lt_w),
           (%et_out : {U32.is_eq(_, t) == True{} : Bool}; ear_t)))
      +efn2: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), idx) ==
              Some{Sx.Wasm.Func{Wd.Body.t(eb), F.Locals.types(Wd.Body.ls(eb)), C.As.code(Lo.Low.code(Wd.Body.xs(eb), SimWorld.n(sw)), Nil{})}} : Maybe<&2, Sx.Wasm.Func>} =
        Equal.trans(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), idx),
          Some{F.Fn.func(Lo.Low.fn(eb, SimWorld.n(sw)))},
          Some{Sx.Wasm.Func{Wd.Body.t(eb), F.Locals.types(Wd.Body.ls(eb)), C.As.code(Lo.Low.code(Wd.Body.xs(eb), SimWorld.n(sw)), Nil{})}},
          efn, Equal.cong(Sx.Wasm.Func, Maybe<&2, Sx.Wasm.Func>, z => Some{z}, F.Fn.func(Lo.Low.fn(eb, SimWorld.n(sw))),
            Sx.Wasm.Func{Wd.Body.t(eb), F.Locals.types(Wd.Body.ls(eb)), C.As.code(Lo.Low.code(Wd.Body.xs(eb), SimWorld.n(sw)), Nil{})}, body.func_eq(eb, SimWorld.n(sw))))
      +einv_of: {Ex.Wasm.step.invoke.of(Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(SimWorld.fx(sw)), Wd.Body.t(eb)), F.Locals.types(Wd.Body.ls(eb)),
                  C.As.code(Lo.Low.code(Wd.Body.xs(eb), SimWorld.n(sw)), Nil{}), True{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk_u, locs, ws) ==
                 Ex.Wasm.Step.tail{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk_u, U32.to_nat(U32.sub(t, 2))))), ws} : Ex.Wasm.Step} =
        (%efn2 : {Ex.Wasm.step.invoke(SimWorld.fx(sw), _, True{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk_u, locs, ws) ==
                  Ex.Wasm.Step.tail{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk_u, U32.to_nat(U32.sub(t, 2))))), ws} : Ex.Wasm.Step};
         invoke.step_eq(sw, idx, s, True{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, stk_u, locs, ws, U32.sub(t, 2), tw_c, efn, ht_cal))
      +ew_step0: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
                  Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk_u, U32.to_nat(U32.sub(t, 2))))), wc}, ws, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call} =
        (%Equal.sym(Ex.Wasm.Frame, wf0, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call_indirect{0, t}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})}, wl, 1n, Con{Sx.Wasm.Value.i32{idx}, stk_u}, locs}, ewf) :
          {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{_, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
           Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk_u, U32.to_nat(U32.sub(t, 2))))), wc}, ws, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call};
         %Equal.sym(Maybe<&2, Ex.Wasm.Tab>, Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(ws), 0), Some{Tb.Table(List.length(&2, Sl.Slot, SimWorld.ss(sw)))}, sim_env.tab_at0(sw, e, xb, ws, senv)) :
          {Wm.Wasm.call.stepped(Ex.Wasm.step.indirect(SimWorld.fx(sw), Ex.Wasm.table.entry(_, Ex.Wasm.addr(Sx.Wasm.Value.i32{idx})), t, True{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk_u, locs, ws), wc, List.replicate(Nat, n_cs, 16n), 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st, c)) ==
           Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk_u, U32.to_nat(U32.sub(t, 2))))), wc}, ws, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call};
         %Equal.sym(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.table.entry(Some{Tb.Table(List.length(&2, Sl.Slot, SimWorld.ss(sw)))}, Ex.Wasm.addr(Sx.Wasm.Value.i32{idx})), Some{Sx.Wasm.Value.func{idx}}, etab_ent) :
          {Wm.Wasm.call.stepped(Ex.Wasm.step.indirect(SimWorld.fx(sw), _, t, True{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk_u, locs, ws), wc, List.replicate(Nat, n_cs, 16n), 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st, c)) ==
           Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk_u, U32.to_nat(U32.sub(t, 2))))), wc}, ws, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call};
         %Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), idx), Some{Sx.Wasm.Func{Wd.Body.t(eb), F.Locals.types(Wd.Body.ls(eb)), C.As.code(Lo.Low.code(Wd.Body.xs(eb), SimWorld.n(sw)), Nil{})}}, efn2) :
          {Wm.Wasm.call.stepped(Ex.Wasm.step.checked(SimWorld.fx(sw), _, t, True{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk_u, locs, ws), wc, List.replicate(Nat, n_cs, 16n), 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st, c)) ==
           Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk_u, U32.to_nat(U32.sub(t, 2))))), wc}, ws, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call};
         %Equal.sym(Bool, Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(SimWorld.fx(sw)), Wd.Body.t(eb), t), True{}, esame_t) :
          {Wm.Wasm.call.stepped(Ex.Wasm.step.checked.if(_, ws, s2 => Ex.Wasm.step.invoke.of(Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(SimWorld.fx(sw)), Wd.Body.t(eb)), F.Locals.types(Wd.Body.ls(eb)), C.As.code(Lo.Low.code(Wd.Body.xs(eb), SimWorld.n(sw)), Nil{}), True{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk_u, locs, s2)), wc, List.replicate(Nat, n_cs, 16n), 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st, c)) ==
           Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk_u, U32.to_nat(U32.sub(t, 2))))), wc}, ws, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call};
         %Equal.sym(Ex.Wasm.Step, Ex.Wasm.step.invoke.of(Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(SimWorld.fx(sw)), Wd.Body.t(eb)), F.Locals.types(Wd.Body.ls(eb)), C.As.code(Lo.Low.code(Wd.Body.xs(eb), SimWorld.n(sw)), Nil{}), True{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk_u, locs, ws),
           Ex.Wasm.Step.tail{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk_u, U32.to_nat(U32.sub(t, 2))))), ws}, einv_of) :
          {Wm.Wasm.call.stepped(_, wc, List.replicate(Nat, n_cs, 16n), 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st, c)) ==
           Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk_u, U32.to_nat(U32.sub(t, 2))))), wc}, ws, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call}; {==})
      +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
                 Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), args), wc}, ws, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call} =
        (%Equal.sym(Vals(), args, List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk_u, U32.to_nat(U32.sub(t, 2)))), eargs) :
          {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
           Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{CalleeFrame(s, SimWorld.n(sw), _), wc}, ws, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call}; ew_step0)
      sim.step.goto.enter(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc,
        idx, U32.sub(t, 2), rsp_c, rbp_c, m, peak0, wl, tw_c, s, code_va, reg_vs, over_vs, args,
        hn_cs, ew_step, etl0, eapp, hargs_len, erlen, eolen, erlen8, hreg_fit, hov_loc, hov_fit, hargs_t, hr_le8, ho_le_w,
        ht_cal, hfe, hcs_slot, hinv_s, hdepth_le, edepth, hpin, hfs_c, hr8_c, hhi_c, hlt_c, hb_top_c, callers, senv, p_ge)

def sim.step.goto.in_bounds(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +t: U32, +d: U32, +idx: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +wl: List<&2, Ex.Wasm.Label>, +stk_u: Vals(), +locs: Vals(), +tw_c: Bool,
  +reg_vs: Vals(), +over_vs: Vals(), +args: Vals(),
  +hn_cs: {Nat.is_le(f_rem, n_cs) == True{} : Bool},
  +ewf: {wf0 == Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call_indirect{0, t}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})}, wl, 1n, Con{Sx.Wasm.Value.i32{idx}, stk_u}, locs} : Ex.Wasm.Frame},
  +etl0: {TotalLabels(wf0, wc) == Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)) : Nat},
  +eargs: {args == List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk_u, U32.to_nat(U32.sub(t, 2)))) : Vals()},
  +eapp: {K.app(Sx.Wasm.Value, reg_vs, over_vs) == args : Vals()},
  +hargs_len: {List.length(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, reg_vs, over_vs)) == U32.to_nat(U32.sub(t, 2)) : Nat},
  +erlen: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(U32.sub(t, 2), 8)) : Nat},
  +eolen: Bool.pick(Data, U32.is_lt(8, U32.sub(t, 2)), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(U32.sub(t, 2), 8)) : Nat}, {over_vs == Nil{} : Vals()}),
  +erlen8: Bool.pick(Data, U32.is_lt(8, U32.sub(t, 2)), {U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs)) == 8 : U32}, Unit),
  +hreg_fit: Op.LocalsFit(0, reg_vs, 8),
  +hov_loc: Op.LocalsFit(8, over_vs, 4294967294),
  +hov_fit: Ca.OverFit(128, over_vs),
  +hargs_t: Xs.AllTyped(K.app(Sx.Wasm.Value, reg_vs, over_vs), tw_c),
  +hsh_reg: Ca.ShiftArgs(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 0, reg_vs),
  +hsh_fit: Ca.ShiftSpillFit(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 0, reg_vs, U32.inc(Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(peak0)}))),
  +hsp_ov: Ca.SpillArgs(xb, rbp_c, Ob.Spill.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.add(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 8)), over_vs),
  +hsp_ov_fit: Op.LocalsFit(Ob.Spill.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.add(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 8)), over_vs, U32.inc(Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(peak0)}))),
  +hr_le8: {Nat.is_le(List.length(&2, Sx.Wasm.Value, reg_vs), 8n) == True{} : Bool},
  +ho_le_w: {Nat.is_le(List.length(&2, Sx.Wasm.Value, over_vs), SimWorld.w(sw)) == True{} : Bool},
  +hbase_lt2g: {U32.is_lt(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 2147483648) == True{} : Bool},
  +ht_t: {V.Cn.type(SimWorld.cn(sw), t) == Some{It.Ty{U32.to_nat(U32.sub(t, 2)), tw_c}} : Maybe<&2, It.Ty>},
  +ht_lt_w: {Nat.is_lt(U32.to_nat(t), 2n+SimWorld.w(sw)) == True{} : Bool},
  +ht_lt2g: {U32.is_lt(t, 2147483648) == True{} : Bool},
  +eidx: {Iv.SlotVal(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1)) == H.W64(0, idx) : Word(64n)},
  +hfit_idx: Bool.pick(Data, U32.is_lt(U32.sub(d, 1), 8), Unit, {U32.is_lt(Ob.Spill.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1)), U32.inc(Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(peak0)}))) == True{} : Bool}),
  +hlt_nf: {U32.is_lt(idx, SimWorld.nf(sw)) == True{} : Bool},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hc_goto_e: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.goto(t, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, o), Xe.pure.goto(t, Ob.Ctx{m, Ob.Spills.of(peak0)}, d)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  callers: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  +senv: SimEnv<sw, e, xb, ws>,
  sl: SlotLookup<sw, e, xb, idx>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  match sl:
    case SlotLookup{+s, +code_va, _, +efn, _, hfe, et_out, hcs_slot, hinv_s, hidx_lt, hnc_i, hnc8_i, hnc16_i, _, hle_bss16}:
      sim.step.goto.checked(U32.is_eq(Lb.Slot.t_out(s), t),
        sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc,
        t, d, idx, rsp_c, rbp_c, m, peak0, rest, wl, stk_u, locs, tw_c, s, code_va, reg_vs, over_vs, args,
        {==}, hn_cs, ewf, etl0, eargs, eapp, hargs_len, erlen, eolen, erlen8, hreg_fit, hov_loc, hov_fit, hargs_t,
        hsh_reg, hsh_fit, hsp_ov, hsp_ov_fit, hr_le8, ho_le_w, hbase_lt2g, ht_t, ht_lt_w, ht_lt2g, eidx, hfit_idx, hlt_nf,
        efn, hfe, et_out, hcs_slot, hinv_s, hidx_lt, hnc_i, hnc8_i, hnc16_i, hle_bss16,
        hdepth_le, edepth, hpin, hfs_c, hr8_c, hhi_c, hlt_c, hb_top_c, hc_goto_e, callers, senv)

def sim.step.goto.idx_split(in_b: Bool,
  +sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +t: U32, +d: U32, +idx: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(), +wl: List<&2, Ex.Wasm.Label>, +stk_u: Vals(), +locs: Vals(), +vs_rest: List<&2, Bool>, +tw_c: Bool,
  +ein_b: {U32.is_lt(idx, SimWorld.nf(sw)) == in_b : Bool},
  +hn_cs: {Nat.is_le(f_rem, n_cs) == True{} : Bool},
  +ewf: {wf0 == Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call_indirect{0, t}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})}, wl, 1n, Con{Sx.Wasm.Value.i32{idx}, stk_u}, locs} : Ex.Wasm.Frame},
  +etl0: {TotalLabels(wf0, wc) == Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)) : Nat},
  +ht_t: {V.Cn.type(SimWorld.cn(sw), t) == Some{It.Ty{U32.to_nat(U32.sub(t, 2)), tw_c}} : Maybe<&2, It.Ty>},
  +ht_lt_w: {Nat.is_lt(U32.to_nat(t), 2n+SimWorld.w(sw)) == True{} : Bool},
  +ht_lt2g: {U32.is_lt(t, 2147483648) == True{} : Bool},
  +eidx: {Iv.SlotVal(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1)) == H.W64(0, idx) : Word(64n)},
  +hfit_idx: Bool.pick(Data, U32.is_lt(U32.sub(d, 1), 8), Unit, {U32.is_lt(Ob.Spill.slot(Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1)), U32.inc(Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(peak0)}))) == True{} : Bool}),
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hc_all: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.goto{t}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  callers: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  +senv: SimEnv<sw, e, xb, ws>,
  pa: PrepArgs<rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, U32.sub(d, 1), U32.sub(t, 2), tw_c, stk_u, vs_rest, SimWorld.w(sw)>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  match in_b ein_b pa:
    case False{} hoob PrepArgs{_, _, +reg_vs, +over_vs, _, _, _, _, _, _, +hbase_lt2g, _, _, _, erlen, eolen, _, hreg_fit, _, hov_fit, hsh_reg, hsh_fit, +hsp_ov, +hsp_ov_fit, hr_le8, ho_le_w}:
      +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +er4_0 = pin.r4(rs, rsp_c, rbp_c, hpin)
      +er5_0 = pin.r5(rs, rsp_c, rbp_c, hpin)
      +er14_0 = pin.r14(rs, rsp_c, rbp_c, hpin)
      +er15_0 = pin.r15(rs, rsp_c, rbp_c, hpin)
      +hal_c = fs.al(rbp_c, rsp_c, ctx_c, hfs_c)
      +hhi_c81 = fs.hi(rbp_c, rsp_c, ctx_c, hfs_c)
      +hle_c = fs.le(rbp_c, rsp_c, ctx_c, hfs_c)
      +ersp_c = fs.eq(rbp_c, rsp_c, ctx_c, hfs_c)
      +hsp_hi73 = rsp_hi73.of_frame(rbp_c, rsp_c, ctx_c, List.length(&2, Ex.Wasm.Frame, wc), hhi_c, hdepth_le, ersp_c)
      +hsp_le: {XW.U64.le_u(rsp_c, XEl.Stack.rsp()) == True{} : Bool} =
        Iv.cmp.trans.le(64n, rsp_c, rbp_c, XEl.Stack.rsp(),
          (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c) : {XW.U64.le_u(_, rbp_c) == True{} : Bool}; Op.slot_addr.le_rbp(rbp_c, Ob.Frame.slots(ctx_c), hhi_c81)), hle_c)
      +hal_sp: St.Aligned8(rsp_c) = (%Equal.sym(Word(64n), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c) : St.Aligned8(_); Iv.slot_addr.aligned8(rbp_c, Ob.Frame.slots(ctx_c), hal_c))
      +lim = U32.inc(Ob.Frame.slots(ctx_c))
      +hfs_lt: {U32.is_lt(Ob.Frame.slots(ctx_c), 4294967295) == True{} : Bool} =
        K.p2.snd({U32.is_le(U32.add(m, Ob.Spills.of(peak0)), Ob.Frame.slots(ctx_c)) == True{} : Bool}, {U32.is_lt(Ob.Frame.slots(ctx_c), 4294967295) == True{} : Bool}, Op.frame_slots.bounds(ctx_c, hlt_c))
      +esp_lim: {Word.sub(64n, rsp_c, XW.U64.from_nat(8n)) == Iv.SlotAddr(rbp_c, lim) : Word(64n)} =
        Equal.trans(Word(64n), Word.sub(64n, rsp_c, H.W64(0, 8)), Word.sub(64n, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), H.W64(0, 8)), Iv.SlotAddr(rbp_c, lim),
          Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, H.W64(0, 8)), rsp_c, Iv.SlotAddr(rbp_c, Ob.Frame.slots(ctx_c)), ersp_c),
          Op.slot_addr.sub8(rbp_c, Ob.Frame.slots(ctx_c), hhi_c81, hfs_lt))
      +hsp_below: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {XW.U64.le_u(Word.sub(64n, _, XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool};
         %Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {XW.U64.le_u(Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), Iv.SlotAddr(_, lim)) == True{} : Bool};
         %Equal.sym(Word(64n), Word.sub(64n, rsp_c, XW.U64.from_nat(8n)), Iv.SlotAddr(rbp_c, lim), esp_lim) : {XW.U64.le_u(_, Iv.SlotAddr(rbp_c, lim)) == True{} : Bool};
         w64.le.refl(Iv.SlotAddr(rbp_c, lim)))
      +hc_goto_sw = Xs.code_span.pure.fst(o => Ob.Emit.goto(t, ctx_c, d, o), Xe.pure.goto(t, ctx_c, d),
        Xe.Code.bytes(rest, ctx_c, 0, SimWorld.n(sw), tail_bs), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs), hc_all)
      +hc_goto_e = sim.code_span.to_env(sw, e, xb, ws, Xe.pure.bs(o => Ob.Emit.goto(t, ctx_c, d, o), Xe.pure.goto(t, ctx_c, d)), XE.Regs.rip(rs), senv, hc_goto_sw)
      +p_tr = Ca.step.goto_enter.bad_idx(e, rs, xb, bits, t, ctx_c, d, lim, idx, SimWorld.nf(sw), reg_vs, over_vs, hbase_lt2g, er14_0, er15_0,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : St.Aligned8(_); hal_sp),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {U32.is_ge(St.Hi(_), 28673) == True{} : Bool}; hsp_hi73),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), rsp_c, er4_0) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hsp_le),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : St.Aligned8(_); hal_c),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi_c81),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle_c),
        sim_env.hbss(sw, e, xb, ws, senv), hsp_below,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : {Iv.SlotVal(rs, xb, _, ctx_c, U32.sub(d, 1)) == H.W64(0, idx) : Word(64n)}; eidx),
        hfit_idx, sim_env.nf_mem(sw, e, xb, ws, senv), hoob, eolen, hsp_ov_fit, hov_fit,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : Ca.SpillArgs(xb, _, Ob.Spill.slot(ctx_c, U32.add(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 8)), over_vs); hsp_ov),
        erlen, hreg_fit, hsh_fit,
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp_c, er5_0) : Ca.ShiftArgs(rs, xb, _, ctx_c, U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 0, reg_vs); hsh_reg),
        sim_env.code_same_env(sw, e, xb, ws, senv), hc_goto_e)
      +etab_oob = table.entry.oob(List.length(&2, Sl.Slot, SimWorld.ss(sw)), idx, sim_env.hnf27(sw, e, xb, ws, senv), hoob)
      +ew_trap: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
                 Wm.Wasm.Call.trap{ws, List.replicate(Nat, n_cs, 16n)} : Wm.Wasm.Call} =
        (%Equal.sym(Ex.Wasm.Frame, wf0, Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call_indirect{0, t}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})}, wl, 1n, Con{Sx.Wasm.Value.i32{idx}, stk_u}, locs}, ewf) :
          {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{_, wc}, ws, List.replicate(Nat, n_cs, 16n)) == Wm.Wasm.Call.trap{ws, List.replicate(Nat, n_cs, 16n)} : Wm.Wasm.Call};
         %Equal.sym(Maybe<&2, Ex.Wasm.Tab>, Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(ws), 0), Some{Tb.Table(List.length(&2, Sl.Slot, SimWorld.ss(sw)))}, sim_env.tab_at0(sw, e, xb, ws, senv)) :
          {Wm.Wasm.call.stepped(Ex.Wasm.step.indirect(SimWorld.fx(sw), Ex.Wasm.table.entry(_, Ex.Wasm.addr(Sx.Wasm.Value.i32{idx})), t, True{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk_u, locs, ws), wc, List.replicate(Nat, n_cs, 16n), 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st, c)) == Wm.Wasm.Call.trap{ws, List.replicate(Nat, n_cs, 16n)} : Wm.Wasm.Call};
         %Equal.sym(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.table.entry(Some{Tb.Table(List.length(&2, Sl.Slot, SimWorld.ss(sw)))}, Ex.Wasm.addr(Sx.Wasm.Value.i32{idx})), None{}, etab_oob) :
          {Wm.Wasm.call.stepped(Ex.Wasm.step.indirect(SimWorld.fx(sw), _, t, True{}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), wl, 1n, stk_u, locs, ws), wc, List.replicate(Nat, n_cs, 16n), 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st, c)) == Wm.Wasm.Call.trap{ws, List.replicate(Nat, n_cs, 16n)} : Wm.Wasm.Call}; {==})
      +bnd = Nat.add(20n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))
      +hbnd_le: {Nat.is_le(1n+bnd, K_step(SimWorld.w(sw))) == True{} : Bool} =
        call_stop_steps.le_k_step(bnd, 20n, List.length(&2, Sx.Wasm.Value, reg_vs), List.length(&2, Sx.Wasm.Value, over_vs), SimWorld.w(sw), {==}, hr_le8, ho_le_w, K.le.refl(bnd))
      sim.step.goto.trap_unpack(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc, bnd, hbnd_le, ew_trap, p_tr)
    case True{} hlt_nf PrepArgs{+args, _, +reg_vs, +over_vs, +eargs, _, eapp, hargs_len, _, _, +hbase_lt2g, _, _, hargs_t, erlen, eolen, erlen8, hreg_fit, hov_loc, hov_fit, hsh_reg, hsh_fit, hsp_ov, hsp_ov_fit, hr_le8, ho_le_w}:
      +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +hc_goto_sw = Xs.code_span.pure.fst(o => Ob.Emit.goto(t, ctx_c, d, o), Xe.pure.goto(t, ctx_c, d),
        Xe.Code.bytes(rest, ctx_c, 0, SimWorld.n(sw), tail_bs), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs), hc_all)
      +hc_goto_e = sim.code_span.to_env(sw, e, xb, ws, Xe.pure.bs(o => Ob.Emit.goto(t, ctx_c, d, o), Xe.pure.goto(t, ctx_c, d)), XE.Regs.rip(rs), senv, hc_goto_sw)
      +sl = sim_env.slot_lookup(sw, e, xb, ws, idx, hlt_nf, senv)
      sim.step.goto.in_bounds(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc,
        t, d, idx, rsp_c, rbp_c, m, peak0, rest, wl, stk_u, locs, tw_c, reg_vs, over_vs, args,
        hn_cs, ewf, etl0, eargs, eapp, hargs_len, erlen, eolen, erlen8, hreg_fit, hov_loc, hov_fit, hargs_t,
        hsh_reg, hsh_fit, hsp_ov, hsp_ov_fit, hr_le8, ho_le_w, hbase_lt2g, ht_t, ht_lt_w, ht_lt2g, eidx, hfit_idx, hlt_nf,
        hdepth_le, edepth, hpin, hfs_c, hr8_c, hhi_c, hlt_c, hb_top_c, hc_goto_e, callers, senv, sl)

def sim.step.goto.stk(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +t: U32, +d: U32, +p: U32, +ps: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(), +wl: List<&2, Ex.Wasm.Label>,
  +stk: Vals(), +locs: Vals(), +us: List<&2, Bool>, +vs_rest: List<&2, Bool>, +tw_c: Bool,
  +hn_cs: {Nat.is_le(f_rem, n_cs) == True{} : Bool},
  +ewf: {wf0 == Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call_indirect{0, t}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})}, wl, 1n, stk, locs} : Ex.Wasm.Frame},
  +ht_t: {V.Cn.type(SimWorld.cn(sw), t) == Some{It.Ty{U32.to_nat(U32.sub(t, 2)), tw_c}} : Maybe<&2, It.Ty>},
  +ht_lt_w: {Nat.is_lt(U32.to_nat(t), 2n+SimWorld.w(sw)) == True{} : Bool},
  +ht_lt2g: {U32.is_lt(t, 2147483648) == True{} : Bool},
  +hk_le_w: {Nat.is_le(U32.to_nat(U32.sub(t, 2)), 2n+SimWorld.w(sw)) == True{} : Bool},
  +hpops: {V.Pops(U32.to_nat(U32.sub(t, 2)), tw_c, us) == Some{vs_rest} : Maybe<&2, List<&2, Bool>>},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hnc_c: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hpk_c: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.goto{t}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +hc_all: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.goto{t}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  callers: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  +senv: SimEnv<sw, e, xb, ws>,
  ps_i: Sigma<&2, &2, U32, idx => Sigma<&2, &2, Vals(), stk_u => K.P2({stk == Con{Sx.Wasm.Value.i32{idx}, stk_u} : Vals()}, Wd.StackTyped(stk_u, us))>>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  (+idx, (+stk_u, (+estk, hst_u))) = ps_i
  +ctx_c: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
  +d0 = U32.sub(d, 1)
  +hstk_c: Iv.StackRel(rs, xb, rbp_c, ctx_c, Con{Sx.Wasm.Value.i32{idx}, stk_u}) =
    (%estk : Iv.StackRel(rs, xb, rbp_c, ctx_c, _); hstk)
  +eidx_raw: {Iv.SlotVal(rs, xb, rbp_c, ctx_c, U32.from_nat(List.length(&2, Sx.Wasm.Value, stk_u))) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)} =
    K.p2.fst({Iv.SlotVal(rs, xb, rbp_c, ctx_c, U32.from_nat(List.length(&2, Sx.Wasm.Value, stk_u))) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)},
      Iv.StackRel(rs, xb, rbp_c, ctx_c, stk_u), hstk_c)
  +hstk_u: Iv.StackRel(rs, xb, rbp_c, ctx_c, stk_u) =
    K.p2.snd({Iv.SlotVal(rs, xb, rbp_c, ctx_c, U32.from_nat(List.length(&2, Sx.Wasm.Value, stk_u))) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)},
      Iv.StackRel(rs, xb, rbp_c, ctx_c, stk_u), hstk_c)
  +ed_1: {U32.to_nat(d) == 1n+List.length(&2, Sx.Wasm.Value, stk_u) : Nat} =
    Equal.trans(Nat, U32.to_nat(d), List.length(&2, Sx.Wasm.Value, stk), 1n+List.length(&2, Sx.Wasm.Value, stk_u), hd_len,
      Equal.cong(Vals(), Nat, z => List.length(&2, Sx.Wasm.Value, z), stk, Con{Sx.Wasm.Value.i32{idx}, stk_u}, estk))
  +h1_le_d: {Nat.is_le(1n, U32.to_nat(d)) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(d), 1n+List.length(&2, Sx.Wasm.Value, stk_u), ed_1) : {Nat.is_le(1n, _) == True{} : Bool}; K.le.of_zero(List.length(&2, Sx.Wasm.Value, stk_u)))
  +ed0_len: {U32.to_nat(d0) == List.length(&2, Sx.Wasm.Value, stk_u) : Nat} =
    Equal.trans(Nat, U32.to_nat(d0), Nat.sub(U32.to_nat(d), 1n), List.length(&2, Sx.Wasm.Value, stk_u),
      Op.u32.sub.to_nat(d, 1, h1_le_d),
      Equal.trans(Nat, Nat.sub(U32.to_nat(d), 1n), Nat.sub(1n+List.length(&2, Sx.Wasm.Value, stk_u), 1n), List.length(&2, Sx.Wasm.Value, stk_u),
        Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), U32.to_nat(d), 1n+List.length(&2, Sx.Wasm.Value, stk_u), ed_1),
        K.sub.zero(List.length(&2, Sx.Wasm.Value, stk_u))))
  +ed0_from: {U32.from_nat(List.length(&2, Sx.Wasm.Value, stk_u)) == d0 : U32} =
    Equal.trans(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, stk_u)), U32.from_nat(U32.to_nat(d0)), d0,
      Equal.cong(Nat, U32, z => U32.from_nat(z), List.length(&2, Sx.Wasm.Value, stk_u), U32.to_nat(d0), Equal.sym(Nat, U32.to_nat(d0), List.length(&2, Sx.Wasm.Value, stk_u), ed0_len)),
      Op.u32.from_to_nat(d0))
  +eidx: {Iv.SlotVal(rs, xb, rbp_c, ctx_c, d0) == H.W64(0, idx) : Word(64n)} =
    Equal.trans(Word(64n), Iv.SlotVal(rs, xb, rbp_c, ctx_c, d0), St.Val64(Sx.Wasm.Value.i32{idx}), H.W64(0, idx),
      (%ed0_from : {Iv.SlotVal(rs, xb, rbp_c, ctx_c, _) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)}; eidx_raw),
      val64.i32_eq(idx))
  +hd_le_pk: {U32.is_le(d, peak0) == True{} : Bool} =
    Op.u32.le.trans(d, p, peak0, hd_le,
      Op.u32.le.trans(p, Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{0, p, ps})), peak0, Wd.depth.peak.mono(rest, Ob.Depth{0, p, ps}), hp_le))
  +hd0_lt_d: {U32.is_lt(d0, d) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_lt(d0, d), Nat.is_lt(U32.to_nat(d0), U32.to_nat(d)), Wd.u32.lt.to_nat_eq(d0, d)) : {_ == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(d0), List.length(&2, Sx.Wasm.Value, stk_u), ed0_len) : {Nat.is_lt(_, U32.to_nat(d)) == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(d), 1n+List.length(&2, Sx.Wasm.Value, stk_u), ed_1) : {Nat.is_lt(List.length(&2, Sx.Wasm.Value, stk_u), _) == True{} : Bool};
     (%nat.le_succ_eq_lt(List.length(&2, Sx.Wasm.Value, stk_u), 1n+List.length(&2, Sx.Wasm.Value, stk_u)) : {_ == True{} : Bool};
      K.le.refl(1n+List.length(&2, Sx.Wasm.Value, stk_u))))
  +hd0_lt_pk: {U32.is_lt(d0, peak0) == True{} : Bool} = Op.u32.lt_le_lt(d0, d, peak0, hd0_lt_d, hd_le_pk)
  +hd0_le_pk: {U32.is_le(d0, peak0) == True{} : Bool} = Wd.u32.lt.to_le(d0, peak0, hd0_lt_pk)
  +hsf_c: Op.SpillsFit(ctx_c, peak0) = (hnc_c, (hlt_c, Op.u32.le.refl(Ob.Spills.of(peak0))))
  +hok_d0: Op.SlotOk(ctx_c, d0) = Op.spills_fit.slot(ctx_c, peak0, d0, hd0_lt_pk, hsf_c)
  +hfs_lt: {U32.is_lt(Ob.Frame.slots(ctx_c), 4294967295) == True{} : Bool} =
    K.p2.snd({U32.is_le(U32.add(m, Ob.Spills.of(peak0)), Ob.Frame.slots(ctx_c)) == True{} : Bool}, {U32.is_lt(Ob.Frame.slots(ctx_c), 4294967295) == True{} : Bool}, Op.frame_slots.bounds(ctx_c, hlt_c))
  +hfit_idx = fit_idx.of_slot_ok(ctx_c, d0, hok_d0, hfs_lt)
  +ewf_c: {wf0 == Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call_indirect{0, t}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})}, wl, 1n, Con{Sx.Wasm.Value.i32{idx}, stk_u}, locs} : Ex.Wasm.Frame} =
    (%estk : {wf0 == Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call_indirect{0, t}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})}, wl, 1n, _, locs} : Ex.Wasm.Frame}; ewf)
  +etl0: {TotalLabels(wf0, wc) == Nat.add(List.length(&2, Ex.Wasm.Label, wl), Callers.label_count(wc)) : Nat} =
    Equal.cong(Ex.Wasm.Frame, Nat, z => TotalLabels(z, wc), wf0,
      Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call_indirect{0, t}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})}, wl, 1n, Con{Sx.Wasm.Value.i32{idx}, stk_u}, locs}, ewf_c)
  +pa = prep_args(rs, xb, rbp_c, m, peak0, d0, U32.sub(t, 2), tw_c, stk_u, us, vs_rest, SimWorld.w(sw),
    hpops, hnc_c, hlt_c, hpk_c, ed0_len, hd0_le_pk, hk_le_w, sim_env.hw(sw, e, xb, ws, senv), hstk_u, hst_u)
  sim.step.goto.idx_split(U32.is_lt(idx, SimWorld.nf(sw)),
    sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc,
    t, d, idx, rsp_c, rbp_c, m, peak0, rest, tail_bs, wl, stk_u, locs, vs_rest, tw_c,
    {==}, hn_cs, ewf_c, etl0, ht_t, ht_lt_w, ht_lt2g, eidx, hfit_idx,
    hdepth_le, edepth, hpin, hfs_c, hr8_c, hhi_c, hlt_c, hb_top_c, hc_all, callers, senv, pa)

def sim.step.goto.tt(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +t: U32, +d: U32, +p: U32, +ps: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(), +wl: List<&2, Ex.Wasm.Label>,
  +stk: Vals(), +locs: Vals(), +us: List<&2, Bool>, +tw_c: Bool,
  +hn_cs: {Nat.is_le(f_rem, n_cs) == True{} : Bool},
  +ewf: {wf0 == Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call_indirect{0, t}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})}, wl, 1n, stk, locs} : Ex.Wasm.Frame},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hnc_c: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hpk_c: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst: Wd.StackTyped(stk, Con{False{}, us}),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.goto{t}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +hge2: {U32.is_le(2, t) == True{} : Bool},
  +hc_all: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.goto{t}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  callers: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  +senv: SimEnv<sw, e, xb, ws>,
  ptt: Sigma<&2, &2, Nat, p_nat => Sigma<&2, &2, List<&2, Bool>, vs_r =>
    K.P2({V.Cn.type(SimWorld.cn(sw), t) == Some{It.Ty{p_nat, tw_c}} : Maybe<&2, It.Ty>},
         {V.Pops(p_nat, tw_c, us) == Some{vs_r} : Maybe<&2, List<&2, Bool>>})>>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  (+p_nat, (+vs_rest, (+ht0, hpops0))) = ptt
  +hw = sim_env.hw(sw, e, xb, ws, senv)
  +ht_get: {List.get(&2, It.Ty, Mp.Types(SimWorld.w(sw)), U32.to_nat(t)) == Some{It.Ty{p_nat, tw_c}} : Maybe<&2, It.Ty>} =
    Equal.trans(Maybe<&2, It.Ty>, List.get(&2, It.Ty, Mp.Types(SimWorld.w(sw)), U32.to_nat(t)), Vd.Wasm.at(It.Ty, Mp.Types(SimWorld.w(sw)), t), Some{It.Ty{p_nat, tw_c}},
      Equal.sym(Maybe<&2, It.Ty>, Vd.Wasm.at(It.Ty, Mp.Types(SimWorld.w(sw)), t), List.get(&2, It.Ty, Mp.Types(SimWorld.w(sw)), U32.to_nat(t)), vat.get(It.Ty, Mp.Types(SimWorld.w(sw)), t)), ht0)
  +hmp = mp_types.get(SimWorld.w(sw), t, p_nat, tw_c, hw, ht_get)
  +ht_lt_w: {Nat.is_lt(U32.to_nat(t), 2n+SimWorld.w(sw)) == True{} : Bool} =
    K.p2.fst({Nat.is_lt(U32.to_nat(t), 2n+SimWorld.w(sw)) == True{} : Bool},
      K.P2({p_nat == U32.to_nat(Ob.Body.arity(t)) : Nat},
      K.P2({Nat.is_le(p_nat, 2n+SimWorld.w(sw)) == True{} : Bool}, {U32.is_lt(Ob.Body.arity(t), 4294967295) == True{} : Bool})), hmp)
  +hmp2 = K.p2.snd({Nat.is_lt(U32.to_nat(t), 2n+SimWorld.w(sw)) == True{} : Bool},
      K.P2({p_nat == U32.to_nat(Ob.Body.arity(t)) : Nat},
      K.P2({Nat.is_le(p_nat, 2n+SimWorld.w(sw)) == True{} : Bool}, {U32.is_lt(Ob.Body.arity(t), 4294967295) == True{} : Bool})), hmp)
  +ep_ar: {p_nat == U32.to_nat(Ob.Body.arity(t)) : Nat} =
    K.p2.fst({p_nat == U32.to_nat(Ob.Body.arity(t)) : Nat},
      K.P2({Nat.is_le(p_nat, 2n+SimWorld.w(sw)) == True{} : Bool}, {U32.is_lt(Ob.Body.arity(t), 4294967295) == True{} : Bool}), hmp2)
  +hp_le_w: {Nat.is_le(p_nat, 2n+SimWorld.w(sw)) == True{} : Bool} =
    K.p2.fst({Nat.is_le(p_nat, 2n+SimWorld.w(sw)) == True{} : Bool}, {U32.is_lt(Ob.Body.arity(t), 4294967295) == True{} : Bool},
      K.p2.snd({p_nat == U32.to_nat(Ob.Body.arity(t)) : Nat},
        K.P2({Nat.is_le(p_nat, 2n+SimWorld.w(sw)) == True{} : Bool}, {U32.is_lt(Ob.Body.arity(t), 4294967295) == True{} : Bool}), hmp2))
  +hle_n: {Nat.is_le(U32.to_nat(t), U32.to_nat(32770)) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(32770), 2n+U32.to_nat(32768), u32.to_nat_32770()) : {Nat.is_le(U32.to_nat(t), _) == True{} : Bool};
     K.le.trans(U32.to_nat(t), 2n+SimWorld.w(sw), 2n+U32.to_nat(32768), K.lt.weak(U32.to_nat(t), 2n+SimWorld.w(sw), ht_lt_w), hw))
  +hle_u: {U32.is_le(t, 32770) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_le(t, 32770), Nat.is_le(U32.to_nat(t), U32.to_nat(32770)), Wd.u32.le.to_nat_eq(t, 32770)) : {_ == True{} : Bool}; hle_n)
  +ht_lt2g: {U32.is_lt(t, 2147483648) == True{} : Bool} = Op.u32.le_lt_lt(t, 32770, 2147483648, hle_u, {==})
  +ht_lt_max: {U32.is_lt(t, 4294967295) == True{} : Bool} = Op.u32.lt_trans(t, 2147483648, 4294967295, ht_lt2g, {==})
  +ep_sub2: {p_nat == U32.to_nat(U32.sub(t, 2)) : Nat} =
    Equal.trans(Nat, p_nat, U32.to_nat(Ob.Body.arity(t)), U32.to_nat(U32.sub(t, 2)), ep_ar,
      Equal.cong(U32, Nat, z => U32.to_nat(z), Ob.Body.arity(t), U32.sub(t, 2), arity.of_ge2(t, hge2, ht_lt_max)))
  +ht_t: {V.Cn.type(SimWorld.cn(sw), t) == Some{It.Ty{U32.to_nat(U32.sub(t, 2)), tw_c}} : Maybe<&2, It.Ty>} =
    (%ep_sub2 : {V.Cn.type(SimWorld.cn(sw), t) == Some{It.Ty{_, tw_c}} : Maybe<&2, It.Ty>}; ht0)
  +hpops: {V.Pops(U32.to_nat(U32.sub(t, 2)), tw_c, us) == Some{vs_rest} : Maybe<&2, List<&2, Bool>>} =
    (%ep_sub2 : {V.Pops(_, tw_c, us) == Some{vs_rest} : Maybe<&2, List<&2, Bool>>}; hpops0)
  +hk_le_w: {Nat.is_le(U32.to_nat(U32.sub(t, 2)), 2n+SimWorld.w(sw)) == True{} : Bool} =
    (%ep_sub2 : {Nat.is_le(_, 2n+SimWorld.w(sw)) == True{} : Bool}; hp_le_w)
  +ps_i = stack_typed.con_i32(stk, us, hst)
  sim.step.goto.stk(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc,
    t, d, p, ps, rsp_c, rbp_c, m, peak0, rest, tail_bs, wl, stk, locs, us, vs_rest, tw_c,
    hn_cs, ewf, ht_t, ht_lt_w, ht_lt2g, hk_le_w, hpops,
    hdepth_le, edepth, hpin, hfs_c, hr8_c, hhi_c, hnc_c, hlt_c, hpk_c, hb_top_c,
    hstk, hd_len, hd_le, hp_le, hc_all, callers, senv, ps_i)

def sim.step.goto.unpacked(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +t: U32, +d: U32, +p: U32, +ps: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(), +wl: List<&2, Ex.Wasm.Label>,
  +stk: Vals(), +locs: Vals(), +vs: List<&2, Bool>, +tw_c: Bool, +tout_c: T.Out,
  +hn_cs: {Nat.is_le(f_rem, n_cs) == True{} : Bool},
  +ewf: {wf0 == Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call_indirect{0, t}, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})}, wl, 1n, stk, locs} : Ex.Wasm.Frame},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hnc_c: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hpk_c: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.goto{t}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +hge2: {U32.is_le(2, t) == True{} : Bool},
  +hc_all: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.goto{t}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  callers: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  +senv: SimEnv<sw, e, xb, ws>,
  pgn: Sigma<&2, &2, List<&2, Bool>, us =>
    K.P2({Lo.Low.code(rest, SimWorld.n(sw)) == Nil{} : List<&2, C.As>},
    K.P2({vs == Con{False{}, us} : List<&2, Bool>},
         {T.Tail.typed(V.Cn.type(SimWorld.cn(sw), t), tw_c, us) == Some{tout_c} : Maybe<&2, T.Out>}))>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  (+us, (_, (+evs, htt))) = pgn
  +hst_u: Wd.StackTyped(stk, Con{False{}, us}) = (%evs : Wd.StackTyped(stk, _); hst)
  +ptt = tail_typed.unpack(V.Cn.type(SimWorld.cn(sw), t), tw_c, us, tout_c, htt)
  sim.step.goto.tt(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc,
    t, d, p, ps, rsp_c, rbp_c, m, peak0, rest, tail_bs, wl, stk, locs, us, tw_c,
    hn_cs, ewf, hdepth_le, edepth, hpin, hfs_c, hr8_c, hhi_c, hnc_c, hlt_c, hpk_c, hb_top_c,
    hstk, hst_u, hd_len, hd_le, hp_le, hge2, hc_all, callers, senv, ptt)

def sim.step.goto(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +t: U32, +d: U32, +p: U32, +ps: U32, +rsp_c: Word(64n), +rbp_c: Word(64n), +m: U32, +peak0: U32,
  +rest: List<&2, Em.Instr>, +tail_bs: Bs(), +wl: List<&2, Ex.Wasm.Label>,
  +stk: Vals(), +locs: Vals(), +vs: List<&2, Bool>, +tw_c: Bool, +tout_c: T.Out,
  +hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  +ewf: {wf0 == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{Em.Instr.goto{t}, rest}, SimWorld.n(sw)), Nil{}), wl, 1n, stk, locs} : Ex.Wasm.Frame},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hpin: Iv.PinnedRegs(rs, rsp_c, rbp_c),
  +hfs_c: Op.FrameStack(rbp_c, rsp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8_c: Iv.StackRange(Word.add(64n, rbp_c, XW.U64.from_nat(8n))),
  +hhi_c: {U32.is_ge(St.Hi(rbp_c), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hnc_c: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt_c: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hpk_c: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hb_top_c: {XW.U64.le_u(Iv.SlotAddr(rbp_c, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp_c, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.goto{t}, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(Con{Em.Instr.goto{t}, rest}, SimWorld.n(sw)), SimWorld.cn(sw), tw_c, vs) == Some{tout_c} : Maybe<&2, T.Out>},
  +hca: {Wd.CallArityOk(Con{Em.Instr.goto{t}, rest}, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc_all: Mc.CodeSpan(Xe.Code.bytes(Con{Em.Instr.goto{t}, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  callers: SimCallers<sw, xb, wc, rbp_c, tw_c>,
  +senv: SimEnv<sw, e, xb, ws>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  +hn_cs_f: {Nat.is_le(f_rem, n_cs) == True{} : Bool} =
    K.le.trans(f_rem, 1n+f_rem, n_cs, (%K.add.comm(f_rem, 1n) : {Nat.is_le(f_rem, _) == True{} : Bool}; K.le.add(f_rem, 1n)), hn_cs)
  +hge2: {U32.is_le(2, t) == True{} : Bool} = K.and.l(U32.is_le(2, t), Wd.CallArityOk(rest, SimWorld.n(sw), SimWorld.cn(sw)), hca)
  +pgn = as_typed.goto_nil(t, Lo.Low.code(rest, SimWorld.n(sw)), vs, SimWorld.cn(sw), tw_c, tout_c, htyp)
  sim.step.goto.unpacked(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc,
    t, d, p, ps, rsp_c, rbp_c, m, peak0, rest, tail_bs, wl, stk, locs, vs, tw_c, tout_c,
    hn_cs_f, ewf, hdepth_le, edepth, hpin, hfs_c, hr8_c, hhi_c, hnc_c, hlt_c, hpk_c, hb_top_c,
    hstk, hst, hd_len, hd_le, hp_le, hge2, hc_all, callers, senv, pgn)

# ======================================================================================
# Section 3.5: sim.step.plain, sim.step.empty, and sim.step_one
# ======================================================================================

def plain_wasm.head(x: Em.Instr, +rest: List<&2, Em.Instr>, +n: Nu.Nums,
  hplain: {Xs.PlainInstr(x) == True{} : Bool}) ->
  {C.As.code(Lo.Low.code(Con{x, rest}, n), Nil{}) == Con{Xs.PlainWasm(x, n), C.As.code(Lo.Low.code(rest, n), Nil{})} : List<&2, Sx.Wasm.Instr>}:
  match x hplain:
    case Em.Instr.op{_} _: {==}
    case Em.Instr.i64{_, _} _: {==}
    case Em.Instr.mask{_} _: {==}
    case Em.Instr.ctor{_, _, _} _: {==}
    case Em.Instr.kind{_} _: {==}
    case Em.Instr.lab{_} _: {==}
    case Em.Instr.ref{_, _, _, _} _: {==}
    case Em.Instr.i32{_} _: {==}
    case Em.Instr.get{_} _: {==}
    case Em.Instr.set{_} _: {==}
    case Em.Instr.tee{_} _: {==}
    case Em.Instr.reg{_} _: {==}
    case Em.Instr.reg_set{_} _: {==}
    case Em.Instr.load{_} _: {==}
    case Em.Instr.store{_} _: {==}
    case Em.Instr.load8{} _: {==}
    case Em.Instr.store8{} _: {==}
    case Em.Instr.grow{} _: {==}
    case Em.Instr.flat_load{} _: {==}
    case Em.Instr.flat_store{} _: {==}
    case Em.Instr.flat_grow{} _: {==}
    case Em.Instr.call{u, k} h0:
      K.ff({C.As.code(Lo.Low.code(Con{Em.Instr.call{u, k}, rest}, n), Nil{}) == Con{Xs.PlainWasm(Em.Instr.call{u, k}, n), C.As.code(Lo.Low.code(rest, n), Nil{})} : List<&2, Sx.Wasm.Instr>}, h0)
    case Em.Instr.jump{f, k} h0:
      K.ff({C.As.code(Lo.Low.code(Con{Em.Instr.jump{f, k}, rest}, n), Nil{}) == Con{Xs.PlainWasm(Em.Instr.jump{f, k}, n), C.As.code(Lo.Low.code(rest, n), Nil{})} : List<&2, Sx.Wasm.Instr>}, h0)
    case Em.Instr.goto{t} h0:
      K.ff({C.As.code(Lo.Low.code(Con{Em.Instr.goto{t}, rest}, n), Nil{}) == Con{Xs.PlainWasm(Em.Instr.goto{t}, n), C.As.code(Lo.Low.code(rest, n), Nil{})} : List<&2, Sx.Wasm.Instr>}, h0)
    case Em.Instr.if{a, b} h0:
      K.ff({C.As.code(Lo.Low.code(Con{Em.Instr.if{a, b}, rest}, n), Nil{}) == Con{Xs.PlainWasm(Em.Instr.if{a, b}, n), C.As.code(Lo.Low.code(rest, n), Nil{})} : List<&2, Sx.Wasm.Instr>}, h0)
    case Em.Instr.when{a} h0:
      K.ff({C.As.code(Lo.Low.code(Con{Em.Instr.when{a}, rest}, n), Nil{}) == Con{Xs.PlainWasm(Em.Instr.when{a}, n), C.As.code(Lo.Low.code(rest, n), Nil{})} : List<&2, Sx.Wasm.Instr>}, h0)

type InstrKind<x: Em.Instr> is Data:
  InstrKind.plain{hp: {Xs.PlainInstr(x) == True{} : Bool}}
  InstrKind.call{u: U32, k: U32, eq: {x == Em.Instr.call{u, k} : Em.Instr}}
  InstrKind.jump{f: Nt.Fn, k: U32, eq: {x == Em.Instr.jump{f, k} : Em.Instr}}
  InstrKind.goto{t: U32, eq: {x == Em.Instr.goto{t} : Em.Instr}}
  InstrKind.if{a: List<&2, Em.Instr>, b: List<&2, Em.Instr>, eq: {x == Em.Instr.if{a, b} : Em.Instr}}
  InstrKind.when{a: List<&2, Em.Instr>, eq: {x == Em.Instr.when{a} : Em.Instr}}

def instr_kind(x: Em.Instr) -> InstrKind<x>:
  match x:
    case Em.Instr.call{u, k}: InstrKind.call{u, k, {==}}
    case Em.Instr.jump{f, k}: InstrKind.jump{f, k, {==}}
    case Em.Instr.goto{t}: InstrKind.goto{t, {==}}
    case Em.Instr.if{a, b}: InstrKind.if{a, b, {==}}
    case Em.Instr.when{a}: InstrKind.when{a, {==}}
    case Em.Instr.op{_}: InstrKind.plain{{==}}
    case Em.Instr.i64{_, _}: InstrKind.plain{{==}}
    case Em.Instr.mask{_}: InstrKind.plain{{==}}
    case Em.Instr.ctor{_, _, _}: InstrKind.plain{{==}}
    case Em.Instr.kind{_}: InstrKind.plain{{==}}
    case Em.Instr.lab{_}: InstrKind.plain{{==}}
    case Em.Instr.ref{_, _, _, _}: InstrKind.plain{{==}}
    case Em.Instr.i32{_}: InstrKind.plain{{==}}
    case Em.Instr.get{_}: InstrKind.plain{{==}}
    case Em.Instr.set{_}: InstrKind.plain{{==}}
    case Em.Instr.tee{_}: InstrKind.plain{{==}}
    case Em.Instr.reg{_}: InstrKind.plain{{==}}
    case Em.Instr.reg_set{_}: InstrKind.plain{{==}}
    case Em.Instr.load{_}: InstrKind.plain{{==}}
    case Em.Instr.store{_}: InstrKind.plain{{==}}
    case Em.Instr.load8{}: InstrKind.plain{{==}}
    case Em.Instr.store8{}: InstrKind.plain{{==}}
    case Em.Instr.grow{}: InstrKind.plain{{==}}
    case Em.Instr.flat_load{}: InstrKind.plain{{==}}
    case Em.Instr.flat_store{}: InstrKind.plain{{==}}
    case Em.Instr.flat_grow{}: InstrKind.plain{{==}}

def env_same.depth(+e1: Mc.Env, +e2: Mc.Env, h: Xs.EnvSame(e1, e2)) -> {Mc.Env.depth(e2) == Mc.Env.depth(e1) : Nat}:
  (_, (_, (_, (_, (ed, _))))) = h
  ed

def sim.step.plain.res(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +wx: Sx.Wasm.Instr, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_labels: List<&2, Ex.Wasm.Label>, +stk: Vals(), +locs: Vals(), +mask: Wd.InitMask,
  +tw: Bool, +tout: T.Out,
  +hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  +ewf_h: {wf0 == Ex.Wasm.Frame{Con{wx, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})}, w_labels, 1n, stk, locs} : Ex.Wasm.Frame},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
  +hhi_fl: {U32.is_ge(St.Hi(rbp), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hb_top: {XW.U64.le_u(Iv.SlotAddr(rbp, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  labels: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw, w_labels, tail_bs, tout, mask>,
  callers: SimCallers<sw, xb, wc, rbp, tw>,
  senv: SimEnv<sw, e, xb, ws>,
  res: Xs.StepRes(e, rs, xb, bits, rsp, rbp, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), SimWorld.nf(sw), SimWorld.argc(sw), SimWorld.tab(sw),
    SimWorld.fx(sw), ws, wx, rest, tail_bs, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), w_labels, 1n, stk, locs, mask, tw, tout)) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  match res:
    case Inl{p_next}:
      (+k1, (+e2, (+rs2, (+xb2, (+bits2, (+stk2, (+locs2, (+ws2, (+d2, (+p2, (+ps2, (+vs2, (+mask2,
        (+hk_ge1, (+hk_le46, (hs1, (+ew_s, (hc2_e, (+hpin2, (+hcm, (+hsame, (hsr2, (+hgl_t2,
          (hlm2, (hfl2, (hloc_t2, (+hloc_len2, (+hmn_le2, (hstk2, (hst2, (+hd_len2, (+hd_le2,
            (+hp_le2, (+htyp2, (+hseen2, (+hdef2, (+hca2, hml12))))))))))))))))))))))))))))))))))))) = p_next
      +w_rest = C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})
      +senv2 = sim_env.plain_step(sw, e, e2, xb, xb2, ws, ws2, Iv.SlotAddr(rbp, 1), hb_top, hcm, hsame, hsr2, hgl_t2, senv)
      +hc2 = sim.code_span.from_env(sw, e2, xb2, ws2, Xe.Code.bytes(rest, Ob.Ctx{m, Ob.Spills.of(peak0)}, d2, SimWorld.n(sw), tail_bs), XE.Regs.rip(rs2), senv2, hc2_e)
      +labels2 = sim_labels.advance_mask(Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw, w_labels, tail_bs, tout, mask, mask2, hml12, labels)
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(peak0)}
      +callers2 = callers.call_mem(sw, xb, xb2, wc, rbp, tw, fs.al(rbp, rsp, ctx, hfs), fs.hi(rbp, rsp, ctx, hfs), fs.le(rbp, rsp, ctx, hfs), hr8, hcm, callers)
      +edepth2: {Mc.Env.depth(e2) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat} =
        Equal.trans(Nat, Mc.Env.depth(e2), Mc.Env.depth(e), 1n+List.length(&2, Ex.Wasm.Frame, wc), env_same.depth(e, e2, hsame), edepth)
      +wf1: Ex.Wasm.Frame = Ex.Wasm.Frame{w_rest, w_labels, 1n, stk2, locs2}
      +ew_step: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
                 Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{wf1, wc}, ws2, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call} =
        (%Equal.sym(Ex.Wasm.Frame, wf0, Ex.Wasm.Frame{Con{wx, w_rest}, w_labels, 1n, stk, locs}, ewf_h) :
          {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{_, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
           Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), Con{wf1, wc}, ws2, List.replicate(Nat, n_cs, 16n)) : Wm.Wasm.Call};
         Equal.cong(Ex.Wasm.Step, Wm.Wasm.Call,
           st => Wm.Wasm.call.stepped(st, wc, List.replicate(Nat, n_cs, 16n), 1n+n_vm, fs => st0 => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st0, c)),
           Ex.Wasm.step(SimWorld.fx(sw), Ex.Wasm.Frame{Con{wx, w_rest}, w_labels, 1n, stk, locs}, ws),
           Ex.Wasm.Step.next{wf1, ws2}, ew_s))
      +hn_cs1: {Nat.is_le(f_rem, n_cs) == True{} : Bool} =
        K.le.trans(f_rem, 1n+f_rem, n_cs, (%K.add.comm(f_rem, 1n) : {Nat.is_le(f_rem, _) == True{} : Bool}; K.le.add(f_rem, 1n)), hn_cs)
      +hk1_hi: {Nat.is_le(k1, K_step(SimWorld.w(sw))) == True{} : Bool} =
        nat.le.k_step(SimWorld.w(sw), k1, K.le.trans(k1, 46n, 64n, hk_le46, {==}))
      +etl0: {TotalLabels(wf0, wc) == Nat.add(List.length(&2, Ex.Wasm.Label, w_labels), Callers.label_count(wc)) : Nat} =
        Equal.cong(Ex.Wasm.Frame, Nat, z => TotalLabels(z, wc), wf0, Ex.Wasm.Frame{Con{wx, w_rest}, w_labels, 1n, stk, locs}, ewf_h)
      +tl = Nat.add(List.length(&2, Ex.Wasm.Label, w_labels), Callers.label_count(wc))
      +hcred: {Nat.is_le(1n+TotalLabels(wf1, wc), Nat.add(k1, TotalLabels(wf0, wc))) == True{} : Bool} =
        (%Equal.sym(Nat, TotalLabels(wf0, wc), tl, etl0) : {Nat.is_le(1n+tl, Nat.add(k1, _)) == True{} : Bool};
         Ca.nat.le.add_both(1n, k1, tl, tl, nat.ge.to_le(k1, 1n, hk_ge1), K.le.refl(tl)))
      +frame1: SimFrame<sw, e2, rs2, xb2, ws2, wf1, wc> =
        SimFrame.normal{rsp, rbp, m, peak0, rest, tail_bs, w_labels, d2, p2, ps2, stk2, locs2, mask2, vs2, tw, tout,
          {==}, hfs, hr8, hhi_fl, hdepth_le, edepth2, hnc, hlt, hm, hpk_lt, hpin2, hlm2, hfl2, hloc_t2, hloc_len2, hmn_le2,
          hstk2, hst2, hd_len2, hd_le2, hp_le2, htyp2, hseen2, hdef2, hca2, hc2, hb_top, labels2, callers2}
      SimStep.next{k1, n_cs, e2, rs2, xb2, bits2, ws2, wf1, wc, hn_cs1, ew_step, hs1, hk1_hi, hcred, senv2, frame1}
    case Inr{Inl{p_trap}}:
      ((+k1, (+s_pre, (+hk_le10, (hs1, htr)))), (+ws2, ew_tr)) = p_trap
      +w_rest = C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})
      +ew_trap: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
                 Wm.Wasm.Call.trap{ws2, List.replicate(Nat, n_cs, 16n)} : Wm.Wasm.Call} =
        (%Equal.sym(Ex.Wasm.Frame, wf0, Ex.Wasm.Frame{Con{wx, w_rest}, w_labels, 1n, stk, locs}, ewf_h) :
          {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{_, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
           Wm.Wasm.Call.trap{ws2, List.replicate(Nat, n_cs, 16n)} : Wm.Wasm.Call};
         Equal.cong(Ex.Wasm.Step, Wm.Wasm.Call,
           st => Wm.Wasm.call.stepped(st, wc, List.replicate(Nat, n_cs, 16n), 1n+n_vm, fs => st0 => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, SimWorld.fx(sw), fs, st0, c)),
           Ex.Wasm.step(SimWorld.fx(sw), Ex.Wasm.Frame{Con{wx, w_rest}, w_labels, 1n, stk, locs}, ws),
           Ex.Wasm.Step.trap{ws2}, ew_tr))
      +hhi: {Nat.is_le(1n+k1, Nat.mul(1n+f_rem, K_step(SimWorld.w(sw)))) == True{} : Bool} =
        nat.le.mul_succ(1n+k1, f_rem, K_step(SimWorld.w(sw)), nat.le.k_step(SimWorld.w(sw), 1n+k1, K.le.trans(1n+k1, 11n, 64n, hk_le10, {==})))
      SimStep.stop{SimOut.trap{k1, s_pre, ws2, List.replicate(Nat, n_cs, 16n), ew_trap, hs1, htr, hhi}}
    case Inr{Inr{p_ret}}:
      (+v_ret, (+hv_t, (hret, ew_done0))) = p_ret
      +w_rest = C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})
      +ew_done: {Ex.Wasm.step(SimWorld.fx(sw), wf0, ws) == Ex.Wasm.Step.done{[v_ret], ws} : Ex.Wasm.Step} =
        (%Equal.sym(Ex.Wasm.Frame, wf0, Ex.Wasm.Frame{Con{wx, w_rest}, w_labels, 1n, stk, locs}, ewf_h) :
          {Ex.Wasm.step(SimWorld.fx(sw), _, ws) == Ex.Wasm.Step.done{[v_ret], ws} : Ex.Wasm.Step}; ew_done0)
      sim.return(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc, rbp, tw, v_ret, hv_t, hret, ew_done, edepth, hdepth_le, hn_cs, senv, callers)

def SimWorld.efx_pages(sw: SimWorld) ->
  {Ex.Wasm.Fixed.pages(SimWorld.fx(sw)) == SimWorld.pages(sw) : Word(64n)}:
  match sw:
    case SimWorld{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ep, _, _}: ep

def sim.step.plain(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +x: Em.Instr, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_labels: List<&2, Ex.Wasm.Label>, +d: U32, +p: U32, +ps: U32,
  +stk: Vals(), +locs: Vals(), +mask: Wd.InitMask, +vs: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +hplain: {Xs.PlainInstr(x) == True{} : Bool},
  +hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  +ewf: {wf0 == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{x, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, stk, locs} : Ex.Wasm.Frame},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
  +hhi_fl: {U32.is_ge(St.Hi(rbp), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: Xs.AllTyped(locs, tw),
  +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{x, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(Con{x, rest}, SimWorld.n(sw)), SimWorld.cn(sw), tw, vs) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(Con{x, rest}, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(Con{x, rest}, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(Con{x, rest}, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Code.bytes(Con{x, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  +hb_top: {XW.U64.le_u(Iv.SlotAddr(rbp, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  labels: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw, w_labels, tail_bs, tout, mask>,
  callers: SimCallers<sw, xb, wc, rbp, tw>,
  +senv: SimEnv<sw, e, xb, ws>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  match senv:
    case SimEnv{ebss, elo, ehi, em0, epages, hcalls, +hfw, hsr, hgl_t, hcs, hmem_top, eio}:
      (_, (_, (hb1, (_, (hcode, (_, (_, (hg0, (hg1, _))))))))) = hfw
      +senv0: SimEnv<sw, e, xb, ws> = SimEnv{ebss, elo, ehi, em0, epages, hcalls, hfw, hsr, hgl_t, hcs, hmem_top, eio}
      +hbss_ge: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool} = Op.u32.le.to_ge(Mc.Env.bss(e), 1048576, hb1)
      +epages_fx: {Ex.Wasm.Fixed.pages(SimWorld.fx(sw)) == Ct.Env.pages(e) : Word(64n)} =
        Equal.trans(Word(64n), Ex.Wasm.Fixed.pages(SimWorld.fx(sw)), SimWorld.pages(sw), Ct.Env.pages(e),
          SimWorld.efx_pages(sw), Equal.sym(Word(64n), Ct.Env.pages(e), SimWorld.pages(sw), epages))
      +hc_e = sim.code_span.to_env(sw, e, xb, ws, Xe.Code.bytes(Con{x, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs), XE.Regs.rip(rs), senv0, hc)
      +ewf_h: {wf0 == Ex.Wasm.Frame{Con{Xs.PlainWasm(x, SimWorld.n(sw)), C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})}, w_labels, 1n, stk, locs} : Ex.Wasm.Frame} =
        Equal.trans(Ex.Wasm.Frame, wf0,
          Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{x, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, stk, locs},
          Ex.Wasm.Frame{Con{Xs.PlainWasm(x, SimWorld.n(sw)), C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})}, w_labels, 1n, stk, locs},
          ewf, Equal.cong(List<&2, Sx.Wasm.Instr>, Ex.Wasm.Frame, z => Ex.Wasm.Frame{z, w_labels, 1n, stk, locs},
            C.As.code(Lo.Low.code(Con{x, rest}, SimWorld.n(sw)), Nil{}),
            Con{Xs.PlainWasm(x, SimWorld.n(sw)), C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{})},
            plain_wasm.head(x, rest, SimWorld.n(sw), hplain)))
      +res = Xs.step.one_plain(e, rs, xb, bits, rsp, rbp, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), SimWorld.nf(sw), SimWorld.argc(sw), SimWorld.tab(sw),
        SimWorld.fx(sw), ws, x, rest, tail_bs, C.As.code(Lo.Low.code(rest, SimWorld.n(sw)), Nil{}), w_labels, d, p, ps, stk, locs, mask, vs, tw, tout,
        hplain, hfs, hr8, hnc, hlt, hm, hpk_lt, {==}, hbss_ge, hcode, epages_fx, hg0, hg1, hp_reg, hsr, hgl_t,
        hlm, hfl, hloc_t, hloc_len, hmn_le, hstk, hst, hd_len, hd_le, hp_le, htyp, hseen, hdef, hca, hc_e)
      sim.step.plain.res(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc,
        rsp, rbp, m, peak0, Xs.PlainWasm(x, SimWorld.n(sw)), rest, tail_bs, w_labels, stk, locs, mask, tw, tout,
        hn_cs, ewf_h, hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hb_top, labels, callers, senv0, res)

def sim.step.empty(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf0: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>, +locs: Vals(),
  +ewf: {wf0 == Ex.Wasm.Frame{[Sx.Wasm.Instr.unreachable{}], Nil{}, 1n, Nil{}, locs} : Ex.Wasm.Frame},
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(15), Sd.Byte.from_u32(11)],
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  +senv: SimEnv<sw, e, xb, ws>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf0, wc>:
  +hc_e = sim.code_span.to_env(sw, e, xb, ws, [Sd.Byte.from_u32(15), Sd.Byte.from_u32(11)], XE.Regs.rip(rs), senv, hc)
  +htr = Mc.step.ud2(e, rs, xb, bits, sim_env.code_same_env(sw, e, xb, ws, senv), hc_e)
  +ew_trap: {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{wf0, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
             Wm.Wasm.Call.trap{ws, List.replicate(Nat, n_cs, 16n)} : Wm.Wasm.Call} =
    (%Equal.sym(Ex.Wasm.Frame, wf0, Ex.Wasm.Frame{[Sx.Wasm.Instr.unreachable{}], Nil{}, 1n, Nil{}, locs}, ewf) :
      {Wm.Wasm.call.go(1n+f_rem, n_vm, SimWorld.fx(sw), Con{_, wc}, ws, List.replicate(Nat, n_cs, 16n)) ==
       Wm.Wasm.Call.trap{ws, List.replicate(Nat, n_cs, 16n)} : Wm.Wasm.Call}; {==})
  +hhi: {Nat.is_le(1n, Nat.mul(1n+f_rem, K_step(SimWorld.w(sw)))) == True{} : Bool} =
    nat.le.mul_succ(1n, f_rem, K_step(SimWorld.w(sw)), nat.le.k_step(SimWorld.w(sw), 1n, {==}))
  SimStep.stop{SimOut.trap{0n, Mc.StateOf(e, rs, xb, bits), ws, List.replicate(Nat, n_cs, 16n), ew_trap, XSt.steps.refl(Mc.StateOf(e, rs, xb, bits)), htr, hhi}}

def sim.step_one.con(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  +x: Em.Instr, +rest: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_labels: List<&2, Ex.Wasm.Label>, +d: U32, +p: U32, +ps: U32,
  +stk: Vals(), +locs: Vals(), +mask: Wd.InitMask, +vs: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  +ewf: {wf == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{x, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, stk, locs} : Ex.Wasm.Frame},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
  +hhi_fl: {U32.is_ge(St.Hi(rbp), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: Xs.AllTyped(locs, tw),
  +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  +hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{x, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(Con{x, rest}, SimWorld.n(sw)), SimWorld.cn(sw), tw, vs) == Some{tout} : Maybe<&2, T.Out>},
  +hseen: {T.As.seen(Lo.Low.code(Con{x, rest}, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  +hdef: {Wd.DefInit(Con{x, rest}, mask) == True{} : Bool},
  +hca: {Wd.CallArityOk(Con{x, rest}, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  +hc: Mc.CodeSpan(Xe.Code.bytes(Con{x, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  +hb_top: {XW.U64.le_u(Iv.SlotAddr(rbp, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  labels: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw, w_labels, tail_bs, tout, mask>,
  callers: SimCallers<sw, xb, wc, rbp, tw>,
  senv: SimEnv<sw, e, xb, ws>,
  ik: InstrKind<x>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>:
  match ik:
    case InstrKind.plain{hp}:
      sim.step.plain(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc,
        rsp, rbp, m, peak0, x, rest, tail_bs, w_labels, d, p, ps, stk, locs, mask, vs, tw, tout,
        hp, hn_cs, ewf, hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hp_reg,
        hlm, hfl, hloc_t, hloc_len, hmn_le, hstk, hst, hd_len, hd_le, hp_le, htyp, hseen, hdef, hca, hc, hb_top, labels, callers, senv)
    case InstrKind.call{+u, +k, +eq}:
      sim.step.call(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc,
        u, k, d, p, ps, rsp, rbp, m, peak0, rest, tail_bs, w_labels, stk, locs, mask, vs, tw, tout,
        hn_cs,
        (%eq : {wf == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{_, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, stk, locs} : Ex.Wasm.Frame}; ewf),
        edepth, hp_reg, hfs, hr8, hhi_fl, hnc, hlt, hm, hpk_lt, hb_top, hlm, hfl, hloc_t, hloc_len, hmn_le,
        hstk, hst, hd_len, hd_le,
        (%eq : {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{_, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool}; hp_le),
        (%eq : {T.As.typed(Lo.Low.code(Con{_, rest}, SimWorld.n(sw)), SimWorld.cn(sw), tw, vs) == Some{tout} : Maybe<&2, T.Out>}; htyp),
        (%eq : {T.As.seen(Lo.Low.code(Con{_, rest}, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool}; hseen),
        (%eq : {Wd.DefInit(Con{_, rest}, mask) == True{} : Bool}; hdef),
        (%eq : {Wd.CallArityOk(Con{_, rest}, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool}; hca),
        (%eq : Mc.CodeSpan(Xe.Code.bytes(Con{_, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
          SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)); hc),
        labels, callers, senv)
    case InstrKind.jump{+f, +k, +eq}:
      sim.step.jump(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc,
        f, k, d, p, ps, rsp, rbp, m, peak0, rest, tail_bs, w_labels, stk, locs, vs, tw, tout,
        hn_cs,
        (%eq : {wf == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{_, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, stk, locs} : Ex.Wasm.Frame}; ewf),
        hdepth_le, edepth, hp_reg, hfs, hr8, hhi_fl, hnc, hlt, hpk_lt, hb_top, hstk, hst, hd_len, hd_le,
        (%eq : {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{_, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool}; hp_le),
        (%eq : {T.As.typed(Lo.Low.code(Con{_, rest}, SimWorld.n(sw)), SimWorld.cn(sw), tw, vs) == Some{tout} : Maybe<&2, T.Out>}; htyp),
        (%eq : {Wd.CallArityOk(Con{_, rest}, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool}; hca),
        (%eq : Mc.CodeSpan(Xe.Code.bytes(Con{_, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
          SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)); hc),
        callers, senv)
    case InstrKind.goto{+t, +eq}:
      sim.step.goto(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc,
        t, d, p, ps, rsp, rbp, m, peak0, rest, tail_bs, w_labels, stk, locs, vs, tw, tout,
        hn_cs,
        (%eq : {wf == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{_, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, stk, locs} : Ex.Wasm.Frame}; ewf),
        hdepth_le, edepth, hp_reg, hfs, hr8, hhi_fl, hnc, hlt, hpk_lt, hb_top, hstk, hst, hd_len, hd_le,
        (%eq : {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{_, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool}; hp_le),
        (%eq : {T.As.typed(Lo.Low.code(Con{_, rest}, SimWorld.n(sw)), SimWorld.cn(sw), tw, vs) == Some{tout} : Maybe<&2, T.Out>}; htyp),
        (%eq : {Wd.CallArityOk(Con{_, rest}, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool}; hca),
        (%eq : Mc.CodeSpan(Xe.Code.bytes(Con{_, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
          SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)); hc),
        callers, senv)
    case InstrKind.if{+a, +b, +eq}:
      sim.step.if(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc,
        rsp, rbp, m, peak0, a, b, rest, tail_bs, w_labels, d, p, ps, stk, locs, mask, vs, tw, tout,
        (%eq : {wf == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{_, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, stk, locs} : Ex.Wasm.Frame}; ewf),
        hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hp_reg, hlm, hfl, hloc_t, hloc_len, hmn_le,
        hstk, hst, hd_len, hd_le,
        (%eq : {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{_, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool}; hp_le),
        (%eq : {T.As.typed(Lo.Low.code(Con{_, rest}, SimWorld.n(sw)), SimWorld.cn(sw), tw, vs) == Some{tout} : Maybe<&2, T.Out>}; htyp),
        (%eq : {T.As.seen(Lo.Low.code(Con{_, rest}, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool}; hseen),
        (%eq : {Wd.DefInit(Con{_, rest}, mask) == True{} : Bool}; hdef),
        (%eq : {Wd.CallArityOk(Con{_, rest}, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool}; hca),
        (%eq : Mc.CodeSpan(Xe.Code.bytes(Con{_, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
          SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)); hc),
        hb_top, hn_cs, labels, callers, senv)
    case InstrKind.when{+a, +eq}:
      sim.step.when(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc,
        rsp, rbp, m, peak0, a, rest, tail_bs, w_labels, d, p, ps, stk, locs, mask, vs, tw, tout,
        (%eq : {wf == Ex.Wasm.Frame{C.As.code(Lo.Low.code(Con{_, rest}, SimWorld.n(sw)), Nil{}), w_labels, 1n, stk, locs} : Ex.Wasm.Frame}; ewf),
        hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hp_reg, hlm, hfl, hloc_t, hloc_len, hmn_le,
        hstk, hst, hd_len, hd_le,
        (%eq : {U32.is_le(Ob.Depth.peak(Ob.Code.depth(Con{_, rest}, Ob.Depth{d, p, ps})), peak0) == True{} : Bool}; hp_le),
        (%eq : {T.As.typed(Lo.Low.code(Con{_, rest}, SimWorld.n(sw)), SimWorld.cn(sw), tw, vs) == Some{tout} : Maybe<&2, T.Out>}; htyp),
        (%eq : {T.As.seen(Lo.Low.code(Con{_, rest}, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool}; hseen),
        (%eq : {Wd.DefInit(Con{_, rest}, mask) == True{} : Bool}; hdef),
        (%eq : {Wd.CallArityOk(Con{_, rest}, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool}; hca),
        (%eq : Mc.CodeSpan(Xe.Code.bytes(Con{_, rest}, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
          SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)); hc),
        hb_top, hn_cs, labels, callers, senv)

def sim.step_one.normal(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +rsp: Word(64n), +rbp: Word(64n), +m: U32, +peak0: U32,
  xs: List<&2, Em.Instr>, +tail_bs: Bs(),
  +w_labels: List<&2, Ex.Wasm.Label>, +d: U32, +p: U32, +ps: U32,
  +stk: Vals(), +locs: Vals(), +mask: Wd.InitMask, +vs: List<&2, Bool>, +tw: Bool, +tout: T.Out,
  +hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  ewf: {wf == Ex.Wasm.Frame{C.As.code(Lo.Low.code(xs, SimWorld.n(sw)), Nil{}), w_labels, 1n, stk, locs} : Ex.Wasm.Frame},
  +hfs: Op.FrameStack(rbp, rsp, Ob.Ctx{m, Ob.Spills.of(peak0)}),
  +hr8: Iv.StackRange(Word.add(64n, rbp, XW.U64.from_nat(8n))),
  +hhi_fl: {U32.is_ge(St.Hi(rbp), HiFloor(List.length(&2, Ex.Wasm.Frame, wc))) == True{} : Bool},
  +hdepth_le: {Nat.is_le(List.length(&2, Ex.Wasm.Frame, wc), 15n) == True{} : Bool},
  +edepth: {Mc.Env.depth(e) == 1n+List.length(&2, Ex.Wasm.Frame, wc) : Nat},
  +hnc: {H.carry(m, Ob.Spills.of(peak0)) == False{} : Bool},
  +hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak0)), 4294967294) == True{} : Bool},
  +hm: {U32.is_lt(m, 4294967294) == True{} : Bool},
  +hpk_lt: {U32.is_lt(peak0, 2147483648) == True{} : Bool},
  +hp_reg: Iv.PinnedRegs(rs, rsp, rbp),
  +hlm: Wd.LocalsMatch(xb, rbp, locs, mask, 0),
  +hfl: Op.LocalsFit(0, locs, m),
  +hloc_t: Xs.AllTyped(locs, tw),
  +hloc_len: {List.length(&2, Sx.Wasm.Value, locs) == U32.to_nat(m) : Nat},
  +hmn_le: {U32.is_le(Wd.InitMask.n(mask), m) == True{} : Bool},
  +hstk: Iv.StackRel(rs, xb, rbp, Ob.Ctx{m, Ob.Spills.of(peak0)}, stk),
  +hst: Wd.StackTyped(stk, vs),
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hd_le: {U32.is_le(d, p) == True{} : Bool},
  hp_le: {U32.is_le(Ob.Depth.peak(Ob.Code.depth(xs, Ob.Depth{d, p, ps})), peak0) == True{} : Bool},
  htyp: {T.As.typed(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), tw, vs) == Some{tout} : Maybe<&2, T.Out>},
  hseen: {T.As.seen(Lo.Low.code(xs, SimWorld.n(sw)), SimWorld.cn(sw), U32.to_nat(m)) == True{} : Bool},
  hdef: {Wd.DefInit(xs, mask) == True{} : Bool},
  hca: {Wd.CallArityOk(xs, SimWorld.n(sw), SimWorld.cn(sw)) == True{} : Bool},
  hc: Mc.CodeSpan(Xe.Code.bytes(xs, Ob.Ctx{m, Ob.Spills.of(peak0)}, d, SimWorld.n(sw), tail_bs),
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs)),
  +hb_top: {XW.U64.le_u(Iv.SlotAddr(rbp, 1), SimWorld.bound_top(sw)) == True{} : Bool},
  labels: SimLabels<Ob.Ctx{m, Ob.Spills.of(peak0)}, m, peak0, SimWorld.n(sw), SimWorld.cn(sw), tw, w_labels, tail_bs, tout, mask>,
  callers: SimCallers<sw, xb, wc, rbp, tw>,
  senv: SimEnv<sw, e, xb, ws>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>:
  match xs ewf hp_le htyp hseen hdef hca hc:
    case Nil{} ewf0 _ ht0 _ _ _ hc0:
      sim.step.nil(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc,
        rsp, rbp, m, peak0, tail_bs, w_labels, d, p, ps, stk, locs, mask, vs, tw, tout,
        ewf0, hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hp_reg,
        hlm, hfl, hloc_t, hloc_len, hstk, hst, ht0, hc0, hb_top, hn_cs, labels, callers, senv)
    case Con{+x, +rest} ewf0 hp0 ht0 hs0 hd0 hca0 hc0:
      sim.step_one.con(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc,
        rsp, rbp, m, peak0, x, rest, tail_bs, w_labels, d, p, ps, stk, locs, mask, vs, tw, tout,
        hn_cs, ewf0, hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hp_reg,
        hlm, hfl, hloc_t, hloc_len, hmn_le, hstk, hst, hd_len, hd_le, hp0, ht0, hs0, hd0, hca0, hc0, hb_top, labels, callers, senv, instr_kind(x))

def sim.step_one(+sw: SimWorld, +f_rem: Nat, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +hn_cs: {Nat.is_le(1n+f_rem, n_cs) == True{} : Bool},
  senv: SimEnv<sw, e, xb, ws>,
  frame: SimFrame<sw, e, rs, xb, ws, wf, wc>) ->
  SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>:
  match frame:
    case SimFrame.empty{+locs, ewf, hc}:
      sim.step.empty(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc, locs, ewf, hc, senv)
    case SimFrame.normal{+rsp, +rbp, +m, +peak0, +xs, +tail_bs, +w_labels, +d, +p, +ps, +stk, +locs, +mask, +vs, +tw, +tout,
        ewf, hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hp_reg,
        hlm, hfl, hloc_t, hloc_len, hmn_le, hstk, hst, hd_len, hd_le, hp_le, htyp, hseen, hdef, hca, hc, hb_top, labels, callers}:
      sim.step_one.normal(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc,
        rsp, rbp, m, peak0, xs, tail_bs, w_labels, d, p, ps, stk, locs, mask, vs, tw, tout,
        hn_cs, ewf, hfs, hr8, hhi_fl, hdepth_le, edepth, hnc, hlt, hm, hpk_lt, hp_reg,
        hlm, hfl, hloc_t, hloc_len, hmn_le, hstk, hst, hd_len, hd_le, hp_le, htyp, hseen, hdef, hca, hc, hb_top, labels, callers, senv)

# ======================================================================================
# Section 4: Recursive Driver (sim.run) and Top-Level Export Invocation (sim.call_export)
# ======================================================================================

def sim.run.step(f_rem: Nat, +sw: SimWorld, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  go: @+n_cs1: Nat -> @+e1: Mc.Env -> @+rs1: XE.Regs -> @+xb1: XM.Bytes -> @+bits1: List<&2, Bool> -> @+ws1: Ex.Wasm.Store ->
      @+wf1: Ex.Wasm.Frame -> @+wc1: List<&2, Ex.Wasm.Frame> ->
      {Nat.is_le(f_rem, n_cs1) == True{} : Bool} -> SimEnv<sw, e1, xb1, ws1> -> SimFrame<sw, e1, rs1, xb1, ws1, wf1, wc1> ->
      SimOut<sw, f_rem, 1n+n_vm, n_cs1, e1, rs1, xb1, bits1, ws1, wf1, wc1>,
  step: SimStep<sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>) ->
  SimOut<sw, 1n+f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>:
  match step:
    case SimStep.stop{out}: out
    case SimStep.next{+k1, +n_cs1, +e1, +rs1, +xb1, +bits1, +ws1, +wf1, +wc1, hn_cs1, ew_step, hs1, hk1_hi, hcred, senv1, frame1}:
      sim_out.prepend(sw, f_rem, n_vm, n_cs, n_cs1, e, rs, xb, bits, ws, wf, wc,
        k1, e1, rs1, xb1, bits1, ws1, wf1, wc1, ew_step, hs1, hk1_hi, hcred,
        go(n_cs1, e1, rs1, xb1, bits1, ws1, wf1, wc1, hn_cs1, senv1, frame1))

def sim.run(f_vm: Nat, +sw: SimWorld, +n_vm: Nat, +n_cs: Nat,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ws: Ex.Wasm.Store,
  +wf: Ex.Wasm.Frame, +wc: List<&2, Ex.Wasm.Frame>,
  +hn_cs: {Nat.is_le(f_vm, n_cs) == True{} : Bool},
  senv: SimEnv<sw, e, xb, ws>,
  frame: SimFrame<sw, e, rs, xb, ws, wf, wc>) ->
  SimOut<sw, f_vm, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc>:
  match f_vm hn_cs:
    case 0n _:
      SimOut.not_done{0n, Mc.StateOf(e, rs, xb, bits), {==}, XSt.steps.refl(Mc.StateOf(e, rs, xb, bits)), K.le.of_zero(TotalLabels(wf, wc))}
    case 1n++f_rem h_cs:
      sim.run.step(f_rem, sw, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc,
        +n_cs1 => +e1 => +rs1 => +xb1 => +bits1 => +ws1 => +wf1 => +wc1 => h1 => se1 => fr1 =>
          sim.run(f_rem, sw, 1n+n_vm, n_cs1, e1, rs1, xb1, bits1, ws1, wf1, wc1, h1, se1, fr1),
        sim.step_one(sw, f_rem, n_vm, n_cs, e, rs, xb, bits, ws, wf, wc, h_cs, senv, frame))

# --- Export Invocation (used by x86_stub for alloc, run, save, load) ---

type ExportOut<+sw: SimWorld, +f_vm: Nat, +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>, +ws0: Ex.Wasm.Store,
  +func: Sx.Wasm.Func, +args: Vals()> is Data:
  ExportOut.done{
    k_x86: Nat, n_end: Nat, v_ret: Sx.Wasm.Value,
    e_end: Mc.Env, rs_end: XE.Regs, xb_end: XM.Bytes, bits_end: List<&2, Bool>, ws_end: Ex.Wasm.Store, cs_end: List<&2, Nat>,
    ew: {Wm.Wasm.call(f_vm, SimWorld.fx(sw), 1n, func, args, ws0, List.replicate(Nat, 1n+f_vm, 16n)) == Wm.Wasm.Call.done{[v_ret], ws_end, cs_end, n_end} : Wm.Wasm.Call},
    hsteps: XSt.Steps(k_x86, Mc.StateOf(e0, rs0, xb0, bits0), Mc.StateOf(e_end, rs_end, xb_end, bits_end)),
    hlo: {Nat.is_le(n_end, k_x86) == True{} : Bool},
    hhi: {Nat.is_le(k_x86, Nat.mul(1n+f_vm, K_step(SimWorld.w(sw)))) == True{} : Bool},
    hv_t: Wd.ValTyped(v_ret, SimWorld.tw_top(sw)),
    erax: {XE.Regs.get(rs_end, 0) == St.Val64(v_ret) : Word(64n)},
    erip: {XE.Regs.rip(rs_end) == SimWorld.rip_top(sw) : Word(64n)},
    hpin: Iv.PinnedRegs(rs_end, SimWorld.rsp_top(sw), SimWorld.rbp_top(sw)),
    edepth: {Mc.Env.depth(e_end) == 0n : Nat},
    senv_end: SimEnv<sw, e_end, xb_end, ws_end>}

  ExportOut.trap{
    k_x86: Nat, s_pre: XE.State, ws_end: Ex.Wasm.Store, cs_end: List<&2, Nat>,
    ew: {Wm.Wasm.call(f_vm, SimWorld.fx(sw), 1n, func, args, ws0, List.replicate(Nat, 1n+f_vm, 16n)) == Wm.Wasm.Call.trap{ws_end, cs_end} : Wm.Wasm.Call},
    hsteps: XSt.Steps(k_x86, Mc.StateOf(e0, rs0, xb0, bits0), s_pre),
    htrap: {XE.Exec.step(s_pre) == XE.Step.trap{} : XE.Step},
    hhi: {Nat.is_le(1n+k_x86, Nat.mul(1n+f_vm, K_step(SimWorld.w(sw)))) == True{} : Bool}}

  ExportOut.x86_oos{
    k_x86: Nat, s_pre: XE.State,
    hsteps: XSt.Steps(k_x86, Mc.StateOf(e0, rs0, xb0, bits0), s_pre),
    hoos: {XE.Exec.step(s_pre) == XE.Step.out_of_stack{} : XE.Step},
    hhi: {Nat.is_le(1n+k_x86, Nat.mul(1n+f_vm, K_step(SimWorld.w(sw)))) == True{} : Bool},
    hholds_f: {X86.X86.holds(SimWorld.e0_calls(sw), 16n) == False{} : Bool}}

  ExportOut.not_done{
    k_x86: Nat, s_end: XE.State,
    ew: {Wm.Wasm.call(f_vm, SimWorld.fx(sw), 1n, func, args, ws0, List.replicate(Nat, 1n+f_vm, 16n)) == Wm.Wasm.Call.not_done{} : Wm.Wasm.Call},
    hsteps: XSt.Steps(k_x86, Mc.StateOf(e0, rs0, xb0, bits0), s_end),
    hlo: {Nat.is_le(f_vm, k_x86) == True{} : Bool}}

  ExportOut.vm_oos{
    ws_end: Ex.Wasm.Store, cs_end: List<&2, Nat>,
    ew: {Wm.Wasm.call(f_vm, SimWorld.fx(sw), 1n, func, args, ws0, List.replicate(Nat, 1n+f_vm, 16n)) == Wm.Wasm.Call.out_of_stack{ws_end, cs_end} : Wm.Wasm.Call}}

def reg_args.set_rsp(vs: Vals(), +rs: XE.Regs, +i: U32, +v4: Word(64n),
  hfit: Op.LocalsFit(i, vs, 8), h: Ca.RegArgs(rs, i, vs)) -> Ca.RegArgs(XE.Regs.set(rs, 4, v4), i, vs):
  match vs hfit h:
    case Nil{} _ _: Unit{}
    case Con{+v, +rest} pf p:
      (+hi8, pf_r) = pf
      (h0, hr) = p
      (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs, 4, v4), Ob.Slot.reg(i)), XE.Regs.get(rs, Ob.Slot.reg(i)), St.Val64(v),
         St.regs.get.set.ne(rs, 4, Ob.Slot.reg(i), v4, {==}, Ca.slot_reg.lt16(i, hi8), Q.eq.sym(Ob.Slot.reg(i), 4, False{}, St.slot_reg.ne_reserved(i, 4, hi8, {==}))), h0),
       reg_args.set_rsp(rest, rs, U32.inc(i), v4, pf_r, hr))

def nat.lt_false_of_le(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+_ _: {==}
    case 1n+pa 0n h0: K.ff({Nat.is_lt(0n, 1n+pa) == False{} : Bool}, h0)
    case 1n+pa 1n+pb h0: nat.lt_false_of_le(pa, pb, h0)

def u32.lt_8_false(+p: U32, h: {U32.is_le(p, 8) == True{} : Bool}) -> {U32.is_lt(8, p) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(8, p), Nat.is_lt(8n, U32.to_nat(p)), Wd.u32.lt.to_nat_eq(8, p)) : {_ == False{} : Bool}
  nat.lt_false_of_le(U32.to_nat(p), 8n, (%Wd.u32.le.to_nat_eq(p, 8) : {_ == True{} : Bool}; h))

def nat.min_of_le(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.min(a, b) == a : Nat}:
  match a b h:
    case 0n _ _: {==}
    case 1n+pa 0n h0: K.ff({0n == 1n+pa : Nat}, h0)
    case 1n+pa 1n+pb h0: Equal.cong(Nat, Nat, z => 1n+z, Nat.min(pa, pb), pa, nat.min_of_le(pa, pb, h0))

def nat.sub_zero(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def sim_out.to_export(+sw: SimWorld, +f_vm: Nat,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>, +ws0: Ex.Wasm.Store,
  +k_pre: Nat, +e1: Mc.Env, +rs1: XE.Regs, +xb1: XM.Bytes,
  +func: Sx.Wasm.Func, +args: Vals(), +wf1: Ex.Wasm.Frame,
  +hk_pre_le: {Nat.is_le(k_pre, K_step(SimWorld.w(sw))) == True{} : Bool},
  +etl0: {TotalLabels(wf1, Nil{}) == 0n : Nat},
  +ew_call: {Wm.Wasm.call(f_vm, SimWorld.fx(sw), 1n, func, args, ws0, List.replicate(Nat, 1n+f_vm, 16n)) ==
             Wm.Wasm.call.go(f_vm, 0n, SimWorld.fx(sw), [wf1], ws0, List.replicate(Nat, f_vm, 16n)) : Wm.Wasm.Call},
  +hs_pre: XSt.Steps(k_pre, Mc.StateOf(e0, rs0, xb0, bits0), Mc.StateOf(e1, rs1, xb1, bits0)),
  out: SimOut<sw, f_vm, 0n, f_vm, e1, rs1, xb1, bits0, ws0, wf1, Nil{}>) ->
  ExportOut<sw, f_vm, e0, rs0, xb0, bits0, ws0, func, args>:
  match out:
    case SimOut.done{+k2, +n_end, +v_ret, +e_end, +rs_end, +xb_end, +bits_end, +ws_end, +cs_end,
        ew2, hs2, hlo2, hhi2, hvt, erax, erip, hpin, edep, senv_end}:
      +ks = K_step(SimWorld.w(sw))
      +hlo_n: {Nat.is_le(n_end, k2) == True{} : Bool} =
        (%nat.sub_zero(n_end) : {Nat.is_le(_, k2) == True{} : Bool};
         %K.add.comm(k2, 0n) : {Nat.is_le(Nat.sub(n_end, 0n), _) == True{} : Bool};
         %etl0 : {Nat.is_le(Nat.sub(n_end, 0n), Nat.add(k2, _)) == True{} : Bool}; hlo2)
      +hlo_tot: {Nat.is_le(n_end, Nat.add(k_pre, k2)) == True{} : Bool} =
        K.le.trans(n_end, k2, Nat.add(k_pre, k2), hlo_n,
          (%K.add.comm(k2, k_pre) : {Nat.is_le(k2, _) == True{} : Bool}; K.le.add(k2, k_pre)))
      ExportOut.done{Nat.add(k_pre, k2), n_end, v_ret, e_end, rs_end, xb_end, bits_end, ws_end, cs_end,
        Equal.trans(Wm.Wasm.Call, Wm.Wasm.call(f_vm, SimWorld.fx(sw), 1n, func, args, ws0, List.replicate(Nat, 1n+f_vm, 16n)),
          Wm.Wasm.call.go(f_vm, 0n, SimWorld.fx(sw), [wf1], ws0, List.replicate(Nat, f_vm, 16n)),
          Wm.Wasm.Call.done{[v_ret], ws_end, cs_end, n_end}, ew_call, ew2),
        XSt.steps.trans(k_pre, k2, Mc.StateOf(e0, rs0, xb0, bits0), Mc.StateOf(e1, rs1, xb1, bits0), Mc.StateOf(e_end, rs_end, xb_end, bits_end), hs_pre, hs2),
        hlo_tot, Ca.nat.le.add_both(k_pre, ks, k2, Nat.mul(f_vm, ks), hk_pre_le, hhi2),
        hvt, erax, erip, hpin, edep, senv_end}
    case SimOut.trap{+k2, +s_pre, +ws_end, +cs_end, ew2, hs2, htr, hhi2}:
      +ks = K_step(SimWorld.w(sw))
      +hhi_tot: {Nat.is_le(1n+Nat.add(k_pre, k2), Nat.add(ks, Nat.mul(f_vm, ks))) == True{} : Bool} =
        (%K.add.succ(k_pre, k2) : {Nat.is_le(_, Nat.add(ks, Nat.mul(f_vm, ks))) == True{} : Bool};
         Ca.nat.le.add_both(k_pre, ks, 1n+k2, Nat.mul(f_vm, ks), hk_pre_le, hhi2))
      ExportOut.trap{Nat.add(k_pre, k2), s_pre, ws_end, cs_end,
        Equal.trans(Wm.Wasm.Call, Wm.Wasm.call(f_vm, SimWorld.fx(sw), 1n, func, args, ws0, List.replicate(Nat, 1n+f_vm, 16n)),
          Wm.Wasm.call.go(f_vm, 0n, SimWorld.fx(sw), [wf1], ws0, List.replicate(Nat, f_vm, 16n)),
          Wm.Wasm.Call.trap{ws_end, cs_end}, ew_call, ew2),
        XSt.steps.trans(k_pre, k2, Mc.StateOf(e0, rs0, xb0, bits0), Mc.StateOf(e1, rs1, xb1, bits0), s_pre, hs_pre, hs2),
        htr, hhi_tot}
    case SimOut.x86_oos{+k2, +s_pre, hs2, hoos, hhi2, hhf}:
      +ks = K_step(SimWorld.w(sw))
      +hhi_tot: {Nat.is_le(1n+Nat.add(k_pre, k2), Nat.add(ks, Nat.mul(f_vm, ks))) == True{} : Bool} =
        (%K.add.succ(k_pre, k2) : {Nat.is_le(_, Nat.add(ks, Nat.mul(f_vm, ks))) == True{} : Bool};
         Ca.nat.le.add_both(k_pre, ks, 1n+k2, Nat.mul(f_vm, ks), hk_pre_le, hhi2))
      ExportOut.x86_oos{Nat.add(k_pre, k2), s_pre,
        XSt.steps.trans(k_pre, k2, Mc.StateOf(e0, rs0, xb0, bits0), Mc.StateOf(e1, rs1, xb1, bits0), s_pre, hs_pre, hs2),
        hoos, hhi_tot, hhf}
    case SimOut.not_done{+k2, +s_end, ew2, hs2, hlo2}:
      +hlo_n: {Nat.is_le(f_vm, k2) == True{} : Bool} =
        (%K.add.comm(k2, 0n) : {Nat.is_le(f_vm, _) == True{} : Bool};
         %etl0 : {Nat.is_le(f_vm, Nat.add(k2, _)) == True{} : Bool}; hlo2)
      +hlo_tot: {Nat.is_le(f_vm, Nat.add(k_pre, k2)) == True{} : Bool} =
        K.le.trans(f_vm, k2, Nat.add(k_pre, k2), hlo_n,
          (%K.add.comm(k2, k_pre) : {Nat.is_le(k2, _) == True{} : Bool}; K.le.add(k2, k_pre)))
      ExportOut.not_done{Nat.add(k_pre, k2), s_end,
        Equal.trans(Wm.Wasm.Call, Wm.Wasm.call(f_vm, SimWorld.fx(sw), 1n, func, args, ws0, List.replicate(Nat, 1n+f_vm, 16n)),
          Wm.Wasm.call.go(f_vm, 0n, SimWorld.fx(sw), [wf1], ws0, List.replicate(Nat, f_vm, 16n)),
          Wm.Wasm.Call.not_done{}, ew_call, ew2),
        XSt.steps.trans(k_pre, k2, Mc.StateOf(e0, rs0, xb0, bits0), Mc.StateOf(e1, rs1, xb1, bits0), s_end, hs_pre, hs2),
        hlo_tot}
    case SimOut.vm_oos{+ws_end, +cs_end, ew2}:
      ExportOut.vm_oos{ws_end, cs_end,
        Equal.trans(Wm.Wasm.Call, Wm.Wasm.call(f_vm, SimWorld.fx(sw), 1n, func, args, ws0, List.replicate(Nat, 1n+f_vm, 16n)),
          Wm.Wasm.call.go(f_vm, 0n, SimWorld.fx(sw), [wf1], ws0, List.replicate(Nat, f_vm, 16n)),
          Wm.Wasm.Call.out_of_stack{ws_end, cs_end}, ew_call, ew2)}

def sim.call_export.entered(+sw: SimWorld, +f_vm: Nat,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>, +ws0: Ex.Wasm.Store,
  +e1: Mc.Env, +rs1: XE.Regs, +xb1: XM.Bytes,
  +rsp_top: Word(64n), +rbp_top: Word(64n), +rsp1: Word(64n), +rip1: Word(64n), +rbp1: Word(64n),
  +s: Sl.Slot, +func: Sx.Wasm.Func, +reg_vs: Vals(), +tw_top: Bool,
  +ew_cal: {Wm.Wasm.call(f_vm, SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+f_vm, 16n)) ==
            Wm.Wasm.call.go(f_vm, 0n, SimWorld.fx(sw), [CalleeFrame(s, SimWorld.n(sw), reg_vs)], ws0, List.replicate(Nat, f_vm, 16n)) : Wm.Wasm.Call},
  +erbp_top: {rbp_top == SimWorld.rbp_top(sw) : Word(64n)},
  +ersp_top: {rsp_top == SimWorld.rsp_top(sw) : Word(64n)},
  +erip_top: {rip1 == SimWorld.rip_top(sw) : Word(64n)},
  +ebound_top: {rsp1 == SimWorld.bound_top(sw) : Word(64n)},
  +etw_top: {tw_top == SimWorld.tw_top(sw) : Bool},
  +edepth1: {Mc.Env.depth(e1) == 1n : Nat},
  +ersp1_def: {rsp1 == Word.sub(64n, rsp_top, XW.U64.from_nat(8n)) : Word(64n)},
  +erbp1_def: {rbp1 == Word.sub(64n, rsp1, XW.U64.from_nat(8n)) : Word(64n)},
  +er4_1: {XE.Regs.get(rs1, 4) == rsp1 : Word(64n)},
  +er5_1: {XE.Regs.get(rs1, 5) == rbp_top : Word(64n)},
  +hret_mem1: {St.Bytes.load64(xb1, rsp1) == rip1 : Word(64n)},
  +hhi_rsp1: {U32.is_ge(St.Hi(rsp1), 28681) == True{} : Bool},
  +hhi_rbp1: {U32.is_ge(St.Hi(rbp1), 32766) == True{} : Bool},
  +hal_rsp1: St.Aligned8(rsp1),
  +hle_rsp1: {XW.U64.le_u(rsp1, XEl.Stack.rsp()) == True{} : Bool},
  +hle_reg_8: {Nat.is_le(List.length(&2, Sx.Wasm.Value, reg_vs), 8n) == True{} : Bool},
  +hs_call: XSt.Steps(1n, Mc.StateOf(e0, rs0, xb0, bits0), Mc.StateOf(e1, rs1, xb1, bits0)),
  senv1: SimEnv<sw, e1, xb1, ws0>,
  ent: EnterOk<sw, e1, rs1, xb1, bits0, s, reg_vs, Nil{}, tw_top>) ->
  ExportOut<sw, f_vm, e0, rs0, xb0, bits0, ws0, func, reg_vs>:
  match ent:
    case EnterOk.empty{es, hc_ud2}:
      +wf1 = CalleeFrame(s, SimWorld.n(sw), reg_vs)
      +ewf1: {wf1 == Ex.Wasm.Frame{[Sx.Wasm.Instr.unreachable{}], Nil{}, 1n, Nil{},
              List.append(&2, Sx.Wasm.Value, reg_vs, Ex.Wasm.defaults(F.Locals.types(Wd.Body.ls(Sl.Slot.body(Sl.Slot.empty{})))))} : Ex.Wasm.Frame} =
        (%Equal.sym(Sl.Slot, s, Sl.Slot.empty{}, es) : {CalleeFrame(_, SimWorld.n(sw), reg_vs) == Ex.Wasm.Frame{[Sx.Wasm.Instr.unreachable{}], Nil{}, 1n, Nil{},
                List.append(&2, Sx.Wasm.Value, reg_vs, Ex.Wasm.defaults(F.Locals.types(Wd.Body.ls(Sl.Slot.body(Sl.Slot.empty{})))))} : Ex.Wasm.Frame}; {==})
      +etl0: {TotalLabels(wf1, Nil{}) == 0n : Nat} =
        Equal.cong(Ex.Wasm.Frame, Nat, z => TotalLabels(z, Nil{}), wf1,
          Ex.Wasm.Frame{[Sx.Wasm.Instr.unreachable{}], Nil{}, 1n, Nil{},
            List.append(&2, Sx.Wasm.Value, reg_vs, Ex.Wasm.defaults(F.Locals.types(Wd.Body.ls(Sl.Slot.body(Sl.Slot.empty{})))))}, ewf1)
      +frame1: SimFrame<sw, e1, rs1, xb1, ws0, wf1, Nil{}> = SimFrame.empty{
        List.append(&2, Sx.Wasm.Value, reg_vs, Ex.Wasm.defaults(F.Locals.types(Wd.Body.ls(Sl.Slot.body(Sl.Slot.empty{}))))), ewf1, hc_ud2}
      sim_out.to_export(sw, f_vm, e0, rs0, xb0, bits0, ws0, 1n, e1, rs1, xb1, func, reg_vs, wf1,
        nat.le.k_step(SimWorld.w(sw), 1n, {==}), etl0, ew_cal, hs_call,
        sim.run(f_vm, sw, 0n, f_vm, e1, rs1, xb1, bits0, ws0, wf1, Nil{}, K.le.refl(f_vm), senv1, frame1))
    case EnterOk.body{+k2, +rs2, +xb2, +m, +peak0, +xs, +locs, +mask, +tout,
        _, hk2_le, hs2, hbelow2, erbp_m2, ecal0, hfs2, hnc2, hlt2, hm2, hpk_lt2, hpin2,
        hlm2, hfl2, hloc_t2, hloc_len2, hmn_le2, hpk_ge2, htyp2, hseen2, hdef2, hca2, hc2, hret2}:
      +eapp_nil: {K.app(Sx.Wasm.Value, reg_vs, Nil{}) == reg_vs : Vals()} = K.app.nil(Sx.Wasm.Value, reg_vs)
      +erbp1_eq: {Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)) == rbp1 : Word(64n)} =
        Equal.trans(Word(64n), Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), Word.sub(64n, rsp1, XW.U64.from_nat(8n)), rbp1,
          Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs1, 4), rsp1, er4_1),
          Equal.sym(Word(64n), rbp1, Word.sub(64n, rsp1, XW.U64.from_nat(8n)), erbp1_def))
      +hbelow2_r: Op.BelowEq(xb1, xb2, rbp1) = (%erbp1_eq : Op.BelowEq(xb1, xb2, _); hbelow2)
      +hfs2_r: Op.FrameStack(rbp1, Iv.SlotAddr(rbp1, Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(peak0)})), Ob.Ctx{m, Ob.Spills.of(peak0)}) =
        (%erbp1_eq : Op.FrameStack(_, Iv.SlotAddr(_, Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(peak0)})), Ob.Ctx{m, Ob.Spills.of(peak0)}); hfs2)
      +hpin2_r: Iv.PinnedRegs(rs2, Iv.SlotAddr(rbp1, Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(peak0)})), rbp1) =
        (%erbp1_eq : Iv.PinnedRegs(rs2, Iv.SlotAddr(_, Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(peak0)})), _); hpin2)
      +hlm2_r: Wd.LocalsMatch(xb2, rbp1, locs, mask, 0) = (%erbp1_eq : Wd.LocalsMatch(xb2, _, locs, mask, 0); hlm2)
      +erbp_m2_r: {St.Bytes.load64(xb2, rbp1) == SimWorld.rbp_top(sw) : Word(64n)} =
        Equal.trans(Word(64n), St.Bytes.load64(xb2, rbp1), rbp_top, SimWorld.rbp_top(sw),
          Equal.trans(Word(64n), St.Bytes.load64(xb2, rbp1), XE.Regs.get(rs1, 5), rbp_top,
            (%erbp1_eq : {St.Bytes.load64(xb2, _) == XE.Regs.get(rs1, 5) : Word(64n)}; erbp_m2), er5_1), erbp_top)
      +ersp1_add8: {Word.add(64n, rbp1, XW.U64.from_nat(8n)) == rsp1 : Word(64n)} =
        Equal.trans(Word(64n), Word.add(64n, rbp1, H.W64(0, 8)), Word.add(64n, Word.sub(64n, rsp1, H.W64(0, 8)), H.W64(0, 8)), rsp1,
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, H.W64(0, 8)), rbp1, Word.sub(64n, rsp1, H.W64(0, 8)), erbp1_def),
          N.sub.add(64n, rsp1, H.W64(0, 8), True{}))
      +ersp_top_add: {Word.add(64n, Word.add(64n, rbp1, XW.U64.from_nat(8n)), XW.U64.from_nat(8n)) == SimWorld.rsp_top(sw) : Word(64n)} =
        Equal.trans(Word(64n), Word.add(64n, Word.add(64n, rbp1, H.W64(0, 8)), H.W64(0, 8)), rsp_top, SimWorld.rsp_top(sw),
          Equal.trans(Word(64n), Word.add(64n, Word.add(64n, rbp1, H.W64(0, 8)), H.W64(0, 8)), Word.add(64n, rsp1, H.W64(0, 8)), rsp_top,
            Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, H.W64(0, 8)), Word.add(64n, rbp1, H.W64(0, 8)), rsp1, ersp1_add8),
            Equal.trans(Word(64n), Word.add(64n, rsp1, H.W64(0, 8)), Word.add(64n, Word.sub(64n, rsp_top, H.W64(0, 8)), H.W64(0, 8)), rsp_top,
              Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, H.W64(0, 8)), rsp1, Word.sub(64n, rsp_top, H.W64(0, 8)), ersp1_def),
              N.sub.add(64n, rsp_top, H.W64(0, 8), True{}))), ersp_top)
      +hr8_1: Iv.StackRange(Word.add(64n, rbp1, XW.U64.from_nat(8n))) =
        (%Equal.sym(Word(64n), Word.add(64n, rbp1, XW.U64.from_nat(8n)), rsp1, ersp1_add8) : Iv.StackRange(_);
         (Op.u32.le.to_ge(St.Hi(rsp1), 28672, Op.u32.le.trans(28672, 28681, St.Hi(rsp1), {==}, Op.u32.ge.to_le(St.Hi(rsp1), 28681, hhi_rsp1))), hle_rsp1))
      +hrbp1_lt_rsp1: {XW.U64.lt_u(rbp1, rsp1) == True{} : Bool} =
        (%ersp1_add8 : {XW.U64.lt_u(rbp1, _) == True{} : Bool};
         rbp.lt_rbp8(rbp1, hr8_1, Op.u32.le.to_ge(St.Hi(rbp1), 28681, Op.u32.le.trans(28681, 32766, St.Hi(rbp1), {==}, Op.u32.ge.to_le(St.Hi(rbp1), 32766, hhi_rbp1))),
           fs.le(rbp1, Iv.SlotAddr(rbp1, Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(peak0)})), Ob.Ctx{m, Ob.Spills.of(peak0)}, hfs2_r)))
      +hrbp1_le_top: {XW.U64.le_u(rbp1, SimWorld.bound_top(sw)) == True{} : Bool} =
        (%ebound_top : {XW.U64.le_u(rbp1, _) == True{} : Bool}; w64.lt_to_le(rbp1, rsp1, hrbp1_lt_rsp1))
      +hret_mem2: {St.Bytes.load64(xb2, Word.add(64n, rbp1, XW.U64.from_nat(8n))) == SimWorld.rip_top(sw) : Word(64n)} =
        (%Equal.sym(Word(64n), Word.add(64n, rbp1, XW.U64.from_nat(8n)), rsp1, ersp1_add8) : {St.Bytes.load64(xb2, _) == SimWorld.rip_top(sw) : Word(64n)};
         Equal.trans(Word(64n), St.Bytes.load64(xb2, rsp1), rip1, SimWorld.rip_top(sw),
           Equal.trans(Word(64n), St.Bytes.load64(xb2, rsp1), St.Bytes.load64(xb1, rsp1), rip1,
             Op.below.load64_gt(xb1, xb2, rbp1, rsp1, hal_rsp1, hrbp1_lt_rsp1, hbelow2_r), hret_mem1), erip_top))
      +hsenv2 = sim_env.below(sw, e1, xb1, xb2, ws0, rbp1, hrbp1_le_top, hbelow2_r, senv1)
      +hs1_lt_top: {XW.U64.le_u(Iv.SlotAddr(rbp1, 1), SimWorld.bound_top(sw)) == True{} : Bool} =
        Iv.cmp.trans.le(64n, Iv.SlotAddr(rbp1, 1), rbp1, SimWorld.bound_top(sw),
          w64.lt_to_le(Iv.SlotAddr(rbp1, 1), rbp1,
            slot_addr1.lt_self(rbp1, fs.hi(rbp1, Iv.SlotAddr(rbp1, Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(peak0)})), Ob.Ctx{m, Ob.Spills.of(peak0)}, hfs2_r),
              fs.le(rbp1, Iv.SlotAddr(rbp1, Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(peak0)})), Ob.Ctx{m, Ob.Spills.of(peak0)}, hfs2_r))), hrbp1_le_top)
      +wf1 = CalleeFrame(s, SimWorld.n(sw), reg_vs)
      +ewf1: {wf1 == Ex.Wasm.Frame{C.As.code(Lo.Low.code(xs, SimWorld.n(sw)), Nil{}), Nil{}, 1n, Nil{}, locs} : Ex.Wasm.Frame} =
        (%eapp_nil : {CalleeFrame(s, SimWorld.n(sw), _) == Ex.Wasm.Frame{C.As.code(Lo.Low.code(xs, SimWorld.n(sw)), Nil{}), Nil{}, 1n, Nil{}, locs} : Ex.Wasm.Frame}; ecal0)
      +etl0: {TotalLabels(wf1, Nil{}) == 0n : Nat} =
        Equal.cong(Ex.Wasm.Frame, Nat, z => TotalLabels(z, Nil{}), wf1,
          Ex.Wasm.Frame{C.As.code(Lo.Low.code(xs, SimWorld.n(sw)), Nil{}), Nil{}, 1n, Nil{}, locs}, ewf1)
      +hk_pre_le: {Nat.is_le(1n+k2, K_step(SimWorld.w(sw))) == True{} : Bool} =
        nat.le.k_step(SimWorld.w(sw), 1n+k2,
          K.le.trans(1n+k2, 16n, 64n,
            K.le.trans(k2, Nat.add(7n, Nat.add(List.length(&2, Sx.Wasm.Value, reg_vs), 0n)), 15n, hk2_le,
              (%Equal.sym(Nat, Nat.add(List.length(&2, Sx.Wasm.Value, reg_vs), 0n), List.length(&2, Sx.Wasm.Value, reg_vs), K.add.comm(List.length(&2, Sx.Wasm.Value, reg_vs), 0n)) : {Nat.is_le(Nat.add(7n, _), 15n) == True{} : Bool};
               Ca.nat.le.add_both(7n, 7n, List.length(&2, Sx.Wasm.Value, reg_vs), 8n, {==}, hle_reg_8))), {==}))
      +frame1: SimFrame<sw, e1, rs2, xb2, ws0, wf1, Nil{}> =
        SimFrame.normal{Iv.SlotAddr(rbp1, Ob.Frame.slots(Ob.Ctx{m, Ob.Spills.of(peak0)})), rbp1, m, peak0,
          xs, Xe.Pure.bytes(o => Ob.X.epilogue(o), Nil{}), Nil{}, 0, 0, 0, Nil{}, locs, mask, Nil{}, tw_top, tout,
          ewf1, hfs2_r, hr8_1, hhi_rbp1, {==}, edepth1, hnc2, hlt2, hm2, hpk_lt2, hpin2_r,
          hlm2_r, hfl2, hloc_t2, hloc_len2, hmn_le2, Unit{}, Unit{}, {==}, {==}, hpk_ge2, htyp2, hseen2, hdef2, hca2, hc2, hs1_lt_top,
          SimLabels.nil{{==}, {==}, hret2},
          SimCallers.top{{==}, etw_top, erbp_m2_r, hret_mem2, ersp_top_add, hrbp1_le_top}}
      sim_out.to_export(sw, f_vm, e0, rs0, xb0, bits0, ws0, 1n+k2, e1, rs2, xb2, func, reg_vs, wf1,
        hk_pre_le, etl0, ew_cal,
        XSt.steps.trans(1n, k2, Mc.StateOf(e0, rs0, xb0, bits0), Mc.StateOf(e1, rs1, xb1, bits0), Mc.StateOf(e1, rs2, xb2, bits0), hs_call, hs2),
        sim.run(f_vm, sw, 0n, f_vm, e1, rs2, xb2, bits0, ws0, wf1, Nil{}, K.le.refl(f_vm), hsenv2, frame1))

def sim.call_export.grant(gr: Bool, +sw: SimWorld, +f_vm: Nat,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>, +ws0: Ex.Wasm.Store,
  +idx: U32, +p_ar: U32, +s: Sl.Slot, +code_va: Word(64n), +func: Sx.Wasm.Func, +reg_vs: Vals(),
  +rsp_top: Word(64n), +rbp_top: Word(64n), +tw_top: Bool,
  +egr: {XE.Calls.grant(Ca.Env.calls(e0), 1n+Mc.Env.depth(e0)) == gr : Bool},
  +efunc_s: {func == F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), SimWorld.n(sw))) : Sx.Wasm.Func},
  +hfe: Iv.FnEntry(xb0, idx, code_va, Lb.Slot.t_out(s)),
  +hc_slot: Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), code_va),
  +hinv_s: Wd.SlotInv(s, SimWorld.n(sw), SimWorld.cn(sw)),
  +ht_cal: {V.Cn.type(SimWorld.cn(sw), Wd.Body.t(Sl.Slot.body(s))) == Some{It.Ty{U32.to_nat(p_ar), tw_top}} : Maybe<&2, It.Ty>},
  +hnc_i: {H.carry(1048576, U32.shln(idx, 4n)) == False{} : Bool},
  +hnc8_i: {H.carry(U32.add(1048576, U32.shln(idx, 4n)), 8) == False{} : Bool},
  +hle_bss8: {U32.is_le(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), Mc.Env.bss(e0)) == True{} : Bool},
  +hp_le8: {U32.is_le(p_ar, 8) == True{} : Bool},
  +er11: {XE.Regs.get(rs0, 11) == H.W64(0, U32.shln(idx, 4n)) : Word(64n)},
  +hpin0: Iv.PinnedRegs(rs0, rsp_top, rbp_top),
  +erbp_top: {rbp_top == SimWorld.rbp_top(sw) : Word(64n)},
  +ersp_top: {rsp_top == SimWorld.rsp_top(sw) : Word(64n)},
  +erip_top: {Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(4n)) == SimWorld.rip_top(sw) : Word(64n)},
  +ebound_top: {Word.sub(64n, rsp_top, XW.U64.from_nat(8n)) == SimWorld.bound_top(sw) : Word(64n)},
  +etw_top: {tw_top == SimWorld.tw_top(sw) : Bool},
  +edepth0: {Mc.Env.depth(e0) == 0n : Nat},
  +hal_top: St.Aligned8(rsp_top),
  +hhi_top: {U32.is_ge(St.Hi(rsp_top), 28681) == True{} : Bool},
  +hle_top: {XW.U64.le_u(rsp_top, XEl.Stack.rsp()) == True{} : Bool},
  +hhi_rsp1: {U32.is_ge(St.Hi(Word.sub(64n, rsp_top, XW.U64.from_nat(8n))), 28681) == True{} : Bool},
  +hhi_rbp1: {U32.is_ge(St.Hi(Word.sub(64n, Word.sub(64n, rsp_top, XW.U64.from_nat(8n)), XW.U64.from_nat(8n))), 32766) == True{} : Bool},
  +hargs_len: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(p_ar) : Nat},
  +hreg_fit: Op.LocalsFit(0, reg_vs, 8),
  +hreg: Ca.RegArgs(rs0, 0, reg_vs),
  +hargs_t: Xs.AllTyped(reg_vs, tw_top),
  +hc_call: Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)],
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs0)),
  +senv0: SimEnv<sw, e0, xb0, ws0>) ->
  ExportOut<sw, f_vm, e0, rs0, xb0, bits0, ws0, func, reg_vs>:
  match gr egr:
    case False{} egr_f:
      +hc_e = sim.code_span.to_env(sw, e0, xb0, ws0, [Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)], XE.Regs.rip(rs0), senv0, hc_call)
      +hoos = Ca.step.call_fn.oos(e0, rs0, xb0, bits0, U32.shln(idx, 4n),
        pin.r14(rs0, rsp_top, rbp_top, hpin0), er11, hnc_i, hnc8_i, hle_bss8, egr_f, sim_env.code_same_env(sw, e0, xb0, ws0, senv0), hc_e)
      +hhf: {X86.X86.holds(SimWorld.e0_calls(sw), 16n) == False{} : Bool} =
        calls_holds.false_of_deny(SimWorld.e0_calls(sw), Ca.Env.calls(e0), 1n+Mc.Env.depth(e0),
          (%Equal.sym(Nat, Mc.Env.depth(e0), 0n, edepth0) : {Nat.is_le(1n+_, 16n) == True{} : Bool}; {==}),
          egr_f, sim_env.hcalls(sw, e0, xb0, ws0, senv0))
      +hhi: {Nat.is_le(1n, Nat.mul(1n+f_vm, K_step(SimWorld.w(sw)))) == True{} : Bool} =
        nat.le.mul_succ(1n, f_vm, K_step(SimWorld.w(sw)), nat.le.k_step(SimWorld.w(sw), 1n, {==}))
      ExportOut.x86_oos{0n, Mc.StateOf(e0, rs0, xb0, bits0), XSt.steps.refl(Mc.StateOf(e0, rs0, xb0, bits0)), hoos, hhi, hhf}
    case True{} egr_t:
      +er4_0 = pin.r4(rs0, rsp_top, rbp_top, hpin0)
      +er5_0 = pin.r5(rs0, rsp_top, rbp_top, hpin0)
      +er12_0 = pin.r12(rs0, rsp_top, rbp_top, hpin0)
      +er13_0 = pin.r13(rs0, rsp_top, rbp_top, hpin0)
      +er14_0 = pin.r14(rs0, rsp_top, rbp_top, hpin0)
      +er15_0 = pin.r15(rs0, rsp_top, rbp_top, hpin0)
      +rsp1 = Word.sub(64n, rsp_top, XW.U64.from_nat(8n))
      +rbp1 = Word.sub(64n, rsp1, XW.U64.from_nat(8n))
      +rip1 = Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(4n))
      +hal_rsp1: St.Aligned8(rsp1) = Iv.aligned8.sub(rsp_top, H.W64(0, 8), hal_top, ({==}, ({==}, {==})))
      +hle_rsp1: {XW.U64.le_u(rsp1, XEl.Stack.rsp()) == True{} : Bool} =
        Iv.cmp.trans.le(64n, rsp1, rsp_top, XEl.Stack.rsp(), Op.slot_addr.le_rbp(rsp_top, 1, hhi_top), hle_top)
      +hr_rsp1: Iv.StackRange(rsp1) =
        (Op.u32.le.to_ge(St.Hi(rsp1), 28672, Op.u32.le.trans(28672, 28681, St.Hi(rsp1), {==}, Op.u32.ge.to_le(St.Hi(rsp1), 28681, hhi_rsp1))), hle_rsp1)
      +hr_rsp1_r: Iv.StackRange(Word.sub(64n, XE.Regs.get(rs0, 4), XW.U64.from_nat(8n))) =
        (%Equal.sym(Word(64n), XE.Regs.get(rs0, 4), rsp_top, er4_0) : Iv.StackRange(Word.sub(64n, _, XW.U64.from_nat(8n))); hr_rsp1)
      +hc_e = sim.code_span.to_env(sw, e0, xb0, ws0, [Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)], XE.Regs.rip(rs0), senv0, hc_call)
      +hs_raw = Ca.step.call_fn.ok.go(e0, rs0, xb0, bits0, U32.shln(idx, 4n), er14_0, er11, hnc_i, hnc8_i, hle_bss8, hr_rsp1_r, egr_t, sim_env.code_same_env(sw, e0, xb0, ws0, senv0), hc_e)
      +e1 = Ca.Env.with_call(e0)
      +rs0_rip = XE.Regs.set_rip(rs0, rip1)
      +rs1 = XE.Regs.set_rip(XE.Regs.set(rs0_rip, 4, rsp1), code_va)
      +xb1 = St.Bytes.store64(xb0, rsp1, rip1)
      +ecode_ld: {St.Bytes.load64(xb0, H.W64(256, U32.add(1048576, U32.shln(idx, 4n)))) == code_va : Word(64n)} = fn_entry.code(xb0, idx, code_va, Lb.Slot.t_out(s), hfe)
      +ersp1_r4: {Word.sub(64n, XE.Regs.get(rs0, 4), XW.U64.from_nat(8n)) == rsp1 : Word(64n)} =
        Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs0, 4), rsp_top, er4_0)
      +hs_call: XSt.Steps(1n, Mc.StateOf(e0, rs0, xb0, bits0), Mc.StateOf(e1, rs1, xb1, bits0)) =
        (%ersp1_r4 : XSt.Steps(1n, Mc.StateOf(e0, rs0, xb0, bits0),
            Mc.StateOf(e1, XE.Regs.set_rip(XE.Regs.set(rs0_rip, 4, _), code_va), St.Bytes.store64(xb0, _, rip1), bits0));
         %ecode_ld : XSt.Steps(1n, Mc.StateOf(e0, rs0, xb0, bits0),
            Mc.StateOf(e1, XE.Regs.set_rip(XE.Regs.set(rs0_rip, 4, Word.sub(64n, XE.Regs.get(rs0, 4), XW.U64.from_nat(8n))), _),
              St.Bytes.store64(xb0, Word.sub(64n, XE.Regs.get(rs0, 4), XW.U64.from_nat(8n)), rip1), bits0)); hs_raw)
      +hbelow1: Op.BelowEq(xb0, xb1, rsp1) = Op.below.store(xb0, xb0, rsp1, rsp1, rip1, Op.below.refl(xb0, rsp1), hal_rsp1, hr_rsp1, w64.le.refl(rsp1))
      +senv0_b = sim_env.below(sw, e0, xb0, xb1, ws0, rsp1, (%ebound_top : {XW.U64.le_u(rsp1, _) == True{} : Bool}; w64.le.refl(rsp1)), hbelow1, senv0)
      +senv1 = sim_env.with_call(sw, e0, xb1, ws0, senv0_b)
      +edepth1: {Mc.Env.depth(e1) == 1n : Nat} =
        Equal.trans(Nat, Mc.Env.depth(e1), 1n+Mc.Env.depth(e0), 1n,
          Equal.trans(Nat, Mc.Env.depth(e1), Mc.Env.depth(Wd.Env.with_dc(e0, 1n+Mc.Env.depth(e0), XE.Calls.tail(Ca.Env.calls(e0)))), 1n+Mc.Env.depth(e0),
            Equal.cong(Mc.Env, Nat, z => Mc.Env.depth(z), e1, Wd.Env.with_dc(e0, 1n+Mc.Env.depth(e0), XE.Calls.tail(Ca.Env.calls(e0))), env.with_call.eq_dc(e0)),
            env_dc.depth(e0, 1n+Mc.Env.depth(e0), XE.Calls.tail(Ca.Env.calls(e0)))),
          Equal.cong(Nat, Nat, z => 1n+z, Mc.Env.depth(e0), 0n, edepth0))
      +er4_1: {XE.Regs.get(rs1, 4) == rsp1 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs1, 4), XE.Regs.get(XE.Regs.set(rs0_rip, 4, rsp1), 4), rsp1,
          St.regs.get.set_rip(XE.Regs.set(rs0_rip, 4, rsp1), 4, code_va), St.regs.get.set.eq(rs0_rip, 4, rsp1, {==}))
      +er5_1: {XE.Regs.get(rs1, 5) == rbp_top : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs1, 5), XE.Regs.get(rs0_rip, 5), rbp_top,
          Equal.trans(Word(64n), XE.Regs.get(rs1, 5), XE.Regs.get(XE.Regs.set(rs0_rip, 4, rsp1), 5), XE.Regs.get(rs0_rip, 5),
            St.regs.get.set_rip(XE.Regs.set(rs0_rip, 4, rsp1), 5, code_va), St.regs.get.set.ne(rs0_rip, 4, 5, rsp1, {==}, {==}, {==})),
          Equal.trans(Word(64n), XE.Regs.get(rs0_rip, 5), XE.Regs.get(rs0, 5), rbp_top, St.regs.get.set_rip(rs0, 5, rip1), er5_0))
      +er12_1: {XE.Regs.get(rs1, 12) == St.Heap.va() : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs1, 12), XE.Regs.get(rs0_rip, 12), St.Heap.va(),
          Equal.trans(Word(64n), XE.Regs.get(rs1, 12), XE.Regs.get(XE.Regs.set(rs0_rip, 4, rsp1), 12), XE.Regs.get(rs0_rip, 12),
            St.regs.get.set_rip(XE.Regs.set(rs0_rip, 4, rsp1), 12, code_va), St.regs.get.set.ne(rs0_rip, 4, 12, rsp1, {==}, {==}, {==})),
          Equal.trans(Word(64n), XE.Regs.get(rs0_rip, 12), XE.Regs.get(rs0, 12), St.Heap.va(), St.regs.get.set_rip(rs0, 12, rip1), er12_0))
      +er13_1: {XE.Regs.get(rs1, 13) == St.Flat.va() : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs1, 13), XE.Regs.get(rs0_rip, 13), St.Flat.va(),
          Equal.trans(Word(64n), XE.Regs.get(rs1, 13), XE.Regs.get(XE.Regs.set(rs0_rip, 4, rsp1), 13), XE.Regs.get(rs0_rip, 13),
            St.regs.get.set_rip(XE.Regs.set(rs0_rip, 4, rsp1), 13, code_va), St.regs.get.set.ne(rs0_rip, 4, 13, rsp1, {==}, {==}, {==})),
          Equal.trans(Word(64n), XE.Regs.get(rs0_rip, 13), XE.Regs.get(rs0, 13), St.Flat.va(), St.regs.get.set_rip(rs0, 13, rip1), er13_0))
      +er14_1: {XE.Regs.get(rs1, 14) == St.FnTab.va() : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs0_rip, 14), St.FnTab.va(),
          Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(XE.Regs.set(rs0_rip, 4, rsp1), 14), XE.Regs.get(rs0_rip, 14),
            St.regs.get.set_rip(XE.Regs.set(rs0_rip, 4, rsp1), 14, code_va), St.regs.get.set.ne(rs0_rip, 4, 14, rsp1, {==}, {==}, {==})),
          Equal.trans(Word(64n), XE.Regs.get(rs0_rip, 14), XE.Regs.get(rs0, 14), St.FnTab.va(), St.regs.get.set_rip(rs0, 14, rip1), er14_0))
      +er15_1: {XE.Regs.get(rs1, 15) == St.Data.va() : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs0_rip, 15), St.Data.va(),
          Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(XE.Regs.set(rs0_rip, 4, rsp1), 15), XE.Regs.get(rs0_rip, 15),
            St.regs.get.set_rip(XE.Regs.set(rs0_rip, 4, rsp1), 15, code_va), St.regs.get.set.ne(rs0_rip, 4, 15, rsp1, {==}, {==}, {==})),
          Equal.trans(Word(64n), XE.Regs.get(rs0_rip, 15), XE.Regs.get(rs0, 15), St.Data.va(), St.regs.get.set_rip(rs0, 15, rip1), er15_0))
      +erip_1: {XE.Regs.rip(rs1) == code_va : Word(64n)} = Mc.regs.rip.set_rip(XE.Regs.set(rs0_rip, 4, rsp1), code_va)
      +hreg1: Ca.RegArgs(rs1, 0, reg_vs) =
        Ca.reg_args.set_rip(reg_vs, XE.Regs.set(rs0_rip, 4, rsp1), 0, code_va,
          reg_args.set_rsp(reg_vs, rs0_rip, 0, rsp1, hreg_fit, Ca.reg_args.set_rip(reg_vs, rs0, 0, rip1, hreg)))
      +hret_mem1: {St.Bytes.load64(xb1, rsp1) == rip1 : Word(64n)} = St.load64.store64.eq(xb0, rsp1, rip1)
      +hlt8_f: {U32.is_lt(8, p_ar) == False{} : Bool} = u32.lt_8_false(p_ar, hp_le8)
      +hp_nat8: {Nat.is_le(U32.to_nat(p_ar), 8n) == True{} : Bool} = (%Wd.u32.le.to_nat_eq(p_ar, 8) : {_ == True{} : Bool}; hp_le8)
      +emin_nat: {U32.to_nat(U32.min(p_ar, 8)) == U32.to_nat(p_ar) : Nat} =
        Equal.trans(Nat, U32.to_nat(U32.min(p_ar, 8)), Nat.min(U32.to_nat(p_ar), 8n), U32.to_nat(p_ar),
          u32.min.to_nat(p_ar, 8), nat.min_of_le(U32.to_nat(p_ar), 8n, hp_nat8))
      +hle_reg_8: {Nat.is_le(List.length(&2, Sx.Wasm.Value, reg_vs), 8n) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, reg_vs), U32.to_nat(p_ar), hargs_len) : {Nat.is_le(_, 8n) == True{} : Bool}; hp_nat8)
      +eapp_nil: {K.app(Sx.Wasm.Value, reg_vs, Nil{}) == reg_vs : Vals()} = K.app.nil(Sx.Wasm.Value, reg_vs)
      +hle_rbp1: {XW.U64.le_u(rbp1, XEl.Stack.rsp()) == True{} : Bool} =
        Iv.cmp.trans.le(64n, rbp1, rsp1, XEl.Stack.rsp(), Op.slot_addr.le_rbp(rsp1, 1, hhi_rsp1), hle_rsp1)
      +hhi_rbp1_81: {U32.is_ge(St.Hi(rbp1), 28681) == True{} : Bool} =
        Op.u32.le.to_ge(St.Hi(rbp1), 28681, Op.u32.le.trans(28681, 32766, St.Hi(rbp1), {==}, Op.u32.ge.to_le(St.Hi(rbp1), 32766, hhi_rbp1)))
      +ew_cal: {Wm.Wasm.call(f_vm, SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+f_vm, 16n)) ==
                Wm.Wasm.call.go(f_vm, 0n, SimWorld.fx(sw), [CalleeFrame(s, SimWorld.n(sw), reg_vs)], ws0, List.replicate(Nat, f_vm, 16n)) : Wm.Wasm.Call} =
        (%Equal.sym(Sx.Wasm.Func, func, F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), SimWorld.n(sw))), efunc_s) :
          {Wm.Wasm.call(f_vm, SimWorld.fx(sw), 1n, _, reg_vs, ws0, List.replicate(Nat, 1n+f_vm, 16n)) ==
           Wm.Wasm.call.go(f_vm, 0n, SimWorld.fx(sw), [CalleeFrame(s, SimWorld.n(sw), reg_vs)], ws0, List.replicate(Nat, f_vm, 16n)) : Wm.Wasm.Call};
         %Equal.sym(Sx.Wasm.Func, F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), SimWorld.n(sw))),
           Sx.Wasm.Func{Wd.Body.t(Sl.Slot.body(s)), F.Locals.types(Wd.Body.ls(Sl.Slot.body(s))), C.As.code(Lo.Low.code(Wd.Body.xs(Sl.Slot.body(s)), SimWorld.n(sw)), Nil{})},
           body.func_eq(Sl.Slot.body(s), SimWorld.n(sw))) :
          {Wm.Wasm.call(f_vm, SimWorld.fx(sw), 1n, _, reg_vs, ws0, List.replicate(Nat, 1n+f_vm, 16n)) ==
           Wm.Wasm.call.go(f_vm, 0n, SimWorld.fx(sw), [CalleeFrame(s, SimWorld.n(sw), reg_vs)], ws0, List.replicate(Nat, f_vm, 16n)) : Wm.Wasm.Call};
         %Equal.sym(List<&2, Nat>, List.drop(&2, Nat, List.replicate(Nat, f_vm, 16n), 0n), List.replicate(Nat, f_vm, 16n), list.drop0(Nat, List.replicate(Nat, f_vm, 16n))) :
          {Wm.Wasm.call.go(f_vm, 0n, SimWorld.fx(sw), [CalleeFrame(s, SimWorld.n(sw), reg_vs)], ws0, _) ==
           Wm.Wasm.call.go(f_vm, 0n, SimWorld.fx(sw), [CalleeFrame(s, SimWorld.n(sw), reg_vs)], ws0, List.replicate(Nat, f_vm, 16n)) : Wm.Wasm.Call}; {==})
      +ent = sim.enter_slot(sw, e1, rs1, xb1, bits0, ws0, s, reg_vs, Nil{}, p_ar, tw_top, ht_cal,
        er12_1, er13_1, er14_1, er15_1,
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 4), rsp1, er4_1) : St.Aligned8(_); hal_rsp1),
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 4), rsp1, er4_1) : {U32.is_ge(St.Hi(Word.sub(64n, _, XW.U64.from_nat(8n))), 28681) == True{} : Bool}; hhi_rbp1_81),
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 4), rsp1, er4_1) : {XW.U64.le_u(Word.sub(64n, _, XW.U64.from_nat(8n)), XEl.Stack.rsp()) == True{} : Bool}; hle_rbp1),
        (%Equal.sym(Vals(), K.app(Sx.Wasm.Value, reg_vs, Nil{}), reg_vs, eapp_nil) : {List.length(&2, Sx.Wasm.Value, _) == U32.to_nat(p_ar) : Nat}; hargs_len),
        Equal.trans(Nat, List.length(&2, Sx.Wasm.Value, reg_vs), U32.to_nat(p_ar), U32.to_nat(U32.min(p_ar, 8)), hargs_len, Equal.sym(Nat, U32.to_nat(U32.min(p_ar, 8)), U32.to_nat(p_ar), emin_nat)),
        (%Equal.sym(Bool, U32.is_lt(8, p_ar), False{}, hlt8_f) : Bool.pick(Data, _, {List.length(&2, Sx.Wasm.Value, Nil{}) == U32.to_nat(U32.sub(p_ar, 8)) : Nat}, {Nil{} == Nil{} : Vals()}); {==}),
        (%Equal.sym(Bool, U32.is_lt(8, p_ar), False{}, hlt8_f) : Bool.pick(Data, _, {U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs)) == 8 : U32}, Unit); Unit{}),
        hreg_fit, hreg1, Unit{}, Unit{}, Unit{},
        (%Equal.sym(Vals(), K.app(Sx.Wasm.Value, reg_vs, Nil{}), reg_vs, eapp_nil) : Xs.AllTyped(_, tw_top); hargs_t),
        hinv_s,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), code_va, erip_1) : Mc.CodeSpan(Wd.Slot.code(s, SimWorld.n(sw)), SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), _); hc_slot),
        senv1)
      sim.call_export.entered(sw, f_vm, e0, rs0, xb0, bits0, ws0, e1, rs1, xb1,
        rsp_top, rbp_top, rsp1, rip1, rbp1, s, func, reg_vs, tw_top,
        ew_cal, erbp_top, ersp_top, erip_top, ebound_top, etw_top, edepth1, {==}, {==}, er4_1, er5_1, hret_mem1,
        hhi_rsp1, hhi_rbp1, hal_rsp1, hle_rsp1, hle_reg_8, hs_call, senv1, ent)

def sim.call_export.lookup(+sw: SimWorld, +f_vm: Nat,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>, +ws0: Ex.Wasm.Store,
  +idx: U32, +p_ar: U32, +func: Sx.Wasm.Func, +reg_vs: Vals(),
  +rsp_top: Word(64n), +rbp_top: Word(64n), +tw_top: Bool,
  +hp_le8: {U32.is_le(p_ar, 8) == True{} : Bool},
  +efunc: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), idx) == Some{func} : Maybe<&2, Sx.Wasm.Func>},
  +ht_sig: {V.Cn.sig(SimWorld.cn(sw), idx) == Some{It.Ty{U32.to_nat(p_ar), tw_top}} : Maybe<&2, It.Ty>},
  +er11: {XE.Regs.get(rs0, 11) == H.W64(0, U32.shln(idx, 4n)) : Word(64n)},
  +hpin0: Iv.PinnedRegs(rs0, rsp_top, rbp_top),
  +erbp_top: {rbp_top == SimWorld.rbp_top(sw) : Word(64n)},
  +ersp_top: {rsp_top == SimWorld.rsp_top(sw) : Word(64n)},
  +erip_top: {Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(4n)) == SimWorld.rip_top(sw) : Word(64n)},
  +ebound_top: {Word.sub(64n, rsp_top, XW.U64.from_nat(8n)) == SimWorld.bound_top(sw) : Word(64n)},
  +etw_top: {tw_top == SimWorld.tw_top(sw) : Bool},
  +edepth0: {Mc.Env.depth(e0) == 0n : Nat},
  +hal_top: St.Aligned8(rsp_top),
  +hhi_top: {U32.is_ge(St.Hi(rsp_top), 28681) == True{} : Bool},
  +hle_top: {XW.U64.le_u(rsp_top, XEl.Stack.rsp()) == True{} : Bool},
  +hhi_rsp1: {U32.is_ge(St.Hi(Word.sub(64n, rsp_top, XW.U64.from_nat(8n))), 28681) == True{} : Bool},
  +hhi_rbp1: {U32.is_ge(St.Hi(Word.sub(64n, Word.sub(64n, rsp_top, XW.U64.from_nat(8n)), XW.U64.from_nat(8n))), 32766) == True{} : Bool},
  +hargs_len: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(p_ar) : Nat},
  +hreg_fit: Op.LocalsFit(0, reg_vs, 8),
  +hreg: Ca.RegArgs(rs0, 0, reg_vs),
  +hargs_t: Xs.AllTyped(reg_vs, tw_top),
  +hc_call: Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)],
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs0)),
  +senv0: SimEnv<sw, e0, xb0, ws0>,
  plook: SlotLookup<sw, e0, xb0, idx>) ->
  ExportOut<sw, f_vm, e0, rs0, xb0, bits0, ws0, func, reg_vs>:
  match plook:
    case SlotLookup{+s, +code_va, _, efn, et_fn, hfe, _, hc_slot, hinv_s, _, hnc_i, hnc8_i, _, hle_bss8, _}:
      +efunc_s: {func == F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), SimWorld.n(sw))) : Sx.Wasm.Func} =
        K.some.inj(Sx.Wasm.Func, func, F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), SimWorld.n(sw))),
          Equal.trans(Maybe<&2, Sx.Wasm.Func>, Some{func}, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), idx),
            Some{F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), SimWorld.n(sw)))}, Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), idx), Some{func}, efunc), efn))
      +evat: {Vd.Wasm.at(U32, F.Fns.types(Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw))), idx) == Some{Wd.Body.t(Sl.Slot.body(s))} : Maybe<&2, U32>} =
        Equal.trans(Maybe<&2, U32>, Vd.Wasm.at(U32, F.Fns.types(Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw))), idx),
          List.get(&2, U32, F.Fns.types(Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw))), U32.to_nat(idx)),
          Some{Wd.Body.t(Sl.Slot.body(s))}, vat.get(U32, F.Fns.types(Sl.Slots.fns(SimWorld.ss(sw), SimWorld.n(sw))), idx), et_fn)
      +ht_cal: {V.Cn.type(SimWorld.cn(sw), Wd.Body.t(Sl.Slot.body(s))) == Some{It.Ty{U32.to_nat(p_ar), tw_top}} : Maybe<&2, It.Ty>} =
        (%evat : {V.Sig.of(Mp.Types(SimWorld.w(sw)), _) == Some{It.Ty{U32.to_nat(p_ar), tw_top}} : Maybe<&2, It.Ty>}; ht_sig)
      sim.call_export.grant(XE.Calls.grant(Ca.Env.calls(e0), 1n+Mc.Env.depth(e0)),
        sw, f_vm, e0, rs0, xb0, bits0, ws0, idx, p_ar, s, code_va, func, reg_vs, rsp_top, rbp_top, tw_top,
        {==}, efunc_s, hfe, hc_slot, hinv_s, ht_cal, hnc_i, hnc8_i, hle_bss8, hp_le8,
        er11, hpin0, erbp_top, ersp_top, erip_top, ebound_top, etw_top, edepth0, hal_top, hhi_top, hle_top, hhi_rsp1, hhi_rbp1,
        hargs_len, hreg_fit, hreg, hargs_t, hc_call, senv0)

def sim.call_export(+sw: SimWorld, +f_vm: Nat,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>, +ws0: Ex.Wasm.Store,
  +idx: U32, +p_ar: U32, +func: Sx.Wasm.Func, +reg_vs: Vals(),
  +rsp_top: Word(64n), +rbp_top: Word(64n), +tw_top: Bool,
  +hlt_nf: {U32.is_lt(idx, SimWorld.nf(sw)) == True{} : Bool},
  +hp_le8: {U32.is_le(p_ar, 8) == True{} : Bool},
  +efunc: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(SimWorld.fx(sw)), idx) == Some{func} : Maybe<&2, Sx.Wasm.Func>},
  +ht_sig: {V.Cn.sig(SimWorld.cn(sw), idx) == Some{It.Ty{U32.to_nat(p_ar), tw_top}} : Maybe<&2, It.Ty>},
  +er11: {XE.Regs.get(rs0, 11) == H.W64(0, U32.shln(idx, 4n)) : Word(64n)},
  +hpin0: Iv.PinnedRegs(rs0, rsp_top, rbp_top),
  +erbp_top: {rbp_top == SimWorld.rbp_top(sw) : Word(64n)},
  +ersp_top: {rsp_top == SimWorld.rsp_top(sw) : Word(64n)},
  +erip_top: {Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(4n)) == SimWorld.rip_top(sw) : Word(64n)},
  +ebound_top: {Word.sub(64n, rsp_top, XW.U64.from_nat(8n)) == SimWorld.bound_top(sw) : Word(64n)},
  +etw_top: {tw_top == SimWorld.tw_top(sw) : Bool},
  +edepth0: {Mc.Env.depth(e0) == 0n : Nat},
  +hal_top: St.Aligned8(rsp_top),
  +hhi_top: {U32.is_ge(St.Hi(rsp_top), 28681) == True{} : Bool},
  +hle_top: {XW.U64.le_u(rsp_top, XEl.Stack.rsp()) == True{} : Bool},
  +hhi_rsp1: {U32.is_ge(St.Hi(Word.sub(64n, rsp_top, XW.U64.from_nat(8n))), 28681) == True{} : Bool},
  +hhi_rbp1: {U32.is_ge(St.Hi(Word.sub(64n, Word.sub(64n, rsp_top, XW.U64.from_nat(8n)), XW.U64.from_nat(8n))), 32766) == True{} : Bool},
  +hargs_len: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(p_ar) : Nat},
  +hreg_fit: Op.LocalsFit(0, reg_vs, 8),
  +hreg: Ca.RegArgs(rs0, 0, reg_vs),
  +hargs_t: Xs.AllTyped(reg_vs, tw_top),
  +hc_call: Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)],
    SimWorld.bss(sw), SimWorld.lo(sw), SimWorld.hi(sw), SimWorld.m0(sw), XE.Regs.rip(rs0)),
  +senv0: SimEnv<sw, e0, xb0, ws0>) ->
  ExportOut<sw, f_vm, e0, rs0, xb0, bits0, ws0, func, reg_vs>:
  sim.call_export.lookup(sw, f_vm, e0, rs0, xb0, bits0, ws0, idx, p_ar, func, reg_vs, rsp_top, rbp_top, tw_top,
    hp_le8, efunc, ht_sig, er11, hpin0, erbp_top, ersp_top, erip_top, ebound_top, etw_top, edepth0,
    hal_top, hhi_top, hle_top, hhi_rsp1, hhi_rbp1, hargs_len, hreg_fit, hreg, hargs_t, hc_call, senv0,
    sim_env.slot_lookup(sw, e0, xb0, ws0, idx, hlt_nf, senv0))
