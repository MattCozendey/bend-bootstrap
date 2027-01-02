# Link: a run of a linked module is never outside of the model's part of Wasm
# ===========================================================================
#
# The model says unsupported for a module that it can not decode or validate, for one
# that has not what the host uses, and for a call that no function takes. The fixed part
# of an instance never changes, so each call of a session finds its function.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/decode.bend as Dc
import ../../../../Wasm/shared/valid.bend as Vd
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Wasm/impl.bend as Wm
import ../../../Native/impl.bend as Nt
import ../../Module/proof.bend as Mp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/half.bend as H
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/sections.bend as Sc
import ../../shared/proofs/module.bend as M
import ../../shared/proofs/modvalid.bend as Mv
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/model.bend as Ml
import ../../shared/proofs/calls.bend as Ca
import ../../shared/proofs/inst.bend as In
import ../../shared/proofs/funs.bend as Fu
import ./nums.bend as Nu
import ./slots.bend as Sl
import ./fine.bend as Fi
import ./host.bend as Ho
import ./valid.bend as Va
import ../../../../Shared/proofs/split.bend as By

def Bs() -> Data:
  List<&2, Word(8n)>

def No() -> Data:
  {True{} == False{} : Bool}

# Results
# -------

def Instance.fixed(i: Wm.Wasm.Instance) -> Ex.Wasm.Fixed:
  match i:
    case Wm.Wasm.Instance{fx, _, _}:
      fx

# a call that some function took, in an instance with the fixed part fx
def Took(r: Wm.Wasm.Invoked, -fx: Ex.Wasm.Fixed) -> Data:
  match r:
    case Wm.Wasm.Invoked.values{_, inst, _}:
      {Instance.fixed(inst) == fx : Ex.Wasm.Fixed}
    case Wm.Wasm.Invoked.unsupported{}:
      No()
    case _:
      Unit

def took(c: Wm.Wasm.Call, -fx: Ex.Wasm.Fixed) -> Took(Wm.Wasm.invoked(c, fx), fx):
  match c:
    case Wm.Wasm.Call.done{_, _, _, _}:
      {==}
    case Wm.Wasm.Call.trap{_, _}:
      Unit{}
    case Wm.Wasm.Call.exception{_, _}:
      Unit{}
    case Wm.Wasm.Call.out_of_stack{_, _}:
      Unit{}
    case Wm.Wasm.Call.not_done{}:
      Unit{}

# a turn that is not outside of the model
def Turned(t: Wm.Wasm.Turn, -fx: Ex.Wasm.Fixed) -> Data:
  match t:
    case Wm.Wasm.Turn.effect{_, inst, _}:
      {Instance.fixed(inst) == fx : Ex.Wasm.Fixed}
    case Wm.Wasm.Turn.unsupported{}:
      No()
    case _:
      Unit

def written(m: Maybe<&2, Mm.Wasm.Mem>, inst: Wm.Wasm.Instance, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +g: Ho.Host(fx, a, r), +f: Nat, +x: U32, +k: U32, hi: {Instance.fixed(inst) == fx : Ex.Wasm.Fixed}) ->
  Turned(Wm.Wasm.turn.written(m, f, inst, x, k), fx):
  match m inst:
    case Some{+mem} Wm.Wasm.Instance{+fx0, +s, +cs}:
      %Equal.sym(Ex.Wasm.Fixed, fx0, fx, hi) : Turned(Wm.Wasm.turn.ran(Wm.Wasm.invoke(f, Wm.Wasm.Instance{_, Ex.Wasm.Store.with_mem(s, Maybe.default(&2, U32, Wm.Wasm.host.index(_), 0), mem), cs}, Wm.Wasm.name.run(), [Sx.Wasm.Value.i32{x}, Sx.Wasm.Value.i32{k}]), f), fx)
      +s2 = Ex.Wasm.Store.with_mem(s, Maybe.default(&2, U32, Wm.Wasm.host.index(fx), 0), mem)
      {\{Wm.Wasm.Invoked.values: \{Con: \{Sx.Wasm.Value.i32: +s3 => _ => +inst2 => +used => h2 => {\{True: _ => _ => _ => {\{Wm.Wasm.Outcome.result: _ => Unit{}; \{Wm.Wasm.Outcome.out_of_memory: Unit{}; \{Wm.Wasm.Outcome.out_of_stack: Unit{}; \{Wm.Wasm.Outcome.refused: Unit{}; \{Wm.Wasm.Outcome.no_result: Unit{}; \{Wm.Wasm.Outcome.unsupported: Unit{}; \{Wm.Wasm.Outcome.trap: Unit{}; \{Wm.Wasm.Outcome.not_done: Unit{}; \{}}}}}}}}} : @r2: Wm.Wasm.Outcome -> Turned(Wm.Wasm.turn.out_halt(r2), fx)}(Wm.Wasm.run.output(Wm.Wasm.run.mem(inst2))); \{False: \{True: _ => _ => Unit{}; \{False: \{True: _ => Unit{}; \{False: \{True: {\{Wm.Wasm.Outcome.result: _ => h2; \{Wm.Wasm.Outcome.out_of_memory: Unit{}; \{Wm.Wasm.Outcome.out_of_stack: Unit{}; \{Wm.Wasm.Outcome.refused: Unit{}; \{Wm.Wasm.Outcome.no_result: Unit{}; \{Wm.Wasm.Outcome.unsupported: Unit{}; \{Wm.Wasm.Outcome.trap: Unit{}; \{Wm.Wasm.Outcome.not_done: Unit{}; \{}}}}}}}}} : @r3: Wm.Wasm.Outcome -> Turned(Wm.Wasm.turn.out_effect(r3, inst2, Nat.sub(f, used)), fx)}(Wm.Wasm.run.output(Wm.Wasm.run.mem(inst2))); \{False: Unit{}; \{}}}; \{}}}; \{}}}; \{}}} : @zero2: Bool -> @one2: Bool -> @two2: Bool -> @three2: Bool -> Turned(Wm.Wasm.turn.status(zero2, one2, two2, three2, inst2, Nat.sub(f, used)), fx)}(U32.is_eq(s3, 0), U32.is_eq(s3, 1), U32.is_eq(s3, 2), U32.is_eq(s3, 3)); \{Sx.Wasm.Value.i64: _ => _ => _ => _ => h2 => Unit{}; \{Sx.Wasm.Value.f32: _ => _ => _ => _ => h2 => Unit{}; \{Sx.Wasm.Value.f64: _ => _ => _ => _ => h2 => Unit{}; \{Sx.Wasm.Value.v128: _ => _ => _ => _ => h2 => Unit{}; \{Sx.Wasm.Value.null: _ => _ => _ => _ => h2 => Unit{}; \{Sx.Wasm.Value.func: _ => _ => _ => _ => h2 => Unit{}; \{Sx.Wasm.Value.exn: _ => _ => _ => _ => h2 => Unit{}; \{Sx.Wasm.Value.extern: _ => _ => _ => _ => h2 => Unit{}; \{}}}}}}}}}}; \{Nil: _ => _ => h2 => Unit{}; \{}}}; \{Wm.Wasm.Invoked.trap: _ => h2 => Unit{}; \{Wm.Wasm.Invoked.exception: _ => h2 => Unit{}; \{Wm.Wasm.Invoked.out_of_stack: _ => h2 => Unit{}; \{Wm.Wasm.Invoked.not_done: h2 => Unit{}; \{Wm.Wasm.Invoked.unsupported: h2 => h2; \{}}}}}}} : @r4: Wm.Wasm.Invoked -> @h2: Took(r4, fx) -> Turned(Wm.Wasm.turn.ran(r4, f), fx)}(Wm.Wasm.invoke(f, Wm.Wasm.Instance{fx, s2, cs}, Wm.Wasm.name.run(), [Sx.Wasm.Value.i32{x}, Sx.Wasm.Value.i32{k}]), (%Equal.sym(Wm.Wasm.Invoked, Wm.Wasm.invoke(f, Wm.Wasm.Instance{fx, s2, cs}, Wm.Wasm.name.run(), [Sx.Wasm.Value.i32{x}, Sx.Wasm.Value.i32{k}]), Ho.Called(f, fx, Ho.Run.xs(), [Sx.Wasm.Value.i32{x}, Sx.Wasm.Value.i32{k}], s2, cs), Ho.run(f, fx, a, r, g, s2, cs, x, k)) : Took(_, fx); took(Ml.resume(f, 0n, fx, Fu.Begin(Ca.Callee(C.As.code(Ho.Run.xs(), Nil{}), Ca.Locals([Sx.Wasm.Value.i32{x}, Sx.Wasm.Value.i32{k}], Nil{})), s2, cs)), fx)))
    case None{} _:
      Unit{}

# a turn of an instance with the fixed part fx, when some function takes each call of
# alloc and of run
def turn(+inst: Wm.Wasm.Instance, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +g: Ho.Host(fx, a, r), +f: Nat, +i: Bs(), hi: {Instance.fixed(inst) == fx : Ex.Wasm.Fixed}) -> Turned(Wm.Wasm.turn(f, inst, i), fx):
  {\{None: _ => hi2 => Unit{}; \{Some: +k => \{Wm.Wasm.Instance: +fx0 => +s => +cs => hi2 => (%Equal.sym(Ex.Wasm.Fixed, fx0, fx, hi2) : Turned(Wm.Wasm.turn.alloced(Wm.Wasm.invoke(f, Wm.Wasm.Instance{_, s, cs}, Wm.Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}]), f, k, i), fx); {\{Wm.Wasm.Invoked.values: \{Con: \{Sx.Wasm.Value.i32: +x => _ => +inst2 => +used => +h2 => By.bool(U32.is_eq(x, 4294967295), full => Turned(Wm.Wasm.turn.alloced.if(full, Nat.sub(f, used), inst2, x, k, i), fx), Unit{}, {\{Some: \{Mm.Wasm.Mem: \{False: +pages => +max => +bytes => By.bool(Ex.Wasm.fits(Ex.Wasm.u32(pages), x, k), ok => Turned(Wm.Wasm.turn.written32(ok, Nat.sub(f, used), inst2, Mm.Wasm.Mem{False{}, pages, max, Ex.Wasm.write.bytes(i, x, bytes)}, x, k), fx), written(Some{Mm.Wasm.Mem{False{}, pages, max, Ex.Wasm.write.bytes(i, x, bytes)}}, inst2, fx, a, r, g, Nat.sub(f, used), x, k, h2), Unit{}); \{True: +pages => +max => +bytes => written(Mm.Wasm.Mem.write(Mm.Wasm.Mem{True{}, pages, max, bytes}, Ex.Wasm.w64(x), i), inst2, fx, a, r, g, Nat.sub(f, used), x, k, h2); \{}}}; \{}}; \{None: Unit{}; \{}}} : @m2: Maybe<&2, Mm.Wasm.Mem> -> Turned(Wm.Wasm.turn.input.of(m2, Nat.sub(f, used), inst2, x, k, i), fx)}(Wm.Wasm.run.mem(inst2))); \{Sx.Wasm.Value.i64: _ => _ => _ => _ => +h2 => Unit{}; \{Sx.Wasm.Value.f32: _ => _ => _ => _ => +h2 => Unit{}; \{Sx.Wasm.Value.f64: _ => _ => _ => _ => +h2 => Unit{}; \{Sx.Wasm.Value.v128: _ => _ => _ => _ => +h2 => Unit{}; \{Sx.Wasm.Value.null: _ => _ => _ => _ => +h2 => Unit{}; \{Sx.Wasm.Value.func: _ => _ => _ => _ => +h2 => Unit{}; \{Sx.Wasm.Value.exn: _ => _ => _ => _ => +h2 => Unit{}; \{Sx.Wasm.Value.extern: _ => _ => _ => _ => +h2 => Unit{}; \{}}}}}}}}}}; \{Nil: _ => _ => +h2 => Unit{}; \{}}}; \{Wm.Wasm.Invoked.trap: _ => +h2 => Unit{}; \{Wm.Wasm.Invoked.exception: _ => +h2 => Unit{}; \{Wm.Wasm.Invoked.out_of_stack: _ => +h2 => Unit{}; \{Wm.Wasm.Invoked.not_done: +h2 => Unit{}; \{Wm.Wasm.Invoked.unsupported: +h2 => h2; \{}}}}}}} : @v2: Wm.Wasm.Invoked -> @+h2: Took(v2, fx) -> Turned(Wm.Wasm.turn.alloced(v2, f, k, i), fx)}(Wm.Wasm.invoke(f, Wm.Wasm.Instance{fx, s, cs}, Wm.Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}]), (%Equal.sym(Wm.Wasm.Invoked, Wm.Wasm.invoke(f, Wm.Wasm.Instance{fx, s, cs}, Wm.Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}]), Ho.Called(f, fx, Ho.Alloc.xs(), [Sx.Wasm.Value.i32{k}], s, cs), Ho.alloc(f, fx, a, r, g, s, cs, k)) : Took(_, fx); took(Ml.resume(f, 0n, fx, Fu.Begin(Ca.Callee(C.As.code(Ho.Alloc.xs(), Nil{}), Ca.Locals([Sx.Wasm.Value.i32{k}], Nil{})), s, cs)), fx)))); \{}}; \{}}} : @m3: Maybe<&2, U32> -> @inst3: Wm.Wasm.Instance -> @hi2: {Instance.fixed(inst3) == fx : Ex.Wasm.Fixed} -> Turned(Wm.Wasm.turn.sized(m3, f, inst3, i), fx)}(Wm.Wasm.length32(i), inst, hi)

# Sessions
# --------

# a session that is not outside of the model
def Inside(o: Wm.Wasm.SessionOutcome) -> Data:
  match o:
    case Wm.Wasm.SessionOutcome.unsupported{}:
      No()
    case _:
      Unit

def turns(rs: List<&2, Bs()>, t: Wm.Wasm.Turn, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +g: Ho.Host(fx, a, r), h: Turned(t, fx)) -> Inside(Wm.Wasm.run_session.turn(rs, t)):
  match rs t:
    case _ Wm.Wasm.Turn.halt{_}:
      Unit{}
    case _ Wm.Wasm.Turn.out_of_memory{}:
      Unit{}
    case _ Wm.Wasm.Turn.out_of_stack{}:
      Unit{}
    case _ Wm.Wasm.Turn.no_result{}:
      Unit{}
    case _ Wm.Wasm.Turn.unsupported{}:
      h
    case _ Wm.Wasm.Turn.trap{}:
      Unit{}
    case _ Wm.Wasm.Turn.not_done{}:
      Unit{}
    case Nil{} Wm.Wasm.Turn.effect{_, _, _}:
      Unit{}
    case Con{+i, +rest} Wm.Wasm.Turn.effect{+req, +inst, +left}:
      {\{Wm.Wasm.SessionOutcome.unsupported: h2 => h2; \{Wm.Wasm.SessionOutcome.halt: _ => _ => h2 => Unit{}; \{Wm.Wasm.SessionOutcome.yield: _ => h2 => Unit{}; \{Wm.Wasm.SessionOutcome.out_of_memory: h2 => Unit{}; \{Wm.Wasm.SessionOutcome.out_of_stack: h2 => Unit{}; \{Wm.Wasm.SessionOutcome.refused: h2 => Unit{}; \{Wm.Wasm.SessionOutcome.no_result: h2 => Unit{}; \{Wm.Wasm.SessionOutcome.trap: h2 => Unit{}; \{Wm.Wasm.SessionOutcome.not_done: h2 => Unit{}; \{}}}}}}}}}} : @o2: Wm.Wasm.SessionOutcome -> @h2: Inside(o2) -> Inside(Wm.Wasm.session.cons(req, o2))}(Wm.Wasm.run_session.turn(rest, Wm.Wasm.turn(left, inst, i)), turns(rest, Wm.Wasm.turn(left, inst, i), fx, a, r, g, turn(inst, fx, a, r, g, left, i, h)))

# Instances
# ---------

# the engine looks at a module that is fine
def looked(+f: Nat, +m: M.Mod, +e: Wm.Wasm.Engine, +h: {In.Mod.fine(m) == True{} : Bool}, +hn: {N.fits(32n, In.Mod.count(m)) == True{} : Bool}) ->
  {Wm.Wasm.instantiate(f, M.Mod.bytes(m), e) == Wm.Wasm.instantiate.valid(True{}, f, M.Mod.module(m), e) : Wm.Wasm.Made}:
  +ok = M.Mod.ok(m)
  +va = Mv.Mod.valid(m)
  +le = Sc.Secs.fit(M.Mod.secs(m))
  +h2 = K.and.r(ok, Bool.and(va, le), h)
  %Equal.sym(Maybe<&2, Sx.Wasm.Module>, Dc.Wasm.decode.module(M.Mod.bytes(m)), Some{M.Mod.module(m)}, M.read(m, K.and.l(ok, Bool.and(va, le), h), K.and.r(va, le, h2))) :
    {Wm.Wasm.instantiate.decoded(f, _, e) == Wm.Wasm.instantiate.valid(True{}, f, M.Mod.module(m), e) : Wm.Wasm.Made}
  %Equal.sym(Bool, Vd.Wasm.valid.module(M.Mod.module(m)), True{}, Mv.valid(m, K.and.l(va, le, h2), In.fs.fits(m, hn))) : {Wm.Wasm.instantiate.valid(_, f, M.Mod.module(m), e) == Wm.Wasm.instantiate.valid(True{}, f, M.Mod.module(m), e) : Wm.Wasm.Made}
  {==}

def crowded(+f: Nat, m: M.Mod, +lim: Word(64n), -gr: List<&2, Bool>, -cs: List<&2, Nat>, -bits: List<&2, Bool>, h: {In.Allows(lim, m) == False{} : Bool}) ->
  {Wm.Wasm.instantiate.accepted(True{}, f, M.Mod.module(m), lim, gr, cs, bits) == Wm.Wasm.Made.out_of_memory{} : Wm.Wasm.Made}:
  match m:
    case M.Mod{+ts, +fs, +p, +gs, +xs, +ns}:
      {\{True: \{True: h2 => K.ft({Wm.Wasm.instantiate.sized(Wm.Wasm.mems.if(True{}, Mm.Wasm.Mem{False{}, H.W64(0, p), None{}, Mm.Wasm.Bytes.zero{}}, u => Wm.Wasm.mems.if(True{}, Mm.Wasm.Mem{False{}, H.W64(0, 1), None{}, Mm.Wasm.Bytes.zero{}}, v => Some{Nil{}})), f, M.Mod.module(m), lim, gr, cs, In.Bits(bits)) == Wm.Wasm.Made.out_of_memory{} : Wm.Wasm.Made}, h2); \{False: h2 => {==}; \{}}}; \{False: _ => h2 => {==}; \{}}} : @a2: Bool -> @b2: Bool -> @h2: {Bool.and(a2, b2) == False{} : Bool} -> {Wm.Wasm.instantiate.sized(Wm.Wasm.mems.if(a2, Mm.Wasm.Mem{False{}, H.W64(0, p), None{}, Mm.Wasm.Bytes.zero{}}, u2 => Wm.Wasm.mems.if(b2, Mm.Wasm.Mem{False{}, H.W64(0, 1), None{}, Mm.Wasm.Bytes.zero{}}, v2 => Some{Nil{}})), f, M.Mod.module(m), lim, gr, cs, In.Bits(bits)) == Wm.Wasm.Made.out_of_memory{} : Wm.Wasm.Made}}(Cmp.is_le(Word.cmp(64n, H.W64(0, p), lim)), Cmp.is_le(Word.cmp(64n, H.W64(0, 1), lim)), h)

# Linked programs
# ---------------

def number.fits(+ss: Ho.Ss(), +i: Nat, +s: Sl.Slot, +h: {N.fits(27n, List.length(&2, Sl.Slot, ss)) == True{} : Bool}, +e: {Sl.At(ss, i) == Some{s} : Maybe<&2, Sl.Slot>}) -> {N.fits(32n, i) == True{} : Bool}:
  +j = List.length(&2, Sl.Slot, ss)
  N.fits.more(27n, 5n, i, N.fits.le(27n, i, j, K.lt.weak(i, j, Va.at.lt(ss, i, s, e)), h))

def count(+w: Nat, +ss: Ho.Ss(), +n: Nu.Nums, +a: Nat, +r: Nat, +ns: Bs(), +h: {N.fits(27n, List.length(&2, Sl.Slot, ss)) == True{} : Bool}) -> {N.fits(32n, In.Mod.count(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns))) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, F.Fn, Sl.Slots.fns(ss, n)), List.length(&2, Sl.Slot, ss), Fi.fns.len(ss, n)) : {N.fits(32n, _) == True{} : Bool}
  N.fits.more(27n, 5n, List.length(&2, Sl.Slot, ss), h)

# the module of the linked program l runs inside of the model
def linked(+l: Sl.Linked, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +h: Sl.Good(l, fs), +v: Fi.Valid(fs, ds), +f: Nat, +i: Bs(), +rs: List<&2, Bs()>, +e: Wm.Wasm.Engine) -> Inside(Wm.Wasm.run_session(f, M.Mod.bytes(Sl.Linked.mod(l)), i, rs, e)):
  match l:
    case Sl.Linked{+ss, +n, +w, +a, +r, +ns}:
      (_, k2) = h
      (_, k3) = k2
      (_, k4) = k3
      (+h4, k5) = k4
      (+h5, k6) = k5
      (+h6, +_) = k6
      %Sl.mod.is(ss, n, w, a, r, ns) : Inside(Wm.Wasm.run_session(f, M.Mod.bytes(_), i, rs, e))
      {\{Wm.Wasm.Engine: +lim => +gr => \{True: +cs => +bits => By.bool.of(In.Allows(lim, Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns)), b => Inside(Wm.Wasm.run_session(f, M.Mod.bytes(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns)), i, rs, Wm.Wasm.Engine{lim, gr, True{}, cs, bits})), +e2 => (+fx = In.Fx(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), lim, bits); +inst = {Wm.Wasm.Instance{fx, In.Start(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), gr, bits), cs} : Wm.Wasm.Instance}; (+inst2 = {Wm.Wasm.Instance{In.Fx(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), lim, bits), In.Start(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), gr, bits), cs} : Wm.Wasm.Instance}; %Equal.sym(Wm.Wasm.Made, Wm.Wasm.instantiate(f, M.Mod.bytes(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns)), Wm.Wasm.Engine{lim, gr, True{}, cs, bits}), Wm.Wasm.Made.instance{inst2, 0n}, In.started(f, Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), lim, gr, cs, bits, (%Equal.sym(M.Mod, Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), Sl.Linked.mod(l), Sl.mod.is(ss, n, w, a, r, ns)) : {In.Mod.fine(_) == True{} : Bool}; Fi.fine(l, fs, ds, h, v)), count(w, ss, n, a, r, ns, h6), e2)) : Inside(Wm.Wasm.run_session.made(f, _, i, rs)); %Equal.sym(Bool, Wm.Wasm.run.is_host(inst2), True{}, Ho.is_host(fx, U32.from_nat(a), U32.from_nat(r), Ho.host(w, ss, n, a, r, ns, lim, bits, number.fits(ss, a, Sl.Slot.alloc{}, h6, h4), number.fits(ss, r, Sl.Slot.run{}, h6, h5), h4, h5), In.Start(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), gr, bits), cs)) : Inside(Wm.Wasm.run_session.instance(_, Nat.sub(f, 0n), inst2, i, rs)); turns(rs, Wm.Wasm.turn(Nat.sub(f, 0n), inst, i), fx, U32.from_nat(a), U32.from_nat(r), Ho.host(w, ss, n, a, r, ns, lim, bits, number.fits(ss, a, Sl.Slot.alloc{}, h6, h4), number.fits(ss, r, Sl.Slot.run{}, h6, h5), h4, h5), turn(inst, fx, U32.from_nat(a), U32.from_nat(r), Ho.host(w, ss, n, a, r, ns, lim, bits, number.fits(ss, a, Sl.Slot.alloc{}, h6, h4), number.fits(ss, r, Sl.Slot.run{}, h6, h5), h4, h5), Nat.sub(f, 0n), i, {==})))), +e2 => (+en = {Wm.Wasm.Engine{lim, gr, True{}, cs, bits} : Wm.Wasm.Engine}; %Equal.sym(Wm.Wasm.Made, Wm.Wasm.instantiate(f, M.Mod.bytes(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns)), en), Wm.Wasm.instantiate.valid(True{}, f, M.Mod.module(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns)), en), looked(f, Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), en, (%Equal.sym(M.Mod, Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), Sl.Linked.mod(l), Sl.mod.is(ss, n, w, a, r, ns)) : {In.Mod.fine(_) == True{} : Bool}; Fi.fine(l, fs, ds, h, v)), count(w, ss, n, a, r, ns, h6))) : Inside(Wm.Wasm.run_session.made(f, _, i, rs)); %Equal.sym(Wm.Wasm.Made, Wm.Wasm.instantiate.accepted(True{}, f, M.Mod.module(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns)), lim, gr, cs, bits), Wm.Wasm.Made.out_of_memory{}, crowded(f, Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), lim, gr, cs, bits, e2)) : Inside(Wm.Wasm.run_session.made(f, _, i, rs)); Unit{})); \{False: +cs => +bits => (+en2 = {Wm.Wasm.Engine{lim, gr, False{}, cs, bits} : Wm.Wasm.Engine}; %Equal.sym(Wm.Wasm.Made, Wm.Wasm.instantiate(f, M.Mod.bytes(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns)), en2), Wm.Wasm.instantiate.valid(True{}, f, M.Mod.module(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns)), en2), looked(f, Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), en2, (%Equal.sym(M.Mod, Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), Sl.Linked.mod(l), Sl.mod.is(ss, n, w, a, r, ns)) : {In.Mod.fine(_) == True{} : Bool}; Fi.fine(l, fs, ds, h, v)), count(w, ss, n, a, r, ns, h6))) : Inside(Wm.Wasm.run_session.made(f, _, i, rs)); Unit{}); \{}}}; \{}} : @e3: Wm.Wasm.Engine -> Inside(Wm.Wasm.run_session(f, M.Mod.bytes(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns)), i, rs, e3))}(e)

def inside(o: Wm.Wasm.SessionOutcome, h: Inside(o), e: {o == Wm.Wasm.SessionOutcome.unsupported{} : Wm.Wasm.SessionOutcome}) -> Empty:
  K.ft(Empty, (%e : Inside(_); h : Inside(Wm.Wasm.SessionOutcome.unsupported{})))
