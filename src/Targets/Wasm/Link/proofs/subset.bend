# Link: a run of a linked module is never outside of the model's part of Wasm
# ===========================================================================
#
# The model says unsupported for a module that it can not decode or validate, for one
# that has not what the host uses, and for a call that no function takes. The fixed part
# of an instance never changes, so each call of a session finds its function.

import Base
import ../../../shared/outcome.bend as Oc
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/decode.bend as Dc
import ../../Model/shared/valid.bend as Vd
import ../../Model/shared/exec.bend as Ex
import ../../Model/impl.bend as Wm
import ../../../../Compiler/Native/impl.bend as Nt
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
import ../../../../Shared/proofs/nums.bend as Nms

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

def out.halt(r: Wm.Wasm.Outcome, -fx: Ex.Wasm.Fixed) -> Turned(Wm.Wasm.turn.out_halt(r), fx):
  match r:
    case Wm.Wasm.Outcome.result{_}:
      Unit{}
    case Wm.Wasm.Outcome.out_of_memory{}:
      Unit{}
    case Wm.Wasm.Outcome.out_of_stack{}:
      Unit{}
    case Wm.Wasm.Outcome.refused{}:
      Unit{}
    case Wm.Wasm.Outcome.no_result{}:
      Unit{}
    case Wm.Wasm.Outcome.unsupported{}:
      Unit{}
    case Wm.Wasm.Outcome.trap{}:
      Unit{}
    case Wm.Wasm.Outcome.not_done{}:
      Unit{}

def out.effect(r: Wm.Wasm.Outcome, -fx: Ex.Wasm.Fixed, -inst: Wm.Wasm.Instance, -left: Nat, h: {Instance.fixed(inst) == fx : Ex.Wasm.Fixed}) -> Turned(Wm.Wasm.turn.out_effect(r, inst, left), fx):
  match r:
    case Wm.Wasm.Outcome.result{_}:
      h
    case Wm.Wasm.Outcome.out_of_memory{}:
      Unit{}
    case Wm.Wasm.Outcome.out_of_stack{}:
      Unit{}
    case Wm.Wasm.Outcome.refused{}:
      Unit{}
    case Wm.Wasm.Outcome.no_result{}:
      Unit{}
    case Wm.Wasm.Outcome.unsupported{}:
      Unit{}
    case Wm.Wasm.Outcome.trap{}:
      Unit{}
    case Wm.Wasm.Outcome.not_done{}:
      Unit{}

def status(zero: Bool, one: Bool, two: Bool, three: Bool, +inst: Wm.Wasm.Instance, -left: Nat, -fx: Ex.Wasm.Fixed, h: {Instance.fixed(inst) == fx : Ex.Wasm.Fixed}) -> Turned(Wm.Wasm.turn.status(zero, one, two, three, inst, left), fx):
  match zero one two three:
    case True{} _ _ _:
      out.halt(Wm.Wasm.run.output(Wm.Wasm.run.mem(inst)), fx)
    case False{} True{} _ _:
      Unit{}
    case False{} False{} True{} _:
      Unit{}
    case False{} False{} False{} True{}:
      out.effect(Wm.Wasm.run.output(Wm.Wasm.run.mem(inst)), fx, inst, left, h)
    case False{} False{} False{} False{}:
      Unit{}

def ran(r: Wm.Wasm.Invoked, -f: Nat, -fx: Ex.Wasm.Fixed, h: Took(r, fx)) -> Turned(Wm.Wasm.turn.ran(r, f), fx):
  match r:
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.i32{+s}, _}, +inst, +used}:
      status(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), U32.is_eq(s, 3), inst, Nat.sub(f, used), fx, h)
    case Wm.Wasm.Invoked.values{Nil{}, _, _}:
      Unit{}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.i64{_}, _}, _, _}:
      Unit{}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.f32{_}, _}, _, _}:
      Unit{}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.f64{_}, _}, _, _}:
      Unit{}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.v128{_}, _}, _, _}:
      Unit{}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.null{_}, _}, _, _}:
      Unit{}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.func{_}, _}, _, _}:
      Unit{}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.exn{_}, _}, _, _}:
      Unit{}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.extern{_}, _}, _, _}:
      Unit{}
    case Wm.Wasm.Invoked.trap{_}:
      Unit{}
    case Wm.Wasm.Invoked.exception{_}:
      Unit{}
    case Wm.Wasm.Invoked.out_of_stack{_}:
      Unit{}
    case Wm.Wasm.Invoked.not_done{}:
      Unit{}
    case Wm.Wasm.Invoked.unsupported{}:
      h
# Turns
# -----

def run.took(+fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +g: Ho.Host(fx, a, r), +f: Nat, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +x: U32, +k: U32) ->
  Took(Wm.Wasm.invoke(f, Wm.Wasm.Instance{fx, s, cs}, Wm.Wasm.name.run(), [Sx.Wasm.Value.i32{x}, Sx.Wasm.Value.i32{k}]), fx):
  %Equal.sym(Wm.Wasm.Invoked, Wm.Wasm.invoke(f, Wm.Wasm.Instance{fx, s, cs}, Wm.Wasm.name.run(), [Sx.Wasm.Value.i32{x}, Sx.Wasm.Value.i32{k}]), Ho.Called(f, fx, Ho.Run.xs(), [Sx.Wasm.Value.i32{x}, Sx.Wasm.Value.i32{k}], s, cs),
    Ho.run(f, fx, a, r, g, s, cs, x, k)) : Took(_, fx)
  took(Ml.resume(f, 0n, fx, Fu.Begin(Ca.Callee(C.As.code(Ho.Run.xs(), Nil{}), Ca.Locals([Sx.Wasm.Value.i32{x}, Sx.Wasm.Value.i32{k}], Nil{})), s, cs)), fx)

def alloc.took(+fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +g: Ho.Host(fx, a, r), +f: Nat, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +k: U32) ->
  Took(Wm.Wasm.invoke(f, Wm.Wasm.Instance{fx, s, cs}, Wm.Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}]), fx):
  %Equal.sym(Wm.Wasm.Invoked, Wm.Wasm.invoke(f, Wm.Wasm.Instance{fx, s, cs}, Wm.Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}]), Ho.Called(f, fx, Ho.Alloc.xs(), [Sx.Wasm.Value.i32{k}], s, cs),
    Ho.alloc(f, fx, a, r, g, s, cs, k)) : Took(_, fx)
  took(Ml.resume(f, 0n, fx, Fu.Begin(Ca.Callee(C.As.code(Ho.Alloc.xs(), Nil{}), Ca.Locals([Sx.Wasm.Value.i32{k}], Nil{})), s, cs)), fx)

def written(m: Maybe<&2, Mm.Wasm.Mem>, inst: Wm.Wasm.Instance, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +g: Ho.Host(fx, a, r), +f: Nat, +x: U32, +k: U32, hi: {Instance.fixed(inst) == fx : Ex.Wasm.Fixed}) ->
  Turned(Wm.Wasm.turn.written(m, f, inst, x, k), fx):
  match m inst:
    case Some{+mem} Wm.Wasm.Instance{+fx0, +s, +cs}:
      %Equal.sym(Ex.Wasm.Fixed, fx0, fx, hi) : Turned(Wm.Wasm.turn.ran(Wm.Wasm.invoke(f, Wm.Wasm.Instance{_, Ex.Wasm.Store.with_mem(s, Maybe.default(&2, U32, Wm.Wasm.host.index(_), 0), mem), cs}, Wm.Wasm.name.run(), [Sx.Wasm.Value.i32{x}, Sx.Wasm.Value.i32{k}]), f), fx)
      +s2 = Ex.Wasm.Store.with_mem(s, Maybe.default(&2, U32, Wm.Wasm.host.index(fx), 0), mem)
      ran(Wm.Wasm.invoke(f, Wm.Wasm.Instance{fx, s2, cs}, Wm.Wasm.name.run(), [Sx.Wasm.Value.i32{x}, Sx.Wasm.Value.i32{k}]), f, fx, run.took(fx, a, r, g, f, s2, cs, x, k))
    case None{} _:
      Unit{}

def written32(ok: Bool, m: Mm.Wasm.Mem, inst: Wm.Wasm.Instance, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +g: Ho.Host(fx, a, r), +f: Nat, +x: U32, +k: U32, hi: {Instance.fixed(inst) == fx : Ex.Wasm.Fixed}) ->
  Turned(Wm.Wasm.turn.written32(ok, f, inst, m, x, k), fx):
  match ok:
    case True{}:
      written(Some{m}, inst, fx, a, r, g, f, x, k, hi)
    case False{}:
      Unit{}

def input(m: Maybe<&2, Mm.Wasm.Mem>, +inst: Wm.Wasm.Instance, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +g: Ho.Host(fx, a, r), +f: Nat, +x: U32, +k: U32, +i: Bs(), +hi: {Instance.fixed(inst) == fx : Ex.Wasm.Fixed}) ->
  Turned(Wm.Wasm.turn.input.of(m, f, inst, x, k, i), fx):
  match m:
    case Some{Mm.Wasm.Mem{False{}, +pages, +max, +bytes}}:
      written32(Ex.Wasm.fits(Ex.Wasm.u32(pages), x, k), Mm.Wasm.Mem{False{}, pages, max, Ex.Wasm.write.bytes(i, x, bytes)}, inst, fx, a, r, g, f, x, k, hi)
    case Some{Mm.Wasm.Mem{True{}, +pages, +max, +bytes}}:
      written(Mm.Wasm.Mem.write(Mm.Wasm.Mem{True{}, pages, max, bytes}, Ex.Wasm.w64(x), i), inst, fx, a, r, g, f, x, k, hi)
    case None{}:
      Unit{}

def alloced.if(full: Bool, +inst: Wm.Wasm.Instance, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +g: Ho.Host(fx, a, r), +f: Nat, +x: U32, +k: U32, +i: Bs(), +hi: {Instance.fixed(inst) == fx : Ex.Wasm.Fixed}) ->
  Turned(Wm.Wasm.turn.alloced.if(full, f, inst, x, k, i), fx):
  match full:
    case True{}:
      Unit{}
    case False{}:
      input(Wm.Wasm.run.mem(inst), inst, fx, a, r, g, f, x, k, i, hi)

def alloced(v: Wm.Wasm.Invoked, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +g: Ho.Host(fx, a, r), +f: Nat, +k: U32, +i: Bs(), h: Took(v, fx)) -> Turned(Wm.Wasm.turn.alloced(v, f, k, i), fx):
  match v:
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.i32{+x}, _}, +inst, +used}:
      alloced.if(U32.is_eq(x, 4294967295), inst, fx, a, r, g, Nat.sub(f, used), x, k, i, h)
    case Wm.Wasm.Invoked.values{Nil{}, _, _}:
      Unit{}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.i64{_}, _}, _, _}:
      Unit{}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.f32{_}, _}, _, _}:
      Unit{}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.f64{_}, _}, _, _}:
      Unit{}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.v128{_}, _}, _, _}:
      Unit{}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.null{_}, _}, _, _}:
      Unit{}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.func{_}, _}, _, _}:
      Unit{}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.exn{_}, _}, _, _}:
      Unit{}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.extern{_}, _}, _, _}:
      Unit{}
    case Wm.Wasm.Invoked.trap{_}:
      Unit{}
    case Wm.Wasm.Invoked.exception{_}:
      Unit{}
    case Wm.Wasm.Invoked.out_of_stack{_}:
      Unit{}
    case Wm.Wasm.Invoked.not_done{}:
      Unit{}
    case Wm.Wasm.Invoked.unsupported{}:
      h

def sized(m: Maybe<&2, U32>, inst: Wm.Wasm.Instance, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +g: Ho.Host(fx, a, r), +f: Nat, +i: Bs(), hi: {Instance.fixed(inst) == fx : Ex.Wasm.Fixed}) -> Turned(Wm.Wasm.turn.sized(m, f, inst, i), fx):
  match m inst:
    case None{} _:
      Unit{}
    case Some{+k} Wm.Wasm.Instance{+fx0, +s, +cs}:
      %Equal.sym(Ex.Wasm.Fixed, fx0, fx, hi) : Turned(Wm.Wasm.turn.alloced(Wm.Wasm.invoke(f, Wm.Wasm.Instance{_, s, cs}, Wm.Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}]), f, k, i), fx)
      alloced(Wm.Wasm.invoke(f, Wm.Wasm.Instance{fx, s, cs}, Wm.Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}]), fx, a, r, g, f, k, i, alloc.took(fx, a, r, g, f, s, cs, k))

# a turn of an instance with the fixed part fx, when some function takes each call of
# alloc and of run
def turn(+inst: Wm.Wasm.Instance, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +g: Ho.Host(fx, a, r), +f: Nat, +i: Bs(), hi: {Instance.fixed(inst) == fx : Ex.Wasm.Fixed}) -> Turned(Wm.Wasm.turn(f, inst, i), fx):
  sized(Wm.Wasm.length32(i), inst, fx, a, r, g, f, i, hi)

# Sessions
# --------

# a session that is not outside of the model
def Inside(o: Oc.Outcome) -> Data:
  match o:
    case Oc.Outcome.unsupported{}:
      No()
    case _:
      Unit

def cons(-req: Bs(), o: Oc.Outcome, h: Inside(o)) -> Inside(Wm.Wasm.session.cons(req, o)):
  match o:
    case Oc.Outcome.unsupported{}:
      h
    case Oc.Outcome.halt{_, _}:
      Unit{}
    case Oc.Outcome.yield{_}:
      Unit{}
    case Oc.Outcome.out_of_memory{}:
      Unit{}
    case Oc.Outcome.out_of_stack{}:
      Unit{}
    case Oc.Outcome.refused{}:
      Unit{}
    case Oc.Outcome.no_result{}:
      Unit{}
    case Oc.Outcome.trap{}:
      Unit{}
    case Oc.Outcome.not_done{}:
      Unit{}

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
      cons(req, Wm.Wasm.run_session.turn(rest, Wm.Wasm.turn(left, inst, i)), turns(rest, Wm.Wasm.turn(left, inst, i), fx, a, r, g, turn(inst, fx, a, r, g, left, i, h)))

# Instances
# ---------

# the engine looks at a module that is fine
def looked(+f: Nat, +m: M.Mod, +e: Wm.Wasm.Engine, +h: {In.Mod.fine(m) == True{} : Bool}, +hn: {N.fits(Nms.n32(), In.Mod.count(m)) == True{} : Bool}) ->
  {Wm.Wasm.instantiate(f, M.Mod.bytes(m), e) == Wm.Wasm.instantiate.valid(True{}, f, M.Mod.module(m), e) : Wm.Wasm.Made}:
  +ok = M.Mod.ok(m)
  +va = Mv.Mod.valid(m)
  +le = Sc.Secs.fit(M.Mod.secs(m))
  +h2 = K.and.r(ok, Bool.and(va, le), h)
  %Equal.sym(Maybe<&2, Sx.Wasm.Module>, Dc.Wasm.decode.module(M.Mod.bytes(m)), Some{M.Mod.module(m)}, M.read(m, K.and.l(ok, Bool.and(va, le), h), K.and.r(va, le, h2))) :
    {Wm.Wasm.instantiate.decoded(f, _, e) == Wm.Wasm.instantiate.valid(True{}, f, M.Mod.module(m), e) : Wm.Wasm.Made}
  %Equal.sym(Bool, Vd.Wasm.valid.module(M.Mod.module(m)), True{}, Mv.valid(m, K.and.l(va, le, h2), In.fs.fits(m, hn))) : {Wm.Wasm.instantiate.valid(_, f, M.Mod.module(m), e) == Wm.Wasm.instantiate.valid(True{}, f, M.Mod.module(m), e) : Wm.Wasm.Made}
  {==}

def crowded.if(a: Bool, b: Bool, -f: Nat, -m: Sx.Wasm.Module, -x: Mm.Wasm.Mem, -y: Mm.Wasm.Mem, -lim: Word(Nms.n64()), -gr: List<&2, Bool>, -cs: List<&2, Nat>, -rb: Ex.Wasm.Relaxed & List<&2, Bool>, h: {Bool.and(a, b) == False{} : Bool}) ->
  {Wm.Wasm.instantiate.sized(Wm.Wasm.mems.if(a, x, u => Wm.Wasm.mems.if(b, y, v => Some{Nil{}})), f, m, lim, gr, cs, rb) == Wm.Wasm.Made.out_of_memory{} : Wm.Wasm.Made}:
  match a b:
    case True{} True{}:
      K.ft({Wm.Wasm.instantiate.sized(Wm.Wasm.mems.if(True{}, x, u => Wm.Wasm.mems.if(True{}, y, v => Some{Nil{}})), f, m, lim, gr, cs, rb) == Wm.Wasm.Made.out_of_memory{} : Wm.Wasm.Made}, h)
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def crowded(+f: Nat, m: M.Mod, +lim: Word(Nms.n64()), -gr: List<&2, Bool>, -cs: List<&2, Nat>, -bits: List<&2, Bool>, h: {In.Allows(lim, m) == False{} : Bool}) ->
  {Wm.Wasm.instantiate.accepted(True{}, f, M.Mod.module(m), lim, gr, cs, bits) == Wm.Wasm.Made.out_of_memory{} : Wm.Wasm.Made}:
  match m:
    case M.Mod{+ts, +fs, +p, +gs, +xs, +ns}:
      crowded.if(Cmp.is_le(Word.cmp(Nms.n64(), H.W64(0, p), lim)), Cmp.is_le(Word.cmp(Nms.n64(), H.W64(0, 1), lim)), f, M.Mod.module(M.Mod{ts, fs, p, gs, xs, ns}), Mm.Wasm.Mem{False{}, H.W64(0, p), None{}, Mm.Wasm.Bytes.zero()}, Mm.Wasm.Mem{False{}, H.W64(0, 1), None{}, Mm.Wasm.Bytes.zero()}, lim, gr, cs, In.Bits(bits), h)

# an engine that lets the memory start: the session is that of the instance
def open(+f: Nat, +m: M.Mod, +i: Bs(), +rs: List<&2, Bs()>, +lim: Word(Nms.n64()), +gr: List<&2, Bool>, +cs: List<&2, Nat>, +bits: List<&2, Bool>, +h: {In.Mod.fine(m) == True{} : Bool}, +hn: {N.fits(Nms.n32(), In.Mod.count(m)) == True{} : Bool},
  +e: {In.Allows(lim, m) == True{} : Bool}, +o: {Wm.Wasm.run.is_host(Wm.Wasm.Instance{In.Fx(m, lim, bits), In.Start(m, gr, bits), cs}) == True{} : Bool},
  t: Inside(Wm.Wasm.run_session.turn(rs, Wm.Wasm.turn(Nat.sub(f, 0n), Wm.Wasm.Instance{In.Fx(m, lim, bits), In.Start(m, gr, bits), cs}, i)))) -> Inside(Wm.Wasm.run_session(f, M.Mod.bytes(m), i, rs, Wm.Wasm.Engine{lim, gr, True{}, cs, bits})):
  +inst = {Wm.Wasm.Instance{In.Fx(m, lim, bits), In.Start(m, gr, bits), cs} : Wm.Wasm.Instance}
  %Equal.sym(Wm.Wasm.Made, Wm.Wasm.instantiate(f, M.Mod.bytes(m), Wm.Wasm.Engine{lim, gr, True{}, cs, bits}), Wm.Wasm.Made.instance{inst, 0n}, In.started(f, m, lim, gr, cs, bits, h, hn, e)) : Inside(Wm.Wasm.run_session.made(f, _, i, rs))
  %Equal.sym(Bool, Wm.Wasm.run.is_host(inst), True{}, o) : Inside(Wm.Wasm.run_session.instance(_, Nat.sub(f, 0n), inst, i, rs))
  t

# an engine that does not
def closed(+f: Nat, +m: M.Mod, +i: Bs(), +rs: List<&2, Bs()>, +lim: Word(Nms.n64()), +gr: List<&2, Bool>, +cs: List<&2, Nat>, +bits: List<&2, Bool>, +h: {In.Mod.fine(m) == True{} : Bool}, +hn: {N.fits(Nms.n32(), In.Mod.count(m)) == True{} : Bool},
  +e: {In.Allows(lim, m) == False{} : Bool}) -> Inside(Wm.Wasm.run_session(f, M.Mod.bytes(m), i, rs, Wm.Wasm.Engine{lim, gr, True{}, cs, bits})):
  +en = {Wm.Wasm.Engine{lim, gr, True{}, cs, bits} : Wm.Wasm.Engine}
  %Equal.sym(Wm.Wasm.Made, Wm.Wasm.instantiate(f, M.Mod.bytes(m), en), Wm.Wasm.instantiate.valid(True{}, f, M.Mod.module(m), en), looked(f, m, en, h, hn)) : Inside(Wm.Wasm.run_session.made(f, _, i, rs))
  %Equal.sym(Wm.Wasm.Made, Wm.Wasm.instantiate.accepted(True{}, f, M.Mod.module(m), lim, gr, cs, bits), Wm.Wasm.Made.out_of_memory{}, crowded(f, m, lim, gr, cs, bits, e)) : Inside(Wm.Wasm.run_session.made(f, _, i, rs))
  Unit{}

def refused(+f: Nat, +m: M.Mod, +i: Bs(), +rs: List<&2, Bs()>, +lim: Word(Nms.n64()), +gr: List<&2, Bool>, +cs: List<&2, Nat>, +bits: List<&2, Bool>, +h: {In.Mod.fine(m) == True{} : Bool}, +hn: {N.fits(Nms.n32(), In.Mod.count(m)) == True{} : Bool}) ->
  Inside(Wm.Wasm.run_session(f, M.Mod.bytes(m), i, rs, Wm.Wasm.Engine{lim, gr, False{}, cs, bits})):
  +en = {Wm.Wasm.Engine{lim, gr, False{}, cs, bits} : Wm.Wasm.Engine}
  %Equal.sym(Wm.Wasm.Made, Wm.Wasm.instantiate(f, M.Mod.bytes(m), en), Wm.Wasm.instantiate.valid(True{}, f, M.Mod.module(m), en), looked(f, m, en, h, hn)) : Inside(Wm.Wasm.run_session.made(f, _, i, rs))
  Unit{}

def allowed(b: Bool, +m: M.Mod, +a: U32, +r: U32, +lim: Word(Nms.n64()), +bits: List<&2, Bool>, +g: Ho.Host(In.Fx(m, lim, bits), a, r), +f: Nat, +i: Bs(), +rs: List<&2, Bs()>, +gr: List<&2, Bool>, +cs: List<&2, Nat>, +h: {In.Mod.fine(m) == True{} : Bool},
  +hn: {N.fits(Nms.n32(), In.Mod.count(m)) == True{} : Bool}, +e: {In.Allows(lim, m) == b : Bool}) -> Inside(Wm.Wasm.run_session(f, M.Mod.bytes(m), i, rs, Wm.Wasm.Engine{lim, gr, True{}, cs, bits})):
  match b:
    case True{}:
      +fx = In.Fx(m, lim, bits)
      +inst = {Wm.Wasm.Instance{fx, In.Start(m, gr, bits), cs} : Wm.Wasm.Instance}
      open(f, m, i, rs, lim, gr, cs, bits, h, hn, e, Ho.is_host(fx, a, r, g, In.Start(m, gr, bits), cs), turns(rs, Wm.Wasm.turn(Nat.sub(f, 0n), inst, i), fx, a, r, g, turn(inst, fx, a, r, g, Nat.sub(f, 0n), i, {==})))
    case False{}:
      closed(f, m, i, rs, lim, gr, cs, bits, h, hn, e)

# a session of the module on any engine
def session(e: Wm.Wasm.Engine, +w: Nat, +ss: Ho.Ss(), +n: Nu.Nums, +a: Nat, +r: Nat, +ns: Bs(), +ha: {N.fits(Nms.n32(), a) == True{} : Bool}, +hr: {N.fits(Nms.n32(), r) == True{} : Bool}, +ea: {Sl.At(ss, a) == Some{Sl.Slot.alloc{}} : Maybe<&2, Sl.Slot>}, +er: {Sl.At(ss, r) == Some{Sl.Slot.run{}} : Maybe<&2, Sl.Slot>},
  +f: Nat, +i: Bs(), +rs: List<&2, Bs()>, +h: {In.Mod.fine(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns)) == True{} : Bool}, +hn: {N.fits(Nms.n32(), In.Mod.count(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns))) == True{} : Bool}) -> Inside(Wm.Wasm.run_session(f, M.Mod.bytes(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns)), i, rs, e)):
  match e:
    case Wm.Wasm.Engine{+lim, +gr, True{}, +cs, +bits}:
      allowed(In.Allows(lim, Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns)), Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), U32.from_nat(a), U32.from_nat(r), lim, bits, Ho.host(w, ss, n, a, r, ns, lim, bits, ha, hr, ea, er), f, i, rs, gr, cs, h, hn, {==})
    case Wm.Wasm.Engine{+lim, +gr, False{}, +cs, +bits}:
      refused(f, Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), i, rs, lim, gr, cs, bits, h, hn)

# Linked programs
# ---------------

def number.fits(+ss: Ho.Ss(), +i: Nat, +s: Sl.Slot, +h: {N.fits(Nms.n27(), List.length(&2, Sl.Slot, ss)) == True{} : Bool}, +e: {Sl.At(ss, i) == Some{s} : Maybe<&2, Sl.Slot>}) -> {N.fits(Nms.n32(), i) == True{} : Bool}:
  +j = List.length(&2, Sl.Slot, ss)
  N.fits.more(Nms.n27(), 5n, i, N.fits.le(Nms.n27(), i, j, K.lt.weak(i, j, Va.at.lt(ss, i, s, e)), h))

def count(+w: Nat, +ss: Ho.Ss(), +n: Nu.Nums, +a: Nat, +r: Nat, +ns: Bs(), +h: {N.fits(Nms.n27(), List.length(&2, Sl.Slot, ss)) == True{} : Bool}) -> {N.fits(Nms.n32(), In.Mod.count(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns))) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, F.Fn, Sl.Slots.fns(ss, n)), List.length(&2, Sl.Slot, ss), Fi.fns.len(ss, n)) : {N.fits(Nms.n32(), _) == True{} : Bool}
  N.fits.more(Nms.n27(), 5n, List.length(&2, Sl.Slot, ss), h)

# the module of the linked program l runs inside of the model
def linked(l: Sl.Linked, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +h: Sl.Good(l, fs), v: Fi.Valid(fs, ds), +f: Nat, +i: Bs(), +rs: List<&2, Bs()>, +e: Wm.Wasm.Engine) -> Inside(Wm.Wasm.run_session(f, M.Mod.bytes(Sl.Linked.mod(l)), i, rs, e)):
  match l:
    case Sl.Linked{+ss, +n, +w, +a, +r, +ns}:
      (_, k2) = h
      (_, k3) = k2
      (_, k4) = k3
      (+h4, k5) = k4
      (+h5, k6) = k5
      (+h6, _) = k6
      %Sl.mod.is(ss, n, w, a, r, ns) : Inside(Wm.Wasm.run_session(f, M.Mod.bytes(_), i, rs, e))
      session(e, w, ss, n, a, r, ns, number.fits(ss, a, Sl.Slot.alloc{}, h6, h4), number.fits(ss, r, Sl.Slot.run{}, h6, h5), h4, h5, f, i, rs, 
        (%Equal.sym(M.Mod, Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), Sl.Linked.mod(Sl.Linked{ss, n, w, a, r, ns}), Sl.mod.is(ss, n, w, a, r, ns)) : {In.Mod.fine(_) == True{} : Bool}; Fi.fine(Sl.Linked{ss, n, w, a, r, ns}, fs, ds, h, v)), count(w, ss, n, a, r, ns, h6))

def inside(o: Oc.Outcome, h: Inside(o), e: {o == Oc.Outcome.unsupported{} : Oc.Outcome}) -> Empty:
  K.ft(Empty, (%e : Inside(_); h : Inside(Oc.Outcome.unsupported{})))
