import Base
import ../Shared/shared.bend as Sd
import ./shared/shared/syntax.bend as Sx
import ./shared/shared/memory.bend as Mm
import ./shared/decode.bend as Dc
import ./shared/valid.bend as Vd
import ./shared/exec.bend as Ex

# Wasm
# ====
#
# WebAssembly 3.0, as the core spec defines it (README 1.6), but for Wasm
# GC and imports: the binary format (decode.bend), validation (valid.bend)
# and execution (exec.bend), with the engine's choices (Wasm.Engine).
# Wasm.run(f, w, i, e) runs the module of the bytes w on the input bytes i,
# in at most f steps, on the engine e, which decides what the spec leaves
# open. A module that the model does not decode or validate gives
# unsupported and does not run.

# Types
# -----

# how a run ends: what run gives (Host); out_of_stack when the engine refuses
# a call, and refused when it refuses the module (Wasm.Engine)
type Wasm.Outcome is Data:
  Wasm.Outcome.result{bytes: List<&2, Word(8n)>}
  Wasm.Outcome.out_of_memory{}
  Wasm.Outcome.out_of_stack{}
  Wasm.Outcome.refused{}
  Wasm.Outcome.no_result{}
  Wasm.Outcome.unsupported{}
  Wasm.Outcome.trap{}
  Wasm.Outcome.not_done{}

# what an engine decides that the spec leaves open: the most pages that it
# gives each memory, and its answers to grows within the limits, of memories
# and tables, in order (False refuses one; past the list, it grants each);
# whether it accepts the module, which it may refuse for its size, or for
# its numbers of functions, locals or nested blocks (spec, appendix:
# Implementation Limitations); its answers to the calls, in order, each the
# most frames that its call stack holds after that call (Wasm.grants.call);
# and its bits, read in order, each False past the list: at instantiation,
# the relaxed parameters (spec 4.3.6; exec.bend: Wasm.Relaxed) R_fmadd,
# R_fmin, R_fmax, R_idot, R_iq15mulr, R_trunc_u, R_trunc_s, R_swizzle and
# R_laneselect, of a bit each but R_fmin and R_fmax of two (the first
# lowest), which the instance keeps for its whole life; for each NaN result
# (of a vector, each lane in order), its sign, then, when it may be any
# arithmetic NaN, its payload's bits below the top one, which is 1 (else its
# payload is canonical; exec.bend: Wasm.out); for each lane of relaxed_trunc
# that R makes any value, its 32 bits; and for each NaN(n) of relaxed_min or
# relaxed_max, its sign. A call is the host's invocation of an export, the
# start function, or a call instruction, and pushes one frame; a tail call
# takes its caller's place, and is none. An engine may answer as it likes,
# for example by the bytes of its frames, but the run takes only the
# answers. A run of f steps takes at most f answers to grows (a step grows
# at most once), f + 3 to calls (the start function, the host's two
# invocations, and a call a step) and 11 + 128 * f bits (a step takes at most
# 128, for four lanes of relaxed_trunc), so lists give each sequence of
# answers and bits, also one that never ends, its part that the run uses: a
# claim that holds for all lists at one f holds for every engine
type Wasm.Engine is Data:
  Wasm.Engine{pages: Word(64n), grows: List<&2, Bool>, accepts: Bool, calls: List<&2, Nat>, bits: List<&2, Bool>}

# an instance (spec 4.2): what stays the same through its runs, its store,
# and the engine's answers to the calls after it
type Wasm.Instance is Data:
  Wasm.Instance{fixed: Ex.Wasm.Fixed, s: Ex.Wasm.Store, calls: List<&2, Nat>}

# how an instantiation ends: an instance, and the steps that its start
# function took (0 without one); a module that the model does not take; the
# engine's refusal of the module, of a memory's size, or of a call; a trap
# (a segment that does not fit, or of the start function) or an exception;
# or no end within the fuel
type Wasm.Made is Data:
  Wasm.Made.instance{inst: Wasm.Instance, used: Nat}
  Wasm.Made.unsupported{}
  Wasm.Made.refused{}
  Wasm.Made.out_of_memory{}
  Wasm.Made.trap{}
  Wasm.Made.exception{}
  Wasm.Made.out_of_stack{}
  Wasm.Made.not_done{}

# how an invocation ends: its results, with the instance after it and the
# steps that it took; a trap or an exception, with the instance after it; the
# engine's refusal of a call, with the instance at it; no end within the
# fuel; or no such function, or arguments that it does not take
type Wasm.Invoked is Data:
  Wasm.Invoked.values{vs: List<&2, Sx.Wasm.Value>, inst: Wasm.Instance, used: Nat}
  Wasm.Invoked.trap{inst: Wasm.Instance}
  Wasm.Invoked.exception{inst: Wasm.Instance}
  Wasm.Invoked.out_of_stack{inst: Wasm.Instance}
  Wasm.Invoked.not_done{}
  Wasm.Invoked.unsupported{}

# Calls
# -----
#
# The call stack (spec 4.4.10), one step of its top frame per unit of fuel.

# how a call ends: its results, the store, the engine's answers to the calls
# after it, and the steps that it took; a trap or an exception, with the
# store and the answers; the engine's refusal of a call, with the store and
# the answers after it; or no end within the fuel
type Wasm.Call is Data:
  Wasm.Call.done{results: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, calls: List<&2, Nat>, steps: Nat}
  Wasm.Call.trap{s: Ex.Wasm.Store, calls: List<&2, Nat>}
  Wasm.Call.exception{s: Ex.Wasm.Store, calls: List<&2, Nat>}
  Wasm.Call.out_of_stack{s: Ex.Wasm.Store, calls: List<&2, Nat>}
  Wasm.Call.not_done{}

# the engine's answer to a call after which the stack holds k frames: an
# answer n grants it when k <= n, so 0 refuses any call; past its answers,
# it grants each
def Wasm.grants.call(cs: List<&2, Nat>, k: Nat) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{n, _}:
      Nat.is_le(k, n)

# each answer of the engine to the calls is at least n: it grants each call
# after which the stack holds at most n frames, as an engine does that holds
# any n frames of the module's functions, whatever bytes each takes
def Wasm.holds(cs: List<&2, Nat>, +n: Nat) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{c, rest}:
      Nat.is_le(n, c) && Wasm.holds(rest, n)

# a call, after which the stack is frames: when the engine grants it (ok),
# the run goes on, with the engine's next answers cs; when it refuses, the
# run ends (spec, appendix: Implementation Limitations)
def Wasm.call.pushed(
  ok: Bool, frames: List<&2, Ex.Wasm.Frame>, s: Ex.Wasm.Store, cs: List<&2, Nat>,
  more: List<&2, Ex.Wasm.Frame> -> Ex.Wasm.Store -> List<&2, Nat> -> Wasm.Call
) -> Wasm.Call:
  match ok:
    case True{}:
      more(frames, s, cs)
    case False{}:
      Wasm.Call.out_of_stack{s, cs}

# the results rs of a function (spec 4.4.10): on its caller's stack; with no
# caller, the call's end
def Wasm.call.return(
  rs: List<&2, Sx.Wasm.Value>, callers: List<&2, Ex.Wasm.Frame>, s: Ex.Wasm.Store, cs: List<&2, Nat>, n: Nat,
  more: List<&2, Ex.Wasm.Frame> -> Ex.Wasm.Store -> List<&2, Nat> -> Wasm.Call
) -> Wasm.Call:
  match callers:
    case Nil{}:
      Wasm.Call.done{rs, s, cs, n}
    case Con{Ex.Wasm.Frame{code, labels, results, stack, locals}, rest}:
      more(Con{Ex.Wasm.Frame{code, labels, results,
        List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, rs), stack), locals}, rest}, s, cs)

# an exception of address a that leaves a function (spec 4.4.9:
# throw_ref): its caller throws it again, from the call; with no caller,
# the call's end
def Wasm.call.thrown(
  a: U32, callers: List<&2, Ex.Wasm.Frame>, s: Ex.Wasm.Store, cs: List<&2, Nat>,
  more: List<&2, Ex.Wasm.Frame> -> Ex.Wasm.Store -> List<&2, Nat> -> Wasm.Call
) -> Wasm.Call:
  match callers:
    case Nil{}:
      Wasm.Call.exception{s, cs}
    case Con{Ex.Wasm.Frame{code, labels, results, stack, locals}, rest}:
      more(Con{Ex.Wasm.Frame{Con{Sx.Wasm.Instr.throw_ref{}, code}, labels, results,
        Con{Sx.Wasm.Value.exn{a}, stack}, locals}, rest}, s, cs)

def Wasm.call.stepped(
  st: Ex.Wasm.Step, +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, n: Nat,
  more: List<&2, Ex.Wasm.Frame> -> Ex.Wasm.Store -> List<&2, Nat> -> Wasm.Call
) -> Wasm.Call:
  match st:
    case Ex.Wasm.Step.next{f, s}:
      more(Con{f, callers}, s, cs)
    case Ex.Wasm.Step.call{callee, caller, s}:
      Wasm.call.pushed(Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers)),
        Con{callee, Con{caller, callers}}, s, List.drop(&2, Nat, cs, 1n), more)
    case Ex.Wasm.Step.tail{callee, s}:
      more(Con{callee, callers}, s, cs)
    case Ex.Wasm.Step.done{rs, s}:
      Wasm.call.return(rs, callers, s, cs, n, more)
    case Ex.Wasm.Step.trap{s}:
      Wasm.Call.trap{s, cs}
    case Ex.Wasm.Step.throw{a, s}:
      Wasm.call.thrown(a, callers, s, cs, more)

# the steps of a running call stack, one per unit of fuel, with the engine's
# answers cs to the calls, after n steps
def Wasm.call.go(
  fuel: Nat, n: Nat, +fx: Ex.Wasm.Fixed, frames: List<&2, Ex.Wasm.Frame>, s: Ex.Wasm.Store, cs: List<&2, Nat>
) -> Wasm.Call:
  match fuel frames:
    case 0n _:
      Wasm.Call.not_done{}
    case 1n+k Nil{}:
      Wasm.Call.trap{s, cs}
    case 1n+k Con{f, callers}:
      +m: Nat = 1n+n
      Wasm.call.stepped(Ex.Wasm.step(fx, f, s), callers, cs, m, fs => st => c => Wasm.call.go(k, m, fx, fs, st, c))

# a call of the function, of q results, to the arguments, in order (spec
# 4.4.10), with the engine's answers cs to the calls: its locals are the
# arguments, then its own locals at their defaults
def Wasm.call(
  fuel: Nat, fx: Ex.Wasm.Fixed, q: Nat, func: Sx.Wasm.Func, args: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, +cs: List<&2, Nat>
) -> Wasm.Call:
  match func:
    case Sx.Wasm.Func{_, ls, body}:
      Wasm.call.pushed(Wasm.grants.call(cs, 1n),
        [Ex.Wasm.Frame{body, Nil{}, q, Nil{}, List.append(&2, Sx.Wasm.Value, args, Ex.Wasm.defaults(ls))}], s,
        List.drop(&2, Nat, cs, 1n), fs => st => c => Wasm.call.go(fuel, 0n, fx, fs, st, c))

# Instances
# ---------
#
# Instantiation (spec 4.5.4) and invocation (spec 4.5.5), as the host does
# them: the spec's own tests use these.

# a number of 0 to 3, of two bits, the first lowest
def Wasm.relaxed4(lo: Bool, hi: Bool) -> Nat:
  match lo hi:
    case False{} False{}:
      0n
    case True{} False{}:
      1n
    case False{} True{}:
      2n
    case True{} True{}:
      3n

def Wasm.relaxed.of(w: Word(11n)) -> Ex.Wasm.Relaxed:
  match w:
    case WCon{a, WCon{b0, WCon{b1, WCon{c0, WCon{c1, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, WCon{i, WNil{}}}}}}}}}}}}:
      Ex.Wasm.Relaxed{a, Wasm.relaxed4(b0, b1), Wasm.relaxed4(c0, c1), d, e, f, g, h, i}

# the relaxed parameters, of the engine's first 11 bits (Wasm.Engine)
def Wasm.relaxed(r: Word(11n) & List<&2, Bool>) -> Ex.Wasm.Relaxed & List<&2, Bool>:
  (w, bits) = r
  (Wasm.relaxed.of(w), bits)

def Wasm.mems.con(m: Mm.Wasm.Mem, r: Maybe<&2, List<&2, Mm.Wasm.Mem>>) -> Maybe<&2, List<&2, Mm.Wasm.Mem>>:
  match r:
    case None{}:
      None{}
    case Some{ms}:
      Some{Con{m, ms}}

def Wasm.mems.if(ok: Bool, m: Mm.Wasm.Mem, more: Unit -> Maybe<&2, List<&2, Mm.Wasm.Mem>>) -> Maybe<&2, List<&2, Mm.Wasm.Mem>>:
  match ok:
    case True{}:
      Wasm.mems.con(m, more(Unit{}))
    case False{}:
      None{}

def Wasm.is64(at: Sx.Wasm.Addrtype) -> Bool:
  match at:
    case Sx.Wasm.Addrtype.i64{}:
      True{}
    case Sx.Wasm.Addrtype.i32{}:
      False{}

# the memories of the types ts (spec 4.5.3: allocmem), each at its minimum,
# of zeros, when that is within the engine's page limit; else none
def Wasm.mems(ts: List<&2, Sx.Wasm.Memtype>, +pages: Word(64n)) -> Maybe<&2, List<&2, Mm.Wasm.Mem>>:
  match ts:
    case Nil{}:
      Some{Nil{}}
    case Con{Sx.Wasm.Memtype{at, Sx.Wasm.Limits{+min, max}}, rest}:
      Wasm.mems.if(Cmp.is_le(Word.cmp(64n, min, pages)), Mm.Wasm.Mem.alloc(Wasm.is64(at), min, max),
        u => Wasm.mems(rest, pages))

def Wasm.eval.next(p: Ex.Wasm.Plain, more: List<&2, Sx.Wasm.Value> -> Maybe<&2, Sx.Wasm.Value>) -> Maybe<&2, Sx.Wasm.Value>:
  match p:
    case Ex.Wasm.Plain.ok{stack, _}:
      more(stack)
    case Ex.Wasm.Plain.trap{_}:
      None{}

# an instruction of a constant expression (spec 3.4.13): a constant, a
# reference, the value of a global before it, or an add, sub or mul
def Wasm.eval.instr(x: Sx.Wasm.Instr, stack: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store) -> Ex.Wasm.Plain:
  match x:
    case Sx.Wasm.Instr.const{v}:
      Ex.Wasm.Plain.ok{Con{v, stack}, s}
    case Sx.Wasm.Instr.ref_null{ht}:
      Ex.Wasm.Plain.ok{Con{Sx.Wasm.Value.null{ht}, stack}, s}
    case Sx.Wasm.Instr.ref_func{f}:
      Ex.Wasm.Plain.ok{Con{Sx.Wasm.Value.func{f}, stack}, s}
    case Sx.Wasm.Instr.global_get{i}:
      Ex.Wasm.exec.global_get(i, stack, s)
    case Sx.Wasm.Instr.binop{_, op}:
      Ex.Wasm.exec.binop(op, stack, s)
    case _:
      Ex.Wasm.Plain.trap{s}

def Wasm.eval.go(xs: List<&2, Sx.Wasm.Instr>, stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> Maybe<&2, Sx.Wasm.Value>:
  match xs:
    case Nil{}:
      List.head(&2, Sx.Wasm.Value, stack)
    case Con{x, rest}:
      Wasm.eval.next(Wasm.eval.instr(x, stack, s), st => Wasm.eval.go(rest, st, s))

# the value of a constant expression (spec 4.4.11: Eval_expr), of the
# globals of the store s
def Wasm.eval(xs: List<&2, Sx.Wasm.Instr>, s: Ex.Wasm.Store) -> Maybe<&2, Sx.Wasm.Value>:
  Wasm.eval.go(xs, Nil{}, s)

# the store s with one more global, of the value v
def Wasm.with_global(+s: Ex.Wasm.Store, v: Sx.Wasm.Value) -> Ex.Wasm.Store:
  Ex.Wasm.Store.with_globals(s, List.append(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(s), [v]))

# the store s with the globals (spec 4.5.4: evalglobals), each the value of
# its initializer, of the globals before it
def Wasm.globals(gs: List<&2, Sx.Wasm.Global>, +s: Ex.Wasm.Store) -> Maybe<&2, Ex.Wasm.Store>:
  match gs:
    case Nil{}:
      Some{s}
    case Con{Sx.Wasm.Global{_, init}, rest}:
      Maybe.bind(&2, Sx.Wasm.Value, Ex.Wasm.Store, Wasm.eval(init, s), v => Wasm.globals(rest, Wasm.with_global(s, v)))

def Wasm.values.con(v: Sx.Wasm.Value, r: Maybe<&2, List<&2, Sx.Wasm.Value>>) -> Maybe<&2, List<&2, Sx.Wasm.Value>>:
  match r:
    case None{}:
      None{}
    case Some{vs}:
      Some{Con{v, vs}}

# the values of constant expressions (spec 4.5.4: evalexprs)
def Wasm.values(es: List<&2, List<&2, Sx.Wasm.Instr>>, +s: Ex.Wasm.Store) -> Maybe<&2, List<&2, Sx.Wasm.Value>>:
  match es:
    case Nil{}:
      Some{Nil{}}
    case Con{e, rest}:
      Maybe.bind(&2, Sx.Wasm.Value, List<&2, Sx.Wasm.Value>, Wasm.eval(e, s), v => Wasm.values.con(v, Wasm.values(rest, s)))

def Wasm.tables.con(t: Ex.Wasm.Tab, r: Maybe<&2, List<&2, Ex.Wasm.Tab>>) -> Maybe<&2, List<&2, Ex.Wasm.Tab>>:
  match r:
    case None{}:
      None{}
    case Some{ts}:
      Some{Con{t, ts}}

# the tables (spec 4.5.3: alloctable), each at its minimum, each entry its
# initializer's value
def Wasm.tables(ts: List<&2, Sx.Wasm.Table>, +s: Ex.Wasm.Store) -> Maybe<&2, List<&2, Ex.Wasm.Tab>>:
  match ts:
    case Nil{}:
      Some{Nil{}}
    case Con{Sx.Wasm.Table{Sx.Wasm.Tabletype{at, Sx.Wasm.Limits{min, max}, _, _}, init}, rest}:
      Maybe.bind(&2, Sx.Wasm.Value, List<&2, Ex.Wasm.Tab>, Wasm.eval(init, s),
        v => Wasm.tables.con(Ex.Wasm.Tab{Wasm.is64(at), min, max, Ex.Wasm.Refs.all{v}}, Wasm.tables(rest, s)))

def Wasm.elems.con(vs: List<&2, Sx.Wasm.Value>, r: Maybe<&2, List<&2, List<&2, Sx.Wasm.Value>>>) -> Maybe<&2, List<&2, List<&2, Sx.Wasm.Value>>>:
  match r:
    case None{}:
      None{}
    case Some{es}:
      Some{Con{vs, es}}

# the references of the element segments (spec 4.5.4: evalexprss)
def Wasm.elems(es: List<&2, Sx.Wasm.Elem>, +s: Ex.Wasm.Store) -> Maybe<&2, List<&2, List<&2, Sx.Wasm.Value>>>:
  match es:
    case Nil{}:
      Some{Nil{}}
    case Con{Sx.Wasm.Elem{_, _, init, _}, rest}:
      Maybe.bind(&2, List<&2, Sx.Wasm.Value>, List<&2, List<&2, Sx.Wasm.Value>>, Wasm.values(init, s),
        vs => Wasm.elems.con(vs, Wasm.elems(rest, s)))

# the bytes of the data segments
def Wasm.datas(ds: List<&2, Sx.Wasm.Data>) -> List<&2, List<&2, Word(8n)>>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Sx.Wasm.Data{bs, _}, rest}:
      Con{bs, Wasm.datas(rest)}

# the store s with the element segment i dropped (spec 4.4.6: elem.drop)
def Wasm.drop_elem(+i: U32, +s: Ex.Wasm.Store) -> Ex.Wasm.Store:
  Ex.Wasm.Store.with_elems(s, Ex.Wasm.put(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.elems(s), i, Nil{}))

# the store s with the data segment i dropped (spec 4.4.7: data.drop)
def Wasm.drop_data(+i: U32, +s: Ex.Wasm.Store) -> Ex.Wasm.Store:
  Ex.Wasm.Store.with_datas(s, Ex.Wasm.put(List<&2, Word(8n)>, Ex.Wasm.Store.datas(s), i, Nil{}))

# the table x with the references xs from a; none, a trap, when they pass
# its size
def Wasm.init.table(t: Maybe<&2, Ex.Wasm.Tab>, x: U32, +a: Word(64n), +xs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> Maybe<&2, Ex.Wasm.Store>:
  match t:
    case Some{Ex.Wasm.Tab{is64, +size, max, refs}}:
      Bool.pick(Maybe<&2, Ex.Wasm.Store>, Ex.Wasm.fits64(size, a, Sd.Word.from_nat(64n, List.length(&2, Sx.Wasm.Value, xs))),
        Some{Ex.Wasm.Store.with_table(s, x, Ex.Wasm.Tab{is64, size, max, Ex.Wasm.Refs.write(xs, a, refs)})}, None{})
    case None{}:
      None{}

# the element segment i, of the references xs, in its mode (spec 4.5.4:
# runelem): an active one is table.init of all of it, then elem.drop; a
# declarative one is elem.drop
def Wasm.init.elem(m: Sx.Wasm.Mode, +i: U32, +xs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> Maybe<&2, Ex.Wasm.Store>:
  match m:
    case Sx.Wasm.Mode.active{+x, offset}:
      Maybe.bind(&2, Sx.Wasm.Value, Ex.Wasm.Store, Wasm.eval(offset, s),
        a => Maybe.map(&2, Ex.Wasm.Store, Ex.Wasm.Store, s2 => Wasm.drop_elem(i, s2),
          Wasm.init.table(Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), x), x, Ex.Wasm.addr(a), xs, s)))
    case Sx.Wasm.Mode.passive{}:
      Some{s}
    case Sx.Wasm.Mode.declarative{}:
      Some{Wasm.drop_elem(i, s)}

# the element segments from index i, in order
def Wasm.init.elems(es: List<&2, Sx.Wasm.Elem>, +i: U32, +s: Ex.Wasm.Store) -> Maybe<&2, Ex.Wasm.Store>:
  match es:
    case Nil{}:
      Some{s}
    case Con{Sx.Wasm.Elem{_, _, _, mode}, rest}:
      Maybe.bind(&2, Ex.Wasm.Store, Ex.Wasm.Store,
        Wasm.init.elem(mode, i,
          Maybe.default(&2, List<&2, Sx.Wasm.Value>, Ex.Wasm.at(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.elems(s), i), Nil{}), s),
        s2 => Wasm.init.elems(rest, U32.inc(i), s2))

# the data segment i in its mode (spec 4.5.4: rundata): an active one is
# memory.init of all of it, then data.drop
def Wasm.init.data(m: Sx.Wasm.Mode, +i: U32, +s: Ex.Wasm.Store) -> Maybe<&2, Ex.Wasm.Store>:
  match m:
    case Sx.Wasm.Mode.active{+x, offset}:
      Maybe.bind(&2, Sx.Wasm.Value, Ex.Wasm.Store, Wasm.eval(offset, s),
        a => Maybe.bind(&2, Mm.Wasm.Mem, Ex.Wasm.Store, Ex.Wasm.Store.mem(s, x),
          mem => Maybe.map(&2, Mm.Wasm.Mem, Ex.Wasm.Store, m2 => Wasm.drop_data(i, Ex.Wasm.Store.with_mem(s, x, m2)),
            Mm.Wasm.Mem.write(mem, Ex.Wasm.addr(a),
              Maybe.default(&2, List<&2, Word(8n)>, Ex.Wasm.at(List<&2, Word(8n)>, Ex.Wasm.Store.datas(s), i), Nil{})))))
    case _:
      Some{s}

# the data segments from index i, in order
def Wasm.init.datas(ds: List<&2, Sx.Wasm.Data>, +i: U32, s: Ex.Wasm.Store) -> Maybe<&2, Ex.Wasm.Store>:
  match ds:
    case Nil{}:
      Some{s}
    case Con{Sx.Wasm.Data{_, mode}, rest}:
      Maybe.bind(&2, Ex.Wasm.Store, Ex.Wasm.Store, Wasm.init.data(mode, i, s), s2 => Wasm.init.datas(rest, U32.inc(i), s2))

# the element segments' references and the data segments' bytes in the
# store, then the active segments run, elements first (spec 4.5.4)
def Wasm.instantiate.segments(+es: List<&2, Sx.Wasm.Elem>, +ds: List<&2, Sx.Wasm.Data>, +s: Ex.Wasm.Store) -> Maybe<&2, Ex.Wasm.Store>:
  Maybe.bind(&2, List<&2, List<&2, Sx.Wasm.Value>>, Ex.Wasm.Store, Wasm.elems(es, s),
    vs => Maybe.bind(&2, Ex.Wasm.Store, Ex.Wasm.Store,
      Wasm.init.elems(es, 0, Ex.Wasm.Store.with_datas(Ex.Wasm.Store.with_elems(s, vs), Wasm.datas(ds))),
      s2 => Wasm.init.datas(ds, 0, s2)))

# the store of the module with the memories ms (spec 4.5.4): its globals'
# values, its tables, its segments; none, a trap, when a segment does not fit
def Wasm.instantiate.store(
  m: Sx.Wasm.Module, ms: List<&2, Mm.Wasm.Mem>, grows: List<&2, Bool>, bits: List<&2, Bool>
) -> Maybe<&2, Ex.Wasm.Store>:
  match m:
    case Sx.Wasm.Module{_, _, tables, _, globals, _, elems, datas, _, _}:
      Maybe.bind(&2, Ex.Wasm.Store, Ex.Wasm.Store, Wasm.globals(globals, Ex.Wasm.Store{Nil{}, ms, Nil{}, Nil{}, Nil{}, Nil{}, grows, bits}),
        +s1 => Maybe.bind(&2, List<&2, Ex.Wasm.Tab>, Ex.Wasm.Store, Wasm.tables(tables, s1),
          ts => Wasm.instantiate.segments(elems, datas, Ex.Wasm.Store.with_tables(s1, ts))))

# how a call of the start function ends
def Wasm.made(c: Wasm.Call, fx: Ex.Wasm.Fixed) -> Wasm.Made:
  match c:
    case Wasm.Call.done{_, s, cs, n}:
      Wasm.Made.instance{Wasm.Instance{fx, s, cs}, n}
    case Wasm.Call.trap{_, _}:
      Wasm.Made.trap{}
    case Wasm.Call.exception{_, _}:
      Wasm.Made.exception{}
    case Wasm.Call.out_of_stack{_, _}:
      Wasm.Made.out_of_stack{}
    case Wasm.Call.not_done{}:
      Wasm.Made.not_done{}

def Wasm.module.types(m: Sx.Wasm.Module) -> List<&2, Sx.Wasm.Functype>:
  match m:
    case Sx.Wasm.Module{ts, _, _, _, _, _, _, _, _, _}:
      ts

def Wasm.module.start(m: Sx.Wasm.Module) -> Maybe<&2, U32>:
  match m:
    case Sx.Wasm.Module{_, _, _, _, _, _, _, _, st, _}:
      st

def Wasm.module.exports(m: Sx.Wasm.Module) -> List<&2, Sx.Wasm.Export>:
  match m:
    case Sx.Wasm.Module{_, _, _, _, _, _, _, _, _, es}:
      es

def Wasm.instantiate.start(f: Maybe<&2, Sx.Wasm.Func>, fuel: Nat, +fx: Ex.Wasm.Fixed, s: Ex.Wasm.Store, cs: List<&2, Nat>) -> Wasm.Made:
  match f:
    case Some{func}:
      Wasm.made(Wasm.call(fuel, fx, 0n, func, Nil{}, s, cs), fx)
    case None{}:
      Wasm.Made.trap{}

# the start function, if any, called in at most fuel steps (spec 4.5.4)
def Wasm.instantiate.started(st: Maybe<&2, U32>, fuel: Nat, +fx: Ex.Wasm.Fixed, s: Ex.Wasm.Store, cs: List<&2, Nat>) -> Wasm.Made:
  match st:
    case None{}:
      Wasm.Made.instance{Wasm.Instance{fx, s, cs}, 0n}
    case Some{x}:
      Wasm.instantiate.start(Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), x), fuel, fx, s, cs)

def Wasm.instantiate.stored(s: Maybe<&2, Ex.Wasm.Store>, fuel: Nat, fx: Ex.Wasm.Fixed, st: Maybe<&2, U32>, cs: List<&2, Nat>) -> Wasm.Made:
  match s:
    case None{}:
      Wasm.Made.trap{}
    case Some{store}:
      Wasm.instantiate.started(st, fuel, fx, store, cs)

def Wasm.instantiate.relaxed(
  rb: Ex.Wasm.Relaxed & List<&2, Bool>, fuel: Nat, +m: Sx.Wasm.Module, ms: List<&2, Mm.Wasm.Mem>, pages: Word(64n),
  grows: List<&2, Bool>, cs: List<&2, Nat>
) -> Wasm.Made:
  (r, bits) = rb
  Wasm.instantiate.stored(Wasm.instantiate.store(m, ms, grows, bits), fuel,
    Ex.Wasm.Fixed{m, Vd.Wasm.valid.canon(Wasm.module.types(m), Wasm.module.types(m), Nil{}, 0), pages, r}, Wasm.module.start(m), cs)

def Wasm.instantiate.sized(
  ms: Maybe<&2, List<&2, Mm.Wasm.Mem>>, fuel: Nat, m: Sx.Wasm.Module, pages: Word(64n), grows: List<&2, Bool>,
  cs: List<&2, Nat>, rb: Ex.Wasm.Relaxed & List<&2, Bool>
) -> Wasm.Made:
  match ms:
    case None{}:
      Wasm.Made.out_of_memory{}
    case Some{mems}:
      Wasm.instantiate.relaxed(rb, fuel, m, mems, pages, grows, cs)

def Wasm.instantiate.accepted(
  ok: Bool, fuel: Nat, +m: Sx.Wasm.Module, +pages: Word(64n), grows: List<&2, Bool>, cs: List<&2, Nat>, bits: List<&2, Bool>
) -> Wasm.Made:
  match ok:
    case False{}:
      Wasm.Made.refused{}
    case True{}:
      match m:
        case Sx.Wasm.Module{ts, fs, tables, +mems, globals, tags, elems, datas, start, exports}:
          Wasm.instantiate.sized(Wasm.mems(mems, pages), fuel,
            Sx.Wasm.Module{ts, fs, tables, mems, globals, tags, elems, datas, start, exports}, pages, grows, cs,
            Wasm.relaxed(Ex.Wasm.bits(11n, bits)))

def Wasm.instantiate.valid(ok: Bool, fuel: Nat, m: Sx.Wasm.Module, e: Wasm.Engine) -> Wasm.Made:
  match ok:
    case False{}:
      Wasm.Made.unsupported{}
    case True{}:
      match e:
        case Wasm.Engine{pages, grows, a, cs, bits}:
          Wasm.instantiate.accepted(a, fuel, m, pages, grows, cs, bits)

def Wasm.instantiate.decoded(fuel: Nat, m: Maybe<&2, Sx.Wasm.Module>, e: Wasm.Engine) -> Wasm.Made:
  match m:
    case None{}:
      Wasm.Made.unsupported{}
    case Some{+module}:
      Wasm.instantiate.valid(Vd.Wasm.valid.module(module), fuel, module, e)

# an instance of the module of the bytes w on the engine e, after its start
# function, if any, ran in at most fuel steps: a module that the model does
# not decode or validate is unsupported on every engine, and one that the
# engine refuses has no instance
def Wasm.instantiate(fuel: Nat, w: List<&2, Word(8n)>, e: Wasm.Engine) -> Wasm.Made:
  Wasm.instantiate.decoded(fuel, Dc.Wasm.decode.module(w), e)

def Wasm.export.if(hit: Bool, x: Sx.Wasm.Externidx, more: Unit -> Maybe<&2, Sx.Wasm.Externidx>) -> Maybe<&2, Sx.Wasm.Externidx>:
  match hit:
    case True{}:
      Some{x}
    case False{}:
      more(Unit{})

# what the module exports as name
def Wasm.export(es: List<&2, Sx.Wasm.Export>, +name: List<&2, Word(8n)>) -> Maybe<&2, Sx.Wasm.Externidx>:
  match es:
    case Nil{}:
      None{}
    case Con{Sx.Wasm.Export{n, x}, rest}:
      Wasm.export.if(Sd.Name.is_eq(n, name), x, u => Wasm.export(rest, name))

# the heap types of a hierarchy (spec 3.3.3): 0 for functions, 1 for
# external references, 2 for exceptions
def Wasm.top(ht: Sx.Wasm.Heaptype) -> Nat:
  match ht:
    case Sx.Wasm.Heaptype.extern{}:
      1n
    case Sx.Wasm.Heaptype.noextern{}:
      1n
    case Sx.Wasm.Heaptype.exn{}:
      2n
    case Sx.Wasm.Heaptype.noexn{}:
      2n
    case _:
      0n

def Wasm.is_func_type(+fx: Ex.Wasm.Fixed, f: Maybe<&2, Sx.Wasm.Func>, y: U32) -> Bool:
  match f:
    case Some{Sx.Wasm.Func{x, _, _}}:
      Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(fx), x, y)
    case None{}:
      False{}

# the value v has the type t (spec 4.1: Val_ok), for an argument of an
# invocation
def Wasm.is_of(+fx: Ex.Wasm.Fixed, v: Sx.Wasm.Value, t: Sx.Wasm.Valtype) -> Bool:
  match v t:
    case Sx.Wasm.Value.i32{_} Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}:
      True{}
    case Sx.Wasm.Value.i64{_} Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}:
      True{}
    case Sx.Wasm.Value.f32{_} Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f32{}}:
      True{}
    case Sx.Wasm.Value.f64{_} Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f64{}}:
      True{}
    case Sx.Wasm.Value.v128{_} Sx.Wasm.Valtype.v128{}:
      True{}
    case Sx.Wasm.Value.null{h} Sx.Wasm.Valtype.ref{null, ht}:
      null && Nat.is_eq(Wasm.top(h), Wasm.top(ht))
    case Sx.Wasm.Value.func{_} Sx.Wasm.Valtype.ref{_, Sx.Wasm.Heaptype.func{}}:
      True{}
    case Sx.Wasm.Value.func{a} Sx.Wasm.Valtype.ref{_, Sx.Wasm.Heaptype.idx{y}}:
      Wasm.is_func_type(fx, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), a), y)
    case Sx.Wasm.Value.extern{_} Sx.Wasm.Valtype.ref{_, Sx.Wasm.Heaptype.extern{}}:
      True{}
    case Sx.Wasm.Value.exn{_} Sx.Wasm.Valtype.ref{_, Sx.Wasm.Heaptype.exn{}}:
      True{}
    case _ _:
      False{}

# the values vs have the types ts, one each
def Wasm.are_of(+fx: Ex.Wasm.Fixed, vs: List<&2, Sx.Wasm.Value>, ts: List<&2, Sx.Wasm.Valtype>) -> Bool:
  match vs ts:
    case Nil{} Nil{}:
      True{}
    case Con{v, vr} Con{t, tr}:
      Wasm.is_of(fx, v, t) && Wasm.are_of(fx, vr, tr)
    case _ _:
      False{}

def Wasm.invoked(c: Wasm.Call, fx: Ex.Wasm.Fixed) -> Wasm.Invoked:
  match c:
    case Wasm.Call.done{vs, s, cs, n}:
      Wasm.Invoked.values{vs, Wasm.Instance{fx, s, cs}, n}
    case Wasm.Call.trap{s, cs}:
      Wasm.Invoked.trap{Wasm.Instance{fx, s, cs}}
    case Wasm.Call.exception{s, cs}:
      Wasm.Invoked.exception{Wasm.Instance{fx, s, cs}}
    case Wasm.Call.out_of_stack{s, cs}:
      Wasm.Invoked.out_of_stack{Wasm.Instance{fx, s, cs}}
    case Wasm.Call.not_done{}:
      Wasm.Invoked.not_done{}

def Wasm.invoke.arity(
  ok: Bool, fuel: Nat, +fx: Ex.Wasm.Fixed, q: Nat, f: Sx.Wasm.Func, args: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store,
  cs: List<&2, Nat>
) -> Wasm.Invoked:
  match ok:
    case True{}:
      Wasm.invoked(Wasm.call(fuel, fx, q, f, args, s, cs), fx)
    case False{}:
      Wasm.Invoked.unsupported{}

# a call of the function f, of the type t
def Wasm.invoke.typed(
  t: Maybe<&2, Sx.Wasm.Functype>, f: Sx.Wasm.Func, fuel: Nat, +fx: Ex.Wasm.Fixed, +args: List<&2, Sx.Wasm.Value>,
  s: Ex.Wasm.Store, cs: List<&2, Nat>
) -> Wasm.Invoked:
  match t:
    case None{}:
      Wasm.Invoked.unsupported{}
    case Some{Sx.Wasm.Functype{ps, qs}}:
      Wasm.invoke.arity(Wasm.are_of(fx, args, ps), fuel, fx, List.length(&2, Sx.Wasm.Valtype, qs), f, args, s, cs)

def Wasm.invoke.func(
  f: Maybe<&2, Sx.Wasm.Func>, fuel: Nat, +fx: Ex.Wasm.Fixed, args: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, cs: List<&2, Nat>
) -> Wasm.Invoked:
  match f:
    case None{}:
      Wasm.Invoked.unsupported{}
    case Some{Sx.Wasm.Func{+x, ls, body}}:
      Wasm.invoke.typed(Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), x), Sx.Wasm.Func{x, ls, body}, fuel, fx, args, s, cs)

def Wasm.invoke.found(
  x: Maybe<&2, Sx.Wasm.Externidx>, fuel: Nat, +fx: Ex.Wasm.Fixed, args: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store,
  cs: List<&2, Nat>
) -> Wasm.Invoked:
  match x:
    case Some{Sx.Wasm.Externidx.func{i}}:
      Wasm.invoke.func(Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), fuel, fx, args, s, cs)
    case _:
      Wasm.Invoked.unsupported{}

def Wasm.fixed.exports(fx: Ex.Wasm.Fixed) -> List<&2, Sx.Wasm.Export>:
  match fx:
    case Ex.Wasm.Fixed{m, _, _, _}:
      Wasm.module.exports(m)

# a call of the function exported as name (spec 4.5.5), with the arguments
# in order, in at most fuel steps; unsupported when no such function takes
# them
def Wasm.invoke(fuel: Nat, inst: Wasm.Instance, name: List<&2, Word(8n)>, args: List<&2, Sx.Wasm.Value>) -> Wasm.Invoked:
  match inst:
    case Wasm.Instance{+fx, s, cs}:
      Wasm.invoke.found(Wasm.export(Wasm.fixed.exports(fx), name), fuel, fx, args, s, cs)

def Wasm.get.of(x: Maybe<&2, Sx.Wasm.Externidx>, s: Ex.Wasm.Store) -> Maybe<&2, Sx.Wasm.Value>:
  match x:
    case Some{Sx.Wasm.Externidx.global{g}}:
      Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), g)
    case _:
      None{}

# the value of the global exported as name, if any
def Wasm.get(inst: Wasm.Instance, name: List<&2, Word(8n)>) -> Maybe<&2, Sx.Wasm.Value>:
  match inst:
    case Wasm.Instance{fx, s, _}:
      Wasm.get.of(Wasm.export(Wasm.fixed.exports(fx), name), s)

# Host
# ----
#
# How a compiled program runs. Its module exports its memory as "memory",
# alloc, of an i32 parameter and an i32 result, and run, of 2 i32 parameters
# and an i32 result. The host calls alloc(n) for the n bytes of the input;
# -1 means out of memory. It writes the input from the address that alloc
# gives, then calls run(address, n), which gives 0 for a result, 1 for out
# of memory and 2 for no result. For a result, bytes 0 to 3 of the memory
# hold the output's address, and bytes 4 to 7 its length. The start
# function, if any, and the two calls take at most f steps in all; an
# exception that leaves them, as a trap, ends the run.

# the names that the host uses, as ASCII bytes
def Wasm.name.memory() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(109), Sd.Byte.from_u32(101), Sd.Byte.from_u32(109), Sd.Byte.from_u32(111), Sd.Byte.from_u32(114), Sd.Byte.from_u32(121)]

def Wasm.name.alloc() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(97), Sd.Byte.from_u32(108), Sd.Byte.from_u32(108), Sd.Byte.from_u32(111), Sd.Byte.from_u32(99)]

def Wasm.name.run() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(114), Sd.Byte.from_u32(117), Sd.Byte.from_u32(110)]

def Wasm.length32.if(full: Bool, more: Unit -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match full:
    case True{}:
      None{}
    case False{}:
      more(Unit{})

def Wasm.length32.go(xs: List<&2, Word(8n)>, +n: U32) -> Maybe<&2, U32>:
  match xs:
    case Nil{}:
      Some{n}
    case Con{_, rest}:
      Wasm.length32.if(U32.is_eq(n, 4294967295), u => Wasm.length32.go(rest, U32.inc(n)))

# the number of bytes, as a U32 when it fits
def Wasm.length32(xs: List<&2, Word(8n)>) -> Maybe<&2, U32>:
  Wasm.length32.go(xs, 0)

# the types ts are n i32s
def Wasm.is_i32s(ts: List<&2, Sx.Wasm.Valtype>, n: Nat) -> Bool:
  match ts n:
    case Nil{} 0n:
      True{}
    case Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, rest} 1n+p:
      Wasm.is_i32s(rest, p)
    case _ _:
      False{}

def Wasm.host.functype(t: Maybe<&2, Sx.Wasm.Functype>, p: Nat, q: Nat) -> Bool:
  match t:
    case Some{Sx.Wasm.Functype{ps, qs}}:
      Wasm.is_i32s(ps, p) && Wasm.is_i32s(qs, q)
    case None{}:
      False{}

def Wasm.host.type(f: Maybe<&2, Sx.Wasm.Func>, +fx: Ex.Wasm.Fixed, p: Nat, q: Nat) -> Bool:
  match f:
    case Some{Sx.Wasm.Func{x, _, _}}:
      Wasm.host.functype(Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), x), p, q)
    case None{}:
      False{}

# the export x is a function of p i32 parameters and q i32 results
def Wasm.host.func(+fx: Ex.Wasm.Fixed, x: Maybe<&2, Sx.Wasm.Externidx>, p: Nat, q: Nat) -> Bool:
  match x:
    case Some{Sx.Wasm.Externidx.func{i}}:
      Wasm.host.type(Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), fx, p, q)
    case _:
      False{}

# the index of the memory of the export x
def Wasm.host.memory(x: Maybe<&2, Sx.Wasm.Externidx>) -> Maybe<&2, U32>:
  match x:
    case Some{Sx.Wasm.Externidx.memory{i}}:
      Some{i}
    case _:
      None{}

# the index of the memory that the module exports as memory
def Wasm.host.index(fx: Ex.Wasm.Fixed) -> Maybe<&2, U32>:
  Wasm.host.memory(Wasm.export(Wasm.fixed.exports(fx), Wasm.name.memory()))

# the memory that the module exports as memory
def Wasm.run.mem(inst: Wasm.Instance) -> Maybe<&2, Mm.Wasm.Mem>:
  match inst:
    case Wasm.Instance{fx, +s, _}:
      Maybe.bind(&2, U32, Mm.Wasm.Mem, Wasm.host.index(fx), x => Ex.Wasm.Store.mem(s, x))

# the n bytes of the memory bytes m from a, in a memory whose addresses have
# 64 bits when is64
def Wasm.mem.read_bytes(n: Nat, +is64: Bool, +m: Mm.Wasm.Bytes, +a: Word(64n)) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Mm.Wasm.Bytes.get(is64, a, m), Wasm.mem.read_bytes(p, is64, m, Word.inc(64n, a))}

def Wasm.run.read.if(ok: Bool, is64: Bool, m: Mm.Wasm.Bytes, a: Word(64n), n: Word(32n)) -> Wasm.Outcome:
  match ok:
    case True{}:
      Wasm.Outcome.result{Wasm.mem.read_bytes(Word.to_nat(32n, n), is64, m, a)}
    case False{}:
      Wasm.Outcome.trap{}

# the output: the n bytes from the address a, when they fit
def Wasm.run.read(m: Mm.Wasm.Mem, +a: Word(32n), +n: Word(32n)) -> Wasm.Outcome:
  match m:
    case Mm.Wasm.Mem{is64, pages, _, bytes}:
      Wasm.run.read.if(Mm.Wasm.Mem.fits(pages, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a)), Sd.Word.pad(32n, 32n, n)), is64, bytes,
        Sd.Word.pad(32n, 32n, a), n)

def Wasm.run.output.of(a: Maybe<&2, Word(32n)>, n: Maybe<&2, Word(32n)>, m: Mm.Wasm.Mem) -> Wasm.Outcome:
  match a n:
    case Some{x} Some{k}:
      Wasm.run.read(m, x, k)
    case _ _:
      Wasm.Outcome.trap{}

def Wasm.run.output.if(ok: Bool, bytes: Mm.Wasm.Bytes, a: U32, n: U32) -> Wasm.Outcome:
  match ok:
    case True{}:
      Wasm.Outcome.result{Ex.Wasm.read.bytes(U32.to_nat(n), bytes, a)}
    case False{}:
      Wasm.Outcome.trap{}

def Wasm.run.output.n(+p: U32, +a: U32, r: Ex.Wasm.Peek<U32>) -> Wasm.Outcome:
  match r:
    case Ex.Wasm.Peek{+n, bytes}:
      Wasm.run.output.if(Ex.Wasm.fits(p, a, n), bytes, a, n)

def Wasm.run.output.a(+p: U32, r: Ex.Wasm.Peek<U32>) -> Wasm.Outcome:
  match r:
    case Ex.Wasm.Peek{a, bytes}:
      Wasm.run.output.n(p, a, Ex.Wasm.read32(bytes, 4))

def Wasm.run.output.at(ok: Bool, p: U32, bytes: Mm.Wasm.Bytes) -> Wasm.Outcome:
  match ok:
    case True{}:
      Wasm.run.output.a(p, Ex.Wasm.read32(bytes, 0))
    case False{}:
      Wasm.Outcome.trap{}

# the output: the length at byte 4 of the bytes from the address at byte 0;
# of a 32-bit memory, by the model before this one's functions (Wasm/i32/impl.bend)
def Wasm.run.output(m: Maybe<&2, Mm.Wasm.Mem>) -> Wasm.Outcome:
  match m:
    case Some{Mm.Wasm.Mem{False{}, +pages, _, bytes}}:
      Wasm.run.output.at(Ex.Wasm.fits(Ex.Wasm.u32(pages), 0, 8), Ex.Wasm.u32(pages), bytes)
    case Some{Mm.Wasm.Mem{True{}, +pages, +max, +bytes}}:
      Wasm.run.output.of(Mm.Wasm.Mem.load(4n, Mm.Wasm.Mem{True{}, pages, max, bytes}, Word.zero(64n), Word.zero(64n)),
        Mm.Wasm.Mem.load(4n, Mm.Wasm.Mem{True{}, pages, max, bytes}, Word.zero(64n), Sd.Word.from_nat(64n, 4n)),
        Mm.Wasm.Mem{True{}, pages, max, bytes})
    case None{}:
      Wasm.Outcome.trap{}

def Wasm.run.status(zero: Bool, one: Bool, two: Bool, m: Maybe<&2, Mm.Wasm.Mem>) -> Wasm.Outcome:
  match zero one two:
    case True{} _ _:
      Wasm.run.output(m)
    case False{} True{} _:
      Wasm.Outcome.out_of_memory{}
    case False{} False{} True{}:
      Wasm.Outcome.no_result{}
    case False{} False{} False{}:
      Wasm.Outcome.trap{}

# what run gave
def Wasm.run.ran(r: Wasm.Invoked) -> Wasm.Outcome:
  match r:
    case Wasm.Invoked.values{Con{Sx.Wasm.Value.i32{+s}, _}, inst, _}:
      Wasm.run.status(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), Wasm.run.mem(inst))
    case Wasm.Invoked.trap{_}:
      Wasm.Outcome.trap{}
    case Wasm.Invoked.exception{_}:
      Wasm.Outcome.trap{}
    case Wasm.Invoked.out_of_stack{_}:
      Wasm.Outcome.out_of_stack{}
    case Wasm.Invoked.not_done{}:
      Wasm.Outcome.not_done{}
    case Wasm.Invoked.unsupported{}:
      Wasm.Outcome.unsupported{}
    case _:
      Wasm.Outcome.trap{}

def Wasm.run.written(m: Maybe<&2, Mm.Wasm.Mem>, f: Nat, inst: Wasm.Instance, a: U32, n: U32) -> Wasm.Outcome:
  match m inst:
    case Some{mem} Wasm.Instance{+fx, s, cs}:
      Wasm.run.ran(Wasm.invoke(f,
        Wasm.Instance{fx, Ex.Wasm.Store.with_mem(s, Maybe.default(&2, U32, Wasm.host.index(fx), 0), mem), cs}, Wasm.name.run(),
        [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}]))
    case None{} _:
      Wasm.Outcome.trap{}

def Wasm.run.written32(ok: Bool, f: Nat, inst: Wasm.Instance, m: Mm.Wasm.Mem, a: U32, n: U32) -> Wasm.Outcome:
  match ok:
    case True{}:
      Wasm.run.written(Some{m}, f, inst, a, n)
    case False{}:
      Wasm.Outcome.trap{}

def Wasm.run.input.of(m: Maybe<&2, Mm.Wasm.Mem>, f: Nat, inst: Wasm.Instance, +a: U32, +n: U32, i: List<&2, Word(8n)>) -> Wasm.Outcome:
  match m:
    case Some{Mm.Wasm.Mem{False{}, +pages, max, bytes}}:
      Wasm.run.written32(Ex.Wasm.fits(Ex.Wasm.u32(pages), a, n), f, inst,
        Mm.Wasm.Mem{False{}, pages, max, Ex.Wasm.write.bytes(i, a, bytes)}, a, n)
    case Some{Mm.Wasm.Mem{True{}, pages, max, bytes}}:
      Wasm.run.written(Mm.Wasm.Mem.write(Mm.Wasm.Mem{True{}, pages, max, bytes}, Ex.Wasm.w64(a), i), f, inst, a, n)
    case None{}:
      Wasm.Outcome.trap{}

# the input written from the address a, when its n bytes fit; in a 32-bit
# memory, by the model before this one's functions (Wasm/i32/impl.bend)
def Wasm.run.input(f: Nat, +inst: Wasm.Instance, a: U32, n: U32, i: List<&2, Word(8n)>) -> Wasm.Outcome:
  Wasm.run.input.of(Wasm.run.mem(inst), f, inst, a, n, i)

def Wasm.run.alloced.if(full: Bool, f: Nat, inst: Wasm.Instance, a: U32, n: U32, i: List<&2, Word(8n)>) -> Wasm.Outcome:
  match full:
    case True{}:
      Wasm.Outcome.out_of_memory{}
    case False{}:
      Wasm.run.input(f, inst, a, n, i)

# what alloc gave: the input's address, or -1 for out of memory; run then
# has the steps that alloc left
def Wasm.run.alloced(r: Wasm.Invoked, f: Nat, n: U32, i: List<&2, Word(8n)>) -> Wasm.Outcome:
  match r:
    case Wasm.Invoked.values{Con{Sx.Wasm.Value.i32{+a}, _}, inst, used}:
      Wasm.run.alloced.if(U32.is_eq(a, 4294967295), Nat.sub(f, used), inst, a, n, i)
    case Wasm.Invoked.trap{_}:
      Wasm.Outcome.trap{}
    case Wasm.Invoked.exception{_}:
      Wasm.Outcome.trap{}
    case Wasm.Invoked.out_of_stack{_}:
      Wasm.Outcome.out_of_stack{}
    case Wasm.Invoked.not_done{}:
      Wasm.Outcome.not_done{}
    case Wasm.Invoked.unsupported{}:
      Wasm.Outcome.unsupported{}
    case _:
      Wasm.Outcome.trap{}

# the input's length: an input of 2^32 bytes or more cannot fit in memory
def Wasm.run.sized(n: Maybe<&2, U32>, +f: Nat, inst: Wasm.Instance, i: List<&2, Word(8n)>) -> Wasm.Outcome:
  match n:
    case None{}:
      Wasm.Outcome.out_of_memory{}
    case Some{+k}:
      Wasm.run.alloced(Wasm.invoke(f, inst, Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}]), f, k, i)

# the module exports what the host uses
def Wasm.run.is_host(inst: Wasm.Instance) -> Bool:
  match inst:
    case Wasm.Instance{+fx, _, _}:
      +es = Wasm.fixed.exports(fx)
      Maybe.is_some(&2, U32, Wasm.host.memory(Wasm.export(es, Wasm.name.memory()))) &&
        Wasm.host.func(fx, Wasm.export(es, Wasm.name.alloc()), 1n, 1n) &&
        Wasm.host.func(fx, Wasm.export(es, Wasm.name.run()), 2n, 1n)

def Wasm.run.instance(ok: Bool, f: Nat, inst: Wasm.Instance, +i: List<&2, Word(8n)>) -> Wasm.Outcome:
  match ok:
    case True{}:
      Wasm.run.sized(Wasm.length32(i), f, inst, i)
    case False{}:
      Wasm.Outcome.unsupported{}

def Wasm.run.made(f: Nat, made: Wasm.Made, i: List<&2, Word(8n)>) -> Wasm.Outcome:
  match made:
    case Wasm.Made.instance{+inst, used}:
      Wasm.run.instance(Wasm.run.is_host(inst), Nat.sub(f, used), inst, i)
    case Wasm.Made.unsupported{}:
      Wasm.Outcome.unsupported{}
    case Wasm.Made.refused{}:
      Wasm.Outcome.refused{}
    case Wasm.Made.out_of_memory{}:
      Wasm.Outcome.out_of_memory{}
    case Wasm.Made.trap{}:
      Wasm.Outcome.trap{}
    case Wasm.Made.exception{}:
      Wasm.Outcome.trap{}
    case Wasm.Made.out_of_stack{}:
      Wasm.Outcome.out_of_stack{}
    case Wasm.Made.not_done{}:
      Wasm.Outcome.not_done{}

# a run of the module of the bytes w on the input bytes i, in at most f
# steps of its functions, on the engine e
def Wasm.run(+f: Nat, w: List<&2, Word(8n)>, i: List<&2, Word(8n)>, e: Wasm.Engine) -> Wasm.Outcome:
  Wasm.run.made(f, Wasm.instantiate(f, w, e), i)

# Sessions (status 3 = effect)
# ----------------------------
#
# Same 3 exports (memory, alloc, run) as Wasm.run, extended with status 3
# (effect): run emits request bytes at mem[0..8] while keeping the instance
# alive; the host passes each response via alloc + run. Batch programs never
# return status 3.

type Wasm.SessionOutcome is Data:
  Wasm.SessionOutcome.halt{reqs: List<&2, List<&2, Word(8n)>>, out: List<&2, Word(8n)>}
  Wasm.SessionOutcome.yield{reqs: List<&2, List<&2, Word(8n)>>}
  Wasm.SessionOutcome.out_of_memory{}
  Wasm.SessionOutcome.out_of_stack{}
  Wasm.SessionOutcome.refused{}
  Wasm.SessionOutcome.no_result{}
  Wasm.SessionOutcome.unsupported{}
  Wasm.SessionOutcome.trap{}
  Wasm.SessionOutcome.not_done{}

type Wasm.Turn is Data:
  Wasm.Turn.halt{out: List<&2, Word(8n)>}
  Wasm.Turn.effect{req: List<&2, Word(8n)>, inst: Wasm.Instance, left: Nat}
  Wasm.Turn.out_of_memory{}
  Wasm.Turn.out_of_stack{}
  Wasm.Turn.no_result{}
  Wasm.Turn.unsupported{}
  Wasm.Turn.trap{}
  Wasm.Turn.not_done{}

def Wasm.turn.out_halt(r: Wasm.Outcome) -> Wasm.Turn:
  match r:
    case Wasm.Outcome.result{bs}:
      Wasm.Turn.halt{bs}
    case _:
      Wasm.Turn.trap{}

def Wasm.turn.out_effect(r: Wasm.Outcome, inst: Wasm.Instance, left: Nat) -> Wasm.Turn:
  match r:
    case Wasm.Outcome.result{req}:
      Wasm.Turn.effect{req, inst, left}
    case _:
      Wasm.Turn.trap{}

def Wasm.turn.status(zero: Bool, one: Bool, two: Bool, three: Bool, +inst: Wasm.Instance, left: Nat) -> Wasm.Turn:
  match zero one two three:
    case True{} _ _ _:
      Wasm.turn.out_halt(Wasm.run.output(Wasm.run.mem(inst)))
    case False{} True{} _ _:
      Wasm.Turn.out_of_memory{}
    case False{} False{} True{} _:
      Wasm.Turn.no_result{}
    case False{} False{} False{} True{}:
      Wasm.turn.out_effect(Wasm.run.output(Wasm.run.mem(inst)), inst, left)
    case False{} False{} False{} False{}:
      Wasm.Turn.trap{}

def Wasm.turn.ran(r: Wasm.Invoked, f: Nat) -> Wasm.Turn:
  match r:
    case Wasm.Invoked.values{Con{Sx.Wasm.Value.i32{+s}, _}, inst, used}:
      Wasm.turn.status(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), U32.is_eq(s, 3), inst, Nat.sub(f, used))
    case Wasm.Invoked.trap{_}:
      Wasm.Turn.trap{}
    case Wasm.Invoked.exception{_}:
      Wasm.Turn.trap{}
    case Wasm.Invoked.out_of_stack{_}:
      Wasm.Turn.out_of_stack{}
    case Wasm.Invoked.not_done{}:
      Wasm.Turn.not_done{}
    case Wasm.Invoked.unsupported{}:
      Wasm.Turn.unsupported{}
    case _:
      Wasm.Turn.trap{}

def Wasm.turn.written(m: Maybe<&2, Mm.Wasm.Mem>, +f: Nat, inst: Wasm.Instance, a: U32, n: U32) -> Wasm.Turn:
  match m inst:
    case Some{mem} Wasm.Instance{+fx, s, cs}:
      Wasm.turn.ran(Wasm.invoke(f,
        Wasm.Instance{fx, Ex.Wasm.Store.with_mem(s, Maybe.default(&2, U32, Wasm.host.index(fx), 0), mem), cs}, Wasm.name.run(),
        [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}]), f)
    case None{} _:
      Wasm.Turn.trap{}

def Wasm.turn.written32(ok: Bool, f: Nat, inst: Wasm.Instance, m: Mm.Wasm.Mem, a: U32, n: U32) -> Wasm.Turn:
  match ok:
    case True{}:
      Wasm.turn.written(Some{m}, f, inst, a, n)
    case False{}:
      Wasm.Turn.trap{}

def Wasm.turn.input.of(m: Maybe<&2, Mm.Wasm.Mem>, f: Nat, inst: Wasm.Instance, +a: U32, +n: U32, i: List<&2, Word(8n)>) -> Wasm.Turn:
  match m:
    case Some{Mm.Wasm.Mem{False{}, +pages, max, bytes}}:
      Wasm.turn.written32(Ex.Wasm.fits(Ex.Wasm.u32(pages), a, n), f, inst,
        Mm.Wasm.Mem{False{}, pages, max, Ex.Wasm.write.bytes(i, a, bytes)}, a, n)
    case Some{Mm.Wasm.Mem{True{}, pages, max, bytes}}:
      Wasm.turn.written(Mm.Wasm.Mem.write(Mm.Wasm.Mem{True{}, pages, max, bytes}, Ex.Wasm.w64(a), i), f, inst, a, n)
    case None{}:
      Wasm.Turn.trap{}

def Wasm.turn.alloced.if(full: Bool, f: Nat, +inst: Wasm.Instance, a: U32, n: U32, i: List<&2, Word(8n)>) -> Wasm.Turn:
  match full:
    case True{}:
      Wasm.Turn.out_of_memory{}
    case False{}:
      Wasm.turn.input.of(Wasm.run.mem(inst), f, inst, a, n, i)

def Wasm.turn.alloced(r: Wasm.Invoked, f: Nat, n: U32, i: List<&2, Word(8n)>) -> Wasm.Turn:
  match r:
    case Wasm.Invoked.values{Con{Sx.Wasm.Value.i32{+a}, _}, inst, used}:
      Wasm.turn.alloced.if(U32.is_eq(a, 4294967295), Nat.sub(f, used), inst, a, n, i)
    case Wasm.Invoked.trap{_}:
      Wasm.Turn.trap{}
    case Wasm.Invoked.exception{_}:
      Wasm.Turn.trap{}
    case Wasm.Invoked.out_of_stack{_}:
      Wasm.Turn.out_of_stack{}
    case Wasm.Invoked.not_done{}:
      Wasm.Turn.not_done{}
    case Wasm.Invoked.unsupported{}:
      Wasm.Turn.unsupported{}
    case _:
      Wasm.Turn.trap{}

def Wasm.turn.sized(n: Maybe<&2, U32>, +f: Nat, inst: Wasm.Instance, i: List<&2, Word(8n)>) -> Wasm.Turn:
  match n:
    case None{}:
      Wasm.Turn.out_of_memory{}
    case Some{+k}:
      Wasm.turn.alloced(Wasm.invoke(f, inst, Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}]), f, k, i)

# run one turn (alloc + write + run) on an instantiated module
def Wasm.turn(f: Nat, inst: Wasm.Instance, +i: List<&2, Word(8n)>) -> Wasm.Turn:
  Wasm.turn.sized(Wasm.length32(i), f, inst, i)

def Wasm.session.cons(req: List<&2, Word(8n)>, o: Wasm.SessionOutcome) -> Wasm.SessionOutcome:
  match o:
    case Wasm.SessionOutcome.halt{reqs, out}:
      Wasm.SessionOutcome.halt{Con{req, reqs}, out}
    case Wasm.SessionOutcome.yield{reqs}:
      Wasm.SessionOutcome.yield{Con{req, reqs}}
    case other:
      other

def Wasm.run_session.turn(rs: List<&2, List<&2, Word(8n)>>, t: Wasm.Turn) -> Wasm.SessionOutcome:
  match rs t:
    case _ Wasm.Turn.halt{out}:
      Wasm.SessionOutcome.halt{[], out}
    case _ Wasm.Turn.out_of_memory{}:
      Wasm.SessionOutcome.out_of_memory{}
    case _ Wasm.Turn.out_of_stack{}:
      Wasm.SessionOutcome.out_of_stack{}
    case _ Wasm.Turn.no_result{}:
      Wasm.SessionOutcome.no_result{}
    case _ Wasm.Turn.unsupported{}:
      Wasm.SessionOutcome.unsupported{}
    case _ Wasm.Turn.trap{}:
      Wasm.SessionOutcome.trap{}
    case _ Wasm.Turn.not_done{}:
      Wasm.SessionOutcome.not_done{}
    case Nil{} Wasm.Turn.effect{req, _, _}:
      Wasm.SessionOutcome.yield{[req]}
    case Con{r, rs2} Wasm.Turn.effect{req, inst, left}:
      Wasm.session.cons(req, Wasm.run_session.turn(rs2, Wasm.turn(left, inst, r)))

def Wasm.run_session.instance(ok: Bool, f: Nat, inst: Wasm.Instance, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>) -> Wasm.SessionOutcome:
  match ok:
    case True{}:
      Wasm.run_session.turn(rs, Wasm.turn(f, inst, i))
    case False{}:
      Wasm.SessionOutcome.unsupported{}

def Wasm.run_session.made(f: Nat, made: Wasm.Made, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>) -> Wasm.SessionOutcome:
  match made:
    case Wasm.Made.instance{+inst, used}:
      Wasm.run_session.instance(Wasm.run.is_host(inst), Nat.sub(f, used), inst, i, rs)
    case Wasm.Made.unsupported{}:
      Wasm.SessionOutcome.unsupported{}
    case Wasm.Made.refused{}:
      Wasm.SessionOutcome.refused{}
    case Wasm.Made.out_of_memory{}:
      Wasm.SessionOutcome.out_of_memory{}
    case Wasm.Made.trap{}:
      Wasm.SessionOutcome.trap{}
    case Wasm.Made.exception{}:
      Wasm.SessionOutcome.trap{}
    case Wasm.Made.out_of_stack{}:
      Wasm.SessionOutcome.out_of_stack{}
    case Wasm.Made.not_done{}:
      Wasm.SessionOutcome.not_done{}

# a multi-turn session run of module w on initial input i and subsequent host
# responses rs, in at most f total steps across all turns, on engine e
def Wasm.run_session(+f: Nat, w: List<&2, Word(8n)>, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>, e: Wasm.Engine) -> Wasm.SessionOutcome:
  Wasm.run_session.made(f, Wasm.instantiate(f, w, e), i, rs)
