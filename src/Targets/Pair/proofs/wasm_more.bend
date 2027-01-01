# More fuel for the ordinary program
# ==================================
#
# FACT more: a session of the WASM model that ended with the fuel f ends the same with each fuel g from f on. Each layer of the model gives its fuel to a
# call, and takes the steps of the call from it: so the two runs differ only in the fuel that is left, and the second has at least that of the first.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/Model/shared/shared/syntax.bend as Sx
import ../../Wasm/Model/shared/exec.bend as Ex
import ../../Wasm/Model/shared/shared/memory.bend as Mm
import ../../Wasm/Model/shared/decode.bend as Dc
import ../../Wasm/Model/shared/valid.bend as Vd
import ../../Wasm/shared/proofs/run.bend as R
import ../../Wasm/shared/proofs/model.bend as M
import ../Model/raw_loop.bend as Rl
import ./right_facts.bend as Rf
import ./right_loop.bend as L

def Le(-f: Nat, -g: Nat) -> Data:
  {Nat.is_le(f, g) == True{} : Bool}

def left(f: Nat, u: Nat, g: Nat, h: Le(f, g)) -> Le(Nat.sub(f, u), Nat.sub(g, u)):
  match f u g:
    case 0n _ 0n: {==}
    case 0n 0n 1n+_: h
    case 0n 1n++v 1n++q: K.le.of_zero(Nat.sub(q, v))
    case 1n+_ 0n 0n: h
    case 1n+_ 0n 1n+_: h
    case 1n++p 1n++v 0n: K.ff(Le(Nat.sub(p, v), 0n), h)
    case 1n+p 1n+v 1n+q: left(p, v, q, h)

# Calls
# -----

def Call.is_end(c: W.Wasm.Call) -> Bool:
  match c:
    case W.Wasm.Call.done{_, _, _, _}: True{}
    case W.Wasm.Call.trap{_, _}: True{}
    case W.Wasm.Call.exception{_, _}: True{}
    case W.Wasm.Call.out_of_stack{_, _}: True{}
    case W.Wasm.Call.not_done{}: False{}

# b is a, when a ended
def Call.More(-a: W.Wasm.Call, -b: W.Wasm.Call) -> Type:
  {Call.is_end(a) == True{} : Bool} -> {b == a : W.Wasm.Call}

def run.more(f: Nat, g: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, h: Le(f, g), e: {Call.is_end(M.resume(f, n, fx, c)) == True{} : Bool}) ->
  {M.resume(g, n, fx, c) == M.resume(f, n, fx, c) : W.Wasm.Call}:
  match f g c:
    case 0n 0n R.Cfg.on{_, _, _}: {==}
    case 0n 1n++q R.Cfg.on{+fs, +s, +cs}: K.ff({M.resume(1n+q, n, fx, R.Cfg.on{fs, s, cs}) == M.resume(0n, n, fx, R.Cfg.on{fs, s, cs}) : W.Wasm.Call}, e)
    case 1n++p 0n R.Cfg.on{+fs, +s, +cs}: K.ff({M.resume(0n, n, fx, R.Cfg.on{fs, s, cs}) == M.resume(1n+p, n, fx, R.Cfg.on{fs, s, cs}) : W.Wasm.Call}, h)
    case 1n++p 1n++q R.Cfg.on{+fs, +s, +cs}:
      +a = {M.go.step(fx, R.Cfg.on{fs, s, cs}, {==}, p, n) : {M.resume(1n+p, n, fx, R.Cfg.on{fs, s, cs}) == M.resume(p, 1n+n, fx, M.Real.step(fx, R.Cfg.on{fs, s, cs})) : W.Wasm.Call}}
      +b = {M.go.step(fx, R.Cfg.on{fs, s, cs}, {==}, q, n) : {M.resume(1n+q, n, fx, R.Cfg.on{fs, s, cs}) == M.resume(q, 1n+n, fx, M.Real.step(fx, R.Cfg.on{fs, s, cs})) : W.Wasm.Call}}
      %Equal.sym(W.Wasm.Call, M.resume(1n+q, n, fx, R.Cfg.on{fs, s, cs}), M.resume(q, 1n+n, fx, M.Real.step(fx, R.Cfg.on{fs, s, cs})), b) : {_ == M.resume(1n+p, n, fx, R.Cfg.on{fs, s, cs}) : W.Wasm.Call}
      %Equal.sym(W.Wasm.Call, M.resume(1n+p, n, fx, R.Cfg.on{fs, s, cs}), M.resume(p, 1n+n, fx, M.Real.step(fx, R.Cfg.on{fs, s, cs})), a) : {M.resume(q, 1n+n, fx, M.Real.step(fx, R.Cfg.on{fs, s, cs})) == _ : W.Wasm.Call}
      run.more(p, q, 1n+n, fx, M.Real.step(fx, R.Cfg.on{fs, s, cs}), h, (%a : {Call.is_end(_) == True{} : Bool}; e : {Call.is_end(M.resume(p, 1n+n, fx, M.Real.step(fx, R.Cfg.on{fs, s, cs}))) == True{} : Bool}))
    case 0n 0n R.Cfg.off{_, _, _}: {==}
    case 0n 1n+_ R.Cfg.off{_, _, _}: {==}
    case 1n+_ 0n R.Cfg.off{_, _, _}: {==}
    case 1n+_ 1n+_ R.Cfg.off{_, _, _}: {==}

def pushed.more(ok: Bool, +f: Nat, +g: Nat, +fx: Ex.Wasm.Fixed, +fs: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, h: Le(f, g)) ->
  Call.More(W.Wasm.call.pushed(ok, fs, s, cs, a => b => c => W.Wasm.call.go(f, 0n, fx, a, b, c)), W.Wasm.call.pushed(ok, fs, s, cs, a => b => c => W.Wasm.call.go(g, 0n, fx, a, b, c))):
  match ok:
    case True{}: e => run.more(f, g, 0n, fx, R.Cfg.on{fs, s, cs}, h, e)
    case False{}: e => {==}

def call.more(func: Sx.Wasm.Func, +f: Nat, +g: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, h: Le(f, g)) ->
  Call.More(W.Wasm.call(f, fx, q, func, args, s, cs), W.Wasm.call(g, fx, q, func, args, s, cs)):
  match func:
    case Sx.Wasm.Func{_, +ls, +body}:
      pushed.more(W.Wasm.grants.call(cs, 1n), f, g, fx, [Ex.Wasm.Frame{body, Nil{}, q, Nil{}, List.append(&2, Sx.Wasm.Value, args, Ex.Wasm.defaults(ls))}], s, List.drop(&2, Nat, cs, 1n), h)

# The instance
# ------------

def Made.is_end(m: W.Wasm.Made) -> Bool:
  match m:
    case W.Wasm.Made.instance{_, _}: True{}
    case W.Wasm.Made.unsupported{}: True{}
    case W.Wasm.Made.refused{}: True{}
    case W.Wasm.Made.out_of_memory{}: True{}
    case W.Wasm.Made.trap{}: True{}
    case W.Wasm.Made.exception{}: True{}
    case W.Wasm.Made.out_of_stack{}: True{}
    case W.Wasm.Made.not_done{}: False{}

def Made.More(-a: W.Wasm.Made, -b: W.Wasm.Made) -> Type:
  {Made.is_end(a) == True{} : Bool} -> {b == a : W.Wasm.Made}

def made.end(c: W.Wasm.Call, -fx: Ex.Wasm.Fixed, h: {Made.is_end(W.Wasm.made(c, fx)) == True{} : Bool}) -> {Call.is_end(c) == True{} : Bool}:
  match c:
    case W.Wasm.Call.done{_, _, _, _}: {==}
    case W.Wasm.Call.trap{_, _}: {==}
    case W.Wasm.Call.exception{_, _}: {==}
    case W.Wasm.Call.out_of_stack{_, _}: {==}
    case W.Wasm.Call.not_done{}: h

def start.more(x: Maybe<&2, Sx.Wasm.Func>, +f: Nat, +g: Nat, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, h: Le(f, g)) ->
  Made.More(W.Wasm.instantiate.start(x, f, fx, s, cs), W.Wasm.instantiate.start(x, g, fx, s, cs)):
  match x:
    case Some{+func}:
      e => Equal.cong(W.Wasm.Call, W.Wasm.Made, c => W.Wasm.made(c, fx), W.Wasm.call(g, fx, 0n, func, Nil{}, s, cs), W.Wasm.call(f, fx, 0n, func, Nil{}, s, cs),
        call.more(func, f, g, fx, 0n, Nil{}, s, cs, h)(made.end(W.Wasm.call(f, fx, 0n, func, Nil{}, s, cs), fx, e)))
    case None{}: e => {==}

def started.more(st: Maybe<&2, U32>, +f: Nat, +g: Nat, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, h: Le(f, g)) ->
  Made.More(W.Wasm.instantiate.started(st, f, fx, s, cs), W.Wasm.instantiate.started(st, g, fx, s, cs)):
  match st:
    case None{}: e => {==}
    case Some{x}: start.more(Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), x), f, g, fx, s, cs, h)

def stored.more(s: Maybe<&2, Ex.Wasm.Store>, +f: Nat, +g: Nat, +fx: Ex.Wasm.Fixed, +st: Maybe<&2, U32>, +cs: List<&2, Nat>, h: Le(f, g)) ->
  Made.More(W.Wasm.instantiate.stored(s, f, fx, st, cs), W.Wasm.instantiate.stored(s, g, fx, st, cs)):
  match s:
    case None{}: e => {==}
    case Some{+store}: started.more(st, f, g, fx, store, cs, h)

def relaxed.more(rb: Ex.Wasm.Relaxed & List<&2, Bool>, +f: Nat, +g: Nat, +m: Sx.Wasm.Module, +ms: List<&2, Mm.Wasm.Mem>, +pages: Word(64n), +grows: List<&2, Bool>, +cs: List<&2, Nat>, h: Le(f, g)) ->
  Made.More(W.Wasm.instantiate.relaxed(rb, f, m, ms, pages, grows, cs), W.Wasm.instantiate.relaxed(rb, g, m, ms, pages, grows, cs)):
  (+r, +bits) = rb
  stored.more(W.Wasm.instantiate.store(m, ms, grows, bits), f, g, Ex.Wasm.Fixed{m, Vd.Wasm.valid.canon(W.Wasm.module.types(m), W.Wasm.module.types(m), Nil{}, 0), pages, r}, W.Wasm.module.start(m), cs, h)

def sized.more(ms: Maybe<&2, List<&2, Mm.Wasm.Mem>>, +f: Nat, +g: Nat, +m: Sx.Wasm.Module, +pages: Word(64n), +grows: List<&2, Bool>, +cs: List<&2, Nat>, rb: Ex.Wasm.Relaxed & List<&2, Bool>, h: Le(f, g)) ->
  Made.More(W.Wasm.instantiate.sized(ms, f, m, pages, grows, cs, rb), W.Wasm.instantiate.sized(ms, g, m, pages, grows, cs, rb)):
  match ms:
    case None{}: e => {==}
    case Some{+mems}: relaxed.more(rb, f, g, m, mems, pages, grows, cs, h)

def accepted.more(ok: Bool, m: Sx.Wasm.Module, +f: Nat, +g: Nat, +pages: Word(64n), +grows: List<&2, Bool>, +cs: List<&2, Nat>, +bits: List<&2, Bool>, h: Le(f, g)) ->
  Made.More(W.Wasm.instantiate.accepted(ok, f, m, pages, grows, cs, bits), W.Wasm.instantiate.accepted(ok, g, m, pages, grows, cs, bits)):
  match ok m:
    case False{} _: e => {==}
    case True{} Sx.Wasm.Module{+ts, +fs, +tables, +mems, +globals, +tags, +elems, +datas, +start, +exports}:
      sized.more(W.Wasm.mems(mems, pages), f, g, Sx.Wasm.Module{ts, fs, tables, mems, globals, tags, elems, datas, start, exports}, pages, grows, cs, W.Wasm.relaxed(Ex.Wasm.bits(11n, bits)), h)

def valid.more(ok: Bool, e: W.Wasm.Engine, +f: Nat, +g: Nat, +m: Sx.Wasm.Module, h: Le(f, g)) ->
  Made.More(W.Wasm.instantiate.valid(ok, f, m, e), W.Wasm.instantiate.valid(ok, g, m, e)):
  match ok e:
    case False{} _: d => {==}
    case True{} W.Wasm.Engine{+pages, +grows, a, +cs, +bits}: accepted.more(a, m, f, g, pages, grows, cs, bits, h)

def decoded.more(m: Maybe<&2, Sx.Wasm.Module>, +f: Nat, +g: Nat, +e: W.Wasm.Engine, h: Le(f, g)) ->
  Made.More(W.Wasm.instantiate.decoded(f, m, e), W.Wasm.instantiate.decoded(g, m, e)):
  match m:
    case None{}: d => {==}
    case Some{+module}: valid.more(Vd.Wasm.valid.module(module), e, f, g, module, h)

# The invocation
# --------------

def Invoked.is_end(r: W.Wasm.Invoked) -> Bool:
  match r:
    case W.Wasm.Invoked.values{_, _, _}: True{}
    case W.Wasm.Invoked.trap{_}: True{}
    case W.Wasm.Invoked.exception{_}: True{}
    case W.Wasm.Invoked.out_of_stack{_}: True{}
    case W.Wasm.Invoked.not_done{}: False{}
    case W.Wasm.Invoked.unsupported{}: True{}

def Invoked.More(-a: W.Wasm.Invoked, -b: W.Wasm.Invoked) -> Type:
  {Invoked.is_end(a) == True{} : Bool} -> {b == a : W.Wasm.Invoked}

def invoked.end(c: W.Wasm.Call, -fx: Ex.Wasm.Fixed, h: {Invoked.is_end(W.Wasm.invoked(c, fx)) == True{} : Bool}) -> {Call.is_end(c) == True{} : Bool}:
  match c:
    case W.Wasm.Call.done{_, _, _, _}: {==}
    case W.Wasm.Call.trap{_, _}: {==}
    case W.Wasm.Call.exception{_, _}: {==}
    case W.Wasm.Call.out_of_stack{_, _}: {==}
    case W.Wasm.Call.not_done{}: h

def arity.more(ok: Bool, +f: Nat, +g: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, +func: Sx.Wasm.Func, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, h: Le(f, g)) ->
  Invoked.More(W.Wasm.invoke.arity(ok, f, fx, q, func, args, s, cs), W.Wasm.invoke.arity(ok, g, fx, q, func, args, s, cs)):
  match ok:
    case True{}:
      e => Equal.cong(W.Wasm.Call, W.Wasm.Invoked, c => W.Wasm.invoked(c, fx), W.Wasm.call(g, fx, q, func, args, s, cs), W.Wasm.call(f, fx, q, func, args, s, cs),
        call.more(func, f, g, fx, q, args, s, cs, h)(invoked.end(W.Wasm.call(f, fx, q, func, args, s, cs), fx, e)))
    case False{}: e => {==}

def typed.more(t: Maybe<&2, Sx.Wasm.Functype>, +func: Sx.Wasm.Func, +f: Nat, +g: Nat, +fx: Ex.Wasm.Fixed, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, h: Le(f, g)) ->
  Invoked.More(W.Wasm.invoke.typed(t, func, f, fx, args, s, cs), W.Wasm.invoke.typed(t, func, g, fx, args, s, cs)):
  match t:
    case None{}: e => {==}
    case Some{Sx.Wasm.Functype{ps, qs}}: arity.more(W.Wasm.are_of(fx, args, ps), f, g, fx, List.length(&2, Sx.Wasm.Valtype, qs), func, args, s, cs, h)

def func.more(x: Maybe<&2, Sx.Wasm.Func>, +f: Nat, +g: Nat, +fx: Ex.Wasm.Fixed, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, h: Le(f, g)) ->
  Invoked.More(W.Wasm.invoke.func(x, f, fx, args, s, cs), W.Wasm.invoke.func(x, g, fx, args, s, cs)):
  match x:
    case None{}: e => {==}
    case Some{Sx.Wasm.Func{+t, +ls, +body}}: typed.more(Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), t), Sx.Wasm.Func{t, ls, body}, f, g, fx, args, s, cs, h)

def found.more(x: Maybe<&2, Sx.Wasm.Externidx>, +f: Nat, +g: Nat, +fx: Ex.Wasm.Fixed, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, h: Le(f, g)) ->
  Invoked.More(W.Wasm.invoke.found(x, f, fx, args, s, cs), W.Wasm.invoke.found(x, g, fx, args, s, cs)):
  match x:
    case Some{Sx.Wasm.Externidx.func{i}}: func.more(Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), f, g, fx, args, s, cs, h)
    case Some{Sx.Wasm.Externidx.table{_}}: e => {==}
    case Some{Sx.Wasm.Externidx.memory{_}}: e => {==}
    case Some{Sx.Wasm.Externidx.global{_}}: e => {==}
    case Some{Sx.Wasm.Externidx.tag{_}}: e => {==}
    case None{}: e => {==}

def invoke.more(inst: W.Wasm.Instance, +f: Nat, +g: Nat, +name: T.Bytes(), +args: List<&2, Sx.Wasm.Value>, h: Le(f, g)) ->
  Invoked.More(W.Wasm.invoke(f, inst, name, args), W.Wasm.invoke(g, inst, name, args)):
  match inst:
    case W.Wasm.Instance{+fx, +s, +cs}: found.more(W.Wasm.export(W.Wasm.fixed.exports(fx), name), f, g, fx, args, s, cs, h)

# The turn
# --------

# b is a, when a ended. After a request, b has at least the fuel of a
def Turn.More(a: W.Wasm.Turn, -b: W.Wasm.Turn) -> Data:
  match a:
    case W.Wasm.Turn.halt{out}: {b == W.Wasm.Turn.halt{out} : W.Wasm.Turn}
    case W.Wasm.Turn.effect{req, inst, +l}: Sigma<&2, &2, Nat, k => K.P2({b == W.Wasm.Turn.effect{req, inst, k} : W.Wasm.Turn}, Le(l, k))>
    case W.Wasm.Turn.out_of_memory{}: {b == W.Wasm.Turn.out_of_memory{} : W.Wasm.Turn}
    case W.Wasm.Turn.out_of_stack{}: {b == W.Wasm.Turn.out_of_stack{} : W.Wasm.Turn}
    case W.Wasm.Turn.no_result{}: {b == W.Wasm.Turn.no_result{} : W.Wasm.Turn}
    case W.Wasm.Turn.unsupported{}: {b == W.Wasm.Turn.unsupported{} : W.Wasm.Turn}
    case W.Wasm.Turn.trap{}: {b == W.Wasm.Turn.trap{} : W.Wasm.Turn}
    case W.Wasm.Turn.not_done{}: Unit

def halt.more(r: W.Wasm.Outcome) -> Turn.More(W.Wasm.turn.out_halt(r), W.Wasm.turn.out_halt(r)):
  match r:
    case W.Wasm.Outcome.result{_}: {==}
    case W.Wasm.Outcome.out_of_memory{}: {==}
    case W.Wasm.Outcome.out_of_stack{}: {==}
    case W.Wasm.Outcome.refused{}: {==}
    case W.Wasm.Outcome.no_result{}: {==}
    case W.Wasm.Outcome.unsupported{}: {==}
    case W.Wasm.Outcome.trap{}: {==}
    case W.Wasm.Outcome.not_done{}: {==}

def effect.more(r: W.Wasm.Outcome, +inst: W.Wasm.Instance, +a: Nat, +b: Nat, h: Le(a, b)) -> Turn.More(W.Wasm.turn.out_effect(r, inst, a), W.Wasm.turn.out_effect(r, inst, b)):
  match r:
    case W.Wasm.Outcome.result{_}: (b, ({==}, h))
    case W.Wasm.Outcome.out_of_memory{}: {==}
    case W.Wasm.Outcome.out_of_stack{}: {==}
    case W.Wasm.Outcome.refused{}: {==}
    case W.Wasm.Outcome.no_result{}: {==}
    case W.Wasm.Outcome.unsupported{}: {==}
    case W.Wasm.Outcome.trap{}: {==}
    case W.Wasm.Outcome.not_done{}: {==}

def status.more(zero: Bool, one: Bool, two: Bool, three: Bool, +inst: W.Wasm.Instance, +a: Nat, +b: Nat, h: Le(a, b)) ->
  Turn.More(W.Wasm.turn.status(zero, one, two, three, inst, a), W.Wasm.turn.status(zero, one, two, three, inst, b)):
  match zero one two three:
    case True{} _ _ _: halt.more(W.Wasm.run.output(W.Wasm.run.mem(inst)))
    case False{} True{} _ _: {==}
    case False{} False{} True{} _: {==}
    case False{} False{} False{} True{}: effect.more(W.Wasm.run.output(W.Wasm.run.mem(inst)), inst, a, b, h)
    case False{} False{} False{} False{}: {==}

def ran.same(r: W.Wasm.Invoked, +f: Nat, +g: Nat, h: Le(f, g)) -> Turn.More(W.Wasm.turn.ran(r, f), W.Wasm.turn.ran(r, g)):
  match r:
    case W.Wasm.Invoked.values{Con{Sx.Wasm.Value.i32{+s}, _}, +inst, +used}:
      status.more(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), U32.is_eq(s, 3), inst, Nat.sub(f, used), Nat.sub(g, used), left(f, used, g, h))
    case W.Wasm.Invoked.values{Nil{}, _, _}: {==}
    case W.Wasm.Invoked.values{Con{Sx.Wasm.Value.i64{_}, _}, _, _}: {==}
    case W.Wasm.Invoked.values{Con{Sx.Wasm.Value.f32{_}, _}, _, _}: {==}
    case W.Wasm.Invoked.values{Con{Sx.Wasm.Value.f64{_}, _}, _, _}: {==}
    case W.Wasm.Invoked.values{Con{Sx.Wasm.Value.v128{_}, _}, _, _}: {==}
    case W.Wasm.Invoked.values{Con{Sx.Wasm.Value.null{_}, _}, _, _}: {==}
    case W.Wasm.Invoked.values{Con{Sx.Wasm.Value.func{_}, _}, _, _}: {==}
    case W.Wasm.Invoked.values{Con{Sx.Wasm.Value.exn{_}, _}, _, _}: {==}
    case W.Wasm.Invoked.values{Con{Sx.Wasm.Value.extern{_}, _}, _, _}: {==}
    case W.Wasm.Invoked.trap{_}: {==}
    case W.Wasm.Invoked.exception{_}: {==}
    case W.Wasm.Invoked.out_of_stack{_}: {==}
    case W.Wasm.Invoked.not_done{}: Unit{}
    case W.Wasm.Invoked.unsupported{}: {==}

def ran.more(a: W.Wasm.Invoked, +b: W.Wasm.Invoked, +f: Nat, +g: Nat, h: Le(f, g), k: Invoked.More(a, b)) -> Turn.More(W.Wasm.turn.ran(a, f), W.Wasm.turn.ran(b, g)):
  match a:
    case W.Wasm.Invoked.values{+x, +y, +z}: %Equal.sym(W.Wasm.Invoked, b, W.Wasm.Invoked.values{x, y, z}, k({==})) : Turn.More(W.Wasm.turn.ran(W.Wasm.Invoked.values{x, y, z}, f), W.Wasm.turn.ran(_, g)); ran.same(W.Wasm.Invoked.values{x, y, z}, f, g, h)
    case W.Wasm.Invoked.trap{+x}: %Equal.sym(W.Wasm.Invoked, b, W.Wasm.Invoked.trap{x}, k({==})) : Turn.More(W.Wasm.turn.ran(W.Wasm.Invoked.trap{x}, f), W.Wasm.turn.ran(_, g)); ran.same(W.Wasm.Invoked.trap{x}, f, g, h)
    case W.Wasm.Invoked.exception{+x}: %Equal.sym(W.Wasm.Invoked, b, W.Wasm.Invoked.exception{x}, k({==})) : Turn.More(W.Wasm.turn.ran(W.Wasm.Invoked.exception{x}, f), W.Wasm.turn.ran(_, g)); ran.same(W.Wasm.Invoked.exception{x}, f, g, h)
    case W.Wasm.Invoked.out_of_stack{+x}: %Equal.sym(W.Wasm.Invoked, b, W.Wasm.Invoked.out_of_stack{x}, k({==})) : Turn.More(W.Wasm.turn.ran(W.Wasm.Invoked.out_of_stack{x}, f), W.Wasm.turn.ran(_, g)); ran.same(W.Wasm.Invoked.out_of_stack{x}, f, g, h)
    case W.Wasm.Invoked.unsupported{}: %Equal.sym(W.Wasm.Invoked, b, W.Wasm.Invoked.unsupported{}, k({==})) : Turn.More(W.Wasm.turn.ran(W.Wasm.Invoked.unsupported{}, f), W.Wasm.turn.ran(_, g)); ran.same(W.Wasm.Invoked.unsupported{}, f, g, h)
    case W.Wasm.Invoked.not_done{}: Unit{}

def written.more(m: Maybe<&2, Mm.Wasm.Mem>, inst: W.Wasm.Instance, +f: Nat, +g: Nat, +a: U32, +n: U32, +h: Le(f, g)) ->
  Turn.More(W.Wasm.turn.written(m, f, inst, a, n), W.Wasm.turn.written(m, g, inst, a, n)):
  match m inst:
    case Some{+mem} W.Wasm.Instance{+fx, +s, +cs}:
      +j = {W.Wasm.Instance{fx, Ex.Wasm.Store.with_mem(s, Maybe.default(&2, U32, W.Wasm.host.index(fx), 0), mem), cs} : W.Wasm.Instance}
      ran.more(W.Wasm.invoke(f, j, W.Wasm.name.run(), [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}]), W.Wasm.invoke(g, j, W.Wasm.name.run(), [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}]), f, g, h,
        invoke.more(j, f, g, W.Wasm.name.run(), [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], h))
    case None{} _: {==}

def written32.more(ok: Bool, +f: Nat, +g: Nat, +inst: W.Wasm.Instance, +m: Mm.Wasm.Mem, +a: U32, +n: U32, +h: Le(f, g)) ->
  Turn.More(W.Wasm.turn.written32(ok, f, inst, m, a, n), W.Wasm.turn.written32(ok, g, inst, m, a, n)):
  match ok:
    case True{}: written.more(Some{m}, inst, f, g, a, n, h)
    case False{}: {==}

def input.more(m: Maybe<&2, Mm.Wasm.Mem>, +f: Nat, +g: Nat, +inst: W.Wasm.Instance, +a: U32, +n: U32, +i: T.Bytes(), +h: Le(f, g)) ->
  Turn.More(W.Wasm.turn.input.of(m, f, inst, a, n, i), W.Wasm.turn.input.of(m, g, inst, a, n, i)):
  match m:
    case Some{Mm.Wasm.Mem{False{}, +pages, +max, +bytes}}:
      written32.more(Ex.Wasm.fits(Ex.Wasm.u32(pages), a, n), f, g, inst, Mm.Wasm.Mem{False{}, pages, max, Ex.Wasm.write.bytes(i, a, bytes)}, a, n, h)
    case Some{Mm.Wasm.Mem{True{}, +pages, +max, +bytes}}:
      written.more(Mm.Wasm.Mem.write(Mm.Wasm.Mem{True{}, pages, max, bytes}, Ex.Wasm.w64(a), i), inst, f, g, a, n, h)
    case None{}: {==}

def full.more(full: Bool, +f: Nat, +g: Nat, +inst: W.Wasm.Instance, +a: U32, +n: U32, +i: T.Bytes(), +h: Le(f, g)) ->
  Turn.More(W.Wasm.turn.alloced.if(full, f, inst, a, n, i), W.Wasm.turn.alloced.if(full, g, inst, a, n, i)):
  match full:
    case True{}: {==}
    case False{}: input.more(W.Wasm.run.mem(inst), f, g, inst, a, n, i, h)

def alloced.same(r: W.Wasm.Invoked, +f: Nat, +g: Nat, +n: U32, +i: T.Bytes(), h: Le(f, g)) -> Turn.More(W.Wasm.turn.alloced(r, f, n, i), W.Wasm.turn.alloced(r, g, n, i)):
  match r:
    case W.Wasm.Invoked.values{Con{Sx.Wasm.Value.i32{+a}, _}, +inst, +used}:
      full.more(U32.is_eq(a, 4294967295), Nat.sub(f, used), Nat.sub(g, used), inst, a, n, i, left(f, used, g, h))
    case W.Wasm.Invoked.values{Nil{}, _, _}: {==}
    case W.Wasm.Invoked.values{Con{Sx.Wasm.Value.i64{_}, _}, _, _}: {==}
    case W.Wasm.Invoked.values{Con{Sx.Wasm.Value.f32{_}, _}, _, _}: {==}
    case W.Wasm.Invoked.values{Con{Sx.Wasm.Value.f64{_}, _}, _, _}: {==}
    case W.Wasm.Invoked.values{Con{Sx.Wasm.Value.v128{_}, _}, _, _}: {==}
    case W.Wasm.Invoked.values{Con{Sx.Wasm.Value.null{_}, _}, _, _}: {==}
    case W.Wasm.Invoked.values{Con{Sx.Wasm.Value.func{_}, _}, _, _}: {==}
    case W.Wasm.Invoked.values{Con{Sx.Wasm.Value.exn{_}, _}, _, _}: {==}
    case W.Wasm.Invoked.values{Con{Sx.Wasm.Value.extern{_}, _}, _, _}: {==}
    case W.Wasm.Invoked.trap{_}: {==}
    case W.Wasm.Invoked.exception{_}: {==}
    case W.Wasm.Invoked.out_of_stack{_}: {==}
    case W.Wasm.Invoked.not_done{}: Unit{}
    case W.Wasm.Invoked.unsupported{}: {==}

def alloced.more(a: W.Wasm.Invoked, +b: W.Wasm.Invoked, +f: Nat, +g: Nat, +n: U32, +i: T.Bytes(), h: Le(f, g), k: Invoked.More(a, b)) -> Turn.More(W.Wasm.turn.alloced(a, f, n, i), W.Wasm.turn.alloced(b, g, n, i)):
  match a:
    case W.Wasm.Invoked.values{+x, +y, +z}: %Equal.sym(W.Wasm.Invoked, b, W.Wasm.Invoked.values{x, y, z}, k({==})) : Turn.More(W.Wasm.turn.alloced(W.Wasm.Invoked.values{x, y, z}, f, n, i), W.Wasm.turn.alloced(_, g, n, i)); alloced.same(W.Wasm.Invoked.values{x, y, z}, f, g, n, i, h)
    case W.Wasm.Invoked.trap{+x}: %Equal.sym(W.Wasm.Invoked, b, W.Wasm.Invoked.trap{x}, k({==})) : Turn.More(W.Wasm.turn.alloced(W.Wasm.Invoked.trap{x}, f, n, i), W.Wasm.turn.alloced(_, g, n, i)); alloced.same(W.Wasm.Invoked.trap{x}, f, g, n, i, h)
    case W.Wasm.Invoked.exception{+x}: %Equal.sym(W.Wasm.Invoked, b, W.Wasm.Invoked.exception{x}, k({==})) : Turn.More(W.Wasm.turn.alloced(W.Wasm.Invoked.exception{x}, f, n, i), W.Wasm.turn.alloced(_, g, n, i)); alloced.same(W.Wasm.Invoked.exception{x}, f, g, n, i, h)
    case W.Wasm.Invoked.out_of_stack{+x}: %Equal.sym(W.Wasm.Invoked, b, W.Wasm.Invoked.out_of_stack{x}, k({==})) : Turn.More(W.Wasm.turn.alloced(W.Wasm.Invoked.out_of_stack{x}, f, n, i), W.Wasm.turn.alloced(_, g, n, i)); alloced.same(W.Wasm.Invoked.out_of_stack{x}, f, g, n, i, h)
    case W.Wasm.Invoked.unsupported{}: %Equal.sym(W.Wasm.Invoked, b, W.Wasm.Invoked.unsupported{}, k({==})) : Turn.More(W.Wasm.turn.alloced(W.Wasm.Invoked.unsupported{}, f, n, i), W.Wasm.turn.alloced(_, g, n, i)); alloced.same(W.Wasm.Invoked.unsupported{}, f, g, n, i, h)
    case W.Wasm.Invoked.not_done{}: Unit{}

def turn.sized.more(n: Maybe<&2, U32>, +f: Nat, +g: Nat, +inst: W.Wasm.Instance, +i: T.Bytes(), +h: Le(f, g)) -> Turn.More(W.Wasm.turn.sized(n, f, inst, i), W.Wasm.turn.sized(n, g, inst, i)):
  match n:
    case None{}: {==}
    case Some{+k}:
      alloced.more(W.Wasm.invoke(f, inst, W.Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}]), W.Wasm.invoke(g, inst, W.Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}]), f, g, k, i, h,
        invoke.more(inst, f, g, W.Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}], h))

def turn.more(+f: Nat, +g: Nat, +inst: W.Wasm.Instance, +i: T.Bytes(), h: Le(f, g)) -> Turn.More(W.Wasm.turn(f, inst, i), W.Wasm.turn(g, inst, i)):
  turn.sized.more(W.Wasm.length32(i), f, g, inst, i, h)

# The session
# -----------

def cons.done(o: Oc.Outcome, -req: T.Bytes(), h: Rf.Yes(Rl.is_done(W.Wasm.session.cons(req, o)))) -> Rf.Yes(Rl.is_done(o)):
  match o:
    case Oc.Outcome.halt{_, _}: {==}
    case Oc.Outcome.yield{_}: {==}
    case Oc.Outcome.out_of_memory{}: {==}
    case Oc.Outcome.out_of_stack{}: {==}
    case Oc.Outcome.refused{}: {==}
    case Oc.Outcome.no_result{}: {==}
    case Oc.Outcome.unsupported{}: {==}
    case Oc.Outcome.trap{}: {==}
    case Oc.Outcome.not_done{}: h

def turns.more(rs: Rf.Bs(), a: W.Wasm.Turn, +b: W.Wasm.Turn, k: Turn.More(a, b), h: Rf.Yes(Rl.is_done(W.Wasm.run_session.turn(rs, a)))) ->
  {W.Wasm.run_session.turn(rs, b) == W.Wasm.run_session.turn(rs, a) : Oc.Outcome}:
  match rs a:
    case Nil{} W.Wasm.Turn.halt{+out}: %Equal.sym(W.Wasm.Turn, b, W.Wasm.Turn.halt{out}, k) : {W.Wasm.run_session.turn(Nil{}, _) == W.Wasm.run_session.turn(Nil{}, W.Wasm.Turn.halt{out}) : Oc.Outcome}; {==}
    case Nil{} W.Wasm.Turn.out_of_memory{}: %Equal.sym(W.Wasm.Turn, b, W.Wasm.Turn.out_of_memory{}, k) : {W.Wasm.run_session.turn(Nil{}, _) == W.Wasm.run_session.turn(Nil{}, W.Wasm.Turn.out_of_memory{}) : Oc.Outcome}; {==}
    case Nil{} W.Wasm.Turn.out_of_stack{}: %Equal.sym(W.Wasm.Turn, b, W.Wasm.Turn.out_of_stack{}, k) : {W.Wasm.run_session.turn(Nil{}, _) == W.Wasm.run_session.turn(Nil{}, W.Wasm.Turn.out_of_stack{}) : Oc.Outcome}; {==}
    case Nil{} W.Wasm.Turn.no_result{}: %Equal.sym(W.Wasm.Turn, b, W.Wasm.Turn.no_result{}, k) : {W.Wasm.run_session.turn(Nil{}, _) == W.Wasm.run_session.turn(Nil{}, W.Wasm.Turn.no_result{}) : Oc.Outcome}; {==}
    case Nil{} W.Wasm.Turn.unsupported{}: %Equal.sym(W.Wasm.Turn, b, W.Wasm.Turn.unsupported{}, k) : {W.Wasm.run_session.turn(Nil{}, _) == W.Wasm.run_session.turn(Nil{}, W.Wasm.Turn.unsupported{}) : Oc.Outcome}; {==}
    case Nil{} W.Wasm.Turn.trap{}: %Equal.sym(W.Wasm.Turn, b, W.Wasm.Turn.trap{}, k) : {W.Wasm.run_session.turn(Nil{}, _) == W.Wasm.run_session.turn(Nil{}, W.Wasm.Turn.trap{}) : Oc.Outcome}; {==}
    case Nil{} W.Wasm.Turn.not_done{}: K.ff({W.Wasm.run_session.turn(Nil{}, b) == W.Wasm.run_session.turn(Nil{}, W.Wasm.Turn.not_done{}) : Oc.Outcome}, h)
    case Nil{} W.Wasm.Turn.effect{+req, +inst, +l}:
      (+l2, both) = k
      (e, le) = both
      %Equal.sym(W.Wasm.Turn, b, W.Wasm.Turn.effect{req, inst, l2}, e) : {W.Wasm.run_session.turn(Nil{}, _) == W.Wasm.run_session.turn(Nil{}, W.Wasm.Turn.effect{req, inst, l}) : Oc.Outcome}
      {==}
    case Con{+r, +rs2} W.Wasm.Turn.halt{+out}: %Equal.sym(W.Wasm.Turn, b, W.Wasm.Turn.halt{out}, k) : {W.Wasm.run_session.turn(Con{r, rs2}, _) == W.Wasm.run_session.turn(Con{r, rs2}, W.Wasm.Turn.halt{out}) : Oc.Outcome}; {==}
    case Con{+r, +rs2} W.Wasm.Turn.out_of_memory{}: %Equal.sym(W.Wasm.Turn, b, W.Wasm.Turn.out_of_memory{}, k) : {W.Wasm.run_session.turn(Con{r, rs2}, _) == W.Wasm.run_session.turn(Con{r, rs2}, W.Wasm.Turn.out_of_memory{}) : Oc.Outcome}; {==}
    case Con{+r, +rs2} W.Wasm.Turn.out_of_stack{}: %Equal.sym(W.Wasm.Turn, b, W.Wasm.Turn.out_of_stack{}, k) : {W.Wasm.run_session.turn(Con{r, rs2}, _) == W.Wasm.run_session.turn(Con{r, rs2}, W.Wasm.Turn.out_of_stack{}) : Oc.Outcome}; {==}
    case Con{+r, +rs2} W.Wasm.Turn.no_result{}: %Equal.sym(W.Wasm.Turn, b, W.Wasm.Turn.no_result{}, k) : {W.Wasm.run_session.turn(Con{r, rs2}, _) == W.Wasm.run_session.turn(Con{r, rs2}, W.Wasm.Turn.no_result{}) : Oc.Outcome}; {==}
    case Con{+r, +rs2} W.Wasm.Turn.unsupported{}: %Equal.sym(W.Wasm.Turn, b, W.Wasm.Turn.unsupported{}, k) : {W.Wasm.run_session.turn(Con{r, rs2}, _) == W.Wasm.run_session.turn(Con{r, rs2}, W.Wasm.Turn.unsupported{}) : Oc.Outcome}; {==}
    case Con{+r, +rs2} W.Wasm.Turn.trap{}: %Equal.sym(W.Wasm.Turn, b, W.Wasm.Turn.trap{}, k) : {W.Wasm.run_session.turn(Con{r, rs2}, _) == W.Wasm.run_session.turn(Con{r, rs2}, W.Wasm.Turn.trap{}) : Oc.Outcome}; {==}
    case Con{+r, +rs2} W.Wasm.Turn.not_done{}: K.ff({W.Wasm.run_session.turn(Con{r, rs2}, b) == W.Wasm.run_session.turn(Con{r, rs2}, W.Wasm.Turn.not_done{}) : Oc.Outcome}, h)
    case Con{+r, +rs2} W.Wasm.Turn.effect{+req, +inst, +l}:
      (+l2, both) = k
      (e, le) = both
      %Equal.sym(W.Wasm.Turn, b, W.Wasm.Turn.effect{req, inst, l2}, e) : {W.Wasm.run_session.turn(Con{r, rs2}, _) == W.Wasm.run_session.turn(Con{r, rs2}, W.Wasm.Turn.effect{req, inst, l}) : Oc.Outcome}
      Equal.cong(Oc.Outcome, Oc.Outcome, o => W.Wasm.session.cons(req, o), W.Wasm.run_session.turn(rs2, W.Wasm.turn(l2, inst, r)), W.Wasm.run_session.turn(rs2, W.Wasm.turn(l, inst, r)),
        turns.more(rs2, W.Wasm.turn(l, inst, r), W.Wasm.turn(l2, inst, r), turn.more(l, l2, inst, r, le), cons.done(W.Wasm.run_session.turn(rs2, W.Wasm.turn(l, inst, r)), req, h)))

def instance.more(ok: Bool, +f: Nat, +g: Nat, +inst: W.Wasm.Instance, +i: T.Bytes(), +rs: Rf.Bs(), h: Le(f, g), d: Rf.Yes(Rl.is_done(W.Wasm.run_session.instance(ok, f, inst, i, rs)))) ->
  {W.Wasm.run_session.instance(ok, g, inst, i, rs) == W.Wasm.run_session.instance(ok, f, inst, i, rs) : Oc.Outcome}:
  match ok:
    case True{}: turns.more(rs, W.Wasm.turn(f, inst, i), W.Wasm.turn(g, inst, i), turn.more(f, g, inst, i, h), d)
    case False{}: {==}

def made.more(a: W.Wasm.Made, +b: W.Wasm.Made, +f: Nat, +g: Nat, +i: T.Bytes(), +rs: Rf.Bs(), h: Le(f, g), k: Made.More(a, b), d: Rf.Yes(Rl.is_done(W.Wasm.run_session.made(f, a, i, rs)))) ->
  {W.Wasm.run_session.made(g, b, i, rs) == W.Wasm.run_session.made(f, a, i, rs) : Oc.Outcome}:
  match a:
    case W.Wasm.Made.instance{+inst, +used}:
      %Equal.sym(W.Wasm.Made, b, W.Wasm.Made.instance{inst, used}, k({==})) : {W.Wasm.run_session.made(g, _, i, rs) == W.Wasm.run_session.made(f, W.Wasm.Made.instance{inst, used}, i, rs) : Oc.Outcome}
      instance.more(W.Wasm.run.is_host(inst), Nat.sub(f, used), Nat.sub(g, used), inst, i, rs, left(f, used, g, h), d)
    case W.Wasm.Made.unsupported{}: %Equal.sym(W.Wasm.Made, b, W.Wasm.Made.unsupported{}, k({==})) : {W.Wasm.run_session.made(g, _, i, rs) == W.Wasm.run_session.made(f, W.Wasm.Made.unsupported{}, i, rs) : Oc.Outcome}; {==}
    case W.Wasm.Made.refused{}: %Equal.sym(W.Wasm.Made, b, W.Wasm.Made.refused{}, k({==})) : {W.Wasm.run_session.made(g, _, i, rs) == W.Wasm.run_session.made(f, W.Wasm.Made.refused{}, i, rs) : Oc.Outcome}; {==}
    case W.Wasm.Made.out_of_memory{}: %Equal.sym(W.Wasm.Made, b, W.Wasm.Made.out_of_memory{}, k({==})) : {W.Wasm.run_session.made(g, _, i, rs) == W.Wasm.run_session.made(f, W.Wasm.Made.out_of_memory{}, i, rs) : Oc.Outcome}; {==}
    case W.Wasm.Made.trap{}: %Equal.sym(W.Wasm.Made, b, W.Wasm.Made.trap{}, k({==})) : {W.Wasm.run_session.made(g, _, i, rs) == W.Wasm.run_session.made(f, W.Wasm.Made.trap{}, i, rs) : Oc.Outcome}; {==}
    case W.Wasm.Made.exception{}: %Equal.sym(W.Wasm.Made, b, W.Wasm.Made.exception{}, k({==})) : {W.Wasm.run_session.made(g, _, i, rs) == W.Wasm.run_session.made(f, W.Wasm.Made.exception{}, i, rs) : Oc.Outcome}; {==}
    case W.Wasm.Made.out_of_stack{}: %Equal.sym(W.Wasm.Made, b, W.Wasm.Made.out_of_stack{}, k({==})) : {W.Wasm.run_session.made(g, _, i, rs) == W.Wasm.run_session.made(f, W.Wasm.Made.out_of_stack{}, i, rs) : Oc.Outcome}; {==}
    case W.Wasm.Made.not_done{}: K.ff({W.Wasm.run_session.made(g, b, i, rs) == W.Wasm.run_session.made(f, W.Wasm.Made.not_done{}, i, rs) : Oc.Outcome}, d)

def more(+w: T.Bytes()) -> L.Wasm.more(w):
  +f => +g => +i => +rs => +e => +h => d => made.more(W.Wasm.instantiate(f, w, e), W.Wasm.instantiate(g, w, e), f, g, i, rs, h, decoded.more(Dc.Wasm.decode.module(w), f, g, e, h), d)
