# What the guard of a WASM machine does to a run
# ==============================================
#
# LEMMA forbidden: a step whose access is not allowed does not run. The call ends at once, with 0 steps, and Wasm.function gives None.
# LEMMA function.same: a call that the guard lets end is the ordinary call of the machine, with the same results, store and steps.
# LEMMA free: with no range and no view, and no mapped input, every access is allowed.
# LEMMA function.free: so the watched call is then the ordinary one, and never None.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../Pair/Model/host.bend as H
import ../shared/shared/syntax.bend as Sx
import ../shared/exec.bend as Ex
import ../impl.bend as W
import ../host.bend as Wh
import ./calls.bend as Ca

# A forbidden step
# ----------------

def forbidden(+win: Wh.Wasm.Window, +f: Ex.Wasm.Frame, +s: Ex.Wasm.Store, +callers: Ca.Fs(), +t: Ex.Wasm.Step, -next: Ex.Wasm.Step -> W.Wasm.Call, h: {Wh.Wasm.access(win, f) == False{} : Bool}) ->
  {Wh.Wasm.monitor(win, f, s, callers, t, next) == W.Wasm.Call.done{Nil{}, s, Nil{}, 0n} : W.Wasm.Call}:
  %Equal.sym(Bool, Wh.Wasm.access(win, f), False{}, h) : {Wh.Wasm.guarded(_, s, t, next) == W.Wasm.Call.done{Nil{}, s, Nil{}, 0n} : W.Wasm.Call}
  {==}

def allowed(+win: Wh.Wasm.Window, +f: Ex.Wasm.Frame, +s: Ex.Wasm.Store, +callers: Ca.Fs(), +t: Ex.Wasm.Step, -next: Ex.Wasm.Step -> W.Wasm.Call, h: {Wh.Wasm.access(win, f) == True{} : Bool}) -> {Wh.Wasm.monitor(win, f, s, callers, t, next) == next(t) : W.Wasm.Call}:
  %Equal.sym(Bool, Wh.Wasm.access(win, f), True{}, h) : {Wh.Wasm.guarded(_, s, t, next) == next(t) : W.Wasm.Call}
  {==}

# Watched and ordinary
# --------------------

# the watched call c is the ordinary call d, unless it ended with 0 steps, which only a forbidden step does
def Agrees(c: W.Wasm.Call, +d: W.Wasm.Call) -> Data:
  match c:
    case W.Wasm.Call.done{_, _, _, 0n}:
      Unit
    case other:
      {other == d : W.Wasm.Call}

def AgreesAll(-u: Ca.Continue(), -v: Ca.Continue()) -> Type:
  @+fs: Ca.Fs() -> @+s: Ex.Wasm.Store -> @+cs: Ca.Cs() -> Agrees(u(fs, s, cs), v(fs, s, cs))

def pushed(ok: Bool, +fs: Ca.Fs(), +s: Ex.Wasm.Store, +cs: Ca.Cs(), -u: Ca.Continue(), -v: Ca.Continue(), k: AgreesAll(u, v)) -> Agrees(W.Wasm.call.pushed(ok, fs, s, cs, u), W.Wasm.call.pushed(ok, fs, s, cs, v)):
  match ok:
    case True{}:
      k(fs)(s)(cs)
    case False{}:
      {==}

def stepped(t: Ex.Wasm.Step, callers: Ca.Fs(), +cs: Ca.Cs(), +n: Nat, -u: Ca.Continue(), -v: Ca.Continue(), k: AgreesAll(u, v)) -> Agrees(W.Wasm.call.stepped(t, callers, cs, 1n+n, u), W.Wasm.call.stepped(t, callers, cs, 1n+n, v)):
  match t callers:
    case Ex.Wasm.Step.next{+f, +s} +fs:
      k(Con{f, fs})(s)(cs)
    case Ex.Wasm.Step.call{+callee, +caller, +s} +fs:
      pushed(W.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, fs)), Con{callee, Con{caller, fs}}, s, List.drop(&2, Nat, cs, 1n), u, v, k)
    case Ex.Wasm.Step.tail{+callee, +s} +fs:
      k(Con{callee, fs})(s)(cs)
    case Ex.Wasm.Step.done{+rs, +s} Nil{}:
      {==}
    case Ex.Wasm.Step.done{+rs, +s} Con{Ex.Wasm.Frame{+code, +labels, +results, +stack, +locals}, +rest}:
      k(Con{Ex.Wasm.Frame{code, labels, results, List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, rs), stack), locals}, rest})(s)(cs)
    case Ex.Wasm.Step.trap{_} _:
      {==}
    case Ex.Wasm.Step.throw{_, _} Nil{}:
      {==}
    case Ex.Wasm.Step.throw{+a, +s} Con{Ex.Wasm.Frame{+code, +labels, +results, +stack, +locals}, +rest}:
      k(Con{Ex.Wasm.Frame{Con{Sx.Wasm.Instr.throw_ref{}, code}, labels, results, Con{Sx.Wasm.Value.exn{a}, stack}, locals}, rest})(s)(cs)

def guarded(ok: Bool, +t: Ex.Wasm.Step, +callers: Ca.Fs(), +s: Ex.Wasm.Store, +cs: Ca.Cs(), +n: Nat, -u: Ca.Continue(), -v: Ca.Continue(), k: AgreesAll(u, v)) ->
  Agrees(Wh.Wasm.guarded(ok, s, t, x => W.Wasm.call.stepped(x, callers, cs, 1n+n, u)), W.Wasm.call.stepped(t, callers, cs, 1n+n, v)):
  match ok:
    case True{}:
      stepped(t, callers, cs, n, u, v, k)
    case False{}:
      Unit{}

def walk.agrees(fuel: Nat, frames: Ca.Fs(), +win: Wh.Wasm.Window, +n: Nat, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: Ca.Cs()) ->
  Agrees(W.Wasm.call.walk(~Wh.Wasm.Window, ~Wh.Wasm.monitor, win, fuel, n, fx, frames, s, cs), W.Wasm.call.go(fuel, n, fx, frames, s, cs)):
  match fuel frames:
    case 0n _:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n++k Con{+f, +callers}:
      guarded(Wh.Wasm.access(win, f), Ex.Wasm.step(fx, f, s), callers, s, cs, n,
        fs => s2 => c => W.Wasm.call.walk(~Wh.Wasm.Window, ~Wh.Wasm.monitor, win, k, 1n+n, fx, fs, s2, c), fs => s2 => c => W.Wasm.call.go(k, 1n+n, fx, fs, s2, c),
        +fs => +s2 => +c => walk.agrees(k, fs, win, 1n+n, fx, s2, c))

def with.agrees(func: Sx.Wasm.Func, +win: Wh.Wasm.Window, +fuel: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: Ca.Cs()) ->
  Agrees(W.Wasm.call.with(~Wh.Wasm.Window, ~Wh.Wasm.monitor, win, fuel, fx, q, func, args, s, cs), W.Wasm.call(fuel, fx, q, func, args, s, cs)):
  match func:
    case Sx.Wasm.Func{_, +ls, +body}:
      pushed(W.Wasm.grants.call(cs, 1n), [Ex.Wasm.Frame{body, Nil{}, q, Nil{}, List.append(&2, Sx.Wasm.Value, args, Ex.Wasm.defaults(ls))}], s, List.drop(&2, Nat, cs, 1n),
        fs => s2 => c => W.Wasm.call.walk(~Wh.Wasm.Window, ~Wh.Wasm.monitor, win, fuel, 0n, fx, fs, s2, c), fs => s2 => c => W.Wasm.call.go(fuel, 0n, fx, fs, s2, c),
        +fs => +s2 => +c => walk.agrees(fuel, fs, win, 0n, fx, s2, c))

def MI() -> Data:
  Maybe<&2, W.Wasm.Invoked>

def ran.same(c: W.Wasm.Call, +d: W.Wasm.Call, +fx: Ex.Wasm.Fixed, +r: W.Wasm.Invoked, h: Agrees(c, d), e: {Wh.Wasm.ran(W.Wasm.invoked(c, fx)) == Some{r} : MI()}) -> {r == W.Wasm.invoked(d, fx) : W.Wasm.Invoked}:
  match c:
    case W.Wasm.Call.done{_, _, _, 0n}:
      K.none.some(W.Wasm.Invoked, {r == W.Wasm.invoked(d, fx) : W.Wasm.Invoked}, r, e)
    case W.Wasm.Call.done{+vs, +s, +cs, 1n++n}:
      %h : {r == W.Wasm.invoked(_, fx) : W.Wasm.Invoked}
      Equal.sym(W.Wasm.Invoked, W.Wasm.Invoked.values{vs, W.Wasm.Instance{fx, s, cs}, 1n+n}, r, K.some.inj(W.Wasm.Invoked, W.Wasm.Invoked.values{vs, W.Wasm.Instance{fx, s, cs}, 1n+n}, r, e))
    case W.Wasm.Call.trap{+s, +cs}:
      %h : {r == W.Wasm.invoked(_, fx) : W.Wasm.Invoked}
      Equal.sym(W.Wasm.Invoked, W.Wasm.Invoked.trap{W.Wasm.Instance{fx, s, cs}}, r, K.some.inj(W.Wasm.Invoked, W.Wasm.Invoked.trap{W.Wasm.Instance{fx, s, cs}}, r, e))
    case W.Wasm.Call.exception{+s, +cs}:
      %h : {r == W.Wasm.invoked(_, fx) : W.Wasm.Invoked}
      Equal.sym(W.Wasm.Invoked, W.Wasm.Invoked.exception{W.Wasm.Instance{fx, s, cs}}, r, K.some.inj(W.Wasm.Invoked, W.Wasm.Invoked.exception{W.Wasm.Instance{fx, s, cs}}, r, e))
    case W.Wasm.Call.out_of_stack{+s, +cs}:
      %h : {r == W.Wasm.invoked(_, fx) : W.Wasm.Invoked}
      Equal.sym(W.Wasm.Invoked, W.Wasm.Invoked.out_of_stack{W.Wasm.Instance{fx, s, cs}}, r, K.some.inj(W.Wasm.Invoked, W.Wasm.Invoked.out_of_stack{W.Wasm.Instance{fx, s, cs}}, r, e))
    case W.Wasm.Call.not_done{}:
      %h : {r == W.Wasm.invoked(_, fx) : W.Wasm.Invoked}
      Equal.sym(W.Wasm.Invoked, W.Wasm.Invoked.not_done{}, r, K.some.inj(W.Wasm.Invoked, W.Wasm.Invoked.not_done{}, r, e))

# LEMMA
def function.same(+func: Sx.Wasm.Func, +win: Wh.Wasm.Window, +fuel: Nat, +fx: Ex.Wasm.Fixed, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +r: W.Wasm.Invoked, e: {Wh.Wasm.function(win, Some{func}, fuel, fx, args, s, cs) == Some{r} : MI()}) ->
  {r == W.Wasm.invoked(W.Wasm.call(fuel, fx, 1n, func, args, s, cs), fx) : W.Wasm.Invoked}:
  ran.same(W.Wasm.call.with(~Wh.Wasm.Window, ~Wh.Wasm.monitor, win, fuel, fx, 1n, func, args, s, cs), W.Wasm.call(fuel, fx, 1n, func, args, s, cs), fx, r, with.agrees(func, win, fuel, fx, 1n, args, s, cs), e)

# No range, no view and no mapped input
# -------------------------------------

def outside(+a: Nat, n: Nat, +k: Nat) -> {(H.Live.safe(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, a, n) && (Nat.is_eq(n, 0n) || Nat.is_le(Nat.add(a, n), 0n) || Nat.is_le(0n, a))) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++m:
      %Equal.sym(Bool, Nat.is_le(0n, a), True{}, K.le.of_zero(a)) : {Bool.or(Nat.is_le(Nat.add(a, 1n+m), 0n), _) == True{} : Bool}
      K.or.t(Nat.is_le(Nat.add(a, 1n+m), 0n))

def allows.free(+ix: U32, +w: Bool, +k: Nat, +x: U32, +a: Nat, +n: Nat) -> {Wh.Wasm.allows(Wh.Wasm.Window{ix, w, 0n, 0n, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, x, a, n) == True{} : Bool}:
  %Equal.sym(Bool, H.Live.safe(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, a, n) && (Nat.is_eq(n, 0n) || Nat.is_le(Nat.add(a, n), 0n) || Nat.is_le(0n, a)), True{}, outside(a, n, k)) : {Bool.or(Bool.not(U32.is_eq(ix, x)), _) == True{} : Bool}
  K.or.t(Bool.not(U32.is_eq(ix, x)))

def store.free(+ix: U32, +w: Bool, +k: Nat, ma: Sx.Wasm.Memarg, +bits: Maybe<&2, Nat>, stack: List<&2, Sx.Wasm.Value>) -> {Wh.Wasm.store(Wh.Wasm.Window{ix, w, 0n, 0n, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, ma, bits, stack) == True{} : Bool}:
  match ma stack:
    case Sx.Wasm.Memarg{+x, _, +c} Con{+v, Con{+a, _}}:
      allows.free(ix, w, k, x, Nat.add(Word.to_nat(64n, Ex.Wasm.addr(a)), Wh.Wasm.offset(Wh.Wasm.Window{ix, w, 0n, 0n, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, a, Ex.Wasm.store.kind(bits, v), c)), Wh.Wasm.width(bits, v))
    case Sx.Wasm.Memarg{_, _, _} Nil{}:
      {==}
    case Sx.Wasm.Memarg{_, _, _} Con{_, Nil{}}:
      {==}

def bulk.free(+ix: U32, +w: Bool, +k: Nat, +x: U32, stack: List<&2, Sx.Wasm.Value>) -> {Wh.Wasm.bulk(Wh.Wasm.Window{ix, w, 0n, 0n, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, x, stack) == True{} : Bool}:
  match stack:
    case Con{+n, Con{_, Con{+d, _}}}:
      allows.free(ix, w, k, x, Word.to_nat(64n, Ex.Wasm.addr(d)), Word.to_nat(64n, Ex.Wasm.addr(n)))
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, Nil{}}}:
      {==}

# LEMMA
def free(+ix: U32, +w: Bool, +k: Nat, f: Ex.Wasm.Frame) -> {Wh.Wasm.access(Wh.Wasm.Window{ix, w, 0n, 0n, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, f) == True{} : Bool}:
  match f:
    case Ex.Wasm.Frame{Nil{}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.const{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.unop{_, _}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{_, _}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.eqz{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.relop{_, _}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.cvtop{_, _, _}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.vec{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.ref_null{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.ref_is_null{}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.ref_as_non_null{}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.ref_func{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.nop{}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.unreachable{}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.drop{}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.select{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_get{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_set{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_tee{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.global_get{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.global_set{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.table_get{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.table_set{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.table_size{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.table_grow{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.table_fill{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.elem_drop{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.table_copy{_, _}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.table_init{_, _}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.load{_, _, _}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.store{_, +bits, +ma}, _}, _, _, +stack, _}:
      store.free(ix, w, k, ma, bits, stack)
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.vload{_, _}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.vload_lane{_, _, _}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.vstore{+ma}, _}, _, _, +stack, _}:
      store.free(ix, w, k, ma, None{}, stack)
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.vstore_lane{+j, +ma, _}, _}, _, _, +stack, _}:
      store.free(ix, w, k, ma, Some{j}, stack)
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.memory_size{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.memory_grow{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.memory_fill{+x}, _}, _, _, +stack, _}:
      bulk.free(ix, w, k, x, stack)
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.memory_copy{+x, _}, _}, _, _, +stack, _}:
      bulk.free(ix, w, k, x, stack)
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.memory_init{+x, _}, _}, _, _, +stack, _}:
      bulk.free(ix, w, k, x, stack)
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.data_drop{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.block{_, _}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.loop{_, _}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.if{_, _, _}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.try_table{_, _, _}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.br{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.br_if{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.br_table{_, _}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.br_on_null{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.br_on_non_null{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return{}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.call{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.call_ref{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.call_indirect{_, _}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call_ref{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call_indirect{_, _}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.throw{_}, _}, _, _, _, _}:
      {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.throw_ref{}, _}, _, _, _, _}:
      {==}

# Nothing is forbidden
# --------------------

# a call that gives values has 1 step or more
def Counts(c: W.Wasm.Call) -> Data:
  match c:
    case W.Wasm.Call.done{_, _, _, 0n}:
      Empty
    case _:
      Unit

def CountsAll(-u: Ca.Continue()) -> Type:
  @+fs: Ca.Fs() -> @+s: Ex.Wasm.Store -> @+cs: Ca.Cs() -> Counts(u(fs, s, cs))

def pushed.counts(ok: Bool, +fs: Ca.Fs(), +s: Ex.Wasm.Store, +cs: Ca.Cs(), -u: Ca.Continue(), k: CountsAll(u)) -> Counts(W.Wasm.call.pushed(ok, fs, s, cs, u)):
  match ok:
    case True{}:
      k(fs)(s)(cs)
    case False{}:
      Unit{}

def stepped.counts(t: Ex.Wasm.Step, callers: Ca.Fs(), +cs: Ca.Cs(), +n: Nat, -u: Ca.Continue(), k: CountsAll(u)) -> Counts(W.Wasm.call.stepped(t, callers, cs, 1n+n, u)):
  match t callers:
    case Ex.Wasm.Step.next{+f, +s} +fs:
      k(Con{f, fs})(s)(cs)
    case Ex.Wasm.Step.call{+callee, +caller, +s} +fs:
      pushed.counts(W.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, fs)), Con{callee, Con{caller, fs}}, s, List.drop(&2, Nat, cs, 1n), u, k)
    case Ex.Wasm.Step.tail{+callee, +s} +fs:
      k(Con{callee, fs})(s)(cs)
    case Ex.Wasm.Step.done{_, _} Nil{}:
      Unit{}
    case Ex.Wasm.Step.done{+rs, +s} Con{Ex.Wasm.Frame{+code, +labels, +results, +stack, +locals}, +rest}:
      k(Con{Ex.Wasm.Frame{code, labels, results, List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, rs), stack), locals}, rest})(s)(cs)
    case Ex.Wasm.Step.trap{_} _:
      Unit{}
    case Ex.Wasm.Step.throw{_, _} Nil{}:
      Unit{}
    case Ex.Wasm.Step.throw{+a, +s} Con{Ex.Wasm.Frame{+code, +labels, +results, +stack, +locals}, +rest}:
      k(Con{Ex.Wasm.Frame{Con{Sx.Wasm.Instr.throw_ref{}, code}, labels, results, Con{Sx.Wasm.Value.exn{a}, stack}, locals}, rest})(s)(cs)

def guarded.counts(ok: Bool, +t: Ex.Wasm.Step, +callers: Ca.Fs(), +s: Ex.Wasm.Store, +cs: Ca.Cs(), +n: Nat, -u: Ca.Continue(), k: CountsAll(u), e: {ok == True{} : Bool}) ->
  Counts(Wh.Wasm.guarded(ok, s, t, x => W.Wasm.call.stepped(x, callers, cs, 1n+n, u))):
  match ok:
    case True{}:
      stepped.counts(t, callers, cs, n, u, k)
    case False{}:
      K.ff(Empty, e)

def walk.counts(fuel: Nat, frames: Ca.Fs(), +ix: U32, +w: Bool, +j: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: Ca.Cs()) -> Counts(W.Wasm.call.walk(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{ix, w, 0n, 0n, H.Live{j, Tr.Tree.none{}, Tr.Tree.none{}}}, fuel, n, fx, frames, s, cs)):
  match fuel frames:
    case 0n _:
      Unit{}
    case 1n+_ Nil{}:
      Unit{}
    case 1n++k Con{+f, +callers}:
      guarded.counts(Wh.Wasm.access(Wh.Wasm.Window{ix, w, 0n, 0n, H.Live{j, Tr.Tree.none{}, Tr.Tree.none{}}}, f), Ex.Wasm.step(fx, f, s), callers, s, cs, n, fs => s2 => c => W.Wasm.call.walk(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{ix, w, 0n, 0n, H.Live{j, Tr.Tree.none{}, Tr.Tree.none{}}}, k, 1n+n, fx, fs, s2, c), +fs => +s2 => +c => walk.counts(k, fs, ix, w, j, 1n+n, fx, s2, c), free(ix, w, j, f))

def with.counts(func: Sx.Wasm.Func, +ix: U32, +w: Bool, +j: Nat, +fuel: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: Ca.Cs()) -> Counts(W.Wasm.call.with(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{ix, w, 0n, 0n, H.Live{j, Tr.Tree.none{}, Tr.Tree.none{}}}, fuel, fx, q, func, args, s, cs)):
  match func:
    case Sx.Wasm.Func{_, +ls, +body}:
      pushed.counts(W.Wasm.grants.call(cs, 1n), [Ex.Wasm.Frame{body, Nil{}, q, Nil{}, List.append(&2, Sx.Wasm.Value, args, Ex.Wasm.defaults(ls))}], s, List.drop(&2, Nat, cs, 1n),
        fs => s2 => c => W.Wasm.call.walk(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{ix, w, 0n, 0n, H.Live{j, Tr.Tree.none{}, Tr.Tree.none{}}}, fuel, 0n, fx, fs, s2, c), +fs => +s2 => +c => walk.counts(fuel, fs, ix, w, j, 0n, fx, s2, c))

def ran.free(c: W.Wasm.Call, +d: W.Wasm.Call, +fx: Ex.Wasm.Fixed, h: Agrees(c, d), n: Counts(c)) -> {Wh.Wasm.ran(W.Wasm.invoked(c, fx)) == Some{W.Wasm.invoked(d, fx)} : MI()}:
  match c:
    case W.Wasm.Call.done{+vs, +s, +cs, 0n}:
      Empty.absurd({Wh.Wasm.ran(W.Wasm.invoked(W.Wasm.Call.done{vs, s, cs, 0n}, fx)) == Some{W.Wasm.invoked(d, fx)} : MI()}, n)
    case W.Wasm.Call.done{+vs, +s, +cs, 1n++m}:
      %h : {Wh.Wasm.ran(W.Wasm.invoked(W.Wasm.Call.done{vs, s, cs, 1n+m}, fx)) == Some{W.Wasm.invoked(_, fx)} : MI()}
      {==}
    case W.Wasm.Call.trap{+s, +cs}:
      %h : {Wh.Wasm.ran(W.Wasm.invoked(W.Wasm.Call.trap{s, cs}, fx)) == Some{W.Wasm.invoked(_, fx)} : MI()}
      {==}
    case W.Wasm.Call.exception{+s, +cs}:
      %h : {Wh.Wasm.ran(W.Wasm.invoked(W.Wasm.Call.exception{s, cs}, fx)) == Some{W.Wasm.invoked(_, fx)} : MI()}
      {==}
    case W.Wasm.Call.out_of_stack{+s, +cs}:
      %h : {Wh.Wasm.ran(W.Wasm.invoked(W.Wasm.Call.out_of_stack{s, cs}, fx)) == Some{W.Wasm.invoked(_, fx)} : MI()}
      {==}
    case W.Wasm.Call.not_done{}:
      %h : {Wh.Wasm.ran(W.Wasm.invoked(W.Wasm.Call.not_done{}, fx)) == Some{W.Wasm.invoked(_, fx)} : MI()}
      {==}

# LEMMA
def function.free(+func: Sx.Wasm.Func, +ix: U32, +w: Bool, +j: Nat, +fuel: Nat, +fx: Ex.Wasm.Fixed, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: Ca.Cs()) ->
  {Wh.Wasm.function(Wh.Wasm.Window{ix, w, 0n, 0n, H.Live{j, Tr.Tree.none{}, Tr.Tree.none{}}}, Some{func}, fuel, fx, args, s, cs) == Some{W.Wasm.invoked(W.Wasm.call(fuel, fx, 1n, func, args, s, cs), fx)} : MI()}:
  ran.free(W.Wasm.call.with(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{ix, w, 0n, 0n, H.Live{j, Tr.Tree.none{}, Tr.Tree.none{}}}, fuel, fx, 1n, func, args, s, cs), W.Wasm.call(fuel, fx, 1n, func, args, s, cs), fx, with.agrees(func, Wh.Wasm.Window{ix, w, 0n, 0n, H.Live{j, Tr.Tree.none{}, Tr.Tree.none{}}}, fuel, fx, 1n, args, s, cs), with.counts(func, ix, w, j, fuel, fx, 1n, args, s, cs))
