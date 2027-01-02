# Facts about Wasm: the runs of the model
# =======================================
#
# Real.step is one step of Wasm.call.go on a Cfg (run.bend), and resume what Wasm.call.go
# gives from there.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Wasm/impl.bend as Wm
import ../../../../Shared/proofs/kit.bend as K
import ./run.bend as R
import ../../../../Shared/proofs/split.bend as By

# one step; a run that ended stays as it is
def Real.step(fx: Ex.Wasm.Fixed, c: R.Cfg) -> R.Cfg:
  match c:
    case R.Cfg.on{Nil{}, s, cs}:
      R.Cfg.off{R.End.trap{}, s, cs}
    case R.Cfg.on{Con{f, callers}, s, cs}:
      R.Cfg.stepped(Ex.Wasm.step(fx, f, s), callers, cs)
    case R.Cfg.off{_, _, _}:
      c

def Real.steps(k: Nat, +fx: Ex.Wasm.Fixed, c: R.Cfg) -> R.Cfg:
  match k:
    case 0n:
      c
    case 1n+p:
      Real.steps(p, fx, Real.step(fx, c))

def off.steps(k: Nat, -fx: Ex.Wasm.Fixed, -e: R.End, -s: Ex.Wasm.Store, -cs: List<&2, Nat>) -> {Real.steps(k, fx, R.Cfg.off{e, s, cs}) == R.Cfg.off{e, s, cs} : R.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      off.steps(p, fx, e, s, cs)

def steps.add(j: Nat, -k: Nat, -fx: Ex.Wasm.Fixed, -c: R.Cfg) -> {Real.steps(Nat.add(j, k), fx, c) == Real.steps(k, fx, Real.steps(j, fx, c)) : R.Cfg}:
  match j:
    case 0n:
      {==}
    case 1n+p:
      steps.add(p, k, fx, Real.step(fx, c))

def step.last(j: Nat, -fx: Ex.Wasm.Fixed, -c: R.Cfg) -> {Real.steps(1n+j, fx, c) == Real.step(fx, Real.steps(j, fx, c)) : R.Cfg}:
  match j:
    case 0n:
      {==}
    case 1n+p:
      step.last(p, fx, Real.step(fx, c))

# the run from c takes more than n steps
def Long(n: Nat, -fx: Ex.Wasm.Fixed, -c: R.Cfg) -> Data:
  {R.Cfg.is_on(Real.steps(n, fx, c)) == True{} : Bool}

def off.short(k: Nat, -fx: Ex.Wasm.Fixed, c: R.Cfg, h: {R.Cfg.is_on(Real.steps(k, fx, c)) == True{} : Bool}) -> {R.Cfg.is_on(c) == True{} : Bool}:
  match c:
    case R.Cfg.on{_, _, _}:
      {==}
    case R.Cfg.off{+e, +s, +cs}:
      %off.steps(k, fx, e, s, cs) : {R.Cfg.is_on(_) == True{} : Bool}
      h

# a run that is on after more steps is on after fewer
def shorter(+j: Nat, +k: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, h: Long(Nat.add(j, k), fx, c)) -> Long(j, fx, c):
  off.short(k, fx, Real.steps(j, fx, c), (%steps.add(j, k, fx, c) : {R.Cfg.is_on(_) == True{} : Bool}; h : {R.Cfg.is_on(Real.steps(k, fx, Real.steps(j, fx, c))) == True{} : Bool}))

# What the model gives
# --------------------

def End.call(e: R.End, s: Ex.Wasm.Store, cs: List<&2, Nat>, n: Nat) -> Wm.Wasm.Call:
  match e:
    case R.End.done{rs}:
      Wm.Wasm.Call.done{rs, s, cs, n}
    case R.End.trap{}:
      Wm.Wasm.Call.trap{s, cs}
    case R.End.exception{}:
      Wm.Wasm.Call.exception{s, cs}
    case R.End.refused{}:
      Wm.Wasm.Call.out_of_stack{s, cs}
    case R.End.other{}:
      Wm.Wasm.Call.not_done{}

# what the model gives from c, with the fuel f, after n steps
def resume(f: Nat, n: Nat, fx: Ex.Wasm.Fixed, c: R.Cfg) -> Wm.Wasm.Call:
  match c:
    case R.Cfg.on{fs, s, cs}:
      Wm.Wasm.call.go(f, n, fx, fs, s, cs)
    case R.Cfg.off{e, s, cs}:
      End.call(e, s, cs, n)

# a unit of fuel is a step
def go.step(+fx: Ex.Wasm.Fixed, +c: R.Cfg, h: {R.Cfg.is_on(c) == True{} : Bool}, -f: Nat, -n: Nat) -> {resume(1n+f, n, fx, c) == resume(f, 1n+n, fx, Real.step(fx, c)) : Wm.Wasm.Call}:
  match c:
    case R.Cfg.on{Nil{}, _, _}:
      {==}
    case R.Cfg.on{Con{+g, +callers}, +s, +cs}:
      {\{Ex.Wasm.Step.next: _ => _ => +callers2 => {==}; \{Ex.Wasm.Step.call: +callee => +caller => +s2 => +callers2 => By.bool(Wm.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers2)), ok => {Wm.Wasm.call.pushed(ok, Con{callee, Con{caller, callers2}}, s2, List.drop(&2, Nat, cs, 1n), gs2 => st2 => c2 => Wm.Wasm.call.go(f, 1n+n, fx, gs2, st2, c2)) == resume(f, 1n+n, fx, R.Cfg.called(ok, Con{callee, Con{caller, callers2}}, s2, List.drop(&2, Nat, cs, 1n))) : Wm.Wasm.Call}, {==}, {==}); \{Ex.Wasm.Step.tail: _ => _ => +callers2 => {==}; \{Ex.Wasm.Step.done: rs => +s2 => \{Nil: {==}; \{Con: \{Ex.Wasm.Frame: _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}}}; \{Ex.Wasm.Step.trap: _ => +callers2 => {==}; \{Ex.Wasm.Step.throw: a => +s2 => \{Nil: {==}; \{Con: \{Ex.Wasm.Frame: _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}}}; \{}}}}}}} : @st3: Ex.Wasm.Step -> @+callers2: List<&2, Ex.Wasm.Frame> -> {Wm.Wasm.call.stepped(st3, callers2, cs, 1n+n, gs => s3 => c4 => Wm.Wasm.call.go(f, 1n+n, fx, gs, s3, c4)) == resume(f, 1n+n, fx, R.Cfg.stepped(st3, callers2, cs)) : Wm.Wasm.Call}}(Ex.Wasm.step(fx, g, s), callers)
    case R.Cfg.off{_, _, _}:
      K.ff({resume(1n+f, n, fx, c) == resume(f, 1n+n, fx, c) : Wm.Wasm.Call}, h)

# k steps of a run that goes on
def go.steps(k: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +h: Long(k, fx, c), +f: Nat, +n: Nat) -> {resume(Nat.add(k, f), n, fx, c) == resume(f, Nat.add(k, n), fx, Real.steps(k, fx, c)) : Wm.Wasm.Call}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %K.add.succ(p, n) : {resume(1n+Nat.add(p, f), n, fx, c) == resume(f, _, fx, Real.steps(p, fx, Real.step(fx, c))) : Wm.Wasm.Call}
      Equal.trans(Wm.Wasm.Call, resume(1n+Nat.add(p, f), n, fx, c), resume(Nat.add(p, f), 1n+n, fx, Real.step(fx, c)), resume(f, Nat.add(p, 1n+n), fx, Real.steps(p, fx, Real.step(fx, c))),
        go.step(fx, c, off.short(1n+p, fx, c, h), Nat.add(p, f), n), go.steps(p, fx, Real.step(fx, c), h, f, 1n+n))

# a run that takes more than f steps does not end with the fuel f
def not_done(+f: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +h: Long(f, fx, c), +n: Nat) -> {resume(f, n, fx, c) == Wm.Wasm.Call.not_done{} : Wm.Wasm.Call}:
  %K.add.zero(f) : {resume(_, n, fx, c) == Wm.Wasm.Call.not_done{} : Wm.Wasm.Call}
  Equal.trans(Wm.Wasm.Call, resume(Nat.add(f, 0n), n, fx, c), resume(0n, Nat.add(f, n), fx, Real.steps(f, fx, c)), Wm.Wasm.Call.not_done{},
    go.steps(f, fx, c, h, 0n, n), {\{R.Cfg.on: _ => _ => _ => h2 => {==}; \{R.Cfg.off: +w937 => +w938 => +w939 => h2 => K.ff({resume(0n, Nat.add(f, n), fx, R.Cfg.off{w937, w938, w939}) == Wm.Wasm.Call.not_done{} : Wm.Wasm.Call}, h2); \{}}} : @c2: R.Cfg -> @h2: {R.Cfg.is_on(c2) == True{} : Bool} -> {resume(0n, Nat.add(f, n), fx, c2) == Wm.Wasm.Call.not_done{} : Wm.Wasm.Call}}(Real.steps(f, fx, c), h))

# with that much fuel, the model gives the end, and counts the steps
def done(+j: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +e: R.End, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +hl: Long(j, fx, c), +h: {Real.steps(1n+j, fx, c) == R.Cfg.off{e, s, cs} : R.Cfg}, +f: Nat, +n: Nat) ->
  {resume(Nat.add(1n+j, f), n, fx, c) == End.call(e, s, cs, 1n+Nat.add(j, n)) : Wm.Wasm.Call}:
  %K.add.succ(j, f) : {resume(_, n, fx, c) == End.call(e, s, cs, 1n+Nat.add(j, n)) : Wm.Wasm.Call}
  Equal.trans(Wm.Wasm.Call, resume(Nat.add(j, 1n+f), n, fx, c), resume(1n+f, Nat.add(j, n), fx, Real.steps(j, fx, c)), End.call(e, s, cs, 1n+Nat.add(j, n)),
    go.steps(j, fx, c, hl, 1n+f, n),
    Equal.trans(Wm.Wasm.Call, resume(1n+f, Nat.add(j, n), fx, Real.steps(j, fx, c)), resume(f, 1n+Nat.add(j, n), fx, Real.step(fx, Real.steps(j, fx, c))), End.call(e, s, cs, 1n+Nat.add(j, n)),
      go.step(fx, Real.steps(j, fx, c), hl, f, Nat.add(j, n)),
      (%step.last(j, fx, c) : {resume(f, 1n+Nat.add(j, n), fx, _) == End.call(e, s, cs, 1n+Nat.add(j, n)) : Wm.Wasm.Call};
       %Equal.sym(R.Cfg, Real.steps(1n+j, fx, c), R.Cfg.off{e, s, cs}, h) : {resume(f, 1n+Nat.add(j, n), fx, _) == End.call(e, s, cs, 1n+Nat.add(j, n)) : Wm.Wasm.Call};
       {==}
       : {resume(f, 1n+Nat.add(j, n), fx, Real.step(fx, Real.steps(j, fx, c))) == End.call(e, s, cs, 1n+Nat.add(j, n)) : Wm.Wasm.Call})))
