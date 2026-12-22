# Facts about Wasm: runs
# ======================
#
# Cfg is what a run of the model has between two steps: the frames, the store
# and the engine's answers to the calls; or how the run ended. Cfg.step is one
# step of Wasm.call.go. Goes says that the run gets from c to d.

import Base
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/exec.bend as Ex
import ../../../Wasm/impl.bend as Wm
import ./kit.bend as K

type End is Data:
  End.done{rs: List<&2, Sx.Wasm.Value>}
  End.trap{}
  End.exception{}
  # the engine refused a call
  End.refused{}

type Cfg is Data:
  Cfg.on{fs: List<&2, Ex.Wasm.Frame>, s: Ex.Wasm.Store, cs: List<&2, Nat>}
  Cfg.off{e: End, s: Ex.Wasm.Store, cs: List<&2, Nat>}

# Steps
# -----

def Cfg.called(ok: Bool, fs: List<&2, Ex.Wasm.Frame>, s: Ex.Wasm.Store, cs: List<&2, Nat>) -> Cfg:
  match ok:
    case True{}:
      Cfg.on{fs, s, cs}
    case False{}:
      Cfg.off{End.refused{}, s, cs}

def Cfg.returned(rs: List<&2, Sx.Wasm.Value>, callers: List<&2, Ex.Wasm.Frame>, s: Ex.Wasm.Store, cs: List<&2, Nat>) -> Cfg:
  match callers:
    case Nil{}:
      Cfg.off{End.done{rs}, s, cs}
    case Con{Ex.Wasm.Frame{code, labels, results, stack, locals}, rest}:
      Cfg.on{Con{Ex.Wasm.Frame{code, labels, results,
        List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, rs), stack), locals}, rest}, s, cs}

def Cfg.thrown(a: U32, callers: List<&2, Ex.Wasm.Frame>, s: Ex.Wasm.Store, cs: List<&2, Nat>) -> Cfg:
  match callers:
    case Nil{}:
      Cfg.off{End.exception{}, s, cs}
    case Con{Ex.Wasm.Frame{code, labels, results, stack, locals}, rest}:
      Cfg.on{Con{Ex.Wasm.Frame{Con{Sx.Wasm.Instr.throw_ref{}, code}, labels, results,
        Con{Sx.Wasm.Value.exn{a}, stack}, locals}, rest}, s, cs}

def Cfg.stepped(st: Ex.Wasm.Step, +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>) -> Cfg:
  match st:
    case Ex.Wasm.Step.next{f, s}:
      Cfg.on{Con{f, callers}, s, cs}
    case Ex.Wasm.Step.call{callee, caller, s}:
      Cfg.called(Wm.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers)), Con{callee, Con{caller, callers}}, s, List.drop(&2, Nat, cs, 1n))
    case Ex.Wasm.Step.tail{callee, s}:
      Cfg.on{Con{callee, callers}, s, cs}
    case Ex.Wasm.Step.done{rs, s}:
      Cfg.returned(rs, callers, s, cs)
    case Ex.Wasm.Step.trap{s}:
      Cfg.off{End.trap{}, s, cs}
    case Ex.Wasm.Step.throw{a, s}:
      Cfg.thrown(a, callers, s, cs)

# one step; a run that ended stays as it is
def Cfg.step(fx: Ex.Wasm.Fixed, c: Cfg) -> Cfg:
  match c:
    case Cfg.on{Nil{}, s, cs}:
      Cfg.off{End.trap{}, s, cs}
    case Cfg.on{Con{f, callers}, s, cs}:
      Cfg.stepped(Ex.Wasm.step(fx, f, s), callers, cs)
    case Cfg.off{e, s, cs}:
      Cfg.off{e, s, cs}

def Cfg.steps(k: Nat, +fx: Ex.Wasm.Fixed, c: Cfg) -> Cfg:
  match k:
    case 0n:
      c
    case 1n+p:
      Cfg.steps(p, fx, Cfg.step(fx, c))

def Cfg.is_on(c: Cfg) -> Bool:
  match c:
    case Cfg.on{_, _, _}:
      True{}
    case Cfg.off{_, _, _}:
      False{}

def off.steps(k: Nat, -fx: Ex.Wasm.Fixed, -e: End, -s: Ex.Wasm.Store, -cs: List<&2, Nat>) -> {Cfg.steps(k, fx, Cfg.off{e, s, cs}) == Cfg.off{e, s, cs} : Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      off.steps(p, fx, e, s, cs)

def steps.add(j: Nat, -k: Nat, -fx: Ex.Wasm.Fixed, -c: Cfg) -> {Cfg.steps(Nat.add(j, k), fx, c) == Cfg.steps(k, fx, Cfg.steps(j, fx, c)) : Cfg}:
  match j:
    case 0n:
      {==}
    case 1n+p:
      steps.add(p, k, fx, Cfg.step(fx, c))

# The relation
# ------------
#
# a and b are bounds: from c the run has at most a steps, and from d at most b. So a
# bound for the whole run does not need the number of steps that it takes.

def Goes(-fx: Ex.Wasm.Fixed, -c: Cfg, -d: Cfg, -a: Nat, -b: Nat) -> Data:
  Sigma<&2, &2, Nat, k => K.P2({Cfg.steps(k, fx, c) == d : Cfg}, {Nat.is_le(Nat.add(k, b), a) == True{} : Bool})>

def here(-fx: Ex.Wasm.Fixed, -c: Cfg, +a: Nat) -> Goes(fx, c, c, a, a):
  (0n, ({==}, K.le.refl(a)))

# one step
def one(-fx: Ex.Wasm.Fixed, -c: Cfg, -d: Cfg, +a: Nat, e: {Cfg.step(fx, c) == d : Cfg}) -> Goes(fx, c, d, 1n+a, a):
  (1n, (e, K.le.refl(a)))

def trans.eq(-fx: Ex.Wasm.Fixed, -c: Cfg, -d: Cfg, -e: Cfg, j: Nat, -k: Nat, p: {Cfg.steps(j, fx, c) == d : Cfg}, q: {Cfg.steps(k, fx, d) == e : Cfg}) ->
  {Cfg.steps(Nat.add(j, k), fx, c) == e : Cfg}:
  Equal.trans(Cfg, Cfg.steps(Nat.add(j, k), fx, c), Cfg.steps(k, fx, Cfg.steps(j, fx, c)), e, steps.add(j, k, fx, c),
    (%Equal.sym(Cfg, Cfg.steps(j, fx, c), d, p) : {Cfg.steps(k, fx, _) == e : Cfg}; q : {Cfg.steps(k, fx, Cfg.steps(j, fx, c)) == e : Cfg}))

def trans.le(+j: Nat, +k: Nat, +a: Nat, +b: Nat, +r: Nat, p: {Nat.is_le(Nat.add(j, b), a) == True{} : Bool}, q: {Nat.is_le(Nat.add(k, r), b) == True{} : Bool}) -> {Nat.is_le(Nat.add(Nat.add(j, k), r), a) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(Nat.add(j, k), r), Nat.add(j, Nat.add(k, r)), K.add.assoc(j, k, r)) : {Nat.is_le(_, a) == True{} : Bool}
  K.le.trans(Nat.add(j, Nat.add(k, r)), Nat.add(j, b), a, K.le.mono(j, Nat.add(k, r), b, q), p)

def trans(-fx: Ex.Wasm.Fixed, -c: Cfg, -d: Cfg, -e: Cfg, +a: Nat, +b: Nat, +r: Nat, p: Goes(fx, c, d, a, b), q: Goes(fx, d, e, b, r)) -> Goes(fx, c, e, a, r):
  (+j, p2) = p
  (p3, p4) = p2
  (+k, q2) = q
  (q3, q4) = q2
  (Nat.add(j, k), (trans.eq(fx, c, d, e, j, k, p3, q3), trans.le(j, k, a, b, r, p4, q4)))

# a step, then some
def then(-fx: Ex.Wasm.Fixed, -c: Cfg, -d: Cfg, -e: Cfg, -a: Nat, -b: Nat, p: {Cfg.step(fx, c) == d : Cfg}, q: Goes(fx, d, e, a, b)) -> Goes(fx, c, e, 1n+a, b):
  (k, q2) = q
  (q3, q4) = q2
  (1n+k, ((%Equal.sym(Cfg, Cfg.step(fx, c), d, p) : {Cfg.steps(k, fx, _) == e : Cfg}; q3 : {Cfg.steps(k, fx, Cfg.step(fx, c)) == e : Cfg}), q4))

# with larger bounds
def more.le(+j: Nat, +k: Nat, +a: Nat, +b: Nat, h: {Nat.is_le(Nat.add(k, b), a) == True{} : Bool}) -> {Nat.is_le(Nat.add(k, Nat.add(j, b)), Nat.add(j, a)) == True{} : Bool}:
  %K.add.swap(k, j, b) : {Nat.is_le(_, Nat.add(j, a)) == True{} : Bool}
  K.le.mono(j, Nat.add(k, b), a, h)

def more(-fx: Ex.Wasm.Fixed, -c: Cfg, -d: Cfg, +a: Nat, +b: Nat, +j: Nat, p: Goes(fx, c, d, a, b)) -> Goes(fx, c, d, Nat.add(j, a), Nat.add(j, b)):
  (+k, p2) = p
  (p3, p4) = p2
  (k, (p3, more.le(j, k, a, b, p4)))

def wide(-fx: Ex.Wasm.Fixed, -c: Cfg, -d: Cfg, +a: Nat, +b: Nat, +a2: Nat, +b2: Nat, p: Goes(fx, c, d, a, b), ha: {Nat.is_le(a, a2) == True{} : Bool}, hb: {Nat.is_le(b2, b) == True{} : Bool}) -> Goes(fx, c, d, a2, b2):
  (+k, p2) = p
  (p3, p4) = p2
  (k, (p3, K.le.trans(Nat.add(k, b2), Nat.add(k, b), a2, K.le.mono(k, b2, b, hb), K.le.trans(Nat.add(k, b), a, a2, p4, ha))))

# to the end d of a block, then the step after it
def block(-fx: Ex.Wasm.Fixed, -c: Cfg, -d: Cfg, -e: Cfg, +a: Nat, +r: Nat, p: Goes(fx, c, d, a, 1n), q: {Cfg.step(fx, d) == e : Cfg}) -> Goes(fx, c, e, Nat.add(a, r), r):
  %K.add.comm(r, a) : Goes(fx, c, e, _, r)
  trans(fx, c, d, e, Nat.add(r, a), Nat.add(r, 1n), r, more(fx, c, d, a, 1n, r, p),
    (%Equal.sym(Nat, Nat.add(r, 1n), 1n+r, K.add.comm(r, 1n)) : Goes(fx, d, e, _, r); one(fx, d, e, r, q) : Goes(fx, d, e, Nat.add(r, 1n), r)))

# Runs that go on
# ---------------

# the run from c takes more than n steps
def Long(n: Nat, -fx: Ex.Wasm.Fixed, -c: Cfg) -> Data:
  {Cfg.is_on(Cfg.steps(n, fx, c)) == True{} : Bool}

def off.short(k: Nat, -fx: Ex.Wasm.Fixed, c: Cfg, h: {Cfg.is_on(Cfg.steps(k, fx, c)) == True{} : Bool}) -> {Cfg.is_on(c) == True{} : Bool}:
  match c:
    case Cfg.on{_, _, _}:
      {==}
    case Cfg.off{+e, +s, +cs}:
      %off.steps(k, fx, e, s, cs) : {Cfg.is_on(_) == True{} : Bool}
      h

# a run that is on after more steps is on after fewer
def shorter(+j: Nat, +k: Nat, +fx: Ex.Wasm.Fixed, +c: Cfg, h: Long(Nat.add(j, k), fx, c)) -> Long(j, fx, c):
  off.short(k, fx, Cfg.steps(j, fx, c), (%steps.add(j, k, fx, c) : {Cfg.is_on(_) == True{} : Bool}; h : {Cfg.is_on(Cfg.steps(k, fx, Cfg.steps(j, fx, c))) == True{} : Bool}))

def long.eq(+j: Nat, +n: Nat, +m: Nat, +fx: Ex.Wasm.Fixed, +c: Cfg, -d: Cfg, e: {Cfg.steps(j, fx, c) == d : Cfg}, h: Long(n, fx, d), g: {Nat.add(j, n) == Nat.add(m, Nat.sub(Nat.add(j, n), m)) : Nat}) -> Long(m, fx, c):
  shorter(m, Nat.sub(Nat.add(j, n), m), fx, c,
    (%g : {Cfg.is_on(Cfg.steps(_, fx, c)) == True{} : Bool};
     %Equal.sym(Cfg, Cfg.steps(Nat.add(j, n), fx, c), Cfg.steps(n, fx, Cfg.steps(j, fx, c)), steps.add(j, n, fx, c)) : {Cfg.is_on(_) == True{} : Bool};
     %Equal.sym(Cfg, Cfg.steps(j, fx, c), d, e) : {Cfg.is_on(Cfg.steps(n, fx, _)) == True{} : Bool};
     h
     : {Cfg.is_on(Cfg.steps(Nat.add(m, Nat.sub(Nat.add(j, n), m)), fx, c)) == True{} : Bool}))

def split(+n: Nat, +j: Nat) -> {Nat.add(j, n) == Nat.add(n, Nat.sub(Nat.add(j, n), n)) : Nat}:
  %K.add.comm(n, j) : {_ == Nat.add(n, Nat.sub(_, n)) : Nat}
  %Equal.sym(Nat, Nat.sub(Nat.add(n, j), n), j, K.sub.add(n, j)) : {Nat.add(n, j) == Nat.add(n, _) : Nat}
  {==}

# a run that gets to a long one is as long
def long(+n: Nat, +fx: Ex.Wasm.Fixed, +c: Cfg, -d: Cfg, -a: Nat, -b: Nat, p: Goes(fx, c, d, a, b), h: Long(n, fx, d)) -> Long(n, fx, c):
  (+j, p2) = p
  (e, _) = p2
  long.eq(j, n, n, fx, c, d, e, h, split(n, j))

# The model's own runs
# --------------------

def End.call(e: End, s: Ex.Wasm.Store, cs: List<&2, Nat>, n: Nat) -> Wm.Wasm.Call:
  match e:
    case End.done{rs}:
      Wm.Wasm.Call.done{rs, s, cs, n}
    case End.trap{}:
      Wm.Wasm.Call.trap{s, cs}
    case End.exception{}:
      Wm.Wasm.Call.exception{s, cs}
    case End.refused{}:
      Wm.Wasm.Call.out_of_stack{s, cs}

# what the model gives from c, with the fuel f, after n steps
def resume(f: Nat, n: Nat, fx: Ex.Wasm.Fixed, c: Cfg) -> Wm.Wasm.Call:
  match c:
    case Cfg.on{fs, s, cs}:
      Wm.Wasm.call.go(f, n, fx, fs, s, cs)
    case Cfg.off{e, s, cs}:
      End.call(e, s, cs, n)

def go.called(ok: Bool, -f: Nat, -n: Nat, -fx: Ex.Wasm.Fixed, -fs: List<&2, Ex.Wasm.Frame>, -s: Ex.Wasm.Store, -cs: List<&2, Nat>) ->
  {Wm.Wasm.call.pushed(ok, fs, s, cs, gs => st => c => Wm.Wasm.call.go(f, n, fx, gs, st, c)) == resume(f, n, fx, Cfg.called(ok, fs, s, cs)) : Wm.Wasm.Call}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def go.returned(-rs: List<&2, Sx.Wasm.Value>, callers: List<&2, Ex.Wasm.Frame>, -f: Nat, -n: Nat, -fx: Ex.Wasm.Fixed, -s: Ex.Wasm.Store, -cs: List<&2, Nat>) ->
  {Wm.Wasm.call.return(rs, callers, s, cs, n, gs => st => c => Wm.Wasm.call.go(f, n, fx, gs, st, c)) == resume(f, n, fx, Cfg.returned(rs, callers, s, cs)) : Wm.Wasm.Call}:
  match callers:
    case Nil{}:
      {==}
    case Con{Ex.Wasm.Frame{_, _, _, _, _}, _}:
      {==}

def go.thrown(-a: U32, callers: List<&2, Ex.Wasm.Frame>, -f: Nat, -n: Nat, -fx: Ex.Wasm.Fixed, -s: Ex.Wasm.Store, -cs: List<&2, Nat>) ->
  {Wm.Wasm.call.thrown(a, callers, s, cs, gs => st => c => Wm.Wasm.call.go(f, n, fx, gs, st, c)) == resume(f, n, fx, Cfg.thrown(a, callers, s, cs)) : Wm.Wasm.Call}:
  match callers:
    case Nil{}:
      {==}
    case Con{Ex.Wasm.Frame{_, _, _, _, _}, _}:
      {==}

def go.stepped(st: Ex.Wasm.Step, +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, -f: Nat, -n: Nat, -fx: Ex.Wasm.Fixed) ->
  {Wm.Wasm.call.stepped(st, callers, cs, n, gs => s => c => Wm.Wasm.call.go(f, n, fx, gs, s, c)) == resume(f, n, fx, Cfg.stepped(st, callers, cs)) : Wm.Wasm.Call}:
  match st:
    case Ex.Wasm.Step.next{_, _}:
      {==}
    case Ex.Wasm.Step.call{callee, caller, s}:
      go.called(Wm.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers)), f, n, fx, Con{callee, Con{caller, callers}}, s, List.drop(&2, Nat, cs, 1n))
    case Ex.Wasm.Step.tail{_, _}:
      {==}
    case Ex.Wasm.Step.done{rs, s}:
      go.returned(rs, callers, f, n, fx, s, cs)
    case Ex.Wasm.Step.trap{_}:
      {==}
    case Ex.Wasm.Step.throw{a, s}:
      go.thrown(a, callers, f, n, fx, s, cs)

# a unit of fuel is a step
def go.step(+fx: Ex.Wasm.Fixed, +c: Cfg, h: {Cfg.is_on(c) == True{} : Bool}, -f: Nat, -n: Nat) -> {resume(1n+f, n, fx, c) == resume(f, 1n+n, fx, Cfg.step(fx, c)) : Wm.Wasm.Call}:
  match c:
    case Cfg.on{Nil{}, _, _}:
      {==}
    case Cfg.on{Con{+g, +callers}, +s, +cs}:
      go.stepped(Ex.Wasm.step(fx, g, s), callers, cs, f, 1n+n, fx)
    case Cfg.off{+e, +s, +cs}:
      K.ff({resume(1n+f, n, fx, Cfg.off{e, s, cs}) == resume(f, 1n+n, fx, Cfg.off{e, s, cs}) : Wm.Wasm.Call}, h)

# k steps of a run that goes on
def go.steps(k: Nat, +fx: Ex.Wasm.Fixed, +c: Cfg, +h: Long(k, fx, c), +f: Nat, +n: Nat) -> {resume(Nat.add(k, f), n, fx, c) == resume(f, Nat.add(k, n), fx, Cfg.steps(k, fx, c)) : Wm.Wasm.Call}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %K.add.succ(p, n) : {resume(1n+Nat.add(p, f), n, fx, c) == resume(f, _, fx, Cfg.steps(p, fx, Cfg.step(fx, c))) : Wm.Wasm.Call}
      Equal.trans(Wm.Wasm.Call, resume(1n+Nat.add(p, f), n, fx, c), resume(Nat.add(p, f), 1n+n, fx, Cfg.step(fx, c)), resume(f, Nat.add(p, 1n+n), fx, Cfg.steps(p, fx, Cfg.step(fx, c))),
        go.step(fx, c, off.short(1n+p, fx, c, h), Nat.add(p, f), n), go.steps(p, fx, Cfg.step(fx, c), h, f, 1n+n))

def on.zero(c: Cfg, h: {Cfg.is_on(c) == True{} : Bool}, -n: Nat, -fx: Ex.Wasm.Fixed) -> {resume(0n, n, fx, c) == Wm.Wasm.Call.not_done{} : Wm.Wasm.Call}:
  match c:
    case Cfg.on{_, _, _}:
      {==}
    case Cfg.off{+e, +s, +cs}:
      K.ff({resume(0n, n, fx, Cfg.off{e, s, cs}) == Wm.Wasm.Call.not_done{} : Wm.Wasm.Call}, h)

# a run that takes more than f steps does not end with the fuel f
def not_done(+f: Nat, +fx: Ex.Wasm.Fixed, +c: Cfg, +h: Long(f, fx, c), +n: Nat) -> {resume(f, n, fx, c) == Wm.Wasm.Call.not_done{} : Wm.Wasm.Call}:
  %K.add.zero(f) : {resume(_, n, fx, c) == Wm.Wasm.Call.not_done{} : Wm.Wasm.Call}
  Equal.trans(Wm.Wasm.Call, resume(Nat.add(f, 0n), n, fx, c), resume(0n, Nat.add(f, n), fx, Cfg.steps(f, fx, c)), Wm.Wasm.Call.not_done{},
    go.steps(f, fx, c, h, 0n, n), on.zero(Cfg.steps(f, fx, c), h, Nat.add(f, n), fx))

# The step that ends a run
# ------------------------

# the run from c ends in 1 + j steps, and this is at most a
def Ends(-fx: Ex.Wasm.Fixed, -c: Cfg, -e: End, -s: Ex.Wasm.Store, -cs: List<&2, Nat>, -a: Nat) -> Data:
  Sigma<&2, &2, Nat, j => K.P2(K.P2(Long(j, fx, c), {Nat.is_le(1n+j, a) == True{} : Bool}), {Cfg.steps(1n+j, fx, c) == Cfg.off{e, s, cs} : Cfg})>

def ends.more(-fx: Ex.Wasm.Fixed, -c: Cfg, -e: End, -s: Ex.Wasm.Store, -cs: List<&2, Nat>, -a: Nat, h: Ends(fx, Cfg.step(fx, c), e, s, cs, a)) -> Ends(fx, c, e, s, cs, 1n+a):
  (j, p) = h
  (1n+j, p)

def ends.off(k: Nat, -fx: Ex.Wasm.Fixed, c: Cfg, -e: End, -s: Ex.Wasm.Store, -cs: List<&2, Nat>, hb: {Cfg.is_on(c) == False{} : Bool}, h: {Cfg.steps(k, fx, c) == Cfg.off{e, s, cs} : Cfg}) ->
  {c == Cfg.off{e, s, cs} : Cfg}:
  match c:
    case Cfg.on{+fs, +s1, +cs1}:
      K.ft({Cfg.on{fs, s1, cs1} == Cfg.off{e, s, cs} : Cfg}, hb)
    case Cfg.off{+e1, +s1, +cs1}:
      %off.steps(k, fx, e1, s1, cs1) : {_ == Cfg.off{e, s, cs} : Cfg}
      h

def ends.if(b: Bool, +k: Nat, +fx: Ex.Wasm.Fixed, +c: Cfg, +e: End, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +hb: {Cfg.is_on(Cfg.step(fx, c)) == b : Bool}, +hc: {Cfg.is_on(c) == True{} : Bool},
  +h: {Cfg.steps(1n+k, fx, c) == Cfg.off{e, s, cs} : Cfg}, ih: {Cfg.is_on(Cfg.step(fx, c)) == True{} : Bool} -> Ends(fx, Cfg.step(fx, c), e, s, cs, k)) -> Ends(fx, c, e, s, cs, 1n+k):
  match b:
    case True{}:
      ends.more(fx, c, e, s, cs, k, ih(hb))
    case False{}:
      (0n, ((hc, K.le.of_zero(k)), ends.off(k, fx, Cfg.step(fx, c), e, s, cs, hb, h)))

def ends.go(k: Nat, +fx: Ex.Wasm.Fixed, +c: Cfg, +e: End, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +hc: {Cfg.is_on(c) == True{} : Bool}, +h: {Cfg.steps(k, fx, c) == Cfg.off{e, s, cs} : Cfg}) -> Ends(fx, c, e, s, cs, k):
  match k:
    case 0n:
      K.ff(Ends(fx, c, e, s, cs, 0n), Equal.trans(Bool, False{}, Cfg.is_on(c), True{}, Equal.sym(Bool, Cfg.is_on(c), False{}, Equal.cong(Cfg, Bool, d => Cfg.is_on(d), c, Cfg.off{e, s, cs}, h)), hc))
    case 1n++p:
      ends.if(Cfg.is_on(Cfg.step(fx, c)), p, fx, c, e, s, cs, {==}, hc, h, u => ends.go(p, fx, Cfg.step(fx, c), e, s, cs, u, h))

def ends.wide(-fx: Ex.Wasm.Fixed, -c: Cfg, -e: End, -s: Ex.Wasm.Store, -cs: List<&2, Nat>, +k: Nat, +a: Nat, h: Ends(fx, c, e, s, cs, k), g: {Nat.is_le(k, a) == True{} : Bool}) -> Ends(fx, c, e, s, cs, a):
  (+j, p) = h
  (q, r) = p
  (u, v) = q
  (j, ((u, K.le.trans(1n+j, k, a, v, g)), r))

# a run that gets to an end has a step that ends it
def ends(+fx: Ex.Wasm.Fixed, +c: Cfg, +e: End, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +a: Nat, +b: Nat, +hc: {Cfg.is_on(c) == True{} : Bool}, p: Goes(fx, c, Cfg.off{e, s, cs}, a, b)) -> Ends(fx, c, e, s, cs, a):
  (+k, h) = p
  (h1, h2) = h
  ends.wide(fx, c, e, s, cs, k, a, ends.go(k, fx, c, e, s, cs, hc, h1), K.le.trans(k, Nat.add(k, b), a, K.le.add(k, b), h2))

def step.last(j: Nat, -fx: Ex.Wasm.Fixed, -c: Cfg) -> {Cfg.steps(1n+j, fx, c) == Cfg.step(fx, Cfg.steps(j, fx, c)) : Cfg}:
  match j:
    case 0n:
      {==}
    case 1n+p:
      step.last(p, fx, Cfg.step(fx, c))

# with that much fuel, the model gives the end, and counts the steps
def done(+j: Nat, +fx: Ex.Wasm.Fixed, +c: Cfg, +e: End, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +hl: Long(j, fx, c), +h: {Cfg.steps(1n+j, fx, c) == Cfg.off{e, s, cs} : Cfg}, +f: Nat, +n: Nat) ->
  {resume(Nat.add(1n+j, f), n, fx, c) == End.call(e, s, cs, 1n+Nat.add(j, n)) : Wm.Wasm.Call}:
  %K.add.succ(j, f) : {resume(_, n, fx, c) == End.call(e, s, cs, 1n+Nat.add(j, n)) : Wm.Wasm.Call}
  Equal.trans(Wm.Wasm.Call, resume(Nat.add(j, 1n+f), n, fx, c), resume(1n+f, Nat.add(j, n), fx, Cfg.steps(j, fx, c)), End.call(e, s, cs, 1n+Nat.add(j, n)),
    go.steps(j, fx, c, hl, 1n+f, n),
    Equal.trans(Wm.Wasm.Call, resume(1n+f, Nat.add(j, n), fx, Cfg.steps(j, fx, c)), resume(f, 1n+Nat.add(j, n), fx, Cfg.step(fx, Cfg.steps(j, fx, c))), End.call(e, s, cs, 1n+Nat.add(j, n)),
      go.step(fx, Cfg.steps(j, fx, c), hl, f, Nat.add(j, n)),
      (%step.last(j, fx, c) : {resume(f, 1n+Nat.add(j, n), fx, _) == End.call(e, s, cs, 1n+Nat.add(j, n)) : Wm.Wasm.Call};
       %Equal.sym(Cfg, Cfg.steps(1n+j, fx, c), Cfg.off{e, s, cs}, h) : {resume(f, 1n+Nat.add(j, n), fx, _) == End.call(e, s, cs, 1n+Nat.add(j, n)) : Wm.Wasm.Call};
       {==}
       : {resume(f, 1n+Nat.add(j, n), fx, Cfg.step(fx, Cfg.steps(j, fx, c))) == End.call(e, s, cs, 1n+Nat.add(j, n)) : Wm.Wasm.Call})))
