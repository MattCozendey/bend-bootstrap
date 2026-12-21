# Frames
# ======
#
# A module whose functions fit a table of frames never makes the call stack
# hold more frames than the table gives its host's functions: on an engine
# that holds d frames at each call (Wasm.holds), Wasm.run gives what the
# granting run of grants.bend gives. The table tb gives each function the
# frames that a call of it needs, itself included; a function fits it when
# each call in its body is of a function that needs fewer.

import Base
import ../../Wasm/i32/impl.bend as Wa
import ../need_big.bend as PN
import ./grants.bend as Gr
import ./refusals.bend as Rf

# Fitting
# -------

def tb.at.if(zero: Bool, n: Nat, more: Unit -> Nat) -> Nat:
  match zero:
    case True{}:
      n
    case False{}:
      more(Unit{})

# the frames of the function of index t in the table, as Wasm.func.at finds
# it; none past the table
def tb.at(tb: List<&2, Nat>, +t: U32) -> Nat:
  match tb:
    case Nil{}:
      0n
    case Con{n, rest}:
      tb.at.if(U32.is_zero(t), n, u => tb.at(rest, U32.sub(t, 1)))

# the body of a function, when there is one
def body.of(mf: Maybe<&2, Wa.Wasm.Func>) -> List<&2, Wa.Wasm.Instr>:
  match mf:
    case None{}:
      Nil{}
    case Some{Wa.Wasm.Func{_, _, body}}:
      body

# each call in the instructions, their blocks' and loops' too, is of a
# function that needs at most e frames
def fits(+tb: List<&2, Nat>, +e: Nat, xs: List<&2, Wa.Wasm.Instr>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      match x:
        case Wa.Wasm.Instr.call{t}:
          Nat.is_le(tb.at(tb, t), e) && fits(tb, e, rest)
        case Wa.Wasm.Instr.block{_, body}:
          fits(tb, e, body) && fits(tb, e, rest)
        case Wa.Wasm.Instr.loop{_, body}:
          fits(tb, e, body) && fits(tb, e, rest)
        case _:
          fits(tb, e, rest)

def fits.loop(+tb: List<&2, Nat>, +e: Nat, lp: Maybe<&2, List<&2, Wa.Wasm.Instr>>) -> Bool:
  match lp:
    case None{}:
      True{}
    case Some{body}:
      fits(tb, e, body)

def fits.label(+tb: List<&2, Nat>, +e: Nat, l: Wa.Wasm.Label) -> Bool:
  match l:
    case Wa.Wasm.Label{_, lp, rest, _}:
      fits.loop(tb, e, lp) && fits(tb, e, rest)

def fits.labels(+tb: List<&2, Nat>, +e: Nat, ls: List<&2, Wa.Wasm.Label>) -> Bool:
  match ls:
    case Nil{}:
      True{}
    case Con{l, rest}:
      fits.label(tb, e, l) && fits.labels(tb, e, rest)

# the code of a running function, and of its labels
def fits.frame(+tb: List<&2, Nat>, +e: Nat, f: Wa.Wasm.Frame) -> Bool:
  match f:
    case Wa.Wasm.Frame{code, labels, _, _, _}:
      fits(tb, e, code) && fits.labels(tb, e, labels)

# a call stack, the top first, whose top frame may call functions that need
# e frames, the one under it e + 1, and so on
def fits.stack(+tb: List<&2, Nat>, frames: List<&2, Wa.Wasm.Frame>, +e: Nat) -> Bool:
  match frames:
    case Nil{}:
      True{}
    case Con{f, rest}:
      fits.frame(tb, e, f) && fits.stack(tb, rest, 1n+e)

# a function that needs n frames: n is at least 1, and its body's calls
# need at most n - 1
def valid.at(+tb: List<&2, Nat>, mf: Maybe<&2, Wa.Wasm.Func>, n: Nat) -> Bool:
  match mf:
    case None{}:
      True{}
    case Some{Wa.Wasm.Func{_, _, body}}:
      match n:
        case 0n:
          False{}
        case 1n+m:
          fits(tb, m, body)

# the functions fs need the frames ns of the table tb, in order
def valid.list(+tb: List<&2, Nat>, fs: List<&2, Wa.Wasm.Func>, ns: List<&2, Nat>) -> Bool:
  match fs ns:
    case Nil{} _:
      True{}
    case Con{f, rest} Nil{}:
      False{}
    case Con{f, rest} Con{n, nrest}:
      valid.at(tb, Some{f}, n) && valid.list(tb, rest, nrest)

# the function mf, when there is one, needs at most d frames
def entry.at(+tb: List<&2, Nat>, d: Nat, mf: Maybe<&2, Wa.Wasm.Func>) -> Bool:
  match d:
    case 0n:
      False{}
    case 1n+e:
      fits(tb, e, body.of(mf))

# the function exported as name needs at most d frames
def hosts.at(+tb: List<&2, Nat>, m: Wa.Wasm.Module, +d: Nat, +name: List<&2, Word(8n)>) -> Bool:
  match m:
    case Wa.Wasm.Module{_, +fs, _, +es, _}:
      entry.at(tb, d, Wa.Wasm.export.func(fs, es, name))

def hosts.funcs(+tb: List<&2, Nat>, m: Wa.Wasm.Module) -> Bool:
  match m:
    case Wa.Wasm.Module{_, fs, _, _, _}:
      valid.list(tb, fs, tb)

# the module's functions need the frames of tb, and the host's functions,
# alloc and run, at most d
def hosts(+tb: List<&2, Nat>, +m: Wa.Wasm.Module, +d: Nat) -> Bool:
  hosts.funcs(tb, m) && (hosts.at(tb, m, d, Wa.Wasm.name.alloc()) && hosts.at(tb, m, d, Wa.Wasm.name.run()))

def hosts.of(+tb: List<&2, Nat>, dm: Maybe<&2, Wa.Wasm.Module>, +d: Nat) -> Bool:
  match dm:
    case None{}:
      True{}
    case Some{m}:
      hosts(tb, m, d)

# Bools
# -----

def and.l(a: Bool, -b: Bool, h: PN.T(a && b)) -> PN.T(a):
  match a:
    case True{}:
      Unit{}
    case False{}:
      h

def and.r(a: Bool, -b: Bool, h: PN.T(a && b)) -> PN.T(b):
  match a:
    case True{}:
      h
    case False{}:
      Empty.absurd(PN.T(b), h)

def and.i(a: Bool, -b: Bool, ha: PN.T(a), hb: PN.T(b)) -> PN.T(a && b):
  match a:
    case True{}:
      hb
    case False{}:
      ha

# (a && b) && c, as a && (b && c)
def and.assoc(a: Bool, -b: Bool, -c: Bool, h: PN.T((a && b) && c)) -> PN.T(a && (b && c)):
  match a:
    case True{}:
      h
    case False{}:
      h

# (a && b) && c, as a && ((a && b) && c)
def and.dup(a: Bool, -b: Bool, -c: Bool, h: PN.T((a && b) && c)) -> PN.T(a && ((a && b) && c)):
  match a:
    case True{}:
      h
    case False{}:
      h

# (a && b) && c gives b && c
def and.tail(a: Bool, -b: Bool, -c: Bool, h: PN.T((a && b) && c)) -> PN.T(b && c):
  match a:
    case True{}:
      h
    case False{}:
      Empty.absurd(PN.T(b && c), h)

def and.true(a: Bool, h: PN.T(a)) -> PN.T(a && True{}):
  match a:
    case True{}:
      Unit{}
    case False{}:
      h

# Validity
# --------

def V.at.if(zero: Bool, +tb: List<&2, Nat>, +f: Wa.Wasm.Func, +rest: List<&2, Wa.Wasm.Func>, +n: Nat, +nrest: List<&2, Nat>, +t: U32,
  h1: PN.T(valid.at(tb, Some{f}, n)),
  ih: @+u: U32 -> PN.T(valid.at(tb, Wa.Wasm.func.at(rest, u), tb.at(nrest, u)))) ->
  PN.T(valid.at(tb, Wa.Wasm.func.at.if(zero, f, u => Wa.Wasm.func.at(rest, U32.sub(t, 1))),
    tb.at.if(zero, n, u => tb.at(nrest, U32.sub(t, 1))))):
  match zero:
    case True{}:
      h1
    case False{}:
      ih(U32.sub(t, 1))

# the function of index t of fs, of the frames ns, needs its frames
def V.at(+tb: List<&2, Nat>, fs: List<&2, Wa.Wasm.Func>, ns: List<&2, Nat>, +t: U32, +h: PN.T(valid.list(tb, fs, ns))) ->
  PN.T(valid.at(tb, Wa.Wasm.func.at(fs, t), tb.at(ns, t))):
  match fs ns:
    case Nil{} _:
      Unit{}
    case Con{+f, +rest} Nil{}:
      Empty.absurd(PN.T(valid.at(tb, Wa.Wasm.func.at(Con{f, rest}, t), tb.at(Nil{}, t))), h)
    case Con{+f, +rest} Con{+n, +nrest}:
      V.at.if(U32.is_zero(t), tb, f, rest, n, nrest, t,
        and.l(valid.at(tb, Some{f}, n), valid.list(tb, rest, nrest), h),
        u => V.at(tb, rest, nrest, u, and.r(valid.at(tb, Some{f}, n), valid.list(tb, rest, nrest), h)))

# Steps
# -----

def FS.call(+tb: List<&2, Nat>, e: Nat, callee: Wa.Wasm.Frame, caller: Wa.Wasm.Frame) -> Type:
  match e:
    case 0n:
      Empty
    case 1n+c:
      PN.T(fits.frame(tb, c, callee)) & PN.T(fits.frame(tb, 1n+c, caller))

# what a step keeps of fitting at e frames: its next frame fits as the frame
# did; a call needs e = 1 + c, its callee fits c, its caller e
def FS(+tb: List<&2, Nat>, +e: Nat, s: Wa.Wasm.Step) -> Type:
  match s:
    case Wa.Wasm.Step.next{f, _}:
      PN.T(fits.frame(tb, e, f))
    case Wa.Wasm.Step.call{callee, caller, _}:
      FS.call(tb, e, callee, caller)
    case Wa.Wasm.Step.done{_, _}:
      Unit
    case Wa.Wasm.Step.trap{_}:
      Unit

def fs.labels.drop(+tb: List<&2, Nat>, +e: Nat, ls: List<&2, Wa.Wasm.Label>, k: Nat, h: PN.T(fits.labels(tb, e, ls))) ->
  PN.T(fits.labels(tb, e, List.drop(&2, Wa.Wasm.Label, ls, k))):
  match ls k:
    case Nil{} _:
      Unit{}
    case Con{+l, +rest} 0n:
      h
    case Con{+l, +rest} 1n+j:
      fs.labels.drop(tb, e, rest, j, and.r(fits.label(tb, e, l), fits.labels(tb, e, rest), h))

def fs.end(+tb: List<&2, Nat>, +e: Nat, labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>,
  +locals: List<&2, U32>, +mem: Wa.Wasm.Memory, h: PN.T(fits.labels(tb, e, labels))) ->
  FS(tb, e, Wa.Wasm.step.end(labels, results, stack, locals, mem)):
  match labels:
    case Nil{}:
      Unit{}
    case Con{Wa.Wasm.Label{+n, +lp, +after, +ht}, +outer}:
      and.tail(fits.loop(tb, e, lp), fits(tb, e, after), fits.labels(tb, e, outer), h)

def fs.br.to(+tb: List<&2, Nat>, +e: Nat, +n: Nat, lp: Maybe<&2, List<&2, Wa.Wasm.Instr>>, +after: List<&2, Wa.Wasm.Instr>,
  +ht: Nat, +outer: List<&2, Wa.Wasm.Label>, +results: Nat, +kept: List<&2, U32>, +locals: List<&2, U32>, +mem: Wa.Wasm.Memory,
  h: PN.T((fits.loop(tb, e, lp) && fits(tb, e, after)) && fits.labels(tb, e, outer))) ->
  FS(tb, e, Wa.Wasm.step.br.to(n, lp, after, ht, outer, results, kept, locals, mem)):
  match lp:
    case None{}:
      h
    case Some{+body}:
      and.dup(fits(tb, e, body), fits(tb, e, after), fits.labels(tb, e, outer), h)

def fs.br(+tb: List<&2, Nat>, +e: Nat, ls: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>,
  +locals: List<&2, U32>, +mem: Wa.Wasm.Memory, h: PN.T(fits.labels(tb, e, ls))) ->
  FS(tb, e, Wa.Wasm.step.br(ls, results, stack, locals, mem)):
  match ls:
    case Nil{}:
      Unit{}
    case Con{Wa.Wasm.Label{+n, +lp, +after, +ht}, +outer}:
      fs.br.to(tb, e, n, lp, after, ht, outer, results,
        List.append(&2, U32, List.take(&2, U32, stack, n), List.drop(&2, U32, stack, Nat.sub(List.length(&2, U32, stack), ht))),
        locals, mem, h)

def fs.set(+tb: List<&2, Nat>, +e: Nat, +i: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  stack: List<&2, U32>, +locals: List<&2, U32>, +mem: Wa.Wasm.Memory, h: PN.T(fits(tb, e, rest) && fits.labels(tb, e, labels))) ->
  FS(tb, e, Wa.Wasm.step.set(i, rest, labels, results, stack, locals, mem)):
  match stack:
    case Con{v, s}:
      h
    case Nil{}:
      Unit{}

def fs.tee(+tb: List<&2, Nat>, +e: Nat, +i: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  stack: List<&2, U32>, +locals: List<&2, U32>, +mem: Wa.Wasm.Memory, h: PN.T(fits(tb, e, rest) && fits.labels(tb, e, labels))) ->
  FS(tb, e, Wa.Wasm.step.tee(i, rest, labels, results, stack, locals, mem)):
  match stack:
    case Con{v, s}:
      h
    case Nil{}:
      Unit{}

def fs.op(+tb: List<&2, Nat>, +e: Nat, +o: Wa.Wasm.Op, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  stack: List<&2, U32>, +locals: List<&2, U32>, +mem: Wa.Wasm.Memory, h: PN.T(fits(tb, e, rest) && fits.labels(tb, e, labels))) ->
  FS(tb, e, Wa.Wasm.step.op(o, rest, labels, results, stack, locals, mem)):
  match stack:
    case Con{b, Con{a, s}}:
      h
    case Con{b, Nil{}}:
      Unit{}
    case Nil{}:
      Unit{}

def fs.eqz(+tb: List<&2, Nat>, +e: Nat, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  stack: List<&2, U32>, +locals: List<&2, U32>, +mem: Wa.Wasm.Memory, h: PN.T(fits(tb, e, rest) && fits.labels(tb, e, labels))) ->
  FS(tb, e, Wa.Wasm.step.eqz(rest, labels, results, stack, locals, mem)):
  match stack:
    case Con{a, s}:
      h
    case Nil{}:
      Unit{}

def fs.peeked(+tb: List<&2, Nat>, +e: Nat, r: Wa.Wasm.Peek<U32>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +rest: List<&2, Wa.Wasm.Instr>,
  +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>, h: PN.T(fits(tb, e, rest) && fits.labels(tb, e, labels))) ->
  FS(tb, e, Wa.Wasm.step.peeked(r, p, lim, gs, rest, labels, results, s, locals)):
  match r:
    case Wa.Wasm.Peek{v, bytes}:
      h

def fs.loaded(+tb: List<&2, Nat>, +e: Nat, ok: Bool, +wide: Bool, +ea: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>,
  +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>, mem: Wa.Wasm.Memory, h: PN.T(fits(tb, e, rest) && fits.labels(tb, e, labels))) ->
  FS(tb, e, Wa.Wasm.step.loaded(ok, wide, ea, rest, labels, results, s, locals, mem)):
  match ok:
    case True{}:
      match mem:
        case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
          fs.peeked(tb, e, Wa.Wasm.load.of(wide, bytes, ea), p, lim, gs, rest, labels, results, s, locals, h)
    case False{}:
      Unit{}

def fs.load(+tb: List<&2, Nat>, +e: Nat, +o: U32, +w: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  stack: List<&2, U32>, +locals: List<&2, U32>, +mem: Wa.Wasm.Memory, h: PN.T(fits(tb, e, rest) && fits.labels(tb, e, labels))) ->
  FS(tb, e, Wa.Wasm.step.load(o, w, rest, labels, results, stack, locals, mem)):
  match stack:
    case Con{+a, +s}:
      match mem:
        case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
          fs.loaded(tb, e, Wa.Wasm.inside(p, a, o, w), U32.is_eq(w, 4), U32.add(a, o), rest, labels, results, s, locals,
            Wa.Wasm.Memory{p, lim, gs, bytes}, h)
    case Nil{}:
      Unit{}

def fs.stored(+tb: List<&2, Nat>, +e: Nat, ok: Bool, +wide: Bool, +ea: U32, +v: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>,
  +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>, mem: Wa.Wasm.Memory, h: PN.T(fits(tb, e, rest) && fits.labels(tb, e, labels))) ->
  FS(tb, e, Wa.Wasm.step.stored(ok, wide, ea, v, rest, labels, results, s, locals, mem)):
  match ok:
    case True{}:
      match mem:
        case Wa.Wasm.Memory{p, lim, gs, bytes}:
          h
    case False{}:
      Unit{}

def fs.store(+tb: List<&2, Nat>, +e: Nat, +o: U32, +w: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  stack: List<&2, U32>, +locals: List<&2, U32>, +mem: Wa.Wasm.Memory, h: PN.T(fits(tb, e, rest) && fits.labels(tb, e, labels))) ->
  FS(tb, e, Wa.Wasm.step.store(o, w, rest, labels, results, stack, locals, mem)):
  match stack:
    case Con{+v, Con{+a, +s}}:
      match mem:
        case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
          fs.stored(tb, e, Wa.Wasm.inside(p, a, o, w), U32.is_eq(w, 4), U32.add(a, o), v, rest, labels, results, s, locals,
            Wa.Wasm.Memory{p, lim, gs, bytes}, h)
    case Con{v, Nil{}}:
      Unit{}
    case Nil{}:
      Unit{}

def fs.size(+tb: List<&2, Nat>, +e: Nat, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +stack: List<&2, U32>, +locals: List<&2, U32>, mem: Wa.Wasm.Memory, h: PN.T(fits(tb, e, rest) && fits.labels(tb, e, labels))) ->
  FS(tb, e, Wa.Wasm.step.size(rest, labels, results, stack, locals, mem)):
  match mem:
    case Wa.Wasm.Memory{p, lim, gs, bytes}:
      h

def fs.grown(+tb: List<&2, Nat>, +e: Nat, ok: Bool, +p: U32, +n: U32, +lim: U32, +gs: List<&2, Bool>, +bytes: Wa.Wasm.Bytes, +rest: List<&2, Wa.Wasm.Instr>,
  +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>, h: PN.T(fits(tb, e, rest) && fits.labels(tb, e, labels))) ->
  FS(tb, e, Wa.Wasm.step.grown(ok, p, n, lim, gs, bytes, rest, labels, results, s, locals)):
  match ok:
    case True{}:
      h
    case False{}:
      h

def fs.within(+tb: List<&2, Nat>, +e: Nat, inn: Bool, +p: U32, +n: U32, +lim: U32, +gs: List<&2, Bool>, +bytes: Wa.Wasm.Bytes, +rest: List<&2, Wa.Wasm.Instr>,
  +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>, h: PN.T(fits(tb, e, rest) && fits.labels(tb, e, labels))) ->
  FS(tb, e, Wa.Wasm.step.within(inn, p, n, lim, gs, bytes, rest, labels, results, s, locals)):
  match inn:
    case True{}:
      fs.grown(tb, e, Wa.Wasm.grants(gs), p, n, lim, List.drop(&2, Bool, gs, 1n), bytes, rest, labels, results, s, locals, h)
    case False{}:
      fs.grown(tb, e, False{}, p, n, lim, gs, bytes, rest, labels, results, s, locals, h)

def fs.grow(+tb: List<&2, Nat>, +e: Nat, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  stack: List<&2, U32>, +locals: List<&2, U32>, +mem: Wa.Wasm.Memory, h: PN.T(fits(tb, e, rest) && fits.labels(tb, e, labels))) ->
  FS(tb, e, Wa.Wasm.step.grow(rest, labels, results, stack, locals, mem)):
  match stack:
    case Con{+d, +s}:
      match mem:
        case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
          fs.within(tb, e, U32.is_ge(U32.add(p, d), p) && U32.is_le(U32.add(p, d), lim), p, U32.add(p, d), lim, gs, bytes,
            rest, labels, results, s, locals, h)
    case Nil{}:
      Unit{}

def fs.br_if.if(+tb: List<&2, Nat>, +e: Nat, zero: Bool, +l: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +s: List<&2, U32>, +locals: List<&2, U32>, +mem: Wa.Wasm.Memory, h: PN.T(fits(tb, e, rest) && fits.labels(tb, e, labels))) ->
  FS(tb, e, Wa.Wasm.step.br_if.if(zero, l, rest, labels, results, s, locals, mem)):
  match zero:
    case True{}:
      h
    case False{}:
      fs.br(tb, e, List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), results, s, locals, mem,
        fs.labels.drop(tb, e, labels, U32.to_nat(l), and.r(fits(tb, e, rest), fits.labels(tb, e, labels), h)))

def fs.br_if(+tb: List<&2, Nat>, +e: Nat, +l: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  stack: List<&2, U32>, +locals: List<&2, U32>, +mem: Wa.Wasm.Memory, h: PN.T(fits(tb, e, rest) && fits.labels(tb, e, labels))) ->
  FS(tb, e, Wa.Wasm.step.br_if(l, rest, labels, results, stack, locals, mem)):
  match stack:
    case Con{+c, +s}:
      fs.br_if.if(tb, e, U32.is_zero(c), l, rest, labels, results, s, locals, mem, h)
    case Nil{}:
      Unit{}

def fs.br_table(+tb: List<&2, Nat>, +e: Nat, +ls: List<&2, U32>, +d: U32, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  stack: List<&2, U32>, +locals: List<&2, U32>, +mem: Wa.Wasm.Memory, h: PN.T(fits.labels(tb, e, labels))) ->
  FS(tb, e, Wa.Wasm.step.br_table(ls, d, labels, results, stack, locals, mem)):
  match stack:
    case Con{+i, +s}:
      fs.br(tb, e, List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(Wa.Wasm.br_table.target(ls, i, d))), results, s, locals, mem,
        fs.labels.drop(tb, e, labels, U32.to_nat(Wa.Wasm.br_table.target(ls, i, d)), h))
    case Nil{}:
      Unit{}

def fs.block(+tb: List<&2, Nat>, +e: Nat, t: Maybe<&2, Wa.Wasm.Type>, lp: Maybe<&2, List<&2, Wa.Wasm.Instr>>, +body: List<&2, Wa.Wasm.Instr>,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>,
  +locals: List<&2, U32>, +mem: Wa.Wasm.Memory,
  h: PN.T(fits(tb, e, body) && ((fits.loop(tb, e, lp) && fits(tb, e, rest)) && fits.labels(tb, e, labels)))) ->
  FS(tb, e, Wa.Wasm.step.block(t, lp, body, rest, labels, results, stack, locals, mem)):
  match t:
    case None{}:
      Unit{}
    case Some{Wa.Wasm.Type{+p, +q}}:
      match lp:
        case None{}:
          h
        case Some{+b}:
          h

# fitting at a frames' count holds at more frames
def fits.mono(+tb: List<&2, Nat>, +a: Nat, +b: Nat, xs: List<&2, Wa.Wasm.Instr>, +h: PN.T(fits(tb, a, xs)), +hab: PN.Le(a, b)) ->
  PN.T(fits(tb, b, xs)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{x, +rest}:
      match x:
        case Wa.Wasm.Instr.call{+t}:
          and.i(Nat.is_le(tb.at(tb, t), b), fits(tb, b, rest),
            PN.le_trans(tb.at(tb, t), a, b, and.l(Nat.is_le(tb.at(tb, t), a), fits(tb, a, rest), h), hab),
            fits.mono(tb, a, b, rest, and.r(Nat.is_le(tb.at(tb, t), a), fits(tb, a, rest), h), hab))
        case Wa.Wasm.Instr.block{+bt, +body}:
          and.i(fits(tb, b, body), fits(tb, b, rest),
            fits.mono(tb, a, b, body, and.l(fits(tb, a, body), fits(tb, a, rest), h), hab),
            fits.mono(tb, a, b, rest, and.r(fits(tb, a, body), fits(tb, a, rest), h), hab))
        case Wa.Wasm.Instr.loop{+bt, +body}:
          and.i(fits(tb, b, body), fits(tb, b, rest),
            fits.mono(tb, a, b, body, and.l(fits(tb, a, body), fits(tb, a, rest), h), hab),
            fits.mono(tb, a, b, rest, and.r(fits(tb, a, body), fits(tb, a, rest), h), hab))
        case Wa.Wasm.Instr.const{+n}:
          fits.mono(tb, a, b, rest, h, hab)
        case Wa.Wasm.Instr.local_get{+i}:
          fits.mono(tb, a, b, rest, h, hab)
        case Wa.Wasm.Instr.local_set{+i}:
          fits.mono(tb, a, b, rest, h, hab)
        case Wa.Wasm.Instr.local_tee{+i}:
          fits.mono(tb, a, b, rest, h, hab)
        case Wa.Wasm.Instr.op{+o}:
          fits.mono(tb, a, b, rest, h, hab)
        case Wa.Wasm.Instr.eqz{}:
          fits.mono(tb, a, b, rest, h, hab)
        case Wa.Wasm.Instr.load{+o}:
          fits.mono(tb, a, b, rest, h, hab)
        case Wa.Wasm.Instr.load8_u{+o}:
          fits.mono(tb, a, b, rest, h, hab)
        case Wa.Wasm.Instr.store{+o}:
          fits.mono(tb, a, b, rest, h, hab)
        case Wa.Wasm.Instr.store8{+o}:
          fits.mono(tb, a, b, rest, h, hab)
        case Wa.Wasm.Instr.memory_size{}:
          fits.mono(tb, a, b, rest, h, hab)
        case Wa.Wasm.Instr.memory_grow{}:
          fits.mono(tb, a, b, rest, h, hab)
        case Wa.Wasm.Instr.br{+l}:
          fits.mono(tb, a, b, rest, h, hab)
        case Wa.Wasm.Instr.br_if{+l}:
          fits.mono(tb, a, b, rest, h, hab)
        case Wa.Wasm.Instr.br_table{+tls, +tdef}:
          fits.mono(tb, a, b, rest, h, hab)

def fs.call.of(+tb: List<&2, Nat>, +c: Nat, t: Maybe<&2, Wa.Wasm.Type>, +n: Nat, +body: List<&2, Wa.Wasm.Instr>,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>,
  +locals: List<&2, U32>, +mem: Wa.Wasm.Memory, hb: PN.T(fits(tb, c, body)), h: PN.T(fits(tb, 1n+c, rest) && fits.labels(tb, 1n+c, labels))) ->
  FS(tb, 1n+c, Wa.Wasm.step.call.of(t, n, body, rest, labels, results, stack, locals, mem)):
  match t:
    case None{}:
      Unit{}
    case Some{Wa.Wasm.Type{+p, +q}}:
      (and.true(fits(tb, c, body), hb), h)

# a call of a function that needs at most e frames: e = 1 + c, and the
# callee's code fits c
def fs.call(+tb: List<&2, Nat>, +ts: List<&2, Wa.Wasm.Type>, mf: Maybe<&2, Wa.Wasm.Func>, n: Nat, e: Nat,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>,
  +locals: List<&2, U32>, +mem: Wa.Wasm.Memory, hv: PN.T(valid.at(tb, mf, n)), hn: PN.T(Nat.is_le(n, e)),
  h: PN.T(fits(tb, e, rest) && fits.labels(tb, e, labels))) ->
  FS(tb, e, Wa.Wasm.step.call(ts, mf, rest, labels, results, stack, locals, mem)):
  match mf:
    case None{}:
      Unit{}
    case Some{Wa.Wasm.Func{+tx, +k, +body}}:
      match n e:
        case 0n _:
          Empty.absurd(FS(tb, e, Wa.Wasm.step.call(ts, Some{Wa.Wasm.Func{tx, k, body}}, rest, labels, results, stack, locals, mem)), hv)
        case 1n+m 0n:
          Empty.absurd(FS(tb, 0n, Wa.Wasm.step.call(ts, Some{Wa.Wasm.Func{tx, k, body}}, rest, labels, results, stack, locals, mem)), hn)
        case 1n+(+m) 1n+(+c):
          fs.call.of(tb, c, Wa.Wasm.type.at(ts, tx), k, body, rest, labels, results, stack, locals, mem,
            fits.mono(tb, m, c, body, hv, hn), h)

# a step of the instruction x keeps fitting
def fs.instr(+tb: List<&2, Nat>, +fs: List<&2, Wa.Wasm.Func>, +e: Nat, +ts: List<&2, Wa.Wasm.Type>, x: Wa.Wasm.Instr,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +mem: Wa.Wasm.Memory, hl: PN.T(valid.list(tb, fs, tb)),
  +h: PN.T(fits(tb, e, Con{x, rest}) && fits.labels(tb, e, labels))) ->
  FS(tb, e, Wa.Wasm.step.instr(ts, fs, x, rest, labels, results, stack, locals, mem)):
  match x:
    case Wa.Wasm.Instr.const{+n}:
      h
    case Wa.Wasm.Instr.local_get{+i}:
      h
    case Wa.Wasm.Instr.local_set{+i}:
      fs.set(tb, e, i, rest, labels, results, stack, locals, mem, h)
    case Wa.Wasm.Instr.local_tee{+i}:
      fs.tee(tb, e, i, rest, labels, results, stack, locals, mem, h)
    case Wa.Wasm.Instr.op{+o}:
      fs.op(tb, e, o, rest, labels, results, stack, locals, mem, h)
    case Wa.Wasm.Instr.eqz{}:
      fs.eqz(tb, e, rest, labels, results, stack, locals, mem, h)
    case Wa.Wasm.Instr.load{+o}:
      fs.load(tb, e, o, 4, rest, labels, results, stack, locals, mem, h)
    case Wa.Wasm.Instr.load8_u{+o}:
      fs.load(tb, e, o, 1, rest, labels, results, stack, locals, mem, h)
    case Wa.Wasm.Instr.store{+o}:
      fs.store(tb, e, o, 4, rest, labels, results, stack, locals, mem, h)
    case Wa.Wasm.Instr.store8{+o}:
      fs.store(tb, e, o, 1, rest, labels, results, stack, locals, mem, h)
    case Wa.Wasm.Instr.memory_size{}:
      fs.size(tb, e, rest, labels, results, stack, locals, mem, h)
    case Wa.Wasm.Instr.memory_grow{}:
      fs.grow(tb, e, rest, labels, results, stack, locals, mem, h)
    case Wa.Wasm.Instr.block{+bt, +body}:
      fs.block(tb, e, Wa.Wasm.blocktype(ts, bt), None{}, body, rest, labels, results, stack, locals, mem,
        and.assoc(fits(tb, e, body), fits(tb, e, rest), fits.labels(tb, e, labels), h))
    case Wa.Wasm.Instr.loop{+bt, +body}:
      fs.block(tb, e, Wa.Wasm.blocktype(ts, bt), Some{body}, body, rest, labels, results, stack, locals, mem,
        and.dup(fits(tb, e, body), fits(tb, e, rest), fits.labels(tb, e, labels), h))
    case Wa.Wasm.Instr.br{+l}:
      fs.br(tb, e, List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), results, stack, locals, mem,
        fs.labels.drop(tb, e, labels, U32.to_nat(l), and.r(fits(tb, e, rest), fits.labels(tb, e, labels), h)))
    case Wa.Wasm.Instr.br_if{+l}:
      fs.br_if(tb, e, l, rest, labels, results, stack, locals, mem, h)
    case Wa.Wasm.Instr.br_table{+tls, +tdef}:
      fs.br_table(tb, e, tls, tdef, labels, results, stack, locals, mem, and.r(fits(tb, e, rest), fits.labels(tb, e, labels), h))
    case Wa.Wasm.Instr.call{+t}:
      fs.call(tb, ts, Wa.Wasm.func.at(fs, t), tb.at(tb, t), e, rest, labels, results, stack, locals, mem, V.at(tb, fs, tb, t, hl),
        and.l(Nat.is_le(tb.at(tb, t), e), fits(tb, e, rest),
          and.l(Nat.is_le(tb.at(tb, t), e) && fits(tb, e, rest), fits.labels(tb, e, labels), h)),
        and.tail(Nat.is_le(tb.at(tb, t), e), fits(tb, e, rest), fits.labels(tb, e, labels), h))

# a step of a running function keeps fitting
def fs.step(+tb: List<&2, Nat>, +fs: List<&2, Wa.Wasm.Func>, +e: Nat, +ts: List<&2, Wa.Wasm.Type>, f: Wa.Wasm.Frame,
  +mem: Wa.Wasm.Memory, hl: PN.T(valid.list(tb, fs, tb)), h: PN.T(fits.frame(tb, e, f))) -> FS(tb, e, Wa.Wasm.step(ts, fs, f, mem)):
  match f:
    case Wa.Wasm.Frame{code, +labels, +results, +stack, +locals}:
      match code:
        case Nil{}:
          fs.end(tb, e, labels, results, stack, locals, mem, h)
        case Con{+x, +rest}:
          fs.instr(tb, fs, e, ts, x, rest, labels, results, stack, locals, mem, hl, h)

# Holding
# -------

# an engine that holds d frames at each call grants a call after which the
# stack holds k <= d frames
def holds.grants(cs: List<&2, Nat>, +k: Nat, +d: Nat, hh: PN.T(Wa.Wasm.holds(cs, d)), hk: PN.Le(k, d)) ->
  PN.T(Wa.Wasm.grants.call(cs, k)):
  match cs:
    case Nil{}:
      Unit{}
    case Con{+n, +rest}:
      PN.le_trans(k, d, n, hk, and.l(Nat.is_le(d, n), Wa.Wasm.holds(rest, d), hh))

# and it holds them at each of the calls after
def holds.drop(cs: List<&2, Nat>, +d: Nat, hh: PN.T(Wa.Wasm.holds(cs, d))) ->
  PN.T(Wa.Wasm.holds(List.drop(&2, Nat, cs, 1n), d)):
  match cs:
    case Nil{}:
      Unit{}
    case Con{+n, rest}:
      match rest:
        case Nil{}:
          Unit{}
        case Con{+n2, +rest2}:
          and.r(Nat.is_le(d, n), Wa.Wasm.holds(Con{n2, rest2}, d), hh)

# an engine that holds a frames at each call holds b <= a
def holds.mono(cs: List<&2, Nat>, +a: Nat, +b: Nat, +hab: PN.Le(b, a), +h: PN.T(Wa.Wasm.holds(cs, a))) ->
  PN.T(Wa.Wasm.holds(cs, b)):
  match cs:
    case Nil{}:
      Unit{}
    case Con{+n, +rest}:
      and.i(Nat.is_le(b, n), Wa.Wasm.holds(rest, b),
        PN.le_trans(b, a, n, hab, and.l(Nat.is_le(a, n), Wa.Wasm.holds(rest, a), h)),
        holds.mono(rest, a, b, hab, and.r(Nat.is_le(a, n), Wa.Wasm.holds(rest, a), h)))

# Calls
# -----

def rc.ok(c: Wa.Wasm.Call) -> Type:
  match c:
    case Wa.Wasm.Call.out_of_stack{}:
      Empty
    case _:
      Unit

# the engine's answers that the call c leaves hold d frames at each call
def rc.held(c: Wa.Wasm.Call, +d: Nat) -> Type:
  match c:
    case Wa.Wasm.Call.done{_, _, cs, _}:
      PN.T(Wa.Wasm.holds(cs, d))
    case Wa.Wasm.Call.trap{_, cs}:
      PN.T(Wa.Wasm.holds(cs, d))
    case _:
      Unit

# the call c does not refuse a call, ends as y, and leaves answers that hold
# d frames
def RE(c: Wa.Wasm.Call, y: Gr.Wasm.Call, +d: Nat) -> Type:
  {Rf.rc.erase(c) == y : Gr.Wasm.Call} & (rc.ok(c) & rc.held(c, d))

def rc.ok.plus(c: Wa.Wasm.Call, +d: Nat, h: rc.ok(c) & rc.held(c, d)) -> rc.ok(Wa.Wasm.call.plus(c)) & rc.held(Wa.Wasm.call.plus(c), d):
  match c:
    case Wa.Wasm.Call.done{rs, m, cs, n}:
      h
    case Wa.Wasm.Call.trap{m, cs}:
      h
    case Wa.Wasm.Call.out_of_stack{}:
      h
    case Wa.Wasm.Call.not_done{}:
      h

def re.plus(+c: Wa.Wasm.Call, +y: Gr.Wasm.Call, +d: Nat, r: RE(c, y, d)) -> RE(Wa.Wasm.call.plus(c), Gr.Wasm.call.plus(y), d):
  (e, ok) = r
  (Equal.trans(Gr.Wasm.Call, Rf.rc.erase(Wa.Wasm.call.plus(c)), Gr.Wasm.call.plus(Rf.rc.erase(c)), Gr.Wasm.call.plus(y),
    Rf.rc.erase.plus(c), Equal.cong(Gr.Wasm.Call, Gr.Wasm.Call, z => Gr.Wasm.call.plus(z), Rf.rc.erase(c), y, e)),
   rc.ok.plus(c, d, ok))

# a pushed call that the engine grants goes on as the granting call
def re.pushed(ok: Bool, +F: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +fs: List<&2, Wa.Wasm.Frame>,
  +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +d: Nat, hok: PN.T(ok),
  r: RE(Wa.Wasm.call.go(F, ts, fns, fs, m, cs), Gr.Wasm.call.go(F, ts, fns, fs, m), d)) ->
  RE(Wa.Wasm.call.pushed(ok, fs, m, cs, fs2 => m2 => c2 => Wa.Wasm.call.go(F, ts, fns, fs2, m2, c2)), Gr.Wasm.call.go(F, ts, fns, fs, m), d):
  match ok:
    case True{}:
      r
    case False{}:
      Empty.absurd(RE(Wa.Wasm.Call.out_of_stack{}, Gr.Wasm.call.go(F, ts, fns, fs, m), d), hok)

# the induction hypothesis of re.go: a stack that fits, under an engine
# that holds d frames, of e + the frames' count = d
def RE.ih(+F: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +tb: List<&2, Nat>, +d: Nat) -> Type:
  @fs2: List<&2, Wa.Wasm.Frame> -> @m2: Wa.Wasm.Memory -> @c2: List<&2, Nat> -> @+e2: Nat ->
    PN.T(fits.stack(tb, fs2, e2)) -> {Nat.add(e2, List.length(&2, Wa.Wasm.Frame, fs2)) == d : Nat} ->
    PN.T(Wa.Wasm.holds(c2, d)) ->
    RE(Wa.Wasm.call.go(F, ts, fns, fs2, m2, c2), Gr.Wasm.call.go(F, ts, fns, fs2, m2), d)

def re.ret(+F: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +tb: List<&2, Nat>, +d: Nat, +e: Nat, +rs: List<&2, U32>,
  callers: List<&2, Wa.Wasm.Frame>, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>,
  hc: PN.T(fits.stack(tb, callers, 1n+e)),
  hn: {Nat.add(e, 1n+List.length(&2, Wa.Wasm.Frame, callers)) == d : Nat},
  +hh: PN.T(Wa.Wasm.holds(cs, d)), +hl: PN.T(valid.list(tb, fns, tb)), ih: RE.ih(F, ts, fns, tb, d)) ->
  RE(Wa.Wasm.call.return(rs, callers, m, cs, fs2 => m2 => c2 => Wa.Wasm.call.go(F, ts, fns, fs2, m2, c2)),
    Gr.Wasm.call.return(rs, callers, m, fs2 => m2 => Gr.Wasm.call.go(F, ts, fns, fs2, m2)), d):
  match callers:
    case Nil{}:
      ({==}, (Unit{}, hh))
    case Con{Wa.Wasm.Frame{+code, +ls, +res, +stk, +loc}, +rest}:
      +fr : List<&2, Wa.Wasm.Frame> = Con{Wa.Wasm.Frame{code, ls, res, List.append(&2, U32, List.reverse(&2, U32, rs), stk), loc}, rest}
      re.plus(Wa.Wasm.call.go(F, ts, fns, fr, m, cs), Gr.Wasm.call.go(F, ts, fns, fr, m), d,
        ih(fr, m, cs, 1n+e, hc,
          Equal.trans(Nat, 1n+Nat.add(e, 1n+List.length(&2, Wa.Wasm.Frame, rest)), Nat.add(e, 2n+List.length(&2, Wa.Wasm.Frame, rest)), d,
            Equal.sym(Nat, Nat.add(e, 2n+List.length(&2, Wa.Wasm.Frame, rest)), 1n+Nat.add(e, 1n+List.length(&2, Wa.Wasm.Frame, rest)),
              PN.add_succ_r(e, 1n+List.length(&2, Wa.Wasm.Frame, rest))), hn),
          hh))

def re.call(+F: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +tb: List<&2, Nat>, +d: Nat, e: Nat,
  +callee: Wa.Wasm.Frame, +caller: Wa.Wasm.Frame, +callers: List<&2, Wa.Wasm.Frame>, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>,
  q: FS.call(tb, e, callee, caller),
  hc: PN.T(fits.stack(tb, callers, 1n+e)),
  hn: {Nat.add(e, 1n+List.length(&2, Wa.Wasm.Frame, callers)) == d : Nat},
  +hh: PN.T(Wa.Wasm.holds(cs, d)), +hl: PN.T(valid.list(tb, fns, tb)), ih: RE.ih(F, ts, fns, tb, d)) ->
  RE(Wa.Wasm.call.plus(Wa.Wasm.call.pushed(Wa.Wasm.grants.call(cs, 2n+List.length(&2, Wa.Wasm.Frame, callers)),
      Con{callee, Con{caller, callers}}, m, List.drop(&2, Nat, cs, 1n), fs2 => m2 => c2 => Wa.Wasm.call.go(F, ts, fns, fs2, m2, c2))),
    Gr.Wasm.call.plus(Gr.Wasm.call.go(F, ts, fns, Con{callee, Con{caller, callers}}, m)), d):
  match e:
    case 0n:
      Empty.absurd(RE(Wa.Wasm.call.plus(Wa.Wasm.call.pushed(Wa.Wasm.grants.call(cs, 2n+List.length(&2, Wa.Wasm.Frame, callers)),
          Con{callee, Con{caller, callers}}, m, List.drop(&2, Nat, cs, 1n), fs2 => m2 => c2 => Wa.Wasm.call.go(F, ts, fns, fs2, m2, c2))),
        Gr.Wasm.call.plus(Gr.Wasm.call.go(F, ts, fns, Con{callee, Con{caller, callers}}, m)), d), q)
    case 1n+(+c):
      (hce, hcr) = q
      +L = List.length(&2, Wa.Wasm.Frame, callers)
      +fr : List<&2, Wa.Wasm.Frame> = Con{callee, Con{caller, callers}}
      +hn2 : {Nat.add(c, 2n+L) == d : Nat} =
        Equal.trans(Nat, Nat.add(c, 2n+L), 1n+Nat.add(c, 1n+L), d, PN.add_succ_r(c, 1n+L), hn)
      +hk : PN.Le(2n+L, d) = PN.le_rw_r(2n+L, Nat.add(c, 2n+L), d, hn2, PN.le_add_l(c, 2n+L))
      re.plus(
        Wa.Wasm.call.pushed(Wa.Wasm.grants.call(cs, 2n+L), fr, m, List.drop(&2, Nat, cs, 1n),
          fs2 => m2 => c2 => Wa.Wasm.call.go(F, ts, fns, fs2, m2, c2)),
        Gr.Wasm.call.go(F, ts, fns, fr, m), d,
        re.pushed(Wa.Wasm.grants.call(cs, 2n+L), F, ts, fns, fr, m, List.drop(&2, Nat, cs, 1n), d,
          holds.grants(cs, 2n+L, d, hh, hk),
          ih(fr, m, List.drop(&2, Nat, cs, 1n), c, and.i(fits.frame(tb, c, callee), fits.stack(tb, Con{caller, callers}, 1n+c),
            hce, and.i(fits.frame(tb, 1n+c, caller), fits.stack(tb, callers, 2n+c), hcr, hc)),
            hn2, holds.drop(cs, d, hh))))

def re.stepped(+F: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +tb: List<&2, Nat>, +d: Nat, +e: Nat, s: Wa.Wasm.Step,
  +callers: List<&2, Wa.Wasm.Frame>, +cs: List<&2, Nat>,
  q: FS(tb, e, s), hc: PN.T(fits.stack(tb, callers, 1n+e)),
  hn: {Nat.add(e, 1n+List.length(&2, Wa.Wasm.Frame, callers)) == d : Nat},
  hh: PN.T(Wa.Wasm.holds(cs, d)), +hl: PN.T(valid.list(tb, fns, tb)), ih: RE.ih(F, ts, fns, tb, d)) ->
  RE(Wa.Wasm.call.stepped(s, callers, cs, fs2 => m2 => c2 => Wa.Wasm.call.go(F, ts, fns, fs2, m2, c2)),
    Gr.Wasm.call.stepped(s, callers, fs2 => m2 => Gr.Wasm.call.go(F, ts, fns, fs2, m2)), d):
  match s:
    case Wa.Wasm.Step.next{+g, +m}:
      re.plus(Wa.Wasm.call.go(F, ts, fns, Con{g, callers}, m, cs), Gr.Wasm.call.go(F, ts, fns, Con{g, callers}, m), d,
        ih(Con{g, callers}, m, cs, e, and.i(fits.frame(tb, e, g), fits.stack(tb, callers, 1n+e), q, hc), hn, hh))
    case Wa.Wasm.Step.call{+callee, +caller, +m}:
      re.call(F, ts, fns, tb, d, e, callee, caller, callers, m, cs, q, hc, hn, hh, hl, ih)
    case Wa.Wasm.Step.done{+rs, +m}:
      re.ret(F, ts, fns, tb, d, e, rs, callers, m, cs, hc, hn, hh, hl, ih)
    case Wa.Wasm.Step.trap{m}:
      ({==}, (Unit{}, hh))

# a running call stack that fits, on an engine that holds d frames, of e +
# the frames' count = d, never has a call refused, and ends as the granting one
def re.go(+F: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +tb: List<&2, Nat>, +d: Nat, fs: List<&2, Wa.Wasm.Frame>,
  +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +e: Nat,
  +hs: PN.T(fits.stack(tb, fs, e)), hn: {Nat.add(e, List.length(&2, Wa.Wasm.Frame, fs)) == d : Nat},
  +hh: PN.T(Wa.Wasm.holds(cs, d)), +hl: PN.T(valid.list(tb, fns, tb))) ->
  RE(Wa.Wasm.call.go(F, ts, fns, fs, m, cs), Gr.Wasm.call.go(F, ts, fns, fs, m), d):
  match F:
    case 0n:
      ({==}, (Unit{}, Unit{}))
    case 1n+k:
      match fs:
        case Nil{}:
          ({==}, (Unit{}, hh))
        case Con{+f, +callers}:
          re.stepped(k, ts, fns, tb, d, e, Wa.Wasm.step(ts, fns, f, m), callers, cs,
            fs.step(tb, fns, e, ts, f, m, hl, and.l(fits.frame(tb, e, f), fits.stack(tb, callers, 1n+e), hs)),
            and.r(fits.frame(tb, e, f), fits.stack(tb, callers, 1n+e), hs), hn, hh, hl,
            fs2 => m2 => c2 => e2 => hs2 => hn2 => hh2 => re.go(k, ts, fns, tb, d, fs2, m2, c2, e2, hs2, hn2, hh2, hl))

def re.callf(+F: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +tb: List<&2, Nat>, +q: Nat, func: Wa.Wasm.Func,
  +args: List<&2, U32>, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, d: Nat,
  hn: PN.T(entry.at(tb, d, Some{func})), +hh: PN.T(Wa.Wasm.holds(cs, d)), +hl: PN.T(valid.list(tb, fns, tb))) ->
  RE(Wa.Wasm.call(F, ts, fns, q, func, args, m, cs), Gr.Wasm.call(F, ts, fns, q, func, args, m), d):
  match func:
    case Wa.Wasm.Func{x, +n, +body}:
      match d:
        case 0n:
          Empty.absurd(RE(Wa.Wasm.call(F, ts, fns, q, Wa.Wasm.Func{x, n, body}, args, m, cs),
            Gr.Wasm.call(F, ts, fns, q, Wa.Wasm.Func{x, n, body}, args, m), 0n), hn)
        case 1n+(+e):
          +fr : List<&2, Wa.Wasm.Frame> = [Wa.Wasm.Frame{body, Nil{}, q, Nil{}, List.append(&2, U32, args, List.replicate(U32, n, 0))}]
          re.pushed(Wa.Wasm.grants.call(cs, 1n), F, ts, fns, fr, m, List.drop(&2, Nat, cs, 1n), 1n+e,
            holds.grants(cs, 1n, 1n+e, hh, PN.le_zero(e)),
            re.go(F, ts, fns, tb, 1n+e, fr, m, List.drop(&2, Nat, cs, 1n), e,
              and.true(fits(tb, e, body) && True{}, and.true(fits(tb, e, body), hn)),
              Equal.trans(Nat, Nat.add(e, 1n), 1n+Nat.add(e, 0n), 1n+e, PN.add_succ_r(e, 0n),
                Equal.cong(Nat, Nat, z => 1n+z, Nat.add(e, 0n), e, PN.add_zero(e))),
              holds.drop(cs, 1n+e, hh), hl))

# Invocations
# -----------

def ri.ok(r: Wa.Wasm.Invoked) -> Type:
  match r:
    case Wa.Wasm.Invoked.out_of_stack{}:
      Empty
    case _:
      Unit

def ri.held(r: Wa.Wasm.Invoked, +d: Nat, -mod: Wa.Wasm.Module) -> Type:
  match r:
    case Wa.Wasm.Invoked.values{_, Wa.Wasm.Instance{m, _, cs}, _}:
      {m == mod : Wa.Wasm.Module} & PN.T(Wa.Wasm.holds(cs, d))
    case Wa.Wasm.Invoked.trap{Wa.Wasm.Instance{_, _, cs}}:
      PN.T(Wa.Wasm.holds(cs, d))
    case _:
      Unit

# the invocation r of the module mod does not refuse a call, ends as s, and
# leaves the module and answers that hold d frames
def RI(r: Wa.Wasm.Invoked, s: Gr.Wasm.Invoked, +d: Nat, -mod: Wa.Wasm.Module) -> Type:
  {Rf.ri.erase(r) == s : Gr.Wasm.Invoked} & (ri.ok(r) & ri.held(r, d, mod))

def ri.ok.invoked(c: Wa.Wasm.Call, +mod: Wa.Wasm.Module, +d: Nat, h: rc.ok(c) & rc.held(c, d)) ->
  ri.ok(Wa.Wasm.invoked(c, mod)) & ri.held(Wa.Wasm.invoked(c, mod), d, mod):
  match c:
    case Wa.Wasm.Call.done{rs, m, cs, n}:
      (ok, hh) = h
      (ok, ({==}, hh))
    case Wa.Wasm.Call.trap{m, cs}:
      h
    case Wa.Wasm.Call.out_of_stack{}:
      h
    case Wa.Wasm.Call.not_done{}:
      h

def ri.invoked(+c: Wa.Wasm.Call, +y: Gr.Wasm.Call, +mod: Wa.Wasm.Module, +d: Nat, r: RE(c, y, d)) ->
  RI(Wa.Wasm.invoked(c, mod), Gr.Wasm.invoked(y, mod), d, mod):
  (e, ok) = r
  (Equal.trans(Gr.Wasm.Invoked, Rf.ri.erase(Wa.Wasm.invoked(c, mod)), Gr.Wasm.invoked(Rf.rc.erase(c), mod), Gr.Wasm.invoked(y, mod),
    Rf.ri.erase.invoked(c, mod), Equal.cong(Gr.Wasm.Call, Gr.Wasm.Invoked, z => Gr.Wasm.invoked(z, mod), Rf.rc.erase(c), y, e)),
   ri.ok.invoked(c, mod, d, ok))

def ri.arity(ok: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +q: Nat, +f: Wa.Wasm.Func, +F: Nat,
  +args: List<&2, U32>, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +mod: Wa.Wasm.Module, +tb: List<&2, Nat>, +d: Nat,
  hn: PN.T(entry.at(tb, d, Some{f})), hh: PN.T(Wa.Wasm.holds(cs, d)),
  +hl: PN.T(valid.list(tb, fns, tb))) ->
  RI(Wa.Wasm.invoke.arity(ok, ts, fns, q, f, F, args, m, cs, mod), Gr.Wasm.invoke.arity(ok, ts, fns, q, f, F, args, m, mod), d, mod):
  match ok:
    case True{}:
      ri.invoked(Wa.Wasm.call(F, ts, fns, q, f, args, m, cs), Gr.Wasm.call(F, ts, fns, q, f, args, m), mod, d,
        re.callf(F, ts, fns, tb, q, f, args, m, cs, d, hn, hh, hl))
    case False{}:
      ({==}, (Unit{}, Unit{}))

def ri.typed(t: Maybe<&2, Wa.Wasm.Type>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +f: Wa.Wasm.Func, +F: Nat,
  +args: List<&2, U32>, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +mod: Wa.Wasm.Module, +tb: List<&2, Nat>, +d: Nat,
  hn: PN.T(entry.at(tb, d, Some{f})), hh: PN.T(Wa.Wasm.holds(cs, d)),
  +hl: PN.T(valid.list(tb, fns, tb))) ->
  RI(Wa.Wasm.invoke.typed(t, ts, fns, f, F, args, m, cs, mod), Gr.Wasm.invoke.typed(t, ts, fns, f, F, args, m, mod), d, mod):
  match t:
    case None{}:
      ({==}, (Unit{}, Unit{}))
    case Some{Wa.Wasm.Type{+p, +q}}:
      ri.arity(Nat.is_eq(p, List.length(&2, U32, args)), ts, fns, q, f, F, args, m, cs, mod, tb, d, hn, hh, hl)

def ri.found(mf: Maybe<&2, Wa.Wasm.Func>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +F: Nat,
  +args: List<&2, U32>, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +mod: Wa.Wasm.Module, +tb: List<&2, Nat>, +d: Nat,
  hn: PN.T(entry.at(tb, d, mf)), hh: PN.T(Wa.Wasm.holds(cs, d)),
  +hl: PN.T(valid.list(tb, fns, tb))) ->
  RI(Wa.Wasm.invoke.found(mf, ts, fns, F, args, m, cs, mod), Gr.Wasm.invoke.found(mf, ts, fns, F, args, m, mod), d, mod):
  match mf:
    case None{}:
      ({==}, (Unit{}, Unit{}))
    case Some{Wa.Wasm.Func{+x, +n, +body}}:
      ri.typed(Wa.Wasm.type.at(ts, x), ts, fns, Wa.Wasm.Func{x, n, body}, F, args, m, cs, mod, tb, d, hn, hh, hl)

# an invocation of a function that fits d frames, on an engine that holds d
# frames, never has a call refused, and ends as the granting one
def ri.invoke(+F: Nat, mod: Wa.Wasm.Module, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +name: List<&2, Word(8n)>,
  +args: List<&2, U32>, +tb: List<&2, Nat>, +d: Nat, hf: PN.T(hosts.funcs(tb, mod)), hn: PN.T(hosts.at(tb, mod, d, name)),
  hh: PN.T(Wa.Wasm.holds(cs, d))) ->
  RI(Wa.Wasm.invoke(F, Wa.Wasm.Instance{mod, m, cs}, name, args), Gr.Wasm.invoke(F, Gr.Wasm.Instance{mod, m}, name, args), d, mod):
  match mod:
    case Wa.Wasm.Module{+ts, +fns, +memory, +es, +seg}:
      ri.found(Wa.Wasm.export.func(fns, es, name), ts, fns, F, args, m, cs, Wa.Wasm.Module{ts, fns, memory, es, seg}, tb, d, hn, hh, hf)

def hosts.funcs.of(+tb: List<&2, Nat>, +m: Wa.Wasm.Module, +d: Nat, h: PN.T(hosts(tb, m, d))) -> PN.T(hosts.funcs(tb, m)):
  and.l(hosts.funcs(tb, m), hosts.at(tb, m, d, Wa.Wasm.name.alloc()) && hosts.at(tb, m, d, Wa.Wasm.name.run()), h)

def hosts.alloc.of(+tb: List<&2, Nat>, +m: Wa.Wasm.Module, +d: Nat, h: PN.T(hosts(tb, m, d))) ->
  PN.T(hosts.at(tb, m, d, Wa.Wasm.name.alloc())):
  and.l(hosts.at(tb, m, d, Wa.Wasm.name.alloc()), hosts.at(tb, m, d, Wa.Wasm.name.run()),
    and.r(hosts.funcs(tb, m), hosts.at(tb, m, d, Wa.Wasm.name.alloc()) && hosts.at(tb, m, d, Wa.Wasm.name.run()), h))

def hosts.run.of(+tb: List<&2, Nat>, +m: Wa.Wasm.Module, +d: Nat, h: PN.T(hosts(tb, m, d))) ->
  PN.T(hosts.at(tb, m, d, Wa.Wasm.name.run())):
  and.r(hosts.at(tb, m, d, Wa.Wasm.name.alloc()), hosts.at(tb, m, d, Wa.Wasm.name.run()),
    and.r(hosts.funcs(tb, m), hosts.at(tb, m, d, Wa.Wasm.name.alloc()) && hosts.at(tb, m, d, Wa.Wasm.name.run()), h))

# Host
# ----

def ro.ran.erase(r: Wa.Wasm.Invoked, ok: ri.ok(r)) -> {Wa.Wasm.run.ran(r) == Gr.Wasm.run.ran(Rf.ri.erase(r)) : Wa.Wasm.Outcome}:
  match r:
    case Wa.Wasm.Invoked.values{Con{s, rest}, Wa.Wasm.Instance{mod, mem, cs}, n}:
      {==}
    case Wa.Wasm.Invoked.values{Nil{}, Wa.Wasm.Instance{mod, mem, cs}, n}:
      {==}
    case Wa.Wasm.Invoked.trap{Wa.Wasm.Instance{mod, mem, cs}}:
      {==}
    case Wa.Wasm.Invoked.out_of_stack{}:
      Empty.absurd({Wa.Wasm.Outcome.out_of_stack{} == Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome}, ok)
    case Wa.Wasm.Invoked.not_done{}:
      {==}
    case Wa.Wasm.Invoked.unsupported{}:
      {==}

def ro.ran(+r: Wa.Wasm.Invoked, +s: Gr.Wasm.Invoked, +d: Nat, -mod: Wa.Wasm.Module, q: RI(r, s, d, mod)) -> {Wa.Wasm.run.ran(r) == Gr.Wasm.run.ran(s) : Wa.Wasm.Outcome}:
  (e, (ok, _)) = q
  %e : {Wa.Wasm.run.ran(r) == Gr.Wasm.run.ran(_) : Wa.Wasm.Outcome}
  ro.ran.erase(r, ok)

def ro.written(ok: Bool, +F: Nat, +mod: Wa.Wasm.Module, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +a: U32, +n: U32, +tb: List<&2, Nat>, +d: Nat,
  +hs: PN.T(hosts(tb, mod, d)), hh: PN.T(Wa.Wasm.holds(cs, d))) ->
  {Wa.Wasm.run.written(ok, F, Wa.Wasm.Instance{mod, m, cs}, a, n) == Gr.Wasm.run.written(ok, F, Gr.Wasm.Instance{mod, m}, a, n) : Wa.Wasm.Outcome}:
  match ok:
    case True{}:
      ro.ran(Wa.Wasm.invoke(F, Wa.Wasm.Instance{mod, m, cs}, Wa.Wasm.name.run(), [a, n]),
        Gr.Wasm.invoke(F, Gr.Wasm.Instance{mod, m}, Wa.Wasm.name.run(), [a, n]), d, mod,
        ri.invoke(F, mod, m, cs, Wa.Wasm.name.run(), [a, n], tb, d, hosts.funcs.of(tb, mod, d, hs), hosts.run.of(tb, mod, d, hs), hh))
    case False{}:
      {==}

def ro.input(+F: Nat, +mod: Wa.Wasm.Module, m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +a: U32, +n: U32, +i: List<&2, Word(8n)>, +tb: List<&2, Nat>, +d: Nat,
  +hs: PN.T(hosts(tb, mod, d)), hh: PN.T(Wa.Wasm.holds(cs, d))) ->
  {Wa.Wasm.run.input(F, Wa.Wasm.Instance{mod, m, cs}, a, n, i) == Gr.Wasm.run.input(F, Gr.Wasm.Instance{mod, m}, a, n, i) : Wa.Wasm.Outcome}:
  match m:
    case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
      ro.written(Wa.Wasm.fits(p, a, n), F, mod, Wa.Wasm.Memory{p, lim, gs, Wa.Wasm.write.bytes(i, a, bytes)}, cs, a, n, tb, d, hs, hh)

def ro.alloced.if(full: Bool, +F: Nat, +mod: Wa.Wasm.Module, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +a: U32, +n: U32,
  +i: List<&2, Word(8n)>, +tb: List<&2, Nat>, +d: Nat, +hs: PN.T(hosts(tb, mod, d)), hh: PN.T(Wa.Wasm.holds(cs, d))) ->
  {Wa.Wasm.run.alloced.if(full, F, Wa.Wasm.Instance{mod, m, cs}, a, n, i) == Gr.Wasm.run.alloced.if(full, F, Gr.Wasm.Instance{mod, m}, a, n, i) : Wa.Wasm.Outcome}:
  match full:
    case True{}:
      {==}
    case False{}:
      ro.input(F, mod, m, cs, a, n, i, tb, d, hs, hh)

def ro.alloced.erase(r: Wa.Wasm.Invoked, +F: Nat, +n: U32, +i: List<&2, Word(8n)>, +tb: List<&2, Nat>, +d: Nat, -mod0: Wa.Wasm.Module,
  ok: ri.ok(r) & ri.held(r, d, mod0), hs: PN.T(hosts(tb, mod0, d))) ->
  {Wa.Wasm.run.alloced(r, F, n, i) == Gr.Wasm.run.alloced(Rf.ri.erase(r), F, n, i) : Wa.Wasm.Outcome}:
  match r:
    case Wa.Wasm.Invoked.values{Con{+a, rest}, Wa.Wasm.Instance{+mod, +mem, +cs}, +used}:
      (_, (em, hh)) = ok
      ro.alloced.if(U32.is_eq(a, 4294967295), Nat.sub(F, used), mod, mem, cs, a, n, i, tb, d,
        (%Equal.sym(Wa.Wasm.Module, mod, mod0, em) : PN.T(hosts(tb, _, d)); hs), hh)
    case Wa.Wasm.Invoked.values{Nil{}, Wa.Wasm.Instance{mod, mem, cs}, used}:
      {==}
    case Wa.Wasm.Invoked.trap{Wa.Wasm.Instance{mod, mem, cs}}:
      {==}
    case Wa.Wasm.Invoked.out_of_stack{}:
      (ok0, _) = ok
      Empty.absurd({Wa.Wasm.Outcome.out_of_stack{} == Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome}, ok0)
    case Wa.Wasm.Invoked.not_done{}:
      {==}
    case Wa.Wasm.Invoked.unsupported{}:
      {==}

def ro.alloced(+r: Wa.Wasm.Invoked, +s: Gr.Wasm.Invoked, +F: Nat, +n: U32, +i: List<&2, Word(8n)>, +tb: List<&2, Nat>, +d: Nat, -mod: Wa.Wasm.Module,
  q: RI(r, s, d, mod), hs: PN.T(hosts(tb, mod, d))) ->
  {Wa.Wasm.run.alloced(r, F, n, i) == Gr.Wasm.run.alloced(s, F, n, i) : Wa.Wasm.Outcome}:
  (e, ok) = q
  %e : {Wa.Wasm.run.alloced(r, F, n, i) == Gr.Wasm.run.alloced(_, F, n, i) : Wa.Wasm.Outcome}
  ro.alloced.erase(r, F, n, i, tb, d, mod, ok, hs)

def ro.sized(k: Maybe<&2, U32>, +F: Nat, +mod: Wa.Wasm.Module, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +i: List<&2, Word(8n)>, +tb: List<&2, Nat>, +d: Nat,
  +hh: PN.T(hosts(tb, mod, d)), hc: PN.T(Wa.Wasm.holds(cs, d))) ->
  {Wa.Wasm.run.sized(k, F, Wa.Wasm.Instance{mod, m, cs}, i) == Gr.Wasm.run.sized(k, F, Gr.Wasm.Instance{mod, m}, i) : Wa.Wasm.Outcome}:
  match k:
    case None{}:
      {==}
    case Some{+n}:
      ro.alloced(Wa.Wasm.invoke(F, Wa.Wasm.Instance{mod, m, cs}, Wa.Wasm.name.alloc(), [n]),
        Gr.Wasm.invoke(F, Gr.Wasm.Instance{mod, m}, Wa.Wasm.name.alloc(), [n]), F, n, i, tb, d, mod,
        ri.invoke(F, mod, m, cs, Wa.Wasm.name.alloc(), [n], tb, d,
          hosts.funcs.of(tb, mod, d, hh), hosts.alloc.of(tb, mod, d, hh), hc),
        hh)

def ro.instance(ok: Bool, +F: Nat, +mod: Wa.Wasm.Module, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +i: List<&2, Word(8n)>, +tb: List<&2, Nat>, +d: Nat,
  hh: PN.T(hosts(tb, mod, d)), hc: PN.T(Wa.Wasm.holds(cs, d))) ->
  {Wa.Wasm.run.instance(ok, F, Wa.Wasm.Instance{mod, m, cs}, i) == Gr.Wasm.run.instance(ok, F, Gr.Wasm.Instance{mod, m}, i) : Wa.Wasm.Outcome}:
  match ok:
    case True{}:
      ro.sized(Wa.Wasm.length32(i), F, mod, m, cs, i, tb, d, hh, hc)
    case False{}:
      {==}

def ro.made(+F: Nat, +mod: Wa.Wasm.Module, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +i: List<&2, Word(8n)>, +tb: List<&2, Nat>, +d: Nat,
  hh: PN.T(hosts(tb, mod, d)), hc: PN.T(Wa.Wasm.holds(cs, d))) ->
  {Wa.Wasm.run.made(F, Wa.Wasm.Made.instance{Wa.Wasm.Instance{mod, m, cs}}, i) ==
    Gr.Wasm.run.made(F, Gr.Wasm.Made.instance{Gr.Wasm.Instance{mod, m}}, i) : Wa.Wasm.Outcome}:
  %Equal.sym(Bool, Gr.Wasm.run.is_host(Gr.Wasm.Instance{mod, m}), Wa.Wasm.run.is_host(Wa.Wasm.Instance{mod, m, cs}), Rf.ro.is_host(mod, m, cs)) :
    {Wa.Wasm.run.instance(Wa.Wasm.run.is_host(Wa.Wasm.Instance{mod, m, cs}), F, Wa.Wasm.Instance{mod, m, cs}, i) ==
      Gr.Wasm.run.instance(_, F, Gr.Wasm.Instance{mod, m}, i) : Wa.Wasm.Outcome}
  ro.instance(Wa.Wasm.run.is_host(Wa.Wasm.Instance{mod, m, cs}), F, mod, m, cs, i, tb, d, hh, hc)

# Instantiation
# -------------

def ro.init(mm: Maybe<&2, Wa.Wasm.Memory>, +mod: Wa.Wasm.Module, +cs: List<&2, Nat>, +F: Nat, +i: List<&2, Word(8n)>, +tb: List<&2, Nat>, +d: Nat,
  hh: PN.T(hosts(tb, mod, d)), hc: PN.T(Wa.Wasm.holds(cs, d))) ->
  {Wa.Wasm.run.made(F, Wa.Wasm.instantiate.made(mm, mod, cs), i) == Gr.Wasm.run.made(F, Gr.Wasm.instantiate.made(mm, mod), i) : Wa.Wasm.Outcome}:
  match mm:
    case None{}:
      {==}
    case Some{+m}:
      ro.made(F, mod, m, cs, i, tb, d, hh, hc)

def ro.isized(mm: Maybe<&2, Wa.Wasm.Memory>, +seg: Maybe<&2, Wa.Wasm.Segment>, +mod: Wa.Wasm.Module, +cs: List<&2, Nat>, +F: Nat,
  +i: List<&2, Word(8n)>, +tb: List<&2, Nat>, +d: Nat, hh: PN.T(hosts(tb, mod, d)), hc: PN.T(Wa.Wasm.holds(cs, d))) ->
  {Wa.Wasm.run.made(F, Wa.Wasm.instantiate.sized(mm, seg, mod, cs), i) == Gr.Wasm.run.made(F, Gr.Wasm.instantiate.sized(mm, seg, mod), i) : Wa.Wasm.Outcome}:
  match mm:
    case None{}:
      {==}
    case Some{+m}:
      ro.init(Wa.Wasm.memory.init(seg, m), mod, cs, F, i, tb, d, hh, hc)

def ro.valid(ok: Bool, mod: Wa.Wasm.Module, +m: U32, +gs: List<&2, Bool>, +cs: List<&2, Nat>, +F: Nat, +i: List<&2, Word(8n)>, +tb: List<&2, Nat>, +d: Nat,
  hh: PN.T(hosts(tb, mod, d)), hc: PN.T(Wa.Wasm.holds(cs, d))) ->
  {Wa.Wasm.run.made(F, Wa.Wasm.instantiate.valid(ok, mod, Wa.Wasm.Engine{m, gs, True{}, cs}), i) ==
    Gr.Wasm.run.made(F, Gr.Wasm.instantiate.valid(ok, mod, m, gs), i) : Wa.Wasm.Outcome}:
  match ok:
    case True{}:
      match mod:
        case Wa.Wasm.Module{+ts, +fns, +memory, +es, +seg}:
          ro.isized(Wa.Wasm.memory.of(memory, m, gs), seg, Wa.Wasm.Module{ts, fns, memory, es, seg}, cs, F, i, tb, d, hh, hc)
    case False{}:
      {==}

def ro.decoded(dm: Maybe<&2, Wa.Wasm.Module>, +m: U32, +gs: List<&2, Bool>, +cs: List<&2, Nat>, +F: Nat, +i: List<&2, Word(8n)>, +tb: List<&2, Nat>, +d: Nat,
  hh: PN.T(hosts.of(tb, dm, d)), hc: PN.T(Wa.Wasm.holds(cs, d))) ->
  {Wa.Wasm.run.made(F, Wa.Wasm.instantiate.decoded(dm, Wa.Wasm.Engine{m, gs, True{}, cs}), i) ==
    Gr.Wasm.run.made(F, Gr.Wasm.instantiate.decoded(dm, m, gs), i) : Wa.Wasm.Outcome}:
  match dm:
    case None{}:
      {==}
    case Some{+mod}:
      ro.valid(Wa.Wasm.valid.module(mod), mod, m, gs, cs, F, i, tb, d, hh, hc)

# a run of a module whose host's functions fit d frames, on an engine that
# accepts it and holds d frames at each call, gives what the granting run
# gives
def run.frames(+F: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +cs: List<&2, Nat>, +tb: List<&2, Nat>, +d: Nat,
  hh: PN.T(hosts.of(tb, Wa.Wasm.decode.module(w), d)), hc: PN.T(Wa.Wasm.holds(cs, d))) ->
  {Wa.Wasm.run(F, w, i, Wa.Wasm.Engine{m, gs, True{}, cs}) == Gr.Wasm.run(F, w, i, Gr.Wasm.Engine{m, gs}) : Wa.Wasm.Outcome}:
  ro.decoded(Wa.Wasm.decode.module(w), m, gs, cs, F, i, tb, d, hh, hc)
