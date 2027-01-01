# The turns of Rt.scan with a mark, from any of them to the end of the scan
# =========================================================================
#
# Rt.scan starts with a marked instruction. A lane does its work there in bulk: some turns with a mark (N.Bulk), and between two of them a dispatch may end and the host may give pages (N.Break.puts). ../../Link/proofs/turn_next.bend says
# what one such turn does. Here is a whole piece of them. LAW piece: from any place in it the lane can go on in bulk to the end of the scan, and there the slice has the words of the end of the pass e, which is the end of Rt.scan in
# Native; and none of these acts changes a word that Rt.scan may not write.
#
# The buffers of the end are NOT those of a plain run of the loop: that one writes the frame of Rt.scan from the local 1 on and the frames above it, which nobody reads any more, and the bulk leaves its two addresses in the slice.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as Ps
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/bulk_slide.bend as Bs
import ../../Machine/proofs/marked_turn.bend as Mt
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/scan_spec.bend as Sp
import ../../Link/proofs/turn_spec.bend as Ts
import ../../Link/proofs/turn_vars.bend as Tv
import ../../Link/proofs/turn_bulk.bend as Tb
import ../../Link/proofs/turn_row.bend as Rw
import ../../Link/proofs/turn_next.bend as Tn
import ../../Link/proofs/turn_mem.bend as Tm
import ../../Link/proofs/turn.bend as Tt
import ../../Link/proofs/boot.bend as Bt
import ../../Link/proofs/boot_line.bend as Bl
import ../../Link/proofs/grow.bend as Gw
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32.bend as U321
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../../../Shared/proofs/double.bend as Dou
import ./lanes_boots_host.bend as Bh
import ./lanes_state.bend as S
import ./lanes_now.bend as N

# The lane in a scan
# ------------------

def Vs() -> Data:
  List<&2, U32>

def Rel(+two: Nat) -> U32:
  Gu.U(Sl.Slice.links(two))

# the word i of control is one that the host leaves alone
def Stays(+two: Nat, +i: U32) -> Data:
  Gc.Alt(Gc.And(Gc.Le(11n, U32.to_nat(i)), Gc.Lt(U32.to_nat(i), 34n)), Gc.And(Gc.Le(39n, U32.to_nat(i)), Gc.Lt(U32.to_nat(i), Sl.Slice.size(two))))

def Stay.all(xs: Vs(), +two: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{i, rest}:
      Gc.And(Stays(two, i), Stay.all(rest, two))

# the words of control that a scan in the frame fp reads
def Words(+two: Nat, +fp: U32) -> Vs():
  [20, 22, 24, B.Local(fp, 0), U32.add(B.Local(fp, 0), 1), B.Local(fp, 2), U32.add(B.Local(fp, 2), 1), Ts.Follow(Rel(two)), Ts.Many(Rel(two)), Ts.From(Rel(two)), Ts.Into(Rel(two))]

# the frame fp lies so in the slice that all these words are different ones, and none is the word 0
def Fit(+two: Nat, +fp: U32) -> Data:
  Gc.And(Gc.And({Ts.Differ(Con{20, Con{22, Ts.Writes(fp, Rel(two))}}) == True{} : Bool}, Tn.Apart(fp, Rel(two))), Gc.And(Stay.all(Words(two, fp), two), {Ts.Among(Ts.Writes(fp, Rel(two)), 0) == False{} : Bool}))

# the cells that move are in lo to hi, and go to base to end
def Order(+lo: Nat, +hi: Nat, +base: Nat, +end: Nat) -> Data:
  Gc.And(Li.Le(lo, hi), Gc.And(Li.Le(hi, base), Li.Le(base, end)))

# the memory has q pages, with room up to end
def Room(+q: Nat, +end: Nat) -> Data:
  Gc.And({Nm.fits(Nms.n16(), q) == True{} : Bool}, Li.Le(end, Q.times2(13n, q)))

# the lane is at the marked instruction, and no question is open: s is what is done, and at most k steps are left up to e
def At(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, d: S.Cpu, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat) -> Data:
  match d:
    case S.Cpu{+pc, +fp, _, _, _}:
      Hp.Ex(Nat, q => Gc.And(Room(q, end), Gc.And(S.Control.is(v, 0, 0), Gc.And(Gc.And(Mt.Marked(v, pc, 2), Tn.Reads(v, fp)), Gc.And(Gc.And(Sp.Good(n, q, Ts.Kept.words(s), v), Ts.Control(v, fp, Rel(two), lo, hi, s)),
        Gc.And(Gc.And(Ts.Rest(lo, hi, base, s), Sp.Inv(Ts.Kept.pass(s), base, end)), Rw.Ends(k, Ts.Kept.pass(s), lo, hi, end, e)))))))

# the machine is at the next instruction
def Cpu.next(d: S.Cpu) -> S.Cpu:
  match d:
    case S.Cpu{+pc, fp, alt, sp, acc}:
      S.Cpu{U32.add(pc, 4), fp, alt, sp, acc}

# the scan is over: the slice has the words of e. d is the machine at the marked instruction
def Over(+n: Lr.Nums, +two: Nat, +end: Nat, +e: Ps.Pass, d: S.Cpu, +v: Mm.Buffers) -> Data:
  match d:
    case S.Cpu{_, +fp, _, _, _}:
      Hp.Ex(Nat, q => Gc.And(Room(q, end), Gc.And(S.Control.is(v, 0, 0), Gc.And(Sp.Good(n, q, Ps.Pass.words(e), v), Gc.And(Gc.And(Ts.Holds(v, 24, Cd.Low8(Ps.Pass.up(e))), Ts.Holds(v, B.Local(fp, 0), Cd.Low8(Tb.Pass.x(e)))),
        Gc.And(Ts.Holds(v, Ts.Follow(Rel(two)), 0), Ts.Holds(v, Ts.Many(Rel(two)), 0)))))))

# One turn with a mark
# --------------------

def Cpu.fp(d: S.Cpu) -> U32:
  match d:
    case S.Cpu{_, fp, _, _, _}:
      fp

# variables with which the machine is at d
def From(+vs: Vs(), +d: S.Cpu) -> Data:
  Gc.And(Gt.Full(vs), S.Vars.cpu(vs, d))

# the variables of a machine that starts at d
def vars(+two: Nat, d: S.Cpu) -> From(S.Cpu.vars(d, Gu.U(two)), d):
  match d:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))

# after it the lane is there again with less work, or the scan is over
def After(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +d: S.Cpu, +s: Ts.Kept, +k: Nat, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And({d1 == d : S.Cpu}, Hp.Ex(Ts.Kept, s2 => Hp.Ex(Nat, k2 => Gc.And(At(n, two, lo, hi, base, end, e, d, u, s2, k2), Tn.Shorter(k, k2, s, s2))))), Gc.And({d1 == Cpu.next(d) : S.Cpu}, Over(n, two, end, e, d, u)))

# FACT turn: any turn with a mark does so, and changes only what Rt.scan may write
def Turn.law() -> Type:
  @+n: Lr.Nums -> @+two: Nat -> @+lo: Nat -> @+hi: Nat -> @+base: Nat -> @+end: Nat -> @+e: Ps.Pass -> @+pc: U32 -> @+fp: U32 -> @+alt: U32 -> @+sp: U32 -> @+acc: U32 -> @+v: Mm.Buffers -> @+s: Ts.Kept -> @+k: Nat -> @+vs: Vs() -> @+ws: Vs() -> @+u: Mm.Buffers -> @+d1: S.Cpu ->
    Fit(two, fp) -> Order(lo, hi, base, end) -> At(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, v, s, k) -> From(vs, S.Cpu{pc, fp, alt, sp, acc}) -> N.Bulk(two, vs, v, ws, u) -> S.Vars.cpu(ws, d1) ->
      After(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, s, k, d1, u) & Ts.Else(v, u, fp, Rel(two), lo, hi, base, end)

def Zeros(n: Nat) -> Vs():
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{0, Zeros(p)}

# the own variables of the lane
def Owns(+two: Nat) -> Vs():
  Me.With(U32, Me.With(U32, Zeros(60n), G.Rel(), Ma.Vars.count(), Rel(two)), G.On(), Ma.Vars.count(), 1)

def Runs(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers) -> Data:
  {R.Run(G.Group.turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}

# there is a turn with a mark, also with these own variables of the lane
def Went(+two: Nat, +vs: Vs(), +v: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), ws => Hp.Ex(Mm.Buffers, u => Gc.And(N.Bulk(two, vs, v, ws, u), Gc.And(Hp.Ex(S.Cpu, d1 => S.Vars.cpu(ws, d1)), Hp.Ex(Vs(), ys => Runs(Gt.Lane.vars(vs, Owns(two)), v, Gt.Lane.vars(ws, ys), u))))))

# FACT goes: there is such a turn
def Goes.law() -> Type:
  @+n: Lr.Nums -> @+two: Nat -> @+lo: Nat -> @+hi: Nat -> @+base: Nat -> @+end: Nat -> @+e: Ps.Pass -> @+pc: U32 -> @+fp: U32 -> @+alt: U32 -> @+sp: U32 -> @+acc: U32 -> @+v: Mm.Buffers -> @+s: Ts.Kept -> @+k: Nat -> @+vs: Vs() ->
    Fit(two, fp) -> Order(lo, hi, base, end) -> At(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, v, s, k) -> From(vs, S.Cpu{pc, fp, alt, sp, acc}) -> Went(two, vs, v)

# A lane with more variables
# --------------------------
#
# N.Bulk says nothing of the last variables of a lane. A code does the same when there are more of them. It may set some of these, and no code can read one that is not there

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Any(+ws: Vs(), +u: Mm.Buffers, e: R.End()) -> Data:
  Hp.Ex(Vs(), m => {e == Some{Me.St{Gt.Lane.vars(ws, m), u}} : R.End()})

def with.none.if(b: Bool, +y: U32, +rest: Vs(), +A: Vs(), +x: U32, +z: Mu(), h: {Maybe.is_some(&2, U32, Bool.pick(Mu(), b, Some{0}, z)) == False{} : Bool}, r: {Maybe.is_some(&2, U32, z) == False{} : Bool} -> {A == rest : Vs()}) -> {Bool.pick(Vs(), b, Con{x, rest}, Con{y, A}) == Con{y, rest} : Vs()}:
  match b:
    case True{}:
      K.ft({Con{x, rest} == Con{y, rest} : Vs()}, h)
    case False{}:
      Equal.cong(Vs(), Vs(), t => Con{y, t}, A, rest, r(h))

def with.none(vs: Vs(), +i: U32, +j: U32, +x: U32, h: {Gt.Has(Gt.Shape(vs), i, j) == False{} : Bool}) -> {Me.With(U32, vs, i, j, x) == vs : Vs()}:
  match vs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      with.none.if(U32.is_eq(j, i), y, rest, Me.With(U32, rest, i, U32.inc(j), x), x, Me.At(U32, Gt.Shape(rest), i, U32.inc(j)), h, g => with.none(rest, i, U32.inc(j), x, g))

def any.set(b: Bool, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +more: Vs(), +w: U32, +x: U32, +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +h: {Gt.Has(Gt.Shape(vs), w, 0) == b : Bool}, +run: {R.Run(d, k, i, Me.With(U32, vs, w, 0, x), v) == Some{Me.St{ws, u}} : R.End()},
  ih: @+us: Vs() -> @+m: Vs() -> {R.Run(d, k, i, us, v) == Some{Me.St{ws, u}} : R.End()} -> Any(ws, u, R.Run(d, k, i, Gt.Lane.vars(us, m), v))) -> Any(ws, u, R.Run(d, k, i, Me.With(U32, Gt.Lane.vars(vs, more), w, 0, x), v)):
  match b:
    case True{}:
      %Equal.sym(Vs(), Me.With(U32, Gt.Lane.vars(vs, more), w, 0, x), Gt.Lane.vars(Me.With(U32, vs, w, 0, x), more), Gt.with.app(vs, more, w, 0, x, h)) : Any(ws, u, R.Run(d, k, i, _, v))
      ih(Me.With(U32, vs, w, 0, x))(more)(run)
    case False{}:
      %Equal.sym(Vs(), Me.With(U32, Gt.Lane.vars(vs, more), w, 0, x), Gt.Lane.vars(vs, Me.With(U32, more, w, Gt.Past(vs, 0), x)), Gt.with.past(vs, more, w, 0, x, h)) : Any(ws, u, R.Run(d, k, i, _, v))
      ih(vs)(Me.With(U32, more, w, Gt.Past(vs, 0), x))((%with.none(vs, w, 0, x, h) : {R.Run(d, k, i, _, v) == Some{Me.St{ws, u}} : R.End()}; run))

def any.pick(t: Bool, -A: R.End(), -B: R.End(), -s: Me.St, +a: Sh.Code, +b: Sh.Code, +x: U32, +k: U32, +i: U32, +us: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: {Bool.pick(R.End(), t, A, B) == Some{s} : R.End()},
  f: {A == Some{s} : R.End()} -> Any(ws, u, R.Run(a, k, i, us, v)), g: {B == Some{s} : R.End()} -> Any(ws, u, R.Run(b, k, x, us, v))) -> Any(ws, u, Bool.pick(R.End(), t, R.Run(a, k, i, us, v), R.Run(b, k, x, us, v))):
  match t:
    case True{}:
      f(h)
    case False{}:
      g(h)

def any.then(+a: R.End(), +d: Sh.Code, +k: U32, +i: U32, +us: Vs(), +y: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, w: Any(us, y, a), next: @+m: Vs() -> Any(ws, u, R.Run(d, k, i, Gt.Lane.vars(us, m), y))) -> Any(ws, u, R.Then(a, d, k, i)):
  (+m, h) = w
  R.then(q => Any(ws, u, q), a, d, k, i, Gt.Lane.vars(us, m), y, h, next(m))

def any.if(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +us: Vs(), +v: Mm.Buffers, +x: U32, +ws: Vs(), +u: Mm.Buffers, h: R.Is(t, us, v, x),
  r: Any(ws, u, R.Then(Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v)), d, k, i))) -> Any(ws, u, R.Run(Sh.Code.if{t, a, b, d}, k, i, us, v)):
  %Equal.sym(Mu(), Me.Exp.eval(t, 0, us, v), Some{x}, h) :
    Any(ws, u, Maybe.bind(&2, U32, Me.St, _, x => R.Then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v)), d, k, i)))
  r

def any.end(+vs: Vs(), +more: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +h: {Me.St{vs, v} == Me.St{ws, u} : Me.St}) -> Any(ws, u, Some{Me.St{Gt.Lane.vars(vs, more), v}}):
  %Equal.cong(Me.St, Vs(), s => C.St.vs(s), Me.St{vs, v}, Me.St{ws, u}, h) : Any(_, u, Some{Me.St{Gt.Lane.vars(vs, more), v}})
  %Equal.cong(Me.St, Mm.Buffers, s => C.St.bs(s), Me.St{vs, v}, Me.St{ws, u}, h) : Any(vs, _, Some{Me.St{Gt.Lane.vars(vs, more), v}})
  (more, {==})

def any(c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +more: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, run: {R.Run(c, k, i, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> Any(ws, u, R.Run(c, k, i, Gt.Lane.vars(vs, more), v)):
  match c:
    case Sh.Code.end{}:
      any.end(vs, more, v, ws, u, K.some.inj(Me.St, Me.St{vs, v}, Me.St{ws, u}, run))
    case Sh.Code.set{+w, +e, +d}:
      X.given(U32, Me.St, Any(ws, u, R.Run(Sh.Code.set{w, e, d}, k, i, Gt.Lane.vars(vs, more), v)), Me.Exp.eval(e, 0, vs, v), x => Me.Code.run(d, 0, k, i, Me.With(U32, vs, w, 0, x), v), Me.St{ws, u}, run, x => p => r =>
        R.set(q => Any(ws, u, q), w, e, d, k, i, Gt.Lane.vars(vs, more), v, x, Gt.wide.exp(e, vs, more, v, x, p),
          any.set(Gt.Has(Gt.Shape(vs), w, 0), d, k, i, vs, more, w, x, v, ws, u, {==}, r, +us => +m => r2 => any(d, k, i, us, m, v, ws, u, r2))))
    case Sh.Code.put{+b, +at, +e, +d}:
      X.given(U32, Me.St, Any(ws, u, R.Run(Sh.Code.put{b, at, e, d}, k, i, Gt.Lane.vars(vs, more), v)), Me.Exp.eval(at, 0, vs, v), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs))), Me.St{ws, u}, run, j => p => r =>
        X.given(U32, Me.St, Any(ws, u, R.Run(Sh.Code.put{b, at, e, d}, k, i, Gt.Lane.vars(vs, more), v)), Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs)), Me.St{ws, u}, r, x => p2 => r2 =>
          X.given(Mm.Buffers, Me.St, Any(ws, u, R.Run(Sh.Code.put{b, at, e, d}, k, i, Gt.Lane.vars(vs, more), v)), Me.Write(v, b, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs), Me.St{ws, u}, r2, y => p3 => r3 =>
            R.put(q => Any(ws, u, q), b, at, e, d, k, i, Gt.Lane.vars(vs, more), v, j, x, y, Gt.wide.exp(at, vs, more, v, j, p), Gt.wide.exp(e, vs, more, v, x, p2), p3, any(d, k, i, vs, more, y, ws, u, r3)))))
    case Sh.Code.if{+t, +a, +b, +d}:
      X.given(U32, Me.St, Any(ws, u, R.Run(Sh.Code.if{t, a, b, d}, k, i, Gt.Lane.vars(vs, more), v)), Me.Exp.eval(t, 0, vs, v), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), us => cs => Me.Code.run(d, 0, k, i, us, cs)), Me.St{ws, u}, run, x => p => r =>
        any.if(t, a, b, d, k, i, Gt.Lane.vars(vs, more), v, x, ws, u, Gt.wide.exp(t, vs, more, v, x, p),
          C.ran(Any(ws, u, R.Then(Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(a, k, i, Gt.Lane.vars(vs, more), v), R.Run(b, k, i, Gt.Lane.vars(vs, more), v)), d, k, i)),
            Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), us => cs => Me.Code.run(d, 0, k, i, us, cs), Me.St{ws, u}, r, us => y => p2 => r2 =>
              any.then(Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(a, k, i, Gt.Lane.vars(vs, more), v), R.Run(b, k, i, Gt.Lane.vars(vs, more), v)), d, k, i, us, y, ws, u,
                any.pick(U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v), Me.St{us, y}, a, b, i, k, i, Gt.Lane.vars(vs, more), v, us, y, p2, g => any(a, k, i, vs, more, v, us, y, g), g => any(b, k, i, vs, more, v, us, y, g)),
                +m => any(d, k, i, us, m, y, ws, u, r2)))))
    case Sh.Code.switch{+e, +a, +d}:
      X.given(U32, Me.St, Any(ws, u, R.Run(Sh.Code.switch{e, a, d}, k, i, Gt.Lane.vars(vs, more), v)), Me.Exp.eval(e, 0, vs, v), x => Me.St.then(Me.Code.run(a, 0, x, 0, vs, v), us => cs => Me.Code.run(d, 0, k, i, us, cs)), Me.St{ws, u}, run, x => p => r =>
        R.switch(q => Any(ws, u, q), e, a, d, k, i, Gt.Lane.vars(vs, more), v, x, Gt.wide.exp(e, vs, more, v, x, p),
          C.ran(Any(ws, u, R.Then(R.Run(a, x, 0, Gt.Lane.vars(vs, more), v), d, k, i)), Me.Code.run(a, 0, x, 0, vs, v), us => cs => Me.Code.run(d, 0, k, i, us, cs), Me.St{ws, u}, r, us => y => p2 => r2 =>
            any.then(R.Run(a, x, 0, Gt.Lane.vars(vs, more), v), d, k, i, us, y, ws, u, any(a, x, 0, vs, more, v, us, y, p2), +m => any(d, k, i, us, m, y, ws, u, r2)))))
    case Sh.Code.case{+a, +d}:
      any.pick(U32.is_eq(i, k), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(d, 0, k, U32.inc(i), vs, v), Me.St{ws, u}, a, d, U32.inc(i), k, i, Gt.Lane.vars(vs, more), v, ws, u, run,
        g => any(a, k, i, vs, more, v, ws, u, g), g => any(d, k, U32.inc(i), vs, more, v, ws, u, g))

def All() -> Vs():
  Zeros(87n)

def Size(+vs: Vs()) -> Data:
  Yes(Nat.is_lt(U32.to_nat(G.Vars()), List.length(&2, U32, vs)))

def size(xs: Vs()) -> Size(Gt.Lane.vars(xs, All())):
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +n = List.length(&2, U32, Gt.Lane.vars(rest, All()))
      K.le.lt(U32.to_nat(G.Vars()), 1n+n, K.le.succ(1n+U32.to_nat(G.Vars()), n, K.lt.le(U32.to_nat(G.Vars()), n, size(rest))))

# One machine
# -----------

def at.one(+x: U32, +y: U32, m: Mu(), +a: {m == Some{x} : Mu()}, +b: {m == Some{y} : Mu()}) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, m, Some{y}, Equal.sym(Mu(), m, Some{x}, a), b))

def cpu.of(+a: U32, +b: U32, +c: U32, +e: U32, +f: U32, +a2: U32, +b2: U32, +c2: U32, +e2: U32, +f2: U32, p: {a == a2 : U32}, q: {b == b2 : U32}, r: {c == c2 : U32}, s: {e == e2 : U32}, t: {f == f2 : U32}) -> {S.Cpu{a, b, c, e, f} == S.Cpu{a2, b2, c2, e2, f2} : S.Cpu}:
  %p : {S.Cpu{a, b, c, e, f} == S.Cpu{_, b2, c2, e2, f2} : S.Cpu}
  %q : {S.Cpu{a, b, c, e, f} == S.Cpu{a, _, c2, e2, f2} : S.Cpu}
  %r : {S.Cpu{a, b, c, e, f} == S.Cpu{a, b, _, e2, f2} : S.Cpu}
  %s : {S.Cpu{a, b, c, e, f} == S.Cpu{a, b, c, _, f2} : S.Cpu}
  %t : {S.Cpu{a, b, c, e, f} == S.Cpu{a, b, c, e, _} : S.Cpu}
  {==}

def up(+ws: Vs(), +ys: Vs(), +m: Vs(), +i: U32, +x: U32, h: {Me.At(U32, ws, i, 0) == Some{x} : Mu()}) -> {Me.At(U32, Gt.Lane.vars(Gt.Lane.vars(ws, ys), m), i, 0) == Some{x} : Mu()}:
  Gt.at.app(Gt.Lane.vars(ws, ys), m, i, 0, x, Gt.at.app(ws, ys, i, 0, x, h))

# the machine d that the variables ws say, when there are more after them
def cpu.is(d: S.Cpu, +ws: Vs(), +ys: Vs(), +m: Vs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, c: S.Vars.cpu(ws, d),
  hp: B.V(Gt.Lane.vars(Gt.Lane.vars(ws, ys), m), Ma.Pc(), pc), hf: B.V(Gt.Lane.vars(Gt.Lane.vars(ws, ys), m), Ma.Fp(), fp), ha: B.V(Gt.Lane.vars(Gt.Lane.vars(ws, ys), m), Ma.Alt(), alt), hs: B.V(Gt.Lane.vars(Gt.Lane.vars(ws, ys), m), Ma.Sp(), sp), hc: B.V(Gt.Lane.vars(Gt.Lane.vars(ws, ys), m), Ma.Acc(), acc)) -> {d == S.Cpu{pc, fp, alt, sp, acc} : S.Cpu}:
  match d c:
    case S.Cpu{+p, +q, +r, +s, +t} Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, +a5}}}}:
      +vs = Gt.Lane.vars(Gt.Lane.vars(ws, ys), m)
      cpu.of(p, q, r, s, t, pc, fp, alt, sp, acc, at.one(p, pc, Me.At(U32, vs, Ma.Pc(), 0), up(ws, ys, m, Ma.Pc(), p, a1), hp), at.one(q, fp, Me.At(U32, vs, Ma.Fp(), 0), up(ws, ys, m, Ma.Fp(), q, a2), hf), at.one(r, alt, Me.At(U32, vs, Ma.Alt(), 0), up(ws, ys, m, Ma.Alt(), r, a3), ha),
        at.one(s, sp, Me.At(U32, vs, Ma.Sp(), 0), up(ws, ys, m, Ma.Sp(), s, a4), hs), at.one(t, acc, Me.At(U32, vs, Ma.Acc(), 0), up(ws, ys, m, Ma.Acc(), t, a5), hc))

# The proof of FACT turn
# ----------------------

# the status stays
def quiet(+two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +fp: U32, +v: Mm.Buffers, +u: Mm.Buffers, +z: S.Control.is(v, 0, 0), +zero: {Ts.Among(Ts.Writes(fp, Rel(two)), 0) == False{} : Bool}, els: Ts.Else(v, u, fp, Rel(two), lo, hi, base, end)) -> S.Control.is(u, 0, 0):
  Equal.trans(Mu(), Me.Read(u, 0, 0), Me.Read(v, 0, 0), Some{0}, els(0)(0)(Inl{{==}})(zero), z)

# the variables that a turn with a mark does not change
def Fixed(+vs: Vs(), +fp: U32, +alt: U32, +sp: U32, +acc: U32) -> Data:
  Gc.And(B.V(vs, Ma.Fp(), fp), Gc.And(B.V(vs, Ma.Alt(), alt), Gc.And(B.V(vs, Ma.Sp(), sp), B.V(vs, Ma.Acc(), acc))))

def fixed(+vs: Vs(), +ws: Vs(), +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: {Bs.Mask(Mt.Changed(), ws) == Bs.Mask(Mt.Changed(), vs) : Vs()}, h: Fixed(vs, fp, alt, sp, acc)) -> Fixed(ws, fp, alt, sp, acc):
  (a, (b, (c, d))) = h
  (Mt.fixed(Mt.Changed(), vs, ws, Ma.Fp(), fp, {==}, e, a), (Mt.fixed(Mt.Changed(), vs, ws, Ma.Alt(), alt, {==}, e, b), (Mt.fixed(Mt.Changed(), vs, ws, Ma.Sp(), sp, {==}, e, c), Mt.fixed(Mt.Changed(), vs, ws, Ma.Acc(), acc, {==}, e, d))))

def Full(+ws: Vs(), +ys: Vs(), +m: Vs()) -> Vs():
  Gt.Lane.vars(Gt.Lane.vars(ws, ys), m)

def Left(+n: Lr.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +left: U32, +run: U32, +s: Ts.Kept, +k: Nat, +ws: Vs(), +u: Mm.Buffers, +s2: Ts.Kept, +k2: Nat) -> Data:
  Either<&2, &2, K.P2(Tn.Here(n, q, fp, rel, pc, lo, hi, base, end, e, ws, u, left, run, s2, k2), Tn.Shorter(k, k2, s, s2)), Tn.Done(n, q, fp, rel, pc, lo, hi, base, end, e, ws, u)>

def after(+n: Lr.Nums, +two: Nat, +q: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +s: Ts.Kept, +k: Nat, +d1: S.Cpu, +ws: Vs(), +ys: Vs(), +m: Vs(), +u: Mm.Buffers, +left: U32, +run: U32, +s2: Ts.Kept, +k2: Nat, +room: Room(q, end), +z: S.Control.is(u, 0, 0),
  c: S.Vars.cpu(ws, d1), f: Fixed(Full(ws, ys, m), fp, alt, sp, acc), h: Left(n, q, fp, Rel(two), pc, lo, hi, base, end, e, left, run, s, k, Full(ws, ys, m), u, s2, k2)) -> After(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, s, k, d1, u):
  match f h:
    case Tuple{+f1, Tuple{+f2, Tuple{+f3, +f4}}} Inl{Tuple{Tuple{Tuple{Tuple{Tuple{Tuple{hp, _}, _}, _}, mr}, Tuple{gc, Tuple{ri, en}}}, sh}}:
      Inl{(cpu.is(d1, ws, ys, m, pc, fp, alt, sp, acc, c, hp, f1, f2, f3, f4), (s2, (k2, ((q, (room, (z, (mr, (gc, (ri, en)))))), sh))))}
    case Tuple{+f1, Tuple{+f2, Tuple{+f3, +f4}}} Inr{Tuple{Tuple{hp, good}, Tuple{tx, fm}}}:
      Inr{(cpu.is(d1, ws, ys, m, U32.add(pc, 4), fp, alt, sp, acc, c, hp, f1, f2, f3, f4), (q, (room, (z, (good, (tx, fm))))))}

def End(+ps: Vs(), +v: Mm.Buffers, +zs: Vs(), +m2: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers) -> Data:
  {Me.St{zs, m2} == Me.St{ws, u} : Me.St}

def ends(+ps: Vs(), +v: Mm.Buffers, +zs: Vs(), +m2: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +does: Runs(ps, v, zs, m2), +r: Runs(ps, v, ws, u)) -> End(ps, v, zs, m2, ws, u):
  K.some.inj(Me.St, Me.St{zs, m2}, Me.St{ws, u}, Equal.trans(R.End(), Some{Me.St{zs, m2}}, R.Run(G.Group.turn(), 0, 0, ps, v), Some{Me.St{ws, u}}, Equal.sym(R.End(), R.Run(G.Group.turn(), 0, 0, ps, v), Some{Me.St{zs, m2}}, does), r))

# only the buffers of the end
def turn.else(+n: Lr.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +ps: Vs(), +v: Mm.Buffers, +left: U32, +run: U32, +s: Ts.Kept, +k: Nat, +ws: Vs(), +u: Mm.Buffers, +r: Runs(ps, v, ws, u), h: Tn.Nexts(n, q, fp, rel, pc, lo, hi, base, end, e, ps, v, left, run, s, k)) -> Ts.Else(v, u, fp, rel, lo, hi, base, end):
  (+zs, (+m2, (+s2, (+k2, ((+does, _), (_, els)))))) = h
  %Equal.cong(Me.St, Mm.Buffers, s => C.St.bs(s), Me.St{zs, m2}, Me.St{ws, u}, ends(ps, v, zs, m2, ws, u, does, r)) : Ts.Else(v, _, fp, rel, lo, hi, base, end)
  els

# the buffer of the arrays stays as it is
def turn.arrays(+n: Lr.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +ps: Vs(), +v: Mm.Buffers, +left: U32, +run: U32, +s: Ts.Kept, +k: Nat, +ws: Vs(), +u: Mm.Buffers, +r: Runs(ps, v, ws, u), h: Tn.Nexts(n, q, fp, rel, pc, lo, hi, base, end, e, ps, v, left, run, s, k)) -> {Mm.Buffers.at(u, 2) == Mm.Buffers.at(v, 2) : Maybe<&2, Mm.Buffer>}:
  (+zs, (+m2, (_, (_, ((+does, (_, (_, (_, ar)))), _))))) = h
  %Equal.cong(Me.St, Mm.Buffers, s => C.St.bs(s), Me.St{zs, m2}, Me.St{ws, u}, ends(ps, v, zs, m2, ws, u, does, r)) : {Mm.Buffers.at(_, 2) == Mm.Buffers.at(v, 2) : Maybe<&2, Mm.Buffer>}
  ar

def turn.still(+n: Lr.Nums, +two: Nat, +q: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +ps: Vs(), +ws: Vs(), +ys: Vs(), +m: Vs(), +u: Mm.Buffers, +room: Room(q, end), +fit: Fit(two, fp), +ord: Order(lo, hi, base, end), +r: Runs(ps, v, Full(ws, ys, m), u), h: Hp.Ex(U32, left => Hp.Ex(U32, run => Tn.Here(n, q, fp, Rel(two), pc, lo, hi, base, end, e, ps, v, left, run, s, k)))) -> {Mm.Buffers.at(u, 2) == Mm.Buffers.at(v, 2) : Maybe<&2, Mm.Buffer>}:
  (+fq, +le) = room
  ((+differ, +apart), _) = fit
  (+a, (+b, +c1)) = ord
  (+left, (+run, +h1)) = h
  turn.arrays(n, q, fp, Rel(two), pc, lo, hi, base, end, e, ps, v, left, run, s, k, Full(ws, ys, m), u, r, Tn.next()(n)(q)(fp)(Rel(two))(pc)(lo)(hi)(base)(end)(e)(ps)(v)(left)(run)(s)(k)(fq)(le)(a)(b)(c1)(differ)(apart)(h1))

def turn.way(+n: Lr.Nums, +two: Nat, +q: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +d1: S.Cpu, +ps: Vs(), +ws: Vs(), +ys: Vs(), +m: Vs(), +u: Mm.Buffers, +left: U32, +run: U32, +room: Room(q, end), +z: S.Control.is(v, 0, 0), +zero: {Ts.Among(Ts.Writes(fp, Rel(two)), 0) == False{} : Bool},
  +f: Fixed(ps, fp, alt, sp, acc), +c: S.Vars.cpu(ws, d1), +r: Runs(ps, v, Full(ws, ys, m), u), els2: Ts.Else(v, u, fp, Rel(two), lo, hi, base, end), h: Tn.Nexts(n, q, fp, Rel(two), pc, lo, hi, base, end, e, ps, v, left, run, s, k)) -> After(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, s, k, d1, u):
  (+zs, (+m2, (+s2, (+k2, ((+does, (+mask, _)), (+way, _)))))) = h
  +same = ends(ps, v, zs, m2, Full(ws, ys, m), u, does, r)
  +ev = Equal.cong(Me.St, Vs(), s => C.St.vs(s), Me.St{zs, m2}, Me.St{Full(ws, ys, m), u}, same)
  +eb = Equal.cong(Me.St, Mm.Buffers, s => C.St.bs(s), Me.St{zs, m2}, Me.St{Full(ws, ys, m), u}, same)
  after(n, two, q, lo, hi, base, end, e, pc, fp, alt, sp, acc, s, k, d1, ws, ys, m, u, Mt.Left.next(left), Mt.Run.next(run, left), s2, k2, room, quiet(two, lo, hi, base, end, fp, v, u, z, zero, els2), c,
    (%ev : Fixed(_, fp, alt, sp, acc); fixed(ps, zs, fp, alt, sp, acc, mask, f)),
    (%ev : Left(n, q, fp, Rel(two), pc, lo, hi, base, end, e, Mt.Left.next(left), Mt.Run.next(run, left), s, k, _, u, s2, k2); %eb : Left(n, q, fp, Rel(two), pc, lo, hi, base, end, e, Mt.Left.next(left), Mt.Run.next(run, left), s, k, zs, _, s2, k2); way))

# the variables of the lane, as turn_next.bend wants them
def here(+n: Lr.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +ps: Vs(), +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +vp: B.V(ps, Ma.Pc(), pc), +vf: B.V(ps, Ma.Fp(), fp), +on: B.V(ps, G.On(), 1), +goes: B.V(ps, G.Goes(), 0), +again: B.V(ps, G.Again(), 0), +vr: B.V(ps, G.Rel(), rel), +size: Size(ps),
  +mr: Gc.And(Mt.Marked(v, pc, 2), Tn.Reads(v, fp)), +rest: Gc.And(Gc.And(Sp.Good(n, q, Ts.Kept.words(s), v), Ts.Control(v, fp, rel, lo, hi, s)), Gc.And(Gc.And(Ts.Rest(lo, hi, base, s), Sp.Inv(Ts.Kept.pass(s), base, end)), Rw.Ends(k, Ts.Kept.pass(s), lo, hi, end, e))),
  l: Bs.Some.at(ps, Ma.Left(), 0), r: Bs.Some.at(ps, Ma.Run(), 0)) -> Hp.Ex(U32, left => Hp.Ex(U32, run => Tn.Here(n, q, fp, rel, pc, lo, hi, base, end, e, ps, v, left, run, s, k))):
  (+a, +ha) = l
  (+b, +hb) = r
  (a, (b, (((((vp, vf), (ha, (on, (goes, again)))), ((vr, hb), size)), mr), rest)))

def more(+vs: Vs(), +xs: Vs(), +i: U32, +x: U32, +full: Gt.Full(vs), +out: {Gt.Has(Gt.First(), i, 0) == False{} : Bool}, h: N.More.has(xs, i, x)) -> B.V(Gt.Lane.vars(Gt.Lane.vars(vs, xs), All()), i, x):
  Gt.at.app(Gt.Lane.vars(vs, xs), All(), i, 0, x, Gt.own(vs, xs, i, x, full, out, h))

def turn.of(+n: Lr.Nums, +two: Nat, +q: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +d1: S.Cpu, +ps: Vs(), +ws: Vs(), +ys: Vs(), +m: Vs(), +u: Mm.Buffers, +room: Room(q, end), +z: S.Control.is(v, 0, 0), +fit: Fit(two, fp), +ord: Order(lo, hi, base, end),
  +f: Fixed(ps, fp, alt, sp, acc), +c: S.Vars.cpu(ws, d1), +r: Runs(ps, v, Full(ws, ys, m), u), h: Hp.Ex(U32, left => Hp.Ex(U32, run => Tn.Here(n, q, fp, Rel(two), pc, lo, hi, base, end, e, ps, v, left, run, s, k)))) -> After(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, s, k, d1, u) & Ts.Else(v, u, fp, Rel(two), lo, hi, base, end):
  (+fq, +le) = room
  ((+differ, +apart), (_, +zero)) = fit
  (+a, (+b, +c1)) = ord
  (+left, (+run, +h1)) = h
  (turn.way(n, two, q, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, s, k, d1, ps, ws, ys, m, u, left, run, (fq, le), z, zero, f, c, r,
     turn.else(n, q, fp, Rel(two), pc, lo, hi, base, end, e, ps, v, left, run, s, k, Full(ws, ys, m), u, r, Tn.next()(n)(q)(fp)(Rel(two))(pc)(lo)(hi)(base)(end)(e)(ps)(v)(left)(run)(s)(k)(fq)(le)(a)(b)(c1)(differ)(apart)(h1)),
     Tn.next()(n)(q)(fp)(Rel(two))(pc)(lo)(hi)(base)(end)(e)(ps)(v)(left)(run)(s)(k)(fq)(le)(a)(b)(c1)(differ)(apart)(h1)),
   turn.else(n, q, fp, Rel(two), pc, lo, hi, base, end, e, ps, v, left, run, s, k, Full(ws, ys, m), u, r, Tn.next()(n)(q)(fp)(Rel(two))(pc)(lo)(hi)(base)(end)(e)(ps)(v)(left)(run)(s)(k)(fq)(le)(a)(b)(c1)(differ)(apart)(h1)))

def turn.any(+n: Lr.Nums, +two: Nat, +q: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +d1: S.Cpu, +vs: Vs(), +xs: Vs(), +ws: Vs(), +ys: Vs(), +u: Mm.Buffers, +room: Room(q, end), +z: S.Control.is(v, 0, 0), +fit: Fit(two, fp), +ord: Order(lo, hi, base, end),
  +full: Gt.Full(vs), +cv: S.Vars.cpu(vs, S.Cpu{pc, fp, alt, sp, acc}), +c: S.Vars.cpu(ws, d1), +mr: Gc.And(Mt.Marked(v, pc, 2), Tn.Reads(v, fp)),
  +rest: Gc.And(Gc.And(Sp.Good(n, q, Ts.Kept.words(s), v), Ts.Control(v, fp, Rel(two), lo, hi, s)), Gc.And(Gc.And(Ts.Rest(lo, hi, base, s), Sp.Inv(Ts.Kept.pass(s), base, end)), Rw.Ends(k, Ts.Kept.pass(s), lo, hi, end, e))),
  +own: Gc.And(N.More.has(xs, G.On(), 1), Gc.And(N.More.has(xs, G.Rel(), Rel(two)), Gc.And(N.More.has(xs, G.Goes(), 0), N.More.has(xs, G.Again(), 0)))), r: Any(Gt.Lane.vars(ws, ys), u, R.Run(G.Group.turn(), 0, 0, Gt.Lane.vars(Gt.Lane.vars(vs, xs), All()), v))) ->
  After(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, s, k, d1, u) & Ts.Else(v, u, fp, Rel(two), lo, hi, base, end):
  (+c1, (+c2, (+c3, (+c4, +c5)))) = cv
  (+on, (+rel, (+goes, +again))) = own
  (+m, +run) = r
  +ps = Gt.Lane.vars(Gt.Lane.vars(vs, xs), All())
  +sz = size(Gt.Lane.vars(vs, xs))
  turn.of(n, two, q, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, s, k, d1, ps, ws, ys, m, u, room, z, fit, ord, (up(vs, xs, All(), Ma.Fp(), fp, c2), (up(vs, xs, All(), Ma.Alt(), alt, c3), (up(vs, xs, All(), Ma.Sp(), sp, c4), up(vs, xs, All(), Ma.Acc(), acc, c5)))), c, run,
    here(n, q, fp, Rel(two), pc, lo, hi, base, end, e, ps, v, s, k, up(vs, xs, All(), Ma.Pc(), pc, c1), up(vs, xs, All(), Ma.Fp(), fp, c2), more(vs, xs, G.On(), 1, full, {==}, on), more(vs, xs, G.Goes(), 0, full, {==}, goes), more(vs, xs, G.Again(), 0, full, {==}, again), more(vs, xs, G.Rel(), Rel(two), full, {==}, rel), sz, mr, rest,
      Bs.var.at(U32.to_nat(Ma.Left()), ps, Ma.Left(), {==}, {==}, sz), Bs.var.at(U32.to_nat(Ma.Run()), ps, Ma.Run(), {==}, {==}, sz)))

def turn.open(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +vs: Vs(), +ws: Vs(), +u: Mm.Buffers, +d1: S.Cpu, +fit: Fit(two, fp), +ord: Order(lo, hi, base, end), h: At(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, v, s, k), fr: From(vs, S.Cpu{pc, fp, alt, sp, acc}), b: N.Bulk(two, vs, v, ws, u), +c: S.Vars.cpu(ws, d1)) ->
  After(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, s, k, d1, u) & Ts.Else(v, u, fp, Rel(two), lo, hi, base, end):
  (+q, (+room, (+z, (+mr, +rest)))) = h
  (+full, +cv) = fr
  (+xs, (+ys, (_, (+own, (_, +run))))) = b
  turn.any(n, two, q, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, s, k, d1, vs, xs, ws, ys, u, room, z, fit, ord, full, cv, c, mr, rest, own, any(G.Group.turn(), 0, 0, Gt.Lane.vars(vs, xs), All(), v, Gt.Lane.vars(ws, ys), u, run))

def still.any(+n: Lr.Nums, +two: Nat, +q: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +d1: S.Cpu, +vs: Vs(), +xs: Vs(), +ws: Vs(), +ys: Vs(), +u: Mm.Buffers, +room: Room(q, end), +z: S.Control.is(v, 0, 0), +fit: Fit(two, fp), +ord: Order(lo, hi, base, end),
  +full: Gt.Full(vs), +cv: S.Vars.cpu(vs, S.Cpu{pc, fp, alt, sp, acc}), +c: S.Vars.cpu(ws, d1), +mr: Gc.And(Mt.Marked(v, pc, 2), Tn.Reads(v, fp)),
  +rest: Gc.And(Gc.And(Sp.Good(n, q, Ts.Kept.words(s), v), Ts.Control(v, fp, Rel(two), lo, hi, s)), Gc.And(Gc.And(Ts.Rest(lo, hi, base, s), Sp.Inv(Ts.Kept.pass(s), base, end)), Rw.Ends(k, Ts.Kept.pass(s), lo, hi, end, e))),
  +own: Gc.And(N.More.has(xs, G.On(), 1), Gc.And(N.More.has(xs, G.Rel(), Rel(two)), Gc.And(N.More.has(xs, G.Goes(), 0), N.More.has(xs, G.Again(), 0)))), r: Any(Gt.Lane.vars(ws, ys), u, R.Run(G.Group.turn(), 0, 0, Gt.Lane.vars(Gt.Lane.vars(vs, xs), All()), v))) ->
  {Mm.Buffers.at(u, 2) == Mm.Buffers.at(v, 2) : Maybe<&2, Mm.Buffer>}:
  (+c1, (+c2, (+c3, (+c4, +c5)))) = cv
  (+on, (+rel, (+goes, +again))) = own
  (+m, +run) = r
  +ps = Gt.Lane.vars(Gt.Lane.vars(vs, xs), All())
  +sz = size(Gt.Lane.vars(vs, xs))
  turn.still(n, two, q, lo, hi, base, end, e, pc, fp, v, s, k, ps, ws, ys, m, u, room, fit, ord, run,
    here(n, q, fp, Rel(two), pc, lo, hi, base, end, e, ps, v, s, k, up(vs, xs, All(), Ma.Pc(), pc, c1), up(vs, xs, All(), Ma.Fp(), fp, c2), more(vs, xs, G.On(), 1, full, {==}, on), more(vs, xs, G.Goes(), 0, full, {==}, goes), more(vs, xs, G.Again(), 0, full, {==}, again), more(vs, xs, G.Rel(), Rel(two), full, {==}, rel), sz, mr, rest,
      Bs.var.at(U32.to_nat(Ma.Left()), ps, Ma.Left(), {==}, {==}, sz), Bs.var.at(U32.to_nat(Ma.Run()), ps, Ma.Run(), {==}, {==}, sz)))

# FACT still: a turn with a mark leaves the arrays as they are
def still(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +vs: Vs(), +ws: Vs(), +u: Mm.Buffers, +d1: S.Cpu, +fit: Fit(two, fp), +ord: Order(lo, hi, base, end), h: At(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, v, s, k), fr: From(vs, S.Cpu{pc, fp, alt, sp, acc}), b: N.Bulk(two, vs, v, ws, u), +c: S.Vars.cpu(ws, d1)) ->
  {Mm.Buffers.at(u, 2) == Mm.Buffers.at(v, 2) : Maybe<&2, Mm.Buffer>}:
  (+q, (+room, (+z, (+mr, +rest)))) = h
  (+full, +cv) = fr
  (+xs, (+ys, (_, (+own, (_, +run))))) = b
  still.any(n, two, q, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, s, k, d1, vs, xs, ws, ys, u, room, z, fit, ord, full, cv, c, mr, rest, own, any(G.Group.turn(), 0, 0, Gt.Lane.vars(vs, xs), All(), v, Gt.Lane.vars(ws, ys), u, run))

def turn() -> Turn.law():
  +n => +two => +lo => +hi => +base => +end => +e => +pc => +fp => +alt => +sp => +acc => +v => +s => +k => +vs => +ws => +u => +d1 => +fit => +ord => h => fr => b => +c =>
    turn.open(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, s, k, vs, ws, u, d1, fit, ord, h, fr, b, c)

# FACT goes
# ---------

def owns(+two: Nat) -> Gc.And(N.More.has(Owns(two), G.On(), 1), Gc.And(N.More.has(Owns(two), G.Rel(), Rel(two)), Gc.And(N.More.has(Owns(two), G.Goes(), 0), N.More.has(Owns(two), G.Again(), 0)))):
  ({==}, ({==}, ({==}, {==})))

def shape.len(xs: Vs(), +ys: Vs()) -> {List.length(&2, U32, Gt.Lane.vars(Gt.Shape(xs), ys)) == List.length(&2, U32, Gt.Lane.vars(xs, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, U32, Gt.Lane.vars(Gt.Shape(rest), ys)), List.length(&2, U32, Gt.Lane.vars(rest, ys)), shape.len(rest, ys))

def owns.size(+two: Nat, +vs: Vs(), +full: Gt.Full(vs)) -> Size(Gt.Lane.vars(vs, Owns(two))):
  %shape.len(vs, Owns(two)) : Yes(Nat.is_lt(U32.to_nat(G.Vars()), _))
  %Equal.sym(Vs(), Gt.Shape(vs), Gt.First(), full) : Yes(Nat.is_lt(U32.to_nat(G.Vars()), List.length(&2, U32, Gt.Lane.vars(_, Owns(two)))))
  {==}

def len.none(vs: Vs()) -> {List.length(&2, U32, vs) == List.length(&2, U32, Gt.Lane.vars(Gt.Shape(vs), Nil{})) : Nat}:
  match vs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, U32, rest), List.length(&2, U32, Gt.Lane.vars(Gt.Shape(rest), Nil{})), len.none(rest))

def full.len(+vs: Vs(), +full: Gt.Full(vs)) -> {List.length(&2, U32, vs) == 28n : Nat}:
  Equal.trans(Nat, List.length(&2, U32, vs), List.length(&2, U32, Gt.Lane.vars(Gt.Shape(vs), Nil{})), 28n, len.none(vs), (%Equal.sym(Vs(), Gt.Shape(vs), Gt.First(), full) : {List.length(&2, U32, Gt.Lane.vars(_, Nil{})) == 28n : Nat}; {==}))

# the first n of more than n variables
def Cut(+n: Nat, +zs: Vs()) -> Data:
  Hp.Ex(Vs(), ws => Hp.Ex(Vs(), ys => Gc.And({zs == Gt.Lane.vars(ws, ys) : Vs()}, {List.length(&2, U32, ws) == n : Nat})))

def cut.con(+n: Nat, +y: U32, +rest: Vs(), h: Cut(n, rest)) -> Cut(1n+n, Con{y, rest}):
  (+ws, (+ys, (+e, +l))) = h
  (Con{y, ws}, (ys, (Equal.cong(Vs(), Vs(), t => Con{y, t}, rest, Gt.Lane.vars(ws, ys), e), Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, U32, ws), n, l))))

def cut(n: Nat, zs: Vs(), +l: Li.Le(n, List.length(&2, U32, zs))) -> Cut(n, zs):
  match n zs:
    case 0n +zs0:
      (Nil{}, (zs0, ({==}, {==})))
    case 1n+(+p) Nil{}:
      K.ff(Cut(1n+p, Nil{}), l)
    case 1n+(+p) Con{+y, +rest}:
      cut.con(p, y, rest, cut(p, rest, l))

def there(+ws: Vs(), +m: Nat, +i: U32, +e: {Bs.inc(m, 0) == i : U32}, +l: {List.length(&2, U32, ws) == 28n : Nat}, +k: Yes(Nat.is_lt(m, 28n))) -> Bs.Some.at(ws, i, 0):
  %e : Bs.Some.at(ws, _, 0)
  Bs.there(m, ws, 0, (%Equal.sym(Nat, List.length(&2, U32, ws), 28n, l) : Yes(Nat.is_lt(m, _)); k))

def cpu.some(+ws: Vs(), a: Bs.Some.at(ws, Ma.Pc(), 0), b: Bs.Some.at(ws, Ma.Fp(), 0), c: Bs.Some.at(ws, Ma.Alt(), 0), d: Bs.Some.at(ws, Ma.Sp(), 0), e: Bs.Some.at(ws, Ma.Acc(), 0)) -> Hp.Ex(S.Cpu, d1 => S.Vars.cpu(ws, d1)):
  match a b c d e:
    case Tuple{+a1, ha} Tuple{+b1, hb} Tuple{+c1, hc} Tuple{+d1, hd} Tuple{+e1, he}:
      (S.Cpu{a1, b1, c1, d1, e1}, (ha, (hb, (hc, (hd, he)))))

def cpu.there(+ws: Vs(), +l: {List.length(&2, U32, ws) == 28n : Nat}) -> Hp.Ex(S.Cpu, d1 => S.Vars.cpu(ws, d1)):
  cpu.some(ws, there(ws, U32.to_nat(Ma.Pc()), Ma.Pc(), {==}, l, {==}), there(ws, U32.to_nat(Ma.Fp()), Ma.Fp(), {==}, l, {==}), there(ws, U32.to_nat(Ma.Alt()), Ma.Alt(), {==}, l, {==}), there(ws, U32.to_nat(Ma.Sp()), Ma.Sp(), {==}, l, {==}), there(ws, U32.to_nat(Ma.Acc()), Ma.Acc(), {==}, l, {==}))

def goes.cut(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +full: Gt.Full(vs), +pc: U32, +z: S.Control.is(v, 0, 0), +hp: S.Vars.has(vs, Ma.Pc(), pc), +mk: {Me.Read(v, 3, pc) == Some{189} : Mu()}, +zs: Vs(), +u: Mm.Buffers, +r: Runs(Gt.Lane.vars(vs, Owns(two)), v, zs, u), h: Cut(28n, zs)) -> Went(two, vs, v):
  (+ws, (+ys, (+e, +l))) = h
  (ws, (u, ((Owns(two), (ys, ((z, (pc, (189, (hp, (mk, ({==}, {==})))))), (owns(two), (Equal.trans(Nat, List.length(&2, U32, ws), 28n, List.length(&2, U32, vs), l, Equal.sym(Nat, List.length(&2, U32, vs), 28n, full.len(vs, full))),
    (%e : Runs(Gt.Lane.vars(vs, Owns(two)), v, _, u); r)))))), (cpu.there(ws, l), (ys, (%e : Runs(Gt.Lane.vars(vs, Owns(two)), v, _, u); r))))))

def goes.next(+n: Lr.Nums, +two: Nat, +q: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +vs: Vs(), +full: Gt.Full(vs), +z: S.Control.is(v, 0, 0), +hp: S.Vars.has(vs, Ma.Pc(), pc), +mk: {Me.Read(v, 3, pc) == Some{189} : Mu()}, +left: U32, +run: U32,
  h: Tn.Nexts(n, q, fp, Rel(two), pc, lo, hi, base, end, e, Gt.Lane.vars(vs, Owns(two)), v, left, run, s, k)) -> Went(two, vs, v):
  (+zs, (+u, (_, (_, ((+does, (+mask, _)), _))))) = h
  goes.cut(two, vs, v, full, pc, z, hp, mk, zs, u, does, cut(28n, zs, K.le.trans(28n, 87n, List.length(&2, U32, zs), {==}, K.lt.le(U32.to_nat(G.Vars()), List.length(&2, U32, zs), Mt.same.size(Mt.Changed(), Gt.Lane.vars(vs, Owns(two)), zs, mask, owns.size(two, vs, full))))))

def goes.here(+n: Lr.Nums, +two: Nat, +q: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +vs: Vs(), +full: Gt.Full(vs), +room: Room(q, end), +fit: Fit(two, fp), +ord: Order(lo, hi, base, end), +z: S.Control.is(v, 0, 0), +hp: S.Vars.has(vs, Ma.Pc(), pc), +mk: {Me.Read(v, 3, pc) == Some{189} : Mu()},
  h: Hp.Ex(U32, left => Hp.Ex(U32, run => Tn.Here(n, q, fp, Rel(two), pc, lo, hi, base, end, e, Gt.Lane.vars(vs, Owns(two)), v, left, run, s, k)))) -> Went(two, vs, v):
  (+fq, +le) = room
  ((+differ, +apart), _) = fit
  (+a, (+b, +c)) = ord
  (+left, (+run, +h1)) = h
  goes.next(n, two, q, lo, hi, base, end, e, pc, fp, v, s, k, vs, full, z, hp, mk, left, run, Tn.next()(n)(q)(fp)(Rel(two))(pc)(lo)(hi)(base)(end)(e)(Gt.Lane.vars(vs, Owns(two)))(v)(left)(run)(s)(k)(fq)(le)(a)(b)(c)(differ)(apart)(h1))

def goes.open(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +vs: Vs(), +fit: Fit(two, fp), +ord: Order(lo, hi, base, end), h: At(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, v, s, k), fr: From(vs, S.Cpu{pc, fp, alt, sp, acc})) -> Went(two, vs, v):
  (+q, (+room, (+z, (+mr, +rest)))) = h
  (+full, (+c1, (+c2, _))) = fr
  +ps = Gt.Lane.vars(vs, Owns(two))
  +sz = owns.size(two, vs, full)
  goes.here(n, two, q, lo, hi, base, end, e, pc, fp, v, s, k, vs, full, room, fit, ord, z, c1, K.p2.fst({Me.Read(v, 3, pc) == Some{189} : Mu()}, {Me.Read(v, 3, U32.add(pc, 1)) == Some{2} : Mu()}, K.p2.fst(K.P2({Me.Read(v, 3, pc) == Some{189} : Mu()}, {Me.Read(v, 3, U32.add(pc, 1)) == Some{2} : Mu()}), K.P2({Me.Read(v, 3, U32.add(pc, 2)) == Some{0} : Mu()}, {Me.Read(v, 3, U32.add(pc, 3)) == Some{4} : Mu()}), K.p2.fst(Mt.Marked(v, pc, 2), Tn.Reads(v, fp), mr))),
    here(n, q, fp, Rel(two), pc, lo, hi, base, end, e, ps, v, s, k, Gt.at.app(vs, Owns(two), Ma.Pc(), 0, pc, c1), Gt.at.app(vs, Owns(two), Ma.Fp(), 0, fp, c2), Gt.own(vs, Owns(two), G.On(), 1, full, {==}, {==}), Gt.own(vs, Owns(two), G.Goes(), 0, full, {==}, {==}), Gt.own(vs, Owns(two), G.Again(), 0, full, {==}, {==}), Gt.own(vs, Owns(two), G.Rel(), Rel(two), full, {==}, {==}), sz, mr, rest,
      Bs.var.at(U32.to_nat(Ma.Left()), ps, Ma.Left(), {==}, {==}, sz), Bs.var.at(U32.to_nat(Ma.Run()), ps, Ma.Run(), {==}, {==}, sz)))

def goes() -> Goes.law():
  +n => +two => +lo => +hi => +base => +end => +e => +pc => +fp => +alt => +sp => +acc => +v => +s => +k => +vs => +fit => +ord => h => fr => goes.open(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, s, k, vs, fit, ord, h, fr)

# The end of a dispatch between two turns
# ---------------------------------------

# the memory has p pages
def Pages(+v: Mm.Buffers, +p: U32) -> Data:
  Gc.And(Yes(U32.is_lt(p, 65536)), {W.Size(v, 1) == Some{U32.mul(p, 16384)} : Mu()})

# what the host puts are pages, and no fewer than before
def Grown(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(Pages(v, p), Pages(w, q)), Yes(U32.is_le(p, q)))))

def More.of(+a: Nat, +b: Nat) -> Data:
  Hp.Ex(Nat, x => {b == Nat.add(a, x) : Nat})

def more.up(+a: Nat, +b: Nat, h: More.of(a, b)) -> More.of(1n+a, 1n+b):
  (+x, +e) = h
  (x, Equal.cong(Nat, Nat, n => 1n+n, b, Nat.add(a, x), e))

def more.of(a: Nat, b: Nat, +l: Gc.Le(a, b)) -> More.of(a, b):
  match a b:
    case 0n +b0:
      (b0, {==})
    case 1n+(+p) 0n:
      K.ff(More.of(1n+p, 0n), l)
    case 1n+(+p) 1n+(+q):
      more.up(p, q, more.of(p, q, l))

def Kept(+v: Mm.Buffers, +w: Mm.Buffers, +i: U32) -> Data:
  {Me.Read(w, 0, i) == Me.Read(v, 0, i) : Mu()}

def kept.at(+v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +m: Nat, +e: {U32.to_nat(i) == m : Nat}, h: {Me.Read(v, 0, Gu.U(m)) == Me.Read(w, 0, Gu.U(m)) : Mu()}) -> Kept(v, w, i):
  %Na.from.to(i) : Kept(v, w, _)
  %Equal.sym(Nat, U32.to_nat(i), m, e) : Kept(v, w, U32.from_nat(_))
  %Equal.sym(U32, U32.from_nat(m), Gu.U(m), Nm.u32.from(m)) : Kept(v, w, _)
  Equal.sym(Mu(), Me.Read(v, 0, Gu.U(m)), Me.Read(w, 0, Gu.U(m)), h)

def kept.low(+v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +l: Gc.Lt(U32.to_nat(i), 34n), +b: S.Words.both(23n, v, 0, 11n, w, 0, 11n), h: More.of(11n, U32.to_nat(i))) -> Kept(v, w, i):
  (+x, +e) = h
  kept.at(v, w, i, Nat.add(11n, x), e, Bh.both.at(23n, x, v, 0, 11n, w, (%e : Yes(Nat.is_lt(_, 34n)); l), b))

def kept.high(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +l: Gc.Lt(U32.to_nat(i), Sl.Slice.size(two)), +b: S.Words.both(Nat.sub(Sl.Slice.size(two), 39n), v, 0, 39n, w, 0, 39n), h: More.of(39n, U32.to_nat(i))) -> Kept(v, w, i):
  (+x, +e) = h
  kept.at(v, w, i, Nat.add(39n, x), e, Bh.both.at(Nat.sub(Sl.Slice.size(two), 39n), x, v, 0, 39n, w, (%e : Yes(Nat.is_lt(_, Sl.Slice.size(two))); l), b))

def kept.of(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +a: S.Words.both(23n, v, 0, 11n, w, 0, 11n), +b: S.Words.both(Nat.sub(Sl.Slice.size(two), 39n), v, 0, 39n, w, 0, 39n), h: Stays(two, i)) -> Kept(v, w, i):
  match h:
    case Inl{Tuple{+g, +l}}:
      kept.low(v, w, i, l, a, more.of(11n, U32.to_nat(i), g))
    case Inr{Tuple{+g, +l}}:
      kept.high(two, v, w, i, l, b, more.of(39n, U32.to_nat(i), g))

def Kept.all(xs: Vs(), +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And(Kept(v, w, i), Kept.all(rest, v, w))

def kept.all(xs: Vs(), +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +a: S.Words.both(23n, v, 0, 11n, w, 0, 11n), +b: S.Words.both(Nat.sub(Sl.Slice.size(two), 39n), v, 0, 39n, w, 0, 39n), h: Stay.all(xs, two)) -> Kept.all(xs, v, w):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+i, +rest} Tuple{s, more}:
      (kept.of(two, v, w, i, a, b, s), kept.all(rest, two, v, w, a, b, more))

# the memory has what it had
def longer(+c: U32, +v: Mm.Buffers, +w: Mm.Buffers, h: N.Longer(v, w, c), +o: U32, +x: U32, +r: {Me.Read(v, c, o) == Some{x} : Mu()}) -> {Me.Read(w, c, o) == Some{x} : Mu()}:
  (+z, (+hz, +b)) = h
  +l = {Tt.read.lt.size.of(Mm.Buffers.at(v, c), o, z, x, hz, r) : Yes(U32.is_lt(o, z))}
  +g = Bh.both.at(U32.to_nat(z), U32.to_nat(o), v, c, 0n, w, (%Na.lt.to(o, z) : Yes(_); l), b)
  Equal.trans(Mu(), Me.Read(w, c, o), Me.Read(v, c, o), Some{x}, (%Na.from.to(o) : {Me.Read(w, c, _) == Me.Read(v, c, _) : Mu()}; %Equal.sym(U32, U32.from_nat(U32.to_nat(o)), Gu.U(U32.to_nat(o)), Nm.u32.from(U32.to_nat(o))) : {Me.Read(w, c, _) == Me.Read(v, c, _) : Mu()};
    Equal.sym(Mu(), Me.Read(v, c, Gu.U(U32.to_nat(o))), Me.Read(w, c, Gu.U(U32.to_nat(o))), g)), r)

def word.long(+n: Lr.Nums, +x: Nt.Wd, +v: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +g: N.Longer(v, w, 1), h: Ls.Has(n, x, v, 1, i)) -> Ls.Has(n, x, w, 1, i):
  (+lo, (+hi, (r, (+a, +b)))) = h
  (lo, (hi, (r, (longer(1, v, w, g, Ls.At(i), lo, a), longer(1, v, w, g, U32.add(Ls.At(i), 1), hi, b)))))

def words.long(xs: List<&2, Nt.Wd>, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +g: N.Longer(v, w, 1), h: Ls.Words(xs, n, v, 1, i)) -> Ls.Words(xs, n, w, 1, i):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, more}:
      (word.long(n, x, v, w, i, g, a), words.long(rest, n, v, w, 1n+i, g, more))

def Div(+a: U32) -> Data:
  {U32.div(U32.mul(a, 16384), 16384) == a : U32}

def pages.one(+a: U32, +b: U32, +la: Div(a), +lb: Div(b), +e: {U32.mul(a, 16384) == U32.mul(b, 16384) : U32}) -> {a == b : U32}:
  Equal.trans(U32, a, U32.div(U32.mul(a, 16384), 16384), b, Equal.sym(U32, U32.div(U32.mul(a, 16384), 16384), a, la), (%Equal.sym(U32, U32.mul(a, 16384), U32.mul(b, 16384), e) : {U32.div(_, 16384) == b : U32}; lb))

def pages.up(+q: Nat, +p: U32, +t: U32, +fq: {Nm.fits(Nms.n16(), q) == True{} : Bool}, +same: {p == U32.from_nat(q) : U32}, +pt: Yes(U32.is_le(p, t))) -> Gc.Le(q, U32.to_nat(t)):
  %U321.to.from(q, Fn.small(Nms.n16(), q, {==}, fq)) : Gc.Le(_, U32.to_nat(t))
  %same : Gc.Le(U32.to_nat(_), U32.to_nat(t))
  %Na.le.to(p, t) : Yes(_)
  pt

# there is room for as many cells
def Roomy(+w: Mm.Buffers, +end: Nat) -> Data:
  Hp.Ex(Nat, q2 => Gc.And(Room(q2, end), {W.Size(w, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Mu()}))

def room.more(+q: Nat, +end: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +r: Room(q, end), +z: {W.Size(v, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Mu()}, h: Grown(v, w)) -> Roomy(w, end):
  (+fq, +le) = r
  (+p, (+t, (((+lp, +zp), (+lt, +zt)), +pt))) = h
  +same = pages.one(p, U32.from_nat(q), Bl.pages.back(p, lp), Gw.div.mul.page(q, fq), K.some.inj(U32, U32.mul(p, 16384), U32.mul(U32.from_nat(q), 16384), Equal.trans(Mu(), Some{U32.mul(p, 16384)}, W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Equal.sym(Mu(), W.Size(v, 1), Some{U32.mul(p, 16384)}, zp), z)))
  (U32.to_nat(t), ((Bt.u32.lt_most.fits16(t, lt), K.le.trans(end, Q.times2(13n, q), Q.times2(13n, U32.to_nat(t)), le, Dou.times2.le(13n, q, U32.to_nat(t), pages.up(q, p, t, fq, same, pt)))),
    (%Equal.sym(U32, U32.from_nat(U32.to_nat(t)), t, Na.from.to(t)) : {W.Size(w, 1) == Some{U32.mul(_, 16384)} : Mu()}; zt)))

# FACT host: the lane is where it was, with the same work left
def Host.law() -> Type:
  @+n: Lr.Nums -> @+two: Nat -> @+lo: Nat -> @+hi: Nat -> @+base: Nat -> @+end: Nat -> @+e: Ps.Pass -> @+pc: U32 -> @+fp: U32 -> @+alt: U32 -> @+sp: U32 -> @+acc: U32 -> @+v: Mm.Buffers -> @+w: Mm.Buffers -> @+s: Ts.Kept -> @+k: Nat ->
    Fit(two, fp) -> At(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, v, s, k) -> N.Break.puts(v, w, two) -> Grown(v, w) -> At(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, w, s, k)

def held(+v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, e: Kept(v, w, i), h: {Me.Read(v, 0, i) == Some{x} : Mu()}) -> {Me.Read(w, 0, i) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(w, 0, i), Me.Read(v, 0, i), Some{x}, e, h)

def there.held(+v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +e: Kept(v, w, i), h: Tn.There(v, i)) -> Tn.There(w, i):
  (+x, r) = h
  (x, held(v, w, i, x, e, r))

def control.held(s: Ts.Kept, +v: Mm.Buffers, +w: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, a: Kept(v, w, 20), b: Kept(v, w, 22), c: Kept(v, w, 24), d: Kept(v, w, Ts.Local(fp)), e: Kept(v, w, Ts.Follow(rel)), f: Kept(v, w, Ts.Many(rel)), g: Kept(v, w, Ts.From(rel)), i: Kept(v, w, Ts.Into(rel)), h: Ts.Control(v, fp, rel, lo, hi, s)) -> Ts.Control(w, fp, rel, lo, hi, s):
  match s h:
    case Ts.Kept{_, +top, +x, +last, +k, _, _} Tuple{Tuple{h1, h2}, Tuple{Tuple{h3, h4}, Tuple{Tuple{h5, h6}, Tuple{+y, Tuple{+z, Tuple{Tuple{h7, h8}, rest}}}}}}:
      ((held(v, w, 20, Cd.Low8(lo), a, h1), held(v, w, 22, Cd.Low8(hi), b, h2)), ((held(v, w, 24, Cd.Low8(top), c, h3), held(v, w, Ts.Local(fp), Cd.Low8(x), d, h4)), ((held(v, w, Ts.Follow(rel), Me.Bit(last), e, h5), held(v, w, Ts.Many(rel), U32.from_nat(k), f, h6)),
        (y, (z, ((held(v, w, Ts.From(rel), y, g, h7), held(v, w, Ts.Into(rel), z, i, h8)), rest))))))

def code.held(+v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, +e: Tm.Same(v, w, 3), h: {Me.Read(v, 3, i) == Some{x} : Mu()}) -> {Me.Read(w, 3, i) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(w, 3, i), Me.Read(v, 3, i), Some{x}, Tm.same.read(v, w, 3, i, e), h)

def marked.held(+v: Mm.Buffers, +w: Mm.Buffers, +pc: U32, +e: Tm.Same(v, w, 3), h: Mt.Marked(v, pc, 2)) -> Mt.Marked(w, pc, 2):
  ((a, b), (c, d)) = h
  ((code.held(v, w, pc, 189, e, a), code.held(v, w, U32.add(pc, 1), 2, e, b)), (code.held(v, w, U32.add(pc, 2), 0, e, c), code.held(v, w, U32.add(pc, 3), 4, e, d)))

def host.new(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +w: Mm.Buffers, +s: Ts.Kept, +k: Nat, +z: S.Control.is(w, 0, 0), +c3: Tm.Same(v, w, 3), +long: N.Longer(v, w, 1), all: Kept.all(Words(two, fp), v, w), mk: Mt.Marked(v, pc, 2), rd: Tn.Reads(v, fp),
  cells: Ls.Words(Ts.Kept.words(s), n, v, 1, 0n), big: {Nm.fits(Nms.n31(), Nv.Wds.length(Ts.Kept.words(s))) == True{} : Bool}, ctl: Ts.Control(v, fp, Rel(two), lo, hi, s), rest: Gc.And(Gc.And(Ts.Rest(lo, hi, base, s), Sp.Inv(Ts.Kept.pass(s), base, end)), Rw.Ends(k, Ts.Kept.pass(s), lo, hi, end, e)), r: Roomy(w, end)) -> At(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, w, s, k):
  (a, (b, (c, (d, (+d1, (+l2, (+l3, (f, (g, (i, (j, _))))))))))) = all
  (r1, (r2, r3)) = rd
  (+q, (room, size)) = r
  (q, (room, (z, ((marked.held(v, w, pc, c3, mk), (there.held(v, w, B.Local(fp, 2), l2, r1), (there.held(v, w, U32.add(B.Local(fp, 2), 1), l3, r2), there.held(v, w, U32.add(B.Local(fp, 0), 1), d1, r3)))),
    (((words.long(Ts.Kept.words(s), n, v, w, 0n, long, cells), (size, big)), control.held(s, v, w, fp, Rel(two), lo, hi, a, b, c, d, f, g, i, j, ctl)), rest)))))

def host.open(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +w: Mm.Buffers, +s: Ts.Kept, +k: Nat, fit: Fit(two, fp), h: At(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, v, s, k), b: N.Break.puts(v, w, two), g: Grown(v, w)) -> At(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, w, s, k):
  (_, (stay, _)) = fit
  (+q, (+room, (_, ((mk, rd), (((cells, (+size, big)), ctl), rest))))) = h
  ((+z, (+low, (_, (_, (_, (+high, (_, (_, (+long, (_, +c3)))))))))), _) = b
  host.new(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, w, s, k, z, c3, long, kept.all(Words(two, fp), two, v, w, low, high, stay), mk, rd, cells, big, ctl, rest, room.more(q, end, v, w, room, size, g))

def host() -> Host.law():
  +n => +two => +lo => +hi => +base => +end => +e => +pc => +fp => +alt => +sp => +acc => +v => +w => +s => +k => fit => h => b => g => host.open(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, w, s, k, fit, h, b, g)

# A whole piece
# -------------

# d, u: where the machine is after a turn with a mark, and the buffers. w: the buffers after the end of a dispatch
type Act is Data:
  Act.bulk{d: S.Cpu, u: Mm.Buffers}
  Act.host{w: Mm.Buffers}

def Acts() -> Data:
  List<&2, Act>

def From.two(+two: Nat, +vs: Vs(), +d: S.Cpu) -> Data:
  Gc.And(Gt.Full(vs), Gc.And(S.Vars.cpu(vs, d), {Me.At(U32, vs, Ma.Two(), 0) == Some{Gu.U(two)} : Mu()}))

# the acts ms go from the machine d and the buffers v to d2 and u2
def Piece(ms: Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +u2: Mm.Buffers) -> Data:
  match ms:
    case Nil{}:
      Gc.And({d2 == d : S.Cpu}, {u2 == v : Mm.Buffers})
    case Con{Act.bulk{+d1, +u}, rest}:
      Gc.And(Hp.Ex(Vs(), vs => Hp.Ex(Vs(), ws => Gc.And(From.two(two, vs, d), Gc.And(N.Bulk(two, vs, v, ws, u), S.Vars.cpu(ws, d1))))), Piece(rest, two, d1, u, d2, u2))
    case Con{Act.host{+w}, rest}:
      Gc.And(Gc.And(N.Break.puts(v, w, two), Grown(v, w)), Piece(rest, two, d, w, d2, u2))

# the instruction after the marked one has no mark
def Plain(+v: Mm.Buffers, +pc: U32) -> Data:
  Hp.Ex(U32, c => Gc.And({Me.Read(v, 3, U32.add(pc, 4)) == Some{c} : Mu()}, {U32.is_eq(U32.and(c, 128), 128) == False{} : Bool}))

# the machine z is in the scan that starts at the marked instruction of d, or behind it
def Stand(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +d: S.Cpu, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And({z == d : S.Cpu}, Hp.Ex(Ts.Kept, s => Hp.Ex(Nat, k => At(n, two, lo, hi, base, end, e, d, v, s, k)))), Gc.And({z == Cpu.next(d) : S.Cpu}, Over(n, two, end, e, d, v)))

# the words that no act of the piece changes: those of the memory outside of lo to hi and of base to end, the arrays, the code, and in control the status and all that the host leaves alone but for the six words of a scan
def Safe(+two: Nat, +fp: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +b: U32, +o: U32) -> Data:
  Gc.Alt({b == 3 : U32}, Gc.Alt({b == 2 : U32}, Gc.Alt(Gc.And({b == 1 : U32}, Gc.And(Sp.Off(o, lo, hi), Sp.Off(o, base, end))), Gc.And({b == 0 : U32}, Gc.And(Stays(two, o), {Ts.Among(Ts.Writes(fp, Rel(two)), o) == False{} : Bool})))))

def Act.buffers(a: Act) -> Mm.Buffers:
  match a:
    case Act.bulk{_, u}:
      u
    case Act.host{w}:
      w

# after each act the word o of the buffer b is x
def Word.all(ms: Acts(), +b: U32, +o: U32, +x: U32) -> Data:
  match ms:
    case Nil{}:
      Unit
    case Con{+a, rest}:
      Gc.And({Me.Read(Act.buffers(a), b, o) == Some{x} : Mu()}, Word.all(rest, b, o, x))

# LAW piece: the lane is somewhere in the scan after the acts ms. Then it can go on in bulk to the end
def Piece.law() -> Type:
  @+n: Lr.Nums -> @+two: Nat -> @+lo: Nat -> @+hi: Nat -> @+base: Nat -> @+end: Nat -> @+e: Ps.Pass -> @+pc: U32 -> @+fp: U32 -> @+alt: U32 -> @+sp: U32 -> @+acc: U32 -> @+v: Mm.Buffers -> @+s: Ts.Kept -> @+k: Nat -> @+ms: Acts() -> @+z: S.Cpu -> @+u: Mm.Buffers ->
    Fit(two, fp) -> Order(lo, hi, base, end) -> Plain(v, pc) -> At(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, v, s, k) -> Piece(ms, two, S.Cpu{pc, fp, alt, sp, acc}, v, z, u) ->
      Hp.Ex(Acts(), m2 => Hp.Ex(Mm.Buffers, u2 => Gc.And(Piece(m2, two, z, u, S.Cpu{U32.add(pc, 4), fp, alt, sp, acc}, u2), Over(n, two, end, e, S.Cpu{pc, fp, alt, sp, acc}, u2))))

# LAW inside: no act changes a word that is safe, and the status is 0 after each
def Inside.law() -> Type:
  @+n: Lr.Nums -> @+two: Nat -> @+lo: Nat -> @+hi: Nat -> @+base: Nat -> @+end: Nat -> @+e: Ps.Pass -> @+pc: U32 -> @+fp: U32 -> @+alt: U32 -> @+sp: U32 -> @+acc: U32 -> @+v: Mm.Buffers -> @+z: S.Cpu -> @+ms: Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers ->
    Fit(two, fp) -> Order(lo, hi, base, end) -> Plain(v, pc) -> Stand(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, z, v) -> Piece(ms, two, z, v, z2, u) -> Gc.And(Word.all(ms, 0, 0, 0), Stand(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, z2, u)) &
      (@+b: U32 -> @+o: U32 -> @+x: U32 -> Safe(two, fp, lo, hi, base, end, b, o) -> {Me.Read(v, b, o) == Some{x} : Mu()} -> Word.all(ms, b, o, x))

# One act
# -------

# the code stays when a turn or the host changes something else
def plain.held(+v: Mm.Buffers, +w: Mm.Buffers, +pc: U32, e: {Me.Read(w, 3, U32.add(pc, 4)) == Me.Read(v, 3, U32.add(pc, 4)) : Mu()}, h: Plain(v, pc)) -> Plain(w, pc):
  (+c, (r, m)) = h
  (c, (Equal.trans(Mu(), Me.Read(w, 3, U32.add(pc, 4)), Me.Read(v, 3, U32.add(pc, 4)), Some{c}, e, r), m))

def no.mark(-G: Type, +c: U32, +a: {U32.and(c, 128) == 128 : U32}, b: {U32.is_eq(U32.and(c, 128), 128) == False{} : Bool}) -> G:
  K.ft(G, (%a : {U32.is_eq(_, 128) == False{} : Bool}; b))

# no turn with a mark starts behind the marked instruction
def no.bulk(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +pc: U32, -G: Type, hp: Plain(v, pc), cp: S.Vars.has(vs, Ma.Pc(), U32.add(pc, 4)), b: N.Bulk(two, vs, v, ws, u)) -> G:
  (+c, (+r, +m)) = hp
  (_, (_, ((_, (+p2, (+k, (+h2, (+r2, (_, +m2)))))), _))) = b
  +same = at.one(p2, U32.add(pc, 4), Me.At(U32, vs, Ma.Pc(), 0), h2, cp)
  +kc = {at.one(k, c, Me.Read(v, 3, U32.add(pc, 4)), (%same : {Me.Read(v, 3, _) == Some{k} : Mu()}; r2), r) : {k == c : U32}}
  no.mark(G, c, (%kc : {U32.and(_, 128) == 128 : U32}; m2), m)

def stand.after(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +d: S.Cpu, +s: Ts.Kept, +k: Nat, +d1: S.Cpu, +u: Mm.Buffers, h: After(n, two, lo, hi, base, end, e, d, s, k, d1, u)) -> Stand(n, two, lo, hi, base, end, e, d, d1, u):
  match h:
    case Inl{Tuple{e1, Tuple{+s2, Tuple{+k2, Tuple{a, _}}}}}:
      Inl{(e1, (s2, (k2, a)))}
    case Inr{o}:
      Inr{o}

def from.one(+two: Nat, +vs: Vs(), +d: S.Cpu, h: From.two(two, vs, d)) -> From(vs, d):
  (a, (b, _)) = h
  (a, b)

def code.else(+v: Mm.Buffers, +u: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +o: U32, els: Ts.Else(v, u, fp, rel, lo, hi, base, end)) -> {Me.Read(u, 3, o) == Me.Read(v, 3, o) : Mu()}:
  els(3)(o)(Inl{{==}})({==})

# the end of a dispatch after the last turn with a mark
def over.new(+n: Lr.Nums, +two: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +w: Mm.Buffers, +z: S.Control.is(w, 0, 0), +long: N.Longer(v, w, 1), all: Kept.all(Words(two, fp), v, w), cells: Ls.Words(Ps.Pass.words(e), n, v, 1, 0n), big: {Nm.fits(Nms.n31(), Nv.Wds.length(Ps.Pass.words(e))) == True{} : Bool},
  h1: Ts.Holds(v, 24, Cd.Low8(Ps.Pass.up(e))), h2: Ts.Holds(v, B.Local(fp, 0), Cd.Low8(Tb.Pass.x(e))), h3: Ts.Holds(v, Ts.Follow(Rel(two)), 0), h4: Ts.Holds(v, Ts.Many(Rel(two)), 0), r: Roomy(w, end)) -> Over(n, two, end, e, S.Cpu{pc, fp, alt, sp, acc}, w):
  (_, (_, (c, (d, (_, (_, (_, (f, (g, _))))))))) = all
  (+q, (room, size)) = r
  (q, (room, (z, ((words.long(Ps.Pass.words(e), n, v, w, 0n, long, cells), (size, big)), ((held(v, w, 24, Cd.Low8(Ps.Pass.up(e)), c, h1), held(v, w, B.Local(fp, 0), Cd.Low8(Tb.Pass.x(e)), d, h2)), (held(v, w, Ts.Follow(Rel(two)), 0, f, h3), held(v, w, Ts.Many(Rel(two)), 0, g, h4)))))))

def over.host(+n: Lr.Nums, +two: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +w: Mm.Buffers, fit: Fit(two, fp), h: Over(n, two, end, e, S.Cpu{pc, fp, alt, sp, acc}, v), b: N.Break.puts(v, w, two), g: Grown(v, w)) -> Over(n, two, end, e, S.Cpu{pc, fp, alt, sp, acc}, w):
  (_, (stay, _)) = fit
  (+q, (+room, (_, ((cells, (+size, big)), ((h1, h2), (h3, h4)))))) = h
  ((+z, (+low, (_, (_, (_, (+high, (_, (_, (+long, _))))))))), _) = b
  over.new(n, two, end, e, pc, fp, alt, sp, acc, v, w, z, long, kept.all(Words(two, fp), two, v, w, low, high, stay), cells, big, h1, h2, h3, h4, room.more(q, end, v, w, room, size, g))

def host.code(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +o: U32, b: N.Break.puts(v, w, two)) -> {Me.Read(w, 3, o) == Me.Read(v, 3, o) : Mu()}:
  ((_, (_, (_, (_, (_, (_, (_, (_, (_, (_, c3)))))))))), _) = b
  Tm.same.read(v, w, 3, o, c3)

# After an act
# ------------

def Out(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +z: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.And(Stand(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, z, u), Plain(u, pc))

def out.stand(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +z: S.Cpu, +u: Mm.Buffers, h: Out(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z, u)) -> Stand(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, z, u):
  (a, _) = h
  a

def out.plain(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +z: S.Cpu, +u: Mm.Buffers, h: Out(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z, u)) -> Plain(u, pc):
  (_, b) = h
  b

def from.pc(+vs: Vs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, h: From(vs, S.Cpu{pc, fp, alt, sp, acc})) -> S.Vars.has(vs, Ma.Pc(), pc):
  (_, (a, _)) = h
  a

def out.turn(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +d1: S.Cpu, +u: Mm.Buffers, +pl: Plain(v, pc), h: After(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, s, k, d1, u) & Ts.Else(v, u, fp, Rel(two), lo, hi, base, end)) -> Out(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, d1, u):
  (a, els) = h
  (stand.after(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, s, k, d1, u, a), plain.held(v, u, pc, code.else(v, u, fp, Rel(two), lo, hi, base, end, U32.add(pc, 4), els), pl))

def out.bulk(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +z: S.Cpu, +vs: Vs(), +ws: Vs(), +d1: S.Cpu, +u: Mm.Buffers, +fit: Fit(two, fp), +ord: Order(lo, hi, base, end), +pl: Plain(v, pc), +c: S.Vars.cpu(ws, d1), +b: N.Bulk(two, vs, v, ws, u),
  st: Stand(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, z, v), fr: From(vs, z)) -> Out(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, d1, u):
  match st:
    case Inl{Tuple{+ez, Tuple{+s, Tuple{+k, +a}}}}:
      out.turn(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, s, k, d1, u, pl, turn.open(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, s, k, vs, ws, u, d1, fit, ord, a, (%ez : From(vs, _); fr), b, c))
    case Inr{Tuple{+ez, _}}:
      no.bulk(two, vs, v, ws, u, pc, Out(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, d1, u), pl, from.pc(vs, U32.add(pc, 4), fp, alt, sp, acc, (%ez : From(vs, _); fr)), b)

def out.host(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +z: S.Cpu, +w: Mm.Buffers, +fit: Fit(two, fp), +pl: Plain(v, pc), +b: N.Break.puts(v, w, two), +g: Grown(v, w), st: Stand(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, z, v)) -> Out(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z, w):
  match st:
    case Inl{Tuple{+ez, Tuple{+s, Tuple{+k, +a}}}}:
      (Inl{(ez, (s, (k, host.open(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, w, s, k, fit, a, b, g))))}, plain.held(v, w, pc, host.code(v, w, two, U32.add(pc, 4), b), pl))
    case Inr{Tuple{+ez, +o}}:
      (Inr{(ez, over.host(n, two, end, e, pc, fp, alt, sp, acc, v, w, fit, o, b, g))}, plain.held(v, w, pc, host.code(v, w, two, U32.add(pc, 4), b), pl))

def status(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +z: S.Cpu, +u: Mm.Buffers, st: Stand(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, z, u)) -> {Me.Read(u, 0, 0) == Some{0} : Mu()}:
  match st:
    case Inl{Tuple{_, Tuple{+s, Tuple{+k, Tuple{+q, Tuple{_, Tuple{c, _}}}}}}}:
      c
    case Inr{Tuple{_, Tuple{+q, Tuple{_, Tuple{c, _}}}}}:
      c

# After the acts
# --------------

def Passed(+ms: Acts(), +n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +z2: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.And(Word.all(ms, 0, 0, 0), Out(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z2, u))

def passed.con(+a: Act, +ms: Acts(), +n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +z2: S.Cpu, +u: Mm.Buffers, c: {Me.Read(Act.buffers(a), 0, 0) == Some{0} : Mu()}, h: Passed(ms, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z2, u)) -> Passed(Con{a, ms}, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z2, u):
  (w, o) = h
  ((c, w), o)

def passed(ms: Acts(), +n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +z: S.Cpu, +z2: S.Cpu, +u: Mm.Buffers, +fit: Fit(two, fp), +ord: Order(lo, hi, base, end), +o: Out(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z, v), h: Piece(ms, two, z, v, z2, u)) -> Passed(ms, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z2, u):
  match ms h:
    case Nil{} Tuple{+a, +b}:
      %Equal.sym(S.Cpu, z2, z, a) : Passed(Nil{}, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, _, u)
      %Equal.sym(Mm.Buffers, u, v, b) : Passed(Nil{}, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z, _)
      (Unit{}, o)
    case Con{Act.bulk{+d1, +u1}, +rest} Tuple{Tuple{+vs, Tuple{+ws, Tuple{fr, Tuple{+b, +c}}}}, more}:
      +o1 = out.bulk(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, z, vs, ws, d1, u1, fit, ord, out.plain(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z, v, o), c, b, out.stand(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z, v, o), from.one(two, vs, z, fr))
      passed.con(Act.bulk{d1, u1}, rest, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z2, u, status(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, d1, u1, out.stand(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, d1, u1, o1)), passed(rest, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, u1, d1, z2, u, fit, ord, o1, more))
    case Con{Act.host{+w}, +rest} Tuple{Tuple{+b, +g}, more}:
      +o1 = out.host(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, z, w, fit, out.plain(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z, v, o), b, g, out.stand(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z, v, o))
      passed.con(Act.host{w}, rest, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z2, u, status(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z, w, out.stand(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z, w, o1)), passed(rest, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, w, z, z2, u, fit, ord, o1, more))

# LAW inside
# ----------

# one act keeps a safe word
def safe.turn(+two: Nat, +fp: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +o: U32, els: Ts.Else(v, u, fp, Rel(two), lo, hi, base, end), h: Safe(two, fp, lo, hi, base, end, b, o)) -> {Me.Read(u, b, o) == Me.Read(v, b, o) : Mu()}:
  match h:
    case Inl{+e3}:
      %Equal.sym(U32, b, 3, e3) : {Me.Read(u, _, o) == Me.Read(v, _, o) : Mu()}
      els(3)(o)(Inl{{==}})({==})
    case Inr{Inl{+e2}}:
      %Equal.sym(U32, b, 2, e2) : {Me.Read(u, _, o) == Me.Read(v, _, o) : Mu()}
      els(2)(o)(Inl{{==}})({==})
    case Inr{Inr{Inl{Tuple{+e1, off}}}}:
      %Equal.sym(U32, b, 1, e1) : {Me.Read(u, _, o) == Me.Read(v, _, o) : Mu()}
      els(1)(o)(Inr{off})({==})
    case Inr{Inr{Inr{Tuple{+e0, Tuple{_, no}}}}}:
      %Equal.sym(U32, b, 0, e0) : {Me.Read(u, _, o) == Me.Read(v, _, o) : Mu()}
      els(0)(o)(Inl{{==}})(no)

def Has.word(+u: Mm.Buffers, +b: U32, +o: U32, +x: U32) -> Data:
  {Me.Read(u, b, o) == Some{x} : Mu()}

def safe.host(+two: Nat, +fp: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +o: U32, +x: U32, p: N.Break.puts(v, w, two), h: Safe(two, fp, lo, hi, base, end, b, o), +r: Has.word(v, b, o, x)) -> Has.word(w, b, o, x):
  match p h:
    case Tuple{Tuple{_, Tuple{+low, Tuple{_, Tuple{_, Tuple{_, Tuple{+high, Tuple{_, Tuple{_, Tuple{+l1, Tuple{+l2, +c3}}}}}}}}}}, _} Inl{+e3}:
      Equal.trans(Mu(), Me.Read(w, b, o), Me.Read(v, b, o), Some{x}, (%Equal.sym(U32, b, 3, e3) : {Me.Read(w, _, o) == Me.Read(v, _, o) : Mu()}; Tm.same.read(v, w, 3, o, c3)), r)
    case Tuple{Tuple{_, Tuple{+low, Tuple{_, Tuple{_, Tuple{_, Tuple{+high, Tuple{_, Tuple{_, Tuple{+l1, Tuple{+l2, +c3}}}}}}}}}}, _} Inr{Inl{+e2}}:
      %Equal.sym(U32, b, 2, e2) : Has.word(w, _, o, x)
      longer(2, v, w, l2, o, x, (%e2 : Has.word(v, _, o, x); r))
    case Tuple{Tuple{_, Tuple{+low, Tuple{_, Tuple{_, Tuple{_, Tuple{+high, Tuple{_, Tuple{_, Tuple{+l1, Tuple{+l2, +c3}}}}}}}}}}, _} Inr{Inr{Inl{Tuple{+e1, _}}}}:
      %Equal.sym(U32, b, 1, e1) : Has.word(w, _, o, x)
      longer(1, v, w, l1, o, x, (%e1 : Has.word(v, _, o, x); r))
    case Tuple{Tuple{_, Tuple{+low, Tuple{_, Tuple{_, Tuple{_, Tuple{+high, Tuple{_, Tuple{_, Tuple{+l1, Tuple{+l2, +c3}}}}}}}}}}, _} Inr{Inr{Inr{Tuple{+e0, Tuple{st, _}}}}}:
      Equal.trans(Mu(), Me.Read(w, b, o), Me.Read(v, b, o), Some{x}, (%Equal.sym(U32, b, 0, e0) : {Me.Read(w, _, o) == Me.Read(v, _, o) : Mu()}; kept.of(two, v, w, o, low, high, st)), r)

def safe.second(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +d1: S.Cpu, +u: Mm.Buffers, +b: U32, +o: U32, +sf: Safe(two, fp, lo, hi, base, end, b, o), h: After(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, s, k, d1, u) & Ts.Else(v, u, fp, Rel(two), lo, hi, base, end)) -> {Me.Read(u, b, o) == Me.Read(v, b, o) : Mu()}:
  (_, els) = h
  safe.turn(two, fp, lo, hi, base, end, v, u, b, o, els, sf)

def safe.bulk(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +z: S.Cpu, +vs: Vs(), +ws: Vs(), +d1: S.Cpu, +u: Mm.Buffers, +b: U32, +o: U32, +sf: Safe(two, fp, lo, hi, base, end, b, o), +fit: Fit(two, fp), +ord: Order(lo, hi, base, end), +pl: Plain(v, pc), +c: S.Vars.cpu(ws, d1), +t: N.Bulk(two, vs, v, ws, u),
  st: Stand(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, z, v), fr: From(vs, z)) -> {Me.Read(u, b, o) == Me.Read(v, b, o) : Mu()}:
  match st:
    case Inl{Tuple{+ez, Tuple{+s, Tuple{+k, +a}}}}:
      safe.second(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, s, k, d1, u, b, o, sf, turn.open(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, s, k, vs, ws, u, d1, fit, ord, a, (%ez : From(vs, _); fr), t, c))
    case Inr{Tuple{+ez, _}}:
      no.bulk(two, vs, v, ws, u, pc, {Me.Read(u, b, o) == Me.Read(v, b, o) : Mu()}, pl, from.pc(vs, U32.add(pc, 4), fp, alt, sp, acc, (%ez : From(vs, _); fr)), t)

def safe(ms: Acts(), +n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +z: S.Cpu, +z2: S.Cpu, +u: Mm.Buffers, +b: U32, +o: U32, +x: U32, +sf: Safe(two, fp, lo, hi, base, end, b, o), +fit: Fit(two, fp), +ord: Order(lo, hi, base, end), +i: Out(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z, v), +r: Has.word(v, b, o, x), h: Piece(ms, two, z, v, z2, u)) -> Word.all(ms, b, o, x):
  match ms h:
    case Nil{} _:
      Unit{}
    case Con{Act.bulk{+d1, +u1}, +rest} Tuple{Tuple{+vs, Tuple{+ws, Tuple{+fr, Tuple{+t, +c}}}}, more}:
      +pl = out.plain(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z, v, i)
      +st = out.stand(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z, v, i)
      +f1 = from.one(two, vs, z, fr)
      +i1 = out.bulk(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, z, vs, ws, d1, u1, fit, ord, pl, c, t, st, f1)
      +r1 = {Equal.trans(Mu(), Me.Read(u1, b, o), Me.Read(v, b, o), Some{x}, safe.bulk(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, z, vs, ws, d1, u1, b, o, sf, fit, ord, pl, c, t, st, f1), r) : Has.word(u1, b, o, x)}
      (r1, safe(rest, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, u1, d1, z2, u, b, o, x, sf, fit, ord, i1, r1, more))
    case Con{Act.host{+w}, +rest} Tuple{Tuple{+t, +g}, more}:
      +i1 = out.host(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, z, w, fit, out.plain(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z, v, i), t, g, out.stand(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z, v, i))
      +r1 = safe.host(two, fp, lo, hi, base, end, v, w, b, o, x, t, sf, r)
      (r1, safe(rest, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, w, z, z2, u, b, o, x, sf, fit, ord, i1, r1, more))

def first(+ms: Acts(), +n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +z2: S.Cpu, +u: Mm.Buffers, h: Passed(ms, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z2, u)) -> Gc.And(Word.all(ms, 0, 0, 0), Stand(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, z2, u)):
  (a, (b, _)) = h
  (a, b)

def inside() -> Inside.law():
  +n => +two => +lo => +hi => +base => +end => +e => +pc => +fp => +alt => +sp => +acc => +v => +z => +ms => +z2 => +u => +fit => +ord => +pl => +st => +h =>
    (first(ms, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z2, u, passed(ms, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, z, z2, u, fit, ord, (st, pl), h)), +b => +o => +x => +sf => +r => safe(ms, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, z, z2, u, b, o, x, sf, fit, ord, (st, pl), r, h))

# LAW piece
# ---------

# the acts are all turns with a mark
def Bulks(ms: Acts()) -> Data:
  match ms:
    case Nil{}:
      Unit
    case Con{Act.bulk{_, _}, rest}:
      Bulks(rest)
    case Con{Act.host{_}, _}:
      Empty

def Finish(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers) -> Data:
  Hp.Ex(Acts(), m2 => Hp.Ex(Mm.Buffers, u2 => Gc.And(Bulks(m2), Gc.And(Piece(m2, two, S.Cpu{pc, fp, alt, sp, acc}, v, S.Cpu{U32.add(pc, 4), fp, alt, sp, acc}, u2), Over(n, two, end, e, S.Cpu{pc, fp, alt, sp, acc}, u2)))))

# from any place of the scan with fewer steps left than k
def Fewer(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +k: Nat) -> Type:
  @+v: Mm.Buffers -> @+s: Ts.Kept -> @+j: Nat -> Li.Le(1n+j, k) -> At(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, v, s, j) -> Finish(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v)

def finish.con(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +u: Mm.Buffers, +vs: Vs(), +ws: Vs(), +b: N.Bulk(two, vs, v, ws, u), +c: S.Vars.cpu(ws, S.Cpu{pc, fp, alt, sp, acc}), +fr: From.two(two, vs, S.Cpu{pc, fp, alt, sp, acc}), h: Finish(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, u)) -> Finish(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v):
  (+m2, (+u2, (bs, (pi, o)))) = h
  (Con{Act.bulk{S.Cpu{pc, fp, alt, sp, acc}, u}, m2}, (u2, (bs, (((vs, (ws, (fr, (b, c)))), pi), o))))

def few.no(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32) -> Fewer(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, 0n):
  +v => +s => +j => l => a => K.ff(Finish(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v), l)

def after.of(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +d1: S.Cpu, +u: Mm.Buffers, h: After(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, s, k, d1, u) & Ts.Else(v, u, fp, Rel(two), lo, hi, base, end)) -> After(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, s, k, d1, u):
  (a, _) = h
  a

def piece.stand(+ms: Acts(), +n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +z2: S.Cpu, +u: Mm.Buffers, h: Passed(ms, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z2, u)) -> Stand(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, z2, u):
  (_, (b, _)) = h
  b

# from any place with no more steps left than k, and fewer than l words to copy
def Again(+l: Nat, +n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +k: Nat) -> Type:
  @+u: Mm.Buffers -> @+s2: Ts.Kept -> @+j2: Nat -> Li.Le(j2, k) -> Li.Le(1n+Ts.Kept.left(s2), l) -> At(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, u, s2, j2) -> Fewer(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, k) -> Finish(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, u)

def finish.shorter(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +u: Mm.Buffers, +s: Ts.Kept, +j: Nat, +k: Nat, +l: Nat, +s2: Ts.Kept, +j2: Nat, +jk: Li.Le(j, k), +le: Li.Le(Ts.Kept.left(s), l), a: At(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, u, s2, j2), ih: Fewer(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, k), again: Again(l, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, k), h: Tn.Shorter(j, j2, s, s2)) -> Finish(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, u):
  match h:
    case Inl{+x}:
      ih(u)(s2)(j2)(K.le.trans(1n+j2, j, k, x, jk))(a)
    case Inr{Tuple{+x, +y}}:
      again(u)(s2)(j2)(K.le.trans(j2, j, k, x, jk))(K.le.trans(1n+Ts.Kept.left(s2), Ts.Kept.left(s), l, y, le))(a)(ih)

def finish.after(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Ts.Kept, +j: Nat, +k: Nat, +l: Nat, +vs: Vs(), +ws: Vs(), +d1: S.Cpu, +u: Mm.Buffers, +b: N.Bulk(two, vs, v, ws, u), +c: S.Vars.cpu(ws, d1), +fr: From.two(two, vs, S.Cpu{pc, fp, alt, sp, acc}), +jk: Li.Le(j, k), +le: Li.Le(Ts.Kept.left(s), l), ih: Fewer(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, k), again: Again(l, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, k), h: After(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, s, j, d1, u)) -> Finish(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v):
  match h:
    case Inl{Tuple{+ez, Tuple{+s2, Tuple{+j2, Tuple{a, sh}}}}}:
      finish.con(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, u, vs, ws, b, (%ez : S.Vars.cpu(ws, _); c), fr, finish.shorter(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, u, s, j, k, l, s2, j2, jk, le, a, ih, again, sh))
    case Inr{Tuple{+ez, +o}}:
      (Con{Act.bulk{S.Cpu{U32.add(pc, 4), fp, alt, sp, acc}, u}, Nil{}}, (u, (Unit{}, (((vs, (ws, (fr, (b, (%ez : S.Vars.cpu(ws, _); c))))), ({==}, {==})), o))))

def finish.next(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Ts.Kept, +j: Nat, +k: Nat, +l: Nat, +vs: Vs(), +fit: Fit(two, fp), +ord: Order(lo, hi, base, end), +fr: From.two(two, vs, S.Cpu{pc, fp, alt, sp, acc}), +jk: Li.Le(j, k), +le: Li.Le(Ts.Kept.left(s), l), +a: At(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, v, s, j), ih: Fewer(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, k), again: Again(l, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, k), h: Went(two, vs, v)) -> Finish(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v):
  (+ws, (+u, (+b, ((+d1, +c), _)))) = h
  finish.after(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, s, j, k, l, vs, ws, d1, u, b, c, fr, jk, le, ih, again, after.of(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, s, j, d1, u, turn.open(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, s, j, vs, ws, u, d1, fit, ord, a, from.one(two, vs, S.Cpu{pc, fp, alt, sp, acc}, fr), b, c)))

def two.vars(+two: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32) -> From.two(two, S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, Gu.U(two)), S.Cpu{pc, fp, alt, sp, acc}):
  ({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==}))

def finish.at(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Ts.Kept, +j: Nat, +k: Nat, +l: Nat, +fit: Fit(two, fp), +ord: Order(lo, hi, base, end), +jk: Li.Le(j, k), +le: Li.Le(Ts.Kept.left(s), l), +a: At(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, v, s, j), ih: Fewer(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, k), again: Again(l, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, k)) -> Finish(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v):
  +vs = S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, Gu.U(two))
  +fr = two.vars(two, pc, fp, alt, sp, acc)
  finish.next(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, s, j, k, l, vs, fit, ord, fr, jk, le, a, ih, again, goes.open(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, s, j, vs, fit, ord, a, from.one(two, vs, S.Cpu{pc, fp, alt, sp, acc}, fr)))

# l: a bound for the words that are still to copy
def finish.copy(l: Nat, +n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +k: Nat, +fit: Fit(two, fp), +ord: Order(lo, hi, base, end), +v: Mm.Buffers, +s: Ts.Kept, +j: Nat, +jk: Li.Le(j, k), +le: Li.Le(Ts.Kept.left(s), l), +a: At(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, v, s, j), ih: Fewer(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, k)) -> Finish(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v):
  match l:
    case 0n:
      finish.at(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, s, j, k, 0n, fit, ord, jk, le, a, ih, +u => +s2 => +j2 => jk2 => +le2 => a2 => ih2 => K.ff(Finish(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, u), le2))
    case 1n+(+p):
      finish.at(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, s, j, k, 1n+p, fit, ord, jk, le, a, ih, +u => +s2 => +j2 => +jk2 => +le2 => +a2 => ih2 => finish.copy(p, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, k, fit, ord, u, s2, j2, jk2, le2, a2, ih2))

def finish(k: Nat, +n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +fit: Fit(two, fp), +ord: Order(lo, hi, base, end)) -> Fewer(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, k):
  match k:
    case 0n:
      few.no(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc)
    case 1n+(+p):
      +v => +s => +j => +l => +a => finish.copy(Ts.Kept.left(s), n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, p, fit, ord, v, s, j, l, K.le.refl(Ts.Kept.left(s)), a, finish(p, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, fit, ord))

def Goes.on(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +z: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(Acts(), m2 => Hp.Ex(Mm.Buffers, u2 => Gc.And(Piece(m2, two, z, u, S.Cpu{U32.add(pc, 4), fp, alt, sp, acc}, u2), Over(n, two, end, e, S.Cpu{pc, fp, alt, sp, acc}, u2))))

def finish.drop(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, h: Finish(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v)) -> Goes.on(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, S.Cpu{pc, fp, alt, sp, acc}, v):
  (+m2, (+u2, (_, r))) = h
  (m2, (u2, r))

def piece.end(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +z: S.Cpu, +u: Mm.Buffers, +fit: Fit(two, fp), +ord: Order(lo, hi, base, end), st: Stand(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, z, u)) -> Goes.on(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z, u):
  match st:
    case Inl{Tuple{+ez, Tuple{+s, Tuple{+k, +a}}}}:
      %Equal.sym(S.Cpu, z, S.Cpu{pc, fp, alt, sp, acc}, ez) : Goes.on(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, _, u)
      finish.drop(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, u, finish(1n+k, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, fit, ord)(u)(s)(k)(K.le.refl(1n+k))(a))
    case Inr{Tuple{+ez, +o}}:
      (Nil{}, (u, ((Equal.sym(S.Cpu, z, S.Cpu{U32.add(pc, 4), fp, alt, sp, acc}, ez), {==}), o)))

def piece() -> Piece.law():
  +n => +two => +lo => +hi => +base => +end => +e => +pc => +fp => +alt => +sp => +acc => +v => +s => +k => +ms => +z => +u => +fit => +ord => +pl => +a => h =>
    piece.end(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z, u, fit, ord, piece.stand(ms, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, z, u, passed(ms, n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, S.Cpu{pc, fp, alt, sp, acc}, z, u, fit, ord, (Inl{({==}, (s, (k, a)))}, pl), h)))
