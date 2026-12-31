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

# after it the lane is there again with less work, or the scan is over
def After(+n: Lr.Nums, +two: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: Ps.Pass, +d: S.Cpu, +s: Ts.Kept, +k: Nat, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And({d1 == d : S.Cpu}, Hp.Ex(Ts.Kept, s2 => Hp.Ex(Nat, k2 => Gc.And(At(n, two, lo, hi, base, end, e, d, u, s2, k2), Tn.Shorter(k, k2, s, s2))))), Gc.And({d1 == Cpu.next(d) : S.Cpu}, Over(n, two, end, e, d, u)))

# FACT turn: any turn with a mark does so, and changes only what Rt.scan may write
def Turn.law() -> Type:
  @+n: Lr.Nums -> @+two: Nat -> @+lo: Nat -> @+hi: Nat -> @+base: Nat -> @+end: Nat -> @+e: Ps.Pass -> @+pc: U32 -> @+fp: U32 -> @+alt: U32 -> @+sp: U32 -> @+acc: U32 -> @+v: Mm.Buffers -> @+s: Ts.Kept -> @+k: Nat -> @+vs: Vs() -> @+ws: Vs() -> @+u: Mm.Buffers -> @+d1: S.Cpu ->
    Fit(two, fp) -> Order(lo, hi, base, end) -> At(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, v, s, k) -> From(vs, S.Cpu{pc, fp, alt, sp, acc}) -> N.Bulk(two, vs, v, ws, u) -> S.Vars.cpu(ws, d1) ->
      After(n, two, lo, hi, base, end, e, S.Cpu{pc, fp, alt, sp, acc}, s, k, d1, u) & Ts.Else(v, u, fp, Rel(two), lo, hi, base, end)

# FACT goes: there is such a turn
def Goes.law() -> Type:
  @+n: Lr.Nums -> @+two: Nat -> @+lo: Nat -> @+hi: Nat -> @+base: Nat -> @+end: Nat -> @+e: Ps.Pass -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+s: Ts.Kept -> @+k: Nat -> @+vs: Vs() ->
    Fit(two, Cpu.fp(d)) -> Order(lo, hi, base, end) -> At(n, two, lo, hi, base, end, e, d, v, s, k) -> From(vs, d) -> Hp.Ex(Vs(), ws => Hp.Ex(Mm.Buffers, u => N.Bulk(two, vs, v, ws, u)))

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

def Zeros(n: Nat) -> Vs():
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{0, Zeros(p)}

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

def Runs(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers) -> Data:
  {R.Run(G.Group.turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}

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

def turn() -> Turn.law():
  +n => +two => +lo => +hi => +base => +end => +e => +pc => +fp => +alt => +sp => +acc => +v => +s => +k => +vs => +ws => +u => +d1 => +fit => +ord => h => fr => b => +c =>
    turn.open(n, two, lo, hi, base, end, e, pc, fp, alt, sp, acc, v, s, k, vs, ws, u, d1, fit, ord, h, fr, b, c)
