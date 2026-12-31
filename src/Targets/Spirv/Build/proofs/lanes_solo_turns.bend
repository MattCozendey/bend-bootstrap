# The turns of the first module in a dispatch, before the first call
# ===================================================================
#
# A Way of lanes_solo.bend says what one turn does. Here is the loop of a dispatch: it stops where a Way still is, no longer than before, or the lane comes to the first call of the turn, with some passes of the loop left.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32.bend as U3
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/touched_there.bend as Tt
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/together_marks.bend as Mz
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_host.bend as Bh
import ./lanes_solo.bend as So
import ./lanes_solo_host.bend as Sh

def Mst() -> Data:
  Maybe<&2, Me.St>

# the loop of the machine, with at most m passes
def Loop(+m: Nat, +vs: B.Vars(), +u: Mm.Buffers) -> Mst():
  Lo.Loop.run(m, Ma.V(Ma.Run()), Ma.Turn(), 0, vs, u)

def Turn(+vs: B.Vars(), +u: Mm.Buffers) -> Mst():
  Me.Code.run(Ma.Turn(), 0, 0, 0, vs, u)

def Asked(+q: U32) -> Bool:
  Bool.not(U32.is_eq(q, 0))

# what stays: the words behind the machine, and how long each buffer is
def Same(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(S.Words.both(128n, u, 0, Sl.Slice.links(two), w, 0, Sl.Slice.links(two)), {Mz.Sizes(w) == Mz.Sizes(u) : Tr.Tree<U32>})

# the loop is over, with the status q, and a shorter Way goes on
def Halted(+k: Nat, +d: B.Driver, +g: N.Prog, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +vs: B.Vars(), +u: Mm.Buffers) -> Type:
  Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<U32, q => Sigma<Nat, j => Gc.And({Loop(m, vs, u) == Some{Me.St{ws, w}} : Mst()}, Gc.And(Gc.And(B.Full(ws, Ma.Vars.count()), S.Vars.cpu(ws, y)),
    Gc.And(S.Control.is(w, 0, q), Gc.And(Same(N.Prog.two(g), u, w), Gc.And(B.Count.zero(w), Gc.And(B.Kept(Asked(q), w), Gc.Le(1n+j, k))))))) & So.Way(j, d, g, s, Asked(q), o, xs, y, w)>>>>>

# or the lane is at the first call, and the loop goes on from there with i turns after the next one
def Came(+g: N.Prog, +s: Fl.Step, +o: B.Says, +m: Nat, +vs: B.Vars(), +u: Mm.Buffers) -> Type:
  Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<U32, i => Sigma<Nat, n => Gc.And({Loop(m, vs, u) == Loop(n, ws, w) : Mst()}, Gc.And(Gc.And(B.Runs(ws, N.Prog.two(g), y, i), Gc.Le(1n+U32.to_nat(i), n)),
    Gc.And(Same(N.Prog.two(g), u, w), Gc.And(B.Count.zero(w), {o == B.Says.has{} : B.Says})))) & B.Arrives(g, s, y, w)>>>>>

def After(+k: Nat, +d: B.Driver, +g: N.Prog, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +vs: B.Vars(), +u: Mm.Buffers) -> Type:
  Either<Halted(k, d, g, s, o, xs, m, vs, u), Came(g, s, o, m, vs, u)>

# One pass of the loop
# --------------------

def loop.step(+p: Nat, +vs: B.Vars(), +u: Mm.Buffers, +ws: B.Vars(), +w: Mm.Buffers, r: S.Vars.has(vs, Ma.Run(), 1), e: {Turn(vs, u) == Some{Me.St{ws, w}} : Mst()}) -> {Loop(1n+p, vs, u) == Loop(p, ws, w) : Mst()}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{1}, r) : {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Mst(), U32.is_ne(x, 0), Me.St.then(Turn(vs, u), us => ds => Loop(p, us, ds)), Some{Me.St{vs, u}})) == Loop(p, ws, w) : Mst()}
  %Equal.sym(Mst(), Turn(vs, u), Some{Me.St{ws, w}}, e) : {Me.St.then(_, us => ds => Loop(p, us, ds)) == Loop(p, ws, w) : Mst()}
  {==}

def loop.stop(m: Nat, +vs: B.Vars(), +u: Mm.Buffers, r: S.Vars.has(vs, Ma.Run(), 0)) -> {Loop(m, vs, u) == Some{Me.St{vs, u}} : Mst()}:
  match m:
    case 0n:
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{0}, r) : {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Mst(), U32.is_ne(x, 0), None{}, Some{Me.St{vs, u}})) == Some{Me.St{vs, u}} : Mst()}
      {==}
    case 1n++p:
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{0}, r) : {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Mst(), U32.is_ne(x, 0), Me.St.then(Turn(vs, u), us => ds => Loop(p, us, ds)), Some{Me.St{vs, u}})) == Some{Me.St{vs, u}} : Mst()}
      {==}

def same.refl(+two: Nat, +u: Mm.Buffers) -> Same(two, u, u):
  (Bh.both(128n, u, 0, Sl.Slice.links(two)), {==})

def same.then(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, a: Same(two, u, v), b: Same(two, v, w)) -> Same(two, u, w):
  (a1, a2) = a
  (b1, b2) = b
  (Bh.both.trans(128n, u, v, w, Sl.Slice.links(two), a1, b1), Equal.trans(Tr.Tree<U32>, Mz.Sizes(w), Mz.Sizes(v), Mz.Sizes(u), b2, a2))

def same.turn(+two: Nat, +vs: B.Vars(), +u: Mm.Buffers, +ws: B.Vars(), +w: Mm.Buffers, e: {Turn(vs, u) == Some{Me.St{ws, w}} : Mst()}, b: S.Words.both(128n, u, 0, Sl.Slice.links(two), w, 0, Sl.Slice.links(two))) -> Same(two, u, w):
  (b, Tt.sizes(Ma.Turn(), 0, 0, 0, vs, u, Mz.Sizes(u), Me.St{ws, w}, e, {==}))

# One turn less
# -------------

def pred.of(n: Nat, -l: U32, +e: {Su.U(n) == l : U32}, f: {Nm.fits(Nu.n32(), n) == True{} : Bool}, h: {U32.is_lt(0, l) == True{} : Bool}) -> {n == 1n+U32.to_nat(U32.sub(l, 1)) : Nat}:
  match n:
    case 0n:
      K.ff({0n == 1n+U32.to_nat(U32.sub(l, 1)) : Nat}, (%Equal.sym(U32, 0, l, e) : {U32.is_lt(0, _) == True{} : Bool}; h))
    case 1n++p:
      %e : {1n+p == 1n+U32.to_nat(U32.sub(_, 1)) : Nat}
      %Equal.sym(U32, U32.sub(Su.U(1n+p), 1), Su.U(p), U3.succ.pred(p)) : {1n+p == 1n+U32.to_nat(_) : Nat}
      %Equal.sym(Nat, U32.to_nat(Su.U(p)), p, U3.to.from(p, Nm.fits.part(1n, Nu.n32(), p, f))) : {1n+p == 1n+_ : Nat}
      {==}

def pred(+i: U32, h: {U32.is_lt(0, i) == True{} : Bool}) -> {U32.to_nat(i) == 1n+U32.to_nat(U32.sub(i, 1)) : Nat}:
  pred.of(U32.to_nat(i), i, Na.from.to(i), Dou.fits.u32(i), h)

# The loop
# --------

def lift(+p: Nat, +d: B.Driver, +g: N.Prog, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +vs: B.Vars(), +u: Mm.Buffers, +us: B.Vars(), +v: Mm.Buffers, +e: {Loop(1n+m, vs, u) == Loop(m, us, v) : Mst()}, +b: Same(N.Prog.two(g), u, v),
  h: After(p, d, g, s, o, xs, m, us, v)) -> After(1n+p, d, g, s, o, xs, 1n+m, vs, u):
  match h:
    case Inl{Tuple{+ws, Tuple{+y, Tuple{+w, Tuple{+q, Tuple{+j, Tuple{Tuple{+l, Tuple{a, Tuple{st, Tuple{+c, Tuple{z, Tuple{kept, +le}}}}}}, way}}}}}}}:
      Inl{(ws, (y, (w, (q, (j, ((Equal.trans(Mst(), Loop(1n+m, vs, u), Loop(m, us, v), Some{Me.St{ws, w}}, e, l), (a, (st, (same.then(N.Prog.two(g), u, v, w, b, c), (z, (kept, K.lt.weak(j, p, K.le.lt(j, p, le)))))))), way))))))}
    case Inr{Tuple{+ws, Tuple{+y, Tuple{+w, Tuple{+i, Tuple{+n, Tuple{Tuple{+l, Tuple{a, Tuple{+c, z}}}, r}}}}}}}:
      Inr{(ws, (y, (w, (i, (n, ((Equal.trans(Mst(), Loop(1n+m, vs, u), Loop(m, us, v), Loop(n, ws, w), e, l), (a, (same.then(N.Prog.two(g), u, v, w, b, c), z))), r))))))}

# the loop from any place that the Way p steps before the call may have
def Rest(+p: Nat, +d: B.Driver, +g: N.Prog, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes()) -> Type:
  @+m: Nat -> @+i: U32 -> @+vs: B.Vars() -> @+z: S.Cpu -> @+u: Mm.Buffers -> @+keep: Bool -> Gc.Le(1n+U32.to_nat(i), m) -> B.Runs(vs, N.Prog.two(g), z, i) -> S.Control.is(u, 0, 0) -> B.Kept(keep, u) -> B.Count.zero(u) -> So.Way(p, d, g, s, keep, o, xs, z, u) -> After(p, d, g, s, o, xs, m, vs, u)

def went(+p: Nat, +d: B.Driver, +g: N.Prog, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +i: U32, +vs: B.Vars(), +u: Mm.Buffers, +le: Gc.Le(U32.to_nat(i), m), +r: S.Vars.has(vs, Ma.Run(), 1), +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +q: U32, +e: {Turn(vs, u) == Some{Me.St{ws, w}} : Mst()}, ran: B.Ran(ws, N.Prog.two(g), y, i, q), +st: S.Control.is(w, 0, q),
  +b: S.Words.both(128n, u, 0, Sl.Slice.links(N.Prog.two(g)), w, 0, Sl.Slice.links(N.Prog.two(g))), c: B.Count.zero(w), kept: B.Kept(Asked(q), w), way: So.Way(p, d, g, s, Asked(q), o, xs, y, w), go: Rest(p, d, g, s, o, xs)) -> After(1n+p, d, g, s, o, xs, 1n+m, vs, u):
  match ran:
    case Tuple{f, Tuple{cpu, Tuple{t, Inl{Tuple{+on, Tuple{run, left}}}}}}:
      +q0 : {q == 0 : U32} = Q.eq.of(q, 0, K.and.l(U32.is_eq(q, 0), U32.is_lt(0, i), on))
      +i0 : {U32.is_lt(0, i) == True{} : Bool} = K.and.r(U32.is_eq(q, 0), U32.is_lt(0, i), on)
      lift(p, d, g, s, o, xs, m, vs, u, ws, w, loop.step(m, vs, u, ws, w, r, e), same.turn(N.Prog.two(g), vs, u, ws, w, e, b),
        go(m)(U32.sub(i, 1))(ws)(y)(w)(Asked(q))((%pred(i, i0) : Gc.Le(_, m); le))((f, (cpu, (t, (run, left)))))((%q0 : S.Control.is(w, 0, _); st))(kept)(c)(way))
    case Tuple{f, Tuple{cpu, Tuple{_, Inr{Tuple{_, off}}}}}:
      Inl{(ws, (y, (w, (q, (p, ((Equal.trans(Mst(), Loop(1n+m, vs, u), Loop(m, ws, w), Some{Me.St{ws, w}}, loop.step(m, vs, u, ws, w, r, e), loop.stop(m, ws, w, off)),
        ((f, cpu), (st, (same.turn(N.Prog.two(g), vs, u, ws, w, e, b), (c, (kept, K.le.refl(1n+p))))))), way))))))}

def runs.on(+vs: B.Vars(), +two: Nat, +z: S.Cpu, +i: U32, h: B.Runs(vs, two, z, i)) -> S.Vars.has(vs, Ma.Run(), 1):
  (_, (_, (_, (r, _)))) = h
  r

def turn.of(+p: Nat, +d: B.Driver, +g: N.Prog, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +i: U32, +vs: B.Vars(), +z: S.Cpu, +u: Mm.Buffers, +le: Gc.Le(U32.to_nat(i), m), +r: S.Vars.has(vs, Ma.Run(), 1), go: Rest(p, d, g, s, o, xs),
  h: Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<U32, q => Gc.And({Turn(vs, u) == Some{Me.St{ws, w}} : Mst()}, Gc.And(B.Ran(ws, N.Prog.two(g), y, i, q), Gc.And(S.Control.is(w, 0, q),
    Gc.And(S.Words.both(128n, u, 0, Sl.Slice.links(N.Prog.two(g)), w, 0, Sl.Slice.links(N.Prog.two(g))), Gc.And(B.Count.zero(w), B.Kept(Asked(q), w)))))) & So.Way(p, d, g, s, Asked(q), o, xs, y, w)>>>>) -> After(1n+p, d, g, s, o, xs, 1n+m, vs, u):
  (+ws, (+y, (+w, (+q, ((+e, (ran, (+st, (+b, (c, kept))))), way))))) = h
  went(p, d, g, s, o, xs, m, i, vs, u, le, r, ws, y, w, q, e, ran, st, b, c, kept, way, go)

def turn(m: Nat, +p: Nat, +d: B.Driver, +g: N.Prog, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +i: U32, +vs: B.Vars(), +z: S.Cpu, +u: Mm.Buffers, +le: Gc.Le(1n+U32.to_nat(i), m), +runs: B.Runs(vs, N.Prog.two(g), z, i), go: Rest(p, d, g, s, o, xs), t: So.Way.turn(So.Goes(p, d, g, s), N.Prog.two(g), o, xs, z, u)) ->
  After(1n+p, d, g, s, o, xs, m, vs, u):
  match m:
    case 0n:
      K.ff(After(1n+p, d, g, s, o, xs, 0n, vs, u), le)
    case 1n++n:
      turn.of(p, d, g, s, o, xs, n, i, vs, z, u, le, runs.on(vs, N.Prog.two(g), z, i, runs), go, t(i)(vs)(runs))

def at(o: B.Says, +p: Nat, +d: B.Driver, +g: N.Prog, +s: Fl.Step, +xs: Md.Bytes(), +m: Nat, +i: U32, +vs: B.Vars(), +z: S.Cpu, +u: Mm.Buffers, +le: Gc.Le(1n+U32.to_nat(i), m), +runs: B.Runs(vs, N.Prog.two(g), z, i), c: B.Count.zero(u), go: Rest(p, d, g, s, o, xs), h: So.At(p, d, g, s, xs, z, u, 0n, o)) -> After(1n+p, d, g, s, o, xs, m, vs, u):
  match o go h:
    case B.Says.has{} _ Inl{a}:
      Inr{(vs, (z, (u, (i, (m, (({==}, ((runs, le), (same.refl(N.Prog.two(g), u), (c, {==})))), a))))))}
    case B.Says.has{} f Inr{Tuple{t, _}}:
      turn(m, p, d, g, s, B.Says.has{}, xs, i, vs, z, u, le, runs, f, t)
    case B.Says.wants{} f Tuple{t, _}:
      turn(m, p, d, g, s, B.Says.wants{}, xs, i, vs, z, u, le, runs, f, t)
    case B.Says.gives{+y} f Tuple{t, _}:
      turn(m, p, d, g, s, B.Says.gives{y}, xs, i, vs, z, u, le, runs, f, t)

def status(+u: Mm.Buffers, h: S.Control.is(u, 0, 0)) -> {B.Status(u) == 0n : Nat}:
  Equal.cong(U32, Nat, y => U32.to_nat(y), Sv.Spirv.control(u, 0), 0, Bh.control(u, 0, 0, h))

# LEMMA: the loop of a dispatch, k steps before the call
def turns(k: Nat, +d: B.Driver, +g: N.Prog, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +i: U32, +vs: B.Vars(), +z: S.Cpu, +u: Mm.Buffers, +keep: Bool, +le: Gc.Le(1n+U32.to_nat(i), m), +runs: B.Runs(vs, N.Prog.two(g), z, i), +st: S.Control.is(u, 0, 0), kept: B.Kept(keep, u), c: B.Count.zero(u),
  way: So.Way(k, d, g, s, keep, o, xs, z, u)) -> After(k, d, g, s, o, xs, m, vs, u):
  match k way:
    case 0n no:
      Bh.never(After(0n, d, g, s, o, xs, m, vs, u), no)
    case 1n++p Tuple{_, f}:
      at(o, p, d, g, s, xs, m, i, vs, z, u, le, runs, c, +m2 => +i2 => +us => +y => +w => +keep2 => +l2 => +r2 => +s2 => k2 => c2 => w2 => turns(p, d, g, s, o, xs, m2, i2, us, y, w, keep2, l2, r2, s2, k2, c2, w2),
        (%status(u, st) : So.At(p, d, g, s, xs, z, u, _, o); f(u)(Sh.near.refl(keep, N.Prog.two(g), u, kept))))
