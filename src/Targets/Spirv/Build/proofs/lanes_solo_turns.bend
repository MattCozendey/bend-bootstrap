# The turns of the first module in a dispatch, before the first call
# ===================================================================
#
# A Way of lanes_solo.bend says what one turn does. Here is the loop of a dispatch: it stops where a Way still is, no longer than before, or the lane comes to the first call of the turn, with some passes of the loop left.

import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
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
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_first_rest.bend as Fr
import ./lanes_first_turn.bend as Ft
import ./lanes_solo.bend as So
import ./lanes_solo_host.bend as Sh
import ../../Machine/proofs/code_kept.bend as Ckd

def Mst() -> Data:
  Maybe<&2, Me.St>

# the loop of the machine, with at most m passes
def Loop(+m: Nat, +vs: B.Vars(), +u: Mm.Buffers) -> Mst():
  Lo.Loop.run(m, Ma.V(Ma.Run()), Ma.Turn(), 0, vs, u)

def Turn(+vs: B.Vars(), +u: Mm.Buffers) -> Mst():
  Me.Code.run(Ma.Turn(), 0, 0, 0, vs, u)

def Asked(+q: U32) -> Bool:
  Bool.not(U32.is_eq(q, 0))

# no turn makes a buffer longer, and none writes the program
def Like(+u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And({Mz.Sizes(w) == Mz.Sizes(u) : Tr.Tree<U32>}, {Mm.Buffers.at(w, 3) == Mm.Buffers.at(u, 3) : Maybe<&2, Mm.Buffer>})

def like.then(+u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, a: Like(u, v), b: Like(v, w)) -> Like(u, w):
  (a1, a2) = a
  (b1, b2) = b
  (Equal.trans(Tr.Tree<U32>, Mz.Sizes(w), Mz.Sizes(v), Mz.Sizes(u), b1, a1), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(u, 3), b2, a2))

def like.sizes(+u: Mm.Buffers, +w: Mm.Buffers, h: Like(u, w)) -> {Mz.Sizes(w) == Mz.Sizes(u) : Tr.Tree<U32>}:
  (e, _) = h
  e

def like.code(+u: Mm.Buffers, +w: Mm.Buffers, h: Like(u, w)) -> {Mm.Buffers.at(w, 3) == Mm.Buffers.at(u, 3) : Maybe<&2, Mm.Buffer>}:
  (_, e) = h
  e

# what stays: the words behind the machine, how long each buffer is, and the program
def Same(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(S.Words.both(128n, u, 0, Sl.Slice.links(two), w, 0, Sl.Slice.links(two)), Like(u, w))

# and what all buffers cs2 are after the run, when they were cs: w is the view of the first lane
def Held(+two: Nat, +cs: Mm.Buffers, +cs2: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(S.View.of(cs2, 0n, two, w), Fr.Tail(two, cs, cs2))

# the loop on all buffers is over, with the status q, and a shorter Way goes on. u, w: the view of the first lane, before and after
def Halted(+k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +vs: B.Vars(), +u: Mm.Buffers, +cs: Mm.Buffers) -> Type:
  Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<Mm.Buffers, cs2 => Sigma<U32, q => Sigma<Nat, j => Gc.And({Loop(m, vs, cs) == Some{Me.St{ws, cs2}} : Mst()}, Gc.And(Gc.And(B.Full(ws, Ma.Vars.count()), S.Vars.cpu(ws, y)),
    Gc.And(S.Control.is(w, 0, q), Gc.And(Gc.And(Same(N.Prog.two(g), u, w), Held(N.Prog.two(g), cs, cs2, w)), Gc.And(B.Count.zero(w), Gc.And(S.Control.is(w, 5, 0), Gc.Le(1n+j, k))))))) & So.Way(j, d, g, fx, s, Asked(q), o, xs, y, w)>>>>>>

# or the lane is at a call, or behind one, and the loop goes on from there with i turns after the next one
def Came(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +m: Nat, +vs: B.Vars(), +u: Mm.Buffers, +cs: Mm.Buffers) -> Type:
  Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<Mm.Buffers, cs2 => Sigma<U32, i => Sigma<Nat, n => Gc.And({Loop(m, vs, cs) == Loop(n, ws, cs2) : Mst()}, Gc.And(Gc.And(B.Runs(ws, N.Prog.two(g), y, i), Gc.Le(1n+U32.to_nat(i), n)),
    Gc.And(Gc.And(Same(N.Prog.two(g), u, w), Held(N.Prog.two(g), cs, cs2, w)), Gc.And(B.Count.zero(w), Gc.And({o == B.Says.has{} : B.Says}, Gc.And(S.Placed(y), S.Control.is(w, 5, 0))))))) & B.Came(True{}, g, fx, s, y, w)>>>>>>

def After(+k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +vs: B.Vars(), +u: Mm.Buffers, +cs: Mm.Buffers) -> Type:
  Either<Halted(k, d, g, fx, s, o, xs, m, vs, u, cs), Came(g, fx, s, o, m, vs, u, cs)>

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
  (Bh.both(128n, u, 0, Sl.Slice.links(two)), ({==}, {==}))

def same.then(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, a: Same(two, u, v), b: Same(two, v, w)) -> Same(two, u, w):
  (a1, a2) = a
  (b1, b2) = b
  (Bh.both.trans(128n, u, v, w, Sl.Slice.links(two), a1, b1), like.then(u, v, w, a2, b2))

def like.turn(+vs: B.Vars(), +u: Mm.Buffers, +ws: B.Vars(), +w: Mm.Buffers, +e: {Turn(vs, u) == Some{Me.St{ws, w}} : Mst()}) -> Like(u, w):
  (Tt.sizes(Ma.Turn(), 0, 0, 0, vs, u, Mz.Sizes(u), Me.St{ws, w}, e, {==}), Ckd.code(Ma.Turn(), 0, 0, 0, vs, u, 3, Me.St{ws, w}, {==}, e))

def same.turn(+two: Nat, +vs: B.Vars(), +u: Mm.Buffers, +ws: B.Vars(), +w: Mm.Buffers, e: {Turn(vs, u) == Some{Me.St{ws, w}} : Mst()}, b: S.Words.both(128n, u, 0, Sl.Slice.links(two), w, 0, Sl.Slice.links(two))) -> Same(two, u, w):
  (b, like.turn(vs, u, ws, w, e))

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

def held.refl(+two: Nat, +cs: Mm.Buffers, +u: Mm.Buffers, v: S.View.of(cs, 0n, two, u)) -> Held(two, cs, cs, u):
  (v, Bh.both(Nat.sub(Nat.mul(N.Lanes.most(), Sl.Slice.size(two)), Sl.Slice.links(two)), cs, 0, Sl.Slice.links(two)))

def held.then(+two: Nat, +cs: Mm.Buffers, +cs1: Mm.Buffers, +cs2: Mm.Buffers, +w: Mm.Buffers, a: Fr.Tail(two, cs, cs1), h: Held(two, cs1, cs2, w)) -> Held(two, cs, cs2, w):
  (v, b) = h
  (v, Bh.both.trans(Nat.sub(Nat.mul(N.Lanes.most(), Sl.Slice.size(two)), Sl.Slice.links(two)), cs, cs1, cs2, Sl.Slice.links(two), a, b))

def lift(+p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +vs: B.Vars(), +u: Mm.Buffers, +cs: Mm.Buffers, +us: B.Vars(), +v: Mm.Buffers, +cs1: Mm.Buffers, +e: {Loop(1n+m, vs, cs) == Loop(m, us, cs1) : Mst()}, +b: Same(N.Prog.two(g), u, v), +t: Fr.Tail(N.Prog.two(g), cs, cs1),
  h: After(p, d, g, fx, s, o, xs, m, us, v, cs1)) -> After(1n+p, d, g, fx, s, o, xs, 1n+m, vs, u, cs):
  match h:
    case Inl{Tuple{+ws, Tuple{+y, Tuple{+w, Tuple{+cs2, Tuple{+q, Tuple{+j, Tuple{Tuple{+l, Tuple{a, Tuple{st, Tuple{Tuple{+c, r}, Tuple{z, Tuple{kept, +le}}}}}}, way}}}}}}}}:
      Inl{(ws, (y, (w, (cs2, (q, (j, ((Equal.trans(Mst(), Loop(1n+m, vs, cs), Loop(m, us, cs1), Some{Me.St{ws, cs2}}, e, l), (a, (st, ((same.then(N.Prog.two(g), u, v, w, b, c), held.then(N.Prog.two(g), cs, cs1, cs2, w, t, r)), (z, (kept, K.lt.weak(j, p, K.le.lt(j, p, le)))))))), way)))))))}
    case Inr{Tuple{+ws, Tuple{+y, Tuple{+w, Tuple{+cs2, Tuple{+i, Tuple{+n, Tuple{Tuple{+l, Tuple{a, Tuple{Tuple{+c, r}, z}}}, x}}}}}}}}:
      Inr{(ws, (y, (w, (cs2, (i, (n, ((Equal.trans(Mst(), Loop(1n+m, vs, cs), Loop(m, us, cs1), Loop(n, ws, cs2), e, l), (a, ((same.then(N.Prog.two(g), u, v, w, b, c), held.then(N.Prog.two(g), cs, cs1, cs2, w, t, r)), z))), x)))))))}

# the loop from any place that the Way p steps before the call may have
def Rest(+p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes()) -> Type:
  @+m: Nat -> @+i: U32 -> @+vs: B.Vars() -> @+z: S.Cpu -> @+u: Mm.Buffers -> @+cs: Mm.Buffers -> @+keep: Bool -> Gc.Le(1n+U32.to_nat(i), m) -> B.Runs(vs, N.Prog.two(g), z, i) -> S.View.of(cs, 0n, N.Prog.two(g), u) -> S.Control.is(u, 0, 0) -> S.Control.is(u, 5, 0) -> B.Count.zero(u) ->
    So.Way(p, d, g, fx, s, keep, o, xs, z, u) -> After(p, d, g, fx, s, o, xs, m, vs, u, cs)

def went(+p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +i: U32, +vs: B.Vars(), +u: Mm.Buffers, +cs: Mm.Buffers, +le: Gc.Le(U32.to_nat(i), m), +r: S.Vars.has(vs, Ma.Run(), 1), +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +cs1: Mm.Buffers, +q: U32, +e: {Turn(vs, u) == Some{Me.St{ws, w}} : Mst()},
  +e1: {Turn(vs, cs) == Some{Me.St{ws, cs1}} : Mst()}, +v1: S.View.of(cs1, 0n, N.Prog.two(g), w), +t: Fr.Tail(N.Prog.two(g), cs, cs1), ran: B.Ran(ws, N.Prog.two(g), y, i, q), +st: S.Control.is(w, 0, q),
  +b: S.Words.both(128n, u, 0, Sl.Slice.links(N.Prog.two(g)), w, 0, Sl.Slice.links(N.Prog.two(g))), c: B.Count.zero(w), five: S.Control.is(w, 5, 0), way: So.Way(p, d, g, fx, s, Asked(q), o, xs, y, w), go: Rest(p, d, g, fx, s, o, xs)) -> After(1n+p, d, g, fx, s, o, xs, 1n+m, vs, u, cs):
  match ran:
    case Tuple{f, Tuple{cpu, Tuple{n, Inl{Tuple{+on, Tuple{run, left}}}}}}:
      +q0 : {q == 0 : U32} = Q.eq.of(q, 0, K.and.l(U32.is_eq(q, 0), U32.is_lt(0, i), on))
      +i0 : {U32.is_lt(0, i) == True{} : Bool} = K.and.r(U32.is_eq(q, 0), U32.is_lt(0, i), on)
      lift(p, d, g, fx, s, o, xs, m, vs, u, cs, ws, w, cs1, loop.step(m, vs, cs, ws, cs1, r, e1), same.turn(N.Prog.two(g), vs, u, ws, w, e, b), t,
        go(m)(U32.sub(i, 1))(ws)(y)(w)(cs1)(Asked(q))((%pred(i, i0) : Gc.Le(_, m); le))((f, (cpu, (n, (run, left)))))(v1)((%q0 : S.Control.is(w, 0, _); st))(five)(c)(way))
    case Tuple{f, Tuple{cpu, Tuple{_, Inr{off}}}}:
      Inl{(ws, (y, (w, (cs1, (q, (p, ((Equal.trans(Mst(), Loop(1n+m, vs, cs), Loop(m, ws, cs1), Some{Me.St{ws, cs1}}, loop.step(m, vs, cs, ws, cs1, r, e1), loop.stop(m, ws, cs1, off)),
        ((f, cpu), (st, ((same.turn(N.Prog.two(g), vs, u, ws, w, e, b), (v1, t)), (c, (five, K.le.refl(1n+p))))))), way)))))))}

def runs.on(+vs: B.Vars(), +two: Nat, +z: S.Cpu, +i: U32, h: B.Runs(vs, two, z, i)) -> S.Vars.has(vs, Ma.Run(), 1):
  (_, (_, (_, (r, _)))) = h
  r

def turn.on(+p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +i: U32, +vs: B.Vars(), +u: Mm.Buffers, +cs: Mm.Buffers, +le: Gc.Le(U32.to_nat(i), m), +r: S.Vars.has(vs, Ma.Run(), 1), go: Rest(p, d, g, fx, s, o, xs), +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +q: U32, +e: {Turn(vs, u) == Some{Me.St{ws, w}} : Mst()},
  ran: B.Ran(ws, N.Prog.two(g), y, i, q), +st: S.Control.is(w, 0, q), +b: S.Words.both(128n, u, 0, Sl.Slice.links(N.Prog.two(g)), w, 0, Sl.Slice.links(N.Prog.two(g))), c: B.Count.zero(w), five: S.Control.is(w, 5, 0), way: So.Way(p, d, g, fx, s, Asked(q), o, xs, y, w),
  h: Ft.Both(N.Prog.two(g), Turn(vs, cs), cs, ws, w)) -> After(1n+p, d, g, fx, s, o, xs, 1n+m, vs, u, cs):
  (+cs1, (+e1, (+v1, +t))) = h
  went(p, d, g, fx, s, o, xs, m, i, vs, u, cs, le, r, ws, y, w, cs1, q, e, e1, v1, t, ran, st, b, c, five, way, go)

def turn.of(+p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +i: U32, +vs: B.Vars(), +u: Mm.Buffers, +cs: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +view: S.View.of(cs, 0n, N.Prog.two(g), u), +le: Gc.Le(U32.to_nat(i), m), +r: S.Vars.has(vs, Ma.Run(), 1), +five: S.Control.is(u, 5, 0), go: Rest(p, d, g, fx, s, o, xs),
  h: Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<U32, q => Gc.And({Turn(vs, u) == Some{Me.St{ws, w}} : Mst()}, Gc.And(B.Ran(ws, N.Prog.two(g), y, i, q), Gc.And(S.Control.is(w, 0, q),
    Gc.And(S.Words.both(128n, u, 0, Sl.Slice.links(N.Prog.two(g)), w, 0, Sl.Slice.links(N.Prog.two(g))), Gc.And(B.Count.zero(w), So.Five(u, w)))))) & So.Way(p, d, g, fx, s, Asked(q), o, xs, y, w)>>>>) -> After(1n+p, d, g, fx, s, o, xs, 1n+m, vs, u, cs):
  (+ws, (+y, (+w, (+q, ((+e, (ran, (+st, (+b, (c, e5))))), way))))) = h
  turn.on(p, d, g, fx, s, o, xs, m, i, vs, u, cs, le, r, go, ws, y, w, q, e, ran, st, b, c, So.five(u, w, e5, five), way, Ft.both(Ma.Turn(), N.Prog.two(g), vs, u, cs, ws, w, fw, Sc.turn.local(), view, e, b))

def turn(m: Nat, +p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +i: U32, +vs: B.Vars(), +z: S.Cpu, +u: Mm.Buffers, +cs: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +view: S.View.of(cs, 0n, N.Prog.two(g), u), +le: Gc.Le(1n+U32.to_nat(i), m), +runs: B.Runs(vs, N.Prog.two(g), z, i), +five: S.Control.is(u, 5, 0), go: Rest(p, d, g, fx, s, o, xs),
  t: So.Way.turn(So.Goes(p, d, g, fx, s), N.Prog.two(g), o, xs, z, u)) -> After(1n+p, d, g, fx, s, o, xs, m, vs, u, cs):
  match m:
    case 0n:
      K.ff(After(1n+p, d, g, fx, s, o, xs, 0n, vs, u, cs), le)
    case 1n++n:
      turn.of(p, d, g, fx, s, o, xs, n, i, vs, u, cs, fw, view, le, runs.on(vs, N.Prog.two(g), z, i, runs), five, go, t(i)(vs)(runs))

def at(o: B.Says, +p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +m: Nat, +i: U32, +vs: B.Vars(), +z: S.Cpu, +u: Mm.Buffers, +cs: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +view: S.View.of(cs, 0n, N.Prog.two(g), u), +le: Gc.Le(1n+U32.to_nat(i), m), +runs: B.Runs(vs, N.Prog.two(g), z, i), c: B.Count.zero(u), pl: S.Placed(z), +five: S.Control.is(u, 5, 0),
  go: Rest(p, d, g, fx, s, o, xs), h: So.At(p, d, g, fx, s, xs, z, u, 0n, o)) -> After(1n+p, d, g, fx, s, o, xs, m, vs, u, cs):
  match o pl go h:
    case B.Says.has{} pl _ Inl{a}:
      Inr{(vs, (z, (u, (cs, (i, (m, (({==}, ((runs, le), ((same.refl(N.Prog.two(g), u), held.refl(N.Prog.two(g), cs, u, view)), (c, ({==}, (pl, five)))))), a)))))))}
    case B.Says.has{} _ f Inr{Tuple{t, _}}:
      turn(m, p, d, g, fx, s, B.Says.has{}, xs, i, vs, z, u, cs, fw, view, le, runs, five, f, t)
    case B.Says.wants{} _ f Tuple{t, _}:
      turn(m, p, d, g, fx, s, B.Says.wants{}, xs, i, vs, z, u, cs, fw, view, le, runs, five, f, t)
    case B.Says.gives{+y} _ f Tuple{t, _}:
      turn(m, p, d, g, fx, s, B.Says.gives{y}, xs, i, vs, z, u, cs, fw, view, le, runs, five, f, t)

def status(+u: Mm.Buffers, h: S.Control.is(u, 0, 0)) -> {B.Status(u) == 0n : Nat}:
  Equal.cong(U32, Nat, y => U32.to_nat(y), Sv.Spirv.control(u, 0), 0, Bh.control(u, 0, 0, h))

# LEMMA: the loop of a dispatch, k steps before the call
def turns(k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +i: U32, +vs: B.Vars(), +z: S.Cpu, +u: Mm.Buffers, +cs: Mm.Buffers, +keep: Bool, +fw: A.Fits(N.Prog.two(g)), +le: Gc.Le(1n+U32.to_nat(i), m), +runs: B.Runs(vs, N.Prog.two(g), z, i), +view: S.View.of(cs, 0n, N.Prog.two(g), u), +st: S.Control.is(u, 0, 0),
  +five: S.Control.is(u, 5, 0), c: B.Count.zero(u), way: So.Way(k, d, g, fx, s, keep, o, xs, z, u)) -> After(k, d, g, fx, s, o, xs, m, vs, u, cs):
  match k way:
    case 0n no:
      Bh.never(After(0n, d, g, fx, s, o, xs, m, vs, u, cs), no)
    case 1n++p Tuple{pl, f}:
      at(o, p, d, g, fx, s, xs, m, i, vs, z, u, cs, fw, view, le, runs, c, pl, five, +m2 => +i2 => +us => +y => +w => +ds => +keep2 => +l2 => +r2 => +v2 => +s2 => k2 => c2 => w2 => turns(p, d, g, fx, s, o, xs, m2, i2, us, y, w, ds, keep2, fw, l2, r2, v2, s2, k2, c2, w2),
        (%status(u, st) : So.At(p, d, g, fx, s, xs, z, u, _, o); f(u)(Sh.near.refl(keep, N.Prog.two(g), u, five))))
