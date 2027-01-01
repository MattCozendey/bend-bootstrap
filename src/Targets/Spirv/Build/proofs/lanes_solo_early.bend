# The turns of the first module before control has the slices
# ==========================================================
#
# As lanes_solo_turns.bend, for Early of lanes_solo.bend: there is no view of a slice yet, so all is said of the buffers as they are. LEMMA turns: the loop of a dispatch stops where Early still is, no longer than before; or a Way begins in it;
# or the lane is at the first call, or behind it. In the last two cases some passes of the loop are left.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/touched_there.bend as Tt
import ../../Machine/proofs/together_marks.bend as Mz
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_host.bend as Bh
import ./lanes_solo.bend as So
import ./lanes_solo_host.bend as Sh
import ./lanes_solo_turns.bend as Tn

def Mst() -> Data:
  Maybe<&2, Me.St>

def Same(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(So.Behind.same(two, u, w), Tn.Like(u, w))

# The loop on cs is over, with the status q, and a shorter Early goes on from cs2
def Halted(+k: Nat, +start: Bool, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +vs: B.Vars(), +cs: Mm.Buffers) -> Type:
  Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, cs2 => Sigma<U32, q => Sigma<Nat, j => Gc.And({Tn.Loop(m, vs, cs) == Some{Me.St{ws, cs2}} : Mst()}, Gc.And(S.Vars.cpu(ws, y), Gc.And(S.Control.is(cs2, 0, q),
    Gc.And(Same(N.Prog.two(g), cs, cs2), Gc.And(So.Early.count(cs2), Gc.And(S.Control.is(cs2, 5, 0), Gc.Le(1n+j, k))))))) & So.Early(j, start, d, g, fx, s, Tn.Asked(q), o, xs, y, cs2)>>>>>

# the lane is at y and cs2, and the loop goes on from there with i turns after the next one, and n passes
def Goes(+g: N.Prog, +m: Nat, +vs: B.Vars(), +cs: Mm.Buffers, +ws: B.Vars(), +y: S.Cpu, +cs2: Mm.Buffers, +i: U32, +n: Nat) -> Data:
  Gc.And({Tn.Loop(m, vs, cs) == Tn.Loop(n, ws, cs2) : Mst()}, Gc.And(Gc.And(B.Runs(ws, N.Prog.two(g), y, i), Gc.Le(1n+U32.to_nat(i), n)), Gc.And(Same(N.Prog.two(g), cs, cs2), S.Control.is(cs2, 0, 0))))

# a Way begins
def Begins(+k: Nat, +start: Bool, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +vs: B.Vars(), +cs: Mm.Buffers) -> Type:
  Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, cs2 => Sigma<U32, i => Sigma<Nat, n => Sigma<Nat, j => Sigma<Bool, keep => Gc.And(Goes(g, m, vs, cs, ws, y, cs2, i, n), Gc.And(S.Control.is(cs2, 5, 0), Gc.Le(j, k))) & So.Begins.if(start, j, d, g, fx, s, keep, o, xs, y, cs2)>>>>>>>

# the call is here, or some steps ago
def Came(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +m: Nat, +vs: B.Vars(), +cs: Mm.Buffers) -> Type:
  Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, cs2 => Sigma<U32, i => Sigma<Nat, n => Gc.And(Goes(g, m, vs, cs, ws, y, cs2, i, n), Gc.And(So.Early.count(cs2), Gc.And({o == B.Says.has{} : B.Says}, Gc.And(S.Placed(y), Gc.And(S.Control.is(cs2, G.Wait.wide(), 0), S.Control.is(cs2, 5, 0)))))) & So.Early.came(g, fx, s, y, cs2)>>>>>

def After(+k: Nat, +start: Bool, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +vs: B.Vars(), +cs: Mm.Buffers) -> Type:
  Either<Halted(k, start, d, g, fx, s, o, xs, m, vs, cs), Either<Begins(k, start, d, g, fx, s, o, xs, m, vs, cs), Came(g, fx, s, o, m, vs, cs)>>

# What stays
# ----------

def size(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, h: Same(two, u, w)) -> {W.Size(w, 0) == W.Size(u, 0) : Maybe<&2, U32>}:
  (_, (e, _)) = h
  Equal.trans(Maybe<&2, U32>, W.Size(w, 0), Tr.Tree.get(U32, Mz.Sizes(w), 0), W.Size(u, 0), Equal.sym(Maybe<&2, U32>, Tr.Tree.get(U32, Mz.Sizes(w), 0), W.Size(w, 0), Mz.size.at(w, 0)),
    Equal.trans(Maybe<&2, U32>, Tr.Tree.get(U32, Mz.Sizes(w), 0), Tr.Tree.get(U32, Mz.Sizes(u), 0), W.Size(u, 0), Equal.cong(Tr.Tree<U32>, Maybe<&2, U32>, t => Tr.Tree.get(U32, t, 0), Mz.Sizes(w), Mz.Sizes(u), e), Mz.size.at(u, 0)))

def same.then(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +a: Same(two, u, v), b: Same(two, v, w)) -> Same(two, u, w):
  ((+n, (+sn, a1)), +a2) = a
  ((+k, (+sk, b1)), +b2) = b
  +e : {k == n : U32} = K.some.inj(U32, k, n, Equal.trans(Maybe<&2, U32>, Some{k}, W.Size(v, 0), Some{n}, Equal.sym(Maybe<&2, U32>, W.Size(v, 0), Some{k}, sk), Equal.trans(Maybe<&2, U32>, W.Size(v, 0), W.Size(u, 0), Some{n}, size(two, u, v, a), sn)))
  ((n, (sn, Bh.both.trans(Nat.sub(U32.to_nat(n), Sl.Slice.links(two)), u, v, w, Sl.Slice.links(two), a1, (%e : S.Words.both(Nat.sub(U32.to_nat(_), Sl.Slice.links(two)), v, 0, Sl.Slice.links(two), w, 0, Sl.Slice.links(two)); b1)))), Tn.like.then(u, v, w, a2, b2))

def same.turn(+two: Nat, +vs: B.Vars(), +u: Mm.Buffers, +ws: B.Vars(), +w: Mm.Buffers, e: {Tn.Turn(vs, u) == Some{Me.St{ws, w}} : Mst()}, b: So.Behind.same(two, u, w)) -> Same(two, u, w):
  (b, Tn.like.turn(vs, u, ws, w, e))

def Sized(+cs: Mm.Buffers) -> Data:
  Hp.Ex(U32, n => {W.Size(cs, 0) == Some{n} : Maybe<&2, U32>})

def same.refl(+two: Nat, +cs: Mm.Buffers, h: Sized(cs)) -> Same(two, cs, cs):
  (+n, s) = h
  ((n, (s, Bh.both(Nat.sub(U32.to_nat(n), Sl.Slice.links(two)), cs, 0, Sl.Slice.links(two)))), ({==}, {==}))

def sized.move(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +a: Same(two, u, w), h: Sized(u)) -> Sized(w):
  (+n, s) = h
  (n, Equal.trans(Maybe<&2, U32>, W.Size(w, 0), W.Size(u, 0), Some{n}, size(two, u, w, a), s))

# The loop
# --------

def goes.lift(+g: N.Prog, +m: Nat, +vs: B.Vars(), +cs: Mm.Buffers, +us: B.Vars(), +cs1: Mm.Buffers, +e: {Tn.Loop(1n+m, vs, cs) == Tn.Loop(m, us, cs1) : Mst()}, +b: Same(N.Prog.two(g), cs, cs1), +ws: B.Vars(), +y: S.Cpu, +cs2: Mm.Buffers, +i: U32, +n: Nat, h: Goes(g, m, us, cs1, ws, y, cs2, i, n)) ->
  Goes(g, 1n+m, vs, cs, ws, y, cs2, i, n):
  (l, (a, (c, st))) = h
  (Equal.trans(Mst(), Tn.Loop(1n+m, vs, cs), Tn.Loop(m, us, cs1), Tn.Loop(n, ws, cs2), e, l), (a, (same.then(N.Prog.two(g), cs, cs1, cs2, b, c), st)))

def lift(+p: Nat, +start: Bool, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +vs: B.Vars(), +cs: Mm.Buffers, +us: B.Vars(), +cs1: Mm.Buffers, +e: {Tn.Loop(1n+m, vs, cs) == Tn.Loop(m, us, cs1) : Mst()}, +b: Same(N.Prog.two(g), cs, cs1), h: After(p, start, d, g, fx, s, o, xs, m, us, cs1)) ->
  After(1n+p, start, d, g, fx, s, o, xs, 1n+m, vs, cs):
  match h:
    case Inl{Tuple{+ws, Tuple{+y, Tuple{+cs2, Tuple{+q, Tuple{+j, Tuple{Tuple{+l, Tuple{a, Tuple{st, Tuple{+c, Tuple{z, Tuple{kept, +le}}}}}}, x}}}}}}}:
      Inl{(ws, (y, (cs2, (q, (j, ((Equal.trans(Mst(), Tn.Loop(1n+m, vs, cs), Tn.Loop(m, us, cs1), Some{Me.St{ws, cs2}}, e, l), (a, (st, (same.then(N.Prog.two(g), cs, cs1, cs2, b, c), (z, (kept, K.lt.weak(j, p, K.le.lt(j, p, le)))))))), x))))))}
    case Inr{Inl{Tuple{+ws, Tuple{+y, Tuple{+cs2, Tuple{+i, Tuple{+n, Tuple{+j, Tuple{+keep, Tuple{Tuple{a, Tuple{kept, +le}}, x}}}}}}}}}}:
      Inr{Inl{(ws, (y, (cs2, (i, (n, (j, (keep, ((goes.lift(g, m, vs, cs, us, cs1, e, b, ws, y, cs2, i, n, a), (kept, K.le.succ(j, p, le))), x))))))))}}
    case Inr{Inr{Tuple{+ws, Tuple{+y, Tuple{+cs2, Tuple{+i, Tuple{+n, Tuple{Tuple{a, r}, x}}}}}}}}:
      Inr{Inr{(ws, (y, (cs2, (i, (n, ((goes.lift(g, m, vs, cs, us, cs1, e, b, ws, y, cs2, i, n, a), r), x))))))}}

# the loop from any place that Early p steps before the call may have
def Rest(+p: Nat, +start: Bool, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes()) -> Type:
  @+m: Nat -> @+i: U32 -> @+vs: B.Vars() -> @+z: S.Cpu -> @+cs: Mm.Buffers -> @+keep: Bool -> Gc.Le(1n+U32.to_nat(i), m) -> B.Runs(vs, N.Prog.two(g), z, i) -> S.Control.is(cs, 0, 0) -> S.Control.is(cs, 5, 0) -> So.Early.count(cs) -> Sized(cs) ->
    So.Early(p, start, d, g, fx, s, keep, o, xs, z, cs) -> After(p, start, d, g, fx, s, o, xs, m, vs, cs)

def went(+p: Nat, +start: Bool, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +i: U32, +vs: B.Vars(), +cs: Mm.Buffers, +le: Gc.Le(U32.to_nat(i), m), +r: S.Vars.has(vs, Ma.Run(), 1), +sz: Sized(cs), +ws: B.Vars(), +y: S.Cpu, +cs1: Mm.Buffers, +q: U32, +e: {Tn.Turn(vs, cs) == Some{Me.St{ws, cs1}} : Mst()},
  ran: B.Ran(ws, N.Prog.two(g), y, i, q), +st: S.Control.is(cs1, 0, q), +b: So.Behind.same(N.Prog.two(g), cs, cs1), c: So.Early.count(cs1), five: S.Control.is(cs1, 5, 0), x: So.Early(p, start, d, g, fx, s, Tn.Asked(q), o, xs, y, cs1), go: Rest(p, start, d, g, fx, s, o, xs)) -> After(1n+p, start, d, g, fx, s, o, xs, 1n+m, vs, cs):
  match ran:
    case Tuple{f, Tuple{cpu, Tuple{n, Inl{Tuple{+on, Tuple{run, left}}}}}}:
      +q0 : {q == 0 : U32} = Q.eq.of(q, 0, K.and.l(U32.is_eq(q, 0), U32.is_lt(0, i), on))
      +i0 : {U32.is_lt(0, i) == True{} : Bool} = K.and.r(U32.is_eq(q, 0), U32.is_lt(0, i), on)
      +a = same.turn(N.Prog.two(g), vs, cs, ws, cs1, e, b)
      lift(p, start, d, g, fx, s, o, xs, m, vs, cs, ws, cs1, Tn.loop.step(m, vs, cs, ws, cs1, r, e), a,
        go(m)(U32.sub(i, 1))(ws)(y)(cs1)(Tn.Asked(q))((%Tn.pred(i, i0) : Gc.Le(_, m); le))((f, (cpu, (n, (run, left)))))((%q0 : S.Control.is(cs1, 0, _); st))(five)(c)(sized.move(N.Prog.two(g), cs, cs1, a, sz))(x))
    case Tuple{f, Tuple{cpu, Tuple{_, Inr{off}}}}:
      Inl{(ws, (y, (cs1, (q, (p, ((Equal.trans(Mst(), Tn.Loop(1n+m, vs, cs), Tn.Loop(m, ws, cs1), Some{Me.St{ws, cs1}}, Tn.loop.step(m, vs, cs, ws, cs1, r, e), Tn.loop.stop(m, ws, cs1, off)),
        (cpu, (st, (same.turn(N.Prog.two(g), vs, cs, ws, cs1, e, b), (c, (five, K.le.refl(1n+p))))))), x))))))}

def turn.of(+p: Nat, +start: Bool, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +i: U32, +vs: B.Vars(), +cs: Mm.Buffers, +le: Gc.Le(U32.to_nat(i), m), +r: S.Vars.has(vs, Ma.Run(), 1), +sz: Sized(cs), +five: S.Control.is(cs, 5, 0), go: Rest(p, start, d, g, fx, s, o, xs),
  h: Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<U32, q => Gc.And({Tn.Turn(vs, cs) == Some{Me.St{ws, w}} : Mst()}, Gc.And(B.Ran(ws, N.Prog.two(g), y, i, q), Gc.And(S.Control.is(w, 0, q),
    Gc.And(So.Behind.same(N.Prog.two(g), cs, w), Gc.And(So.Early.count(w), So.Five(cs, w)))))) & So.Early(p, start, d, g, fx, s, Tn.Asked(q), o, xs, y, w)>>>>) -> After(1n+p, start, d, g, fx, s, o, xs, 1n+m, vs, cs):
  (+ws, (+y, (+w, (+q, ((+e, (ran, (+st, (+b, (c, e5))))), x))))) = h
  went(p, start, d, g, fx, s, o, xs, m, i, vs, cs, le, r, sz, ws, y, w, q, e, ran, st, b, c, So.five(cs, w, e5, five), x, go)

def Later(+p: Nat, +start: Bool, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step) -> B.Later():
  keep => o => xs => z => v => So.Early(p, start, d, g, fx, s, keep, o, xs, z, v)

def turn(m: Nat, +p: Nat, +start: Bool, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +i: U32, +vs: B.Vars(), +z: S.Cpu, +cs: Mm.Buffers, +le: Gc.Le(1n+U32.to_nat(i), m), +runs: B.Runs(vs, N.Prog.two(g), z, i), +sz: Sized(cs), +five: S.Control.is(cs, 5, 0), go: Rest(p, start, d, g, fx, s, o, xs),
  t: So.Early.turn(Later(p, start, d, g, fx, s), N.Prog.two(g), o, xs, z, cs)) -> After(1n+p, start, d, g, fx, s, o, xs, m, vs, cs):
  match m:
    case 0n:
      K.ff(After(1n+p, start, d, g, fx, s, o, xs, 0n, vs, cs), le)
    case 1n++n:
      turn.of(p, start, d, g, fx, s, o, xs, n, i, vs, cs, le, Tn.runs.on(vs, N.Prog.two(g), z, i, runs), sz, five, go, t(i)(vs)(runs))

def At(+p: Nat, +start: Bool, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, +q: Nat, +o: B.Says) -> Type:
  So.Early.at(Later(p, start, d, g, fx, s), d, g, fx, s, xs, z, u, q, o)

def at(o: B.Says, +p: Nat, +start: Bool, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +m: Nat, +i: U32, +vs: B.Vars(), +z: S.Cpu, +cs: Mm.Buffers, +le: Gc.Le(1n+U32.to_nat(i), m), +runs: B.Runs(vs, N.Prog.two(g), z, i), +st: S.Control.is(cs, 0, 0), +sz: Sized(cs), c: So.Early.count(cs), pl: S.Placed(z), wd: S.Control.is(cs, G.Wait.wide(), 0), +five: S.Control.is(cs, 5, 0), go: Rest(p, start, d, g, fx, s, o, xs),
  h: At(p, start, d, g, fx, s, xs, z, cs, 0n, o)) -> After(1n+p, start, d, g, fx, s, o, xs, m, vs, cs):
  match o go h:
    case B.Says.has{} _ Inl{a}:
      Inr{Inr{(vs, (z, (cs, (i, (m, ((({==}, ((runs, le), (same.refl(N.Prog.two(g), cs, sz), st))), (c, ({==}, (pl, (wd, five))))), a))))))}}
    case B.Says.has{} f Inr{t}:
      turn(m, p, start, d, g, fx, s, B.Says.has{}, xs, i, vs, z, cs, le, runs, sz, five, f, t)
    case B.Says.wants{} f t:
      turn(m, p, start, d, g, fx, s, B.Says.wants{}, xs, i, vs, z, cs, le, runs, sz, five, f, t)
    case B.Says.gives{+y} f t:
      turn(m, p, start, d, g, fx, s, B.Says.gives{y}, xs, i, vs, z, cs, le, runs, sz, five, f, t)

def way(+p: Nat, +start: Bool, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +i: U32, +vs: B.Vars(), +z: S.Cpu, +cs: Mm.Buffers, +keep: Bool, +le: Gc.Le(1n+U32.to_nat(i), m), +runs: B.Runs(vs, N.Prog.two(g), z, i), +st: S.Control.is(cs, 0, 0), five: S.Control.is(cs, 5, 0), +sz: Sized(cs), x: So.Begins.if(start, p, d, g, fx, s, keep, o, xs, z, cs)) -> After(p, start, d, g, fx, s, o, xs, m, vs, cs):
  Inr{Inl{(vs, (z, (cs, (i, (m, (p, (keep, ((({==}, ((runs, le), (same.refl(N.Prog.two(g), cs, sz), st))), (five, K.le.refl(p))), x))))))))}}

# LEMMA: the loop of a dispatch
def turns(k: Nat, +start: Bool, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +i: U32, +vs: B.Vars(), +z: S.Cpu, +cs: Mm.Buffers, +keep: Bool, +le: Gc.Le(1n+U32.to_nat(i), m), +runs: B.Runs(vs, N.Prog.two(g), z, i), +st: S.Control.is(cs, 0, 0), +five: S.Control.is(cs, 5, 0), c: So.Early.count(cs), +sz: Sized(cs),
  x: So.Early(k, start, d, g, fx, s, keep, o, xs, z, cs)) -> After(k, start, d, g, fx, s, o, xs, m, vs, cs):
  match k x:
    case 0n no:
      Bh.never(After(0n, start, d, g, fx, s, o, xs, m, vs, cs), no)
    case 1n++p Inl{b}:
      way(1n+p, start, d, g, fx, s, o, xs, m, i, vs, z, cs, keep, le, runs, st, five, sz, b)
    case 1n++p Inr{Tuple{Tuple{+wd, pl}, f}}:
      at(o, p, start, d, g, fx, s, xs, m, i, vs, z, cs, le, runs, st, sz, c, pl, wd, five, +m2 => +i2 => +us => +y => +ds => +keep2 => +l2 => +r2 => +s2 => +k2 => c2 => +z2 => x2 => turns(p, start, d, g, fx, s, o, xs, m2, i2, us, y, ds, keep2, l2, r2, s2, k2, c2, z2, x2),
        (%Tn.status(cs, st) : At(p, start, d, g, fx, s, xs, z, cs, _, o); f(cs)(Sh.near.refl(keep, N.Prog.two(g), cs, five))))
