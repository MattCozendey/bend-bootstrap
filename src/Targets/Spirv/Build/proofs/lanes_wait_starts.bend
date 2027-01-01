import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Model/impl.bend as Sv
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as Ss
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/dispatch.bend as D
import ../../Machine/proofs/dispatch_size.bend as Dz
import ../../Machine/proofs/group_counted.bend as Cn
import ../../Machine/proofs/took_need.bend as Nd
import ../../Machine/proofs/took_lane.bend as Tl
import ../../Machine/proofs/took_real.bend as Re
import ../../Machine/proofs/floats/root.bend as Rt
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/wait.bend as Wa
import ../../Machine/proofs/host/one.bend as On
import ../../Machine/proofs/host/cost.bend as Co
import ../../Machine/proofs/host/fresh.bend as Fr
import ../../Machine/proofs/together_law.bend as Lw
import ../../Machine/proofs/wait_ok.bend as Go
import ../../Machine/proofs/wait_tree.bend as Gt
import ../../Machine/proofs/wait_lanes.bend as Gl
import ../../Machine/proofs/wait_starts.bend as Ws
import ../../Machine/proofs/wait_all.bend as Al
import ./lanes_state.bend as S
import ./lanes_host_starts.bend as Hs

# What the host does with a dispatch of the first module
# ======================================================
#
# As ./lanes_host_starts.bend and On.dispatch of ../../Machine/proofs/host/one.bend, for a host whose first part is the module of G.Wait.shader.

# The steps
# ---------

# the loop with one turn weighs so much
def one() -> Li.Le(Gl.Cost(1n), 1186n):
  {==}

def cost(+t: Nat, +j: Nat, +h: Li.Le(j, 1n+t)) -> Li.Le(Gl.Cost(j), Nat.mul(1n+t, 1186n)):
  K.le.trans(Gl.Cost(j), Nat.mul(1n+t, Gl.Cost(1n)), Nat.mul(1n+t, 1186n), Co.turns(t, j, Go.A(), Ma.V(Ma.Run()), Go.Turns(), Go.Z(), h), Rt.mul.mono(1n+t, 1n+t, Gl.Cost(1n), 1186n, K.le.refl(1n+t), one()))

def bound.of(+g: Nd.Weights, +t: Nat, +x: Nat, +y: Nat, +hx: Li.Le(x, Nat.add(1186n, y)), +hy: Li.Le(y, Nat.mul(t, Nd.Wt(g)))) -> Li.Le(Nat.add(30n, Nat.add(28n, Nat.add(5n, x))), Cn.Bound(Tl.Steps(g, t))):
  +w = Nd.Wt(g)
  Li.lin([x, y, Nat.mul(8n, Nd.Wb(g)), Nd.Wd(g), Nd.Wr(g), w, Nat.mul(t, w), Nat.mul(t, Nd.Parks(g))],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1186n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{6n}}],
    Li.Ex.add{Li.Ex.k{30n}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{0n}}}},
    Li.Ex.add{Li.Ex.k{88n}, Li.Ex.add{Li.Ex.k{86n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.k{1884n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{47601n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}, Li.Ex.v{7n}}}}}}}}}},
    {==}, (hx, (hy, {==})))

# a lane of this module takes no more steps than one of the other module
def bound(+t: Nat, +j: Nat, +h: Li.Le(j, 1n+t)) -> Li.Le(Gl.Bound(j), Cn.Bound(Tl.Steps(Re.Real(), t))):
  bound.of(Re.Real(), t, Gl.Cost(j), Nat.mul(t, 1186n), cost(t, j, h), Rt.mul.mono(t, t, 1186n, Nd.Wt(Re.Real()), K.le.refl(t), {==}))

# the steps that the host gives a lane, but for its first ones
def Left(+t: Nat, +words: Nat) -> Nat:
  Nat.sub(Nat.mul(1n+t, words), 63n)

def begins(+t: Nat, +words: Nat, +h: Li.Le(1249n, words)) -> Li.Le(63n, Nat.mul(1n+t, words)):
  K.le.trans(63n, words, Nat.mul(1n+t, words), K.le.trans(63n, 1249n, words, {==}, h), K.le.add(words, Nat.mul(t, words)))

def left.is(+t: Nat, +words: Nat, +h: Li.Le(63n, Nat.mul(1n+t, words))) -> {Nat.mul(1n+t, words) == Ws.Turns(Left(t, words)) : Nat}:
  Equal.sym(Nat, Nat.add(63n, Left(t, words)), Nat.mul(1n+t, words), K.le.sub(63n, Nat.mul(1n+t, words), h))

def left.le(+s: Nat, +l: Nat, +b: Nat, +e: {b == Nat.add(63n, l) : Nat}, h: Li.Le(Nat.add(63n, s), b)) -> Li.Le(s, l):
  Li.lin([s, l], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{63n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{63n}, Li.Ex.v{1n}}}], Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, ((%e : Li.Le(Nat.add(63n, s), _); h), {==}))

def enough(+t: Nat, +words: Nat, +j: Nat, +hw: Li.Le(1249n, words), +h: Li.Le(j, 1n+t)) -> Li.Le(Gl.Cost(j), Left(t, words)):
  left.le(Gl.Cost(j), Left(t, words), Nat.mul(1n+t, words), left.is(t, words, begins(t, words, hw)),
    On.fold(63n, 1186n, words, t, Gl.Cost(j), cost(t, j, h), hw, K.le.trans(1186n, 1249n, words, {==}, hw)))

# The start
# ---------

def Wait.part(+words: Nat) -> Sv.Spirv.Part:
  Sv.Spirv.Part{Gt.Module(words), Gl.Code(words)}

def made(+words: Nat, +n: Nat, +left: Nat, +fits: {N.fits(Nu.n32(), n) == True{} : Bool}) ->
  {Ds.Lanes.new(n, 0, Gt.Module(words), Gl.Code(words), Ws.Groups(Gr.U(n)), Ws.Turns(left)) == Some{Ws.Lanes(n, words, Gr.U(n), left, 0n)} : Maybe<&2, Od.Lanes()>}:
  Ws.started(n, words, Gr.U(n), left, 0n, (%Equal.sym(Nat, U32.to_nat(Gr.U(n)), n, N.fits.eq(Nu.n32(), n, fits)) : L.Le(n, _); K.le.refl(n)))

def new(+words: Nat, +n: U32, +left: Nat, +bs: Mm.Buffers) -> {Ds.Run.new(Gt.Module(words), Gl.Code(words), Ws.Groups(n), Ws.Turns(left), bs) == Ds.Run.on{Ws.Lanes(U32.to_nat(n), words, Gr.U(U32.to_nat(n)), left, 0n), Mm.Buffers.settle(bs)} : Ds.Run}:
  %Equal.sym(U32, U32.mul(Ds.Three.all(D.Groups(n)), Ds.Three.all(D.One())), n, D.count(n)) : {Ds.Run.start(Ds.Lanes.new(U32.to_nat(_), 0, Gt.Module(words), Gl.Code(words), Ws.Groups(n), Ws.Turns(left)), bs) == Ds.Run.on{Ws.Lanes(U32.to_nat(n), words, Gr.U(U32.to_nat(n)), left, 0n), Mm.Buffers.settle(bs)} : Ds.Run}
  Equal.cong(Maybe<&2, Od.Lanes()>, Ds.Run, x => Ds.Run.start(x, bs), Ds.Lanes.new(U32.to_nat(n), 0, Gt.Module(words), Gl.Code(words), Ws.Groups(n), Ws.Turns(left)), Some{Ws.Lanes(U32.to_nat(n), words, Gr.U(U32.to_nat(n)), left, 0n)},
    (%Pc.u.to(n) : {Ds.Lanes.new(U32.to_nat(n), 0, Gt.Module(words), Gl.Code(words), Ws.Groups(_), Ws.Turns(left)) == Some{Ws.Lanes(U32.to_nat(n), words, Gr.U(U32.to_nat(n)), left, 0n)} : Maybe<&2, Od.Lanes()>}; made(words, U32.to_nat(n), left, Na.to.fits(n))))

# all lanes, as the model starts them
def Begun(+words: Nat, +n: U32, +t: Nat, +bs: Mm.Buffers) -> Ds.Run:
  Ds.Run.on{Ws.Lanes(U32.to_nat(n), words, Gr.U(U32.to_nat(n)), Left(t, words), 0n), Mm.Buffers.settle(On.Fresh(bs, t))}

def goes(+b: Sv.Spirv.Part, +words: Nat, +g: U32, +most: U32, +bs: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Hs.Bs(), +qs: Hs.Bs(), +one: {Sv.Spirv.control(bs, 1) == 0 : U32}, +h: Li.Le(63n, Nat.mul(1n+Sv.Spirv.turn(ts), words))) ->
  {Sv.Spirv.dispatch(Sv.Spirv.Host{[Wait.part(words), b], g, most}, bs, order, ts, gs, xs, qs) == Sv.Spirv.Next.go{Sv.Spirv.State{Begun(words, Sv.Spirv.groups(ts, g), Sv.Spirv.turn(ts), bs), Gl.Code(words), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}} : Sv.Spirv.Next}:
  +n = Sv.Spirv.groups(ts, g)
  +t = Sv.Spirv.turn(ts)
  +b1 = On.Fresh(bs, t)
  %Equal.sym(U32, Sv.Spirv.control(bs, 1), 0, one) : {Bool.pick(Sv.Spirv.Next, U32.is_lt(_, 65536), Sv.Spirv.or_bad(Maybe.map(&2, Sv.Spirv.Part, Sv.Spirv.Next,
    p => Sv.Spirv.Part.start(p, Sv.Spirv.groups(ts, g), Sv.Spirv.turn(ts), Sv.Spirv.with_control(bs, 0, 0), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs), List.get(&2, Sv.Spirv.Part, [Wait.part(words), b], U32.to_nat(_)))), Sv.Spirv.bad())
    == Sv.Spirv.Next.go{Sv.Spirv.State{Begun(words, Sv.Spirv.groups(ts, g), Sv.Spirv.turn(ts), bs), Gl.Code(words), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}} : Sv.Spirv.Next}
  Equal.cong(Ds.Run, Sv.Spirv.Next, x => Sv.Spirv.Next.go{Sv.Spirv.State{x, Gl.Code(words), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}}, Ds.Run.new(Gt.Module(words), Gl.Code(words), Ws.Groups(n), Nat.mul(1n+t, words), b1), Begun(words, n, t, bs),
    (%Equal.sym(Nat, Nat.mul(1n+t, words), Ws.Turns(Left(t, words)), left.is(t, words, h)) : {Ds.Run.new(Gt.Module(words), Gl.Code(words), Ws.Groups(n), _, b1) == Begun(words, n, t, bs) : Ds.Run}; new(words, n, Left(t, words), b1)))

# The end
# -------

def more(+k: Nat, +b: Nat, +h: Sv.Spirv.Host, +c: Ln.Code, +t: Mm.Buffers, +x: Sv.Spirv.Next, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Hs.Bs(), +qs: Hs.Bs(), +le: Li.Le(k, b), s: On.Served(k, h, c, t, x, order, ts, gs, xs, qs)) -> On.Served(b, h, c, t, x, order, ts, gs, xs, qs):
  match s:
    case Tuple{+u, Tuple{+ds, Tuple{Tuple{+p, +q}, g}}}:
      (u, (ds, ((K.le.trans(u, k, b, p, le), q), g)))

# the turns that the shader sees, which are no more than t
def Seen(+t: Nat) -> Nat:
  U32.to_nat(U32.from_nat(t))

def steps(+b: Nat, +n: U32, +t: Nat, +j: Nat, +hb: Hs.Enough(b), +h: Li.Le(j, 1n+Seen(t))) -> Li.Le(Nat.mul(U32.to_nat(n), Gl.Bound(j)), b):
  K.le.trans(Nat.mul(U32.to_nat(n), Gl.Bound(j)), Nat.mul(U32.to_nat(n), Cn.Bound(Tl.Steps(Re.Real(), Seen(t)))), b, Rt.mul.mono(U32.to_nat(n), U32.to_nat(n), Gl.Bound(j), Cn.Bound(Tl.Steps(Re.Real(), Seen(t))), K.le.refl(U32.to_nat(n)), bound(Seen(t), j, h)), Hs.enough.le(b, n, U32.from_nat(t), hb))

def small(+s: Nat, +rm: Wa.Room(s)) -> {N.fits(30n, U32.to_nat(Gr.U(s))) == True{} : Bool}:
  (+f, _) = rm
  %Equal.sym(Nat, U32.to_nat(Gr.U(s)), s, Pc.to.u(s, N.fits.more(30n, 2n, s, f))) : {N.fits(30n, _) == True{} : Bool}
  f

# what the lanes find, of what is known of the buffers without marks
def names(+s: Nat, +bs: Mm.Buffers, +t: Nat, +rm: Wa.Room(s), +es: {W.Size(Mm.Buffers.settle(On.Fresh(bs, t)), 0) == Some{Gr.U(s)} : Maybe<&2, U32>}, +zero: S.Control.is(Mm.Buffers.settle(On.Fresh(bs, t)), 1, 0)) -> {Sv.Spirv.control(bs, 1) == 0 : U32}:
  +b1 = On.Fresh(bs, t)
  +v = Mm.Buffers.settle(b1)
  Fr.names(s, bs, t, 0, rm, Equal.trans(Maybe<&2, U32>, W.Size(b1, 0), W.Size(v, 0), Some{Gr.U(s)}, Equal.sym(Maybe<&2, U32>, W.Size(v, 0), W.Size(b1, 0), Fr.settled(b1, 0)), es),
    Equal.trans(Maybe<&2, U32>, Me.Read(b1, 0, 1), Me.Read(v, 0, 1), Some{0}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, 1), Me.Read(b1, 0, 1), Lw.read(b1, 0, 1)), zero))

# LAW: a dispatch of the first module ends within b steps, in each order of the lanes, and leaves what G.Wait.shader leaves. words: how many the module has. s: how many words control has. j: how many turns of the loop
def served(+b: Sv.Spirv.Part, +words: Nat, +g: U32, +most: U32, +k: Nat, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Hs.Bs(), +qs: Hs.Bs(), +bs: Mm.Buffers, +s: Nat, +j: Nat, +vs: List<&2, U32>, +w2: Mm.Buffers,
  +hw: Li.Le(1249n, words), +hk: Hs.Enough(k), +hn: {U32.is_lt(0, Sv.Spirv.groups(ts, g)) == True{} : Bool}, +rm: Wa.Room(s), +es: {W.Size(Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts))), 0) == Some{Gr.U(s)} : Maybe<&2, U32>},
  +zero: S.Control.is(Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts))), 1, 0), +hj: Li.Le(j, 1n+Seen(Sv.Spirv.turn(ts))), +run: {Ss.Shader.run(G.Wait.shader(), j, 0, Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts)))) == Some{Me.St{vs, w2}} : Maybe<&2, Me.St>}) ->
  On.Served(k, Sv.Spirv.Host{[Wait.part(words), b], g, most}, Gl.Code(words), w2, Sv.Spirv.dispatch(Sv.Spirv.Host{[Wait.part(words), b], g, most}, bs, order, ts, gs, xs, qs), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs):
  +t = Sv.Spirv.turn(ts)
  +n = Sv.Spirv.groups(ts, g)
  +b1 = On.Fresh(bs, Sv.Spirv.turn(ts))
  +h = {Sv.Spirv.Host{[Wait.part(words), b], g, most} : Sv.Spirv.Host}
  +hj2 = K.le.trans(j, 1n+Seen(t), 1n+t, hj, Na.bits.le(t))
  %Equal.sym(Sv.Spirv.Next, Sv.Spirv.dispatch(Sv.Spirv.Host{[Wait.part(words), b], g, most}, bs, order, ts, gs, xs, qs), Sv.Spirv.Next.go{Sv.Spirv.State{Begun(words, n, t, bs), Gl.Code(words), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}},
      goes(b, words, g, most, bs, order, ts, gs, xs, qs, names(s, bs, t, rm, es, zero), begins(t, words, hw))) : On.Served(k, Sv.Spirv.Host{[Wait.part(words), b], g, most}, Gl.Code(words), w2, _, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs)
  more(Nat.mul(U32.to_nat(n), Gl.Bound(j)), k, h, Gl.Code(words), w2, Sv.Spirv.Next.go{Sv.Spirv.State{Begun(words, n, t, bs), Gl.Code(words), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}}, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs, steps(k, n, t, j, hk, hj),
    On.served(Nat.mul(U32.to_nat(n), Gl.Bound(j)), h, Gl.Code(words), w2, Begun(words, n, t, bs), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs,
      (%Equal.sym(U32, Gr.U(U32.to_nat(n)), n, Pc.u.to(n)) : Od.Done(Nat.mul(U32.to_nat(n), Gl.Bound(j)), Gl.Code(words), w2, Ds.Run.on{Ws.Lanes(U32.to_nat(n), words, _, Left(t, words), 0n), Mm.Buffers.settle(b1)}, order);
        Al.ends(U32.to_nat(n), words, n, Left(t, words), Gr.U(s), j, b1, order, vs, w2, K.lt.le(0n, U32.to_nat(n), Q.lt.nat(0, n, hn)), K.le.refl(U32.to_nat(n)), enough(t, words, j, hw, hj2), Dz.size(Mm.Buffers.settle(b1), Gr.U(s), small(s, rm), es), run))))
