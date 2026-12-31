import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together_start.bend as Sa
import ../../Machine/proofs/dispatch_size.bend as Dz
import ../../Machine/proofs/group_tree.bend as Gt
import ../../Machine/proofs/group_lanes.bend as Gl
import ../../Machine/proofs/group_starts.bend as Gs
import ../../Machine/proofs/group_counted.bend as Cn
import ../../Machine/proofs/took_need.bend as Nd
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/amount.bend as Am
import ../../Model/impl.bend as Sv
import ../../Machine/proofs/dispatch.bend as D
import ../../Machine/proofs/together_law.bend as Lw
import ../../Machine/proofs/took_lane.bend as Tl
import ../../Machine/proofs/took_real.bend as Re
import ../../Machine/proofs/group_long.bend as Gg
import ../../Machine/proofs/floats/common.bend as Cm
import ../../Machine/proofs/floats/root.bend as Rt
import ../../Machine/proofs/wait.bend as Wa
import ../../Machine/proofs/passes_step.bend as Ps
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/host/one.bend as On
import ../../Machine/proofs/host/fresh.bend as Fr
import ../../Machine/proofs/two_power.bend as Wi
import ./lanes_started.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as Nw
import ../../Machine/proofs/group.bend as Sl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_main.bend as M

# What the host starts for the module of many lanes
# =================================================
#
# Started of ./lanes_x2_laws.bend: the lanes of a dispatch, their steps, and what the shader finds in the buffers.

# The lanes
# ---------

def go(c: Nat, +g: Nd.Weights, +en: Nd.Enough(g), +l: Nat, +words: Nat, +n: Nat, +size: U32, +turns: U32, +two: Nat, +k: Nat, +left: Nat, +bs: Mm.Buffers, +v: Cn.Given(Mm.Buffers.settle(bs), turns, two), +le: L.Le(Cn.Steps(g, turns), left), +e: Gs.Long(Mm.Buffers.settle(bs), size)) ->
  M.Module.go(c, l, Gs.Lanes(c, words, Gr.U(n), left, l), M.Disp{n, size, k}, Gl.Code(words), Cn.Bound(Cn.Steps(g, turns)), Mm.Buffers.settle(bs)):
  match c:
    case 0n:
      Unit{}
    case 1n++p:
      (some => Cn.stands(g, en, words, Gr.U(n), left, l, size, turns, two, k, bs, v, le, e, some), (Cn.alone(g, en, words, Gr.U(n), left, l, size, turns, two, k, Mm.Buffers.settle(bs), v, le, e), go(p, g, en, 1n+l, words, n, size, turns, two, k, left, bs, v, le, e)))

# LEMMA: as starts of ./lanes_started.bend, and the steps are enough for each number of turns
def starts(+g: Nd.Weights, +en: Nd.Enough(g), +words: Nat, +n: Nat, +size: U32, +turns: U32, +two: Nat, +k: Nat, +left: Nat, +bs: Mm.Buffers, +v: Cn.Given(Mm.Buffers.settle(bs), turns, two), +le: L.Le(Cn.Steps(g, turns), left), +small: {N.fits(30n, U32.to_nat(size)) == True{} : Bool}, +s: {W.Size(Mm.Buffers.settle(bs), 0) == Some{size} : Maybe<&2, U32>}) ->
  M.Starts(M.Disp{n, size, k}, Gs.Lanes(n, words, Gr.U(n), left, 0n), Gl.Code(words), Cn.Bound(Cn.Steps(g, turns)), Mm.Buffers.settle(bs)):
  go(n, g, en, 0n, words, n, size, turns, two, k, left, bs, v, le, Dz.size(Mm.Buffers.settle(bs), size, small, s))


# The numbers
# -----------

# there are fewer words
def Word.count() -> Nat:
  Q.times2(32n, 1n)

def word.le(u: U32) -> Li.Le(U32.to_nat(u), Word.count()):
  match u:
    case U32{+w}:
      K.lt.weak(N.to(32n, w), Q.times2(32n, 1n), Am.to.lt(32n, w))

# the most steps of a dispatch: as many lanes and turns as there are words
def Most.of(+c: Nat) -> Nat:
  Nat.mul(c, Cn.Bound(Tl.Steps(Re.Real(), c)))

def steps.le(+g: Nd.Weights, +a: Nat, +b: Nat, +h: Li.Le(a, b)) -> Li.Le(Tl.Steps(g, a), Tl.Steps(g, b)):
  +w = Nd.Wt(g)
  +p = Nd.Parks(g)
  Li.lin([Nat.mul(8n, Nd.Wb(g)), Nd.Wd(g), Nd.Wr(g), w, Nat.mul(a, w), Nat.mul(a, p), Nat.mul(b, w), Nat.mul(b, p)], [Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{6n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.v{7n}}],
    Li.Ex.add{Li.Ex.k{1884n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{47601n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}}}}}}},
    Li.Ex.add{Li.Ex.k{1884n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{47601n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{6n}}}}, Li.Ex.v{7n}}}}}}}, {==}, (Cm.mul.mono.l(a, b, w, h), (Cm.mul.mono.l(a, b, p, h), {==})))

def bound.le(+a: Nat, +b: Nat, +h: Li.Le(a, b)) -> Li.Le(Cn.Bound(a), Cn.Bound(b)):
  h

def most.of(+c: Nat, +n: Nat, +t: Nat, +hn: Li.Le(n, c), +ht: Li.Le(t, c)) -> Li.Le(Nat.mul(n, Cn.Bound(Tl.Steps(Re.Real(), t))), Most.of(c)):
  Rt.mul.mono(n, c, Cn.Bound(Tl.Steps(Re.Real(), t)), Cn.Bound(Tl.Steps(Re.Real(), c)), hn, bound.le(Tl.Steps(Re.Real(), t), Tl.Steps(Re.Real(), c), steps.le(Re.Real(), t, c, ht)))

# b steps are enough for each dispatch: b is the number above for as many lanes and turns as there are words. c has a name, so that nobody counts so far
def Enough(+b: Nat) -> Data:
  Sigma<&2, &2, Nat, c => K.P2({c == Word.count() : Nat}, {b == Most.of(c) : Nat})>

# LEMMA
def enough.le(+b: Nat, +n: U32, +t: U32, h: Enough(b)) -> Li.Le(Nat.mul(U32.to_nat(n), Cn.Bound(Tl.Steps(Re.Real(), U32.to_nat(t)))), b):
  match h:
    case Tuple{+c, Tuple{+ec, +eb}}:
      %Equal.sym(Nat, b, Most.of(c), eb) : Li.Le(Nat.mul(U32.to_nat(n), Cn.Bound(Tl.Steps(Re.Real(), U32.to_nat(t)))), _)
      most.of(c, U32.to_nat(n), U32.to_nat(t), (%Equal.sym(Nat, c, Word.count(), ec) : Li.Le(U32.to_nat(n), _); word.le(n)), (%Equal.sym(Nat, c, Word.count(), ec) : Li.Le(U32.to_nat(t), _); word.le(t)))

# LEMMA: there is such a number
def enough.is() -> Enough(Most.of(Word.count())):
  (Word.count(), ({==}, {==}))

# The width
# ---------

def min.right(a: Nat, b: Nat) -> Li.Le(Nat.min(a, b), b):
  match a b:
    case 0n +b0:
      K.le.of_zero(b0)
    case 1n+_ 0n:
      {==}
    case 1n+c 1n+d:
      min.right(c, d)

def min.one(a: Nat, b: Nat, h: Li.Le(1n, a), g: Li.Le(1n, b)) -> Li.Le(1n, Nat.min(a, b)):
  match a b:
    case 0n _:
      K.ff(Li.Le(1n, Nat.min(0n, b)), h)
    case 1n+_ 0n:
      K.ff(Li.Le(1n, 0n), g)
    case 1n+c 1n+d:
      K.le.of_zero(Nat.min(c, d))

def wide(+n: U32, +o: Li.Le(1n, U32.to_nat(n))) -> K.P2(Li.Le(1n, M.Wide(U32.to_nat(n))), Li.Le(M.Wide(U32.to_nat(n)), U32.to_nat(n))):
  %Equal.sym(U32, Gr.U(U32.to_nat(n)), n, Pc.u.to(n)) : K.P2(Li.Le(1n, Nat.min(Nw.Lanes.most(), Nat.pow(2n, U32.log2(_)))), Li.Le(Nat.min(Nw.Lanes.most(), Nat.pow(2n, U32.log2(_))), U32.to_nat(n)))
  (min.one(Nw.Lanes.most(), Nat.pow(2n, U32.log2(n)), {==}, Wi.one(U32.log2(n))), K.le.trans(Nat.min(Nw.Lanes.most(), Nat.pow(2n, U32.log2(n))), Nat.pow(2n, U32.log2(n)), U32.to_nat(n), min.right(Nw.Lanes.most(), Nat.pow(2n, U32.log2(n))), Wi.pow(n, o)))

# The lanes that the model makes
# ------------------------------

def new(+words: Nat, +n: U32, +left: Nat, +bs: Mm.Buffers) -> {Ds.Run.new(Gt.Module(words), Gl.Code(words), Gs.Groups(n), Gs.Turns(left), bs) == Ds.Run.on{Gs.Lanes(U32.to_nat(n), words, Gr.U(U32.to_nat(n)), left, 0n), Mm.Buffers.settle(bs)} : Ds.Run}:
  %Equal.sym(U32, U32.mul(Ds.Three.all(D.Groups(n)), Ds.Three.all(D.One())), n, D.count(n)) : {Ds.Run.start(Ds.Lanes.new(U32.to_nat(_), 0, Gt.Module(words), Gl.Code(words), Gs.Groups(n), Gs.Turns(left)), bs) == Ds.Run.on{Gs.Lanes(U32.to_nat(n), words, Gr.U(U32.to_nat(n)), left, 0n), Mm.Buffers.settle(bs)} : Ds.Run}
  Equal.cong(Maybe<&2, Od.Lanes()>, Ds.Run, x => Ds.Run.start(x, bs), Ds.Lanes.new(U32.to_nat(n), 0, Gt.Module(words), Gl.Code(words), Gs.Groups(n), Gs.Turns(left)), Some{Gs.Lanes(U32.to_nat(n), words, Gr.U(U32.to_nat(n)), left, 0n)},
    (%Pc.u.to(n) : {Ds.Lanes.new(U32.to_nat(n), 0, Gt.Module(words), Gl.Code(words), Gs.Groups(_), Gs.Turns(left)) == Some{Gs.Lanes(U32.to_nat(n), words, Gr.U(U32.to_nat(n)), left, 0n)} : Maybe<&2, Od.Lanes()>}; Ls.made(words, U32.to_nat(n), left, Na.to.fits(n))))

# What the host starts
# --------------------

def Bs() -> Data:
  List<&2, List<&2, Word(8n)>>

def Lanes.part(+words: Nat) -> Sv.Spirv.Part:
  Sv.Spirv.Part{Gt.Module(words), Gl.Code(words)}

# as Started of ./lanes_x2_laws.bend, for a host h, whose dispatches take at most b steps
def Started(+h: Sv.Spirv.Host, +b: Nat, +two: Nat, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Bs(), +qs: Bs(), +bs: Mm.Buffers) -> Type:
  +b1 = {On.Fresh(bs, Sv.Spirv.turn(ts)) : Mm.Buffers}
  Sigma<M.Disp, d => Sigma<Od.Lanes(), ls => Sigma<Ln.Code, c => Sigma<Nat, r =>
    Gc.And({Sv.Spirv.dispatch(h, bs, order, ts, gs, xs, qs) == Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.on{ls, Mm.Buffers.settle(b1)}, c, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}} : Sv.Spirv.Next}, Li.Le(Nat.mul(M.Disp.n(d), r), b)) &
      M.Starts(d, ls, c, r, Mm.Buffers.settle(b1)) & M.Fits(d, two, M.Wide(M.Disp.n(d)), Mm.Buffers.settle(b1))>>>>

# the steps that the host gives a lane, but for its first ones
def Left(+t: Nat, +words: Nat) -> Nat:
  Nat.sub(Nat.mul(1n+t, words), 179n)

def left.is(+t: Nat, +words: Nat, +h: Li.Le(179n, Nat.mul(1n+t, words))) -> {Nat.mul(1n+t, words) == Gs.Turns(Left(t, words)) : Nat}:
  Equal.sym(Nat, Nat.add(179n, Left(t, words)), Nat.mul(1n+t, words), K.le.sub(179n, Nat.mul(1n+t, words), h))

def left.le(+s: Nat, +l: Nat, +b: Nat, +e: {b == Nat.add(179n, l) : Nat}, h: Li.Le(Nat.add(179n, s), b)) -> Li.Le(s, l):
  Li.lin([s, l], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{179n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{179n}, Li.Ex.v{1n}}}], Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, ((%e : Li.Le(Nat.add(179n, s), _); h), {==}))

def goes(+a: Sv.Spirv.Part, +words: Nat, +g: U32, +most: U32, +bs: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Bs(), +qs: Bs(), +one: {Sv.Spirv.control(bs, 1) == 1 : U32}, +h: Li.Le(179n, Nat.mul(1n+Sv.Spirv.turn(ts), words))) ->
  {Sv.Spirv.dispatch(Sv.Spirv.Host{[a, Lanes.part(words)], g, most}, bs, order, ts, gs, xs, qs) == Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.on{Gs.Lanes(U32.to_nat(Sv.Spirv.groups(ts, g)), words, Gr.U(U32.to_nat(Sv.Spirv.groups(ts, g))), Left(Sv.Spirv.turn(ts), words), 0n), Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts)))}, Gl.Code(words), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}} : Sv.Spirv.Next}:
  +n = Sv.Spirv.groups(ts, g)
  +t = Sv.Spirv.turn(ts)
  +b1 = On.Fresh(bs, t)
  %Equal.sym(U32, Sv.Spirv.control(bs, 1), 1, one) : {Bool.pick(Sv.Spirv.Next, U32.is_lt(_, 65536), Sv.Spirv.or_bad(Maybe.map(&2, Sv.Spirv.Part, Sv.Spirv.Next,
    p => Sv.Spirv.Part.start(p, Sv.Spirv.groups(ts, g), Sv.Spirv.turn(ts), Sv.Spirv.with_control(bs, 0, 0), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs), List.get(&2, Sv.Spirv.Part, [a, Lanes.part(words)], U32.to_nat(_)))), Sv.Spirv.bad())
    == Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.on{Gs.Lanes(U32.to_nat(Sv.Spirv.groups(ts, g)), words, Gr.U(U32.to_nat(Sv.Spirv.groups(ts, g))), Left(Sv.Spirv.turn(ts), words), 0n), Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts)))}, Gl.Code(words), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}} : Sv.Spirv.Next}
  Equal.cong(Ds.Run, Sv.Spirv.Next, x => Sv.Spirv.Next.go{Sv.Spirv.State{x, Gl.Code(words), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}}, Ds.Run.new(Gt.Module(words), Gl.Code(words), Gs.Groups(n), Nat.mul(1n+t, words), b1), Ds.Run.on{Gs.Lanes(U32.to_nat(n), words, Gr.U(U32.to_nat(n)), Left(t, words), 0n), Mm.Buffers.settle(b1)},
    (%Equal.sym(Nat, Nat.mul(1n+t, words), Gs.Turns(Left(t, words)), left.is(t, words, h)) : {Ds.Run.new(Gt.Module(words), Gl.Code(words), Gs.Groups(n), _, b1) == Ds.Run.on{Gs.Lanes(U32.to_nat(n), words, Gr.U(U32.to_nat(n)), Left(t, words), 0n), Mm.Buffers.settle(b1)} : Ds.Run}; new(words, n, Left(t, words), b1)))

def room(+x: Nat, +s: Nat, h: Li.Le(Nat.add(x, 64n), s)) -> Li.Le(64n, s):
  K.le.trans(64n, Nat.add(x, 64n), s, K.le.right(x, 64n), h)

# enough words for the first steps of a lane
def begins(+t: Nat, +words: Nat, +h: Li.Le(81921n, words)) -> Li.Le(179n, Nat.mul(1n+t, words)):
  K.le.trans(179n, words, Nat.mul(1n+t, words), K.le.trans(179n, 81921n, words, {==}, h), K.le.add(words, Nat.mul(t, words)))

def enough(+t: Nat, +words: Nat, +h: Li.Le(81921n, words)) -> Li.Le(Cn.Steps(Re.Real(), U32.from_nat(t)), Left(t, words)):
  +s = Tl.Steps(Re.Real(), t)
  K.le.trans(Cn.Steps(Re.Real(), U32.from_nat(t)), Tl.Steps(Re.Real(), t), Left(t, words), steps.le(Re.Real(), U32.to_nat(U32.from_nat(t)), t, Na.bits.le(t)),
    left.le(Tl.Steps(Re.Real(), t), Left(t, words), Nat.mul(1n+t, words), left.is(t, words, begins(t, words, h)), Gg.enough(t, words, h)))

def few(+two: Nat, +sm: Li.Le(two, 512n)) -> Pc.Fits(Nat.add(8n, Ps.Two(two))):
  N.fits.le(Nu.n32(), Nat.add(8n, Ps.Two(two)), 1032n, Li.lin([two], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{512n}}], Li.Ex.add{Li.Ex.k{8n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.k{1032n}, {==}, (sm, {==})), {==})

# LAW: what the host starts when control names the module of all lanes. words: how many the module has. The buffers are those of the dispatch, without marks
def started(+a: Sv.Spirv.Part, +words: Nat, +g: U32, +most: U32, +b: Nat, +two: Nat, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Bs(), +qs: Bs(), +bs: Mm.Buffers, +size: U32,
  +hw: Li.Le(81921n, words), +hb: Enough(b), +sm: Li.Le(two, 512n), +hn: {U32.is_lt(0, Sv.Spirv.groups(ts, g)) == True{} : Bool}, +one: S.Control.is(Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts))), 1, 1),
  +es: {W.Size(Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts))), 0) == Some{size} : Maybe<&2, U32>}, +small: {N.fits(Nu.n30(), U32.to_nat(size)) == True{} : Bool}, +le: Li.Le(Nat.add(Nat.mul(Nw.Lanes.most(), Sl.Slice.size(two)), Nw.Lanes.most()), U32.to_nat(size)),
  +r3: {Me.Read(Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts))), 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +w1: M.Whole(Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts))), 1), +w2: M.Whole(Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts))), 2)) ->
  Started(Sv.Spirv.Host{[a, Lanes.part(words)], g, most}, b, two, order, ts, gs, xs, qs, bs):
  +t = Sv.Spirv.turn(ts)
  +b1 = On.Fresh(bs, Sv.Spirv.turn(ts))
  +v = Mm.Buffers.settle(b1)
  +gn = Sv.Spirv.groups(ts, g)
  +n = U32.to_nat(gn)
  +u = U32.from_nat(t)
  +k = M.Passes(u, two)
  +rm = {(small, room(Nat.mul(Nw.Lanes.most(), Sl.Slice.size(two)), U32.to_nat(size), le)) : Wa.Room(U32.to_nat(size))}
  +e1 = {(%Equal.sym(U32, Gr.U(U32.to_nat(size)), size, Pc.u.to(size)) : {W.Size(On.Fresh(bs, Sv.Spirv.turn(ts)), 0) == Some{_} : Maybe<&2, U32>};
    Equal.trans(Maybe<&2, U32>, W.Size(b1, 0), W.Size(v, 0), Some{size}, Equal.sym(Maybe<&2, U32>, W.Size(v, 0), W.Size(b1, 0), Fr.settled(b1, 0)), es)) : {W.Size(On.Fresh(bs, Sv.Spirv.turn(ts)), 0) == Some{Gr.U(U32.to_nat(size))} : Maybe<&2, U32>}}
  +r2 = {Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 2), Me.Read(b1, 0, 2), Some{u}, Lw.read(b1, 0, 2), Fr.turns(U32.to_nat(size), bs, t, rm, e1)) : {Me.Read(Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts))), 0, 2) == Some{U32.from_nat(Sv.Spirv.turn(ts))} : Maybe<&2, U32>}}
  +g1 = {Equal.trans(Maybe<&2, U32>, Me.Read(b1, 0, 1), Me.Read(v, 0, 1), Some{1}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, 1), Me.Read(b1, 0, 1), Lw.read(b1, 0, 1)), one) : {Me.Read(On.Fresh(bs, Sv.Spirv.turn(ts)), 0, 1) == Some{1} : Maybe<&2, U32>}}
  +o1 = {K.lt.le(0n, U32.to_nat(gn), Q.lt.nat(0, gn, hn)) : Li.Le(1n, U32.to_nat(Sv.Spirv.groups(ts, g)))}
  +wd = {wide(gn, o1) : K.P2(Li.Le(1n, M.Wide(U32.to_nat(gn))), Li.Le(M.Wide(U32.to_nat(gn)), U32.to_nat(gn)))}
  (M.Disp{n, size, k}, (Gs.Lanes(n, words, Gr.U(n), Left(t, words), 0n), (Gl.Code(words), (Cn.Bound(Cn.Steps(Re.Real(), u)),
    ((goes(a, words, g, most, bs, order, ts, gs, xs, qs, Fr.names(U32.to_nat(size), bs, t, 1, rm, e1, g1), begins(t, words, hw)), enough.le(b, gn, u, hb)),
      (starts(Re.Real(), Re.enough(), words, n, size, u, two, k, Left(t, words), b1, ((r2, r3), (sm, few(two, sm))), enough(t, words, hw), small, es),
        ({==}, ((K.p2.fst(Li.Le(1n, M.Wide(n)), Li.Le(M.Wide(n), n), wd), (K.p2.snd(Li.Le(1n, M.Wide(n)), Li.Le(M.Wide(n), n), wd), Na.to.fits(gn))), ((es, small), (le, (r3, ((u, (r2, K.le.refl(k))), (w1, w2)))))))))))))
