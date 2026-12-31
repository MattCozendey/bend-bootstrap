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
import ../../Machine/proofs/width.bend as Wi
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

def Most() -> Nat:
  Most.of(Word.count())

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

# LEMMA: this number does for each dispatch
def most.le(+n: U32, +t: U32) -> Li.Le(Nat.mul(U32.to_nat(n), Cn.Bound(Tl.Steps(Re.Real(), U32.to_nat(t)))), Most.of(Word.count())):
  most.of(Word.count(), U32.to_nat(n), U32.to_nat(t), word.le(n), word.le(t))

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
