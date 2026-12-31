import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../impl.bend as Ma
import ../group.bend as G
import ./touched.bend as To
import ./passes_code.bend as P
import ./passes_step.bend as S
import ./passes_count.bend as Pc
import ./took.bend as Tk
import ./took_cost.bend as Tc
import ./took_pass.bend as Ps
import ./took_moves.bend as Mo

# How many steps the passes of a lane take
# ========================================
#
# ./passes_ends.bend counts passes. Here each pass has its own weight, and w is what is left of the weights.

# the most steps of each kind: of the board, of the pass that decides, of a turn, and what the last of the moves takes more
type Weights is Data:
  Weights{b: Nat, d: Nat, t: Nat, r: Nat}


def Wb(+g: Weights) -> Nat:
  match g:
    case Weights{b, _, _, _}: b

def Wd(+g: Weights) -> Nat:
  match g:
    case Weights{_, d, _, _}: d

def Wt(+g: Weights) -> Nat:
  match g:
    case Weights{_, _, t, _}: t

def Wr(+g: Weights) -> Nat:
  match g:
    case Weights{_, _, _, r}: r

# they are enough
def Enough(+g: Weights) -> Data:
  K.P2(K.P2(Li.Le(Ps.Wb(), Wb(g)), Li.Le(Ps.Wd(), Wd(g))), K.P2(K.P2(Li.Le(Ps.Wt(), Wt(g)), Li.Le(Ps.Wl(), Wt(g))), Li.Le(Ps.Wr(), Wr(g))))

def by(+t: Nat, +a: Nat, +b: Nat, +r: Nat, h: Li.Le(t, Nat.add(a, r)), g: Li.Le(a, b)) -> Li.Le(t, Nat.add(b, r)):
  Li.lin([t, a, b, r], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, {==}, (h, (g, {==})))

# all the moves of one lane: 129 passes of 369 steps, for two <= 512
def Moves.all() -> Nat:
  47601n

# to park, and to be parked
def Parks(+g: Weights) -> Nat:
  Nat.add(Moves.all(), Wr(g))

# 1 + q turns or passes of the walk. The lane may park only in a turn that is not the last one, and l come after this one
def Rounds(+g: Weights, +q: Nat, +l: Nat) -> Nat:
  Nat.add(Nat.mul(1n+q, Wt(g)), Nat.mul(l, Parks(g)))

# l turns come after this one. y: the passes for a walk
def Round(+g: Weights, +y: Nat, +l: Nat) -> Nat:
  Rounds(g, Nat.add(y, l), l)

# from the board on
def Top(+g: Weights, +l: Nat) -> Nat:
  Nat.add(Wd(g), Nat.add(Moves.all(), Nat.add(Wr(g), Round(g, 2n, l))))

def Moves(+e: Nat, +w: Nat, +vs: S.Vals(), +two: Nat) -> Data:
  Either<&2, &2, Li.Le(Nat.add(e, Moves.all()), w), Sigma<&2, &2, U32, c => K.P2(S.Held(vs, G.CH(), c), K.P2(Li.Le(1n+U32.to_nat(c), S.Two(two)),
    Sigma<&2, &2, Nat, j => K.P2(Li.Le(S.Two(two), Nat.add(U32.to_nat(c), Nat.mul(8n, j))), Li.Le(Nat.add(e, Nat.mul(369n, j)), w))>))>>

def Look(+g: Weights, +w: Nat, +vs: S.Vals(), +l: Nat) -> Data:
  Sigma<&2, &2, Nat, s => K.P2(S.Held(vs, G.Stage(), Gr.U(s)), K.P2(K.P2(Li.Le(1n, s), Li.Le(s, 9n)), Li.Le(Nat.add(Nat.mul(9n, Wb(g)), Top(g, l)), Nat.add(w, Nat.mul(s, Wb(g))))))>

def Phase3(+g: Weights, +w: Nat, +vs: S.Vals(), +two: Nat, +y: Nat, +l: Nat) -> Data:
  Either<&2, &2, K.P2(S.Held(vs, G.Stage(), 11), Moves(Nat.add(Wr(g), Round(g, y, l)), w, vs, two)),
    Either<&2, &2, K.P2(S.Held(vs, G.Stage(), 0), Li.Le(Round(g, y, l), w)), K.P2(S.Held(vs, G.Stage(), 10), Moves(Wr(g), w, vs, two))>>

def Phase(+g: Weights, +w: Nat, +vs: S.Vals(), +two: Nat, +l: Nat) -> Data:
  Either<&2, &2, Look(g, w, vs, l), Phase3(g, w, vs, two, 2n, l)>

def Walk(+g: Weights, +w: Nat, +vs: S.Vals(), +q: Nat) -> Data:
  K.P2(S.Held(vs, G.Stage(), 12), K.P2(S.Walked(vs), Li.Le(Nat.add(Nat.mul(S.Extra(Me.At(U32, vs, G.J(), 0)), Wt(g)), Round(g, 0n, q)), w)))

def Need(+g: Weights, +w: Nat, +vs: S.Vals(), +two: Nat) -> Data:
  K.P2(S.Held(vs, Ma.Two(), Gr.U(two)), Sigma<&2, &2, U32, l => K.P2(S.Held(vs, Ma.Left(), l),
    Either<&2, &2, K.P2(S.May(vs), Phase(g, w, vs, two, U32.to_nat(l))), Either<&2, &2, K.P2(S.Walked(vs), Phase3(g, w, vs, two, 0n, U32.to_nat(l))), Walk(g, w, vs, U32.to_nat(l))>>)>)

def Goes(+g: Weights, +w: Nat, +vs: S.Vals(), +two: Nat) -> Data:
  Either<&2, &2, S.Held(vs, Ma.Run(), 0), Need(g, w, vs, two)>

# the same, without Late.var. y: the passes for a walk
def Later(+g: Weights, +y: Nat, +w: Nat, +vs: S.Vals(), +two: Nat) -> Data:
  Either<&2, &2, S.Held(vs, Ma.Run(), 0), K.P2(S.Held(vs, Ma.Two(), Gr.U(two)), Sigma<&2, &2, U32, l => K.P2(S.Held(vs, Ma.Left(), l), Phase3(g, w, vs, two, y, U32.to_nat(l)))>)>

def later.may(+g: Weights, +w: Nat, +vs: S.Vals(), +two: Nat, h: Later(g, 2n, w, vs, two), m: S.May(vs)) -> Goes(g, w, vs, two):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{ht, Tuple{+l, Tuple{hl, ph}}}}:
      Inr{(ht, (l, (hl, Inl{(m, Inr{ph})})))}

def later.walked(+g: Weights, +w: Nat, +vs: S.Vals(), +two: Nat, h: Later(g, 0n, w, vs, two), m: S.Walked(vs)) -> Goes(g, w, vs, two):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{ht, Tuple{+l, Tuple{hl, ph}}}}:
      Inr{(ht, (l, (hl, Inr{Inl{(m, ph)}})))}

# after a pass of t steps with r steps behind it: what is left of w
def Left(+g: Weights, +w: Nat, +ws: S.Vals(), +two: Nat, +t: Nat, +r: Nat) -> Data:
  Sigma<&2, &2, Nat, w2 => K.P2(Goes(g, w2, ws, two), Li.Le(Nat.add(t, w2), Nat.add(w, r)))>

# to take a cost from w
def cut(+a: Nat, +w: Nat, h: Li.Le(a, w)) -> {w == Nat.add(a, Nat.sub(w, a)) : Nat}:
  Equal.sym(Nat, Nat.add(a, Nat.sub(w, a)), w, K.le.sub(a, w, h))

def left.le(+a: Nat, +w: Nat, +t: Nat, +r: Nat, +h: Li.Le(a, w), +c: Li.Le(t, Nat.add(a, r))) -> Li.Le(Nat.add(t, Nat.sub(w, a)), Nat.add(w, r)):
  +v = Nat.sub(w, a)
  %Equal.sym(Nat, w, Nat.add(a, v), cut(a, w, h)) : Li.Le(Nat.add(t, v), Nat.add(_, r))
  Li.lin([t, v, a, r], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}, {==}, (c, {==}))

# a pass of the cost a
def paid(+g: Weights, +a: Nat, +w: Nat, +ws: S.Vals(), +two: Nat, +t: Nat, +r: Nat, +h: Li.Le(a, w), +c: Li.Le(t, Nat.add(a, r)), go: Goes(g, Nat.sub(w, a), ws, two)) -> Left(g, w, ws, two, t, r):
  (Nat.sub(w, a), (go, left.le(a, w, t, r, h, c)))

def After(+g: Weights, +y: Nat, +w: Nat, +ws: S.Vals(), +two: Nat, +t: Nat, +r: Nat) -> Data:
  Sigma<&2, &2, Nat, w2 => K.P2(Later(g, y, w2, ws, two), Li.Le(Nat.add(t, w2), Nat.add(w, r)))>

def after(+g: Weights, +y: Nat, +a: Nat, +w: Nat, +ws: S.Vals(), +two: Nat, +t: Nat, +r: Nat, +h: Li.Le(a, w), +c: Li.Le(t, Nat.add(a, r)), go: Later(g, y, Nat.sub(w, a), ws, two)) -> After(g, y, w, ws, two, t, r):
  (Nat.sub(w, a), (go, left.le(a, w, t, r, h, c)))

def after.may(+g: Weights, +w: Nat, +vs: S.Vals(), +two: Nat, +t: Nat, +r: Nat, h: After(g, 2n, w, vs, two, t, r), m: S.May(vs)) -> Left(g, w, vs, two, t, r):
  match h:
    case Tuple{+v, Tuple{a, b}}:
      (v, (later.may(g, v, vs, two, a, m), b))

def after.walked(+g: Weights, +w: Nat, +vs: S.Vals(), +two: Nat, +t: Nat, +r: Nat, h: After(g, 0n, w, vs, two, t, r), m: S.Walked(vs)) -> Left(g, w, vs, two, t, r):
  match h:
    case Tuple{+v, Tuple{a, b}}:
      (v, (later.walked(g, v, vs, two, a, m), b))

def fst(+a: Nat, +b: Nat, +w: Nat, h: Li.Le(Nat.add(a, b), w)) -> Li.Le(a, w):
  Li.lin([a, b, w], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (h, {==}))

# what is behind a cost
def rest(+a: Nat, +b: Nat, +w: Nat, +h: Li.Le(Nat.add(a, b), w)) -> Li.Le(b, Nat.sub(w, a)):
  +v = Nat.sub(w, a)
  +h1 = {(%cut(a, w, fst(a, b, w, h)) : Li.Le(Nat.add(a, b), _); h) : Li.Le(Nat.add(a, b), Nat.add(a, v))}
  Li.lin([a, b, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}], Li.Ex.v{1n}, Li.Ex.v{2n}, {==}, (h1, {==}))

# The count of the moves
# ----------------------

def done.j(j: Nat, +e: Nat, +w: Nat, +c: Nat, +two: Nat, h: Li.Le(1n+c, S.Two(two)), g: Li.Le(S.Two(two), Nat.add(c, Nat.mul(8n, j))), i: Li.Le(Nat.add(e, Nat.mul(369n, j)), w)) -> Li.Le(Nat.add(369n, e), w):
  match j:
    case 0n:
      Empty.absurd(Li.Le(Nat.add(369n, e), w), Pc.last.no(c, two, h, g))
    case 1n+(+k):
      Li.lin([e, k, w], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{369n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{369n}, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (i, {==}))

def moves.done(+e: Nat, +w: Nat, +vs: S.Vals(), +two: Nat, m: Moves(e, w, vs, two)) -> Li.Le(Nat.add(369n, e), w):
  match m:
    case Inl{h}:
      Li.lin([e, w], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{47601n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{369n}, Li.Ex.v{0n}}, Li.Ex.v{1n}, {==}, (h, {==}))
    case Inr{Tuple{+c, Tuple{_, Tuple{lt, Tuple{+j, Tuple{ge, i}}}}}}:
      done.j(j, e, w, U32.to_nat(c), two, lt, ge, i)

def next.j(j: Nat, +e: Nat, +v: Nat, +c: Nat, +d: Nat, +two: Nat, +ed: {d == Nat.add(8n, c) : Nat}, h: Li.Le(1n+c, S.Two(two)), g: Li.Le(S.Two(two), Nat.add(c, Nat.mul(8n, j))), i: Li.Le(Nat.add(e, Nat.mul(369n, j)), Nat.add(369n, v))) ->
  Sigma<&2, &2, Nat, k => K.P2(Li.Le(S.Two(two), Nat.add(d, Nat.mul(8n, k))), Li.Le(Nat.add(e, Nat.mul(369n, k)), v))>:
  match j:
    case 0n:
      Empty.absurd(Sigma<&2, &2, Nat, k => K.P2(Li.Le(S.Two(two), Nat.add(d, Nat.mul(8n, k))), Li.Le(Nat.add(e, Nat.mul(369n, k)), v))>, Pc.last.no(c, two, h, g))
    case 1n+(+k):
      (k, ((%Equal.sym(Nat, d, Nat.add(8n, c), ed) : Li.Le(S.Two(two), Nat.add(_, Nat.mul(8n, k)));
          Li.lin([c, k, two], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{8n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}], Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{0n}}, Li.Ex.mul{8n, Li.Ex.v{1n}}}, {==}, (g, {==}))),
        Li.lin([e, k, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{369n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.k{369n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{369n, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (i, {==}))))

def moves.next(+e: Nat, +v: Nat, +vs: S.Vals(), +ws: S.Vals(), +two: Nat, +c: U32, +sm: Li.Le(two, 512n), +f: Pc.Fits(Nat.add(8n, S.Two(two))), +hc: S.Held(vs, G.CH(), c), +hn: S.Held(ws, G.CH(), U32.add(c, 8)), +lt: Li.Le(1n+U32.to_nat(U32.add(c, 8)), S.Two(two)), m: Moves(e, Nat.add(369n, v), vs, two)) -> Moves(e, v, ws, two):
  match m:
    case Inl{h}:
      Inr{(U32.add(c, 8), (hn, (lt, (128n, (Li.lin([U32.to_nat(U32.add(c, 8)), two], [Li.Hy{2n, Li.Ex.v{1n}, Li.Ex.k{512n}}], Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{8n, Li.Ex.k{128n}}}, {==}, (sm, {==})),
        Li.lin([e, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{47601n}}, Li.Ex.add{Li.Ex.k{369n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{369n, Li.Ex.k{128n}}}, Li.Ex.v{1n}, {==}, (h, {==})))))))}
    case Inr{Tuple{+c0, Tuple{h0, Tuple{+lt0, Tuple{+j, Tuple{ge, i}}}}}}:
      +e0 = S.held.one(vs, G.CH(), c0, c, h0, hc)
      +lt1 = {(%e0 : Li.Le(1n+U32.to_nat(_), S.Two(two)); lt0) : Li.Le(1n+U32.to_nat(c), S.Two(two))}
      Inr{(U32.add(c, 8), (hn, (lt, next.j(j, e, v, U32.to_nat(c), U32.to_nat(U32.add(c, 8)), two, Pc.add.to(c, two, f, lt1), lt1, (%e0 : Li.Le(S.Two(two), Nat.add(U32.to_nat(_), Nat.mul(8n, j))); ge), i))))}

