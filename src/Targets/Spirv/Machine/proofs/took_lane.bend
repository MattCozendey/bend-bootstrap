import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as Us
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../impl.bend as Ma
import ../group.bend as G
import ./floats/numbers.bend as Fn
import ./operand.bend as O
import ./words.bend as W
import ./touched.bend as To
import ./lets.bend as L
import ./passes_code.bend as P
import ./passes_step.bend as S
import ./passes_count.bend as Pc
import ./passes_modes.bend as Mo
import ./passes_walk.bend as Wk
import ./passes.bend as Pa
import ../../Shader/proofs/loop.bend as Lo

import ./passes_ends.bend as Pe
import ./took_need.bend as Nd
import ./took_walk.bend as Tw
import ./floats/common.bend as Cm

import ./took.bend as Tk
import ./took_cost.bend as Tc
import ./took_pass.bend as Ps
import ./took_moves.bend as Mv
import ./took_turn.bend as Tu

import ./took_loop.bend as Tl
import ./passes_start.bend as St
import ./together.bend as T
import ./group_ok.bend as Go

# How many steps a lane takes in a dispatch
# =========================================
#
# The first code, the loop and the last code. t: the turns of the dispatch.

# what the loop weighs at most: the lane begins at the first pass on the board
def Whole(+g: Nd.Weights, +t: Nat) -> Nat:
  Nat.add(Nat.mul(8n, Nd.Wb(g)), Nd.Top(g, 2n+t))

# the first and the last code, the last test of the loop, and two jumps
def Around() -> Nat:
  1884n

def Steps(+g: Nd.Weights, +t: Nat) -> Nat:
  Nat.add(Around(), Whole(g, t))

def at.turn(+g: Nd.Weights, +t: Nat) -> Li.Le(Nd.Round(g, 2n+t), Whole(g, t)):
  Li.lin([Nd.Wb(g), Nd.Wd(g), Nd.Wr(g), Nd.Round(g, 2n+t)], Nil{}, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{23985n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, {==}, {==})

def at.look(+g: Nd.Weights, +t: Nat, +s: Nat, +lo: Li.Le(1n, s)) -> Li.Le(Nat.add(Nat.mul(9n, Nd.Wb(g)), Nd.Top(g, 2n+t)), Nat.add(Whole(g, t), Nat.mul(s, Nd.Wb(g)))):
  Li.lin([Nd.Wb(g), Nd.Top(g, 2n+t), Nat.mul(s, Nd.Wb(g))], [Li.Hy{1n, Li.Ex.mul{1n, Li.Ex.v{0n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.mul{9n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, (Cm.mul.mono.l(1n, s, Nd.Wb(g), lo), {==}))

def phase(+g: Nd.Weights, +ws: S.Vals(), +turns: U32, +two: Nat, h: St.Stage(ws)) -> Nd.Phase(g, Whole(g, U32.to_nat(turns)), ws, two, Nat.add(2n, U32.to_nat(turns))):
  match h:
    case Tuple{+x, Tuple{+hx, Inl{+e}}}:
      Inr{Inr{Inl{(S.held.eq(ws, G.Stage(), x, 0, e, hx), at.turn(g, U32.to_nat(turns)))}}}
    case Tuple{+x, Tuple{+hx, Inr{Inl{+e}}}}:
      Inl{(1n, (S.held.eq(ws, G.Stage(), x, 1, e, hx), (({==}, {==}), at.look(g, U32.to_nat(turns), 1n, {==}))))}
    case Tuple{+x, Tuple{+hx, Inr{Inr{+e}}}}:
      Inl{(9n, (S.held.eq(ws, G.Stage(), x, 9, e, hx), (({==}, {==}), at.look(g, U32.to_nat(turns), 9n, {==}))))}

def goes(+g: Nd.Weights, +ws: S.Vals(), +turns: U32, +two: Nat, +st: St.Stage(ws), lt: S.May(ws), b: St.Begun(ws, turns, two)) -> Nd.Goes(g, Whole(g, U32.to_nat(turns)), ws, two):
  match b:
    case Inl{h}:
      Inl{h}
    case Inr{Tuple{ht, hl}}:
      Inr{(ht, (turns, (hl, Inl{(lt, phase(g, ws, turns, two, st))})))}

# where the loop begins
def begins(+g: Nd.Weights, +n: U32, +w: U32, +size: U32, +turns: U32, +two: Nat, +bs: Mm.Buffers, +vs: S.Vals(), +ds: Mm.Buffers, +r2: {Me.Read(bs, 0, 2) == Some{turns} : Maybe<&2, U32>}, +r3: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +h: P.Ran(Pa.Start(), n, 0, 0, St.Vars(w, size), bs, Me.St{vs, ds})) -> Nd.Goes(g, Whole(g, U32.to_nat(turns)), vs, two):
  goes(g, vs, turns, two, St.stage.of(vs, Me.At(U32, vs, G.Stage(), 0), {==}, P.stays(Pa.Start(), n, 0, 0, G.Stage(), [0, 1, 9], St.Vars(w, size), bs, Me.St{vs, ds}, h, St.start.stays(), {==})),
    P.stays(Pa.Start(), n, 0, 0, G.Late.var(), [0, 1, 2], St.Vars(w, size), bs, Me.St{vs, ds}, h, St.start.late(), {==}),
    St.begun.of(w, size, bs, turns, two, n, Me.St{vs, ds}, (r2, r3), St.dry(6n, Pa.Start(), n, St.First.vars(), St.Vars(w, size), St.Vars(w, size), bs, Me.St{vs, ds}, h, St.whole.walk(), St.whole.sets(), To.kept.all(St.First.vars(), St.Vars(w, size)))))

def start.is() -> {Pa.Start() == Go.A() : Sh.Code}:
  {==}

def turns.is() -> {Pa.Pass() == Go.Turns() : Sh.Code}:
  {==}

def first.bd() -> Li.Le(Tc.Bd(Pa.Start()), 518n):
  {==}

def last.bd() -> Li.Le(Tc.Bd(Go.Z()), 1361n):
  {==}

def sum(+a: Nat, +l: Nat, +z: Nat, +w: Nat, +ba: Nat, +bz: Nat, +h1: Li.Le(a, Nat.add(ba, 1n+l)), +h2: Li.Le(l, 3n+Nat.add(w, z)), +h3: Li.Le(z, Nat.add(bz, 1n)), +h4: Li.Le(ba, 518n), +h5: Li.Le(bz, 1361n)) -> Li.Le(a, Nat.add(1884n, w)):
  Li.lin([a, l, z, w, ba, bz], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.k{1n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{518n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{1361n}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1884n}, Li.Ex.v{3n}}, {==}, (h1, (h2, (h3, (h4, (h5, {==}))))))

def Rest(+k: Nat, +n: U32, +us: S.Vals(), +cs: Mm.Buffers) -> Nat:
  Tk.On.state(Lo.Loop.run(k, Pa.Test(), Pa.Pass(), n, us, cs), +ws => +ds => Ps.T(Go.Z(), n, ws, ds, 1n))

# LAW: the steps of a lane on the way that it goes
def shader(+g: Nd.Weights, +en: Nd.Enough(g), +n: U32, +w: U32, +size: U32, +turns: U32, +two: Nat, +k: Nat, +bs: Mm.Buffers, +y: Me.St, +sm: Li.Le(two, 256n), +f: Pc.Fits(Nat.add(8n, S.Two(two))), +r2: {Me.Read(bs, 0, 2) == Some{turns} : Maybe<&2, U32>}, +r3: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>},
  h: {Me.St.then(Me.St.then(Me.Code.run(Pa.Start(), n, 0, 0, St.Vars(w, size), bs), ws => ds => Lo.Loop.run(k, Pa.Test(), Pa.Pass(), n, ws, ds)), ws => ds => Me.Code.run(Go.Z(), n, 0, 0, ws, ds)) == Some{y} : Maybe<&2, Me.St>}) ->
    Li.Le(Tk.Shader.took(Pa.Start(), Pa.Test(), Pa.Pass(), Go.Z(), k, n, St.Vars(w, size), bs), Steps(g, U32.to_nat(turns))):
  +vs = St.Vars(w, size)
  C.ran(Li.Le(Tk.Shader.took(Pa.Start(), Pa.Test(), Pa.Pass(), Go.Z(), k, n, vs, bs), Steps(g, U32.to_nat(turns))), Me.St.then(Me.Code.run(Pa.Start(), n, 0, 0, vs, bs), ws => ds => Lo.Loop.run(k, Pa.Test(), Pa.Pass(), n, ws, ds)), ws => ds => Me.Code.run(Go.Z(), n, 0, 0, ws, ds), y, h,
    +ws => +ds => +p => _ => C.ran(Li.Le(Tk.Shader.took(Pa.Start(), Pa.Test(), Pa.Pass(), Go.Z(), k, n, vs, bs), Steps(g, U32.to_nat(turns))), Me.Code.run(Pa.Start(), n, 0, 0, vs, bs), us => cs => Lo.Loop.run(k, Pa.Test(), Pa.Pass(), n, us, cs), Me.St{ws, ds}, p,
      +us => +cs => +a => +b => (%Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Pa.Start(), n, 0, 0, vs, bs), Some{Me.St{us, cs}}, a) : Li.Le(Ps.T(Pa.Start(), n, vs, bs, 1n+Tk.On.state(_, +us => +cs => Tk.Loop.took(k, Pa.Test(), Pa.Pass(), n, us, cs, Rest(k, n, us, cs)))), Steps(g, U32.to_nat(turns)));
        %Equal.sym(Maybe<&2, Me.St>, Lo.Loop.run(k, Pa.Test(), Pa.Pass(), n, us, cs), Some{Me.St{ws, ds}}, b) : Li.Le(Ps.T(Pa.Start(), n, vs, bs, 1n+Tk.Loop.took(k, Pa.Test(), Pa.Pass(), n, us, cs, Tk.On.state(_, +ws => +ds => Ps.T(Go.Z(), n, ws, ds, 1n)))), Steps(g, U32.to_nat(turns)));
        +z = Ps.T(Go.Z(), n, ws, ds, 1n)
        +l = Tk.Loop.took(k, Pa.Test(), Pa.Pass(), n, us, cs, z)
        sum(Ps.T(Pa.Start(), n, vs, bs, 1n+l), l, z, Whole(g, U32.to_nat(turns)), Tc.Bd(Pa.Start()), Tc.Bd(Go.Z()), Tc.bd(Pa.Start(), n, vs, bs, 1n+l),
          Tl.loop(k, g, en, n, us, cs, Me.St{ws, ds}, Whole(g, U32.to_nat(turns)), two, z, sm, f, b, begins(g, n, w, size, turns, two, bs, us, cs, r2, r3, a)), Tc.bd(Go.Z(), n, ws, ds, 1n), first.bd(), last.bd()))))
