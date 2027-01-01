# A turn that pushes no fork makes no frame that is one
# =====================================================
#
# LEMMA fresh: Noted of ./lanes_done_parts.bend and a step without a half are Fresh.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Uw
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ./lanes_done_parts.bend as Dp
import ./lanes_flagged.bend as Fg
import ./lanes_jumps.bend as Ju
import ./lanes_enter_numbers.bend as Mn
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_track.bend as Tr
import ./lanes_walk_more.bend as Wm

def Mu() -> Data:
  Maybe<&2, U32>

def Forks(+x: U32, +y: U32, +z: U32) -> Mu():
  Some{U32.and(Me.Bit(U32.is_eq(x, 49)), U32.and(Me.Bit(U32.is_eq(U32.shrn(y, 7n), 12)), z))}

def bit.at(b: Bool, +z: U32, +e: {Uw.Bit(z) == b : Bool}, h: {N.Turn.is_fork(Some{U32.and(1, U32.and(1, z))}) == False{} : Bool}) -> {U32.and(z, 1) == 0 : U32}:
  match b:
    case False{}:
      Equal.trans(U32, U32.and(z, 1), Bool.to_u32(Uw.Bit(z)), 0, Uw.and.one(z), (%Equal.sym(Bool, Uw.Bit(z), False{}, e) : {Bool.to_u32(_) == 0 : U32}; {==}))
    case True{}:
      +e1 = {Equal.trans(U32, U32.and(1, z), U32.and(z, 1), 1, Mn.comm(1, z), Equal.trans(U32, U32.and(z, 1), Bool.to_u32(Uw.Bit(z)), 1, Uw.and.one(z), (%Equal.sym(Bool, Uw.Bit(z), True{}, e) : {Bool.to_u32(_) == 1 : U32}; {==}))) : {U32.and(1, z) == 1 : U32}}
      K.ft({U32.and(z, 1) == 0 : U32}, (%e1 : {N.Turn.is_fork(Some{U32.and(1, _)}) == False{} : Bool}; h))

def no.bit(+x: U32, +y: U32, +z: U32, +e1: {U32.is_eq(x, 49) == True{} : Bool}, +e2: {Ju.Jump.is_frame(y) == True{} : Bool}, h: {N.Turn.is_fork(Forks(x, y, z)) == False{} : Bool}) -> {U32.and(z, 1) == 0 : U32}:
  bit.at(Uw.Bit(z), z, {==}, (%e1 : {N.Turn.is_fork(Some{U32.and(Me.Bit(_), U32.and(1, z))}) == False{} : Bool}; (%e2 : {N.Turn.is_fork(Some{U32.and(Me.Bit(U32.is_eq(x, 49)), U32.and(Me.Bit(_), z))}) == False{} : Bool}; h)))

# no half, and both halves are there: no fork
def nil(xs: N.Halfs()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def no.fork(b: Bool, +ws: Tr.Vs(), +l: U32, +h: U32, +hl: S.Vars.has(ws, Ma.RL(), l), +hh: S.Vars.has(ws, Ma.RH(), h), e: {N.Half.if(b, ws) == Nil{} : N.Halfs()}) -> {b == False{} : Bool}:
  match b e:
    case False{} _:
      {==}
    case True{} e0:
      +e1 = {(%hl : {N.Half.of(_, Me.At(U32, ws, Ma.RH(), 0)) == Nil{} : N.Halfs()}; e0) : {N.Half.of(Some{l}, Me.At(U32, ws, Ma.RH(), 0)) == Nil{} : N.Halfs()}}
      +e2 = {(%hh : {N.Half.of(Some{l}, _) == Nil{} : N.Halfs()}; e1) : {Con{N.Half{l, h}, Nil{}} == Nil{} : N.Halfs()}}
      Equal.sym(Bool, False{}, True{}, Equal.cong(N.Halfs(), Bool, xs => nil(xs), Con{N.Half{l, h}, Nil{}}, Nil{}, e2))

def code.at(c: Mu(), +e: {U32.is_eq(Maybe.default(&2, U32, c, 0), 49) == True{} : Bool}) -> Hp.Ex(U32, x => Gc.And({c == Some{x} : Mu()}, {U32.is_eq(x, 49) == True{} : Bool})):
  match c e:
    case None{} e0:
      K.ft(Hp.Ex(U32, x => Gc.And({None{} == Some{x} : Mu()}, {U32.is_eq(x, 49) == True{} : Bool})), Equal.sym(Bool, False{}, True{}, e0))
    case Some{+x} e0:
      (x, ({==}, e0))

def evals(+ws: Tr.Vs(), +u: Mm.Buffers, +x: U32, +l: U32, +h: U32, +z: U32, +hx: S.Vars.has(ws, Ma.Code(), x), +hl: S.Vars.has(ws, Ma.RL(), l), +hh: S.Vars.has(ws, Ma.RH(), h), +hz: R.Is(G.Flags(Ma.V(Ma.RL())), ws, u, z)) -> {Me.Exp.eval(N.Turn.forks(), 0, ws, u) == Forks(x, h, z) : Mu()}:
  R.bin(Sh.Bin.and{}, Ma.Eq(Ma.V(Ma.Code()), Ma.K(49)), Ma.And(G.IsFrame(Ma.V(Ma.RH())), G.Flags(Ma.V(Ma.RL()))), ws, u, Me.Bit(U32.is_eq(x, 49)), U32.and(Me.Bit(U32.is_eq(U32.shrn(h, 7n), 12)), z), U32.and(Me.Bit(U32.is_eq(x, 49)), U32.and(Me.Bit(U32.is_eq(U32.shrn(h, 7n), 12)), z)),
    R.bin(Sh.Bin.eq{}, Ma.V(Ma.Code()), Ma.K(49), ws, u, x, 49, Me.Bit(U32.is_eq(x, 49)), hx, {==}, {==}),
    R.bin(Sh.Bin.and{}, G.IsFrame(Ma.V(Ma.RH())), G.Flags(Ma.V(Ma.RL())), ws, u, Me.Bit(U32.is_eq(U32.shrn(h, 7n), 12)), z, U32.and(Me.Bit(U32.is_eq(U32.shrn(h, 7n), 12)), z),
      R.bin(Sh.Bin.eq{}, Ma.Shr(Ma.V(Ma.RH()), 7), Ma.K(12), ws, u, U32.shrn(h, 7n), 12, Me.Bit(U32.is_eq(U32.shrn(h, 7n), 12)), R.bin(Sh.Bin.shr{}, Ma.V(Ma.RH()), Ma.K(7), ws, u, h, 7, U32.shrn(h, 7n), hh, {==}, T.shr7(h)), {==}, {==}), hz, {==}), {==})

# a flag was read, so the low half is there
def low(x: Mu(), +u: Mm.Buffers, +z: U32, h: {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, x, l => Me.Bin.eval(Sh.Bin.shr{}, l, 2)), a => Me.Bin.eval(Sh.Bin.add{}, a, 1)), j => Me.Read(u, 1, j)) == Some{z} : Mu()}) -> Hp.Ex(U32, l => {x == Some{l} : Mu()}):
  match x h:
    case None{} h0:
      K.none.some(U32, Hp.Ex(U32, l => {None{} == Some{l} : Mu()}), z, h0)
    case Some{+l} _:
      (l, {==})

def framed.at(+ws: Tr.Vs(), +u: Mm.Buffers, +x: U32, +h: U32, +z: U32, +hx: S.Vars.has(ws, Ma.Code(), x), +ex: {U32.is_eq(x, 49) == True{} : Bool}, +hh: S.Vars.has(ws, Ma.RH(), h), +e: {Ju.Jump.is_frame(h) == True{} : Bool}, +n: {N.Turn.half(ws, u) == Nil{} : N.Halfs()}, +hz: R.Is(G.Flags(Ma.V(Ma.RL())), ws, u, z), k: Hp.Ex(U32, l => {Me.At(U32, ws, Ma.RL(), 0) == Some{l} : Mu()})) ->
  Hp.Ex(U32, z => Gc.And(R.Is(G.Flags(Ma.V(Ma.RL())), ws, u, z), {U32.and(z, 1) == 0 : U32})):
  (+l, +hl) = k
  (z, (hz, no.bit(x, h, z, ex, e, (%evals(ws, u, x, l, h, z, hx, hl, hh, hz) : {N.Turn.is_fork(_) == False{} : Bool}; no.fork(N.Turn.is_fork(Me.Exp.eval(N.Turn.forks(), 0, ws, u)), ws, l, h, hl, hh, n)))))

def framed(b: Bool, +ws: Tr.Vs(), +u: Mm.Buffers, +x: U32, +h: U32, +hx: S.Vars.has(ws, Ma.Code(), x), +ex: {U32.is_eq(x, 49) == True{} : Bool}, +hh: S.Vars.has(ws, Ma.RH(), h), +e: {Ju.Jump.is_frame(h) == b : Bool}, +n: {N.Turn.half(ws, u) == Nil{} : N.Halfs()}, w: Gt.Only(b, Fg.Worth(G.Flags(Ma.V(Ma.RL())), ws, u))) ->
  Gt.Only(b, Hp.Ex(U32, z => Gc.And(R.Is(G.Flags(Ma.V(Ma.RL())), ws, u, z), {U32.and(z, 1) == 0 : U32}))):
  match b w:
    case False{} _:
      Unit{}
    case True{} Tuple{+z, +hz}:
      framed.at(ws, u, x, h, z, hx, ex, hh, e, n, hz, low(Me.At(U32, ws, Ma.RL(), 0), u, z, hz))

def op.at(+ws: Tr.Vs(), +u: Mm.Buffers, +h: U32, +hh: S.Vars.has(ws, Ma.RH(), h), +n: {N.Turn.half(ws, u) == Nil{} : N.Halfs()}, k: Gt.Only(Ju.Jump.is_frame(h), Fg.Worth(G.Flags(Ma.V(Ma.RL())), ws, u)), c: Hp.Ex(U32, x => Gc.And({Me.At(U32, ws, Ma.Code(), 0) == Some{x} : Mu()}, {U32.is_eq(x, 49) == True{} : Bool}))) -> Fg.Zeroed(Ma.RL(), Ma.RH(), ws, u):
  (+x, (+hx, +ex)) = c
  (h, (hh, framed(Ju.Jump.is_frame(h), ws, u, x, h, hx, ex, hh, {==}, n, k)))

def op(b: Bool, +ws: Tr.Vs(), +u: Mm.Buffers, +e: {U32.is_eq(T.D(ws, Ma.Code()), 49) == b : Bool}, +n: {N.Turn.half(ws, u) == Nil{} : N.Halfs()}, w: Gt.Only(b, Fg.Framed(Ma.RL(), Ma.RH(), ws, u))) -> Gt.Only(b, Fg.Zeroed(Ma.RL(), Ma.RH(), ws, u)):
  match b w:
    case False{} _:
      Unit{}
    case True{} Tuple{+h, Tuple{+hh, k}}:
      op.at(ws, u, h, hh, n, k, code.at(Me.At(U32, ws, Ma.Code(), 0), e))

def halfs(+ws: Tr.Vs(), +u: Mm.Buffers, +us: Tr.Vs(), +v: Mm.Buffers, +xs: Tr.Vs(), +w: Mm.Buffers, +run: {R.Run(Ma.Turn(), 0, 0, us, v) == Some{Me.St{xs, w}} : R.End()}, h: Ts.Same(Tr.More(), R.Run(Ma.Turn(), 0, 0, us, v), Me.St{ws, u})) -> {N.Turn.half(ws, u) == N.Turn.half(xs, w) : N.Halfs()}:
  match h:
    case Tuple{+ys, Tuple{+r, Tuple{+q, _}}}:
      +e = {K.some.inj(Me.St, Me.St{ys, u}, Me.St{xs, w}, Equal.trans(R.End(), Some{Me.St{ys, u}}, R.Run(Ma.Turn(), 0, 0, us, v), Some{Me.St{xs, w}}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, us, v), Some{Me.St{ys, u}}, r), run)) : {Me.St{ys, u} == Me.St{xs, w} : Me.St}}
      +ey = {Equal.cong(Me.St, Tr.Vs(), s => Tr.St.vars(s), Me.St{ys, u}, Me.St{xs, w}, e) : {ys == xs : Tr.Vs()}}
      +eu = {Equal.cong(Me.St, Mm.Buffers, s => Tr.St.bufs(s), Me.St{ys, u}, Me.St{xs, w}, e) : {u == w : Mm.Buffers}}
      %eu : {N.Turn.half(ws, u) == N.Turn.half(xs, _) : N.Halfs()}
      Tr.half.same(ws, xs, u, (%ey : {Ts.Only(ws, Tr.More()) == Ts.Only(_, Tr.More()) : Tr.Vs()}; q))

# LEMMA
def fresh(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +n: {gs == Nil{} : N.Halfs()}, h: Dp.Noted(two, d, v), k: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs)) -> Dp.Fresh(two, d, v):
  match h k:
    case Tuple{+vs, Tuple{+ws, Tuple{+w, Tuple{Tuple{+f1, Tuple{+c1, +t1}}, Tuple{Tuple{+m1, +r1}, +made}}}}} Tuple{+us, Tuple{+xs, Tuple{Tuple{+f2, Tuple{+c2, +t2}}, Tuple{Tuple{_, +r2}, Tuple{_, +g2}}}}}:
      +e = {halfs(ws, w, us, v, xs, u, r2, Tr.turn.all(vs, us, v, Me.St{ws, w}, Wm.agree(vs, us, d, Gr.U(two), f1, f2, c1, c2, t1, t2), f1, f2, r1)) : {N.Turn.half(ws, w) == N.Turn.half(xs, u) : N.Halfs()}}
      (vs, (ws, (w, ((f1, (c1, t1)), ((m1, r1), op(U32.is_eq(T.D(ws, Ma.Code()), 49), ws, w, {==}, Equal.trans(N.Halfs(), N.Turn.half(ws, w), N.Turn.half(xs, u), Nil{}, e, Equal.trans(N.Halfs(), N.Turn.half(xs, u), gs, Nil{}, Equal.sym(N.Halfs(), gs, N.Turn.half(xs, u), g2), n)), made))))))
