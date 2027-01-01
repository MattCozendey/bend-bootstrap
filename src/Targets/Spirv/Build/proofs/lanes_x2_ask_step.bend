# A turn of the first lane alone, with other words of the host
# ============================================================
#
# One turn of Goes.go of ./lanes_solo_call.bend, moved by LEMMA turn of ./lanes_x2_ask_on.bend to buffers where the words 1 and 46 to 49 have other values. LEMMA read: each other word of control reads the same. LEMMA step: the turn with all that
# the walk says of it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/blind.bend as Bl
import ../../Machine/proofs/blind_exact.bend as Bx
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_first_turn.bend as Ft
import ./lanes_rides.bend as Ri
import ./lanes_done_touches.bend as Dt
import ../../Machine/proofs/turn_same.bend as Ts
import ./lanes_walk_more.bend as Wm
import ./lanes_solo_call.bend as So
import ./lanes_x2_ask_on.bend as Xo

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def V(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +v: Mm.Buffers) -> Mm.Buffers:
  Bx.On(Xo.Marks(a, b, c, d, e), v)

# The words that stay
# -------------------

def apart.if(z: Bool, +j: U32, +i: U32, +e: {U32.is_eq(j, i) == z : Bool}, +l: Yes(U32.is_lt(i, 50)), +h: {U32.is_lt(j, 50) == False{} : Bool}) -> Yes(Bool.not(z)):
  match z:
    case False{}:
      {==}
    case True{}:
      Sc.no(U32.is_lt(i, 50), Yes(False{}), l, (%Q.eq.of(j, i, e) : {U32.is_lt(_, 50) == False{} : Bool}; h))

def apart(+j: U32, +i: U32, +l: Yes(U32.is_lt(i, 50)), +h: {U32.is_lt(j, 50) == False{} : Bool}) -> Yes(Bool.not(U32.is_eq(j, i))):
  apart.if(U32.is_eq(j, i), j, i, {==}, l, h)

def other.high(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +j: U32, +h: {U32.is_lt(j, 50) == False{} : Bool}) -> Bl.Other(Xo.Marks(a, b, c, d, e), 0, j):
  (apart(j, 1, {==}, h), (apart(j, 46, {==}, h), (apart(j, 47, {==}, h), (apart(j, 48, {==}, h), (apart(j, 49, {==}, h), Unit{})))))

# LEMMA
def read(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +v: Mm.Buffers, +n: Nat, +f: S.Yes(Nm.fits(Nu.n32(), n)), +h: Gc.Le(50n, n)) -> {Me.Read(V(a, b, c, d, e, v), 0, Gr.U(n)) == Me.Read(v, 0, Gr.U(n)) : Mu()}:
  Bx.on.read(Xo.Marks(a, b, c, d, e), v, 0, Gr.U(n), other.high(a, b, c, d, e, Gr.U(n), Ft.no.lt(n, 50n, f, {==}, h)))

def both(n: Nat, +a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +v: Mm.Buffers, +m: Nat, +i: Nat, +f: S.Yes(Nm.fits(Nu.n32(), m)), +hi: Gc.Le(50n, i), +le: Gc.Le(Nat.add(i, n), m)) -> S.Words.both(n, v, 0, i, V(a, b, c, d, e, v), 0, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +l2 = {Ft.less(i, p, m, le) : Gc.Le(Nat.add(i, p), m)}
      (Equal.sym(Mu(), Me.Read(V(a, b, c, d, e, v), 0, Gr.U(Nat.add(i, p))), Me.Read(v, 0, Gr.U(Nat.add(i, p))), read(a, b, c, d, e, v, Nat.add(i, p), Nm.fits.le(Nu.n32(), Nat.add(i, p), m, l2, f), K.le.trans(50n, i, Nat.add(i, p), hi, K.le.add(i, p)))),
        both(p, a, b, c, d, e, v, m, i, f, hi, l2))

def links(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +v: Mm.Buffers, +two: Nat, +f: A.Fits(two)) -> S.Words.both(128n, v, 0, Sl.Slice.links(two), V(a, b, c, d, e, v), 0, Sl.Slice.links(two)):
  both(128n, a, b, c, d, e, v, Sl.Slice.size(two), Sl.Slice.links(two), A.size.fits(two, f), {==}, (%K.add.comm(128n, Sl.Slice.links(two)) : Gc.Le(_, Sl.Slice.size(two)); K.le.refl(Sl.Slice.size(two))))

def scans(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +v: Mm.Buffers, +two: Nat, +f: A.Fits(two), h: N.Scan.none(v, two)) -> N.Scan.none(V(a, b, c, d, e, v), two):
  So.scan(two, v, V(a, b, c, d, e, v), links(a, b, c, d, e, v, two, f), h)

# the code, the memory and the arrays
def side(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +v: Mm.Buffers, +j: U32) -> {Me.Read(V(a, b, c, d, e, v), 3, j) == Me.Read(v, 3, j) : Mu()}:
  Bx.on.read(Xo.Marks(a, b, c, d, e), v, 3, j, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))

def status(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +v: Mm.Buffers) -> {Me.Read(V(a, b, c, d, e, v), 0, 0) == Me.Read(v, 0, 0) : Mu()}:
  Bx.on.read(Xo.Marks(a, b, c, d, e), v, 0, 0, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))

def says(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +v: Mm.Buffers, +x: U32, h: S.Control.is(v, 0, x)) -> S.Control.is(V(a, b, c, d, e, v), 0, x):
  Equal.trans(Mu(), Me.Read(V(a, b, c, d, e, v), 0, 0), Me.Read(v, 0, 0), Some{x}, status(a, b, c, d, e, v), h)

# What the walk says of a turn
# ----------------------------

def unmarked(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +vs: Gt.Vars(), +v: Mm.Buffers, h: N.Unmarked(vs, v)) -> N.Unmarked(vs, V(a, b, c, d, e, v)):
  (+pc, (+k, (h1, (h2, h3)))) = h
  (pc, (k, (h1, (Equal.trans(Mu(), Me.Read(V(a, b, c, d, e, v), 3, pc), Me.Read(v, 3, pc), Some{k}, side(a, b, c, d, e, v, pc), h2), h3))))

def may(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +vs: Gt.Vars(), +v: Mm.Buffers, +two: Nat, +f: A.Fits(two), h: N.Turn.may(two, vs, v)) -> N.Turn.may(two, vs, V(a, b, c, d, e, v)):
  match h:
    case Inl{x}:
      Inl{unmarked(a, b, c, d, e, vs, v, x)}
    case Inr{x}:
      Inr{scans(a, b, c, d, e, v, two, f, x)}

def exits(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, z: S.Cpu, +u: Mm.Buffers, h: N.Exits(z, u)) -> N.Exits(z, V(a, b, c, d, e, u)):
  match z h:
    case S.Cpu{+pc, _, _, _, _} Tuple{s, Inl{x}}:
      (s, Inl{says(a, b, c, d, e, u, 5, x)})
    case S.Cpu{+pc, _, _, _, _} Tuple{s, Inr{Tuple{+k, Tuple{r, o}}}}:
      (s, Inr{(k, (Equal.trans(Mu(), Me.Read(V(a, b, c, d, e, u), 3, pc), Me.Read(u, 3, pc), Some{k}, side(a, b, c, d, e, u, pc), r), o))})

def within(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +z: S.Cpu, +u: Mm.Buffers, h: N.Within.call(z, u)) -> N.Within.call(z, V(a, b, c, d, e, u)):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{x}:
      Inr{exits(a, b, c, d, e, z, u, x)}

def inside(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +g: N.Prog, +ws: Gt.Vars(), +u: Mm.Buffers, h: N.Inside(0n, g, ws, u)) -> N.Inside(0n, g, ws, V(a, b, c, d, e, u)):
  (p, (+z, (cp, (en, wi)))) = h
  (p, (z, (cp, (en, within(a, b, c, d, e, z, u, wi)))))

# an expression that reads no word of control
def Off(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      True{}
    case Sh.Exp.var{_}:
      True{}
    case Sh.Exp.at{b, i}:
      Bool.not(U32.is_eq(b, 0)) && Off(i)
    case Sh.Exp.op{_, x, y}:
      Off(x) && Off(y)
    case Sh.Exp.ones{x}:
      Off(x)
    case Sh.Exp.pick{c, x, y}:
      Off(c) && (Off(x) && Off(y))
    case Sh.Exp.lane{}:
      True{}

def or.yes(x: Bool, +y: Bool, h: Yes(x)) -> Yes(x || y):
  match x h:
    case True{} _:
      {==}
    case False{} h:
      K.ft(Yes(y), Equal.sym(Bool, False{}, True{}, h))

def off.at(+b0: U32, +j: U32, +i: U32, h: Yes(Bool.not(U32.is_eq(b0, 0)))) -> Yes(W.Apart(0, i, b0, j)):
  or.yes(Bool.not(U32.is_eq(b0, 0)), Bool.not(U32.is_eq(j, i)), h)

def other.off(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +b0: U32, +j: U32, +h: Yes(Bool.not(U32.is_eq(b0, 0)))) -> Bl.Other(Xo.Marks(a, b, c, d, e), b0, j):
  (off.at(b0, j, 1, h), (off.at(b0, j, 46, h), (off.at(b0, j, 47, h), (off.at(b0, j, 48, h), (off.at(b0, j, 49, h), Unit{})))))

def bind.same(x: Mu(), -f: U32 -> Mu(), -g: U32 -> Mu(), h: @+z: U32 -> {f(z) == g(z) : Mu()}) -> {Maybe.bind(&2, U32, U32, x, f) == Maybe.bind(&2, U32, U32, x, g) : Mu()}:
  match x:
    case None{}:
      {==}
    case Some{+z}:
      h(z)

def Pick3(x: Mu(), y: Mu(), z: Mu()) -> Mu():
  Maybe.bind(&2, U32, U32, x, +a => Maybe.bind(&2, U32, U32, y, +b => Maybe.bind(&2, U32, U32, z, d => Some{Me.Pick(a, b, d)})))

def next.same(x: Mu(), +y: Mu(), -f: U32 -> Mu(), -g: U32 -> Mu(), e: {x == y : Mu()}, h: @+z: U32 -> {f(z) == g(z) : Mu()}) -> {Maybe.bind(&2, U32, U32, x, f) == Maybe.bind(&2, U32, U32, y, g) : Mu()}:
  %e : {Maybe.bind(&2, U32, U32, x, f) == Maybe.bind(&2, U32, U32, _, g) : Mu()}
  bind.same(x, f, g, h)

def exp(x: Sh.Exp, +a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +ws: Gt.Vars(), +u: Mm.Buffers, +o: Yes(Off(x))) -> {Me.Exp.eval(x, 0, ws, V(a, b, c, d, e, u)) == Me.Exp.eval(x, 0, ws, u) : Mu()}:
  match x:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.at{+b0, +i}:
      next.same(Me.Exp.eval(i, 0, ws, V(a, b, c, d, e, u)), Me.Exp.eval(i, 0, ws, u), j => Me.Read(V(a, b, c, d, e, u), b0, j), j => Me.Read(u, b0, j), exp(i, a, b, c, d, e, ws, u, K.and.r(Bool.not(U32.is_eq(b0, 0)), Off(i), o)),
        +j => Bx.on.read(Xo.Marks(a, b, c, d, e), u, b0, j, other.off(a, b, c, d, e, b0, j, K.and.l(Bool.not(U32.is_eq(b0, 0)), Off(i), o))))
    case Sh.Exp.op{+q, +x1, +y1}:
      next.same(Me.Exp.eval(x1, 0, ws, V(a, b, c, d, e, u)), Me.Exp.eval(x1, 0, ws, u), +m => Maybe.bind(&2, U32, U32, Me.Exp.eval(y1, 0, ws, V(a, b, c, d, e, u)), n => Me.Bin.eval(q, m, n)), +m => Maybe.bind(&2, U32, U32, Me.Exp.eval(y1, 0, ws, u), n => Me.Bin.eval(q, m, n)),
        exp(x1, a, b, c, d, e, ws, u, K.and.l(Off(x1), Off(y1), o)),
        +m => Equal.cong(Mu(), Mu(), z => Maybe.bind(&2, U32, U32, z, n => Me.Bin.eval(q, m, n)), Me.Exp.eval(y1, 0, ws, V(a, b, c, d, e, u)), Me.Exp.eval(y1, 0, ws, u), exp(y1, a, b, c, d, e, ws, u, K.and.r(Off(x1), Off(y1), o))))
    case Sh.Exp.ones{+x1}:
      Equal.cong(Mu(), Mu(), z => Maybe.bind(&2, U32, U32, z, n => Some{Me.Ones(n)}), Me.Exp.eval(x1, 0, ws, V(a, b, c, d, e, u)), Me.Exp.eval(x1, 0, ws, u), exp(x1, a, b, c, d, e, ws, u, o))
    case Sh.Exp.pick{+c1, +x1, +y1}:
      +o2 = {K.and.r(Off(c1), Off(x1) && Off(y1), o) : Yes(Off(x1) && Off(y1))}
      %Equal.sym(Mu(), Me.Exp.eval(c1, 0, ws, V(a, b, c, d, e, u)), Me.Exp.eval(c1, 0, ws, u), exp(c1, a, b, c, d, e, ws, u, K.and.l(Off(c1), Off(x1) && Off(y1), o))) : {Pick3(_, Me.Exp.eval(x1, 0, ws, V(a, b, c, d, e, u)), Me.Exp.eval(y1, 0, ws, V(a, b, c, d, e, u))) == Me.Exp.eval(Sh.Exp.pick{c1, x1, y1}, 0, ws, u) : Mu()}
      %Equal.sym(Mu(), Me.Exp.eval(x1, 0, ws, V(a, b, c, d, e, u)), Me.Exp.eval(x1, 0, ws, u), exp(x1, a, b, c, d, e, ws, u, K.and.l(Off(x1), Off(y1), o2))) : {Pick3(Me.Exp.eval(c1, 0, ws, u), _, Me.Exp.eval(y1, 0, ws, V(a, b, c, d, e, u))) == Me.Exp.eval(Sh.Exp.pick{c1, x1, y1}, 0, ws, u) : Mu()}
      %Equal.sym(Mu(), Me.Exp.eval(y1, 0, ws, V(a, b, c, d, e, u)), Me.Exp.eval(y1, 0, ws, u), exp(y1, a, b, c, d, e, ws, u, K.and.r(Off(x1), Off(y1), o2))) : {Pick3(Me.Exp.eval(c1, 0, ws, u), Me.Exp.eval(x1, 0, ws, u), _) == Me.Exp.eval(Sh.Exp.pick{c1, x1, y1}, 0, ws, u) : Mu()}
      {==}
    case Sh.Exp.lane{}:
      {==}

# the forks that the turn pushed
def half(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +ws: Gt.Vars(), +u: Mm.Buffers) -> {N.Turn.half(ws, V(a, b, c, d, e, u)) == N.Turn.half(ws, u) : N.Halfs()}:
  Equal.cong(Mu(), N.Halfs(), z => N.Half.if(N.Turn.is_fork(z), ws), Me.Exp.eval(N.Turn.forks(), 0, ws, V(a, b, c, d, e, u)), Me.Exp.eval(N.Turn.forks(), 0, ws, u), exp(N.Turn.forks(), a, b, c, d, e, ws, u, {==}))

# One turn
# --------

def Done(+g: N.Prog, +vs: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers) -> Data:
  Gc.And(So.Unseen(N.Prog.two(g), vs, v), Gc.And(N.Turned(N.Prog.two(g), vs, v, ws, u), N.Inside(0n, g, ws, u)))

def step.of(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +g: N.Prog, +vs: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers, +ys: Gt.Vars(), +z: S.Cpu, +i: U32, +cp: S.Vars.cpu(vs, z), +rn: B.Runs(ys, N.Prog.two(g), z, i), +z0: S.Control.is(v, 0, 0), +ma: N.Turn.may(N.Prog.two(g), vs, v), +f: A.Fits(N.Prog.two(g)), +ins: N.Inside(0n, g, ws, u),
  h: Gc.And(Xo.Turn(vs, V(a, b, c, d, e, v), ws, V(a, b, c, d, e, u)), Ri.Blind(ys, V(a, b, c, d, e, v)))) -> Done(g, vs, V(a, b, c, d, e, v), ws, V(a, b, c, d, e, u)):
  (r, bl) = h
  ((ys, (z, (i, (cp, (rn, bl))))), (((says(a, b, c, d, e, v, 0, z0), may(a, b, c, d, e, vs, v, N.Prog.two(g), f, ma)), r), inside(a, b, c, d, e, g, ws, u, ins)))

def like(+vs: Gt.Vars(), +ys: Gt.Vars(), +two: Nat, +z: S.Cpu, +i: U32, +fv: Gt.Full(vs), +tv: Wm.Two.is(vs, Gr.U(two)), +cp: S.Vars.cpu(vs, z), rn: B.Runs(ys, two, z, i)) -> Gc.And(Dt.Like(vs, ys, Ts.Kept()), Gt.Full(ys)):
  (+fb, (+cy, (+ty, _))) = rn
  (Wm.agree(vs, ys, z, Gr.U(two), fv, So.full(ys, fb), cp, cy, tv, ty), So.full(ys, fb))

def step.at(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +vs: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers, +ys: Gt.Vars(), +fv: Gt.Full(vs), +r: Xo.Turn(vs, v, ws, u), +bl: Ri.Blind(ys, v), h: Gc.And(Dt.Like(vs, ys, Ts.Kept()), Gt.Full(ys))) ->
  Gc.And(Xo.Turn(vs, V(a, b, c, d, e, v), ws, V(a, b, c, d, e, u)), Ri.Blind(ys, V(a, b, c, d, e, v))):
  (+q, +fy) = h
  Xo.turn(a, b, c, d, e, vs, ys, v, ws, u, q, fv, fy, r, bl)

# LEMMA
def step(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +g: N.Prog, +vs: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers, +f: A.Fits(N.Prog.two(g)), +fv: Gt.Full(vs), +tv: Wm.Two.is(vs, Gr.U(N.Prog.two(g))), h: Done(g, vs, v, ws, u)) -> Done(g, vs, V(a, b, c, d, e, v), ws, V(a, b, c, d, e, u)):
  ((+ys, (+z, (+i, (+cp, (+rn, +bl))))), (((+z0, +ma), +r), +ins)) = h
  step.of(a, b, c, d, e, g, vs, v, ws, u, ys, z, i, cp, rn, z0, ma, f, ins, step.at(a, b, c, d, e, vs, v, ws, u, ys, fv, r, bl, like(vs, ys, N.Prog.two(g), z, i, fv, tv, cp, rn)))
