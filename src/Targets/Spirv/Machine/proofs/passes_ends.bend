# How many passes of its loop a lane needs: the loop ends
# =======================================================
#
# From Need of ./passes_step.bend on: a pass that has a meaning takes one from the count (pass), so the loop ends (ends).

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
import ./passes.bend as Pa
import ../../Shader/proofs/loop.bend as Lo

# A turn
# ------

def dec.n(k: Nat, +l: U32, +f: Pc.Fits(k), +e: {U32.from_nat(k) == l : U32}, h: {U32.is_ne(l, 0) == True{} : Bool}) -> {k == 1n+U32.to_nat(U32.sub(l, 1)) : Nat}:
  match k:
    case 0n:
      Tp.clash({0n == 1n+U32.to_nat(U32.sub(l, 1)) : Nat}, Equal.sym(Bool, False{}, True{}, (%Equal.sym(U32, 0, l, e) : {U32.is_ne(_, 0) == True{} : Bool}; h)))
    case 1n+(+p):
      %e : {1n+p == 1n+U32.to_nat(U32.sub(_, 1)) : Nat}
      %Equal.sym(U32, U32.sub(U32.from_nat(1n+p), 1), U32.from_nat(p), Us.succ.pred(p)) : {1n+p == 1n+U32.to_nat(_) : Nat}
      %Equal.sym(Nat, U32.to_nat(U32.from_nat(p)), p, Us.to.from(p, N.fits.pred(Nu.n32(), p, f))) : {1n+p == 1n+_ : Nat}
      {==}

def dec(+l: U32, h: {U32.is_ne(l, 0) == True{} : Bool}) -> {U32.to_nat(l) == 1n+U32.to_nat(U32.sub(l, 1)) : Nat}:
  dec.n(U32.to_nat(l), l, Na.to.fits(l), Na.from.to(l), h)

# the turn was the last one, or there is one less
def Counted(+l: U32, +ws: S.Vals()) -> Data:
  Either<&2, &2, S.Held(ws, Ma.Run(), 0), Sigma<&2, &2, U32, k => K.P2(S.Held(ws, Ma.Left(), k), {U32.to_nat(l) == 1n+U32.to_nat(k) : Nat})>>

def Less() -> Sh.Exp:
  Ma.Sub(G.V(Ma.Left()), G.K(1))

def less.val(+us: S.Vals(), +cs: Mm.Buffers, +n: U32, +l: U32, +x: U32, h: S.Held(us, Ma.Left(), l), p: {Me.Exp.eval(Less(), n, us, cs) == Some{x} : Maybe<&2, U32>}) -> {U32.sub(l, 1) == x : U32}:
  Tp.some.inj(U32, U32.sub(l, 1), x, (%S.test(Sh.Bin.sub{}, Ma.Left(), 1, n, us, cs, l, U32.sub(l, 1), h, {==}) : {_ == Some{x} : Maybe<&2, U32>}; p))

def counted.if(b: Bool, +l: U32, +us: S.Vals(), +cs: Mm.Buffers, +n: U32, +z: Me.St, +hl: S.Held(us, Ma.Left(), l), +e: {U32.is_ne(l, 0) == b : Bool},
  h: P.Ran(S.Arm(b, Sh.Code.set{Ma.Left(), Less(), Sh.Code.end{}}, Sh.Code.set{Ma.Run(), G.K(0), Sh.Code.end{}}), n, 0, 0, us, cs, z)) -> Counted(l, C.St.vs(z)):
  match b:
    case True{}:
      X.given(U32, Me.St, Counted(l, C.St.vs(z)), Me.Exp.eval(Less(), n, us, cs), x => Some{Me.St{Me.With(U32, us, Ma.Left(), 0, x), cs}}, z, h,
        +x => p => q => (%Tp.some.inj(Me.St, Me.St{Me.With(U32, us, Ma.Left(), 0, x), cs}, z, q) : Counted(l, C.St.vs(_));
          Inr{(x, (S.held.now(us, Ma.Left(), l, x, hl), (%less.val(us, cs, n, l, x, hl, p) : {U32.to_nat(l) == 1n+U32.to_nat(_) : Nat}; dec(l, e))))}))
    case False{}:
      %Tp.some.inj(Me.St, Me.St{Me.With(U32, us, Ma.Run(), 0, 0), cs}, z, h) : Counted(l, C.St.vs(_))
      Inl{S.held.zero(us, Ma.Left(), l, hl)}

def counted.of(+l: U32, +vs: S.Vals(), +n: U32, +z: Me.St, +hl: S.Held(vs, Ma.Left(), l), h: P.Comes(P.Rest(19n, S.Turns()), n, 0, 0, [Ma.Left()], vs, z)) -> Counted(l, C.St.vs(z)):
  match h:
    case Tuple{+us, Tuple{+cs, Tuple{Tuple{+a, _}, r}}}:
      +hu = S.held.kept(vs, us, Ma.Left(), l, a, hl)
      counted.if(U32.is_ne(l, 0), l, us, cs, n, z, hu, {==},
        S.arm(G.V(Ma.Left()), Sh.Code.set{Ma.Left(), Less(), Sh.Code.end{}}, Sh.Code.set{Ma.Run(), G.K(0), Sh.Code.end{}}, n, us, cs, z, l, U32.is_ne(l, 0), hu, {==}, (%S.turns.last() : P.Ran(_, n, 0, 0, us, cs, z); r)))

def turn.next(+p: Nat, +two: Nat, +q: Nat, +ws: S.Vals(), +l: U32, +eq: {q == 1n+U32.to_nat(l) : Nat}, +le: Li.Le(S.Rounds(q, two), 1n+p), s: Either<&2, &2, S.Held(ws, G.Stage(), 0), S.Held(ws, G.Stage(), 10)>) -> S.Phase(p, ws, two, U32.to_nat(l)):
  match s:
    case Inl{h}:
      Inr{Inr{Inl{(h, Li.lin([two, U32.to_nat(l), p], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==},
        ((%eq : Li.Le(S.Rounds(_, two), 1n+p); le), {==})))}}}
    case Inr{h}:
      Inr{Inr{Inr{(h, Inl{Li.lin([two, q, p], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (le, {==}))})}}}

def turn.goes(+p: Nat, +two: Nat, +l: U32, +ws: S.Vals(), +ht: S.Held(ws, Ma.Two(), Gr.U(two)), +le: Li.Le(S.Rounds(U32.to_nat(l), two), 1n+p), +s: Either<&2, &2, S.Held(ws, G.Stage(), 0), S.Held(ws, G.Stage(), 10)>, c: Counted(l, ws)) -> S.Goes(p, ws, two):
  match c:
    case Inl{h}:
      Inl{h}
    case Inr{Tuple{+k, Tuple{hl, e}}}:
      Inr{(ht, (k, (hl, turn.next(p, two, U32.to_nat(l), ws, k, e, le, s))))}

def one.kept(+vs: S.Vals(), +ws: S.Vals(), +i: U32, +x: U32, k: To.Kept([i], vs, ws), h: S.Held(vs, i, x)) -> S.Held(ws, i, x):
  match k:
    case Tuple{a, _}:
      S.held.kept(vs, ws, i, x, a, h)

def turn(+p: Nat, +two: Nat, +l: U32, +vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +ht: S.Held(vs, Ma.Two(), Gr.U(two)), +hl: S.Held(vs, Ma.Left(), l), +hs: S.Held(vs, G.Stage(), 0), +le: Li.Le(S.Rounds(U32.to_nat(l), two), 1n+p), +h: P.Ran(S.Turns(), n, 0, 0, vs, m, z)) -> S.Goes(p, C.St.vs(z), two):
  +g = {(%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Stage(), 0), Some{0}, hs) : P.Yes(P.Among([0, 10], _)); {==}) : P.Yes(P.Among([0, 10], Me.At(U32, vs, G.Stage(), 0)))}
  turn.goes(p, two, l, C.St.vs(z), one.kept(vs, C.St.vs(z), Ma.Two(), Gr.U(two), To.kept(S.Turns(), n, 0, 0, [Ma.Two()], vs, vs, m, z, h, S.turns.two(), To.kept.all([Ma.Two()], vs)), ht), le,
    S.among.at(Me.At(U32, C.St.vs(z), G.Stage(), 0), 0, 10, P.stays(S.Turns(), n, 0, 0, G.Stage(), [0, 10], vs, m, z, h, S.turns.stays(), g)),
    counted.of(l, vs, n, z, hl, P.comes(19n, S.Turns(), n, 0, 0, [Ma.Left()], vs, vs, m, z, h, S.turns.walk(), To.kept.all([Ma.Left()], vs))))

# The place of the first lane
# ---------------------------

# it is back: its turns come
def back.of(+p: Nat, +two: Nat, +l: U32, +us: S.Vals(), +z: Me.St, +hs: S.Held(us, G.Stage(), 11), +ht: S.Held(us, Ma.Two(), Gr.U(two)), +hl: S.Held(us, Ma.Left(), l), +le: Li.Le(S.Rounds(U32.to_nat(l), two), p), k: To.Kept(S.Board.vars(), Me.With(U32, us, G.Stage(), 0, 0), C.St.vs(z))) -> S.Goes(p, C.St.vs(z), two):
  match k:
    case Tuple{a, Tuple{b, Tuple{c, _}}}:
      +ws = Me.With(U32, us, G.Stage(), 0, 0)
      Inr{(S.held.kept(ws, C.St.vs(z), Ma.Two(), Gr.U(two), b, S.held.other(us, G.Stage(), Ma.Two(), Gr.U(two), 0, {==}, ht)), (l, (S.held.kept(ws, C.St.vs(z), Ma.Left(), l, c, S.held.other(us, G.Stage(), Ma.Left(), l, 0, {==}, hl)),
        Inr{Inr{Inl{(S.held.kept(ws, C.St.vs(z), G.Stage(), 0, a, S.held.now(us, G.Stage(), 11, 0, hs)), le)}}})))}

def back(+p: Nat, +two: Nat, +l: U32, +us: S.Vals(), +cs: Mm.Buffers, +n: U32, +z: Me.St, +hs: S.Held(us, G.Stage(), 11), +ht: S.Held(us, Ma.Two(), Gr.U(two)), +hl: S.Held(us, Ma.Left(), l), +le: Li.Le(S.Rounds(U32.to_nat(l), two), p), h: P.Ran(S.Returned(), n, 0, 0, us, cs, z)) -> S.Goes(p, C.St.vs(z), two):
  +ws = Me.With(U32, us, G.Stage(), 0, 0)
  +h1 = {(%S.returned.first() : P.Ran(_, n, 0, 0, us, cs, z); h) : P.Ran(P.Rest(1n, S.Returned()), n, 0, 0, ws, cs, z)}
  back.of(p, two, l, us, z, hs, ht, hl, le, To.kept(P.Rest(1n, S.Returned()), n, 0, 0, S.Board.vars(), ws, ws, cs, z, h1, S.returned.leaves(), To.kept.all(S.Board.vars(), ws)))

# it is parked: the lane has no more passes
def away.of(+l: U32, +us: S.Vals(), +n: U32, +z: Me.St, +hl: S.Held(us, Ma.Left(), l), h: P.Comes(P.Rest(2n, S.Parked()), n, 0, 0, [Ma.Left()], us, z)) -> S.Held(C.St.vs(z), Ma.Run(), 0):
  match h:
    case Tuple{+ws, Tuple{+cs, Tuple{Tuple{a, _}, r}}}:
      %Tp.some.inj(Me.St, Me.St{Me.With(U32, ws, Ma.Run(), 0, 0), cs}, z, (%S.parked.last() : P.Ran(_, n, 0, 0, ws, cs, z); r)) : S.Held(C.St.vs(_), Ma.Run(), 0)
      S.held.zero(ws, Ma.Left(), l, S.held.kept(us, ws, Ma.Left(), l, a, hl))

def away(+l: U32, +us: S.Vals(), +cs: Mm.Buffers, +n: U32, +z: Me.St, +hl: S.Held(us, Ma.Left(), l), +h: P.Ran(S.Parked(), n, 0, 0, us, cs, z)) -> S.Held(C.St.vs(z), Ma.Run(), 0):
  away.of(l, us, n, z, hl, P.comes(2n, S.Parked(), n, 0, 0, [Ma.Left()], us, us, cs, z, h, S.parked.walk(), To.kept.all([Ma.Left()], us)))

def ready(+us: S.Vals(), +cs: Mm.Buffers, +n: U32, +z: Me.St, +st: U32, +b: Bool, +hs: S.Held(us, G.Stage(), st), +e: {U32.is_eq(st, 10) == b : Bool}, h: P.Ran(S.Ready(), n, 0, 0, us, cs, z)) -> P.Ran(S.Arm(b, S.Parked(), S.Returned()), n, 0, 0, us, cs, z):
  S.arm(Ma.Eq(G.V(G.Stage()), G.K(10)), S.Parked(), S.Returned(), n, us, cs, z, Me.Bit(U32.is_eq(st, 10)), b, S.test(Sh.Bin.eq{}, G.Stage(), 10, n, us, cs, st, Me.Bit(U32.is_eq(st, 10)), hs, {==}),
    Equal.trans(Bool, U32.is_ne(Me.Bit(U32.is_eq(st, 10)), 0), U32.is_eq(st, 10), b, L.bit.ne(U32.is_eq(st, 10)), e), (%S.ready.is() : P.Ran(_, n, 0, 0, us, cs, z); h))

def returns(+p: Nat, +two: Nat, +l: U32, +vs: S.Vals(), +n: U32, +z: Me.St, +f: Pc.Fits(Nat.add(8n, S.Two(two))), +mv: S.Moves(S.Rounds(U32.to_nat(l), two), 1n+p, vs, two), h: Pc.Moved(two, l, 11, vs, n, z)) -> S.Goes(p, C.St.vs(z), two):
  match h:
    case Tuple{+us, Tuple{+cs, Tuple{+c, Tuple{Tuple{+hc, +hn}, Tuple{Tuple{+hs, Tuple{+ht, +hl}}, Inl{r}}}}}}:
      back(p, two, l, us, cs, n, z, hs, ht, hl, Pc.moves.done(S.Rounds(U32.to_nat(l), two), p, vs, two, mv), ready(us, cs, n, z, 11, False{}, hs, {==}, r))
    case Tuple{+us, Tuple{+cs, Tuple{+c, Tuple{Tuple{+hc, +hn}, Tuple{Tuple{+hs, Tuple{+ht, +hl}}, Inr{Tuple{e, +lt}}}}}}}:
      %e : S.Goes(p, C.St.vs(_), two)
      Inr{(ht, (l, (hl, Inr{Inl{(hs, Pc.moves.next(S.Rounds(U32.to_nat(l), two), p, vs, us, two, c, f, hc, hn, lt, mv))}})))}

def parks(+p: Nat, +two: Nat, +l: U32, +vs: S.Vals(), +n: U32, +z: Me.St, +f: Pc.Fits(Nat.add(8n, S.Two(two))), +mv: S.Moves(0n, 1n+p, vs, two), h: Pc.Moved(two, l, 10, vs, n, z)) -> S.Goes(p, C.St.vs(z), two):
  match h:
    case Tuple{+us, Tuple{+cs, Tuple{+c, Tuple{Tuple{+hc, +hn}, Tuple{Tuple{+hs, Tuple{+ht, +hl}}, Inl{r}}}}}}:
      Inl{away(l, us, cs, n, z, hl, ready(us, cs, n, z, 10, True{}, hs, {==}, r))}
    case Tuple{+us, Tuple{+cs, Tuple{+c, Tuple{Tuple{+hc, +hn}, Tuple{Tuple{+hs, Tuple{+ht, +hl}}, Inr{Tuple{e, +lt}}}}}}}:
      %e : S.Goes(p, C.St.vs(_), two)
      Inr{(ht, (l, (hl, Inr{Inr{Inr{(hs, Pc.moves.next(0n, p, vs, us, two, c, f, hc, hn, lt, mv))}}})))}

# A pass
# ------

# the pass goes past the turns, and then by whether the stage is one of the board
def to.stage(+vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +st: U32, +b: Bool, +hs: S.Held(vs, G.Stage(), st), +o: {U32.is_ne(st, 0) == True{} : Bool}, +e: {U32.is_lt(st, 9) == b : Bool}, h: P.Ran(S.Pass(), n, 0, 0, vs, m, z)) -> P.Ran(S.Arm(b, S.Boards(), S.Late()), n, 0, 0, vs, m, z):
  S.arm(Ma.Lt(G.V(G.Stage()), G.K(9)), S.Boards(), S.Late(), n, vs, m, z, Me.Bit(U32.is_lt(st, 9)), b, S.test(Sh.Bin.lt{}, G.Stage(), 9, n, vs, m, st, Me.Bit(U32.is_lt(st, 9)), hs, {==}),
    Equal.trans(Bool, U32.is_ne(Me.Bit(U32.is_lt(st, 9)), 0), U32.is_lt(st, 9), b, L.bit.ne(U32.is_lt(st, 9)), e), S.arm(G.V(G.Stage()), S.Early(), S.Turns(), n, vs, m, z, st, True{}, hs, o, h))

def to.late(+vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +st: U32, +b: Bool, +hs: S.Held(vs, G.Stage(), st), +e: {U32.is_eq(st, 9) == b : Bool}, h: P.Ran(S.Late(), n, 0, 0, vs, m, z)) -> P.Ran(S.Arm(b, S.Decides(), S.Parks()), n, 0, 0, vs, m, z):
  S.arm(Ma.Eq(G.V(G.Stage()), G.K(9)), S.Decides(), S.Parks(), n, vs, m, z, Me.Bit(U32.is_eq(st, 9)), b, S.test(Sh.Bin.eq{}, G.Stage(), 9, n, vs, m, st, Me.Bit(U32.is_eq(st, 9)), hs, {==}),
    Equal.trans(Bool, U32.is_ne(Me.Bit(U32.is_eq(st, 9)), 0), U32.is_eq(st, 9), b, L.bit.ne(U32.is_eq(st, 9)), e), h)

def cmp.of(+a: Nat, +b: Nat, ha: Pc.Fits(a), hb: Pc.Fits(b)) -> {U32.cmp(Gr.U(a), Gr.U(b)) == Nat.cmp(a, b) : Cmp}:
  Q.cmp(Nu.n32(), a, b, ha, hb)

def small(+s: Nat, +hi: Li.Le(s, 9n)) -> Pc.Fits(s):
  N.fits.le(Nu.n32(), s, 9n, hi, {==})

def some.not(b: Bool, h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case True{}:
      Equal.sym(Bool, True{}, False{}, h)
    case False{}:
      {==}

def some.ne(s: Nat, +f: Pc.Fits(s), +lo: Li.Le(1n, s)) -> {U32.is_ne(Gr.U(s), 0) == True{} : Bool}:
  match s:
    case 0n:
      Tp.clash({U32.is_ne(Gr.U(0n), 0) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, lo))
    case 1n+(+p):
      some.not(U32.is_eq(Gr.U(1n+p), Gr.U(0n)), Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(Gr.U(1n+p), Gr.U(0n)), Nat.cmp(1n+p, 0n), cmp.of(1n+p, 0n, f, {==})))

def Len(+q: Nat, +two: Nat) -> Nat:
  Nat.add(q, Nat.add(15n, S.Two(two)))

def look.goes(+p: Nat, +two: Nat, +l: U32, +s: Nat, +ws: S.Vals(), +le: Li.Le(Len(U32.to_nat(l), two), Nat.add(1n+p, s)), h: S.Looked(s, two, l, ws)) -> S.Goes(p, ws, two):
  match h:
    case Tuple{ht, Tuple{hl, Tuple{+r, Tuple{hr, Tuple{+lo, hi}}}}}:
      Inr{(ht, (l, (hl, Inl{(r, (hr, ((K.le.trans(1n, 1n+s, r, Li.le.zero(s), lo), hi),
        Li.lin([U32.to_nat(l), two, p, s, r], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}, {==}, (le, (lo, {==}))))))})))}

def decide.stage(+p: Nat, +two: Nat, +q: Nat, +ws: S.Vals(), +le: Li.Le(Len(q, two), Nat.add(1n+p, 9n)), h: Either<&2, &2, S.Held(ws, G.Stage(), 0), S.Held(ws, G.Stage(), 11)>) -> S.Phase(p, ws, two, q):
  match h:
    case Inl{g}:
      Inr{Inr{Inl{(g, Li.lin([q, two, p], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.k{9n}}}],
        Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (le, {==})))}}}
    case Inr{g}:
      Inr{Inl{(g, Inl{Li.lin([q, two, p], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.k{9n}}}],
        Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (le, {==}))})}}

def decide.goes(+p: Nat, +two: Nat, +l: U32, +vs: S.Vals(), +ws: S.Vals(), +ht: S.Held(vs, Ma.Two(), Gr.U(two)), +hl: S.Held(vs, Ma.Left(), l), +le: Li.Le(Len(U32.to_nat(l), two), Nat.add(1n+p, 9n)),
  h: K.P2(S.Same(vs, ws), Either<&2, &2, S.Held(ws, G.Stage(), 0), S.Held(ws, G.Stage(), 11)>)) -> S.Goes(p, ws, two):
  match h:
    case Tuple{Tuple{a, Tuple{b, _}}, s}:
      Inr{(S.held.kept(vs, ws, Ma.Two(), Gr.U(two), a, ht), (l, (S.held.kept(vs, ws, Ma.Left(), l, b, hl), decide.stage(p, two, U32.to_nat(l), ws, le, s))))}

def look.if(b: Bool, +p: Nat, +two: Nat, +l: U32, +s: Nat, +vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +ht: S.Held(vs, Ma.Two(), Gr.U(two)), +hl: S.Held(vs, Ma.Left(), l), +hs: S.Held(vs, G.Stage(), Gr.U(s)), +hi: Li.Le(s, 9n), +le: Li.Le(Len(U32.to_nat(l), two), Nat.add(1n+p, s)),
  +e: {Nat.is_lt(s, 9n) == b : Bool}, h: P.Ran(S.Arm(b, S.Boards(), S.Late()), n, 0, 0, vs, m, z)) -> S.Goes(p, C.St.vs(z), two):
  match b:
    case True{}:
      look.goes(p, two, l, s, C.St.vs(z), le, S.looked(vs, m, n, s, two, l, K.lt.le(s, 9n, e), hs, ht, hl, z, h))
    case False{}:
      +e9 = {Li.le.eq(s, 9n, hi, K.lt.not(s, 9n, e)) : {s == 9n : Nat}}
      +h9 = {(%e9 : S.Held(vs, G.Stage(), Gr.U(_)); hs) : S.Held(vs, G.Stage(), 9)}
      decide.goes(p, two, l, vs, C.St.vs(z), ht, hl, (%e9 : Li.Le(Len(U32.to_nat(l), two), Nat.add(1n+p, _)); le), S.decided(vs, m, n, 9, h9, z, to.late(vs, m, n, z, 9, True{}, h9, {==}, h)))

def phase(+p: Nat, +two: Nat, +l: U32, +vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +f: Pc.Fits(Nat.add(8n, S.Two(two))), +ht: S.Held(vs, Ma.Two(), Gr.U(two)), +hl: S.Held(vs, Ma.Left(), l), +h: P.Ran(S.Pass(), n, 0, 0, vs, m, z), g: S.Phase(1n+p, vs, two, U32.to_nat(l))) -> S.Goes(p, C.St.vs(z), two):
  match g:
    case Inl{Tuple{+s, Tuple{+hs, Tuple{Tuple{+lo, +hi}, +le}}}}:
      look.if(Nat.is_lt(s, 9n), p, two, l, s, vs, m, n, z, ht, hl, hs, hi, le, {==}, to.stage(vs, m, n, z, Gr.U(s), Nat.is_lt(s, 9n), hs, some.ne(s, small(s, hi), lo), Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Gr.U(s), Gr.U(9n)), Nat.cmp(s, 9n), cmp.of(s, 9n, small(s, hi), {==})), h))
    case Inr{Inl{Tuple{+hs, +mv}}}:
      returns(p, two, l, vs, n, z, f, mv, Pc.moved(two, l, 11, vs, m, n, z, f, hs, ht, hl, to.late(vs, m, n, z, 11, False{}, hs, {==}, to.stage(vs, m, n, z, 11, False{}, hs, {==}, {==}, h))))
    case Inr{Inr{Inl{Tuple{+hs, +le}}}}:
      turn(p, two, l, vs, m, n, z, ht, hl, hs, le, S.arm(G.V(G.Stage()), S.Early(), S.Turns(), n, vs, m, z, 0, False{}, hs, {==}, h))
    case Inr{Inr{Inr{Tuple{+hs, +mv}}}}:
      parks(p, two, l, vs, n, z, f, mv, Pc.moved(two, l, 10, vs, m, n, z, f, hs, ht, hl, to.late(vs, m, n, z, 10, False{}, hs, {==}, to.stage(vs, m, n, z, 10, False{}, hs, {==}, {==}, h))))

# LAW: a pass takes one from the count, or the loop ends
def pass(+p: Nat, +two: Nat, +vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +f: Pc.Fits(Nat.add(8n, S.Two(two))), g: S.Need(1n+p, vs, two), h: P.Ran(Pa.Pass(), n, 0, 0, vs, m, z)) -> S.Goes(p, C.St.vs(z), two):
  match g:
    case Tuple{+ht, Tuple{+l, Tuple{+hl, ph}}}:
      phase(p, two, l, vs, m, n, z, f, ht, hl, (%Equal.sym(Sh.Code, S.Pass(), Pa.Pass(), S.pass.is()) : P.Ran(_, n, 0, 0, vs, m, z); h), ph)

# The loop
# --------

def no.passes.look(+s: Nat, +q: Nat, +two: Nat, hi: Li.Le(s, 9n), le: Li.Le(Len(q, two), Nat.add(0n, s))) -> Empty:
  +bad = {Li.lin([s, q, two], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{9n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, (hi, (le, {==}))) : Li.Le(1n, 0n)}
  Tp.clash(Empty, Equal.sym(Bool, False{}, True{}, bad))

def no.moves(+e: Nat, +vs: S.Vals(), +two: Nat, m: S.Moves(e, 0n, vs, two)) -> Empty:
  match m:
    case Inl{h}:
      +bad = {Li.lin([e, two], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}, Li.Ex.k{0n}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, (h, {==})) : Li.Le(1n, 0n)}
      Tp.clash(Empty, Equal.sym(Bool, False{}, True{}, bad))
    case Inr{Tuple{+c, Tuple{_, Tuple{lt, Tuple{+j, Tuple{ge, i}}}}}}:
      +bad = {Li.lin([U32.to_nat(c), two, j, e], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{8n, Li.Ex.v{2n}}}}, Li.Hy{8n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}, Li.Ex.k{0n}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, (lt, (ge, (i, {==})))) : Li.Le(1n, 0n)}
      Tp.clash(Empty, Equal.sym(Bool, False{}, True{}, bad))

def no.passes(+vs: S.Vals(), +two: Nat, g: S.Need(0n, vs, two)) -> Empty:
  match g:
    case Tuple{_, Tuple{+l, Tuple{_, Inl{Tuple{+s, Tuple{_, Tuple{Tuple{_, hi}, le}}}}}}}:
      no.passes.look(s, U32.to_nat(l), two, hi, le)
    case Tuple{_, Tuple{+l, Tuple{_, Inr{Inl{Tuple{_, m}}}}}}:
      no.moves(S.Rounds(U32.to_nat(l), two), vs, two, m)
    case Tuple{_, Tuple{+l, Tuple{_, Inr{Inr{Inl{Tuple{_, le}}}}}}}:
      Tp.clash(Empty, Equal.sym(Bool, False{}, True{}, le))
    case Tuple{_, Tuple{+l, Tuple{_, Inr{Inr{Inr{Tuple{_, m}}}}}}}:
      no.moves(0n, vs, two, m)

def Stops(+k: Nat, +n: U32, +vs: S.Vals(), +m: Mm.Buffers) -> Data:
  Pa.Yes(Maybe.is_some(&2, Me.St, Lo.Loop.run(k, Pa.Test(), Pa.Pass(), n, vs, m)))

# the test of the loop fails
def stop(k: Nat, +n: U32, +vs: S.Vals(), +m: Mm.Buffers, +x: U32, +h: S.Held(vs, Ma.Run(), x), +e: {U32.is_ne(x, 0) == False{} : Bool}) -> Stops(k, n, vs, m):
  match k:
    case 0n:
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{x}, h) : Pa.Yes(Maybe.is_some(&2, Me.St, Maybe.bind(&2, U32, Me.St, _, y => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), None{}, Some{Me.St{vs, m}}))))
      %Equal.sym(Bool, U32.is_ne(x, 0), False{}, e) : Pa.Yes(Maybe.is_some(&2, Me.St, Bool.pick(Maybe<&2, Me.St>, _, None{}, Some{Me.St{vs, m}})))
      {==}
    case 1n+(+p):
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{x}, h) : Pa.Yes(Maybe.is_some(&2, Me.St, Maybe.bind(&2, U32, Me.St, _, y => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0),
        Me.St.then(Me.Code.run(Pa.Pass(), n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, Pa.Test(), Pa.Pass(), n, ws, ds)), Some{Me.St{vs, m}}))))
      %Equal.sym(Bool, U32.is_ne(x, 0), False{}, e) : Pa.Yes(Maybe.is_some(&2, Me.St, Bool.pick(Maybe<&2, Me.St>, _, Me.St.then(Me.Code.run(Pa.Pass(), n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, Pa.Test(), Pa.Pass(), n, ws, ds)), Some{Me.St{vs, m}})))
      {==}

# and here it does not
def more(+p: Nat, +n: U32, +vs: S.Vals(), +m: Mm.Buffers, +ws: S.Vals(), +ds: Mm.Buffers, +x: U32, h: S.Held(vs, Ma.Run(), x), e: {U32.is_ne(x, 0) == True{} : Bool}, r: P.Ran(Pa.Pass(), n, 0, 0, vs, m, Me.St{ws, ds}), g: Stops(p, n, ws, ds)) -> Stops(1n+p, n, vs, m):
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{x}, h) : Pa.Yes(Maybe.is_some(&2, Me.St, Maybe.bind(&2, U32, Me.St, _, y => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0),
    Me.St.then(Me.Code.run(Pa.Pass(), n, 0, 0, vs, m), us => cs => Lo.Loop.run(p, Pa.Test(), Pa.Pass(), n, us, cs)), Some{Me.St{vs, m}}))))
  %Equal.sym(Bool, U32.is_ne(x, 0), True{}, e) : Pa.Yes(Maybe.is_some(&2, Me.St, Bool.pick(Maybe<&2, Me.St>, _, Me.St.then(Me.Code.run(Pa.Pass(), n, 0, 0, vs, m), us => cs => Lo.Loop.run(p, Pa.Test(), Pa.Pass(), n, us, cs)), Some{Me.St{vs, m}})))
  %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), n, 0, 0, vs, m), Some{Me.St{ws, ds}}, r) : Pa.Yes(Maybe.is_some(&2, Me.St, Me.St.then(_, us => cs => Lo.Loop.run(p, Pa.Test(), Pa.Pass(), n, us, cs))))
  g

def then.get(-A: Data, m: Maybe<&2, A>, -f: A -> Data, h: Pa.Then(A, m, f)) -> Sigma<&2, &2, A, x => K.P2({m == Some{x} : Maybe<&2, A>}, f(x))>:
  match m:
    case None{}:
      Empty.absurd(Sigma<&2, &2, A, x => K.P2({None{} == Some{x} : Maybe<&2, A>}, f(x))>, h)
    case Some{+x}:
      (x, ({==}, h))

def Turned(+p: Nat, +n: U32, +vs: S.Vals(), +m: Mm.Buffers) -> Data:
  Sigma<&2, &2, S.Vals(), ws => Sigma<&2, &2, Mm.Buffers, ds => K.P2(P.Ran(Pa.Pass(), n, 0, 0, vs, m, Me.St{ws, ds}), Pa.Fine(p, Pa.Test(), Pa.Pass(), n, ws, ds))>>

def turned(+p: Nat, +n: U32, +vs: S.Vals(), +m: Mm.Buffers, h: Sigma<&2, &2, Me.St, s => K.P2({Me.Code.run(Pa.Pass(), n, 0, 0, vs, m) == Some{s} : Maybe<&2, Me.St>}, Pa.After(s, ws => ds => Pa.Fine(p, Pa.Test(), Pa.Pass(), n, ws, ds)))>) -> Turned(p, n, vs, m):
  match h:
    case Tuple{Me.St{+ws, +ds}, Tuple{e, f}}:
      (ws, (ds, (e, f)))

# there is a pass, and it has a meaning
def turned.of(+p: Nat, +n: U32, +vs: S.Vals(), +m: Mm.Buffers, +x: U32, e: {U32.is_ne(x, 0) == True{} : Bool}, f: Pa.When(U32.is_ne(x, 0), _ => Pa.Then(Me.St, Me.Code.run(Pa.Pass(), n, 0, 0, vs, m), s => Pa.After(s, ws => ds => Pa.Fine(p, Pa.Test(), Pa.Pass(), n, ws, ds))))) -> Turned(p, n, vs, m):
  turned(p, n, vs, m, then.get(Me.St, Me.Code.run(Pa.Pass(), n, 0, 0, vs, m), s => Pa.After(s, ws => ds => Pa.Fine(p, Pa.Test(), Pa.Pass(), n, ws, ds)),
    (%e : Pa.When(_, _ => Pa.Then(Me.St, Me.Code.run(Pa.Pass(), n, 0, 0, vs, m), s => Pa.After(s, ws => ds => Pa.Fine(p, Pa.Test(), Pa.Pass(), n, ws, ds)))); f)))

def go.on(+p: Nat, +n: U32, +vs: S.Vals(), +m: Mm.Buffers, +x: U32, +two: Nat, +f: Pc.Fits(Nat.add(8n, S.Two(two))), +h: S.Held(vs, Ma.Run(), x), +e: {U32.is_ne(x, 0) == True{} : Bool}, g: S.Need(1n+p, vs, two), t: Turned(p, n, vs, m),
  next: @+ws: S.Vals() -> @+ds: Mm.Buffers -> Pa.Fine(p, Pa.Test(), Pa.Pass(), n, ws, ds) -> S.Goes(p, ws, two) -> Stops(p, n, ws, ds)) -> Stops(1n+p, n, vs, m):
  match t:
    case Tuple{+ws, Tuple{+ds, Tuple{+r, fi}}}:
      more(p, n, vs, m, ws, ds, x, h, e, r, next(ws)(ds)(fi)(pass(p, two, vs, m, n, Me.St{ws, ds}, f, g, r)))

def go.if(b: Bool, +p: Nat, +n: U32, +vs: S.Vals(), +m: Mm.Buffers, +x: U32, +two: Nat, +f: Pc.Fits(Nat.add(8n, S.Two(two))), +h: S.Held(vs, Ma.Run(), x), +e: {U32.is_ne(x, 0) == b : Bool}, g: S.Need(1n+p, vs, two),
  fi: Pa.When(U32.is_ne(x, 0), _ => Pa.Then(Me.St, Me.Code.run(Pa.Pass(), n, 0, 0, vs, m), s => Pa.After(s, ws => ds => Pa.Fine(p, Pa.Test(), Pa.Pass(), n, ws, ds)))),
  next: @+ws: S.Vals() -> @+ds: Mm.Buffers -> Pa.Fine(p, Pa.Test(), Pa.Pass(), n, ws, ds) -> S.Goes(p, ws, two) -> Stops(p, n, ws, ds)) -> Stops(1n+p, n, vs, m):
  match b:
    case True{}:
      go.on(p, n, vs, m, x, two, f, h, e, g, turned.of(p, n, vs, m, x, e, fi), next)
    case False{}:
      stop(1n+p, n, vs, m, x, h, e)

def go.at(+p: Nat, +n: U32, +vs: S.Vals(), +m: Mm.Buffers, +two: Nat, +f: Pc.Fits(Nat.add(8n, S.Two(two))), g: S.Need(1n+p, vs, two),
  fi: Sigma<&2, &2, U32, x => K.P2({Me.At(U32, vs, Ma.Run(), 0) == Some{x} : Maybe<&2, U32>}, Pa.When(U32.is_ne(x, 0), _ => Pa.Then(Me.St, Me.Code.run(Pa.Pass(), n, 0, 0, vs, m), s => Pa.After(s, ws => ds => Pa.Fine(p, Pa.Test(), Pa.Pass(), n, ws, ds)))))>,
  next: @+ws: S.Vals() -> @+ds: Mm.Buffers -> Pa.Fine(p, Pa.Test(), Pa.Pass(), n, ws, ds) -> S.Goes(p, ws, two) -> Stops(p, n, ws, ds)) -> Stops(1n+p, n, vs, m):
  match fi:
    case Tuple{+x, Tuple{+h, w}}:
      go.if(U32.is_ne(x, 0), p, n, vs, m, x, two, f, h, {==}, g, w, next)

# LAW: the loop ends in k passes when they are enough
def ends(k: Nat, +n: U32, +vs: S.Vals(), +m: Mm.Buffers, +two: Nat, +f: Pc.Fits(Nat.add(8n, S.Two(two))), fi: Pa.Fine(k, Pa.Test(), Pa.Pass(), n, vs, m), g: S.Goes(k, vs, two)) -> Stops(k, n, vs, m):
  match k g:
    case k0 Inl{h}:
      stop(k0, n, vs, m, 0, h, {==})
    case 0n Inr{h}:
      Empty.absurd(Stops(0n, n, vs, m), no.passes(vs, two, h))
    case 1n+(+p) Inr{h}:
      go.at(p, n, vs, m, two, f, h, then.get(U32, Me.At(U32, vs, Ma.Run(), 0), x => Pa.When(U32.is_ne(x, 0), _ => Pa.Then(Me.St, Me.Code.run(Pa.Pass(), n, 0, 0, vs, m), s => Pa.After(s, ws => ds => Pa.Fine(p, Pa.Test(), Pa.Pass(), n, ws, ds)))), fi),
        ws => ds => a => b => ends(p, n, ws, ds, two, f, a, b))
