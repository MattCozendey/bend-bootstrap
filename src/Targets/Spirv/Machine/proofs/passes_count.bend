# How many passes of its loop a lane needs: a pass takes one from the count
# =========================================================================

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

# Numbers
# -------

def Fits(+n: Nat) -> Data:
  {N.fits(Nu.n32(), n) == True{} : Bool}

def to.u(+n: Nat, h: Fits(n)) -> {U32.to_nat(Gr.U(n)) == n : Nat}:
  N.fits.eq(Nu.n32(), n, h)

# a word is its number
def u.to(+c: U32) -> {Gr.U(U32.to_nat(c)) == c : U32}:
  %N.u32.from(U32.to_nat(c)) : {_ == c : U32}
  Na.from.to(c)

def add.to(+c: U32, +two: Nat, +f: Fits(Nat.add(8n, S.Two(two))), h: Li.Le(1n+U32.to_nat(c), S.Two(two))) -> {U32.to_nat(U32.add(c, 8)) == Nat.add(8n, U32.to_nat(c)) : Nat}:
  +k = U32.to_nat(c)
  +le = {Li.lin([k, two], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, {==}, (h, {==})) : Li.Le(Nat.add(8n, k), Nat.add(8n, S.Two(two)))}
  %Equal.sym(U32, U32.add(c, 8), U32.add(8, c), Gr.comm(c, 8)) : {U32.to_nat(_) == Nat.add(8n, k) : Nat}
  %u.to(c) : {U32.to_nat(U32.add(8, _)) == Nat.add(8n, k) : Nat}
  %Equal.sym(U32, U32.add(Gr.U(8n), Gr.U(k)), Gr.U(Nat.add(8n, k)), Gr.add.nat(8n, k)) : {U32.to_nat(_) == Nat.add(8n, k) : Nat}
  to.u(Nat.add(8n, k), N.fits.le(Nu.n32(), Nat.add(8n, k), Nat.add(8n, S.Two(two)), le, f))

def ge.no(c: Cmp, h: {Cmp.is_ge(c) == False{} : Bool}) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Equal.sym(Bool, True{}, False{}, h)
    case GT{}:
      Equal.sym(Bool, True{}, False{}, h)

def two.is(+two: Nat) -> {Q.times2(1n, two) == S.Two(two) : Nat}:
  +e = {Li.E.d{Li.E.v{0n}} : Li.E}
  %Li.ev.ex(e, [two]) : {_ == S.Two(two) : Nat}
  Li.lineq([two], Li.E.ex(e), Li.Ex.mul{2n, Li.Ex.v{0n}}, {==})

def less.of(+c: U32, +two: Nat, +f: Fits(Nat.add(8n, S.Two(two))), h: {U32.is_ge(c, Gr.U(S.Two(two))) == False{} : Bool}) -> Li.Le(1n+U32.to_nat(c), S.Two(two)):
  K.lt.le(U32.to_nat(c), S.Two(two), (%to.u(S.Two(two), N.fits.part(8n, Nu.n32(), S.Two(two), f)) : {Nat.is_lt(U32.to_nat(c), _) == True{} : Bool}; Q.lt.nat(c, Gr.U(S.Two(two)), ge.no(U32.cmp(c, Gr.U(S.Two(two))), h))))

# The last test of a pass that moves words
# ----------------------------------------

def frames.eval(+us: S.Vals(), +n: U32, +m: Mm.Buffers, +two: Nat, h: S.Held(us, Ma.Two(), Gr.U(two))) -> {Me.Exp.eval(S.Frames(), n, us, m) == Some{Gr.U(S.Two(two))} : Maybe<&2, U32>}:
  S.test(Sh.Bin.shl{}, Ma.Two(), 1, n, us, m, Gr.U(two), Gr.U(S.Two(two)), h,
    Equal.trans(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.shl{}, Gr.U(two), 1), Some{O.Left(Gr.U(two), 1n)}, Some{Gr.U(S.Two(two))}, W.shl(Gr.U(two), 1),
      Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, O.Left(Gr.U(two), 1n), Gr.U(S.Two(two)), Equal.trans(U32, O.Left(Gr.U(two), 1n), Gr.U(Q.times2(1n, two)), Gr.U(S.Two(two)), Fn.left(1n, two), Equal.cong(Nat, U32, k => Gr.U(k), Q.times2(1n, two), S.Two(two), two.is(two))))))

def ge.eval(+us: S.Vals(), +n: U32, +m: Mm.Buffers, +two: Nat, +c: U32, h: S.Held(us, Ma.Two(), Gr.U(two)), g: S.Held(us, G.CH(), c)) ->
  {Me.Exp.eval(Ma.Ge(G.V(G.CH()), S.Frames()), n, us, m) == Some{Me.Bit(U32.is_ge(c, Gr.U(S.Two(two))))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, us, G.CH(), 0), Some{c}, g) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(S.Frames(), n, us, m), b => Me.Bin.eval(Sh.Bin.ge{}, a, b))) == Some{Me.Bit(U32.is_ge(c, Gr.U(S.Two(two))))} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(S.Frames(), n, us, m), Some{Gr.U(S.Two(two))}, frames.eval(us, n, m, two, h)) : {Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(Sh.Bin.ge{}, c, b)) == Some{Me.Bit(U32.is_ge(c, Gr.U(S.Two(two))))} : Maybe<&2, U32>}
  {==}

# the words are all moved, and the code Ready runs; or the pass ends here
def Way(+two: Nat, +c: U32, +n: U32, +us: S.Vals(), +cs: Mm.Buffers, +z: Me.St) -> Data:
  Either<&2, &2, P.Ran(S.Ready(), n, 0, 0, us, cs, z), K.P2({Me.St{us, cs} == z : Me.St}, Li.Le(1n+U32.to_nat(c), S.Two(two)))>

def Moved(+two: Nat, +l: U32, +st: U32, +vs: S.Vals(), +n: U32, +z: Me.St) -> Data:
  Sigma<&2, &2, S.Vals(), us => Sigma<&2, &2, Mm.Buffers, cs => Sigma<&2, &2, U32, c =>
    K.P2(K.P2(S.Held(vs, G.CH(), c), S.Held(us, G.CH(), U32.add(c, 8))), K.P2(K.P2(S.Held(us, G.Stage(), st), K.P2(S.Held(us, Ma.Two(), Gr.U(two)), S.Held(us, Ma.Left(), l))), Way(two, U32.add(c, 8), n, us, cs, z)))>>>

def way.of(b: Bool, +two: Nat, +c: U32, +n: U32, +us: S.Vals(), +cs: Mm.Buffers, +z: Me.St, +f: Fits(Nat.add(8n, S.Two(two))), +e: {U32.is_ge(c, Gr.U(S.Two(two))) == b : Bool}, h: P.Ran(S.Arm(b, S.Ready(), Sh.Code.end{}), n, 0, 0, us, cs, z)) -> Way(two, c, n, us, cs, z):
  match b:
    case True{}:
      Inl{h}
    case False{}:
      Inr{(Tp.some.inj(Me.St, Me.St{us, cs}, z, h), less.of(c, two, f, e))}

def way(+two: Nat, +c: U32, +n: U32, +us: S.Vals(), +cs: Mm.Buffers, +z: Me.St, +f: Fits(Nat.add(8n, S.Two(two))), +ht: S.Held(us, Ma.Two(), Gr.U(two)), +hc: S.Held(us, G.CH(), c),
  h: P.Ran(Sh.Code.if{Ma.Ge(G.V(G.CH()), S.Frames()), S.Ready(), Sh.Code.end{}, Sh.Code.end{}}, n, 0, 0, us, cs, z)) -> Way(two, c, n, us, cs, z):
  +b = U32.is_ge(c, Gr.U(S.Two(two)))
  way.of(b, two, c, n, us, cs, z, f, {==}, S.arm(Ma.Ge(G.V(G.CH()), S.Frames()), S.Ready(), Sh.Code.end{}, n, us, cs, z, Me.Bit(b), b, ge.eval(us, n, cs, two, c, ht, hc), L.bit.ne(b), h))

def Tail() -> Sh.Code:
  Sh.Code.if{Ma.Ge(G.V(G.CH()), S.Frames()), S.Ready(), Sh.Code.end{}, Sh.Code.end{}}

def plus.of(+us: S.Vals(), +x: U32, p: {Maybe.bind(&2, U32, U32, Me.At(U32, us, G.CH(), 0), a => Some{U32.add(a, 8)}) == Some{x} : Maybe<&2, U32>}) -> Sigma<&2, &2, U32, c => K.P2(S.Held(us, G.CH(), c), {U32.add(c, 8) == x : U32})>:
  X.given(U32, U32, Sigma<&2, &2, U32, c => K.P2(S.Held(us, G.CH(), c), {U32.add(c, 8) == x : U32})>, Me.At(U32, us, G.CH(), 0), a => Some{U32.add(a, 8)}, x, p, c => h => q => (c, (h, Tp.some.inj(U32, U32.add(c, 8), x, q))))

def moved.with(+two: Nat, +l: U32, +st: U32, +vs: S.Vals(), +n: U32, +us: S.Vals(), +cs: Mm.Buffers, +z: Me.St, +f: Fits(Nat.add(8n, S.Two(two))), +ec: {Me.At(U32, vs, G.CH(), 0) == Me.At(U32, us, G.CH(), 0) : Maybe<&2, U32>}, +hs: S.Held(us, G.Stage(), st), +ht: S.Held(us, Ma.Two(), Gr.U(two)), +hl: S.Held(us, Ma.Left(), l),
  +x: U32, q: P.Ran(Tail(), n, 0, 0, Me.With(U32, us, G.CH(), 0, x), cs, z), e: Sigma<&2, &2, U32, c => K.P2(S.Held(us, G.CH(), c), {U32.add(c, 8) == x : U32})>) -> Moved(two, l, st, vs, n, z):
  match e:
    case Tuple{+c, Tuple{+p, +ex}}:
      +y = U32.add(c, 8)
      (Me.With(U32, us, G.CH(), 0, y), (cs, (c, ((Equal.trans(Maybe<&2, U32>, Me.At(U32, vs, G.CH(), 0), Me.At(U32, us, G.CH(), 0), Some{c}, ec, p), S.held.now(us, G.CH(), c, y, p)),
        ((S.held.other(us, G.CH(), G.Stage(), st, y, {==}, hs), (S.held.other(us, G.CH(), Ma.Two(), Gr.U(two), y, {==}, ht), S.held.other(us, G.CH(), Ma.Left(), l, y, {==}, hl))),
          way(two, y, n, Me.With(U32, us, G.CH(), 0, y), cs, z, f, S.held.other(us, G.CH(), Ma.Two(), Gr.U(two), y, {==}, ht), S.held.now(us, G.CH(), c, y, p), (%Equal.sym(U32, y, x, ex) : P.Ran(Tail(), n, 0, 0, Me.With(U32, us, G.CH(), 0, _), cs, z); q)))))))

def moved.at(+two: Nat, +l: U32, +st: U32, +vs: S.Vals(), +n: U32, +us: S.Vals(), +cs: Mm.Buffers, +z: Me.St, +f: Fits(Nat.add(8n, S.Two(two))), +ec: {Me.At(U32, vs, G.CH(), 0) == Me.At(U32, us, G.CH(), 0) : Maybe<&2, U32>}, +hs: S.Held(us, G.Stage(), st), +ht: S.Held(us, Ma.Two(), Gr.U(two)), +hl: S.Held(us, Ma.Left(), l),
  h: P.Ran(S.Parks.last(), n, 0, 0, us, cs, z)) -> Moved(two, l, st, vs, n, z):
  +rest = {Sh.Code.if{Ma.Ge(G.V(G.CH()), S.Frames()), S.Ready(), Sh.Code.end{}, Sh.Code.end{}} : Sh.Code}
  X.given(U32, Me.St, Moved(two, l, st, vs, n, z), Me.Exp.eval(Ma.Add(G.V(G.CH()), G.K(8)), n, us, cs), x => Me.Code.run(Tail(), n, 0, 0, Me.With(U32, us, G.CH(), 0, x), cs), z, h,
    +x => p => q => moved.with(two, l, st, vs, n, us, cs, z, f, ec, hs, ht, hl, x, q, plus.of(us, x, p)))

def moved.of(+two: Nat, +l: U32, +st: U32, +vs: S.Vals(), +n: U32, +z: Me.St, +f: Fits(Nat.add(8n, S.Two(two))), +hs: S.Held(vs, G.Stage(), st), +ht: S.Held(vs, Ma.Two(), Gr.U(two)), +hl: S.Held(vs, Ma.Left(), l), h: P.Comes(P.Rest(1n, S.Parks()), n, 0, 0, S.Park.vars(), vs, z)) -> Moved(two, l, st, vs, n, z):
  match h:
    case Tuple{+us, Tuple{+cs, Tuple{Tuple{+a, Tuple{b, Tuple{c, Tuple{d, _}}}}, r}}}:
      moved.at(two, l, st, vs, n, us, cs, z, f, a, S.held.kept(vs, us, G.Stage(), st, b, hs), S.held.kept(vs, us, Ma.Two(), Gr.U(two), c, ht), S.held.kept(vs, us, Ma.Left(), l, d, hl), (%S.parks.last() : P.Ran(_, n, 0, 0, us, cs, z); r))

def moved(+two: Nat, +l: U32, +st: U32, +vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +f: Fits(Nat.add(8n, S.Two(two))), +hs: S.Held(vs, G.Stage(), st), +ht: S.Held(vs, Ma.Two(), Gr.U(two)), +hl: S.Held(vs, Ma.Left(), l), h: P.Ran(S.Parks(), n, 0, 0, vs, m, z)) -> Moved(two, l, st, vs, n, z):
  moved.of(two, l, st, vs, n, z, f, hs, ht, hl, P.comes(1n, S.Parks(), n, 0, 0, S.Park.vars(), vs, vs, m, z, h, S.parks.walk(), To.kept.all(S.Park.vars(), vs)))

# The count of the moves
# ----------------------

def last.no(+c: Nat, +two: Nat, h: Li.Le(1n+c, S.Two(two)), g: Li.Le(S.Two(two), Nat.add(c, Nat.mul(8n, 0n)))) -> Empty:
  +bad = {Li.lin([c, two], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, (h, (g, {==}))) : Li.Le(1n, 0n)}
  Tp.clash(Empty, Equal.sym(Bool, False{}, True{}, bad))

def done.j(j: Nat, +e: Nat, +p: Nat, +c: Nat, +two: Nat, h: Li.Le(1n+c, S.Two(two)), g: Li.Le(S.Two(two), Nat.add(c, Nat.mul(8n, j))), i: Li.Le(Nat.add(e, j), 1n+p)) -> Li.Le(e, p):
  match j:
    case 0n:
      Empty.absurd(Li.Le(e, p), last.no(c, two, h, g))
    case 1n+(+k):
      Li.lin([e, k, p], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}], Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (i, {==}))

# the words are all moved: there is a pass for each that comes after
def moves.done(+e: Nat, +p: Nat, +vs: S.Vals(), +two: Nat, m: S.Moves(e, 1n+p, vs, two)) -> Li.Le(e, p):
  match m:
    case Inl{h}:
      Li.lin([e, two, p], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}], Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (h, {==}))
    case Inr{Tuple{+c, Tuple{_, Tuple{lt, Tuple{+j, Tuple{ge, i}}}}}}:
      done.j(j, e, p, U32.to_nat(c), two, lt, ge, i)

def next.j(j: Nat, +e: Nat, +p: Nat, +c: Nat, +d: Nat, +two: Nat, +ed: {d == Nat.add(8n, c) : Nat}, h: Li.Le(1n+c, S.Two(two)), g: Li.Le(S.Two(two), Nat.add(c, Nat.mul(8n, j))), i: Li.Le(Nat.add(e, j), 1n+p)) ->
  Sigma<&2, &2, Nat, k => K.P2(Li.Le(S.Two(two), Nat.add(d, Nat.mul(8n, k))), Li.Le(Nat.add(e, k), p))>:
  match j:
    case 0n:
      Empty.absurd(Sigma<&2, &2, Nat, k => K.P2(Li.Le(S.Two(two), Nat.add(d, Nat.mul(8n, k))), Li.Le(Nat.add(e, k), p))>, last.no(c, two, h, g))
    case 1n+(+k):
      (k, ((%Equal.sym(Nat, d, Nat.add(8n, c), ed) : Li.Le(S.Two(two), Nat.add(_, Nat.mul(8n, k)));
          Li.lin([c, k, two], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{8n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}], Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{0n}}, Li.Ex.mul{8n, Li.Ex.v{1n}}}, {==}, (g, {==}))),
        Li.lin([e, k, p], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (i, {==}))))

# they are not all moved yet
def moves.next(+e: Nat, +p: Nat, +vs: S.Vals(), +ws: S.Vals(), +two: Nat, +c: U32, +f: Fits(Nat.add(8n, S.Two(two))), +hc: S.Held(vs, G.CH(), c), +hn: S.Held(ws, G.CH(), U32.add(c, 8)), +lt: Li.Le(1n+U32.to_nat(U32.add(c, 8)), S.Two(two)), m: S.Moves(e, 1n+p, vs, two)) -> S.Moves(e, p, ws, two):
  match m:
    case Inl{h}:
      Inr{(U32.add(c, 8), (hn, (lt, (two, (Li.lin([U32.to_nat(U32.add(c, 8)), two], Nil{}, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{8n, Li.Ex.v{1n}}}, {==}, {==}),
        Li.lin([e, two, p], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (h, {==})))))))}
    case Inr{Tuple{+c0, Tuple{h0, Tuple{+lt0, Tuple{+j, Tuple{ge, i}}}}}}:
      +e0 = S.held.one(vs, G.CH(), c0, c, h0, hc)
      +lt1 = {(%e0 : Li.Le(1n+U32.to_nat(_), S.Two(two)); lt0) : Li.Le(1n+U32.to_nat(c), S.Two(two))}
      Inr{(U32.add(c, 8), (hn, (lt, next.j(j, e, p, U32.to_nat(c), U32.to_nat(U32.add(c, 8)), two, add.to(c, two, f, lt1), lt1, (%e0 : Li.Le(S.Two(two), Nat.add(U32.to_nat(_), Nat.mul(8n, j))); ge), i))))}
