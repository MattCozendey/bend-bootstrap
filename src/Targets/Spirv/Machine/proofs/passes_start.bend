# How many passes of its loop a lane needs: the start, and W8
# ===========================================================
#
# The first code reads the count of the turns and the size of the frames, and goes to the board, to the choice, or to its turns.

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
import ./passes_ends.bend as Pe
import ./passes.bend as Pa
import ./writes.bend as Wr
import ./together.bend as T
import ./group.bend as Sl
import ./floats/mul.bend as Fm
import ../peers.bend as Pr
import ../../Shader/proofs/shader.bend as Ss

# The place of the clock is odd, so it is not the word 2 of control
# -----------------------------------------------------------------

def Half(+two: Nat) -> Nat:
  Nat.add(128n, Nat.mul(16n, two))

def size.half(+two: Nat) -> {Sl.Slice.size(two) == Nat.mul(2n, Half(two)) : Nat}:
  Li.lineq([two], Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{16n, Li.Ex.v{0n}}}}, {==})

def even.mul(+a: Nat, +s: Nat) -> {Nat.mul(a, Nat.mul(2n, s)) == Nat.mul(2n, Nat.mul(a, s)) : Nat}:
  %Equal.sym(Nat, Nat.mul(a, Nat.mul(2n, s)), Nat.mul(Nat.mul(a, 2n), s), Li.mul.mul(a, 2n, s)) : {_ == Nat.mul(2n, Nat.mul(a, s)) : Nat}
  %Equal.sym(Nat, Nat.mul(a, 2n), Nat.mul(2n, a), Li.mul.flip(a, 2n)) : {Nat.mul(_, s) == Nat.mul(2n, Nat.mul(a, s)) : Nat}
  Equal.sym(Nat, Nat.mul(2n, Nat.mul(a, s)), Nat.mul(Nat.mul(2n, a), s), Li.mul.mul(2n, a, s))

def Clock(+a: Nat, +two: Nat) -> Nat:
  Nat.add(Nat.mul(a, Sl.Slice.size(two)), Nat.add(151n, Q.times2(5n, two)))

def Mid(+a: Nat, +two: Nat) -> Nat:
  Nat.add(Nat.mul(a, Half(two)), Nat.add(75n, Nat.mul(16n, two)))

def five(+two: Nat) -> {Q.times2(5n, two) == Nat.mul(32n, two) : Nat}:
  +e = {Li.E.d{Li.E.d{Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}}} : Li.E}
  %Li.ev.ex(e, [two]) : {_ == Nat.mul(32n, two) : Nat}
  Li.lineq([two], Li.E.ex(e), Li.Ex.mul{32n, Li.Ex.v{0n}}, {==})

def clock.odd(+a: Nat, +two: Nat) -> {Clock(a, two) == Q.bit(True{}, Mid(a, two)) : Nat}:
  +x = Nat.mul(a, Half(two))
  %Equal.sym(Nat, Q.times2(1n, Mid(a, two)), S.Two(Mid(a, two)), Pc.two.is(Mid(a, two))) : {Clock(a, two) == 1n+_ : Nat}
  %Equal.sym(Nat, Q.times2(5n, two), Nat.mul(32n, two), five(two)) : {Nat.add(Nat.mul(a, Sl.Slice.size(two)), Nat.add(151n, _)) == 1n+S.Two(Mid(a, two)) : Nat}
  %Equal.sym(Nat, Nat.mul(a, Sl.Slice.size(two)), Nat.mul(2n, x), Equal.trans(Nat, Nat.mul(a, Sl.Slice.size(two)), Nat.mul(a, Nat.mul(2n, Half(two))), Nat.mul(2n, x), Equal.cong(Nat, Nat, y => Nat.mul(a, y), Sl.Slice.size(two), Nat.mul(2n, Half(two)), size.half(two)), even.mul(a, Half(two)))) :
    {Nat.add(_, Nat.add(151n, Nat.mul(32n, two))) == 1n+S.Two(Mid(a, two)) : Nat}
  Li.lineq([x, two], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{151n}, Li.Ex.mul{32n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{75n}, Li.Ex.mul{16n, Li.Ex.v{1n}}}}}}, {==})

def clock.bit(+a: Nat, +two: Nat) -> {Us.Bit(Gr.U(Clock(a, two))) == True{} : Bool}:
  %Equal.sym(Nat, Clock(a, two), Q.bit(True{}, Mid(a, two)), clock.odd(a, two)) : {Us.Bit(Gr.U(_)) == True{} : Bool}
  %Equal.sym(Word(32n), N.from(32n, Q.bit(True{}, Mid(a, two))), WCon{True{}, N.from(31n, Mid(a, two))}, Q.from.bit(True{}, Mid(a, two), 31n)) : {Us.Bit(U32{_}) == True{} : Bool}
  {==}

def not.two(b: Bool, +j: U32, +o: {Us.Bit(j) == True{} : Bool}, +e: {U32.is_eq(2, j) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Tp.clash({True{} == False{} : Bool}, Equal.sym(Bool, False{}, True{}, (%Equal.sym(U32, 2, j, Us.u32.eq(2, j, e)) : {Us.Bit(_) == True{} : Bool}; o)))
    case False{}:
      {==}

def Slot() -> Sh.Exp:
  Ma.Add(Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Ma.Add(G.K(151), Ma.Shl(Sh.Exp.at{3, G.K(4)}, 5)))

def Slot.at(+n: U32, +two: Nat) -> U32:
  U32.add(U32.mul(n, U32.add(256, O.Left(Gr.U(two), 5n))), U32.add(151, O.Left(Gr.U(two), 5n)))

def slot.eval(+n: U32, +us: S.Vals(), +bs: Mm.Buffers, +two: Nat, +g: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) -> {Me.Exp.eval(Slot(), n, us, bs) == Some{Slot.at(n, two)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), n, us, bs), Some{U32.mul(n, U32.add(256, O.Left(Gr.U(two), 5n)))}, Sl.group.offset(n, us, bs, Gr.U(two), g)) :
    {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(Ma.Add(G.K(151), Ma.Shl(Sh.Exp.at{3, G.K(4)}, 5)), n, us, bs), b => Me.Bin.eval(Sh.Bin.add{}, a, b))) == Some{Slot.at(n, two)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Read(bs, 3, 4), Some{Gr.U(two)}, g) :
    {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +a => Me.Bin.eval(Sh.Bin.shl{}, a, 5)), b => Me.Bin.eval(Sh.Bin.add{}, 151, b)), b => Me.Bin.eval(Sh.Bin.add{}, U32.mul(n, U32.add(256, O.Left(Gr.U(two), 5n))), b)) == Some{Slot.at(n, two)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.shl{}, Gr.U(two), 5), Some{O.Left(Gr.U(two), 5n)}, W.shl(Gr.U(two), 5)) :
    {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(Sh.Bin.add{}, 151, b)), b => Me.Bin.eval(Sh.Bin.add{}, U32.mul(n, U32.add(256, O.Left(Gr.U(two), 5n))), b)) == Some{Slot.at(n, two)} : Maybe<&2, U32>}
  {==}

def slot.is(+n: U32, +two: Nat) -> {Slot.at(n, two) == Gr.U(Clock(U32.to_nat(n), two)) : U32}:
  +a = U32.to_nat(n)
  +z = Q.times2(5n, two)
  %Equal.sym(U32, U32.add(256, O.Left(Gr.U(two), 5n)), Gr.U(Sl.Slice.size(two)), Sl.size.word(two)) : {U32.add(U32.mul(n, _), U32.add(151, O.Left(Gr.U(two), 5n))) == Gr.U(Clock(a, two)) : U32}
  %Equal.sym(U32, O.Left(Gr.U(two), 5n), Gr.U(z), Fn.left(5n, two)) : {U32.add(U32.mul(n, Gr.U(Sl.Slice.size(two))), U32.add(151, _)) == Gr.U(Clock(a, two)) : U32}
  %Equal.sym(U32, U32.add(Gr.U(151n), Gr.U(z)), Gr.U(Nat.add(151n, z)), Gr.add.nat(151n, z)) : {U32.add(U32.mul(n, Gr.U(Sl.Slice.size(two))), _) == Gr.U(Clock(a, two)) : U32}
  %Equal.sym(U32, U32.mul(n, Gr.U(Sl.Slice.size(two))), Gr.U(Nat.mul(a, Sl.Slice.size(two))), (%Pc.u.to(n) : {U32.mul(_, Gr.U(Sl.Slice.size(two))) == Gr.U(Nat.mul(a, Sl.Slice.size(two))) : U32}; Fm.u32.mul(a, Sl.Slice.size(two), Na.to.fits(n)))) :
    {U32.add(_, Gr.U(Nat.add(151n, z))) == Gr.U(Clock(a, two)) : U32}
  Gr.add.nat(Nat.mul(a, Sl.Slice.size(two)), Nat.add(151n, z))

def slot.not(+n: U32, +two: Nat) -> {U32.is_eq(2, Slot.at(n, two)) == False{} : Bool}:
  not.two(U32.is_eq(2, Slot.at(n, two)), Slot.at(n, two), (%Equal.sym(U32, Slot.at(n, two), Gr.U(Clock(U32.to_nat(n), two)), slot.is(n, two)) : {Us.Bit(_) == True{} : Bool}; clock.bit(U32.to_nat(n), two)), {==})

# The parts of the first code
# ---------------------------

def Whole() -> Sh.Code:
  P.Rest(6n, Pa.Start())

# the lane takes part
def In() -> Sh.Code:
  S.First(Whole())

def Tick() -> Sh.Code:
  S.First(In())

def Clocks() -> Sh.Code:
  S.First(Tick())

def Knows() -> Sh.Code:
  P.Rest(1n, In())

def Starts() -> Sh.Code:
  P.Rest(3n, Knows())

def Resumes() -> Sh.Code:
  S.First(Starts())

def Reads() -> Sh.Code:
  P.Rest(1n, Starts())

def Three() -> Sh.Code:
  P.Rest(3n, Resumes())

def Takes() -> Sh.Exp:
  Ma.Lt(Sh.Exp.lane{}, G.V(G.Vars()))

def Advance() -> Sh.Exp:
  Ma.Xor(G.V(Pr.Peer.clock()), Ma.Join(G.V(Pr.Peer.parent_bit()), G.V(Pr.Peer.children())))

def whole.is() -> {Whole() == Sh.Code.if{Takes(), In(), Ma.End(), Ma.End()} : Sh.Code}:
  {==}

def in.is() -> {In() == Sh.Code.if{G.K(1), Tick(), Ma.End(), Knows()} : Sh.Code}:
  {==}

def tick.is() -> {Tick() == Sh.Code.if{G.V(G.On()), Clocks(), Ma.End(), Ma.End()} : Sh.Code}:
  {==}

def clocks.last() -> {P.Rest(15n, Clocks()) == Sh.Code.put{0, Slot(), Advance(), Ma.End()} : Sh.Code}:
  {==}

def knows.is() -> {Knows() == Sh.Code.set{G.Me(), Sh.Exp.lane{}, Sh.Code.set{G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Sh.Code.set{G.Turns(), Sh.Exp.at{0, G.K(2)}, Starts()}}} : Sh.Code}:
  {==}

def starts.is() -> {Starts() == Sh.Code.if{G.K(1), Resumes(), Ma.End(), Reads()} : Sh.Code}:
  {==}

def resumes.is() -> {Resumes() == Sh.Code.set{Ma.Run(), G.K(1), Sh.Code.set{Ma.Left(), G.V(G.Turns()), Sh.Code.set{Ma.Two(), Sh.Exp.at{3, G.K(4)}, Three()}}} : Sh.Code}:
  {==}

# these first steps only set variables
def Sets(j: Nat, c: Sh.Code) -> Bool:
  match j c:
    case 0n _:
      True{}
    case 1n+p Sh.Code.set{_, _, d}:
      Sets(p, d)
    case 1n+_ Sh.Code.end{}:
      False{}
    case 1n+_ Sh.Code.put{_, _, _, _}:
      False{}
    case 1n+_ Sh.Code.if{_, _, _, _}:
      False{}
    case 1n+_ Sh.Code.switch{_, _, _}:
      False{}
    case 1n+_ Sh.Code.case{_, _}:
      False{}

# so the buffers are as they were
def Dry(+z: Sh.Code, +n: U32, +fs: S.Vals(), +vs: S.Vals(), +m: Mm.Buffers, +s: Me.St) -> Data:
  Sigma<&2, &2, S.Vals(), us => K.P2(To.Kept(fs, vs, us), P.Ran(z, n, 0, 0, us, m, s))>

def dry(j: Nat, c: Sh.Code, +n: U32, +fs: S.Vals(), +vs: S.Vals(), +ws: S.Vals(), +m: Mm.Buffers, +s: Me.St, h: P.Ran(c, n, 0, 0, ws, m, s), +o: P.Yes(P.Walks(j, c, fs)), +t: P.Yes(Sets(j, c)), +g: To.Kept(fs, vs, ws)) -> Dry(P.Rest(j, c), n, fs, vs, m, s):
  match j c:
    case 0n _:
      (ws, (g, h))
    case 1n+(+p) Sh.Code.set{+u, +e, +d}:
      X.given(U32, Me.St, Dry(P.Rest(p, d), n, fs, vs, m, s), Me.Exp.eval(e, n, ws, m), x => Me.Code.run(d, n, 0, 0, Me.With(U32, ws, u, 0, x), m), s, h,
        x => _ => q => dry(p, d, n, fs, vs, Me.With(U32, ws, u, 0, x), m, s, q, K.and.r(To.Other(u, fs), P.Walks(p, d, fs), o), t, To.kept.set(fs, vs, ws, u, x, K.and.l(To.Other(u, fs), P.Walks(p, d, fs), o), g)))
    case 1n+(+p) Sh.Code.end{}:
      Tp.clash(Dry(P.Rest(1n+p, Sh.Code.end{}), n, fs, vs, m, s), Equal.sym(Bool, False{}, True{}, t))
    case 1n+(+p) Sh.Code.put{+a, +b, +e, +d}:
      Tp.clash(Dry(P.Rest(1n+p, Sh.Code.put{a, b, e, d}), n, fs, vs, m, s), Equal.sym(Bool, False{}, True{}, t))
    case 1n+(+p) Sh.Code.if{+a, +b, +e, +d}:
      Tp.clash(Dry(P.Rest(1n+p, Sh.Code.if{a, b, e, d}), n, fs, vs, m, s), Equal.sym(Bool, False{}, True{}, t))
    case 1n+(+p) Sh.Code.switch{+a, +b, +d}:
      Tp.clash(Dry(P.Rest(1n+p, Sh.Code.switch{a, b, d}), n, fs, vs, m, s), Equal.sym(Bool, False{}, True{}, t))
    case 1n+(+p) Sh.Code.case{+a, +b}:
      Tp.clash(Dry(P.Rest(1n+p, Sh.Code.case{a, b}), n, fs, vs, m, s), Equal.sym(Bool, False{}, True{}, t))

def First.vars() -> S.Vals():
  [Ma.Run(), G.Turns(), Ma.Left(), Ma.Two()]

def Read.vars() -> S.Vals():
  [G.Turns(), Ma.Left(), Ma.Two()]

def whole.walk() -> P.Yes(P.Walks(6n, Pa.Start(), First.vars())):
  {==}

def whole.sets() -> P.Yes(Sets(6n, Pa.Start())):
  {==}

def tick.leaves() -> P.Yes(To.Code.leaves(Tick(), Read.vars())):
  {==}

def clocks.walk() -> P.Yes(P.Walks(15n, Clocks(), Nil{})):
  {==}

def clocks.sets() -> P.Yes(Sets(15n, Clocks())):
  {==}

def three.leaves() -> P.Yes(To.Code.leaves(Three(), [Ma.Two(), Ma.Left()])):
  {==}

def reads.leaves() -> P.Yes(To.Code.leaves(Reads(), [Ma.Two(), Ma.Left()])):
  {==}

def start.stays() -> P.Yes(P.Stays(Pa.Start(), G.Stage(), [0, 1, 9])):
  {==}

# What the first code reads
# -------------------------

def Given(+bs: Mm.Buffers, +turns: U32, +two: Nat) -> Data:
  K.P2({Me.Read(bs, 0, 2) == Some{turns} : Maybe<&2, U32>}, {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>})

def apart.two(+j: U32, h: {U32.is_eq(2, j) == False{} : Bool}) -> {Wr.Apart(0, j, 0, 2) == True{} : Bool}:
  Equal.cong(Bool, Bool, b => Bool.not(b), U32.is_eq(2, j), False{}, h)

def given.write(+bs: Mm.Buffers, +cs: Mm.Buffers, +turns: U32, +two: Nat, +n: U32, +j: U32, +x: U32, +e: {Slot.at(n, two) == j : U32}, +w: {Me.Write(bs, 0, j, x) == Some{cs} : Maybe<&2, Mm.Buffers>}, g: Given(bs, turns, two)) -> Given(cs, turns, two):
  match g:
    case Tuple{a, b}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 2), Me.Read(bs, 0, 2), Some{turns}, Wr.other(bs, 0, j, x, cs, 0, 2, w, apart.two(j, (%e : {U32.is_eq(2, _) == False{} : Bool}; slot.not(n, two)))), a),
        Equal.trans(Maybe<&2, U32>, Me.Read(cs, 3, 4), Me.Read(bs, 3, 4), Some{Gr.U(two)}, Wr.other(bs, 0, j, x, cs, 3, 4, w, {==}), b))

def given.last(+us: S.Vals(), +bs: Mm.Buffers, +turns: U32, +two: Nat, +n: U32, +z: Me.St, +g: Given(bs, turns, two), +e3: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, h: P.Ran(Sh.Code.put{0, Slot(), Advance(), Ma.End()}, n, 0, 0, us, bs, z)) -> Given(T.St.buffers(z), turns, two):
  X.given(U32, Me.St, Given(T.St.buffers(z), turns, two), Me.Exp.eval(Slot(), n, us, bs), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(Advance(), n, us, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, 0, j, x), cs => Some{Me.St{us, cs}})), z, h,
    +j => p => q => X.given(U32, Me.St, Given(T.St.buffers(z), turns, two), Me.Exp.eval(Advance(), n, us, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, 0, j, x), cs => Some{Me.St{us, cs}}), z, q,
      +x => _ => q2 => X.given(Mm.Buffers, Me.St, Given(T.St.buffers(z), turns, two), Me.Write(bs, 0, j, x), cs => Some{Me.St{us, cs}}, z, q2,
        +cs => w => q3 => (%Tp.some.inj(Me.St, Me.St{us, cs}, z, q3) : Given(T.St.buffers(_), turns, two);
          given.write(bs, cs, turns, two, n, j, x, Tp.some.inj(U32, Slot.at(n, two), j, (%slot.eval(n, us, bs, two, e3) : {_ == Some{j} : Maybe<&2, U32>}; p)), w, g)))))

def given.three(+bs: Mm.Buffers, +turns: U32, +two: Nat, g: Given(bs, turns, two)) -> {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}:
  match g:
    case Tuple{_, b}:
      b

def given.two(+bs: Mm.Buffers, +turns: U32, +two: Nat, g: Given(bs, turns, two)) -> {Me.Read(bs, 0, 2) == Some{turns} : Maybe<&2, U32>}:
  match g:
    case Tuple{a, _}:
      a

def given.clock(+vs: S.Vals(), +bs: Mm.Buffers, +turns: U32, +two: Nat, +n: U32, +z: Me.St, +g: Given(bs, turns, two), h: Dry(P.Rest(15n, Clocks()), n, Nil{}, vs, bs, z)) -> Given(T.St.buffers(z), turns, two):
  match h:
    case Tuple{+us, Tuple{_, r}}:
      given.last(us, bs, turns, two, n, z, g, given.three(bs, turns, two, g), (%clocks.last() : P.Ran(_, n, 0, 0, us, bs, z); r))

def given.if(b: Bool, +vs: S.Vals(), +bs: Mm.Buffers, +turns: U32, +two: Nat, +n: U32, +z: Me.St, +g: Given(bs, turns, two), h: P.Ran(S.Arm(b, Clocks(), Ma.End()), n, 0, 0, vs, bs, z)) -> Given(T.St.buffers(z), turns, two):
  match b:
    case True{}:
      given.clock(vs, bs, turns, two, n, z, g, dry(15n, Clocks(), n, Nil{}, vs, vs, bs, z, h, clocks.walk(), clocks.sets(), Unit{}))
    case False{}:
      %Tp.some.inj(Me.St, Me.St{vs, bs}, z, h) : Given(T.St.buffers(_), turns, two)
      g

def given.tick(+vs: S.Vals(), +bs: Mm.Buffers, +turns: U32, +two: Nat, +n: U32, +z: Me.St, +g: Given(bs, turns, two), +h: P.Ran(Tick(), n, 0, 0, vs, bs, z)) -> Given(T.St.buffers(z), turns, two):
  +h1 = {(%tick.is() : P.Ran(_, n, 0, 0, vs, bs, z); h) : P.Ran(Sh.Code.if{G.V(G.On()), Clocks(), Ma.End(), Ma.End()}, n, 0, 0, vs, bs, z)}
  X.given(U32, Me.St, Given(T.St.buffers(z), turns, two), Me.At(U32, vs, G.On(), 0), x => L.End(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(Clocks(), n, 0, 0, vs, bs), Me.Code.run(Ma.End(), n, 0, 0, vs, bs))), z, h1,
    +x => _ => q => given.if(U32.is_ne(x, 0), vs, bs, turns, two, n, z, g, S.arm.of(U32.is_ne(x, 0), Clocks(), Ma.End(), n, vs, bs, z, q)))

# the variables have these numbers
def Numbers(+vs: S.Vals(), +turns: U32, +two: Nat) -> Data:
  K.P2(S.Held(vs, Ma.Two(), Gr.U(two)), S.Held(vs, Ma.Left(), turns))

def numbers.kept(+vs: S.Vals(), +ws: S.Vals(), +turns: U32, +two: Nat, k: S.Same(vs, ws), h: Numbers(vs, turns, two)) -> Numbers(ws, turns, two):
  match k h:
    case Tuple{a, Tuple{b, _}} Tuple{c, d}:
      (S.held.kept(vs, ws, Ma.Two(), Gr.U(two), a, c), S.held.kept(vs, ws, Ma.Left(), turns, b, d))

# there are the variables that are set
def Room(+vs: S.Vals()) -> Data:
  K.P2(S.Held(vs, Ma.Left(), 0), S.Held(vs, Ma.Two(), 0))

def resumed(+ws: S.Vals(), +cs: Mm.Buffers, +turns: U32, +two: Nat, +n: U32, +z: Me.St, +g3: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +ht: S.Held(ws, G.Turns(), turns), +hl: S.Held(ws, Ma.Left(), 0), +hw: S.Held(ws, Ma.Two(), 0), h: P.Ran(Resumes(), n, 0, 0, ws, cs, z)) -> Numbers(C.St.vs(z), turns, two):
  +w1 = Me.With(U32, ws, Ma.Run(), 0, 1)
  +t1 = S.held.other(ws, Ma.Run(), G.Turns(), turns, 1, {==}, ht)
  +l1 = S.held.other(ws, Ma.Run(), Ma.Left(), 0, 1, {==}, hl)
  +o1 = S.held.other(ws, Ma.Run(), Ma.Two(), 0, 1, {==}, hw)
  X.given(U32, Me.St, Numbers(C.St.vs(z), turns, two), Me.At(U32, w1, G.Turns(), 0), +x => Maybe.bind(&2, U32, Me.St, Me.Read(cs, 3, 4), y => Me.Code.run(Three(), n, 0, 0, Me.With(U32, Me.With(U32, w1, Ma.Left(), 0, x), Ma.Two(), 0, y), cs)), z,
    (%resumes.is() : P.Ran(_, n, 0, 0, ws, cs, z); h),
    +x => p => q => X.given(U32, Me.St, Numbers(C.St.vs(z), turns, two), Me.Read(cs, 3, 4), y => Me.Code.run(Three(), n, 0, 0, Me.With(U32, Me.With(U32, w1, Ma.Left(), 0, x), Ma.Two(), 0, y), cs), z, q,
      +y => p2 => q2 =>
        +w2 = Me.With(U32, w1, Ma.Left(), 0, x)
        +w3 = Me.With(U32, w2, Ma.Two(), 0, y)
        numbers.kept(w3, C.St.vs(z), turns, two, To.kept(Three(), n, 0, 0, [Ma.Two(), Ma.Left()], w3, w3, cs, z, q2, three.leaves(), To.kept.all([Ma.Two(), Ma.Left()], w3)),
          (S.held.eq(w3, Ma.Two(), y, Gr.U(two), S.held.one([y], 0, y, Gr.U(two), {==}, Equal.trans(Maybe<&2, U32>, Some{y}, Me.Read(cs, 3, 4), Some{Gr.U(two)}, Equal.sym(Maybe<&2, U32>, Me.Read(cs, 3, 4), Some{y}, p2), g3)), S.held.now(w2, Ma.Two(), 0, y, S.held.other(w1, Ma.Left(), Ma.Two(), 0, x, {==}, o1))),
            S.held.eq(w3, Ma.Left(), x, turns, S.held.one(w1, G.Turns(), x, turns, p, t1), S.held.other(w2, Ma.Two(), Ma.Left(), x, y, {==}, S.held.now(w1, Ma.Left(), 0, x, l1)))))))

def started(+ws: S.Vals(), +cs: Mm.Buffers, +turns: U32, +two: Nat, +n: U32, +z: Me.St, +g3: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +ht: S.Held(ws, G.Turns(), turns), +hl: S.Held(ws, Ma.Left(), 0), +hw: S.Held(ws, Ma.Two(), 0), h: P.Ran(Starts(), n, 0, 0, ws, cs, z)) -> Numbers(C.St.vs(z), turns, two):
  C.ran(Numbers(C.St.vs(z), turns, two), Me.Code.run(Resumes(), n, 0, 0, ws, cs), us => ds => Me.Code.run(Reads(), n, 0, 0, us, ds), z, (%starts.is() : P.Ran(_, n, 0, 0, ws, cs, z); h),
    +us => +ds => p => q => numbers.kept(us, C.St.vs(z), turns, two, To.kept(Reads(), n, 0, 0, [Ma.Two(), Ma.Left()], us, us, ds, z, q, reads.leaves(), To.kept.all([Ma.Two(), Ma.Left()], us)),
      resumed(ws, cs, turns, two, n, Me.St{us, ds}, g3, ht, hl, hw, p)))

def known(+ws: S.Vals(), +cs: Mm.Buffers, +turns: U32, +two: Nat, +n: U32, +z: Me.St, +g2: {Me.Read(cs, 0, 2) == Some{turns} : Maybe<&2, U32>}, +g3: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +ht: S.Held(ws, G.Turns(), 0), +hl: S.Held(ws, Ma.Left(), 0), +hw: S.Held(ws, Ma.Two(), 0),
  h: P.Ran(Knows(), n, 0, 0, ws, cs, z)) -> Numbers(C.St.vs(z), turns, two):
  +w1 = Me.With(U32, ws, G.Me(), 0, n)
  X.given(U32, Me.St, Numbers(C.St.vs(z), turns, two), Me.Exp.eval(Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), n, w1, cs), x => Maybe.bind(&2, U32, Me.St, Me.Read(cs, 0, 2), y => Me.Code.run(Starts(), n, 0, 0, Me.With(U32, Me.With(U32, w1, G.Base(), 0, x), G.Turns(), 0, y), cs)), z,
    (%knows.is() : P.Ran(_, n, 0, 0, ws, cs, z); h),
    +x => _ => q => X.given(U32, Me.St, Numbers(C.St.vs(z), turns, two), Me.Read(cs, 0, 2), y => Me.Code.run(Starts(), n, 0, 0, Me.With(U32, Me.With(U32, w1, G.Base(), 0, x), G.Turns(), 0, y), cs), z, q,
      +y => p2 => q2 =>
        +w2 = Me.With(U32, w1, G.Base(), 0, x)
        +w3 = Me.With(U32, w2, G.Turns(), 0, y)
        +ey = {S.held.one([y], 0, y, turns, {==}, Equal.trans(Maybe<&2, U32>, Some{y}, Me.Read(cs, 0, 2), Some{turns}, Equal.sym(Maybe<&2, U32>, Me.Read(cs, 0, 2), Some{y}, p2), g2)) : {y == turns : U32}}
        started(w3, cs, turns, two, n, z, g3,
          S.held.eq(w3, G.Turns(), y, turns, ey, S.held.now(w2, G.Turns(), 0, y, S.held.other(w1, G.Base(), G.Turns(), 0, x, {==}, S.held.other(ws, G.Me(), G.Turns(), 0, n, {==}, ht)))),
          S.held.other(w2, G.Turns(), Ma.Left(), 0, y, {==}, S.held.other(w1, G.Base(), Ma.Left(), 0, x, {==}, S.held.other(ws, G.Me(), Ma.Left(), 0, n, {==}, hl))),
          S.held.other(w2, G.Turns(), Ma.Two(), 0, y, {==}, S.held.other(w1, G.Base(), Ma.Two(), 0, x, {==}, S.held.other(ws, G.Me(), Ma.Two(), 0, n, {==}, hw))), q2)))

def in.of(+us: S.Vals(), +ws: S.Vals(), +cs: Mm.Buffers, +turns: U32, +two: Nat, +n: U32, +z: Me.St, +ht: S.Held(us, G.Turns(), 0), +hl: S.Held(us, Ma.Left(), 0), +hw: S.Held(us, Ma.Two(), 0), g: Given(cs, turns, two), k: To.Kept(Read.vars(), us, ws), h: P.Ran(Knows(), n, 0, 0, ws, cs, z)) -> Numbers(C.St.vs(z), turns, two):
  match g k:
    case Tuple{+g2, +g3} Tuple{a, Tuple{b, Tuple{c, _}}}:
      known(ws, cs, turns, two, n, z, g2, g3, S.held.kept(us, ws, G.Turns(), 0, a, ht), S.held.kept(us, ws, Ma.Left(), 0, b, hl), S.held.kept(us, ws, Ma.Two(), 0, c, hw), h)

def in(+us: S.Vals(), +bs: Mm.Buffers, +turns: U32, +two: Nat, +n: U32, +z: Me.St, +g: Given(bs, turns, two), +ht: S.Held(us, G.Turns(), 0), +hl: S.Held(us, Ma.Left(), 0), +hw: S.Held(us, Ma.Two(), 0), h: P.Ran(In(), n, 0, 0, us, bs, z)) -> Numbers(C.St.vs(z), turns, two):
  C.ran(Numbers(C.St.vs(z), turns, two), Me.Code.run(Tick(), n, 0, 0, us, bs), ws => cs => Me.Code.run(Knows(), n, 0, 0, ws, cs), z, (%in.is() : P.Ran(_, n, 0, 0, us, bs, z); h),
    +ws => +cs => +p => q => in.of(us, ws, cs, turns, two, n, z, ht, hl, hw, given.tick(us, bs, turns, two, n, Me.St{ws, cs}, g, p), To.kept(Tick(), n, 0, 0, Read.vars(), us, us, bs, Me.St{ws, cs}, p, tick.leaves(), To.kept.all(Read.vars(), us)), q))

# the lane takes no part, or it knows its numbers
def Begun(+ws: S.Vals(), +turns: U32, +two: Nat) -> Data:
  Either<&2, &2, S.Held(ws, Ma.Run(), 0), Numbers(ws, turns, two)>

def begun.if(b: Bool, +us: S.Vals(), +bs: Mm.Buffers, +turns: U32, +two: Nat, +n: U32, +z: Me.St, +g: Given(bs, turns, two), +hr: S.Held(us, Ma.Run(), 0), +ht: S.Held(us, G.Turns(), 0), +hl: S.Held(us, Ma.Left(), 0), +hw: S.Held(us, Ma.Two(), 0), h: P.Ran(S.Arm(b, In(), Ma.End()), n, 0, 0, us, bs, z)) -> Begun(C.St.vs(z), turns, two):
  match b:
    case True{}:
      Inr{in(us, bs, turns, two, n, z, g, ht, hl, hw, h)}
    case False{}:
      Inl{(%Tp.some.inj(Me.St, Me.St{us, bs}, z, h) : S.Held(C.St.vs(_), Ma.Run(), 0); hr)}

def begun.at(+us: S.Vals(), +bs: Mm.Buffers, +turns: U32, +two: Nat, +n: U32, +z: Me.St, +g: Given(bs, turns, two), +hr: S.Held(us, Ma.Run(), 0), +ht: S.Held(us, G.Turns(), 0), +hl: S.Held(us, Ma.Left(), 0), +hw: S.Held(us, Ma.Two(), 0), h: P.Ran(Whole(), n, 0, 0, us, bs, z)) -> Begun(C.St.vs(z), turns, two):
  X.given(U32, Me.St, Begun(C.St.vs(z), turns, two), Me.Exp.eval(Takes(), n, us, bs), x => L.End(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(In(), n, 0, 0, us, bs), Me.Code.run(Ma.End(), n, 0, 0, us, bs))), z, (%whole.is() : P.Ran(_, n, 0, 0, us, bs, z); h),
    +x => _ => q => begun.if(U32.is_ne(x, 0), us, bs, turns, two, n, z, g, hr, ht, hl, hw, S.arm.of(U32.is_ne(x, 0), In(), Ma.End(), n, us, bs, z, q)))

def Vars(+w: U32, +size: U32) -> S.Vals():
  T.Vars(G.Group.shader(), w, size)

def begun.of(+w: U32, +size: U32, +bs: Mm.Buffers, +turns: U32, +two: Nat, +n: U32, +z: Me.St, +g: Given(bs, turns, two), h: Dry(Whole(), n, First.vars(), Vars(w, size), bs, z)) -> Begun(C.St.vs(z), turns, two):
  match h:
    case Tuple{+us, Tuple{Tuple{a, Tuple{b, Tuple{c, Tuple{d, _}}}}, r}}:
      begun.at(us, bs, turns, two, n, z, g, S.held.kept(Vars(w, size), us, Ma.Run(), 0, a, {==}), S.held.kept(Vars(w, size), us, G.Turns(), 0, b, {==}), S.held.kept(Vars(w, size), us, Ma.Left(), 0, c, {==}), S.held.kept(Vars(w, size), us, Ma.Two(), 0, d, {==}), r)

# How many passes are enough then
# -------------------------------

def mem.three(+x: U32, c: Bool, h: P.Yes(P.Mem(x, [0, 1, 9])), +ec: {U32.is_eq(x, 0) == c : Bool}) -> Either<&2, &2, {x == 0 : U32}, Either<&2, &2, {x == 1 : U32}, {x == 9 : U32}>>:
  match c:
    case True{}:
      Inl{Us.u32.eq(x, 0, ec)}
    case False{}:
      Inr{S.mem.two(x, 1, 9, U32.is_eq(x, 1), U32.is_eq(x, 9), {==}, {==}, (%ec : P.Yes(Bool.or(_, P.Mem(x, [1, 9]))); h))}

def Stage(+ws: S.Vals()) -> Data:
  Sigma<&2, &2, U32, x => K.P2(S.Held(ws, G.Stage(), x), Either<&2, &2, {x == 0 : U32}, Either<&2, &2, {x == 1 : U32}, {x == 9 : U32}>>)>

def stage.of(+ws: S.Vals(), m: Maybe<&2, U32>, +e: {Me.At(U32, ws, G.Stage(), 0) == m : Maybe<&2, U32>}, h: P.Yes(P.Among([0, 1, 9], m))) -> Stage(ws):
  match m:
    case None{}:
      Tp.clash(Stage(ws), Equal.sym(Bool, False{}, True{}, h))
    case Some{+x}:
      (x, (e, mem.three(x, U32.is_eq(x, 0), h, {==})))

# also the first code sets Late.var to nothing else
def start.late() -> P.Yes(P.Stays(Pa.Start(), G.Late.var(), [0, 1, 2])):
  {==}

def enough.look(+q: Nat, +d: Nat, +two: Nat, +k: Nat, +s: Nat, +lo: Li.Le(1n, s), +ed: {d == S.Two(two) : Nat}, le: Li.Le(Nat.add(q, Nat.add(16n, d)), k)) -> Li.Le(Pe.Len(Nat.add(2n, q), two), Nat.add(k, s)):
  Li.lin([q, two, k, s], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.k{1n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, {==},
    ((%ed : Li.Le(Nat.add(q, Nat.add(16n, _)), k); le), (lo, {==})))

def enough.turn(+q: Nat, +d: Nat, +two: Nat, +k: Nat, +ed: {d == S.Two(two) : Nat}, le: Li.Le(Nat.add(q, Nat.add(16n, d)), k)) -> Li.Le(S.Rounds(Nat.add(2n, q), two), k):
  Li.lin([q, two, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}, Li.Ex.v{2n}, {==},
    ((%ed : Li.Le(Nat.add(q, Nat.add(16n, _)), k); le), {==}))

def phase(+ws: S.Vals(), +turns: U32, +two: Nat, +k: Nat, +le: Li.Le(Pa.Most(turns, two), k), h: Stage(ws)) -> S.Phase(k, ws, two, Nat.add(2n, U32.to_nat(turns))):
  match h:
    case Tuple{+x, Tuple{+hx, Inl{+e}}}:
      Inr{Inr{Inl{(S.held.eq(ws, G.Stage(), x, 0, e, hx), enough.turn(U32.to_nat(turns), Nat.double(two), two, k, Pc.two.is(two), le))}}}
    case Tuple{+x, Tuple{+hx, Inr{Inl{+e}}}}:
      Inl{(1n, (S.held.eq(ws, G.Stage(), x, 1, e, hx), (({==}, {==}), enough.look(U32.to_nat(turns), Nat.double(two), two, k, 1n, {==}, Pc.two.is(two), le))))}
    case Tuple{+x, Tuple{+hx, Inr{Inr{+e}}}}:
      Inl{(9n, (S.held.eq(ws, G.Stage(), x, 9, e, hx), (({==}, {==}), enough.look(U32.to_nat(turns), Nat.double(two), two, k, 9n, {==}, Pc.two.is(two), le))))}

def goes(+ws: S.Vals(), +turns: U32, +two: Nat, +k: Nat, +le: Li.Le(Pa.Most(turns, two), k), +st: Stage(ws), lt: S.May(ws), b: Begun(ws, turns, two)) -> S.Goes(k, ws, two):
  match b:
    case Inl{h}:
      Inl{h}
    case Inr{Tuple{ht, hl}}:
      Inr{(ht, (turns, (hl, Inl{(lt, phase(ws, turns, two, k, le, st))})))}

def two.fits(+two: Nat, +size: U32, +le: Li.Le(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), U32.to_nat(size))) -> Pc.Fits(Nat.add(8n, S.Two(two))):
  N.fits.le(Nu.n32(), Nat.add(8n, S.Two(two)), U32.to_nat(size),
    Li.lin([two, U32.to_nat(size)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}}, Li.Ex.k{64n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{8n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (le, {==})), Na.to.fits(size))

# W8
def ends() -> Pa.Ends.law():
  +n => +w => +size => +turns => +two => +k => +bs => +vs => +ds => r2 => r3 => +sz => +le => +h => fine =>
    +begun = begun.of(w, size, bs, turns, two, n, Me.St{vs, ds}, (r2, r3), dry(6n, Pa.Start(), n, First.vars(), Vars(w, size), Vars(w, size), bs, Me.St{vs, ds}, h, whole.walk(), whole.sets(), To.kept.all(First.vars(), Vars(w, size))))
    +st = stage.of(vs, Me.At(U32, vs, G.Stage(), 0), {==}, P.stays(Pa.Start(), n, 0, 0, G.Stage(), [0, 1, 9], Vars(w, size), bs, Me.St{vs, ds}, h, start.stays(), {==}))
    +lt = P.stays(Pa.Start(), n, 0, 0, G.Late.var(), [0, 1, 2], Vars(w, size), bs, Me.St{vs, ds}, h, start.late(), {==})
    Pe.ends(k, n, vs, ds, two, two.fits(two, size, sz), fine, goes(vs, turns, two, k, le, st, lt, begun))
