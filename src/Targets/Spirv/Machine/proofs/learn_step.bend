# The first lane walks down its stack: one frame
# ==============================================
#
# Learn of ../group.bend. Stack says which frames are there, from the address cl and the word ch on, and which of them are forks. LEMMA step: one step of the walk goes to the next frame. The first time (J is 0) it counts the
# forks in KF, the second time it counts them down, and those with a number below 24 become entries: two words of the memory (Noted).

import Base
import ../../../../Shared/proofs/u32.bend as Us
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/order.bend as Or
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./floats/numbers.bend as Fn
import ./floats/mul.bend as Fm
import ./operand.bend as O
import ./words.bend as Wo
import ./writes.bend as W
import ./stores.bend as St
import ./lets.bend as Le
import ./passes_step.bend as Ps
import ./passes_count.bend as Pc
import ./park_words.bend as Pw
import ./park_pass.bend as Pp
import ./passes_code.bend as P
import ./park_kept.bend as Pt
import ./park_twin.bend as Tw
import ./park_rows.bend as Pr
import ./park_out.bend as Po
import ./park_back.bend as Bk
import ./park_round.bend as Ro
import ./sure.bend as Su
import ./park_show.bend as Sw
import ./park_turn.bend as Tu
import ./park_among.bend as Am

def Vals() -> Data:
  List<&2, U32>

def MU() -> Data:
  Maybe<&2, U32>

# The stack
# ---------

# p: its address is 8 * p; h: its high word; fork: whether its function is a call beside
type Frame is Data:
  Frame{p: Nat, h: U32, fork: Bool}

def Frames() -> Data:
  List<&2, Frame>

# the lane goes on to this frame: it is one, and not the bottom one
def On(+cl: U32, +ch: U32) -> Data:
  K.P2({Me.Bin.eval(Sh.Bin.shr{}, ch, 7) == Some{12} : MU()}, {U32.is_eq(cl, 16) == False{} : Bool})

def Off(+cl: U32, +ch: U32) -> Data:
  Sigma<&2, &2, U32, y => K.P2({Me.Bin.eval(Sh.Bin.shr{}, ch, 7) == Some{y} : MU()}, {U32.and(Me.Bit(U32.is_eq(y, 12)), Me.Bit(U32.is_ne(cl, 16))) == 0 : U32})>

def Byte(+p: Nat) -> U32:
  Gr.U(Nat.mul(8n, p))

# the word i of the frame
def At(+p: Nat, +i: Nat) -> U32:
  Gr.U(Nat.add(Pw.Note0(p), i))

# the words of a frame that the walk reads: whether it is a fork, and the frame below it (l and k)
def Reads(+p: Nat, +fork: Bool, +l: U32, +k: U32, +v: Mm.Buffers) -> Data:
  K.P2(Sigma<&2, &2, U32, f => K.P2({Me.Read(v, 1, At(p, 1n)) == Some{f} : MU()}, {U32.and(f, 1) == Me.Bit(fork) : U32})>, K.P2({Me.Read(v, 1, At(p, 2n)) == Some{l} : MU()}, {Me.Read(v, 1, At(p, 3n)) == Some{k} : MU()}))

# the frames from the address cl and the word ch on. The words of the entries (r to r + 48) are in none of them
def Stack(fs: Frames(), +cl: U32, +ch: U32, +r: Nat, +v: Mm.Buffers) -> Data:
  match fs:
    case Nil{}:
      Off(cl, ch)
    case Con{Frame{+p, +h, +b}, rest}:
      K.P2(K.P2(K.P2({cl == Byte(p) : U32}, {ch == h : U32}), On(cl, ch)), K.P2(K.P2(K.P2(Pc.Fits(Nat.mul(8n, p)), Pc.Fits(Nat.add(Pw.Note0(p), 4n))), Either<&2, &2, Li.Le(Nat.add(Pw.Note0(p), 4n), r), Li.Le(Nat.add(r, 48n), Pw.Note0(p))>),
        Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, k => K.P2(Reads(p, b, l, k, v), Stack(rest, l, k, r, v))>>))

# The text
# --------

def More() -> Sh.Exp:
  Ma.And(Ma.Eq(Ma.Shr(G.V(G.CH()), 7), G.K(12)), Ma.Ne(G.V(G.CL()), G.K(16)))

def Down() -> Sh.Code:
  Ma.Let(G.T2(), Ma.Add(Ma.Shr(G.V(G.CL()), 2), G.K(2)), Ma.Let(G.CL(), Sh.Exp.at{1, G.V(G.T2())}, Ma.Let(G.CH(), Sh.Exp.at{1, Ma.Add(G.V(G.T2()), G.K(1))}, Ma.End())))

def Spot() -> Sh.Exp:
  Ma.Sub(Ma.Add(Ma.Shr(G.Reg(G.Reg.base()), 2), Ma.Shl(G.V(G.KF()), 1)), G.K(1918))

def Notes() -> Sh.Code:
  Ma.Let(G.U0(), Spot(), Ma.Put(1, G.V(G.U0()), G.V(G.CL()), Ma.Put(1, Ma.Add(G.V(G.U0()), G.K(1)), G.V(G.CH()), Ma.Let(G.Ent(), Ma.Add(G.V(G.Ent()), G.K(1)), Ma.End()))))

def Downs() -> Sh.Code:
  Ma.Let(G.KF(), Ma.Sub(G.V(G.KF()), G.K(1)), G.When(Ma.Lt(G.V(G.KF()), G.K(24)), Notes()))

def Ups() -> Sh.Code:
  Ma.Let(G.KF(), Ma.Add(G.V(G.KF()), G.K(1)), Ma.End())

def Fork() -> Sh.Exp:
  Ma.And(Sh.Exp.at{1, Ma.Add(Ma.Shr(G.V(G.CL()), 2), G.K(1))}, G.K(1))

def Marks() -> Sh.Code:
  Sh.Code.if{G.V(G.J()), Downs(), Ups(), Ma.End()}

def step.is() -> {G.Learn.step() == G.When(More(), Sh.Code.if{Sh.Exp.k{1}, G.When(Fork(), Marks()), Ma.End(), Down()}) : Sh.Code}:
  {==}

# The questions
# -------------

def more.on(+n: U32, +vs: Vals(), +v: Mm.Buffers, +cl: U32, +ch: U32, +h1: Ps.Held(vs, G.CL(), cl), +h2: Ps.Held(vs, G.CH(), ch), o: On(cl, ch)) -> {Me.Exp.eval(More(), n, vs, v) == Some{1} : MU()}:
  (e, ne) = o
  Pw.op(Sh.Bin.and{}, Ma.Eq(Ma.Shr(G.V(G.CH()), 7), G.K(12)), Ma.Ne(G.V(G.CL()), G.K(16)), n, vs, v, 1, 1, 1, Pw.op(Sh.Bin.eq{}, Ma.Shr(G.V(G.CH()), 7), G.K(12), n, vs, v, 12, 12, 1, Pw.op(Sh.Bin.shr{}, G.V(G.CH()), G.K(7), n, vs, v, ch, 7, 12, h2, {==}, e), {==}, {==}),
    Pw.op(Sh.Bin.ne{}, G.V(G.CL()), G.K(16), n, vs, v, cl, 16, 1, h1, {==}, (%Equal.sym(Bool, U32.is_eq(cl, 16), False{}, ne) : {Some{Me.Bit(Bool.not(_))} == Some{1} : MU()}; {==})), {==})

def more.off(+n: U32, +vs: Vals(), +v: Mm.Buffers, +cl: U32, +ch: U32, +h1: Ps.Held(vs, G.CL(), cl), +h2: Ps.Held(vs, G.CH(), ch), o: Off(cl, ch)) -> {Me.Exp.eval(More(), n, vs, v) == Some{0} : MU()}:
  (+y, (e, z)) = o
  +a = Me.Bit(U32.is_eq(y, 12))
  +b = Me.Bit(U32.is_ne(cl, 16))
  Pw.op(Sh.Bin.and{}, Ma.Eq(Ma.Shr(G.V(G.CH()), 7), G.K(12)), Ma.Ne(G.V(G.CL()), G.K(16)), n, vs, v, a, b, 0, Pw.op(Sh.Bin.eq{}, Ma.Shr(G.V(G.CH()), 7), G.K(12), n, vs, v, y, 12, a, Pw.op(Sh.Bin.shr{}, G.V(G.CH()), G.K(7), n, vs, v, ch, 7, y, h2, {==}, e), {==}, {==}),
    Pw.op(Sh.Bin.ne{}, G.V(G.CL()), G.K(16), n, vs, v, cl, 16, b, h1, {==}, {==}), (%Equal.sym(U32, U32.and(a, b), 0, z) : {Some{_} == Some{0} : MU()}; {==}))

# the address of the word i of the frame at CL
def word.at(+n: U32, +vs: Vals(), +v: Mm.Buffers, +p: Nat, +i: Nat, +h: Ps.Held(vs, G.CL(), Byte(p)), +f: Pc.Fits(Nat.mul(8n, p))) -> {Me.Exp.eval(Ma.Add(Ma.Shr(G.V(G.CL()), 2), G.K(Gr.U(i))), n, vs, v) == Some{At(p, i)} : MU()}:
  Pw.op(Sh.Bin.add{}, Ma.Shr(G.V(G.CL()), 2), G.K(Gr.U(i)), n, vs, v, Gr.U(Pw.Note0(p)), Gr.U(i), At(p, i), Pw.op(Sh.Bin.shr{}, G.V(G.CL()), G.K(2), n, vs, v, Byte(p), 2, Gr.U(Pw.Note0(p)), h, {==}, Pw.quarter(p, f)), {==}, Pw.sum(Pw.Note0(p), i))

def fork.at(+n: U32, +vs: Vals(), +v: Mm.Buffers, +p: Nat, +b: Bool, +h: Ps.Held(vs, G.CL(), Byte(p)), +f: Pc.Fits(Nat.mul(8n, p)), r: Sigma<&2, &2, U32, x => K.P2({Me.Read(v, 1, At(p, 1n)) == Some{x} : MU()}, {U32.and(x, 1) == Me.Bit(b) : U32})>) -> {Me.Exp.eval(Fork(), n, vs, v) == Some{Me.Bit(b)} : MU()}:
  (+x, (+e, +a)) = r
  Pw.op(Sh.Bin.and{}, Sh.Exp.at{1, Ma.Add(Ma.Shr(G.V(G.CL()), 2), G.K(1))}, G.K(1), n, vs, v, x, 1, Me.Bit(b), Pr.word(Ma.Add(Ma.Shr(G.V(G.CL()), 2), G.K(1)), n, vs, v, 1, At(p, 1n), x, word.at(n, vs, v, p, 1n, h, f), e), {==},
    Equal.cong(U32, MU(), z => Some{z}, U32.and(x, 1), Me.Bit(b), a))

def one.more(+x: Nat) -> {Me.Bin.eval(Sh.Bin.add{}, Gr.U(x), 1) == Some{Gr.U(1n+x)} : MU()}:
  %K.add.comm(x, 1n) : {Me.Bin.eval(Sh.Bin.add{}, Gr.U(x), 1) == Some{Gr.U(_)} : MU()}
  Pw.sum(x, 1n)

def third(+p: Nat) -> {U32.add(At(p, 2n), 1) == At(p, 3n) : U32}:
  %K.add.assoc(Pw.Note0(p), 2n, 1n) : {U32.add(At(p, 2n), 1) == Gr.U(_) : U32}
  Gr.add.nat(Nat.add(Pw.Note0(p), 2n), 1n)

# Down to the next frame
# ----------------------

def Lower(+p: Nat, +l: U32, +k: U32, +vs: Vals()) -> Vals():
  Me.With(U32, Me.With(U32, Me.With(U32, vs, G.T2(), 0, At(p, 2n)), G.CL(), 0, l), G.CH(), 0, k)

def held.new(+vs: Vals(), +i: U32, +x: U32, +r: Le.Room(vs), +o: Le.Yes(Le.Ok(i))) -> Ps.Held(Me.With(U32, vs, i, 0, x), i, x):
  Le.with.same(vs, i, 0, x, Le.there(vs, i, r, o))

def room.set(+vs: Vals(), +i: U32, +x: U32, r: Le.Room(vs)) -> Le.Room(Me.With(U32, vs, i, 0, x)):
  Le.room.puts([Le.Known{i, x}], vs, r)

def down(+n: U32, +vs: Vals(), +v: Mm.Buffers, +p: Nat, +l: U32, +k: U32, +rv: Le.Room(vs), +h: Ps.Held(vs, G.CL(), Byte(p)), +f: Pc.Fits(Nat.mul(8n, p)), +rl: {Me.Read(v, 1, At(p, 2n)) == Some{l} : MU()}, +rk: {Me.Read(v, 1, At(p, 3n)) == Some{k} : MU()}) ->
  {Me.Code.run(Down(), n, 0, 0, vs, v) == Some{Me.St{Lower(p, l, k, vs), v}} : Maybe<&2, Me.St>}:
  +a = At(p, 2n)
  +v1 = Me.With(U32, vs, G.T2(), 0, a)
  +v2 = Me.With(U32, v1, G.CL(), 0, l)
  +c3 = Ma.Let(G.CH(), Sh.Exp.at{1, Ma.Add(G.V(G.T2()), G.K(1))}, Ma.End())
  +c2 = Ma.Let(G.CL(), Sh.Exp.at{1, G.V(G.T2())}, c3)
  +t1 = {held.new(vs, G.T2(), a, rv, {==}) : Ps.Held(v1, G.T2(), a)}
  +t2 = {Ps.held.other(v1, G.CL(), G.T2(), a, l, {==}, t1) : Ps.Held(v2, G.T2(), a)}
  +e3 = {(%third(p) : {Me.Bin.eval(Sh.Bin.add{}, a, 1) == Some{_} : MU()}; {==}) : {Me.Bin.eval(Sh.Bin.add{}, a, 1) == Some{At(p, 3n)} : MU()}}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Down(), n, 0, 0, vs, v), Me.Code.run(c2, n, 0, 0, v1, v), Some{Me.St{Lower(p, l, k, vs), v}}, Tu.set.of(G.T2(), Ma.Add(Ma.Shr(G.V(G.CL()), 2), G.K(2)), c2, n, vs, v, a, word.at(n, vs, v, p, 2n, h, f)),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c2, n, 0, 0, v1, v), Me.Code.run(c3, n, 0, 0, v2, v), Some{Me.St{Lower(p, l, k, vs), v}}, Tu.set.of(G.CL(), Sh.Exp.at{1, G.V(G.T2())}, c3, n, v1, v, l, Pr.word(G.V(G.T2()), n, v1, v, 1, a, l, t1, rl)),
      Tu.set.of(G.CH(), Sh.Exp.at{1, Ma.Add(G.V(G.T2()), G.K(1))}, Ma.End(), n, v2, v, k, Pr.word(Ma.Add(G.V(G.T2()), G.K(1)), n, v2, v, 1, At(p, 3n), k, Pw.op(Sh.Bin.add{}, G.V(G.T2()), G.K(1), n, v2, v, a, 1, At(p, 3n), t2, {==}, e3), rk))))

# The entry c
# -----------

# where the frames of the entries are: b is the base of the lane, r the first of these words
def Ground(+b: Nat, +r: Nat, +v: Mm.Buffers) -> Data:
  K.P2(K.P2(Pc.Fits(Nat.mul(8n, b)), {Pw.Note0(b) == Nat.add(r, 1918n) : Nat}), K.P2({Me.Read(v, 0, 54) == Some{Gr.U(Nat.mul(8n, b))} : MU()}, Pw.Room(v, 1, Nat.add(r, 48n))))

def Slot(+r: Nat, +c: Nat) -> Nat:
  Nat.add(r, Ps.Two(c))

def Noted(+r: Nat, +c: Nat, +cl: U32, +ch: U32, +v: Mm.Buffers) -> Mm.Buffers:
  St.Do(St.Do(v, 1, Gr.U(Slot(r, c)), cl), 1, Gr.U(1n+Slot(r, c)), ch)

def spot.sum(+x: U32, +y: U32) -> {U32.sub(U32.add(U32.add(x, 1918), y), 1918) == U32.add(x, y) : U32}:
  Gr.eq(Nil{}, [x, y, 1918], Gr.G.s{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{2n}}, Gr.G.v{1n}}, Gr.G.v{2n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, {==})

def spot.at(+n: U32, +vs: Vals(), +v: Mm.Buffers, +b: Nat, +r: Nat, +c: Nat, +hc: Ps.Held(vs, G.KF(), Gr.U(c)), g: Ground(b, r, v)) -> {Me.Exp.eval(Spot(), n, vs, v) == Some{Gr.U(Slot(r, c))} : MU()}:
  ((+fb, +er), (+hb, _)) = g
  +s = Ma.Shr(G.Reg(G.Reg.base()), 2)
  +x = Gr.U(Pw.Note0(b))
  +y = Gr.U(Ps.Two(c))
  +ex = {(%Equal.sym(Nat, Pw.Note0(b), Nat.add(r, 1918n), er) : {Gr.U(_) == U32.add(Gr.U(r), 1918) : U32}; Equal.sym(U32, U32.add(Gr.U(r), 1918), Gr.U(Nat.add(r, 1918n)), Gr.add.nat(r, 1918n))) : {x == U32.add(Gr.U(r), 1918) : U32}}
  +ez = {(%Equal.sym(U32, x, U32.add(Gr.U(r), 1918), ex) : {U32.sub(U32.add(_, y), 1918) == Gr.U(Slot(r, c)) : U32}; Equal.trans(U32, U32.sub(U32.add(U32.add(Gr.U(r), 1918), y), 1918), U32.add(Gr.U(r), y), Gr.U(Slot(r, c)), spot.sum(Gr.U(r), y), Gr.add.nat(r, Ps.Two(c)))) : {U32.sub(U32.add(x, y), 1918) == Gr.U(Slot(r, c)) : U32}}
  Pw.op(Sh.Bin.sub{}, Ma.Add(s, Ma.Shl(G.V(G.KF()), 1)), G.K(1918), n, vs, v, U32.add(x, y), 1918, Gr.U(Slot(r, c)),
    Pw.op(Sh.Bin.add{}, s, Ma.Shl(G.V(G.KF()), 1), n, vs, v, x, y, U32.add(x, y), Pw.op(Sh.Bin.shr{}, G.Reg(G.Reg.base()), G.K(2), n, vs, v, Gr.U(Nat.mul(8n, b)), 2, x, Pr.word(G.K(54), n, vs, v, 0, 54, Gr.U(Nat.mul(8n, b)), {==}, hb), {==}, Pw.quarter(b, fb)),
      Pw.op(Sh.Bin.shl{}, G.V(G.KF()), G.K(1), n, vs, v, Gr.U(c), 1, y, hc, {==}, Pw.twice(c)), {==}), {==}, Equal.cong(U32, MU(), z => Some{z}, U32.sub(U32.add(x, y), 1918), Gr.U(Slot(r, c)), ez))

def Entered(+r: Nat, +c: Nat, +e: Nat, +vs: Vals()) -> Vals():
  Me.With(U32, Me.With(U32, vs, G.U0(), 0, Gr.U(Slot(r, c))), G.Ent(), 0, Gr.U(1n+e))

def slot.lt(+r: Nat, +c: Nat, lt: Li.Le(1n+c, 24n)) -> Li.Le(2n+Slot(r, c), Nat.add(r, 48n)):
  Li.lin([r, c], [Li.Hy{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{24n}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{48n}}, {==}, (lt, {==}))

def ground.room(+b: Nat, +r: Nat, +v: Mm.Buffers, g: Ground(b, r, v)) -> Pw.Room(v, 1, Nat.add(r, 48n)):
  (_, (_, x)) = g
  x

def slot.in(+b: Nat, +r: Nat, +c: Nat, +v: Mm.Buffers, +g: Ground(b, r, v), +lt: Li.Le(1n+c, 24n)) -> K.P2(W.In(v, 1, Gr.U(Slot(r, c))), W.In(v, 1, Gr.U(1n+Slot(r, c)))):
  +t = Nat.add(r, 48n)
  +l2 = {slot.lt(r, c, lt) : Li.Le(2n+Slot(r, c), t)}
  (Pw.room.in(v, 1, t, ground.room(b, r, v, g), Slot(r, c), K.lt.weak(1n+Slot(r, c), t, K.le.lt(1n+Slot(r, c), t, l2))), Pw.room.in(v, 1, t, ground.room(b, r, v, g), 1n+Slot(r, c), l2))

def notes(+n: U32, +vs: Vals(), +v: Mm.Buffers, +b: Nat, +r: Nat, +c: Nat, +e: Nat, +cl: U32, +ch: U32, +rv: Le.Room(vs), +g: Ground(b, r, v), +lt: Li.Le(1n+c, 24n), +h1: Ps.Held(vs, G.CL(), cl), +h2: Ps.Held(vs, G.CH(), ch), +h3: Ps.Held(vs, G.KF(), Gr.U(c)), +h4: Ps.Held(vs, G.Ent(), Gr.U(e))) ->
  {Me.Code.run(Notes(), n, 0, 0, vs, v) == Some{Me.St{Entered(r, c, e, vs), Noted(r, c, cl, ch, v)}} : Maybe<&2, Me.St>}:
  +a = Gr.U(Slot(r, c))
  +a1 = Gr.U(1n+Slot(r, c))
  +us = Me.With(U32, vs, G.U0(), 0, a)
  +v1 = St.Do(v, 1, a, cl)
  +c4 = Ma.Let(G.Ent(), Ma.Add(G.V(G.Ent()), G.K(1)), Ma.End())
  +c3 = Ma.Put(1, Ma.Add(G.V(G.U0()), G.K(1)), G.V(G.CH()), c4)
  +c2 = Ma.Put(1, G.V(G.U0()), G.V(G.CL()), c3)
  +hu = {held.new(vs, G.U0(), a, rv, {==}) : Ps.Held(us, G.U0(), a)}
  +ii = {slot.in(b, r, c, v, g, lt) : K.P2(W.In(v, 1, a), W.In(v, 1, a1))}
  +i1 = {K.p2.fst(W.In(v, 1, a), W.In(v, 1, a1), ii) : W.In(v, 1, a)}
  +i2 = {W.in.move(v, v1, 1, a1, St.do.size(v, 1, a, cl, 1, i1), K.p2.snd(W.In(v, 1, a), W.In(v, 1, a1), ii)) : W.In(v1, 1, a1)}
  +end = {Some{Me.St{Entered(r, c, e, vs), Noted(r, c, cl, ch, v)}} : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Notes(), n, 0, 0, vs, v), Me.Code.run(c2, n, 0, 0, us, v), end, Tu.set.of(G.U0(), Spot(), c2, n, vs, v, a, spot.at(n, vs, v, b, r, c, h3, g)),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c2, n, 0, 0, us, v), Me.Code.run(c3, n, 0, 0, us, v1), end, Tu.put.of(1, G.V(G.U0()), G.V(G.CL()), c3, n, us, v, a, cl, hu, Ps.held.other(vs, G.U0(), G.CL(), cl, a, {==}, h1), i1),
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c3, n, 0, 0, us, v1), Me.Code.run(c4, n, 0, 0, us, Noted(r, c, cl, ch, v)), end,
        Tu.put.of(1, Ma.Add(G.V(G.U0()), G.K(1)), G.V(G.CH()), c4, n, us, v1, a1, ch, Pw.op(Sh.Bin.add{}, G.V(G.U0()), G.K(1), n, us, v1, a, 1, a1, hu, {==}, one.more(Slot(r, c))), Ps.held.other(vs, G.U0(), G.CH(), ch, a, {==}, h2), i2),
        Tu.set.of(G.Ent(), Ma.Add(G.V(G.Ent()), G.K(1)), Ma.End(), n, us, Noted(r, c, cl, ch, v), Gr.U(1n+e), Pw.op(Sh.Bin.add{}, G.V(G.Ent()), G.K(1), n, us, Noted(r, c, cl, ch, v), Gr.U(e), 1, Gr.U(1n+e), Ps.held.other(vs, G.U0(), G.Ent(), Gr.U(e), a, {==}, h4), {==}, one.more(e))))))

# One step
# --------

# whether the walk notes the forks, or counts them
def Times(noting: Bool) -> U32:
  Me.Bit(noting)

# how many forks there are from this frame down, or how many there were above it
def Forks(fs: Frames()) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{Frame{_, _, True{}}, rest}:
      1n+Forks(rest)
    case Con{Frame{_, _, False{}}, rest}:
      Forks(rest)

# the variables of the walk
def Now(+cl: U32, +ch: U32, +noting: Bool, +c: Nat, +e: Nat) -> Le.Sets():
  [Le.Known{G.CL(), cl}, Le.Known{G.CH(), ch}, Le.Known{G.J(), Times(noting)}, Le.Known{G.KF(), Gr.U(c)}, Le.Known{G.Ent(), Gr.U(e)}]

# us: the variables that the walk leaves
def Apart(+us: Le.Sets(), +i: U32) -> Data:
  {Am.Names.ok(us, i) == True{} : Bool}

def Free(+us: Le.Sets()) -> Data:
  K.P2(K.P2(Apart(us, G.T2()), K.P2(Apart(us, G.CL()), Apart(us, G.CH()))), K.P2(Apart(us, G.KF()), K.P2(Apart(us, G.U0()), Apart(us, G.Ent()))))

def Walking(+us: Le.Sets(), +vs: Vals(), +cl: U32, +ch: U32, +noting: Bool, +c: Nat, +e: Nat) -> Data:
  K.P2(K.P2(Le.Has.all(us, vs), Le.Room(vs)), Le.Has.all(Now(cl, ch, noting, c, e), vs))

# after one frame: the number of forks, and of entries
def Count(noting: Bool, fork: Bool, +c: Nat) -> Nat:
  match noting fork:
    case _ False{}:
      c
    case False{} True{}:
      1n+c
    case True{} True{}:
      Nat.sub(c, 1n)

def Entries(noting: Bool, fork: Bool, low: Bool, +e: Nat) -> Nat:
  match noting fork low:
    case True{} True{} True{}:
      1n+e
    case _ _ _:
      e

def Memory(noting: Bool, fork: Bool, low: Bool, +r: Nat, +c: Nat, +cl: U32, +ch: U32, +v: Mm.Buffers) -> Mm.Buffers:
  match noting fork low:
    case True{} True{} True{}:
      Noted(r, Nat.sub(c, 1n), cl, ch, v)
    case _ _ _:
      v

# What a set keeps
# ----------------

def now.set(+vs: Vals(), +i: U32, +x: U32, +us: Le.Sets(), +o: Apart(us, i), h: K.P2(Le.Has.all(us, vs), Le.Room(vs))) -> K.P2(Le.Has.all(us, Me.With(U32, vs, i, 0, x)), Le.Room(Me.With(U32, vs, i, 0, x))):
  (hu, r) = h
  (Am.has.set(us, vs, i, x, o, hu), room.set(vs, i, x, r))

# the next frame
def lower(+us: Le.Sets(), +vs: Vals(), +cl: U32, +ch: U32, +noting: Bool, +c: Nat, +e: Nat, +p: Nat, +l: U32, +k: U32, fr: Free(us), h: Walking(us, vs, cl, ch, noting, c, e)) -> Walking(us, Lower(p, l, k, vs), l, k, noting, c, e):
  ((+f1, (+f2, +f3)), _) = fr
  ((+hu, +rv), (_, (_, (+h3, (+h4, (+h5, _)))))) = h
  +v1 = Me.With(U32, vs, G.T2(), 0, At(p, 2n))
  +v2 = Me.With(U32, v1, G.CL(), 0, l)
  (now.set(v2, G.CH(), k, us, f3, now.set(v1, G.CL(), l, us, f2, now.set(vs, G.T2(), At(p, 2n), us, f1, (hu, rv)))),
    Le.looks(Now(l, k, noting, c, e), [Le.Known{G.CH(), k}, Le.Known{G.CL(), l}, Le.Known{G.T2(), At(p, 2n)}], vs, rv, {==}, ({==}, ({==}, (h3, (h4, (h5, Unit{})))))))

# another number of forks
def recount(+us: Le.Sets(), +vs: Vals(), +cl: U32, +ch: U32, +noting: Bool, +c: Nat, +d: Nat, +e: Nat, fr: Free(us), h: Walking(us, vs, cl, ch, noting, c, e)) -> Walking(us, Me.With(U32, vs, G.KF(), 0, Gr.U(d)), cl, ch, noting, d, e):
  (_, (+f4, _)) = fr
  ((+hu, +rv), (+h1, (+h2, (+h3, (_, (+h5, _)))))) = h
  (now.set(vs, G.KF(), Gr.U(d), us, f4, (hu, rv)), Le.looks(Now(cl, ch, noting, d, e), [Le.Known{G.KF(), Gr.U(d)}], vs, rv, {==}, (h1, (h2, (h3, ({==}, (h5, Unit{})))))))

# another entry
def enter(+us: Le.Sets(), +vs: Vals(), +cl: U32, +ch: U32, +noting: Bool, +r: Nat, +c: Nat, +e: Nat, fr: Free(us), h: Walking(us, vs, cl, ch, noting, c, e)) -> Walking(us, Entered(r, c, e, vs), cl, ch, noting, c, 1n+e):
  (_, (_, (+f5, +f6))) = fr
  ((+hu, +rv), (+h1, (+h2, (+h3, (+h4, _))))) = h
  +v1 = Me.With(U32, vs, G.U0(), 0, Gr.U(Slot(r, c)))
  (now.set(v1, G.Ent(), Gr.U(1n+e), us, f6, now.set(vs, G.U0(), Gr.U(Slot(r, c)), us, f5, (hu, rv))), Le.looks(Now(cl, ch, noting, c, 1n+e), [Le.Known{G.Ent(), Gr.U(1n+e)}, Le.Known{G.U0(), Gr.U(Slot(r, c))}], vs, rv, {==}, (h1, (h2, (h3, (h4, ({==}, Unit{})))))))

# The marks
# ---------

# this part ran, and the walk goes on with d forks and f entries
def Ran(+q: Sh.Code, +n: U32, +us: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, +w: Mm.Buffers, +cl: U32, +ch: U32, +noting: Bool, +d: Nat, +f: Nat) -> Data:
  Sigma<&2, &2, Vals(), ws => K.P2({Me.Code.run(q, n, 0, 0, vs, v) == Some{Me.St{ws, w}} : Maybe<&2, Me.St>}, Walking(us, ws, cl, ch, noting, d, f))>

def ran.eq(+q: Sh.Code, +q2: Sh.Code, +n: U32, +us: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, +vs2: Vals(), +v2: Mm.Buffers, +w: Mm.Buffers, +cl: U32, +ch: U32, +noting: Bool, +d: Nat, +f: Nat, +e: {Me.Code.run(q, n, 0, 0, vs, v) == Me.Code.run(q2, n, 0, 0, vs2, v2) : Maybe<&2, Me.St>}, h: Ran(q2, n, us, vs2, v2, w, cl, ch, noting, d, f)) -> Ran(q, n, us, vs, v, w, cl, ch, noting, d, f):
  (+ws, (+g, k)) = h
  (ws, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(q, n, 0, 0, vs, v), Me.Code.run(q2, n, 0, 0, vs2, v2), Some{Me.St{ws, w}}, e, g), k))

def walking.now(+us: Le.Sets(), +vs: Vals(), +cl: U32, +ch: U32, +noting: Bool, +c: Nat, +e: Nat, h: Walking(us, vs, cl, ch, noting, c, e)) -> Le.Has.all(Now(cl, ch, noting, c, e), vs):
  (_, x) = h
  x

def walking.room(+us: Le.Sets(), +vs: Vals(), +cl: U32, +ch: U32, +noting: Bool, +c: Nat, +e: Nat, h: Walking(us, vs, cl, ch, noting, c, e)) -> Le.Room(vs):
  ((_, x), _) = h
  x

def less.one(+c: Nat) -> {Me.Bin.eval(Sh.Bin.sub{}, Gr.U(1n+c), 1) == Some{Gr.U(c)} : MU()}:
  %K.add.comm(c, 1n) : {Me.Bin.eval(Sh.Bin.sub{}, Gr.U(_), 1) == Some{Gr.U(c)} : MU()}
  %Gr.add.nat(c, 1n) : {Me.Bin.eval(Sh.Bin.sub{}, _, 1) == Some{Gr.U(c)} : MU()}
  Equal.cong(U32, MU(), z => Some{z}, U32.sub(U32.add(Gr.U(c), 1), 1), Gr.U(c), Gr.forth(Gr.U(c), 1))

# whether the number of the fork is one of an entry
def low.at(+n: U32, +vs: Vals(), +v: Mm.Buffers, +c: Nat, +fc: Pc.Fits(c), h: Ps.Held(vs, G.KF(), Gr.U(c))) -> {Me.Exp.eval(Ma.Lt(G.V(G.KF()), G.K(24)), n, vs, v) == Some{Me.Bit(Nat.is_lt(c, 24n))} : MU()}:
  Pw.op(Sh.Bin.lt{}, G.V(G.KF()), G.K(24), n, vs, v, Gr.U(c), 24, Me.Bit(Nat.is_lt(c, 24n)), h, {==}, (%Equal.sym(Cmp, U32.cmp(Gr.U(c), Gr.U(24n)), Nat.cmp(c, 24n), Q.cmp(Nu.n32(), c, 24n, fc, {==})) : {Some{Me.Bit(Cmp.is_lt(_))} == Some{Me.Bit(Nat.is_lt(c, 24n))} : MU()}; {==}))

def sub.one(+p: Nat) -> {p == Nat.sub(1n+p, 1n) : Nat}:
  Equal.sym(Nat, Nat.sub(p, 0n), p, K.sub.zero(p))

def notes.arm(q: Bool, +n: U32, +us: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, +b: Nat, +r: Nat, +c: Nat, +e: Nat, +cl: U32, +ch: U32, +g: Ground(b, r, v), +fr: Free(us), +eq: {Nat.is_lt(c, 24n) == q : Bool}, +h: Walking(us, vs, cl, ch, True{}, c, e), hn: Le.Has.all(Now(cl, ch, True{}, c, e), vs)) ->
  Ran(Ps.Arm(q, Notes(), Ma.End()), n, us, vs, v, Memory(True{}, True{}, q, r, 1n+c, cl, ch, v), cl, ch, True{}, c, Entries(True{}, True{}, q, e)):
  match q hn:
    case True{} Tuple{+h1, Tuple{+h2, Tuple{_, Tuple{+h4, Tuple{+h5, _}}}}}:
      %sub.one(c) : Ran(Notes(), n, us, vs, v, Noted(r, _, cl, ch, v), cl, ch, True{}, c, 1n+e)
      (Entered(r, c, e, vs), (notes(n, vs, v, b, r, c, e, cl, ch, walking.room(us, vs, cl, ch, True{}, c, e, h), g, K.lt.le(c, 24n, eq), h1, h2, h4, h5), enter(us, vs, cl, ch, True{}, r, c, e, fr, h)))
    case False{} _:
      (vs, ({==}, h))

def kf.of(+cl: U32, +ch: U32, +noting: Bool, +c: Nat, +e: Nat, +vs: Vals(), h: Le.Has.all(Now(cl, ch, noting, c, e), vs)) -> K.P2(Ps.Held(vs, G.J(), Times(noting)), Ps.Held(vs, G.KF(), Gr.U(c))):
  (_, (_, (h3, (h4, _)))) = h
  (h3, h4)

def downs(+n: U32, +us: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, +b: Nat, +r: Nat, +c: Nat, +e: Nat, +cl: U32, +ch: U32, +g: Ground(b, r, v), +fr: Free(us), +fc: Pc.Fits(c), +h: Walking(us, vs, cl, ch, True{}, 1n+c, e)) ->
  Ran(Downs(), n, us, vs, v, Memory(True{}, True{}, Nat.is_lt(c, 24n), r, 1n+c, cl, ch, v), cl, ch, True{}, c, Entries(True{}, True{}, Nat.is_lt(c, 24n), e)):
  +q = Nat.is_lt(c, 24n)
  +ws = Me.With(U32, vs, G.KF(), 0, Gr.U(c))
  +hw = {recount(us, vs, cl, ch, True{}, 1n+c, c, e, fr, h) : Walking(us, ws, cl, ch, True{}, c, e)}
  +nw = {walking.now(us, ws, cl, ch, True{}, c, e, hw) : Le.Has.all(Now(cl, ch, True{}, c, e), ws)}
  +k0 = {K.p2.snd(Ps.Held(vs, G.J(), 1), Ps.Held(vs, G.KF(), Gr.U(1n+c)), kf.of(cl, ch, True{}, 1n+c, e, vs, walking.now(us, vs, cl, ch, True{}, 1n+c, e, h))) : Ps.Held(vs, G.KF(), Gr.U(1n+c))}
  +k1 = {K.p2.snd(Ps.Held(ws, G.J(), 1), Ps.Held(ws, G.KF(), Gr.U(c)), kf.of(cl, ch, True{}, c, e, ws, nw)) : Ps.Held(ws, G.KF(), Gr.U(c))}
  +w = Memory(True{}, True{}, q, r, 1n+c, cl, ch, v)
  +e2 = Entries(True{}, True{}, q, e)
  ran.eq(Downs(), G.When(Ma.Lt(G.V(G.KF()), G.K(24)), Notes()), n, us, vs, v, ws, v, w, cl, ch, True{}, c, e2,
    Tu.set.of(G.KF(), Ma.Sub(G.V(G.KF()), G.K(1)), G.When(Ma.Lt(G.V(G.KF()), G.K(24)), Notes()), n, vs, v, Gr.U(c), Pw.op(Sh.Bin.sub{}, G.V(G.KF()), G.K(1), n, vs, v, Gr.U(1n+c), 1, Gr.U(c), k0, {==}, less.one(c))),
    ran.eq(G.When(Ma.Lt(G.V(G.KF()), G.K(24)), Notes()), Ps.Arm(q, Notes(), Ma.End()), n, us, ws, v, ws, v, w, cl, ch, True{}, c, e2, Pw.way(Ma.Lt(G.V(G.KF()), G.K(24)), Notes(), Ma.End(), n, ws, v, Me.Bit(q), q, low.at(n, ws, v, c, fc, k1), Le.bit.ne(q)),
      notes.arm(q, n, us, ws, v, b, r, c, e, cl, ch, g, fr, {==}, hw, nw)))

def ups(+n: U32, +us: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, +c: Nat, +e: Nat, +cl: U32, +ch: U32, +fr: Free(us), +h: Walking(us, vs, cl, ch, False{}, c, e)) -> Ran(Ups(), n, us, vs, v, v, cl, ch, False{}, 1n+c, e):
  +k0 = {K.p2.snd(Ps.Held(vs, G.J(), 0), Ps.Held(vs, G.KF(), Gr.U(c)), kf.of(cl, ch, False{}, c, e, vs, walking.now(us, vs, cl, ch, False{}, c, e, h))) : Ps.Held(vs, G.KF(), Gr.U(c))}
  (Me.With(U32, vs, G.KF(), 0, Gr.U(1n+c)), (Tu.set.of(G.KF(), Ma.Add(G.V(G.KF()), G.K(1)), Ma.End(), n, vs, v, Gr.U(1n+c), Pw.op(Sh.Bin.add{}, G.V(G.KF()), G.K(1), n, vs, v, Gr.U(c), 1, Gr.U(1n+c), k0, {==}, one.more(c))), recount(us, vs, cl, ch, False{}, c, 1n+c, e, fr, h)))

def j.of(+us: Le.Sets(), +vs: Vals(), +cl: U32, +ch: U32, +noting: Bool, +c: Nat, +e: Nat, +h: Walking(us, vs, cl, ch, noting, c, e)) -> Ps.Held(vs, G.J(), Times(noting)):
  K.p2.fst(Ps.Held(vs, G.J(), Times(noting)), Ps.Held(vs, G.KF(), Gr.U(c)), kf.of(cl, ch, noting, c, e, vs, walking.now(us, vs, cl, ch, noting, c, e, h)))

# there is a number to count down
def Some.fork(noting: Bool, fork: Bool, c: Nat) -> Bool:
  match noting fork c:
    case True{} True{} 0n:
      False{}
    case _ _ _:
      True{}

def marks(noting: Bool, c: Nat, +n: U32, +us: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, +b: Nat, +r: Nat, +e: Nat, +cl: U32, +ch: U32, +g: Ground(b, r, v), +fr: Free(us), +fc: Pc.Fits(c), +so: {Some.fork(noting, True{}, c) == True{} : Bool}, +h: Walking(us, vs, cl, ch, noting, c, e)) ->
  Ran(Marks(), n, us, vs, v, Memory(noting, True{}, Nat.is_lt(Nat.sub(c, 1n), 24n), r, c, cl, ch, v), cl, ch, noting, Count(noting, True{}, c), Entries(noting, True{}, Nat.is_lt(Nat.sub(c, 1n), 24n), e)):
  match noting c:
    case False{} +c0:
      ran.eq(Marks(), Ups(), n, us, vs, v, vs, v, v, cl, ch, False{}, 1n+c0, e, Pw.way(G.V(G.J()), Downs(), Ups(), n, vs, v, 0, False{}, j.of(us, vs, cl, ch, False{}, c0, e, h), {==}), ups(n, us, vs, v, c0, e, cl, ch, fr, h))
    case True{} 0n:
      K.ff(Ran(Marks(), n, us, vs, v, Memory(True{}, True{}, Nat.is_lt(Nat.sub(0n, 1n), 24n), r, 0n, cl, ch, v), cl, ch, True{}, Count(True{}, True{}, 0n), Entries(True{}, True{}, Nat.is_lt(Nat.sub(0n, 1n), 24n), e)), so)
    case True{} 1n+(+p):
      %sub.one(p) : Ran(Marks(), n, us, vs, v, Memory(True{}, True{}, Nat.is_lt(_, 24n), r, 1n+p, cl, ch, v), cl, ch, True{}, _, Entries(True{}, True{}, Nat.is_lt(_, 24n), e))
      ran.eq(Marks(), Downs(), n, us, vs, v, vs, v, Memory(True{}, True{}, Nat.is_lt(p, 24n), r, 1n+p, cl, ch, v), cl, ch, True{}, p, Entries(True{}, True{}, Nat.is_lt(p, 24n), e), Pw.way(G.V(G.J()), Downs(), Ups(), n, vs, v, 1, True{}, j.of(us, vs, cl, ch, True{}, 1n+p, e, h), {==}),
        downs(n, us, vs, v, b, r, p, e, cl, ch, g, fr, N.fits.pred(Nu.n32(), p, fc), h))

# The step
# --------

def far.nat(+x: Nat, +i: Nat, +r: Nat, +j: Nat, +lt: Li.Le(1n+i, 4n), +lj: Li.Le(1n+j, 48n), a: Either<&2, &2, Li.Le(Nat.add(x, 4n), r), Li.Le(Nat.add(r, 48n), x)>) -> {Nat.is_eq(Nat.add(r, j), Nat.add(x, i)) == False{} : Bool}:
  match a:
    case Inl{g}:
      Pt.eq.flip(Nat.add(x, i), Nat.add(r, j), Pp.lt.ne(Nat.add(x, i), Nat.add(r, j), Li.lin([x, i, r, j], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{4n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{4n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, {==}, (lt, (g, {==})))))
    case Inr{g}:
      Pp.lt.ne(Nat.add(r, j), Nat.add(x, i), Li.lin([x, i, r, j], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}, Li.Ex.k{48n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{48n}}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, (lj, (g, {==}))))

# the words of a frame that is not among the entries stay
def word.far(+p: Nat, +i: Nat, +r: Nat, +j: Nat, +lt: Li.Le(1n+i, 4n), +lj: Li.Le(1n+j, 48n), +fp: Pc.Fits(Nat.add(Pw.Note0(p), 4n)), +fr: Pc.Fits(Nat.add(r, 48n)), a: Either<&2, &2, Li.Le(Nat.add(Pw.Note0(p), 4n), r), Li.Le(Nat.add(r, 48n), Pw.Note0(p))>) -> {U32.is_eq(Gr.U(Nat.add(r, j)), At(p, i)) == False{} : Bool}:
  +x = Pw.Note0(p)
  +fi = {N.fits.le(Nu.n32(), Nat.add(x, i), Nat.add(x, 4n), K.le.mono(x, i, 4n, K.lt.weak(i, 4n, K.le.lt(i, 4n, lt))), fp) : Pc.Fits(Nat.add(x, i))}
  +fj = {N.fits.le(Nu.n32(), Nat.add(r, j), Nat.add(r, 48n), K.le.mono(r, j, 48n, K.lt.weak(j, 48n, K.le.lt(j, 48n, lj))), fr) : Pc.Fits(Nat.add(r, j))}
  Pp.other.word(Nat.add(r, j), Nat.add(x, i), fj, fi, far.nat(x, i, r, j, lt, lj, a))

# where the walk may write: the entry c
def noted.stays(+b: Nat, +r: Nat, +c: Nat, +cl: U32, +ch: U32, +v: Mm.Buffers, +g: Ground(b, r, v), +lt: Li.Le(1n+c, 24n), +y: U32, +i: U32, +n1: {St.Same(1, Gr.U(Slot(r, c)), y, i) == False{} : Bool}, +n2: {St.Same(1, Gr.U(1n+Slot(r, c)), y, i) == False{} : Bool}) -> {Me.Read(Noted(r, c, cl, ch, v), y, i) == Me.Read(v, y, i) : MU()}:
  +a = Gr.U(Slot(r, c))
  +a1 = Gr.U(1n+Slot(r, c))
  +v1 = St.Do(v, 1, a, cl)
  +ii = {slot.in(b, r, c, v, g, lt) : K.P2(W.In(v, 1, a), W.In(v, 1, a1))}
  +i1 = {K.p2.fst(W.In(v, 1, a), W.In(v, 1, a1), ii) : W.In(v, 1, a)}
  Equal.trans(MU(), Me.Read(Noted(r, c, cl, ch, v), y, i), Me.Read(v1, y, i), Me.Read(v, y, i), Pp.stays(v1, 1, a1, ch, y, i, W.in.move(v, v1, 1, a1, St.do.size(v, 1, a, cl, 1, i1), K.p2.snd(W.In(v, 1, a), W.In(v, 1, a1), ii)), n2), Pp.stays(v, 1, a, cl, y, i, i1, n1))

def noted.size(+b: Nat, +r: Nat, +c: Nat, +cl: U32, +ch: U32, +v: Mm.Buffers, +g: Ground(b, r, v), +lt: Li.Le(1n+c, 24n), +y: U32) -> {W.Size(Noted(r, c, cl, ch, v), y) == W.Size(v, y) : MU()}:
  +a = Gr.U(Slot(r, c))
  +a1 = Gr.U(1n+Slot(r, c))
  +v1 = St.Do(v, 1, a, cl)
  +ii = {slot.in(b, r, c, v, g, lt) : K.P2(W.In(v, 1, a), W.In(v, 1, a1))}
  +i1 = {K.p2.fst(W.In(v, 1, a), W.In(v, 1, a1), ii) : W.In(v, 1, a)}
  Equal.trans(MU(), W.Size(Noted(r, c, cl, ch, v), y), W.Size(v1, y), W.Size(v, y), St.do.size(v1, 1, a1, ch, y, W.in.move(v, v1, 1, a1, St.do.size(v, 1, a, cl, 1, i1), K.p2.snd(W.In(v, 1, a), W.In(v, 1, a1), ii))), St.do.size(v, 1, a, cl, y, i1))

def slot.word(+p: Nat, +i: Nat, +r: Nat, +c: Nat, +m: Nat, +lt: Li.Le(1n+c, 24n), +lm: Li.Le(m, 1n), +li: Li.Le(1n+i, 4n), +fp: Pc.Fits(Nat.add(Pw.Note0(p), 4n)), +fr: Pc.Fits(Nat.add(r, 48n)), +a: Either<&2, &2, Li.Le(Nat.add(Pw.Note0(p), 4n), r), Li.Le(Nat.add(r, 48n), Pw.Note0(p))>) -> {St.Same(1, Gr.U(Nat.add(r, Nat.add(m, Ps.Two(c)))), 1, At(p, i)) == False{} : Bool}:
  +j = Nat.add(m, Ps.Two(c))
  Pt.word.no(True{}, U32.is_eq(Gr.U(Nat.add(r, j)), At(p, i)), word.far(p, i, r, j, li, Li.lin([c, m], [Li.Hy{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{24n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{1n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}}, Li.Ex.k{48n}, {==}, (lt, (lm, {==}))), fp, fr, a))

def noted.word(+b: Nat, +r: Nat, +c: Nat, +cl: U32, +ch: U32, +v: Mm.Buffers, +g: Ground(b, r, v), +lt: Li.Le(1n+c, 24n), +p: Nat, +i: Nat, +li: Li.Le(1n+i, 4n), +fp: Pc.Fits(Nat.add(Pw.Note0(p), 4n)), +a: Either<&2, &2, Li.Le(Nat.add(Pw.Note0(p), 4n), r), Li.Le(Nat.add(r, 48n), Pw.Note0(p))>) -> {Me.Read(Noted(r, c, cl, ch, v), 1, At(p, i)) == Me.Read(v, 1, At(p, i)) : MU()}:
  +fr = {Tw.room.fits(v, 1, Nat.add(r, 48n), ground.room(b, r, v, g)) : Pc.Fits(Nat.add(r, 48n))}
  noted.stays(b, r, c, cl, ch, v, g, lt, 1, At(p, i), slot.word(p, i, r, c, 0n, lt, {==}, li, fp, fr, a), (%K.add.succ(r, Ps.Two(c)) : {St.Same(1, Gr.U(_), 1, At(p, i)) == False{} : Bool}; slot.word(p, i, r, c, 1n, lt, {==}, li, fp, fr, a)))

def ground.head(+b: Nat, +r: Nat, +v: Mm.Buffers, g: Ground(b, r, v)) -> K.P2(K.P2(Pc.Fits(Nat.mul(8n, b)), {Pw.Note0(b) == Nat.add(r, 1918n) : Nat}), {Me.Read(v, 0, 54) == Some{Gr.U(Nat.mul(8n, b))} : MU()}):
  (x, (y, _)) = g
  (x, y)

def ground.noted(+b: Nat, +r: Nat, +c: Nat, +cl: U32, +ch: U32, +v: Mm.Buffers, +g: Ground(b, r, v), +lt: Li.Le(1n+c, 24n)) -> Ground(b, r, Noted(r, c, cl, ch, v)):
  +hd = {ground.head(b, r, v, g) : K.P2(K.P2(Pc.Fits(Nat.mul(8n, b)), {Pw.Note0(b) == Nat.add(r, 1918n) : Nat}), {Me.Read(v, 0, 54) == Some{Gr.U(Nat.mul(8n, b))} : MU()})}
  (K.p2.fst(K.P2(Pc.Fits(Nat.mul(8n, b)), {Pw.Note0(b) == Nat.add(r, 1918n) : Nat}), {Me.Read(v, 0, 54) == Some{Gr.U(Nat.mul(8n, b))} : MU()}, hd),
    (Equal.trans(MU(), Me.Read(Noted(r, c, cl, ch, v), 0, 54), Me.Read(v, 0, 54), Some{Gr.U(Nat.mul(8n, b))}, noted.stays(b, r, c, cl, ch, v, g, lt, 0, 54, {==}, {==}), K.p2.snd(K.P2(Pc.Fits(Nat.mul(8n, b)), {Pw.Note0(b) == Nat.add(r, 1918n) : Nat}), {Me.Read(v, 0, 54) == Some{Gr.U(Nat.mul(8n, b))} : MU()}, hd)),
      Am.room.kin(v, Noted(r, c, cl, ch, v), 1, Nat.add(r, 48n), noted.size(b, r, c, cl, ch, v, g, lt, 1), ground.room(b, r, v, g))))
