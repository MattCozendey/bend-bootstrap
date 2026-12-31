import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T
import ./board_text.bend as Bt
import ./cells.bend as C
import ./decides_text.bend as Dt
import ./leave_end_text.bend as Y
import ./lets.bend as L
import ./still.bend as St
import ./takes_text.bend as X
import ./work_start.bend as Ws
import ./work_start_text.bend as W
import ./work_whole.bend as Ww
import ./work_whole_text.bend as X2

# A lane that left, and has no turn now
# =====================================
#
# The end of Group.decide of ../group.bend for a helper that left: Work.start (./work_whole_text.bend), and then nothing, when Run is 0. That is so when there is no result yet, and when nobody needs its own work any more.

def Xs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# The start of the room
# ---------------------

# no word of ps is the register
def Off(ps: V.Cells()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{V.Cell{+r, +q, _}, rest}:
      K.P2({V.Same(r, q, 0n, G.Reg.start()) == False{} : Bool}, Off(rest))

def missed(ps: V.Cells(), +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, +fi: A.Areas.fine(rs), +h0: {A.Has(rs, 0n, G.Reg.start()) == True{} : Bool}, al: V.All(ps, rs, s, bs), o: Off(ps)) -> R.Miss(ps, rs, s, A.Buf(rs, 0n), A.Addr(rs, s, 0n, G.Reg.start())):
  match ps al o:
    case Nil{} _ _:
      Unit{}
    case Con{V.Cell{+r, +q, _}, +rest} Tuple{Tuple{_, +h}, more} Tuple{+n, others}:
      (R.apart(rs, s, r, q, 0n, G.Reg.start(), fi, h, h0, n), missed(rest, rs, s, bs, fi, h0, more, others))

# Behind Work.start
# -----------------

def Test() -> Sh.Exp:
  Ma.And(Ma.Eq(G.V(G.Stage()), G.K(0)), Ma.And(G.V(Ma.Run()), Ma.Ne(G.Reg(G.Reg.start()), G.K(0))))

def Turns() -> Sh.Code:
  G.Seq(G.When(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.Let(G.Flat(), Ma.Ne(Sh.Exp.at{2, G.K(0)}, G.K(0)), G.When(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.new())), Ma.Let(G.Late.var(), G.K(2), Ma.End())))), G.Seq(G.Lates(), G.Top()))

def last.is() -> {Dt.Last() == G.When(Test(), Turns()) : Sh.Code}:
  {==}

def zero(b: Bool) -> {U32.and(1, U32.and(0, Me.Bit(b))) == 0 : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def test(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +s: U32, +sa: U32, +hs: Bt.Vars.has(vs, G.Stage(), 0), +hr: Bt.Vars.has(vs, Ma.Run(), 0), +hb: Bt.Vars.has(vs, G.Base(), s), +ha: {Me.Read(bs, 0, U32.add(s, G.Reg.start())) == Some{sa} : Maybe<&2, U32>}) -> {V.Num(Test(), n, vs, bs) == Some{0} : Maybe<&2, U32>}:
  +reg = Equal.trans(Maybe<&2, U32>, V.Num(G.Reg(G.Reg.start()), n, vs, bs), Me.Read(bs, 0, U32.add(s, G.Reg.start())), Some{sa}, St.word(G.K(G.Reg.start()), n, vs, bs, s, G.Reg.start(), hb, {==}), ha)
  +ne = St.two(Sh.Bin.ne{}, G.Reg(G.Reg.start()), G.K(0), n, vs, bs, sa, 0, reg, {==})
  +in = St.two(Sh.Bin.and{}, G.V(Ma.Run()), Ma.Ne(G.Reg(G.Reg.start()), G.K(0)), n, vs, bs, 0, Me.Bit(U32.is_ne(sa, 0)), hr, ne)
  +eq = St.two(Sh.Bin.eq{}, G.V(G.Stage()), G.K(0), n, vs, bs, 0, 0, hs, {==})
  Equal.trans(Maybe<&2, U32>, V.Num(Test(), n, vs, bs), Some{U32.and(1, U32.and(0, Me.Bit(U32.is_ne(sa, 0))))}, Some{0}, St.two(Sh.Bin.and{}, Ma.Eq(G.V(G.Stage()), G.K(0)), Ma.And(G.V(Ma.Run()), Ma.Ne(G.Reg(G.Reg.start()), G.K(0))), n, vs, bs, 1, U32.and(0, Me.Bit(U32.is_ne(sa, 0))), eq, in),
    Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.and(1, U32.and(0, Me.Bit(U32.is_ne(sa, 0)))), 0, zero(U32.is_ne(sa, 0))))

# LEMMA. A lane with Run 0 is done. sa: the start of its room
def over(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +s: U32, +sa: U32, +hs: Bt.Vars.has(vs, G.Stage(), 0), +hr: Bt.Vars.has(vs, Ma.Run(), 0), +hb: Bt.Vars.has(vs, G.Base(), s), +ha: {Me.Read(bs, 0, U32.add(s, G.Reg.start())) == Some{sa} : Maybe<&2, U32>}) -> {T.Code(Dt.Last(), n, vs, bs) == Some{Me.St{vs, bs}} : End()}:
  %Equal.sym(Sh.Code, Dt.Last(), G.When(Test(), Turns()), last.is()) : {T.Code(_, n, vs, bs) == Some{Me.St{vs, bs}} : End()}
  Ws.when(Test(), Turns(), n, vs, bs, 0, False{}, test(n, vs, bs, s, sa, hs, hr, hb, ha), {==})

# From Work.start on
# ------------------

# the variables of the state z
def Vars(z: R.State, +vs: Xs(), +rs: A.Areas()) -> Xs():
  match z:
    case R.State{us, _}:
      L.Puts(V.Un(us, rs), vs)

def Rested(z: R.State, +vs: Xs(), +rs: A.Areas()) -> Data:
  K.P2(Bt.Vars.has(Vars(z, vs, rs), G.Stage(), 0), Bt.Vars.has(Vars(z, vs, rs), Ma.Run(), 0))

def base(+us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +cs: Mm.Buffers, +rs: A.Areas(), +s: U32, +r: L.Room(vs), su: R.Sure(us, vs, fs, ps, cs, rs, s)) -> Bt.Vars.has(L.Puts(V.Un(us, rs), vs), G.Base(), s):
  R.base(us, vs, fs, ps, cs, rs, s, r, su)

# when Work.start ends, so does the decision, with the same variables and the same memory
def ends(z: R.State, +n: U32, +v0: Xs(), +b0: Mm.Buffers, +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +sa: U32, +r: L.Room(vs), +ha: {Me.Read(bs, 0, U32.add(s, G.Reg.start())) == Some{sa} : Maybe<&2, U32>}, re: Rested(z, vs, rs),
    x: T.Until(T.Code(G.Work.start(), n, v0, b0), Ma.End(), z, n, vs, fs, bs, rs, s, 0, U32.add(s, G.Reg.start()))) -> R.Ends(T.Code(Dt.Rest(), n, v0, b0), z, vs, fs, bs, rs, s, 0, U32.add(s, G.Reg.start())):
  match z re x:
    case R.State{+us, +ps} Tuple{+hs, +hr} Tuple{+cs, Tuple{+e, Tuple{+su, Tuple{+mi, Tuple{+k1, +k2}}}}}:
      +ws = L.Puts(V.Un(us, rs), vs)
      +reg = Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, U32.add(s, G.Reg.start())), Me.Read(bs, 0, U32.add(s, G.Reg.start())), Some{sa}, k1, ha)
      (cs, (Equal.trans(End(), T.Code(Dt.Rest(), n, v0, b0), T.Code(Dt.Last(), n, ws, cs), Some{Me.St{ws, cs}},
        Equal.cong(End(), End(), m => T.Goes(m, Dt.Last(), n), T.Code(G.Work.start(), n, v0, b0), Some{Me.St{ws, cs}}, e), over(n, ws, cs, s, sa, hs, hr, base(us, vs, fs, ps, cs, rs, s, r, su), reg)), (su, (mi, (k1, k2)))))

# A lane that left
# ----------------

# it has no turn: there is no result, or nobody needs its own work
def Waits(hd: Y.Heard, +x: U32) -> Data:
  match hd:
    case Y.Heard.none{}:
      Unit
    case Y.Heard.value{}:
      {U32.is_ne(x, 0) == True{} : Bool}
    case Y.Heard.never{}:
      {U32.is_ne(x, 0) == True{} : Bool}

def rested(q: Bool, +n: Nat, +b: Bool, +lf: Bool, +y: U32, +t: U32, +x: U32, +vs: Xs(), +rs: A.Areas(), +r: L.Room(vs), +hs: Bt.Vars.has(vs, G.Stage(), 0)) -> Rested(X2.Rested(q, n, b, lf, y, t, x), vs, rs):
  match q:
    case True{}:
      +us = {[V.Fact{Ma.Run(), A.Num{0}}, V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Ent(), A.Num{0}}, V.Fact{G.T(), A.Ptr{2n, 0}}] : V.Facts()}
      (L.knows(V.Un(us, rs), vs, G.Stage(), 0, r, {==}, hs), L.knows(V.Un(us, rs), vs, Ma.Run(), 0, r, {==}, {==}))
    case False{}:
      +us = {[V.Fact{Ma.Run(), A.Num{0}}, V.Fact{G.T(), A.Ptr{2n, 0}}] : V.Facts()}
      (L.knows(V.Un(us, rs), vs, G.Stage(), 0, r, {==}, hs), L.knows(V.Un(us, rs), vs, Ma.Run(), 0, r, {==}, {==}))

def unneeded(o: Bool, +n: Nat, +b: Bool, +z: U32, +lf: Bool, +y: U32, +t: U32, +x: U32, +vs: Xs(), +rs: A.Areas(), +r: L.Room(vs), +hs: Bt.Vars.has(vs, G.Stage(), 0), +ho: {o == True{} : Bool}) -> Rested(X2.Worked(o, n, b, z, lf, y, t, x), vs, rs):
  match o:
    case True{}:
      +us = {[V.Fact{Ma.Run(), A.Num{0}}, V.Fact{G.Fail(), A.Num{1}}, V.Fact{G.T(), A.Ptr{2n, 0}}] : V.Facts()}
      (L.knows(V.Un(us, rs), vs, G.Stage(), 0, r, {==}, hs), L.knows(V.Un(us, rs), vs, Ma.Run(), 0, r, {==}, {==}))
    case False{}:
      K.ff(Rested(X2.Worked(False{}, n, b, z, lf, y, t, x), vs, rs), ho)

def waits(hd: Y.Heard, +n: Nat, +b: Bool, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +x: U32, +vs: Xs(), +rs: A.Areas(), +r: L.Room(vs), +hs: Bt.Vars.has(vs, G.Stage(), 0), h: Waits(hd, x)) -> Rested(X2.Left(n, b, hd, me, w, lf, y, t, x), vs, rs):
  match hd h:
    case Y.Heard.none{} _:
      rested(Y.Here(me, w) && lf, n, b, lf, y, t, x, vs, rs, r, hs)
    case Y.Heard.value{} +h:
      unneeded(U32.is_ne(x, 0), n, b, 2, lf, y, t, x, vs, rs, r, hs, h)
    case Y.Heard.never{} +h:
      unneeded(U32.is_ne(x, 0), n, b, 3, lf, y, t, x, vs, rs, r, hs, h)

def offs(+n: Nat, b: Bool, +z: U32, +y: U32, +l: U32, +t: U32, +x: U32) -> Off(X2.Both(n, b, 4, z, y, l, t, x)):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))

# STATEMENT. v0, b0: before the first part of Work.start, which ends with ws and does not change the memory (./takes_text.bend). links, o, own: the links, the record that the lane waits for, and that of its own work. n: how many
# entries it has; the other words are those of ./work_whole_text.bend. sa: the start of its room
def Law() -> Type:
  @+v0: Xs() -> @+bs: Mm.Buffers -> @+ws: Xs() -> @+links: Nat -> @+o: Nat -> @+own: Nat -> @+s: U32 -> @+l: U32 -> @+b: Bool -> @+me: U32 -> @+w: U32 -> @+n: Nat -> @+hd: Y.Heard -> @+lf: Bool -> @+y: U32 -> @+t: U32 -> @+x: U32 -> @+sa: U32 ->
    {T.Code(X.First(), l, v0, bs) == Some{Me.St{ws, bs}} : End()} -> {W.Is.lent(me, 0) == True{} : Bool} -> X2.Fits(X2.Does.left{n, hd, lf, y, t, x}) -> Waits(hd, x) -> {V.Num(Y.Lanes(), l, ws, bs) == Some{w} : Maybe<&2, U32>} -> A.Areas.fine(X2.Areas(X2.Does.left{n, hd, lf, y, t, x}, links, o, own)) -> L.Room(ws) ->
      Bt.Vars.has(ws, G.Stage(), 0) -> L.Has.all(V.Un(X2.Facts(X2.Does.left{n, hd, lf, y, t, x}, s, b, me, 0, 0, 0), X2.Areas(X2.Does.left{n, hd, lf, y, t, x}, links, o, own)), ws) -> V.All(X2.Words(X2.Does.left{n, hd, lf, y, t, x}, b), X2.Areas(X2.Does.left{n, hd, lf, y, t, x}, links, o, own), s, bs) ->
        {Me.Read(bs, 0, U32.add(s, G.Reg.start())) == Some{sa} : Maybe<&2, U32>} ->
          R.Ends(T.Code(Dt.Rest(), l, v0, bs), X2.Left(n, b, hd, me, w, lf, y, t, x), ws, X2.Facts(X2.Does.left{n, hd, lf, y, t, x}, s, b, me, 0, 0, 0), bs, X2.Areas(X2.Does.left{n, hd, lf, y, t, x}, links, o, own), s, 0, U32.add(s, G.Reg.start()))

def left() -> Law():
  +v0 => +bs => +ws => +links => +o => +own => +s => +l => +b => +me => +w => +n => +hd => +lf => +y => +t => +x => +sa => +e => +hz => +hf => +hq => +hw => +fi => +r => +hs => +ha => +al => +reg =>
    +k = {X2.Does.left{n, hd, lf, y, t, x} : X2.Does}
    +rs = X2.Areas(k, links, o, own)
    +j = U32.add(s, G.Reg.start())
    +mi = {missed(X2.Words(k, b), rs, s, bs, fi, {==}, al, offs(n, b, Y.Heard.word(hd), y, Me.Bit(lf), t, x)) : R.Miss(X2.Words(k, b), rs, s, 0, j)}
    +u = Ww.whole()(v0)(bs)(ws)(bs)(links)(o)(own)(s)(l)(b)(me)(0)(0)(0)(w)(k)(0)(j)(Ws.goes()(v0)(bs)(ws)(bs)(l)(e))(hz)(hf)(hw)(fi)(r)(ha)(al)(mi)
    ends(X2.Left(n, b, hd, me, w, lf, y, t, x), l, v0, bs, ws, X2.Facts(k, s, b, me, 0, 0, 0), bs, rs, s, sa, r, reg, waits(hd, n, b, me, w, lf, y, t, x, ws, rs, r, hs, hq),
      (%Ww.helper.look()(k)(0)(0) : T.Until(T.Code(G.Work.start(), l, v0, bs), _, X2.Left(n, b, hd, me, w, lf, y, t, x), l, ws, X2.Facts(k, s, b, me, 0, 0, 0), bs, rs, s, 0, j); u))
