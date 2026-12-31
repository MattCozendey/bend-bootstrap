import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as Cd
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
import ./work_over.bend as Po
import ./work_over_text.bend as P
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

# when Work.start ends, so does the decision, with the same variables and the same memory. x: that Work.start leaves the register. The same is known of any word that no cell of z has: the word j of the buffer i
def ends(z: R.State, +n: U32, +v0: Xs(), +b0: Mm.Buffers, +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +sa: U32, +i: U32, +j: U32, +r: L.Room(vs), +ha: {Me.Read(bs, 0, U32.add(s, G.Reg.start())) == Some{sa} : Maybe<&2, U32>}, re: Rested(z, vs, rs),
    x: T.Until(T.Code(G.Work.start(), n, v0, b0), Ma.End(), z, n, vs, fs, bs, rs, s, 0, U32.add(s, G.Reg.start())), y: T.Until(T.Code(G.Work.start(), n, v0, b0), Ma.End(), z, n, vs, fs, bs, rs, s, i, j)) -> R.Ends(T.Code(Dt.Rest(), n, v0, b0), z, vs, fs, bs, rs, s, i, j):
  match z re x y:
    case R.State{+us, +ps} Tuple{+hs, +hr} Tuple{+ds, Tuple{+d, Tuple{_, Tuple{_, Tuple{+k1, _}}}}} Tuple{+cs, Tuple{+e, Tuple{+su, Tuple{+mi, +kj}}}}:
      +ws = L.Puts(V.Un(us, rs), vs)
      +m = {T.Code(G.Work.start(), n, v0, b0) : End()}
      +q = {Equal.cong(Me.St, Mm.Buffers, x => Cd.St.bs(x), Me.St{ws, ds}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{ws, ds}, Me.St{ws, cs}, Equal.trans(End(), Some{Me.St{ws, ds}}, m, Some{Me.St{ws, cs}}, Equal.sym(End(), m, Some{Me.St{ws, ds}}, d), e))) : {ds == cs : Mm.Buffers}}
      +reg = Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, U32.add(s, G.Reg.start())), Me.Read(bs, 0, U32.add(s, G.Reg.start())), Some{sa}, (%q : {Me.Read(_, 0, U32.add(s, G.Reg.start())) == Me.Read(bs, 0, U32.add(s, G.Reg.start())) : Maybe<&2, U32>}; k1), ha)
      (cs, (Equal.trans(End(), T.Code(Dt.Rest(), n, v0, b0), T.Code(Dt.Last(), n, ws, cs), Some{Me.St{ws, cs}},
        Equal.cong(End(), End(), m => T.Goes(m, Dt.Last(), n), T.Code(G.Work.start(), n, v0, b0), Some{Me.St{ws, cs}}, e), over(n, ws, cs, s, sa, hs, hr, base(us, vs, fs, ps, cs, rs, s, r, su), reg)), (su, (mi, kj))))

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
  @+v0: Xs() -> @+bs: Mm.Buffers -> @+ws: Xs() -> @+links: Nat -> @+o: Nat -> @+own: Nat -> @+s: U32 -> @+l: U32 -> @+b: Bool -> @+me: U32 -> @+w: U32 -> @+n: Nat -> @+hd: Y.Heard -> @+lf: Bool -> @+y: U32 -> @+t: U32 -> @+x: U32 -> @+sa: U32 -> @+i: U32 -> @+j: U32 ->
    {T.Code(X.First(), l, v0, bs) == Some{Me.St{ws, bs}} : End()} -> {W.Is.lent(me, 0) == True{} : Bool} -> X2.Fits(X2.Does.left{n, hd, lf, y, t, x}) -> Waits(hd, x) -> {V.Num(Y.Lanes(), l, ws, bs) == Some{w} : Maybe<&2, U32>} -> A.Areas.fine(X2.Areas(X2.Does.left{n, hd, lf, y, t, x}, links, o, own)) -> L.Room(ws) ->
      Bt.Vars.has(ws, G.Stage(), 0) -> L.Has.all(V.Un(X2.Facts(X2.Does.left{n, hd, lf, y, t, x}, s, b, me, 0, 0, 0), X2.Areas(X2.Does.left{n, hd, lf, y, t, x}, links, o, own)), ws) -> V.All(X2.Words(X2.Does.left{n, hd, lf, y, t, x}, b), X2.Areas(X2.Does.left{n, hd, lf, y, t, x}, links, o, own), s, bs) ->
        {Me.Read(bs, 0, U32.add(s, G.Reg.start())) == Some{sa} : Maybe<&2, U32>} -> R.Miss(X2.Words(X2.Does.left{n, hd, lf, y, t, x}, b), X2.Areas(X2.Does.left{n, hd, lf, y, t, x}, links, o, own), s, i, j) ->
          R.Ends(T.Code(Dt.Rest(), l, v0, bs), X2.Left(n, b, hd, me, w, lf, y, t, x), ws, X2.Facts(X2.Does.left{n, hd, lf, y, t, x}, s, b, me, 0, 0, 0), bs, X2.Areas(X2.Does.left{n, hd, lf, y, t, x}, links, o, own), s, i, j)

def left() -> Law():
  +v0 => +bs => +ws => +links => +o => +own => +s => +l => +b => +me => +w => +n => +hd => +lf => +y => +t => +x => +sa => +i => +c => +e => +hz => +hf => +hq => +hw => +fi => +r => +hs => +ha => +al => +reg => +mj =>
    +k = {X2.Does.left{n, hd, lf, y, t, x} : X2.Does}
    +rs = X2.Areas(k, links, o, own)
    +j = U32.add(s, G.Reg.start())
    +mi = {missed(X2.Words(k, b), rs, s, bs, fi, {==}, al, offs(n, b, Y.Heard.word(hd), y, Me.Bit(lf), t, x)) : R.Miss(X2.Words(k, b), rs, s, 0, j)}
    +u = Ww.whole()(v0)(bs)(ws)(bs)(links)(o)(own)(s)(l)(b)(me)(0)(0)(0)(w)(k)(0)(j)(Ws.goes()(v0)(bs)(ws)(bs)(l)(e))(hz)(hf)(hw)(fi)(r)(ha)(al)(mi)
    +u2 = Ww.whole()(v0)(bs)(ws)(bs)(links)(o)(own)(s)(l)(b)(me)(0)(0)(0)(w)(k)(i)(c)(Ws.goes()(v0)(bs)(ws)(bs)(l)(e))(hz)(hf)(hw)(fi)(r)(ha)(al)(mj)
    ends(X2.Left(n, b, hd, me, w, lf, y, t, x), l, v0, bs, ws, X2.Facts(k, s, b, me, 0, 0, 0), bs, rs, s, sa, i, c, r, reg, waits(hd, n, b, me, w, lf, y, t, x, ws, rs, r, hs, hq),
      (%Ww.helper.look()(k)(0)(0) : T.Until(T.Code(G.Work.start(), l, v0, bs), _, X2.Left(n, b, hd, me, w, lf, y, t, x), l, ws, X2.Facts(k, s, b, me, 0, 0, 0), bs, rs, s, 0, j); u),
      (%Ww.helper.look()(k)(0)(0) : T.Until(T.Code(G.Work.start(), l, v0, bs), _, X2.Left(n, b, hd, me, w, lf, y, t, x), l, ws, X2.Facts(k, s, b, me, 0, 0, 0), bs, rs, s, i, c); u2))

# No result: its own record is not read
# -------------------------------------

def None.facts(+s: U32, +b: Bool, +n: Nat, +me: U32) -> V.Facts():
  Con{V.Fact{G.Aside(), A.Num{0}}, Con{V.Fact{G.Fail(), A.Num{0}}, Con{V.Fact{G.Wish(), A.Num{0}}, Y.Facts(s, b, n, me)}}}

# q: the lane is free now. Else it waits on
def None.sets(q: Bool) -> V.Facts():
  match q:
    case True{}:
      [V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Ent(), A.Num{0}}, V.Fact{G.T(), A.Ptr{2n, 0}}]
    case False{}:
      [V.Fact{G.T(), A.Ptr{2n, 0}}]

def None.words(+q: Bool, +n: Nat, +b: Bool, +lf: Bool, +y: U32, +t: U32) -> V.Cells():
  Y.Words(n, b, Bool.pick(U32, q, 0, 4), 0, y, Me.Bit(lf), Bool.pick(U32, q, 1, t))

def None.after(+q: Bool, +n: Nat, +b: Bool, +lf: Bool, +y: U32, +t: U32) -> R.State:
  R.State{Con{V.Fact{Ma.Run(), A.Num{0}}, None.sets(q)}, None.words(q, n, b, lf, y, t)}

def few(+links: Nat, +o: Nat, h: A.Areas.fine(Y.Areas(links, o))) -> A.Areas.fine(P.Areas.few(links)):
  (f0, ((a1, _), (f1, _))) = h
  (f0, ((a1, Unit{}), (f1, (Unit{}, Unit{}))))

def none.look(q: Bool, +ws: Xs(), +rs: A.Areas(), +i: U32, +x: U32, +n: {Bt.Numbers.has([G.Join(), G.Ripe(), G.Fc(), G.Ent(), G.T()], i) == False{} : Bool}, +r: L.Room(ws), +h: Bt.Vars.has(ws, i, x)) -> Bt.Vars.has(L.Puts(V.Un(None.sets(q), rs), ws), i, x):
  match q:
    case True{}:
      K.p2.fst(Bt.Vars.has(L.Puts(V.Un(None.sets(True{}), rs), ws), i, x), Unit, L.keep([L.Known{i, x}], V.Un(None.sets(True{}), rs), [G.Join(), G.Ripe(), G.Fc(), G.Ent(), G.T()], ws, r, {==}, {==}, (h, Unit{}), (n, Unit{})))
    case False{}:
      K.p2.fst(Bt.Vars.has(L.Puts(V.Un(None.sets(False{}), rs), ws), i, x), Unit, L.keep([L.Known{i, x}], V.Un(None.sets(False{}), rs), [G.Join(), G.Ripe(), G.Fc(), G.Ent(), G.T()], ws, r, {==}, {==}, (h, Unit{}), (n, Unit{})))

def none.ok(q: Bool, +rs: A.Areas()) -> L.Yes(L.Sets.ok(V.Un(Con{V.Fact{Ma.Run(), A.Num{0}}, None.sets(q)}, rs))):
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def none.base(q: Bool, +ws: Xs(), +rs: A.Areas(), +s: U32, +h: Bt.Vars.has(ws, G.Base(), s)) -> {L.Look(V.Un(Con{V.Fact{Ma.Run(), A.Num{0}}, None.sets(q)}, rs), ws, G.Base()) == Some{s} : Maybe<&2, U32>}:
  match q:
    case True{}:
      h
    case False{}:
      h

def none.does(q: Bool) -> {U32.is_eq(Bool.pick(U32, q, 0, 4), 1) == False{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def none.part(+q: Bool, +ws: Xs(), +cs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +fi: A.Areas.fine(Y.Areas(links, o)), +r: L.Room(ws), +ha: L.Has.all(V.Un(None.facts(s, b, n, me), Y.Areas(links, o)), ws), +al: V.All(None.words(q, n, b, lf, y, t), Y.Areas(links, o), s, cs)) ->
    {T.Code(W.Part(), l, L.Puts(V.Un(None.sets(q), Y.Areas(links, o)), ws), cs) == Some{Me.St{L.Puts(V.Un(Con{V.Fact{Ma.Run(), A.Num{0}}, None.sets(q)}, Y.Areas(links, o)), ws), cs}} : End()}:
  match ha al:
    case Tuple{+a, Tuple{+f, Tuple{+w, Tuple{+re, Tuple{+ba, Tuple{+bk, _}}}}}} Tuple{+a0, _}:
      +rs = Y.Areas(links, o)
      +vs = L.Puts(V.Un(None.sets(q), rs), ws)
      Po.idles()(vs)(cs)(links)(s)(l)(b)(Bool.pick(U32, q, 0, 4))(0)(0)(0)(none.does(q))(few(links, o, fi))(L.room.puts(V.Un(None.sets(q), rs), ws, r))(
        (none.look(q, ws, rs, G.Rel(), A.Real(A.Wrd{1n, 0}, rs), {==}, r, re), (none.look(q, ws, rs, G.Base(), s, {==}, r, ba), (none.look(q, ws, rs, G.Bank(), Me.Bit(b), {==}, r, bk), (none.look(q, ws, rs, G.Aside(), 0, {==}, r, a), (none.look(q, ws, rs, G.Fail(), 0, {==}, r, f), (none.look(q, ws, rs, G.Wish(), 0, {==}, r, w), Unit{})))))))((a0, Unit{}))

# what ./leave_end_text.bend says of it
def Leaves(+q: Bool, +ws: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +i: U32, +j: U32) -> Data:
  T.Until(T.Code(W.Second(), l, ws, bs), W.Part(), R.State{None.sets(q), None.words(q, n, b, lf, y, t)}, l, ws, Y.Facts(s, b, n, me), bs, Y.Areas(links, o), s, i, j)

def none.sets(q: Bool) -> {Bool.pick(V.Facts(), q, [V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Ent(), A.Num{0}}, V.Fact{G.T(), A.Ptr{2n, 0}}], [V.Fact{G.T(), A.Ptr{2n, 0}}]) == None.sets(q) : V.Facts()}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def none.start(+q: Bool, +v0: Xs(), +ws: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +i: U32, +j: U32, +e: {T.Code(X.First(), l, v0, bs) == Some{Me.St{ws, bs}} : End()}, +fi: A.Areas.fine(Y.Areas(links, o)), +r: L.Room(ws), +ha: L.Has.all(V.Un(None.facts(s, b, n, me), Y.Areas(links, o)), ws), +hb: Bt.Vars.has(ws, G.Base(), s), u: Leaves(q, ws, bs, links, o, s, l, b, me, n, lf, y, t, i, j)) ->
    T.Until(T.Code(G.Work.start(), l, v0, bs), Ma.End(), None.after(q, n, b, lf, y, t), l, ws, None.facts(s, b, n, me), bs, Y.Areas(links, o), s, i, j):
  match u:
    case Tuple{+cs, Tuple{+go, Tuple{Tuple{_, Tuple{_, Tuple{_, +al}}}, more}}}:
      +rs = Y.Areas(links, o)
      +ys = L.Puts(V.Un(Con{V.Fact{Ma.Run(), A.Num{0}}, None.sets(q)}, rs), ws)
      (cs, (K.trans3(End(), T.Code(G.Work.start(), l, v0, bs), T.Code(W.Second(), l, ws, bs), T.Code(W.Part(), l, L.Puts(V.Un(None.sets(q), rs), ws), cs), Some{Me.St{ys, cs}}, Ws.goes()(v0)(bs)(ws)(bs)(l)(e), go, none.part(q, ws, cs, links, o, s, l, b, me, n, lf, y, t, fi, r, ha, al)),
        ((ha, (none.ok(q, rs), (none.base(q, ws, rs, s, hb), al))), more)))

def none.rested(q: Bool, +n: Nat, +b: Bool, +lf: Bool, +y: U32, +t: U32, +vs: Xs(), +rs: A.Areas(), +r: L.Room(vs), +hs: Bt.Vars.has(vs, G.Stage(), 0)) -> Rested(None.after(q, n, b, lf, y, t), vs, rs):
  match q:
    case True{}:
      +us = {Con{V.Fact{Ma.Run(), A.Num{0}}, None.sets(True{})} : V.Facts()}
      (L.knows(V.Un(us, rs), vs, G.Stage(), 0, r, {==}, hs), L.knows(V.Un(us, rs), vs, Ma.Run(), 0, r, {==}, {==}))
    case False{}:
      +us = {Con{V.Fact{Ma.Run(), A.Num{0}}, None.sets(False{})} : V.Facts()}
      (L.knows(V.Un(us, rs), vs, G.Stage(), 0, r, {==}, hs), L.knows(V.Un(us, rs), vs, Ma.Run(), 0, r, {==}, {==}))

def none.off(+n: Nat, b: Bool, +y: U32, +l: U32, +t: U32) -> Off(Y.Words(n, b, 4, 0, y, l, t)):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))

# STATEMENT. As Law, when the record says nothing
def None.law() -> Type:
  @+v0: Xs() -> @+bs: Mm.Buffers -> @+ws: Xs() -> @+links: Nat -> @+o: Nat -> @+s: U32 -> @+l: U32 -> @+b: Bool -> @+me: U32 -> @+w: U32 -> @+n: Nat -> @+lf: Bool -> @+y: U32 -> @+t: U32 -> @+sa: U32 -> @+i: U32 -> @+j: U32 ->
    {T.Code(X.First(), l, v0, bs) == Some{Me.St{ws, bs}} : End()} -> {W.Is.lent(me, 0) == True{} : Bool} -> L.Yes(Nat.is_le(1n, n)) -> L.Yes(Nat.is_le(n, 8n)) -> {V.Num(Y.Lanes(), l, ws, bs) == Some{w} : Maybe<&2, U32>} -> A.Areas.fine(Y.Areas(links, o)) -> L.Room(ws) ->
      Bt.Vars.has(ws, G.Stage(), 0) -> L.Has.all(V.Un(None.facts(s, b, n, me), Y.Areas(links, o)), ws) -> V.All(Y.Words(n, b, 4, 0, y, Me.Bit(lf), t), Y.Areas(links, o), s, bs) -> {Me.Read(bs, 0, U32.add(s, G.Reg.start())) == Some{sa} : Maybe<&2, U32>} -> R.Miss(Y.Words(n, b, 4, 0, y, Me.Bit(lf), t), Y.Areas(links, o), s, i, j) ->
        R.Ends(T.Code(Dt.Rest(), l, v0, bs), None.after(Y.Here(me, w) && lf, n, b, lf, y, t), ws, None.facts(s, b, n, me), bs, Y.Areas(links, o), s, i, j)

def none.facts(+s: U32, +b: Bool, +n: Nat, +me: U32, +rs: A.Areas(), +ws: Xs(), h: L.Has.all(V.Un(None.facts(s, b, n, me), rs), ws)) -> K.P2(Bt.Vars.has(ws, G.Aside(), 0), K.P2(Bt.Vars.has(ws, G.Base(), s), L.Has.all(V.Un(Y.Facts(s, b, n, me), rs), ws))):
  (a, (_, (_, (+re, (+ba, more))))) = h
  (a, (ba, (re, (ba, more))))

def none.go(+v0: Xs(), +bs: Mm.Buffers, +ws: Xs(), +links: Nat, +o: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +w: U32, +n: Nat, +lf: Bool, +y: U32, +t: U32, +sa: U32, +i: U32, +c: U32, +e: {T.Code(X.First(), l, v0, bs) == Some{Me.St{ws, bs}} : End()}, +hz: {W.Is.lent(me, 0) == True{} : Bool}, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(Y.Lanes(), l, ws, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(Y.Areas(links, o)), +r: L.Room(ws),
    +hs: Bt.Vars.has(ws, G.Stage(), 0), +ha: L.Has.all(V.Un(None.facts(s, b, n, me), Y.Areas(links, o)), ws), +al: V.All(Y.Words(n, b, 4, 0, y, Me.Bit(lf), t), Y.Areas(links, o), s, bs), +reg: {Me.Read(bs, 0, U32.add(s, G.Reg.start())) == Some{sa} : Maybe<&2, U32>}, +mj: R.Miss(Y.Words(n, b, 4, 0, y, Me.Bit(lf), t), Y.Areas(links, o), s, i, c), f: K.P2(Bt.Vars.has(ws, G.Aside(), 0), K.P2(Bt.Vars.has(ws, G.Base(), s), L.Has.all(V.Un(Y.Facts(s, b, n, me), Y.Areas(links, o)), ws)))) ->
      R.Ends(T.Code(Dt.Rest(), l, v0, bs), None.after(Y.Here(me, w) && lf, n, b, lf, y, t), ws, None.facts(s, b, n, me), bs, Y.Areas(links, o), s, i, c):
  match f:
    case Tuple{+as0, Tuple{+hb, +hy}}:
      +rs = Y.Areas(links, o)
      +q = {Y.Here(me, w) && lf : Bool}
      +j = U32.add(s, G.Reg.start())
      +fs = None.facts(s, b, n, me)
      +u = {(%none.sets(q) : T.Until(T.Code(W.Second(), l, ws, bs), W.Part(), R.State{_, None.words(q, n, b, lf, y, t)}, l, ws, Y.Facts(s, b, n, me), bs, rs, s, 0, j);
        Ws.lefts()(ws)(bs)(links)(o)(s)(l)(n)(b)(Y.Heard.none{})(me)(0)(w)(lf)(y)(t)(0)(j)(hz)(as0)(h1)(h8)(hw)(fi)(r)(hy)(al)(missed(Y.Words(n, b, 4, 0, y, Me.Bit(lf), t), rs, s, bs, fi, {==}, al, none.off(n, b, y, Me.Bit(lf), t)))) : Leaves(q, ws, bs, links, o, s, l, b, me, n, lf, y, t, 0, j)}
      +u2 = {(%none.sets(q) : T.Until(T.Code(W.Second(), l, ws, bs), W.Part(), R.State{_, None.words(q, n, b, lf, y, t)}, l, ws, Y.Facts(s, b, n, me), bs, rs, s, i, c);
        Ws.lefts()(ws)(bs)(links)(o)(s)(l)(n)(b)(Y.Heard.none{})(me)(0)(w)(lf)(y)(t)(i)(c)(hz)(as0)(h1)(h8)(hw)(fi)(r)(hy)(al)(mj)) : Leaves(q, ws, bs, links, o, s, l, b, me, n, lf, y, t, i, c)}
      ends(None.after(q, n, b, lf, y, t), l, v0, bs, ws, fs, bs, rs, s, sa, i, c, r, reg, none.rested(q, n, b, lf, y, t, ws, rs, r, hs), none.start(q, v0, ws, bs, links, o, s, l, b, me, n, lf, y, t, 0, j, e, fi, r, ha, hb, u), none.start(q, v0, ws, bs, links, o, s, l, b, me, n, lf, y, t, i, c, e, fi, r, ha, hb, u2))

def none() -> None.law():
  +v0 => +bs => +ws => +links => +o => +s => +l => +b => +me => +w => +n => +lf => +y => +t => +sa => +i => +j => +e => +hz => +h1 => +h8 => +hw => +fi => +r => +hs => +ha => +al => +reg => +mj =>
    none.go(v0, bs, ws, links, o, s, l, b, me, w, n, lf, y, t, sa, i, j, e, hz, h1, h8, hw, fi, r, hs, ha, al, reg, mj, none.facts(s, b, n, me, Y.Areas(links, o), ws, ha))
