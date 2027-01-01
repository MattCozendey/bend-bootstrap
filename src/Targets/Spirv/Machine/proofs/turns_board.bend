import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./operand.bend as O
import ./floats/numbers.bend as Fn
import ./assign.bend as A
import ./board_text.bend as Bt
import ./columns.bend as C
import ./search.bend as S
import ./lets.bend as L
import ./find.bend as F
import ./sees.bend as V
import ./pass.bend as Pa

# The pass as one piece of code
# =============================

def Xs() -> Data:
  List<&2, U32>

# what stays, and what grows: n lanes are read
def Halves(+xs: Xs(), +n: Nat) -> L.Sets():
  [L.Known{G.FL(), Pa.Lower(0n, xs, n)}, L.Known{G.FH(), Pa.Upper(0n, xs, n)}, L.Known{G.OL(), Pa.Lower(2n, xs, n)}, L.Known{G.OH(), Pa.Upper(2n, xs, n)}, L.Known{G.PL(), Pa.Lower(3n, xs, n)}, L.Known{G.PH(), Pa.Upper(3n, xs, n)},
    L.Known{G.QL(), Pa.Lower(4n, xs, n)}, L.Known{G.QH(), Pa.Upper(4n, xs, n)}]

def Fixed(+l: Nat, +two: Nat, +b: Bool, +xs: Xs()) -> L.Sets():
  [L.Known{G.J(), Gr.U(List.length(&2, U32, xs))}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, L.Known{Ma.Two(), Gr.U(two)}, L.Known{G.Bank(), Me.Bit(b)}, L.Known{Ma.Run(), 1}]

def Sums(+xs: Xs(), +n: Nat) -> L.Sets():
  [L.Known{G.T2(), Bt.Pages(A.First(n, xs), 0)}, L.Known{G.U0(), Bt.Full(A.First(n, xs), 0)}]

# before a pass. t: its number, as the variable Stage has it
def Kept(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +n: Nat, +t: U32) -> L.Sets():
  Con{L.Known{G.Stage(), t}, L.And.more(Halves(xs, n), Fixed(l, two, b, xs))}

def Known(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +n: Nat, +t: U32) -> L.Sets():
  L.And.more(Sums(xs, n), Kept(l, two, b, xs, n, t))

def At(+vs: Xs(), +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +n: Nat, +t: U32) -> Data:
  K.P2(L.Room(vs), L.Has.all(Known(l, two, b, xs, n, t), vs))

# The code
# --------

def Low() -> Sh.Exp:
  Ma.Lt(G.V(G.CH()), G.K(32))

def Moved(+e: U32) -> Sh.Exp:
  Ma.Shift(Sh.Bin.shl{}, G.V(e), G.V(G.CH()))

def ToL(+v: U32, +e: U32) -> Sh.Exp:
  Ma.Join(G.V(v), Ma.Or0(Low(), Moved(e)))

def ToH(+v: U32, +e: U32) -> Sh.Exp:
  Ma.Join(G.V(v), G.Pick(Low(), G.K(0), Moved(e)))

def Next.exp() -> Sh.Exp:
  G.Pick(Ma.Lt(Ma.Add(G.V(G.CH()), G.K(8)), G.V(G.J())), Ma.Add(G.V(G.Stage()), G.K(1)), G.K(9))

def T9() -> Sh.Code:
  Ma.Let(G.Stage(), Next.exp(), Ma.End())

def T8() -> Sh.Code:
  Ma.Let(G.QH(), ToH(G.QH(), 82), T9())

def T7() -> Sh.Code:
  Ma.Let(G.QL(), ToL(G.QL(), 82), T8())

def T6() -> Sh.Code:
  Ma.Let(G.PH(), ToH(G.PH(), 81), T7())

def T5() -> Sh.Code:
  Ma.Let(G.PL(), ToL(G.PL(), 81), T6())

def T4() -> Sh.Code:
  Ma.Let(G.OH(), ToH(G.OH(), 80), T5())

def T3() -> Sh.Code:
  Ma.Let(G.OL(), ToL(G.OL(), 80), T4())

def T2() -> Sh.Code:
  Ma.Let(G.FH(), ToH(G.FH(), 79), T3())

def Tail() -> Sh.Code:
  Ma.Let(G.FL(), ToL(G.FL(), 79), T2())

def Main() -> Sh.Code:
  G.Seq(Pa.Reads(8n, 0n), Tail())

def Zeros() -> Sh.Code:
  Ma.Let(79, G.K(0), Ma.Let(80, G.K(0), Ma.Let(81, G.K(0), Ma.Let(82, G.K(0), Ma.End()))))

def Zeros.then() -> Sh.Code:
  Ma.Let(79, G.K(0), Ma.Let(80, G.K(0), Ma.Let(81, G.K(0), Ma.Let(82, G.K(0), Main()))))

def First.exp() -> Sh.Exp:
  Ma.Shl(Ma.Sub(G.V(G.Stage()), G.K(1)), 3)

def Pass() -> Sh.Code:
  Ma.Let(G.CH(), First.exp(), Zeros.then())

def pass.is() -> {Pass() == G.Group.slice(G.Board.pass()) : Sh.Code}:
  {==}

# The start of a pass
# -------------------

def Begun(+ch: Nat, +us: L.Sets()) -> L.Sets():
  Con{L.Known{82, 0}, Con{L.Known{81, 0}, Con{L.Known{80, 0}, Con{L.Known{79, 0}, Con{L.Known{G.CH(), Gr.U(ch)}, us}}}}}

def first.is(+s: Nat, +h: Li.Le(1n+s, 8n)) -> {Some{O.Left(U32.sub(Gr.U(1n+s), 1), 3n)} == Some{Gr.U(Pa.Start(s))} : Maybe<&2, U32>}:
  %Equal.sym(U32, U32.sub(Gr.U(1n+s), Gr.U(1n)), Gr.U(Nat.sub(1n+s, 1n)), F.sub.small(1n+s, 1n, K.le.of_zero(s))) : {Some{O.Left(_, 3n)} == Some{Gr.U(Pa.Start(s))} : Maybe<&2, U32>}
  %Equal.sym(Nat, Nat.sub(s, 0n), s, K.sub.zero(s)) : {Some{O.Left(Gr.U(_), 3n)} == Some{Gr.U(Pa.Start(s))} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, O.Left(Gr.U(s), 3n), Gr.U(Pa.Start(s)), Fn.left(3n, s))

def begun(+n: U32, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +s: Nat, +vs: Xs(), +bs: Mm.Buffers, +h: Li.Le(1n+s, 8n), +r: L.Room(vs), +kn: L.Has.all(Known(l, two, b, xs, Pa.Start(s), Gr.U(1n+s)), vs)) ->
    {Me.Code.run(Pass(), n, 0, 0, vs, bs) == Me.Code.run(Main(), n, 0, 0, L.Puts(Begun(Pa.Start(s), Known(l, two, b, xs, Pa.Start(s), Gr.U(1n+s))), vs), bs) : Maybe<&2, Me.St>}:
  +ch = Pa.Start(s)
  +us = Known(l, two, b, xs, ch, Gr.U(1n+s))
  +u1 : L.Sets() = Con{L.Known{G.CH(), Gr.U(ch)}, us}
  +end = Me.Code.run(Main(), n, 0, 0, L.Puts(Begun(ch, us), vs), bs)
  %L.selfs(us, vs, kn) : {Me.Code.run(Pass(), n, 0, 0, _, bs) == end : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Pass(), n, 0, 0, L.Puts(us, vs), bs), Me.Code.run(Zeros.then(), n, 0, 0, L.Puts(u1, vs), bs), end, L.set(G.CH(), First.exp(), Zeros.then(), n, us, vs, bs, Gr.U(ch), r, {==}, first.is(s, h)), {==})

def at.begun(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +t: U32, +vs: Xs(), +r: L.Room(vs)) -> V.At(L.Puts(Begun(ch, Known(l, two, b, xs, ch, t)), vs), l, two, b, xs, ch, 0n):
  +us = Begun(ch, Known(l, two, b, xs, ch, t))
  +e = K.add.zero(ch)
  V.at.over(us, vs, l, two, b, xs, ch, 0n, r, {==}, {==}, {==}, {==}, {==}, (%Equal.sym(Nat, Nat.add(ch, 0n), ch, e) : {L.Look(us, vs, G.T2()) == Some{Bt.Pages(A.First(_, xs), 0)} : Maybe<&2, U32>}; {==}),
    (%Equal.sym(Nat, Nat.add(ch, 0n), ch, e) : {L.Look(us, vs, G.U0()) == Some{Bt.Full(A.First(_, xs), 0)} : Maybe<&2, U32>}; {==}), {==}, {==}, {==}, {==}, {==}, {==})

# The end of a pass
# -----------------

# all that is known after the reads
def Read(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +t: U32) -> L.Sets():
  L.And.more(V.Known(l, two, b, xs, ch, 8n), Kept(l, two, b, xs, ch, t))

def Next(+n: Nat, +t: U32, +xs: Xs()) -> U32:
  Me.Pick(Me.Bit(Nat.is_lt(n, List.length(&2, U32, xs))), U32.add(t, 1), 9)

def Joins(+xs: Xs(), +n: Nat, +t: U32, +us: L.Sets()) -> L.Sets():
  Con{L.Known{G.Stage(), Next(n, t, xs)}, Con{L.Known{G.QH(), Pa.Upper(4n, xs, n)}, Con{L.Known{G.QL(), Pa.Lower(4n, xs, n)}, Con{L.Known{G.PH(), Pa.Upper(3n, xs, n)}, Con{L.Known{G.PL(), Pa.Lower(3n, xs, n)},
    Con{L.Known{G.OH(), Pa.Upper(2n, xs, n)}, Con{L.Known{G.OL(), Pa.Lower(2n, xs, n)}, Con{L.Known{G.FH(), Pa.Upper(0n, xs, n)}, Con{L.Known{G.FL(), Pa.Lower(0n, xs, n)}, us}}}}}}}}}

def next.is(+ch: Nat, +t: U32, +xs: Xs(), +hc: S.Small(8n+ch), +sx: S.Small(List.length(&2, U32, xs))) ->
    {Some{Me.Pick(Me.Bit(U32.is_lt(U32.add(Gr.U(ch), 8), Gr.U(List.length(&2, U32, xs)))), U32.add(t, 1), 9)} == Some{Next(8n+ch, t, xs)} : Maybe<&2, U32>}:
  +m = List.length(&2, U32, xs)
  %Gr.nat(ch, 8n) : {Some{Me.Pick(Me.Bit(U32.is_lt(_, Gr.U(m))), U32.add(t, 1), 9)} == Some{Next(8n+ch, t, xs)} : Maybe<&2, U32>}
  %K.add.comm(8n, ch) : {Some{Me.Pick(Me.Bit(U32.is_lt(Gr.U(_), Gr.U(m))), U32.add(t, 1), 9)} == Some{Next(8n+ch, t, xs)} : Maybe<&2, U32>}
  Equal.cong(Bool, Maybe<&2, U32>, x => Some{Me.Pick(Me.Bit(x), U32.add(t, 1), 9)}, U32.is_lt(Gr.U(8n+ch), Gr.U(m)), Nat.is_lt(8n+ch, m), F.lt.small(8n+ch, m, hc, sx))

def lo(+k: Nat, +xs: Xs(), +ch: Nat, j: Pa.Joined(k, xs, ch)) -> {Pa.JL(Pa.Shifted(Pa.Eight(k, xs, ch), ch), U32.is_lt(Gr.U(ch), 32), Pa.Lower(k, xs, ch)) == Some{Pa.Lower(k, xs, 8n+ch)} : Maybe<&2, U32>}:
  match j:
    case (a, _):
      a

def hi(+k: Nat, +xs: Xs(), +ch: Nat, j: Pa.Joined(k, xs, ch)) -> {Pa.JH(Pa.Shifted(Pa.Eight(k, xs, ch), ch), U32.is_lt(Gr.U(ch), 32), Pa.Upper(k, xs, ch)) == Some{Pa.Upper(k, xs, 8n+ch)} : Maybe<&2, U32>}:
  match j:
    case (_, a):
      a

def tail(+n: U32, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +s: Nat, +t: U32, +vs: Xs(), +bs: Mm.Buffers, +h: Li.Le(1n+s, 8n), +hc: S.Small(8n+Pa.Start(s)), +sx: S.Small(List.length(&2, U32, xs)), +r: L.Room(vs)) ->
    {Me.Code.run(Tail(), n, 0, 0, L.Puts(Read(l, two, b, xs, Pa.Start(s), t), vs), bs) == Some{Me.St{L.Puts(Joins(xs, 8n+Pa.Start(s), t, Read(l, two, b, xs, Pa.Start(s), t)), vs), bs}} : Maybe<&2, Me.St>}:
  +ch = Pa.Start(s)
  +m : Nat = 8n+ch
  +j0 = Pa.joined(0n, xs, ch, Pa.half(s, h))
  +j2 = Pa.joined(2n, xs, ch, Pa.half(s, h))
  +j3 = Pa.joined(3n, xs, ch, Pa.half(s, h))
  +j4 = Pa.joined(4n, xs, ch, Pa.half(s, h))
  +u0 = Read(l, two, b, xs, ch, t)
  +u1 : L.Sets() = Con{L.Known{G.FL(), Pa.Lower(0n, xs, m)}, u0}
  +u2 : L.Sets() = Con{L.Known{G.FH(), Pa.Upper(0n, xs, m)}, u1}
  +u3 : L.Sets() = Con{L.Known{G.OL(), Pa.Lower(2n, xs, m)}, u2}
  +u4 : L.Sets() = Con{L.Known{G.OH(), Pa.Upper(2n, xs, m)}, u3}
  +u5 : L.Sets() = Con{L.Known{G.PL(), Pa.Lower(3n, xs, m)}, u4}
  +u6 : L.Sets() = Con{L.Known{G.PH(), Pa.Upper(3n, xs, m)}, u5}
  +u7 : L.Sets() = Con{L.Known{G.QL(), Pa.Lower(4n, xs, m)}, u6}
  +u8 : L.Sets() = Con{L.Known{G.QH(), Pa.Upper(4n, xs, m)}, u7}
  +end = {Some{Me.St{L.Puts(Joins(xs, m, t, u0), vs), bs}} : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Tail(), n, 0, 0, L.Puts(u0, vs), bs), Me.Code.run(T2(), n, 0, 0, L.Puts(u1, vs), bs), end, L.set(G.FL(), ToL(G.FL(), 79), T2(), n, u0, vs, bs, Pa.Lower(0n, xs, m), r, {==}, lo(0n, xs, ch, j0)),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(T2(), n, 0, 0, L.Puts(u1, vs), bs), Me.Code.run(T3(), n, 0, 0, L.Puts(u2, vs), bs), end, L.set(G.FH(), ToH(G.FH(), 79), T3(), n, u1, vs, bs, Pa.Upper(0n, xs, m), r, {==}, hi(0n, xs, ch, j0)),
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(T3(), n, 0, 0, L.Puts(u2, vs), bs), Me.Code.run(T4(), n, 0, 0, L.Puts(u3, vs), bs), end, L.set(G.OL(), ToL(G.OL(), 80), T4(), n, u2, vs, bs, Pa.Lower(2n, xs, m), r, {==}, lo(2n, xs, ch, j2)),
        Equal.trans(Maybe<&2, Me.St>, Me.Code.run(T4(), n, 0, 0, L.Puts(u3, vs), bs), Me.Code.run(T5(), n, 0, 0, L.Puts(u4, vs), bs), end, L.set(G.OH(), ToH(G.OH(), 80), T5(), n, u3, vs, bs, Pa.Upper(2n, xs, m), r, {==}, hi(2n, xs, ch, j2)),
          Equal.trans(Maybe<&2, Me.St>, Me.Code.run(T5(), n, 0, 0, L.Puts(u4, vs), bs), Me.Code.run(T6(), n, 0, 0, L.Puts(u5, vs), bs), end, L.set(G.PL(), ToL(G.PL(), 81), T6(), n, u4, vs, bs, Pa.Lower(3n, xs, m), r, {==}, lo(3n, xs, ch, j3)),
            Equal.trans(Maybe<&2, Me.St>, Me.Code.run(T6(), n, 0, 0, L.Puts(u5, vs), bs), Me.Code.run(T7(), n, 0, 0, L.Puts(u6, vs), bs), end, L.set(G.PH(), ToH(G.PH(), 81), T7(), n, u5, vs, bs, Pa.Upper(3n, xs, m), r, {==}, hi(3n, xs, ch, j3)),
              Equal.trans(Maybe<&2, Me.St>, Me.Code.run(T7(), n, 0, 0, L.Puts(u6, vs), bs), Me.Code.run(T8(), n, 0, 0, L.Puts(u7, vs), bs), end, L.set(G.QL(), ToL(G.QL(), 82), T8(), n, u6, vs, bs, Pa.Lower(4n, xs, m), r, {==}, lo(4n, xs, ch, j4)),
                Equal.trans(Maybe<&2, Me.St>, Me.Code.run(T8(), n, 0, 0, L.Puts(u7, vs), bs), Me.Code.run(T9(), n, 0, 0, L.Puts(u8, vs), bs), end, L.set(G.QH(), ToH(G.QH(), 82), T9(), n, u7, vs, bs, Pa.Upper(4n, xs, m), r, {==}, hi(4n, xs, ch, j4)),
                  L.set(G.Stage(), Next.exp(), Ma.End(), n, u8, vs, bs, Next(m, t, xs), r, {==}, next.is(ch, t, xs, hc, sx))))))))))

# a pass
# ------

def Passed(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +n: Nat, +t: U32, +vs: Xs(), +bs: Mm.Buffers) -> Type:
  Sigma<Xs(), ws => {Me.Code.run(Pass(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>} & At(ws, l, two, b, xs, n, Next(n, t, xs)) & Bt.Vars.but(Bt.Read.vars(), vs, ws)>

def at.passed(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +t: U32, +vs: Xs(), +r: L.Room(vs)) -> At(L.Puts(Joins(xs, 8n+ch, t, Read(l, two, b, xs, ch, t)), vs), l, two, b, xs, 8n+ch, Next(8n+ch, t, xs)):
  +us = Joins(xs, 8n+ch, t, Read(l, two, b, xs, ch, t))
  +e = K.add.comm(ch, 8n)
  (L.room.puts(us, vs, r), L.looks(Known(l, two, b, xs, 8n+ch, Next(8n+ch, t, xs)), us, vs, r, {==},
    ((%e : {L.Look(us, vs, G.T2()) == Some{Bt.Pages(A.First(_, xs), 0)} : Maybe<&2, U32>}; {==}), ((%e : {L.Look(us, vs, G.U0()) == Some{Bt.Full(A.First(_, xs), 0)} : Maybe<&2, U32>}; {==}),
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))

def pass.end(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +s: Nat, +t: U32, +vs: Xs(), +us: Xs(), +bs: Mm.Buffers, +h: Li.Le(1n+s, 8n), +hc: S.Small(8n+Pa.Start(s)), +sx: S.Small(List.length(&2, U32, xs)),
    +run: {Me.Code.run(Pass(), Gr.U(l), 0, 0, vs, bs) == Me.Code.run(Main(), Gr.U(l), 0, 0, us, bs) : Maybe<&2, Me.St>}, b0: Bt.Vars.but(Bt.Read.vars(), vs, us), r: Pa.Read(Kept(l, two, b, xs, Pa.Start(s), t), Pa.Reads(8n, 0n), l, two, b, xs, Pa.Start(s), 8n, us, bs)) ->
    Passed(l, two, b, xs, 8n+Pa.Start(s), t, vs, bs):
  match r:
    case (+ws, (+go, ((+ro, +a), (+hk, but)))):
      +n = Gr.U(l)
      +ch = Pa.Start(s)
      +kk = Read(l, two, b, xs, ch, t)
      +has = L.has.more(V.Known(l, two, b, xs, ch, 8n), Kept(l, two, b, xs, ch, t), ws, a, hk)
      +new = Joins(xs, 8n+ch, t, Nil{})
      (L.Puts(Joins(xs, 8n+ch, t, kk), ws), (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Pass(), n, 0, 0, vs, bs), Me.Code.run(Main(), n, 0, 0, us, bs), Some{Me.St{L.Puts(Joins(xs, 8n+ch, t, kk), ws), bs}}, run,
          Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Main(), n, 0, 0, us, bs), Me.Code.run(Tail(), n, 0, 0, ws, bs), Some{Me.St{L.Puts(Joins(xs, 8n+ch, t, kk), ws), bs}}, L.seq(Pa.Reads(8n, 0n), Tail(), n, us, bs, ws, bs, go),
            (%L.selfs(kk, ws, has) : {Me.Code.run(Tail(), n, 0, 0, _, bs) == Some{Me.St{L.Puts(Joins(xs, 8n+ch, t, kk), ws), bs}} : Maybe<&2, Me.St>}; tail(n, l, two, b, xs, s, t, ws, bs, h, hc, sx, ro)))),
        (at.passed(l, two, b, xs, ch, t, ws, ro), L.but.trans(Bt.Read.vars(), vs, us, L.Puts(Joins(xs, 8n+ch, t, kk), ws), b0,
          L.but.trans(Bt.Read.vars(), us, ws, L.Puts(Joins(xs, 8n+ch, t, kk), ws), L.but.wide(V.See.vars(), Bt.Read.vars(), us, ws, {==}, but), L.but.known(new, kk, Bt.Read.vars(), ws, ro, has, {==}, {==}))))))

def start.le(s: Nat, h: Li.Le(1n+s, 8n)) -> Li.Le(8n+Pa.Start(s), 64n):
  match s:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n+(+p):
      K.ff(Li.Le(8n+Pa.Start(8n+p), 64n), h)

def kept.not(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +n: Nat, +t: U32) -> L.Sets.not(Kept(l, two, b, xs, n, t), V.See.vars()):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))

def pass(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +s: Nat, +vs: Xs(), +bs: Mm.Buffers, +e: U32, +h: Li.Le(1n+s, 8n), +sx: S.Small(List.length(&2, U32, xs)), +ep: Bt.Slot.is(bs, two, l, 47n, e), +sh: Bt.Shown(xs, 0n, bs, two, b, e),
    a: At(vs, l, two, b, xs, Pa.Start(s), Gr.U(1n+s))) -> Passed(l, two, b, xs, 8n+Pa.Start(s), Gr.U(1n+s), vs, bs):
  match a:
    case (+r, +kn):
      +ch = Pa.Start(s)
      +t = Gr.U(1n+s)
      +kk = Known(l, two, b, xs, ch, t)
      +us = Begun(ch, kk)
      +c64 = start.le(s, h)
      pass.end(l, two, b, xs, s, t, vs, L.Puts(us, vs), bs, h, K.le.trans(8n+ch, 64n, 448n, c64, {==}), sx, begun(Gr.U(l), l, two, b, xs, s, vs, bs, h, r, kn), L.but.known(Begun(ch, Nil{}), kk, Bt.Read.vars(), vs, r, kn, {==}, {==}),
        Pa.reads(8n, 0n, Kept(l, two, b, xs, ch, t), kept.not(l, two, b, xs, ch, t), l, two, b, xs, ch, L.Puts(us, vs), bs, e, {==}, K.le.trans(ch, 8n+ch, 64n, K.le.right(8n, ch), c64), sx, ep, sh, at.begun(l, two, b, xs, ch, t, vs, r),
          L.looks(Kept(l, two, b, xs, ch, t), us, vs, r, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))
