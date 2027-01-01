# What the first code of a turn touches
# =====================================
#
# Group.start reads what the machine was, then the own words of the lane, then which parities hold, and then the lane may say a word a second time. LAW start: all of that is in what the deal gives the lane, when the word that it says again is (a premise).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as Cd
import ../../Shader/proofs/exp.bend as X
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/touched.bend as To
import ../../Machine/proofs/control.bend as C
import ../../Machine/proofs/control_sites.bend as Cs
import ../../Machine/proofs/control_own.bend as Co
import ../../Machine/proofs/flow.bend as Fl
import ../../Machine/proofs/flow_facts.bend as Fa
import ../../Machine/proofs/flow_places.bend as Pl
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ../../Machine/proofs/width_touched.bend as Wi
import ../../Machine/proofs/board_zoned.bend as Bz
import ../../Machine/proofs/areas_then.bend as Th
import ../../Machine/proofs/first_start.bend as Fs
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/touch_steps.bend as St
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_zones.bend as Kz
import ../../Machine/proofs/idle_known.bend as Ik
import ../../Machine/proofs/idle_symbols.bend as Is
import ../../Machine/proofs/idle_loops.bend as Ip
import ../../Machine/proofs/idle_apart.bend as Ia
import ../../Machine/proofs/idle_zones.bend as Iz
import ./lanes_touch_boards.bend as Bo

def Vs() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Sl(c: Sh.Code) -> Sh.Code:
  G.Group.slice(c)

def E(e: Sh.Exp) -> Sh.Exp:
  Ma.Lane.exp(~(b => i => G.Group.index(b, i)), e)

def F0(+two: Nat, +l: Nat) -> Fa.Facts():
  [Fa.Fact{G.Base(), Gr.U(Nat.mul(l, C.Size(two)))}]

def F1(+two: Nat, +l: Nat, +pb: U32) -> Fa.Facts():
  List.append(&2, Fa.Fact, F0(two, l), [Fa.Fact{Ma.Two(), Gr.U(two)}, Fa.Fact{G.Me(), Gr.U(l)}, Fa.Fact{Pr.Peer.parent_bit(), pb}])

def F2(+two: Nat, +l: Nat, +pb: U32) -> Fa.Facts():
  List.append(&2, Fa.Fact, [Fa.Fact{G.Base(), Gr.U(Nat.mul(l, C.Size(two)))}, Fa.Fact{G.Rel(), Gr.U(Co.Rel(two))}], [Fa.Fact{Ma.Two(), Gr.U(two)}, Fa.Fact{G.Me(), Gr.U(l)}, Fa.Fact{Pr.Peer.parent_bit(), pb}])

def F3(+two: Nat, +l: Nat, +pb: U32, +b: Bool) -> Fa.Facts():
  Con{Fa.Fact{G.Bank(), Me.Bit(b)}, F2(two, l, pb)}

def If() -> Sh.Code:
  Sh.Code.if{G.V(G.Me()), Fs.Other(), Fs.First(), Y.Rest()}

def Body() -> Sh.Code:
  Th.Then(Sl(Fs.Keeps()), Sl(If()))

def text() -> {Sl(G.Group.start()) == G.Seq(Sl(Fs.Machine()), Ma.Let(G.Rel(), Ma.Add(G.K(128), Ma.Shl(G.V(Ma.Two()), 5)), G.When(G.V(G.On()), Body()))) : Sh.Code}:
  {==}

def machine() -> Yes(St.Regs.code(Sl(Fs.Machine()))):
  {==}

def rel.leaves() -> Yes(To.Code.leaves(Body(), St.Names(F2(0n, 0n, 0)))):
  {==}

def when.leaves() -> Yes(To.Code.leaves(G.When(G.V(G.On()), Body()), St.Names(F2(0n, 0n, 0)))):
  {==}

def rest.leaves() -> Yes(To.Code.leaves(Sl(Y.Rest()), St.Names(F3(0n, 0n, 0, False{})))):
  {==}

# after the lane has its bank
def Seen() -> Sh.Code:
  G.Seq(G.Epoch.see(), Ma.Let(G.Mode(), G.K(G.Mode.none()), Ma.Let(G.Piece(), Ma.Shift(Sh.Bin.shr{}, G.K(G.Helper.pages()), Ma.Shr(G.First(Ma.Add(G.K(G.At.pieces()), G.V(G.Bank()))), 24)), Ma.Let(G.T(), Ma.And(G.Board(G.V(G.Me()), G.K(0)), G.K(29)), Ma.End()))))

def Bank.exp() -> Sh.Exp:
  Ma.Xor(G.V(G.Bank()), G.First(Ma.Add(G.K(G.At.away()), Sh.Exp.ones{Ma.Sub(G.V(Pr.Peer.parent_bit()), G.K(1))})))

def other() -> {Fs.Other() == Ma.Let(G.Bank(), Bank.exp(), Seen()) : Sh.Code}:
  {==}

def seen.leaves() -> Yes(To.Code.leaves(Sl(Seen()), St.Names(F3(0n, 0n, 0, False{})))):
  {==}

def first.leaves() -> Yes(To.Code.leaves(Sl(Fs.First()), St.Names(F3(0n, 0n, 0, False{})))):
  {==}

def keeps.sets() -> Yes(St.Sets(Sl(Fs.Keeps()))):
  {==}

def Open(c: Sh.Code, +fs: Fa.Facts(), +l: Nat, +two: Nat, +b: Bool, +w: U32) -> Bool:
  St.Fours(Fl.Code.open(c, Nil{}, fs, Fl.At{l, two, b, w}))

def keeps.open(l: Nat, +two: Nat, b: Bool, +w: U32) -> Yes(Open(Sl(Fs.Keeps()), Nil{}, l, two, b, w)):
  match l b:
    case 0n False{}:
      {==}
    case 0n True{}:
      {==}
    case 1n+p False{}:
      {==}
    case 1n+p True{}:
      {==}

def first.open(+two: Nat, b: Bool, +w: U32) -> Yes(Open(Sl(Fs.First()), Nil{}, 0n, two, b, w)):
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def Bk(+b: Bool) -> Fa.Facts():
  [Fa.Fact{G.Bank(), Me.Bit(b)}]

def see.open(+p: Nat, +two: Nat, b: Bool, +w: U32) -> Yes(Open(Sl(G.Epoch.see()), Bk(b), 1n+p, two, b, w)):
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# the sets behind it, up to the board
def Read() -> Sh.Code:
  Ma.Let(G.Mode(), G.K(G.Mode.none()), Ma.Let(G.Piece(), Ma.Shift(Sh.Bin.shr{}, G.K(G.Helper.pages()), Ma.Shr(G.First(Ma.Add(G.K(G.At.pieces()), G.V(G.Bank()))), 24)), Ma.End()))

def Own() -> Sh.Code:
  Ma.Let(G.T(), Ma.And(G.Board(G.V(G.Me()), G.K(0)), G.K(29)), Ma.End())

def seen.text() -> {Sl(Seen()) == G.Seq(Sl(G.Epoch.see()), Th.Then(Sl(Read()), Sl(Own()))) : Sh.Code}:
  {==}

def read.open(+p: Nat, +two: Nat, b: Bool, +w: U32) -> Yes(Open(Sl(Read()), Bk(b), 1n+p, two, b, w)):
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def begin.open(l: Nat, +two: Nat, b: Bool, +w: U32) -> Yes(Open(Sl(G.When(G.V(G.T()), G.Board.begin())), Bk(b), l, two, b, w)):
  match l b:
    case 0n False{}:
      {==}
    case 0n True{}:
      {==}
    case 1n+p False{}:
      {==}
    case 1n+p True{}:
      {==}

def rest.text() -> {Sl(Y.Rest()) == G.Seq(Sl(G.Echo()), Sl(G.When(G.V(G.T()), G.Board.begin()))) : Sh.Code}:
  {==}

# The own board
# -------------

def Board.vars() -> List<&2, Kn.Var>:
  [Kn.Var{G.Base(), Ik.Sym(1)}, Kn.Var{G.Rel(), Ik.Sym(2)}, Kn.Var{Ma.Two(), Ik.Sym(5)}, Kn.Var{G.Me(), Ik.Sym(3)}, Kn.Var{G.Bank(), Ik.Sym(6)}]

def Board.side() -> Kn.Side:
  Kn.Side{Nil{}, Ik.Place.rules(), Nil{}}

def Board.zones() -> Kz.Zones():
  [Kz.Zone{False{}, [1, 2, 1, 7, 4], 0, 5}]

def board.fair() -> Yes(Kz.Code.fair(Sl(Own()), 0, 0, Kn.Env{Board.vars(), Nil{}}, Nil{}, Board.side(), Board.zones())):
  {==}

def board.one(x: T.Touch, +two: Nat, +l: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +z4: Wi.Has(Bz.Zs(two, l, b, w, code, arr, xs)), h: Kz.Touch.fair(Board.zones(), Bz.Syms(two, l, b, 0n), x)) -> Yes(Zo.Zones.have(Bz.Zs(two, l, b, w, code, arr, xs), x)):
  match x h:
    case T.Touch{+t, +j, +i} Inl{Tuple{+e, Tuple{+p, +g}}}:
      Bz.size4(Bz.Zs(two, l, b, w, code, arr, xs), t, j, i, e, p, g, z4)
    case T.Touch{+t, +j, +i} Inr{Tuple{+e0, Inl{Tuple{+c, Tuple{+d, Tuple{+lt, +e}}}}}}:
      Bz.zero(Bz.Zs(two, l, b, w, code, arr, xs), t, j, i, e0, Dd.control(l, two, b, w, code, arr, xs, T.Touch{t, 0, i}, Bz.board(two, l, l, b, w, t, d, i, f, o, lt, c, e)))
    case T.Touch{+t, +j, +i} Inr{Tuple{+e0, Inr{z}}}:
      Empty.absurd(Yes(Zo.Zones.have(Bz.Zs(two, l, b, w, code, arr, xs), T.Touch{t, j, i})), z)

def board.all(ts: T.Touches(), +two: Nat, +l: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +z4: Wi.Has(Bz.Zs(two, l, b, w, code, arr, xs)), h: Kz.All(ts, Board.zones(), Bz.Syms(two, l, b, 0n))) -> Zo.Inside(ts, Bz.Zs(two, l, b, w, code, arr, xs)):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+t, +rest} Tuple{a, more}:
      (board.one(t, two, l, b, w, code, arr, xs, f, o, z4, a), board.all(rest, two, l, b, w, code, arr, xs, f, o, z4, more))

def board.in(+two: Nat, +l: Nat, +pb: U32, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +n: U32, +vs: Vs(), +bs: Mm.Buffers, a: St.Here(two, l, b, w, code, arr, xs), v: St.Vals(F3(two, l, pb, b), vs)) -> Zo.Inside(St.Of(Sl(Own()), n, vs, bs), Bz.Zs(two, l, b, w, code, arr, xs)):
  match a v:
    case Tuple{+f, Tuple{+o, +z}} Tuple{+bk, Tuple{+ba, Tuple{+re, Tuple{+tw, Tuple{+me, _}}}}}:
      +ss = Bz.Syms(two, l, b, 0n)
      board.all(St.Of(Sl(Own()), n, vs, bs), two, l, b, w, code, arr, xs, f, o, z,
        Kz.code(Sl(Own()), Board.vars(), Nil{}, Nil{}, Board.side(), Board.zones(), n, 0, 0, vs, bs, ss, board.fair(),
          (Ip.sym(vs, ss, G.Base(), 1, Gr.U(Nat.mul(l, C.Size(two))), ba, {==}), (Ip.sym(vs, ss, G.Rel(), 2, Is.Rel(two), re, {==}), (Ip.sym(vs, ss, Ma.Two(), 5, Gr.U(two), tw, {==}), (Ip.sym(vs, ss, G.Me(), 3, Gr.U(l), me, {==}), (Ip.sym(vs, ss, G.Bank(), 6, Me.Bit(b), bk, {==}), Unit{}))))),
          Unit{}, Unit{}, (Unit{}, (Is.places(two, l, b, False{}, False{}, 0, 0, 0, 0, 0, 0, Ia.Starts(8n, two, Nat.mul(8n, 0n)), K.le.trans(l, 64n, 448n, K.lt.weak(l, 64n, o), {==})), Unit{}))))

# The word of the class
# ---------------------

def Spot(+s: U32, +r: U32, +q: U32) -> U32:
  U32.add(s, U32.add(r, U32.sub(q, s)))

def spot(+s: U32, +r: U32, +q: U32) -> {Spot(s, r, q) == U32.add(r, q) : U32}:
  %Equal.sym(U32, U32.add(s, U32.add(r, U32.sub(q, s))), U32.add(r, U32.add(s, U32.sub(q, s))), Gr.swap(r, s, U32.sub(q, s))) : {_ == U32.add(r, q) : U32}
  %Equal.sym(U32, U32.add(s, U32.sub(q, s)), U32.add(U32.sub(q, s), s), Gr.comm(s, U32.sub(q, s))) : {U32.add(r, _) == U32.add(r, q) : U32}
  %Equal.sym(U32, U32.add(U32.sub(q, s), s), q, Gr.back(q, s)) : {U32.add(r, _) == U32.add(r, q) : U32}
  {==}

def Away() -> Sh.Exp:
  Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), Ma.Sub(Ma.Add(G.K(G.At.away()), Sh.Exp.ones{Ma.Sub(G.V(Pr.Peer.parent_bit()), G.K(1))}), G.V(G.Base()))))

def two(+o: Sh.Bin, +a: Sh.Exp, +b: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: U32, +y: U32, hx: {Me.Exp.eval(a, n, vs, bs) == Some{x} : Maybe<&2, U32>}, hy: {Me.Exp.eval(b, n, vs, bs) == Some{y} : Maybe<&2, U32>}) -> {Me.Exp.eval(Sh.Exp.op{o, a, b}, n, vs, bs) == Me.Bin.eval(o, x, y) : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(a, n, vs, bs), Some{x}, hx) : {Maybe.bind(&2, U32, U32, _, +u => Maybe.bind(&2, U32, U32, Me.Exp.eval(b, n, vs, bs), v => Me.Bin.eval(o, u, v))) == Me.Bin.eval(o, x, y) : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(b, n, vs, bs), Some{y}, hy) : {Maybe.bind(&2, U32, U32, _, v => Me.Bin.eval(o, x, v)) == Me.Bin.eval(o, x, y) : Maybe<&2, U32>}
  {==}

def one.ones(+a: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: U32, hx: {Me.Exp.eval(a, n, vs, bs) == Some{x} : Maybe<&2, U32>}) -> {Me.Exp.eval(Sh.Exp.ones{a}, n, vs, bs) == Some{Me.Ones(x)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(a, n, vs, bs), Some{x}, hx) : {Maybe.bind(&2, U32, U32, _, u => Some{Me.Ones(u)}) == Some{Me.Ones(x)} : Maybe<&2, U32>}
  {==}

def away.value(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +s: U32, +r: U32, +pb: U32, +hs: {Me.At(U32, vs, G.Base(), 0) == Some{s} : Maybe<&2, U32>}, +hr: {Me.At(U32, vs, G.Rel(), 0) == Some{r} : Maybe<&2, U32>}, +hp: {Me.At(U32, vs, Pr.Peer.parent_bit(), 0) == Some{pb} : Maybe<&2, U32>}) ->
  {Me.Exp.eval(Away(), n, vs, bs) == Some{Spot(s, r, U32.add(G.At.away(), Me.Ones(U32.sub(pb, 1))))} : Maybe<&2, U32>}:
  +p1 = Ma.Sub(G.V(Pr.Peer.parent_bit()), G.K(1))
  +p2 = {Sh.Exp.ones{p1} : Sh.Exp}
  +p3 = Ma.Add(G.K(G.At.away()), p2)
  +p4 = Ma.Sub(p3, G.V(G.Base()))
  +v2 = Me.Ones(U32.sub(pb, 1))
  +v3 = U32.add(G.At.away(), v2)
  two(Sh.Bin.add{}, G.V(G.Base()), Ma.Add(G.V(G.Rel()), p4), n, vs, bs, s, U32.add(r, U32.sub(v3, s)), hs,
    two(Sh.Bin.add{}, G.V(G.Rel()), p4, n, vs, bs, r, U32.sub(v3, s), hr,
      two(Sh.Bin.sub{}, p3, G.V(G.Base()), n, vs, bs, v3, s,
        two(Sh.Bin.add{}, G.K(G.At.away()), p2, n, vs, bs, G.At.away(), v2, {==}, one.ones(p1, n, vs, bs, U32.sub(pb, 1), two(Sh.Bin.sub{}, G.V(Pr.Peer.parent_bit()), G.K(1), n, vs, bs, pb, 1, hp, {==}))), hs)))

def ones(k: Nat, +h: Yes(Nat.is_lt(k, 6n))) -> {Me.Ones(U32.sub(U32.shln(1, k), 1)) == Gr.U(k) : U32}:
  match k:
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
    case 6n++p:
      K.lt.zero({Me.Ones(U32.sub(U32.shln(1, 6n+p), 1)) == Gr.U(6n+p) : U32}, p, h)

def free(+k: Nat, +b: Bool, +w: U32, +h: Yes(Nat.is_lt(k, 6n)), +g: Yes(U32.is_lt(U32.shln(1, k), w))) -> Co.Has(C.Links(0n, b, w), U32.to_nat(U32.add(G.At.away(), Gr.U(k))), 0n):
  +c = U32.add(90, Gr.U(k))
  %Equal.sym(Nat, U32.to_nat(c), Nat.add(90n, k), K.p2.snd(Yes(Iz.All(1n, c, Iz.Ask.is{c})), {U32.to_nat(c) == Nat.add(90n, k) : Nat}, Iz.class.lo(k, h))) : Co.Has(C.Links(0n, b, w), _, 0n)
  Iz.parity.has(b, k, w, h, g)

def away.at(+two: Nat, +l: Nat, +k: Nat, +b: Bool, +w: U32, +s: U32, +j: U32, +f: Cs.Fits(two), +hk: Yes(Nat.is_lt(k, 6n)), +hw: Yes(U32.is_lt(U32.shln(1, k), w)), +e: {Spot(s, Gr.U(Co.Rel(two)), U32.add(G.At.away(), Me.Ones(U32.sub(U32.shln(1, k), 1)))) == j : U32}) -> Cs.Zoned(l, two, b, w, T.Touch{False{}, 0, j}):
  +r = Gr.U(Co.Rel(two))
  +c = U32.add(G.At.away(), Gr.U(k))
  Pl.link(0n, l, two, b, w, 0n, c, False{}, j, f, {==}, free(k, b, w, hk, hw), Bz.may.read(l),
    Equal.trans(U32, U32.add(Gr.U(0n), U32.add(r, c)), U32.add(r, c), j, Gr.zero.l(U32.add(r, c)),
      Equal.trans(U32, U32.add(r, c), Spot(s, r, c), j, Equal.sym(U32, Spot(s, r, c), U32.add(r, c), spot(s, r, c)),
        (%ones(k, hk) : {Spot(s, r, U32.add(G.At.away(), _)) == j : U32}; e))))

def class.in(+two: Nat, +l: Nat, +k: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +n: U32, +vs: Vs(), +bs: Mm.Buffers, a: St.Here(two, l, b, w, code, arr, xs), +hk: Yes(Nat.is_lt(k, 6n)), +hw: Yes(U32.is_lt(U32.shln(1, k), w)), v: St.Vals(F2(two, l, U32.shln(1, k)), vs)) -> Zo.Inside(T.Exp.touches(E(Bank.exp()), n, vs, bs), Bz.Zs(two, l, b, w, code, arr, xs)):
  match a v:
    case Tuple{+f, Tuple{+o, +z}} Tuple{+ba, Tuple{+re, Tuple{_, Tuple{_, Tuple{+pb, _}}}}}:
      +s = Gr.U(Nat.mul(l, C.Size(two)))
      +r = Gr.U(Co.Rel(two))
      +q = U32.add(G.At.away(), Me.Ones(U32.sub(U32.shln(1, k), 1)))
      St.next(Me.Exp.eval(Away(), n, vs, bs), j => [T.Touch{False{}, 0, j}], Bz.Zs(two, l, b, w, code, arr, xs), +j => +e =>
        (Dd.control(l, two, b, w, code, arr, xs, T.Touch{False{}, 0, j}, away.at(two, l, k, b, w, s, j, f, hk, hw,
          K.some.inj(U32, Spot(s, r, q), j, Equal.trans(Maybe<&2, U32>, Some{Spot(s, r, q)}, Me.Exp.eval(Away(), n, vs, bs), Some{j}, Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Away(), n, vs, bs), Some{Spot(s, r, q)}, away.value(n, vs, bs, s, r, U32.shln(1, k), ba, re, pb)), e)))), Unit{}))

# The last words of the start
# ---------------------------

# the state in which a lane may say a word again: no write came before it, or those with which it takes a new epoch
def Went(+two: Nat, +l: Nat, +pb: U32, +b: Bool, +n: U32, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And({l == 0n : Nat}, {cs == bs : Mm.Buffers}), Hp.Ex(Vs(), ws => Hp.Ex(Vs(), us => Gc.And(St.Vals(F3(two, l, pb, b), ws), {St.Run(Sl(G.Epoch.see()), n, ws, bs) == Some{Me.St{us, cs}} : St.Mst()}))))

def Echoes(+two: Nat, +l: Nat, +pb: U32, +b: Bool, +n: U32, +bs: Mm.Buffers, +zs: Zo.Zones()) -> Type:
  @+us: Vs() -> @+cs: Mm.Buffers -> St.Vals(F3(two, l, pb, b), us) -> Went(two, l, pb, b, n, bs, cs) -> @+rn: Hp.Ex(Me.St, m => {St.Run(Sl(G.Echo()), n, us, cs) == Some{m} : St.Mst()}) -> Zo.Inside(St.Of(Sl(G.Echo()), n, us, cs), zs)

def lane.of(+two: Nat, +l: Nat, +pb: U32, +b: Bool, +vs: Vs(), h: St.Vals(F3(two, l, pb, b), vs)) -> Pl.Lane(l, two, vs):
  match h:
    case Tuple{_, Tuple{a, Tuple{c, _}}}:
      (a, c)

def lane.two(+two: Nat, +l: Nat, +pb: U32, +vs: Vs(), h: St.Vals(F2(two, l, pb), vs)) -> Pl.Lane(l, two, vs):
  match h:
    case Tuple{a, Tuple{c, _}}:
      (a, c)

def bank.is(m: Maybe<&2, U32>, +x: U32, +h: {m == Some{x} : Maybe<&2, U32>}) -> Fa.Is(m, x):
  match m:
    case None{}:
      Unit{}
    case Some{+y}:
      K.some.inj(U32, y, x, h)

def bank.of(+two: Nat, +l: Nat, +pb: U32, +b: Bool, +vs: Vs(), h: St.Vals(F3(two, l, pb, b), vs)) -> Fa.Holds(Bk(b), vs):
  match h:
    case Tuple{+a, _}:
      (bank.is(Me.At(U32, vs, G.Bank(), 0), Me.Bit(b), a), Unit{})

def ran.first(m: St.Mst(), -f: Vs() -> Mm.Buffers -> St.Mst(), +x: Me.St, h: {Me.St.then(m, f) == Some{x} : St.Mst()}) -> Hp.Ex(Me.St, y => {m == Some{y} : St.Mst()}):
  match m:
    case None{}:
      K.none.some(Me.St, Hp.Ex(Me.St, y => {None{} == Some{y} : St.Mst()}), x, h)
    case Some{+y}:
      (y, {==})

def rest.in(+two: Nat, +l: Nat, +pb: U32, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +n: U32, +bs: Mm.Buffers, +x: Me.St, +a: St.Here(two, l, b, w, code, arr, xs), +hx: St.Vals(F3(two, l, pb, b), Cd.St.vs(x)), e: Echoes(two, l, pb, b, n, bs, Bz.Zs(two, l, b, w, code, arr, xs)),
  +us: Vs(), +cs: Mm.Buffers, +r: {St.Run(Sl(Y.Rest()), n, us, cs) == Some{x} : St.Mst()}, g: Went(two, l, pb, b, n, bs, cs)) -> Zo.Inside(St.Of(Sl(Y.Rest()), n, us, cs), Bz.Zs(two, l, b, w, code, arr, xs)):
  +k = {G.When(G.V(G.T()), G.Board.begin()) : Sh.Code}
  +hu = St.ran.back(F3(two, l, pb, b), Sl(Y.Rest()), n, us, cs, x, r, {==}, hx)
  St.seq(Sl(G.Echo()), Sl(k), n, us, cs, x, Bz.Zs(two, l, b, w, code, arr, xs), r, e(us)(cs)(hu)(g)(ran.first(St.Run(Sl(G.Echo()), n, us, cs), us2 => cs2 => St.Run(Sl(k), n, us2, cs2), x, r)), +us2 => +cs2 => +p => +q =>
    +h2 = St.ran.back(F3(two, l, pb, b), Sl(k), n, us2, cs2, x, q, {==}, hx)
    St.flowed(Sl(k), Bk(b), two, l, b, w, code, arr, xs, n, us2, cs2, a, lane.of(two, l, pb, b, us2, h2), bank.of(two, l, pb, b, us2, h2), {==}, begin.open(l, two, b, w)))

# A lane other than the first one
# -------------------------------

def Zn(+two: Nat, +l: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places()) -> Zo.Zones():
  Bz.Zs(two, l, b, w, code, arr, xs)

def seen.in(+two: Nat, +p: Nat, +pb: U32, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +n: U32, +us: Vs(), +bs: Mm.Buffers, +x: Me.St, +a: St.Here(two, 1n+p, b, w, code, arr, xs), +hu: St.Vals(F3(two, 1n+p, pb, b), us), +r: {St.Run(Sl(Seen()), n, us, bs) == Some{x} : St.Mst()}) -> Zo.Inside(St.Of(Sl(Seen()), n, us, bs), Zn(two, 1n+p, b, w, code, arr, xs)):
  +l = {1n+p : Nat}
  +fs = F3(two, l, pb, b)
  +see = {Sl(G.Epoch.see()) : Sh.Code}
  +read = {Sl(Read()) : Sh.Code}
  +own = {Sl(Own()) : Sh.Code}
  +zs = Zn(two, l, b, w, code, arr, xs)
  St.seq(see, Th.Then(read, own), n, us, bs, x, zs, r, St.flowed(see, Bk(b), two, l, b, w, code, arr, xs, n, us, bs, a, lane.of(two, l, pb, b, us, hu), bank.of(two, l, pb, b, us, hu), {==}, see.open(p, two, b, w)), +us2 => +cs2 => +g => +q =>
    +h2 = St.ran.forth(fs, see, n, us, bs, Me.St{us2, cs2}, g, {==}, hu)
    St.thens(read, own, n, us2, cs2, x, zs, {==}, q, St.flowed(read, Bk(b), two, l, b, w, code, arr, xs, n, us2, cs2, a, lane.of(two, l, pb, b, us2, h2), bank.of(two, l, pb, b, us2, h2), {==}, read.open(p, two, b, w)), +us3 => +g3 => +q3 =>
      board.in(two, l, pb, b, w, code, arr, xs, n, us3, cs2, a, St.ran.forth(fs, read, n, us2, cs2, Me.St{us3, cs2}, g3, {==}, h2))))

def seen.went(+two: Nat, +l: Nat, +pb: U32, +b: Bool, +n: U32, +us: Vs(), +bs: Mm.Buffers, +us2: Vs(), +cs2: Mm.Buffers, +hu: St.Vals(F3(two, l, pb, b), us), r: {St.Run(Sl(Seen()), n, us, bs) == Some{Me.St{us2, cs2}} : St.Mst()}) -> Went(two, l, pb, b, n, bs, cs2):
  +tail = {Th.Then(Sl(Read()), Sl(Own())) : Sh.Code}
  Cd.ran(Went(two, l, pb, b, n, bs, cs2), St.Run(Sl(G.Epoch.see()), n, us, bs), vs => cs => St.Run(tail, n, vs, cs), Me.St{us2, cs2}, r, +us3 => +cs3 => +g => +q =>
    (%Equal.sym(Mm.Buffers, cs2, cs3, Bo.calm(tail, n, 0, 0, us3, cs3, Me.St{us2, cs2}, q, {==})) : Went(two, l, pb, b, n, bs, _); Inr{(us, (us3, (hu, g)))}))

# which lane it is
def Classed(l: Nat, +w: U32, +pb: U32) -> Data:
  match l:
    case 0n:
      Unit
    case 1n+p:
      Gc.And({U32.is_ne(Gr.U(1n+p), 0) == True{} : Bool}, Hp.Ex(Nat, k => Gc.And({U32.shln(1, k) == pb : U32}, Gc.And(Yes(Nat.is_lt(k, 6n)), Yes(U32.is_lt(U32.shln(1, k), w))))))

def other.in(+two: Nat, +p: Nat, +pb: U32, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: Me.St, +a: St.Here(two, 1n+p, b, w, code, arr, xs), +hx: St.Vals(F3(two, 1n+p, pb, b), Cd.St.vs(x)), +hv: St.Vals(F2(two, 1n+p, pb), vs), c: Hp.Ex(Nat, k => Gc.And({U32.shln(1, k) == pb : U32}, Gc.And(Yes(Nat.is_lt(k, 6n)), Yes(U32.is_lt(U32.shln(1, k), w))))),
  +r: {St.Run(Sl(Fs.Other()), n, vs, bs) == Some{x} : St.Mst()}) -> Zo.Inside(St.Of(Sl(Fs.Other()), n, vs, bs), Zn(two, 1n+p, b, w, code, arr, xs)):
  match c:
    case Tuple{+k, Tuple{+e, Tuple{+hk, +hw}}}:
      St.set(G.Bank(), E(Bank.exp()), Sl(Seen()), n, vs, bs, x, Zn(two, 1n+p, b, w, code, arr, xs), r, class.in(two, 1n+p, k, b, w, code, arr, xs, n, vs, bs, a, hk, hw, (%Equal.sym(U32, U32.shln(1, k), pb, e) : St.Vals(F2(two, 1n+p, _), vs); hv)),
        +v => _ => +q => seen.in(two, p, pb, b, w, code, arr, xs, n, Me.With(U32, vs, G.Bank(), 0, v), bs, x, a, St.ran.back(F3(two, 1n+p, pb, b), Sl(Seen()), n, Me.With(U32, vs, G.Bank(), 0, v), bs, x, q, {==}, hx), q))

def other.went(+two: Nat, +l: Nat, +pb: U32, +b: Bool, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +cs: Mm.Buffers, +hx: St.Vals(F3(two, l, pb, b), us), r: {St.Run(Sl(Fs.Other()), n, vs, bs) == Some{Me.St{us, cs}} : St.Mst()}) -> Went(two, l, pb, b, n, bs, cs):
  X.given(U32, Me.St, Went(two, l, pb, b, n, bs, cs), Me.Exp.eval(E(Bank.exp()), n, vs, bs), v => St.Run(Sl(Seen()), n, Me.With(U32, vs, G.Bank(), 0, v), bs), Me.St{us, cs}, r, +v => _ => +q =>
    seen.went(two, l, pb, b, n, Me.With(U32, vs, G.Bank(), 0, v), bs, us, cs, St.ran.back(F3(two, l, pb, b), Sl(Seen()), n, Me.With(U32, vs, G.Bank(), 0, v), bs, Me.St{us, cs}, q, {==}, hx), q))

# Both kinds
# ----------

def me.of(+two: Nat, +l: Nat, +pb: U32, +vs: Vs(), h: St.Vals(F2(two, l, pb), vs)) -> {Me.At(U32, vs, G.Me(), 0) == Some{Gr.U(l)} : Maybe<&2, U32>}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+m, _}}}}:
      m

def if.in(l: Nat, +two: Nat, +pb: U32, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: Me.St, +a: St.Here(two, l, b, w, code, arr, xs), +hx: St.Vals(F3(two, l, pb, b), Cd.St.vs(x)), +hv: St.Vals(F2(two, l, pb), vs), +c: Classed(l, w, pb), e: Echoes(two, l, pb, b, n, bs, Zn(two, l, b, w, code, arr, xs)),
  +r: {St.Run(Sl(If()), n, vs, bs) == Some{x} : St.Mst()}) -> Zo.Inside(St.Of(Sl(If()), n, vs, bs), Zn(two, l, b, w, code, arr, xs)):
  match l a hx hv c e:
    case 0n +a +hx +hv _ e:
      St.taken(G.V(G.Me()), Sl(Fs.Other()), Sl(Fs.First()), Sl(Y.Rest()), n, vs, bs, x, Zn(two, 0n, b, w, code, arr, xs), r, Unit{}, Gr.U(0n), me.of(two, 0n, pb, vs, hv), False{}, {==}, +us => +cs => +p => +g =>
        (St.flowed(Sl(Fs.First()), Nil{}, two, 0n, b, w, code, arr, xs, n, vs, bs, a, lane.two(two, 0n, pb, vs, hv), Unit{}, {==}, first.open(two, b, w)),
          rest.in(two, 0n, pb, b, w, code, arr, xs, n, bs, x, a, hx, e, us, cs, g, Inl{({==}, Bo.calm(Sl(Fs.First()), n, 0, 0, vs, bs, Me.St{us, cs}, p, {==}))})))
    case 1n+(+i) +a +hx +hv Tuple{+nz, +cl} e:
      St.taken(G.V(G.Me()), Sl(Fs.Other()), Sl(Fs.First()), Sl(Y.Rest()), n, vs, bs, x, Zn(two, 1n+i, b, w, code, arr, xs), r, Unit{}, Gr.U(1n+i), me.of(two, 1n+i, pb, vs, hv), True{}, nz, +us => +cs => +p => +g =>
        +hu = St.ran.back(F3(two, 1n+i, pb, b), Sl(Y.Rest()), n, us, cs, x, g, {==}, hx)
        (other.in(two, i, pb, b, w, code, arr, xs, n, vs, bs, Me.St{us, cs}, a, hu, hv, cl, p),
          rest.in(two, 1n+i, pb, b, w, code, arr, xs, n, bs, x, a, hx, e, us, cs, g, other.went(two, 1n+i, pb, b, n, vs, bs, us, cs, hu, p))))

# The start
# ---------

def back.two(+two: Nat, +l: Nat, +pb: U32, +b: Bool, +vs: Vs(), h: St.Vals(F3(two, l, pb, b), vs)) -> St.Vals(F2(two, l, pb), vs):
  match h:
    case Tuple{_, r}:
      r

def body.in(+two: Nat, +l: Nat, +pb: U32, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: Me.St, +a: St.Here(two, l, b, w, code, arr, xs), +hx: St.Vals(F3(two, l, pb, b), Cd.St.vs(x)), +c: Classed(l, w, pb), e: Echoes(two, l, pb, b, n, bs, Zn(two, l, b, w, code, arr, xs)),
  +r: {St.Run(Body(), n, vs, bs) == Some{x} : St.Mst()}) -> Zo.Inside(St.Of(Body(), n, vs, bs), Zn(two, l, b, w, code, arr, xs)):
  +fs = F2(two, l, pb)
  +h2 = back.two(two, l, pb, b, Cd.St.vs(x), hx)
  +hv = St.ran.back(fs, Body(), n, vs, bs, x, r, {==}, h2)
  St.thens(Sl(Fs.Keeps()), Sl(If()), n, vs, bs, x, Zn(two, l, b, w, code, arr, xs), {==}, r, St.flowed(Sl(Fs.Keeps()), Nil{}, two, l, b, w, code, arr, xs, n, vs, bs, a, lane.two(two, l, pb, vs, hv), Unit{}, {==}, keeps.open(l, two, b, w)),
    +us => +g => +q => if.in(l, two, pb, b, w, code, arr, xs, n, us, bs, x, a, hx, St.ran.back(fs, Sl(If()), n, us, bs, x, q, {==}, h2), c, e, q))

def On() -> Sh.Code:
  G.When(G.V(G.On()), Body())

def Rel.exp() -> Sh.Exp:
  Ma.Add(G.K(128), Ma.Shl(G.V(Ma.Two()), 5))

def machine.leaves() -> Yes(To.Code.leaves(Sl(Fs.Machine()), St.Names(F0(0n, 0n)))):
  {==}

# LAW: the start touches what the deal gives the lane. x: the state behind it, of which the board says what it is
def start(+two: Nat, +l: Nat, +pb: U32, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: Me.St, +a: St.Here(two, l, b, w, code, arr, xs), +hx: St.Vals(F3(two, l, pb, b), Cd.St.vs(x)), +hv: St.Based(l, two, vs), +c: Classed(l, w, pb), e: Echoes(two, l, pb, b, n, bs, Zn(two, l, b, w, code, arr, xs)),
  +r: {St.Run(Sl(G.Group.start()), n, vs, bs) == Some{x} : St.Mst()}) -> Zo.Inside(St.Of(Sl(G.Group.start()), n, vs, bs), Zn(two, l, b, w, code, arr, xs)):
  +zs = Zn(two, l, b, w, code, arr, xs)
  +m = {Sl(Fs.Machine()) : Sh.Code}
  St.seq(m, Ma.Let(G.Rel(), Rel.exp(), On()), n, vs, bs, x, zs, r, St.regs.code(m, two, l, b, w, code, arr, xs, n, vs, bs, a, hv, {==}), +us => +cs => +p => +q =>
    +ec = Bo.calm(m, n, 0, 0, vs, bs, Me.St{us, cs}, p, {==})
    St.set(G.Rel(), Rel.exp(), On(), n, us, cs, x, zs, q, Unit{}, +v => _ => +g =>
      St.when(G.V(G.On()), Body(), n, Me.With(U32, us, G.Rel(), 0, v), cs, x, zs, g, Unit{}, _ => _ => _ => +k =>
        body.in(two, l, pb, b, w, code, arr, xs, n, Me.With(U32, us, G.Rel(), 0, v), cs, x, a, hx, c, (%Equal.sym(Mm.Buffers, cs, bs, ec) : Echoes(two, l, pb, b, n, _, zs); e), k))))
