import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/assign.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/banks_peers.bend as Bp
import ../../Machine/proofs/width_text.bend as Wt
import ../../Machine/proofs/width.bend as Wi
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/areas_then.bend as Th
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/idle_loop.bend as Il
import ./lanes_idle_whole.bend as Wh

# What comes before Group.start
# =============================
#
# Group.wide of ../../Machine/group.bend says how many lanes take part, then the lane finds its peers and writes its clock (the word 23 behind its machine), and learns where its slice is.

def Xs() -> Data:
  List<&2, U32>

# The peers
# ---------

def Keys() -> Xs():
  [Pr.Peer.parent_bit(), Pr.Peer.children(), Pr.Peer.clock()]

def Began() -> Sh.Code:
  Pr.Peer.begin(G.Width(), Bn.Clock(), Ma.End())

def Found(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat) -> Type:
  Sigma<Xs(), ws => Sigma<U32, y => Bt.Vars.has(ws, Pr.Peer.parent_bit(), Bn.Highest(l)) & Bt.Vars.but(Keys(), vs, ws) &
    (@+cs: Mm.Buffers -> {Bt.Hold.go(bs, two, l, 23n, y) == Some{cs} : Maybe<&2, Mm.Buffers>} -> {Me.Code.run(Began(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>})>>

def found.ws(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, x: Found(vs, bs, two, l)) -> Xs():
  match x:
    case (+ws, (+y, (_, (_, _)))):
      ws

def found.y(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, x: Found(vs, bs, two, l)) -> U32:
  match x:
    case (+ws, (+y, (_, (_, _)))):
      y

def found.bit(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, x: Found(vs, bs, two, l)) -> Bt.Vars.has(found.ws(vs, bs, two, l, x), Pr.Peer.parent_bit(), Bn.Highest(l)):
  match x:
    case (+ws, (+y, (h, (_, _)))):
      h

def found.keep(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, x: Found(vs, bs, two, l), +i: U32, +v: U32, h: Bt.Vars.has(vs, i, v), g: {Bt.Numbers.has(Keys(), i) == False{} : Bool}) -> Bt.Vars.has(found.ws(vs, bs, two, l, x), i, v):
  match x:
    case (+ws, (+y, (_, (but, _)))):
      L.keep.one(Keys(), vs, ws, i, v, but, h, g)

def found.run(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, x: Found(vs, bs, two, l), +cs: Mm.Buffers, h: {Bt.Hold.go(bs, two, l, 23n, found.y(vs, bs, two, l, x)) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> {Me.Code.run(Began(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{found.ws(vs, bs, two, l, x), cs}} : Maybe<&2, Me.St>}:
  match x h:
    case (+ws, (+y, (_, (_, go)))) h:
      go(cs)(h)

def Peers(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +w: U32, +x: U32) -> Data:
  K.P2(A.Yes(Nat.is_lt(l, 64n)), K.P2(L.Room(vs), K.P2(Bt.Vars.has(vs, G.Vars(), w), K.P2({Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, Bt.Slot.is(bs, two, l, 23n, x)))))

def found(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +w: U32, +x: U32, p: Peers(vs, bs, two, l, w, x)) -> Found(vs, bs, two, l):
  match p:
    case (h, (r, (hw, (ht, hx)))):
      Bp.peers()(vs)(bs)(two)(l)(w)(x)(h)(r)(hw)(ht)(hx)

def founds(kp: L.Sets(), +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +w: U32, +x: U32, +p: Peers(vs, bs, two, l, w, x), hk: L.Has.all(kp, vs), hn: L.Sets.not(kp, Keys())) -> L.Has.all(kp, found.ws(vs, bs, two, l, found(vs, bs, two, l, w, x, p))):
  match kp hk hn:
    case Nil{} _ _:
      Unit{}
    case Con{L.Known{+i, +v}, +rest} Tuple{a, more} Tuple{b, mores}:
      (found.keep(vs, bs, two, l, found(vs, bs, two, l, w, x, p), i, v, a, b), founds(rest, vs, bs, two, l, w, x, p, more, mores))

# The run
# -------

def Shader(+k: Nat, +n: U32, +vs: Xs(), +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  T.Run(G.Group.shader(), vs, k, n, bs)

def parts(+k: Nat, +n: U32, +vs: Xs(), +bs: Mm.Buffers) -> {Shader(k, n, vs, bs) == Me.St.then(Me.St.then(Me.Code.run(G.Group.wide(Wi.Start.code()), n, 0, 0, vs, bs), ws => ds => Lo.Loop.run(k, G.V(Ma.Run()), Re.Loop(), n, ws, ds)), ws => ds => Me.Code.run(Il.Close(), n, 0, 0, ws, ds)) : Maybe<&2, Me.St>}:
  {==}

def assoc(m: Maybe<&2, Me.St>, +k: Nat, +n: U32) -> {Me.St.then(Me.St.then(m, ws => ds => Lo.Loop.run(k, G.V(Ma.Run()), Re.Loop(), n, ws, ds)), ws => ds => Me.Code.run(Il.Close(), n, 0, 0, ws, ds)) == Me.St.then(m, ws => ds => Il.Finish(k, n, ws, ds)) : Maybe<&2, Me.St>}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{ws, ds}}:
      {==}

# the variables when Group.start begins. ws: those after the peers. tn: the turns of a dispatch
def Starts(+two: Nat, +l: Nat, +tn: U32, +ws: Xs()) -> Xs():
  L.Puts([L.Known{G.Turns(), tn}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Me(), Gr.U(l)}], ws)

def base(+l: Nat, +two: Nat, +ws: Xs(), +cs: Mm.Buffers, +s64: {U32.mul(Gr.U(l), Gr.U(Sl.Slice.size(two))) == Gr.U(Nat.mul(l, Sl.Slice.size(two))) : U32}, +got: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) -> {Me.Exp.eval(Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Gr.U(l), ws, cs) == Some{Gr.U(Nat.mul(l, Sl.Slice.size(two)))} : Maybe<&2, U32>}:
  Wi.op(Sh.Bin.mul{}, Sh.Exp.lane{}, G.Group.pitch(), Gr.U(l), ws, cs, Gr.U(l), Gr.U(Sl.Slice.size(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), {==}, Wi.pitch(Gr.U(l), ws, cs, two, got), Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.mul(Gr.U(l), Gr.U(Sl.Slice.size(two))), Gr.U(Nat.mul(l, Sl.Slice.size(two))), s64))

def starts(+l: Nat, +two: Nat, +tn: U32, +ws: Xs(), +cs: Mm.Buffers, +s64: {U32.mul(Gr.U(l), Gr.U(Sl.Slice.size(two))) == Gr.U(Nat.mul(l, Sl.Slice.size(two))) : U32}, +got: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +ht: {Me.Read(cs, 0, 2) == Some{tn} : Maybe<&2, U32>}) ->
    {Me.Code.run(Wi.Start.code(), Gr.U(l), 0, 0, ws, cs) == Th.Code(G.Group.start(), Gr.U(l), Starts(two, l, tn, ws), cs) : Maybe<&2, Me.St>}:
  +n = Gr.U(l)
  +c3 = G.Group.slice(G.Group.start())
  +c2 = Ma.Let(G.Turns(), Sh.Exp.at{0, G.K(2)}, c3)
  +c1 = Ma.Let(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), c2)
  +w1 = L.Puts([L.Known{G.Me(), n}], ws)
  +w2 = L.Puts([L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Me(), n}], ws)
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Wi.Start.code(), n, 0, 0, ws, cs), Me.Code.run(c1, n, 0, 0, w1, cs), Th.Code(G.Group.start(), n, Starts(two, l, tn, ws), cs), Wi.set(G.Me(), Sh.Exp.lane{}, c1, n, ws, cs, n, {==}),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c1, n, 0, 0, w1, cs), Me.Code.run(c2, n, 0, 0, w2, cs), Th.Code(G.Group.start(), n, Starts(two, l, tn, ws), cs), Wi.set(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), c2, n, w1, cs, Gr.U(Nat.mul(l, Sl.Slice.size(two))), base(l, two, w1, cs, s64, got)),
      Wi.set(G.Turns(), Sh.Exp.at{0, G.K(2)}, c3, n, w2, cs, tn, ht)))

# the first code of the shader. cs: the memory with the clock
def wide(+n: Nat, +size: U32, +two: Nat, +l: Nat, +tn: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Xs(), +hl: Li.Le(1n+l, n), +hw: {Nat.is_lt(l, Wt.Wide(n)) == True{} : Bool}, f: Wt.Fits(n, size, two, bs), +run: {Me.Code.run(Began(), Gr.U(l), 0, 0, Wt.Began(n, size), bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>},
  +s64: {U32.mul(Gr.U(l), Gr.U(Sl.Slice.size(two))) == Gr.U(Nat.mul(l, Sl.Slice.size(two))) : U32}, +got: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +ht: {Me.Read(cs, 0, 2) == Some{tn} : Maybe<&2, U32>}) ->
    {Me.Code.run(G.Group.wide(Wi.Start.code()), Gr.U(l), 0, 0, Wt.Vars(n, size), bs) == Th.Code(G.Group.start(), Gr.U(l), Starts(two, l, tn, ws), cs) : Maybe<&2, Me.St>}:
  +u = Gr.U(l)
  +vs = Wt.Began(n, size)
  +d = Wi.Start.code()
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Group.wide(d), u, 0, 0, Wt.Vars(n, size), bs), Me.Code.run(Wt.Body(d), u, 0, 0, vs, bs), Th.Code(G.Group.start(), u, Starts(two, l, tn, ws), cs),
    (%hw : {Me.Code.run(G.Group.wide(d), u, 0, 0, Wt.Vars(n, size), bs) == Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(Wt.Body(d), u, 0, 0, vs, bs), Some{Me.St{vs, bs}}) : Maybe<&2, Me.St>}; Wi.widens()(n)(size)(two)(bs)(l)(d)(hl)(f)),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Wt.Body(d), u, 0, 0, vs, bs), Me.Code.run(d, u, 0, 0, ws, cs), Th.Code(G.Group.start(), u, Starts(two, l, tn, ws), cs),
      Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => Me.St.then(m, ws => ds => Me.Code.run(d, u, 0, 0, ws, ds)), Me.Code.run(G.When(G.V(G.On()), Began()), u, 0, 0, vs, bs), Some{Me.St{ws, cs}},
        Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.When(G.V(G.On()), Began()), u, 0, 0, vs, bs), Me.Code.run(Began(), u, 0, 0, vs, bs), Some{Me.St{ws, cs}}, Wi.when(G.V(G.On()), Began(), u, vs, bs, True{}, {==}), run)),
      starts(l, two, tn, ws, cs, s64, got, ht)))

# LEMMA. The whole run of the lane is the run from Group.start on
def whole(+k: Nat, +n: Nat, +size: U32, +two: Nat, +l: Nat, +tn: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Xs(), +e: {Me.Code.run(G.Group.wide(Wi.Start.code()), Gr.U(l), 0, 0, Wt.Vars(n, size), bs) == Th.Code(G.Group.start(), Gr.U(l), Starts(two, l, tn, ws), cs) : Maybe<&2, Me.St>}) ->
    {Shader(k, Gr.U(l), Wt.Vars(n, size), bs) == Wh.Whole(k, Gr.U(l), Starts(two, l, tn, ws), cs) : Maybe<&2, Me.St>}:
  +a = Me.Code.run(G.Group.wide(Wi.Start.code()), Gr.U(l), 0, 0, Wt.Vars(n, size), bs)
  +u = Gr.U(l)
  Equal.trans(Maybe<&2, Me.St>, Shader(k, u, Wt.Vars(n, size), bs), Me.St.then(a, ws => ds => Il.Finish(k, u, ws, ds)), Wh.Whole(k, u, Starts(two, l, tn, ws), cs), assoc(a, k, u),
    Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => Me.St.then(m, ws => ds => Il.Finish(k, u, ws, ds)), a, Th.Code(G.Group.start(), u, Starts(two, l, tn, ws), cs), e))
