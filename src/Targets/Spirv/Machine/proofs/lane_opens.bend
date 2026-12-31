import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ../peers.bend as Pr
import ./group.bend as Sl
import ./board_text.bend as Bt
import ./banks_text.bend as Bn
import ./banks_peers.bend as Pe
import ./lets.bend as L
import ./passes.bend as Pa
import ./places.bend as P
import ./search.bend as S
import ./width_text.bend as W
import ./width.bend as Wd

# A lane from the variables that the host gives it to Group.start
# ===============================================================
#
# The first code of the shader (Start of ./passes.bend) finds how many lanes take part, turns the clock of the lane, and sets where its slice is. Here are all variables of the lane then: those of the host, and over them what this
# code sets. So each fact on them is found by computation.

# what the clock turns by. w: the lanes that take part
def Behind(+w: Nat, +l: Nat) -> U32:
  U32.sub(U32.sub(Gr.U(w), 1), Gr.U(l))

def Clock(+w: Nat, +l: Nat, +x: U32) -> U32:
  U32.xor(x, U32.or(Pe.Top(Gr.U(l)), Pe.Rest(Gr.U(l), Behind(w, l))))

# x: the clock before. tn: the turns of a dispatch
def Sets(+w: Nat, +l: Nat, +two: Nat, +x: U32, +tn: U32) -> L.Sets():
  Con{L.Known{G.Turns(), tn}, Con{L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, Con{L.Known{G.Me(), Gr.U(l)}, Pe.Final(Gr.U(l), Behind(w, l), x)}}}

def Vars(+n: Nat, +size: U32, +l: Nat, +two: Nat, +x: U32, +tn: U32) -> List<&2, U32>:
  L.Puts(Sets(W.Wide(n), l, two, x, tn), W.Began(n, size))

# STATEMENT. cs: the buffers with the new clock
def Opens() -> Type:
  @+n: Nat -> @+size: U32 -> @+two: Nat -> @+l: Nat -> @+x: U32 -> @+tn: U32 -> @+bs: Mm.Buffers -> @+cs: Mm.Buffers -> Li.Le(1n+l, 64n) -> Li.Le(1n+l, n) -> {Nat.is_lt(l, W.Wide(n)) == True{} : Bool} -> W.Fits(n, size, two, bs) ->
    {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>} -> {Me.Read(cs, 0, 2) == Some{tn} : Maybe<&2, U32>} -> Bt.Slot.is(bs, two, l, 23n, x) -> {Bt.Hold.go(bs, two, l, 23n, Clock(W.Wide(n), l, x)) == Some{cs} : Maybe<&2, Mm.Buffers>} ->
      {Me.Code.run(Pa.Start(), Gr.U(l), 0, 0, W.Vars(n, size), bs) == Me.Code.run(G.Group.slice(G.Group.start()), Gr.U(l), 0, 0, Vars(n, size, l, two, x, tn), cs) : Maybe<&2, Me.St>}

# Its proof
# ---------

def On.code() -> Sh.Code:
  G.Group.slice(G.Group.start())

def Turns.code() -> Sh.Code:
  Ma.Let(G.Turns(), Sh.Exp.at{0, Ma.K(2)}, On.code())

def Base.code() -> Sh.Code:
  Ma.Let(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Turns.code())

def Rest.code() -> Sh.Code:
  Ma.Let(G.Me(), Sh.Exp.lane{}, Base.code())

def Peer.code() -> Sh.Code:
  Pr.Peer.begin(G.Width(), Bn.Clock(), Ma.End())

def start.is() -> {Pa.Start() == G.Group.wide(Rest.code()) : Sh.Code}:
  {==}

def Run(+c: Sh.Code, +l: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  Me.Code.run(c, Gr.U(l), 0, 0, vs, bs)

# where the slice starts
def base(+l: Nat, +two: Nat, +vs: List<&2, U32>, +cs: Mm.Buffers, +sl: S.Small(l), +c4: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) -> {Me.Exp.eval(Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Gr.U(l), vs, cs) == Some{Gr.U(Nat.mul(l, Sl.Slice.size(two)))} : Maybe<&2, U32>}:
  Wd.op(Sh.Bin.mul{}, Sh.Exp.lane{}, G.Group.pitch(), Gr.U(l), vs, cs, Gr.U(l), Gr.U(Sl.Slice.size(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), {==}, Wd.pitch(Gr.U(l), vs, cs, two, c4), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.mul(Gr.U(l), Gr.U(Sl.Slice.size(two))), Gr.U(Nat.mul(l, Sl.Slice.size(two))), P.mul(l, Sl.Slice.size(two), sl)))

# the last three variables
def rest(+l: Nat, +two: Nat, +tn: U32, +vs: List<&2, U32>, +cs: Mm.Buffers, +sl: S.Small(l), +c4: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +c2: {Me.Read(cs, 0, 2) == Some{tn} : Maybe<&2, U32>}) ->
    {Run(Rest.code(), l, vs, cs) == Run(On.code(), l, Me.With(U32, Me.With(U32, Me.With(U32, vs, G.Me(), 0, Gr.U(l)), G.Base(), 0, Gr.U(Nat.mul(l, Sl.Slice.size(two)))), G.Turns(), 0, tn), cs) : Maybe<&2, Me.St>}:
  +v1 = Me.With(U32, vs, G.Me(), 0, Gr.U(l))
  +v2 = Me.With(U32, v1, G.Base(), 0, Gr.U(Nat.mul(l, Sl.Slice.size(two))))
  +v3 = Me.With(U32, v2, G.Turns(), 0, tn)
  +end = Run(On.code(), l, v3, cs)
  Equal.trans(Maybe<&2, Me.St>, Run(Rest.code(), l, vs, cs), Run(Base.code(), l, v1, cs), end, Wd.set(G.Me(), Sh.Exp.lane{}, Base.code(), Gr.U(l), vs, cs, Gr.U(l), {==}),
    Equal.trans(Maybe<&2, Me.St>, Run(Base.code(), l, v1, cs), Run(Turns.code(), l, v2, cs), end, Wd.set(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Turns.code(), Gr.U(l), v1, cs, Gr.U(Nat.mul(l, Sl.Slice.size(two))), base(l, two, v1, cs, sl, c4)),
      Wd.set(G.Turns(), Sh.Exp.at{0, Ma.K(2)}, On.code(), Gr.U(l), v2, cs, tn, c2)))

# the clock, and what comes after it
def body(+n: Nat, +size: U32, +two: Nat, +l: Nat, +x: U32, +tn: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +h64: Li.Le(1n+l, 64n), +b4: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +c4: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +c2: {Me.Read(cs, 0, 2) == Some{tn} : Maybe<&2, U32>},
    +hx: Bt.Slot.is(bs, two, l, 23n, x), +g: {Bt.Hold.go(bs, two, l, 23n, Clock(W.Wide(n), l, x)) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> {Run(W.Body(Rest.code()), l, W.Began(n, size), bs) == Run(On.code(), l, Vars(n, size, l, two, x, tn), cs) : Maybe<&2, Me.St>}:
  +vs = W.Began(n, size)
  +sl = {K.le.trans(l, 64n, 448n, K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), h64), {==}) : S.Small(l)}
  +ws = L.Puts(Pe.Final(Gr.U(l), Behind(W.Wide(n), l), x), vs)
  +wh = G.When(G.V(G.On()), Peer.code())
  Equal.trans(Maybe<&2, Me.St>, Run(W.Body(Rest.code()), l, vs, bs), Run(Rest.code(), l, ws, cs), Run(On.code(), l, Vars(n, size, l, two, x, tn), cs),
    L.seq(wh, Rest.code(), Gr.U(l), vs, bs, ws, cs, Equal.trans(Maybe<&2, Me.St>, Run(wh, l, vs, bs), Run(Peer.code(), l, vs, bs), Some{Me.St{ws, cs}}, Wd.when(G.V(G.On()), Peer.code(), Gr.U(l), vs, bs, True{}, {==}),
      Pe.peers.run(vs, bs, cs, two, l, Gr.U(W.Wide(n)), x, sl, {==}, {==}, b4, hx, g))),
    rest(l, two, tn, ws, cs, sl, c4, c2))

def of(+n: Nat, +size: U32, +two: Nat, +l: Nat, +x: U32, +tn: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +h64: Li.Le(1n+l, 64n), +hl: Li.Le(1n+l, n), +hw: {Nat.is_lt(l, W.Wide(n)) == True{} : Bool}, +c4: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +c2: {Me.Read(cs, 0, 2) == Some{tn} : Maybe<&2, U32>},
    +hx: Bt.Slot.is(bs, two, l, 23n, x), +g: {Bt.Hold.go(bs, two, l, 23n, Clock(W.Wide(n), l, x)) == Some{cs} : Maybe<&2, Mm.Buffers>}, fi: W.Fits(n, size, two, bs)) -> {Run(Pa.Start(), l, W.Vars(n, size), bs) == Run(On.code(), l, Vars(n, size, l, two, x, tn), cs) : Maybe<&2, Me.St>}:
  match fi:
    case (+p1, (+f, (+hs, +b4))):
      +end = Run(On.code(), l, Vars(n, size, l, two, x, tn), cs)
      %Equal.sym(Sh.Code, Pa.Start(), G.Group.wide(Rest.code()), start.is()) : {Run(_, l, W.Vars(n, size), bs) == end : Maybe<&2, Me.St>}
      +a = Run(W.Body(Rest.code()), l, W.Began(n, size), bs)
      +o = {Some{Me.St{W.Began(n, size), bs}} : Maybe<&2, Me.St>}
      Equal.trans(Maybe<&2, Me.St>, Run(G.Group.wide(Rest.code()), l, W.Vars(n, size), bs), Bool.pick(Maybe<&2, Me.St>, Nat.is_lt(l, W.Wide(n)), a, o), end, Wd.widens.of(n, size, two, bs, l, Rest.code(), hl, p1, f, hs, b4),
        (%Equal.sym(Bool, Nat.is_lt(l, W.Wide(n)), True{}, hw) : {Bool.pick(Maybe<&2, Me.St>, _, a, o) == end : Maybe<&2, Me.St>}; body(n, size, two, l, x, tn, bs, cs, h64, b4, c4, c2, hx, g)))

def opens() -> Opens():
  +n => +size => +two => +l => +x => +tn => +bs => +cs => +h64 => +hl => +hw => fi => +c4 => +c2 => +hx => +g => of(n, size, two, l, x, tn, bs, cs, h64, hl, hw, c4, c2, hx, g, fi)
