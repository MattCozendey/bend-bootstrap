import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./assign.bend as A
import ./board_text.bend as Bt
import ./search.bend as S
import ./lets.bend as L
import ./pass.bend as Pa
import ./turns_board.bend as Tu
import ./begins.bend as Bg
import ./reads.bend as Re
import ./rooms.bend as Ro

# A lane reads the board, and what it knew before it still knows
# ==============================================================
#
# Begins and Reads of ./board_text.bend say that all variables but some stay as they were. That is a function, so it speaks of one variable. Here kp is a list of known values, none of which is a variable of the board, and
# all of them are known after it.

def Xs() -> Data:
  List<&2, U32>

# The passes
# ----------

def Turned(+k: Nat, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +n: Nat, +t: U32, +vs: Xs(), +bs: Mm.Buffers) -> Type:
  Re.Turn(k, l, two, b, xs, n, t, vs, bs)

def turn.ws(+k: Nat, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +n: Nat, +t: U32, +vs: Xs(), +bs: Mm.Buffers, x: Turned(k, l, two, b, xs, n, t, vs, bs)) -> Xs():
  match x:
    case (+ws, (_, (_, _))):
      ws

def turn.run(+k: Nat, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +n: Nat, +t: U32, +vs: Xs(), +bs: Mm.Buffers, x: Turned(k, l, two, b, xs, n, t, vs, bs)) ->
    {Lo.Loop.run(1n+k, Ma.V(Ma.Run()), Re.Loop(), Gr.U(l), vs, bs) == Lo.Loop.run(k, Ma.V(Ma.Run()), Re.Loop(), Gr.U(l), turn.ws(k, l, two, b, xs, n, t, vs, bs, x), bs) : Maybe<&2, Me.St>}:
  match x:
    case (+ws, (run, (_, _))):
      run

def turn.at(+k: Nat, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +n: Nat, +t: U32, +vs: Xs(), +bs: Mm.Buffers, x: Turned(k, l, two, b, xs, n, t, vs, bs)) -> Tu.At(turn.ws(k, l, two, b, xs, n, t, vs, bs, x), l, two, b, xs, n, Tu.Next(n, t, xs)):
  match x:
    case (+ws, (_, (at, _))):
      at

def turn.keep(+k: Nat, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +n: Nat, +t: U32, +vs: Xs(), +bs: Mm.Buffers, x: Turned(k, l, two, b, xs, n, t, vs, bs), +i: U32, +v: U32, h: Bt.Vars.has(vs, i, v), g: {Bt.Numbers.has(Bt.Read.vars(), i) == False{} : Bool}) -> Bt.Vars.has(turn.ws(k, l, two, b, xs, n, t, vs, bs, x), i, v):
  match x:
    case (+ws, (_, (_, but))):
      L.keep.one(Bt.Read.vars(), vs, ws, i, v, but, h, g)

# the state after the pass s
def turn.of(+k: Nat, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +s: Nat, +vs: Xs(), +bs: Mm.Buffers, +e: U32, +h: Li.Le(1n+s, 8n), +sx: S.Small(List.length(&2, U32, xs)), +ep: Bt.Slot.is(bs, two, l, 47n, e), +sh: Bt.Shown(xs, 0n, bs, two, b, e), +a: Tu.At(vs, l, two, b, xs, Pa.Start(s), Gr.U(1n+s))) -> Turned(k, l, two, b, xs, 8n+Pa.Start(s), Gr.U(1n+s), vs, bs):
  Re.turn(k, l, two, b, xs, s, vs, bs, e, h, sx, ep, sh, a)

def turn.keeps(kp: L.Sets(), +k: Nat, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +s: Nat, +vs: Xs(), +bs: Mm.Buffers, +e: U32, +h: Li.Le(1n+s, 8n), +sx: S.Small(List.length(&2, U32, xs)), +ep: Bt.Slot.is(bs, two, l, 47n, e), +sh: Bt.Shown(xs, 0n, bs, two, b, e), +a: Tu.At(vs, l, two, b, xs, Pa.Start(s), Gr.U(1n+s)),
    hk: L.Has.all(kp, vs), hn: L.Sets.not(kp, Bt.Read.vars())) -> L.Has.all(kp, turn.ws(k, l, two, b, xs, 8n+Pa.Start(s), Gr.U(1n+s), vs, bs, turn.of(k, l, two, b, xs, s, vs, bs, e, h, sx, ep, sh, a))):
  match kp hk hn:
    case Nil{} _ _:
      Unit{}
    case Con{L.Known{+i, +v}, +rest} Tuple{x, more} Tuple{y, mores}:
      (turn.keep(k, l, two, b, xs, 8n+Pa.Start(s), Gr.U(1n+s), vs, bs, turn.of(k, l, two, b, xs, s, vs, bs, e, h, sx, ep, sh, a), i, v, x, y), turn.keeps(rest, k, l, two, b, xs, s, vs, bs, e, h, sx, ep, sh, a, more, mores))

# after m passes it has read all, and decides next
def Out(+m: Nat, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +kp: L.Sets(), +q: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, Xs(), ws => K.P2({Lo.Loop.run(Nat.add(m, q), Ma.V(Ma.Run()), Re.Loop(), Gr.U(l), vs, bs) == Lo.Loop.run(q, Ma.V(Ma.Run()), Re.Loop(), Gr.U(l), ws, bs) : Maybe<&2, Me.St>}, K.P2(L.Room(ws), K.P2(L.Has.all(Re.Ends(l, two, b, xs, xs), ws), L.Has.all(kp, ws))))>

def last.at(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +n: Nat, +t: U32, +ws: Xs(), +h: Li.Le(List.length(&2, U32, xs), n), a: Tu.At(ws, l, two, b, xs, n, Tu.Next(n, t, xs))) -> K.P2(L.Room(ws), L.Has.all(Re.Ends(l, two, b, xs, xs), ws)):
  match a:
    case Tuple{r, kn}:
      (r, Re.whole(l, two, b, xs, n, t, ws, h, kn))

def out.of(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +kp: L.Sets(), +q: Nat, +vs: Xs(), +ws: Xs(), +bs: Mm.Buffers, +run: {Lo.Loop.run(1n+q, Ma.V(Ma.Run()), Re.Loop(), Gr.U(l), vs, bs) == Lo.Loop.run(q, Ma.V(Ma.Run()), Re.Loop(), Gr.U(l), ws, bs) : Maybe<&2, Me.St>}, x: K.P2(L.Room(ws), L.Has.all(Re.Ends(l, two, b, xs, xs), ws)), +k: L.Has.all(kp, ws)) -> Out(1n, l, two, b, xs, kp, q, vs, bs):
  match x:
    case Tuple{r, kn}:
      (ws, (run, (r, (kn, k))))

def out.next(+m: Nat, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +kp: L.Sets(), +q: Nat, +vs: Xs(), +us: Xs(), +bs: Mm.Buffers, +run: {Lo.Loop.run(1n+Nat.add(m, q), Ma.V(Ma.Run()), Re.Loop(), Gr.U(l), vs, bs) == Lo.Loop.run(Nat.add(m, q), Ma.V(Ma.Run()), Re.Loop(), Gr.U(l), us, bs) : Maybe<&2, Me.St>},
    x: Out(m, l, two, b, xs, kp, q, us, bs)) -> Out(1n+m, l, two, b, xs, kp, q, vs, bs):
  match x:
    case (+ws, (go, more)):
      (ws, (Equal.trans(Maybe<&2, Me.St>, Lo.Loop.run(1n+Nat.add(m, q), Ma.V(Ma.Run()), Re.Loop(), Gr.U(l), vs, bs), Lo.Loop.run(Nat.add(m, q), Ma.V(Ma.Run()), Re.Loop(), Gr.U(l), us, bs), Lo.Loop.run(q, Ma.V(Ma.Run()), Re.Loop(), Gr.U(l), ws, bs), run, go), more))

def last(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +rest: Nat, +s: Nat, +kp: L.Sets(), +q: Nat, +vs: Xs(), +bs: Mm.Buffers, +e: U32, +i: {Nat.add(rest, Pa.Start(s)) == List.length(&2, U32, xs) : Nat}, +few: Li.Le(rest, 8n), +h: Li.Le(1n+s, 8n), +g: Li.Le(List.length(&2, U32, xs), 64n),
    +ep: Bt.Slot.is(bs, two, l, 47n, e), +sh: Bt.Shown(xs, 0n, bs, two, b, e), +a: Tu.At(vs, l, two, b, xs, Pa.Start(s), Gr.U(1n+s)), +hk: L.Has.all(kp, vs), +hn: L.Sets.not(kp, Bt.Read.vars())) -> Out(1n, l, two, b, xs, kp, q, vs, bs):
  +n = {8n+Pa.Start(s) : Nat}
  +t = Gr.U(1n+s)
  +sx = {K.le.trans(List.length(&2, U32, xs), 64n, 448n, g, {==}) : S.Small(List.length(&2, U32, xs))}
  +ws = turn.ws(q, l, two, b, xs, n, t, vs, bs, turn.of(q, l, two, b, xs, s, vs, bs, e, h, sx, ep, sh, a))
  out.of(l, two, b, xs, kp, q, vs, ws, bs, turn.run(q, l, two, b, xs, n, t, vs, bs, turn.of(q, l, two, b, xs, s, vs, bs, e, h, sx, ep, sh, a)),
    last.at(l, two, b, xs, n, t, ws, (%i : Li.Le(_, 8n+Pa.Start(s)); Li.lin([rest, Pa.Start(s)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{1n}}, {==}, (few, {==}))), turn.at(q, l, two, b, xs, n, t, vs, bs, turn.of(q, l, two, b, xs, s, vs, bs, e, h, sx, ep, sh, a))),
    turn.keeps(kp, q, l, two, b, xs, s, vs, bs, e, h, sx, ep, sh, a, hk, hn))

# rest: how many lanes are not read yet
def go(rest: Nat, +s: Nat, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +kp: L.Sets(), +q: Nat, +vs: Xs(), +bs: Mm.Buffers, +e: U32, +i: {Nat.add(rest, Pa.Start(s)) == List.length(&2, U32, xs) : Nat}, +h: Li.Le(1n+s, 8n), +g: Li.Le(List.length(&2, U32, xs), 64n), +ep: Bt.Slot.is(bs, two, l, 47n, e),
    +sh: Bt.Shown(xs, 0n, bs, two, b, e), +a: Tu.At(vs, l, two, b, xs, Pa.Start(s), Gr.U(1n+s)), +hk: L.Has.all(kp, vs), +hn: L.Sets.not(kp, Bt.Read.vars())) -> Out(Bt.Passes(rest), l, two, b, xs, kp, q, vs, bs):
  match rest:
    case 0n:
      last(l, two, b, xs, 0n, s, kp, q, vs, bs, e, i, {==}, h, g, ep, sh, a, hk, hn)
    case 1n:
      last(l, two, b, xs, 1n, s, kp, q, vs, bs, e, i, {==}, h, g, ep, sh, a, hk, hn)
    case 2n:
      last(l, two, b, xs, 2n, s, kp, q, vs, bs, e, i, {==}, h, g, ep, sh, a, hk, hn)
    case 3n:
      last(l, two, b, xs, 3n, s, kp, q, vs, bs, e, i, {==}, h, g, ep, sh, a, hk, hn)
    case 4n:
      last(l, two, b, xs, 4n, s, kp, q, vs, bs, e, i, {==}, h, g, ep, sh, a, hk, hn)
    case 5n:
      last(l, two, b, xs, 5n, s, kp, q, vs, bs, e, i, {==}, h, g, ep, sh, a, hk, hn)
    case 6n:
      last(l, two, b, xs, 6n, s, kp, q, vs, bs, e, i, {==}, h, g, ep, sh, a, hk, hn)
    case 7n:
      last(l, two, b, xs, 7n, s, kp, q, vs, bs, e, i, {==}, h, g, ep, sh, a, hk, hn)
    case 8n:
      last(l, two, b, xs, 8n, s, kp, q, vs, bs, e, i, {==}, h, g, ep, sh, a, hk, hn)
    case 8n+(1n+(+p)):
      +m = List.length(&2, U32, xs)
      +sx = {K.le.trans(m, 64n, 448n, g, {==}) : S.Small(m)}
      +c = {(%i : Li.Le(9n+Pa.Start(s), _); K.le.right(p, Pa.Start(s))) : Li.Le(9n+Pa.Start(s), m)}
      +k = Nat.add(Bt.Passes(1n+p), q)
      +n = {8n+Pa.Start(s) : Nat}
      +t = Gr.U(1n+s)
      +us = turn.ws(k, l, two, b, xs, n, t, vs, bs, turn.of(k, l, two, b, xs, s, vs, bs, e, h, sx, ep, sh, a))
      out.next(Bt.Passes(1n+p), l, two, b, xs, kp, q, vs, us, bs, turn.run(k, l, two, b, xs, n, t, vs, bs, turn.of(k, l, two, b, xs, s, vs, bs, e, h, sx, ep, sh, a)),
        go(1n+p, 1n+s, l, two, b, xs, kp, q, us, bs, e, Equal.trans(Nat, Nat.add(1n+p, 8n+Pa.Start(s)), Nat.add(8n+(1n+p), Pa.Start(s)), m, Re.shift(p, Pa.Start(s)), i), Re.stage.next(1n+s, K.le.trans(9n+Pa.Start(s), m, 64n, c, g)), g, ep, sh,
          Re.more.at(l, two, b, xs, s, us, K.le.lt(8n+Pa.Start(s), m, c), turn.at(k, l, two, b, xs, n, t, vs, bs, turn.of(k, l, two, b, xs, s, vs, bs, e, h, sx, ep, sh, a))), turn.keeps(kp, k, l, two, b, xs, s, vs, bs, e, h, sx, ep, sh, a, hk, hn), hn))

# The beginning
# -------------

def Start.keys() -> Xs():
  Con{G.J(), Bt.Read.vars()}

def Began(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +w: Nat, +u: Nat) -> Type:
  Sigma<Xs(), ws => {Me.Code.run(G.Group.slice(G.Board.begin()), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>} & Bt.Cleared(ws) & Bt.Vars.has(ws, G.J(), Gr.U(Nat.min(u, w))) & Bt.Vars.but(Start.keys(), vs, ws)>

def began.ws(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +w: Nat, +u: Nat, x: Began(vs, bs, l, w, u)) -> Xs():
  match x:
    case (+ws, (_, (_, (_, _)))):
      ws

def began.run(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +w: Nat, +u: Nat, x: Began(vs, bs, l, w, u)) -> {Me.Code.run(G.Group.slice(G.Board.begin()), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{began.ws(vs, bs, l, w, u, x), bs}} : Maybe<&2, Me.St>}:
  match x:
    case (+ws, (run, (_, (_, _)))):
      run

def began.has(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +w: Nat, +u: Nat, x: Began(vs, bs, l, w, u)) -> K.P2(Bt.Cleared(began.ws(vs, bs, l, w, u, x)), Bt.Vars.has(began.ws(vs, bs, l, w, u, x), G.J(), Gr.U(Nat.min(u, w)))):
  match x:
    case (+ws, (_, (c, (j, _)))):
      (c, j)

def began.keep(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +w: Nat, +u: Nat, x: Began(vs, bs, l, w, u), +i: U32, +v: U32, h: Bt.Vars.has(vs, i, v), g: {Bt.Numbers.has(Start.keys(), i) == False{} : Bool}) -> Bt.Vars.has(began.ws(vs, bs, l, w, u, x), i, v):
  match x:
    case (+ws, (_, (_, (_, but)))):
      L.keep.one(Start.keys(), vs, ws, i, v, but, h, g)

def Ready(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +w: Nat, +u: Nat) -> Data:
  K.P2(A.Yes(Nat.is_le(w, 64n)), K.P2(A.Yes(Nat.is_le(u, 64n)), K.P2(Bt.Knows(vs, bs, two, l, b, e), K.P2(Bt.Vars.has(vs, G.Vars(), Gr.U(w)), K.P2(Bt.Vars.has(vs, Ma.Run(), 1), Bt.Slot.is(bs, two, 0n, Nat.add(82n, A.One(b)), Gr.U(u)))))))

def began.of(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +w: Nat, +u: Nat, y: Ready(vs, bs, two, l, b, e, w, u)) -> Began(vs, bs, l, w, u):
  match y:
    case (hw, (hu, (kn, (vw, (ru, sl))))):
      Bg.begins()(vs)(bs)(two)(l)(b)(e)(w)(u)(hw)(hu)(kn)(vw)(ru)(sl)

def began.keeps(kp: L.Sets(), +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +w: Nat, +u: Nat, +y: Ready(vs, bs, two, l, b, e, w, u), hk: L.Has.all(kp, vs), hn: L.Sets.not(kp, Start.keys())) -> L.Has.all(kp, began.ws(vs, bs, l, w, u, began.of(vs, bs, two, l, b, e, w, u, y))):
  match kp hk hn:
    case Nil{} _ _:
      Unit{}
    case Con{L.Known{+i, +v}, +rest} Tuple{x, more} Tuple{z, mores}:
      (began.keep(vs, bs, l, w, u, began.of(vs, bs, two, l, b, e, w, u, y), i, v, x, z), began.keeps(rest, vs, bs, two, l, b, e, w, u, y, more, mores))

# what Bt.Knows says of the variables
def Where(+two: Nat, +l: Nat, +b: Bool) -> L.Sets():
  [L.Known{G.Me(), Gr.U(l)}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, L.Known{Ma.Two(), Gr.U(two)}, L.Known{G.Bank(), Me.Bit(b)}]

def knows(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +r: L.Room(vs), +ep: Bt.Slot.is(bs, two, l, 47n, e), h: L.Has.all(Where(two, l, b), vs)) -> Bt.Knows(vs, bs, two, l, b, e):
  match h:
    case (me, (ba, (re, (tw, (bk, _))))):
      (r, (me, (ba, (re, (tw, (bk, ep))))))

def first.of(+ws: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +xs: Xs(), +m: Nat, +kn: Bt.Knows(ws, bs, two, l, b, e), +en: {List.length(&2, U32, xs) == m : Nat}, c: K.P2(Bt.Cleared(ws), Bt.Vars.has(ws, G.J(), Gr.U(m)))) -> Tu.At(ws, l, two, b, xs, Pa.Start(0n), Gr.U(1n)):
  match c:
    case Tuple{+cl, +j}:
      Re.at.first(ws, bs, two, l, b, e, xs, kn, cl, (%Equal.sym(Nat, List.length(&2, U32, xs), m, en) : Bt.Vars.has(ws, G.J(), Gr.U(_)); j))

# THE BOARD IS READ. xs: what the lanes that count show
def Board(+xs: Xs(), +l: Nat, +two: Nat, +b: Bool, +kp: L.Sets(), +q: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, Xs(), us => K.P2({Me.Code.run(G.Group.slice(G.Board.begin()), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{us, bs}} : Maybe<&2, Me.St>}, Out(Bt.Passes(List.length(&2, U32, xs)), l, two, b, xs, kp, q, us, bs))>

def board.on(+xs: Xs(), +l: Nat, +two: Nat, +b: Bool, +e: U32, +w: Nat, +u: Nat, +kp: L.Sets(), +q: Nat, +vs: Xs(), +bs: Mm.Buffers, +y: Ready(vs, bs, two, l, b, e, w, u), +r: L.Room(vs), +wh: L.Has.all(Where(two, l, b), vs), +ep: Bt.Slot.is(bs, two, l, 47n, e), +en: {List.length(&2, U32, xs) == Nat.min(u, w) : Nat}, +g: Li.Le(List.length(&2, U32, xs), 64n), +sh: Bt.Shown(xs, 0n, bs, two, b, e),
    +hk: L.Has.all(kp, vs), +hb: L.Sets.not(kp, Start.keys()), +hn: L.Sets.not(kp, Bt.Read.vars())) -> Board(xs, l, two, b, kp, q, vs, bs):
  +us = began.ws(vs, bs, l, w, u, began.of(vs, bs, two, l, b, e, w, u, y))
  +run = began.run(vs, bs, l, w, u, began.of(vs, bs, two, l, b, e, w, u, y))
  +ru = Ro.room(G.Group.slice(G.Board.begin()), Gr.U(l), 0, 0, vs, bs, us, bs, r, run)
  +kn = knows(us, bs, two, l, b, e, ru, ep, began.keeps(Where(two, l, b), vs, bs, two, l, b, e, w, u, y, wh, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))
  (us, (run, go(List.length(&2, U32, xs), 0n, l, two, b, xs, kp, q, us, bs, e, K.add.zero(List.length(&2, U32, xs)), {==}, g, ep, sh, first.of(us, bs, two, l, b, e, xs, Nat.min(u, w), kn, en, began.has(vs, bs, l, w, u, began.of(vs, bs, two, l, b, e, w, u, y))), began.keeps(kp, vs, bs, two, l, b, e, w, u, y, hk, hb), hn)))
