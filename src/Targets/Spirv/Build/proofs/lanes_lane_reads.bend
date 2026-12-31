import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/pass.bend as Pa
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/columns.bend as C
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/search.bend as S
import ../../Machine/proofs/turns_board.bend as Tu
import ./lanes_lane.bend as La

# A lane reads the boards, pass by pass
# =====================================
#
# Bt.Reads says what the loop has after all passes. The laws of a lane (./lanes_lane.bend) join single passes, and what the lane knew before it still knows: here both are said, and all is data.

def Xs() -> Data:
  List<&2, U32>

def Len(+vs: Xs(), +ws: Xs()) -> Data:
  {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}

# what the lane has read. kn: what it knew before
def Read(+vs: Xs(), +ws: Xs(), +xs: Xs(), +kn: L.Sets()) -> Data:
  Gc.And(Gc.And(L.Room(ws), Len(vs, ws)), Gc.And(L.Has.all(kn, ws), Gc.And(Bt.Board.read(ws, xs), Gc.And(Bt.Vars.has(ws, G.Stage(), 9), Gc.And(Bt.Vars.has(ws, G.T2(), Bt.Pages(xs, 0)), Bt.Vars.has(ws, G.U0(), Bt.Full(xs, 0)))))))

# STATEMENT. kn speaks of no variable that a pass sets
def Law() -> Type:
  @+vs: Xs() -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+b: Bool -> @+e: U32 -> @+xs: Xs() -> @+kn: L.Sets() -> Gc.Le(List.length(&2, U32, xs), 64n) -> Bt.Knows(vs, bs, two, l, b, e) -> Bt.Cleared(vs) -> Bt.Vars.has(vs, G.J(), Gr.U(List.length(&2, U32, xs))) -> Bt.Shown(xs, 0n, bs, two, b, e) ->
    L.Has.all(kn, vs) -> L.Sets.not(kn, Bt.Read.vars()) -> Hp.Ex(Nat, j => Hp.Ex(Xs(), ws => Gc.And(La.Passes(j, Gr.U(l), Me.St{vs, bs}, Me.St{ws, bs}), Read(vs, ws, xs, kn))))

# One pass
# --------

def Run(+l: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  Me.Code.run(Re.Loop(), Gr.U(l), 0, 0, vs, bs)

def St.vars(s: Me.St) -> Xs():
  match s:
    case Me.St{vs, _}:
      vs

# a run has one end
def same(+m: Maybe<&2, Me.St>, +us: Xs(), +ws: Xs(), +bs: Mm.Buffers, a: {m == Some{Me.St{us, bs}} : Maybe<&2, Me.St>}, b: {m == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}) -> {us == ws : Xs()}:
  Equal.cong(Me.St, Xs(), s => St.vars(s), Me.St{us, bs}, Me.St{ws, bs}, K.some.inj(Me.St, Me.St{us, bs}, Me.St{ws, bs}, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{us, bs}}, m, Some{Me.St{ws, bs}}, Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{us, bs}}, a), b)))

def Is.pass(+l: Nat, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs()) -> Data:
  {Me.Code.run(Tu.Pass(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}

def one.of(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +n: Nat, +t: U32, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +i: U32, +x: U32, +run: Is.pass(l, vs, bs, ws), +h: Bt.Vars.has(vs, i, x), +no: {Bt.Numbers.has(Bt.Read.vars(), i) == False{} : Bool}, p: Tu.Passed(l, two, b, xs, n, t, vs, bs)) -> Bt.Vars.has(ws, i, x):
  match p:
    case (+us, (go, (_, but))):
      %same(Me.Code.run(Tu.Pass(), Gr.U(l), 0, 0, vs, bs), us, ws, bs, go, run) : Bt.Vars.has(_, i, x)
      L.keep.one(Bt.Read.vars(), vs, us, i, x, but, h, no)

# what the lane knew it knows after a pass
def keeps(kn: L.Sets(), +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +s: Nat, +vs: Xs(), +bs: Mm.Buffers, +e: U32, +ws: Xs(), +h: Li.Le(1n+s, 8n), +sx: S.Small(List.length(&2, U32, xs)), +ep: Bt.Slot.is(bs, two, l, 47n, e), +sh: Bt.Shown(xs, 0n, bs, two, b, e), +a: Tu.At(vs, l, two, b, xs, Pa.Start(s), Gr.U(1n+s)),
    +run: Is.pass(l, vs, bs, ws), k: L.Has.all(kn, vs), n: L.Sets.not(kn, Bt.Read.vars())) -> L.Has.all(kn, ws):
  match kn k n:
    case Nil{} _ _:
      Unit{}
    case Con{L.Known{+i, +x}, +rest} Tuple{k0, k1} Tuple{n0, n1}:
      (one.of(l, two, b, xs, 8n+Pa.Start(s), Gr.U(1n+s), vs, bs, ws, i, x, run, k0, n0, Tu.pass(l, two, b, xs, s, vs, bs, e, h, sx, ep, sh, a)), keeps(rest, l, two, b, xs, s, vs, bs, e, ws, h, sx, ep, sh, a, run, k1, n1))

# the pass as one of the loop
def Step(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +s: Nat, +vs: Xs(), +bs: Mm.Buffers, +kn: L.Sets()) -> Data:
  Hp.Ex(Xs(), ws => Gc.And(La.Pass(Gr.U(l), Me.St{vs, bs}, Me.St{ws, bs}), Gc.And(Tu.At(ws, l, two, b, xs, 8n+Pa.Start(s), Tu.Next(8n+Pa.Start(s), Gr.U(1n+s), xs)), Gc.And(L.Has.all(kn, ws), Len(vs, ws)))))

def loop.run(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +s: Nat, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +h: Li.Le(1n+s, 8n), +r: L.Room(vs), +kk: L.Has.all(Tu.Known(l, two, b, xs, Pa.Start(s), Gr.U(1n+s)), vs), +run: Is.pass(l, vs, bs, ws)) -> {Run(l, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}:
  +us = Tu.Known(l, two, b, xs, Pa.Start(s), Gr.U(1n+s))
  +d = G.Group.slice(Re.Decide())
  +c = G.Group.slice(G.Group.turn())
  %Re.loop.is() : {Me.Code.run(_, Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Re.Body(Tu.Pass(), d, c), Gr.U(l), 0, 0, vs, bs), Me.Code.run(Tu.Pass(), Gr.U(l), 0, 0, vs, bs), Some{Me.St{ws, bs}}, Re.body.pass(d, c, Gr.U(l), s, vs, bs, r, L.got(us, vs, G.Stage(), Gr.U(1n+s), r, {==}, kk, {==}), Re.stage.ok(s, h)), run)

def pass.at(+l: Nat, +vs: Xs(), +ws: Xs(), +bs: Mm.Buffers, +one: Bt.Vars.has(vs, Ma.Run(), 1), +go: {Run(l, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}) -> La.Pass(Gr.U(l), Me.St{vs, bs}, Me.St{ws, bs}):
  ((1, (one, {==})), go)

def len.at(+l: Nat, +vs: Xs(), +ws: Xs(), +bs: Mm.Buffers, +run: Is.pass(l, vs, bs, ws)) -> Len(vs, ws):
  Le.lens(G.Board.pass(), {==})(Gr.U(l))(vs)(bs)(ws)(bs)(run)

def step.of(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +s: Nat, +vs: Xs(), +bs: Mm.Buffers, +e: U32, +kn: L.Sets(), +h: Li.Le(1n+s, 8n), +sx: S.Small(List.length(&2, U32, xs)), +ep: Bt.Slot.is(bs, two, l, 47n, e), +sh: Bt.Shown(xs, 0n, bs, two, b, e), +r: L.Room(vs), +kk: L.Has.all(Tu.Known(l, two, b, xs, Pa.Start(s), Gr.U(1n+s)), vs),
    +k: L.Has.all(kn, vs), +n: L.Sets.not(kn, Bt.Read.vars()), p: Tu.Passed(l, two, b, xs, 8n+Pa.Start(s), Gr.U(1n+s), vs, bs)) -> Step(l, two, b, xs, s, vs, bs, kn):
  match p:
    case (+ws, (+run, (at, _))):
      +go = loop.run(l, two, b, xs, s, vs, bs, ws, h, r, kk, run)
      (ws, (pass.at(l, vs, ws, bs, L.got(Tu.Known(l, two, b, xs, Pa.Start(s), Gr.U(1n+s)), vs, Ma.Run(), 1, r, {==}, kk, {==}), go), (at, (keeps(kn, l, two, b, xs, s, vs, bs, e, ws, h, sx, ep, sh, (r, kk), run, k, n), len.at(l, vs, ws, bs, run)))))

def step(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +s: Nat, +vs: Xs(), +bs: Mm.Buffers, +e: U32, +kn: L.Sets(), +h: Li.Le(1n+s, 8n), +sx: S.Small(List.length(&2, U32, xs)), +ep: Bt.Slot.is(bs, two, l, 47n, e), +sh: Bt.Shown(xs, 0n, bs, two, b, e), a: Tu.At(vs, l, two, b, xs, Pa.Start(s), Gr.U(1n+s)),
    +k: L.Has.all(kn, vs), +n: L.Sets.not(kn, Bt.Read.vars())) -> Step(l, two, b, xs, s, vs, bs, kn):
  match a:
    case (+r, +kk):
      step.of(l, two, b, xs, s, vs, bs, e, kn, h, sx, ep, sh, r, kk, k, n, Tu.pass(l, two, b, xs, s, vs, bs, e, h, sx, ep, sh, (r, kk)))

# All passes
# ----------

def Out(+l: Nat, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +kn: L.Sets()) -> Data:
  Hp.Ex(Nat, j => Hp.Ex(Xs(), ws => Gc.And(La.Passes(j, Gr.U(l), Me.St{vs, bs}, Me.St{ws, bs}), Read(vs, ws, xs, kn))))

def read.of(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +vs: Xs(), +ws: Xs(), +kn: L.Sets(), +r: L.Room(ws), +n: Len(vs, ws), +k: L.Has.all(kn, ws), +kk: L.Has.all(Re.Ends(l, two, b, xs, xs), ws)) -> Read(vs, ws, xs, kn):
  +us = Re.Ends(l, two, b, xs, xs)
  ((r, n), (k, ((L.got(us, ws, G.J(), Gr.U(List.length(&2, U32, xs)), r, {==}, kk, {==}), ((L.got(us, ws, G.FL(), C.Col(0n, xs), r, {==}, kk, {==}), L.got(us, ws, G.FH(), C.Col(0n, Bt.After(32n, xs)), r, {==}, kk, {==})),
    ((L.got(us, ws, G.OL(), C.Col(2n, xs), r, {==}, kk, {==}), L.got(us, ws, G.OH(), C.Col(2n, Bt.After(32n, xs)), r, {==}, kk, {==})), ((L.got(us, ws, G.PL(), C.Col(3n, xs), r, {==}, kk, {==}), L.got(us, ws, G.PH(), C.Col(3n, Bt.After(32n, xs)), r, {==}, kk, {==})),
      (L.got(us, ws, G.QL(), C.Col(4n, xs), r, {==}, kk, {==}), L.got(us, ws, G.QH(), C.Col(4n, Bt.After(32n, xs)), r, {==}, kk, {==})))))),
        (L.got(us, ws, G.Stage(), 9, r, {==}, kk, {==}), (L.got(us, ws, G.T2(), Bt.Pages(xs, 0), r, {==}, kk, {==}), L.got(us, ws, G.U0(), Bt.Full(xs, 0), r, {==}, kk, {==}))))))

def last(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +s: Nat, +vs: Xs(), +bs: Mm.Buffers, +kn: L.Sets(), +h: Li.Le(List.length(&2, U32, xs), 8n+Pa.Start(s)), w: Step(l, two, b, xs, s, vs, bs, kn)) -> Out(l, xs, vs, bs, kn):
  match w:
    case (+ws, (go, ((+r, kk), (+k, n)))):
      (1n, (ws, ((Me.St{ws, bs}, (go, {==})), read.of(l, two, b, xs, vs, ws, kn, r, n, k, Re.whole(l, two, b, xs, 8n+Pa.Start(s), Gr.U(1n+s), ws, h, kk)))))

def len.trans(+vs: Xs(), +us: Xs(), +ws: Xs(), +a: Len(vs, us), +xs: Xs(), +kn: L.Sets(), h: Read(us, ws, xs, kn)) -> Read(vs, ws, xs, kn):
  match h:
    case ((r, n), more):
      ((r, Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, us), List.length(&2, U32, vs), n, a)), more)

def first(+l: Nat, +vs: Xs(), +us: Xs(), +bs: Mm.Buffers, +xs: Xs(), +kn: L.Sets(), go: La.Pass(Gr.U(l), Me.St{vs, bs}, Me.St{us, bs}), +a: Len(vs, us), o: Out(l, xs, us, bs, kn)) -> Out(l, xs, vs, bs, kn):
  match o:
    case (+j, (+ws, (ps, h))):
      (1n+j, (ws, ((Me.St{us, bs}, (go, ps)), len.trans(vs, us, ws, a, xs, kn, h))))

def next(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +s: Nat, +vs: Xs(), +bs: Mm.Buffers, +kn: L.Sets(), +c: {Nat.is_lt(8n+Pa.Start(s), List.length(&2, U32, xs)) == True{} : Bool}, w: Step(l, two, b, xs, s, vs, bs, kn),
    more: @+us: Xs() -> Tu.At(us, l, two, b, xs, Pa.Start(1n+s), Gr.U(2n+s)) -> L.Has.all(kn, us) -> Out(l, xs, us, bs, kn)) -> Out(l, xs, vs, bs, kn):
  match w:
    case (+us, (go, (at, (k, n)))):
      first(l, vs, us, bs, xs, kn, go, n, more(us)(Re.more.at(l, two, b, xs, s, us, c, at))(k))

def end(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +rest: Nat, +s: Nat, +vs: Xs(), +bs: Mm.Buffers, +e: U32, +kn: L.Sets(), +i: {Nat.add(rest, Pa.Start(s)) == List.length(&2, U32, xs) : Nat}, +few: Li.Le(rest, 8n), +h: Li.Le(1n+s, 8n), +g: Li.Le(List.length(&2, U32, xs), 64n), +ep: Bt.Slot.is(bs, two, l, 47n, e), +sh: Bt.Shown(xs, 0n, bs, two, b, e),
    +a: Tu.At(vs, l, two, b, xs, Pa.Start(s), Gr.U(1n+s)), +k: L.Has.all(kn, vs), +n: L.Sets.not(kn, Bt.Read.vars())) -> Out(l, xs, vs, bs, kn):
  last(l, two, b, xs, s, vs, bs, kn, (%i : Li.Le(_, 8n+Pa.Start(s)); Li.lin([rest, Pa.Start(s)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{1n}}, {==}, (few, {==}))),
    step(l, two, b, xs, s, vs, bs, e, kn, h, K.le.trans(List.length(&2, U32, xs), 64n, 448n, g, {==}), ep, sh, a, k, n))

# rest: how many lanes are not read yet
def go(rest: Nat, +s: Nat, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +e: U32, +kn: L.Sets(), +i: {Nat.add(rest, Pa.Start(s)) == List.length(&2, U32, xs) : Nat}, +h: Li.Le(1n+s, 8n), +g: Li.Le(List.length(&2, U32, xs), 64n), +ep: Bt.Slot.is(bs, two, l, 47n, e), +sh: Bt.Shown(xs, 0n, bs, two, b, e),
    +a: Tu.At(vs, l, two, b, xs, Pa.Start(s), Gr.U(1n+s)), +k: L.Has.all(kn, vs), +n: L.Sets.not(kn, Bt.Read.vars())) -> Out(l, xs, vs, bs, kn):
  match rest:
    case 0n:
      end(l, two, b, xs, 0n, s, vs, bs, e, kn, i, {==}, h, g, ep, sh, a, k, n)
    case 1n:
      end(l, two, b, xs, 1n, s, vs, bs, e, kn, i, {==}, h, g, ep, sh, a, k, n)
    case 2n:
      end(l, two, b, xs, 2n, s, vs, bs, e, kn, i, {==}, h, g, ep, sh, a, k, n)
    case 3n:
      end(l, two, b, xs, 3n, s, vs, bs, e, kn, i, {==}, h, g, ep, sh, a, k, n)
    case 4n:
      end(l, two, b, xs, 4n, s, vs, bs, e, kn, i, {==}, h, g, ep, sh, a, k, n)
    case 5n:
      end(l, two, b, xs, 5n, s, vs, bs, e, kn, i, {==}, h, g, ep, sh, a, k, n)
    case 6n:
      end(l, two, b, xs, 6n, s, vs, bs, e, kn, i, {==}, h, g, ep, sh, a, k, n)
    case 7n:
      end(l, two, b, xs, 7n, s, vs, bs, e, kn, i, {==}, h, g, ep, sh, a, k, n)
    case 8n:
      end(l, two, b, xs, 8n, s, vs, bs, e, kn, i, {==}, h, g, ep, sh, a, k, n)
    case 8n+(1n+(+p)):
      +m = List.length(&2, U32, xs)
      +sx = {K.le.trans(m, 64n, 448n, g, {==}) : S.Small(m)}
      +c = {(%i : Li.Le(9n+Pa.Start(s), _); K.le.right(p, Pa.Start(s))) : Li.Le(9n+Pa.Start(s), m)}
      next(l, two, b, xs, s, vs, bs, kn, K.le.lt(8n+Pa.Start(s), m, c), step(l, two, b, xs, s, vs, bs, e, kn, h, sx, ep, sh, a, k, n),
        +us => +a1 => +k1 => go(1n+p, 1n+s, l, two, b, xs, us, bs, e, kn, Equal.trans(Nat, Nat.add(1n+p, 8n+Pa.Start(s)), Nat.add(8n+(1n+p), Pa.Start(s)), m, Re.shift(p, Pa.Start(s)), i), Re.stage.next(1n+s, K.le.trans(9n+Pa.Start(s), m, 64n, c, g)), g, ep, sh, a1, k1, n))

def reads() -> Law():
  +vs => +bs => +two => +l => +b => +e => +xs => +kn => +g => +kw => +c => +j => +sh => +k => +n =>
    go(List.length(&2, U32, xs), 0n, l, two, b, xs, vs, bs, e, kn, K.add.zero(List.length(&2, U32, xs)), {==}, g, Re.epoch(vs, bs, two, l, b, e, kw), sh, Re.at.first(vs, bs, two, l, b, e, xs, kw, c, j), k, n)
