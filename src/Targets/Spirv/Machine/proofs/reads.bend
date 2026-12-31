import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./assign.bend as A
import ./board_text.bend as Bt
import ./columns.bend as C
import ./search.bend as S
import ./lets.bend as L
import ./find.bend as F
import ./finds.bend as Fs
import ./places.bend as P
import ./words_board.bend as Wb
import ./pass.bend as Pa
import ./turns_board.bend as Tu

# A lane reads the whole board
# ============================

def Xs() -> Data:
  List<&2, U32>

# The loop
# --------

def Body(+a: Sh.Code, +b: Sh.Code, +c: Sh.Code) -> Sh.Code:
  Sh.Code.if{G.V(G.Stage()), Sh.Code.if{Ma.Lt(G.V(G.Stage()), G.K(9)), a, b, Ma.End()}, c, Ma.End()}

def Decide() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(9)), G.Group.decide(), Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(12)), G.Learn.pass(), G.Park.pass(), Ma.End()}, Ma.End()}

def slice.body(+a: Sh.Code, +b: Sh.Code, +c: Sh.Code) -> {Body(G.Group.slice(a), G.Group.slice(b), G.Group.slice(c)) == G.Group.slice(Body(a, b, c)) : Sh.Code}:
  {==}

def Loop() -> Sh.Code:
  G.Group.slice(G.Group.pass())

def loop.is() -> {Body(Tu.Pass(), G.Group.slice(Decide()), G.Group.slice(G.Group.turn())) == Loop() : Sh.Code}:
  %Equal.sym(Sh.Code, Tu.Pass(), G.Group.slice(G.Board.pass()), Tu.pass.is()) : {Body(_, G.Group.slice(Decide()), G.Group.slice(G.Group.turn())) == Loop() : Sh.Code}
  slice.body(G.Board.pass(), Decide(), G.Group.turn())

def Stage.ok(s: Nat) -> Data:
  K.P2({U32.is_ne(Gr.U(1n+s), 0) == True{} : Bool}, {U32.is_lt(Gr.U(1n+s), 9) == True{} : Bool})

def stage.ok(s: Nat, h: Li.Le(1n+s, 8n)) -> Stage.ok(s):
  match s:
    case 0n:
      ({==}, {==})
    case 1n:
      ({==}, {==})
    case 2n:
      ({==}, {==})
    case 3n:
      ({==}, {==})
    case 4n:
      ({==}, {==})
    case 5n:
      ({==}, {==})
    case 6n:
      ({==}, {==})
    case 7n:
      ({==}, {==})
    case 8n+(+p):
      K.ff(Stage.ok(8n+p), h)

# in the stages 1 to 8 the body is a pass
def body.pass(+b: Sh.Code, +c: Sh.Code, +n: U32, +s: Nat, +vs: Xs(), +bs: Mm.Buffers, +r: L.Room(vs), +st: Bt.Vars.has(vs, G.Stage(), Gr.U(1n+s)), o: Stage.ok(s)) -> {Me.Code.run(Body(Tu.Pass(), b, c), n, 0, 0, vs, bs) == Me.Code.run(Tu.Pass(), n, 0, 0, vs, bs) : Maybe<&2, Me.St>}:
  match o:
    case (+o1, +o2):
      +t = Gr.U(1n+s)
      +us : L.Sets() = [L.Known{G.Stage(), t}]
      +a = Tu.Pass()
      %L.selfs(us, vs, (st, Unit{})) : {Me.Code.run(Body(a, b, c), n, 0, 0, _, bs) == Me.Code.run(a, n, 0, 0, _, bs) : Maybe<&2, Me.St>}
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Body(a, b, c), n, 0, 0, L.Puts(us, vs), bs), Me.Code.run(Sh.Code.if{Ma.Lt(G.V(G.Stage()), G.K(9)), a, b, Ma.End()}, n, 0, 0, L.Puts(us, vs), bs), Me.Code.run(a, n, 0, 0, L.Puts(us, vs), bs),
        L.if(G.V(G.Stage()), Sh.Code.if{Ma.Lt(G.V(G.Stage()), G.K(9)), a, b, Ma.End()}, c, n, us, vs, bs, t, True{}, r, {==}, {==}, o1),
        L.if(Ma.Lt(G.V(G.Stage()), G.K(9)), a, b, n, us, vs, bs, Me.Bit(U32.is_lt(t, 9)), True{}, r, {==}, {==}, Equal.trans(Bool, U32.is_ne(Me.Bit(U32.is_lt(t, 9)), 0), U32.is_lt(t, 9), True{}, L.bit.ne(U32.is_lt(t, 9)), o2)))

# a turn of a loop that goes on
def loop.step(+k: Nat, +b: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +ru: Bt.Vars.has(vs, Ma.Run(), 1), +go: {Me.Code.run(b, n, 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) ->
    {Lo.Loop.run(1n+k, Ma.V(Ma.Run()), b, n, vs, bs) == Lo.Loop.run(k, Ma.V(Ma.Run()), b, n, ws, cs) : Maybe<&2, Me.St>}:
  +end = Lo.Loop.run(k, Ma.V(Ma.Run()), b, n, ws, cs)
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{1}, ru) :
    {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, bs), us => ds => Lo.Loop.run(k, Ma.V(Ma.Run()), b, n, us, ds)), Some{Me.St{vs, bs}})) == end : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(b, n, 0, 0, vs, bs), Some{Me.St{ws, cs}}, go) : {Me.St.then(_, us => ds => Lo.Loop.run(k, Ma.V(Ma.Run()), b, n, us, ds)) == end : Maybe<&2, Me.St>}
  {==}

# All passes
# ----------

def Out(+b: Sh.Code, +m: Nat, +l: Nat, +xs: Xs(), +q: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Type:
  Sigma<Xs(), ws => Bt.Board.read(ws, xs) & Bt.Vars.has(ws, G.Stage(), 9) & Bt.Vars.has(ws, G.T2(), Bt.Pages(xs, 0)) & Bt.Vars.has(ws, G.U0(), Bt.Full(xs, 0)) & Bt.Vars.but(Bt.Read.vars(), vs, ws) &
    {Lo.Loop.run(Nat.add(m, q), Ma.V(Ma.Run()), b, Gr.U(l), vs, bs) == Lo.Loop.run(q, Ma.V(Ma.Run()), b, Gr.U(l), ws, bs) : Maybe<&2, Me.St>}>

# all lanes are behind it
def Ends(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ys: Xs()) -> L.Sets():
  L.And.more([L.Known{G.T2(), Bt.Pages(ys, 0)}, L.Known{G.U0(), Bt.Full(ys, 0)}, L.Known{G.Stage(), 9}, L.Known{G.FL(), C.Col(0n, ys)}, L.Known{G.FH(), C.Col(0n, Bt.After(32n, ys))}, L.Known{G.OL(), C.Col(2n, ys)}, L.Known{G.OH(), C.Col(2n, Bt.After(32n, ys))},
    L.Known{G.PL(), C.Col(3n, ys)}, L.Known{G.PH(), C.Col(3n, Bt.After(32n, ys))}, L.Known{G.QL(), C.Col(4n, ys)}, L.Known{G.QH(), C.Col(4n, Bt.After(32n, ys))}], Tu.Fixed(l, two, b, xs))

def whole.is(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +n: Nat, +vs: Xs(), kn: L.Has.all(Tu.Known(l, two, b, xs, n, 9), vs)) -> L.Has.all(Ends(l, two, b, xs, A.First(n, xs)), vs):
  kn

def whole(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +n: Nat, +t: U32, +vs: Xs(), +h: Li.Le(List.length(&2, U32, xs), n), kn: L.Has.all(Tu.Known(l, two, b, xs, n, Tu.Next(n, t, xs)), vs)) -> L.Has.all(Ends(l, two, b, xs, xs), vs):
  %S.first.all(n, xs, h) : L.Has.all(Ends(l, two, b, xs, _), vs)
  +nine = {Equal.cong(Bool, U32, x => Me.Pick(Me.Bit(x), U32.add(t, 1), 9), Nat.is_lt(n, List.length(&2, U32, xs)), False{}, No.nle(List.length(&2, U32, xs), n, h)) : {Tu.Next(n, t, xs) == 9 : U32}}
  whole.is(l, two, b, xs, n, vs, (%nine : L.Has.all(Tu.Known(l, two, b, xs, n, _), vs); kn))

def out.last(+b: Sh.Code, +l: Nat, +two: Nat, +bk: Bool, +xs: Xs(), +q: Nat, +vs: Xs(), +ws: Xs(), +bs: Mm.Buffers, +r: L.Room(ws), +kn: L.Has.all(Ends(l, two, bk, xs, xs), ws), but: Bt.Vars.but(Bt.Read.vars(), vs, ws),
    run: {Lo.Loop.run(1n+q, Ma.V(Ma.Run()), b, Gr.U(l), vs, bs) == Lo.Loop.run(q, Ma.V(Ma.Run()), b, Gr.U(l), ws, bs) : Maybe<&2, Me.St>}) -> Out(b, 1n, l, xs, q, vs, bs):
  +us = Ends(l, two, bk, xs, xs)
  (ws, ((L.got(us, ws, G.J(), Gr.U(List.length(&2, U32, xs)), r, {==}, kn, {==}), ((L.got(us, ws, G.FL(), C.Col(0n, xs), r, {==}, kn, {==}), L.got(us, ws, G.FH(), C.Col(0n, Bt.After(32n, xs)), r, {==}, kn, {==})),
    ((L.got(us, ws, G.OL(), C.Col(2n, xs), r, {==}, kn, {==}), L.got(us, ws, G.OH(), C.Col(2n, Bt.After(32n, xs)), r, {==}, kn, {==})), ((L.got(us, ws, G.PL(), C.Col(3n, xs), r, {==}, kn, {==}), L.got(us, ws, G.PH(), C.Col(3n, Bt.After(32n, xs)), r, {==}, kn, {==})),
      (L.got(us, ws, G.QL(), C.Col(4n, xs), r, {==}, kn, {==}), L.got(us, ws, G.QH(), C.Col(4n, Bt.After(32n, xs)), r, {==}, kn, {==})))))),
    (L.got(us, ws, G.Stage(), 9, r, {==}, kn, {==}), (L.got(us, ws, G.T2(), Bt.Pages(xs, 0), r, {==}, kn, {==}), (L.got(us, ws, G.U0(), Bt.Full(xs, 0), r, {==}, kn, {==}), (but, run))))))

def out.next(+b: Sh.Code, +m: Nat, +l: Nat, +xs: Xs(), +q: Nat, +vs: Xs(), +us: Xs(), +bs: Mm.Buffers, but: Bt.Vars.but(Bt.Read.vars(), vs, us),
    +run: {Lo.Loop.run(1n+Nat.add(m, q), Ma.V(Ma.Run()), b, Gr.U(l), vs, bs) == Lo.Loop.run(Nat.add(m, q), Ma.V(Ma.Run()), b, Gr.U(l), us, bs) : Maybe<&2, Me.St>}, o: Out(b, m, l, xs, q, us, bs)) -> Out(b, 1n+m, l, xs, q, vs, bs):
  match o:
    case (+ws, (a, (c, (d, (e, (more, go)))))):
      (ws, (a, (c, (d, (e, (L.but.trans(Bt.Read.vars(), vs, us, ws, but, more), Equal.trans(Maybe<&2, Me.St>, Lo.Loop.run(1n+Nat.add(m, q), Ma.V(Ma.Run()), b, Gr.U(l), vs, bs), Lo.Loop.run(Nat.add(m, q), Ma.V(Ma.Run()), b, Gr.U(l), us, bs), Lo.Loop.run(q, Ma.V(Ma.Run()), b, Gr.U(l), ws, bs), run, go)))))))

# a pass as a turn of the loop
def Turn(+k: Nat, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +n: Nat, +t: U32, +vs: Xs(), +bs: Mm.Buffers) -> Type:
  Sigma<Xs(), ws => {Lo.Loop.run(1n+k, Ma.V(Ma.Run()), Loop(), Gr.U(l), vs, bs) == Lo.Loop.run(k, Ma.V(Ma.Run()), Loop(), Gr.U(l), ws, bs) : Maybe<&2, Me.St>} & Tu.At(ws, l, two, b, xs, n, Tu.Next(n, t, xs)) & Bt.Vars.but(Bt.Read.vars(), vs, ws)>

def turn.of(+k: Nat, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +s: Nat, +vs: Xs(), +bs: Mm.Buffers, +h: Li.Le(1n+s, 8n), +r: L.Room(vs), +kn: L.Has.all(Tu.Known(l, two, b, xs, Pa.Start(s), Gr.U(1n+s)), vs), p: Tu.Passed(l, two, b, xs, 8n+Pa.Start(s), Gr.U(1n+s), vs, bs)) ->
    Turn(k, l, two, b, xs, 8n+Pa.Start(s), Gr.U(1n+s), vs, bs):
  match p:
    case (+ws, (+run, (at, but))):
      +us = Tu.Known(l, two, b, xs, Pa.Start(s), Gr.U(1n+s))
      +d = G.Group.slice(Decide())
      +c = G.Group.slice(G.Group.turn())
      (ws, ((%loop.is() : {Lo.Loop.run(1n+k, Ma.V(Ma.Run()), _, Gr.U(l), vs, bs) == Lo.Loop.run(k, Ma.V(Ma.Run()), _, Gr.U(l), ws, bs) : Maybe<&2, Me.St>};
        loop.step(k, Body(Tu.Pass(), d, c), Gr.U(l), vs, bs, ws, bs, L.got(us, vs, Ma.Run(), 1, r, {==}, kn, {==}),
          Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Body(Tu.Pass(), d, c), Gr.U(l), 0, 0, vs, bs), Me.Code.run(Tu.Pass(), Gr.U(l), 0, 0, vs, bs), Some{Me.St{ws, bs}}, body.pass(d, c, Gr.U(l), s, vs, bs, r, L.got(us, vs, G.Stage(), Gr.U(1n+s), r, {==}, kn, {==}), stage.ok(s, h)), run))), (at, but)))

def turn(+k: Nat, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +s: Nat, +vs: Xs(), +bs: Mm.Buffers, +e: U32, +h: Li.Le(1n+s, 8n), +sx: S.Small(List.length(&2, U32, xs)), +ep: Bt.Slot.is(bs, two, l, 47n, e), +sh: Bt.Shown(xs, 0n, bs, two, b, e),
    a: Tu.At(vs, l, two, b, xs, Pa.Start(s), Gr.U(1n+s))) -> Turn(k, l, two, b, xs, 8n+Pa.Start(s), Gr.U(1n+s), vs, bs):
  match a:
    case (+r, +kn):
      turn.of(k, l, two, b, xs, s, vs, bs, h, r, kn, Tu.pass(l, two, b, xs, s, vs, bs, e, h, sx, ep, sh, (r, kn)))

def last.of(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +q: Nat, +n: Nat, +t: U32, +vs: Xs(), +bs: Mm.Buffers, +h: Li.Le(List.length(&2, U32, xs), n), w: Turn(q, l, two, b, xs, n, t, vs, bs)) -> Out(Loop(), 1n, l, xs, q, vs, bs):
  match w:
    case (+ws, (run, ((r, kn), but))):
      out.last(Loop(), l, two, b, xs, q, vs, ws, bs, r, whole(l, two, b, xs, n, t, ws, h, kn), but, run)

def one.more(+k: Nat) -> {U32.add(Gr.U(k), 1) == Gr.U(1n+k) : U32}:
  %K.add.comm(k, 1n) : {U32.add(Gr.U(k), 1) == Gr.U(_) : U32}
  Equal.sym(U32, Gr.U(Nat.add(k, 1n)), U32.add(Gr.U(k), Gr.U(1n)), Gr.nat(k, 1n))

# the stage after a pass that is not the last one
def more.at(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +s: Nat, +ws: Xs(), +h: {Nat.is_lt(8n+Pa.Start(s), List.length(&2, U32, xs)) == True{} : Bool}, a: Tu.At(ws, l, two, b, xs, 8n+Pa.Start(s), Tu.Next(8n+Pa.Start(s), Gr.U(1n+s), xs))) -> Tu.At(ws, l, two, b, xs, Pa.Start(1n+s), Gr.U(2n+s)):
  %Equal.trans(U32, Tu.Next(8n+Pa.Start(s), Gr.U(1n+s), xs), U32.add(Gr.U(1n+s), 1), Gr.U(2n+s), Equal.cong(Bool, U32, x => Me.Pick(Me.Bit(x), U32.add(Gr.U(1n+s), 1), 9), Nat.is_lt(8n+Pa.Start(s), List.length(&2, U32, xs)), True{}, h), one.more(1n+s)) :
    Tu.At(ws, l, two, b, xs, 8n+Pa.Start(s), _)
  a

def stage.next(s: Nat, h: Li.Le(1n+Pa.Start(s), 64n)) -> Li.Le(1n+s, 8n):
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
      K.ff(Li.Le(9n+p, 8n), h)

def next.of(+p: Nat, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +q: Nat, +s: Nat, +vs: Xs(), +bs: Mm.Buffers, +h: {Nat.is_lt(8n+Pa.Start(s), List.length(&2, U32, xs)) == True{} : Bool}, w: Turn(Nat.add(Bt.Passes(1n+p), q), l, two, b, xs, 8n+Pa.Start(s), Gr.U(1n+s), vs, bs),
    next: @+us: Xs() -> Tu.At(us, l, two, b, xs, Pa.Start(1n+s), Gr.U(2n+s)) -> Out(Loop(), Bt.Passes(1n+p), l, xs, q, us, bs)) -> Out(Loop(), 1n+Bt.Passes(1n+p), l, xs, q, vs, bs):
  match w:
    case (+us, (run, (at, but))):
      out.next(Loop(), Bt.Passes(1n+p), l, xs, q, vs, us, bs, but, run, next(us)(more.at(l, two, b, xs, s, us, h, at)))

def last(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +q: Nat, +rest: Nat, +s: Nat, +vs: Xs(), +bs: Mm.Buffers, +e: U32, +i: {Nat.add(rest, Pa.Start(s)) == List.length(&2, U32, xs) : Nat}, +few: Li.Le(rest, 8n), +h: Li.Le(1n+s, 8n), +g: Li.Le(List.length(&2, U32, xs), 64n),
    +ep: Bt.Slot.is(bs, two, l, 47n, e), +sh: Bt.Shown(xs, 0n, bs, two, b, e), a: Tu.At(vs, l, two, b, xs, Pa.Start(s), Gr.U(1n+s))) -> Out(Loop(), 1n, l, xs, q, vs, bs):
  last.of(l, two, b, xs, q, 8n+Pa.Start(s), Gr.U(1n+s), vs, bs,
    (%i : Li.Le(_, 8n+Pa.Start(s)); Li.lin([rest, Pa.Start(s)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{1n}}, {==}, (few, {==}))),
    turn(q, l, two, b, xs, s, vs, bs, e, h, K.le.trans(List.length(&2, U32, xs), 64n, 448n, g, {==}), ep, sh, a))

def shift(+p: Nat, +c: Nat) -> {Nat.add(1n+p, 8n+c) == Nat.add(8n+(1n+p), c) : Nat}:
  Li.lineq([p, c], Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{9n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==})

# rest: how many lanes are not read yet
def go(rest: Nat, +s: Nat, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +q: Nat, +vs: Xs(), +bs: Mm.Buffers, +e: U32, +i: {Nat.add(rest, Pa.Start(s)) == List.length(&2, U32, xs) : Nat}, +h: Li.Le(1n+s, 8n), +g: Li.Le(List.length(&2, U32, xs), 64n), +ep: Bt.Slot.is(bs, two, l, 47n, e),
    +sh: Bt.Shown(xs, 0n, bs, two, b, e), a: Tu.At(vs, l, two, b, xs, Pa.Start(s), Gr.U(1n+s))) -> Out(Loop(), Bt.Passes(rest), l, xs, q, vs, bs):
  match rest:
    case 0n:
      last(l, two, b, xs, q, 0n, s, vs, bs, e, i, {==}, h, g, ep, sh, a)
    case 1n:
      last(l, two, b, xs, q, 1n, s, vs, bs, e, i, {==}, h, g, ep, sh, a)
    case 2n:
      last(l, two, b, xs, q, 2n, s, vs, bs, e, i, {==}, h, g, ep, sh, a)
    case 3n:
      last(l, two, b, xs, q, 3n, s, vs, bs, e, i, {==}, h, g, ep, sh, a)
    case 4n:
      last(l, two, b, xs, q, 4n, s, vs, bs, e, i, {==}, h, g, ep, sh, a)
    case 5n:
      last(l, two, b, xs, q, 5n, s, vs, bs, e, i, {==}, h, g, ep, sh, a)
    case 6n:
      last(l, two, b, xs, q, 6n, s, vs, bs, e, i, {==}, h, g, ep, sh, a)
    case 7n:
      last(l, two, b, xs, q, 7n, s, vs, bs, e, i, {==}, h, g, ep, sh, a)
    case 8n:
      last(l, two, b, xs, q, 8n, s, vs, bs, e, i, {==}, h, g, ep, sh, a)
    case 8n+(1n+(+p)):
      +m = List.length(&2, U32, xs)
      +sx = {K.le.trans(m, 64n, 448n, g, {==}) : S.Small(m)}
      +c = {(%i : Li.Le(9n+Pa.Start(s), _); K.le.right(p, Pa.Start(s))) : Li.Le(9n+Pa.Start(s), m)}
      next.of(p, l, two, b, xs, q, s, vs, bs, K.le.lt(8n+Pa.Start(s), m, c), turn(Nat.add(Bt.Passes(1n+p), q), l, two, b, xs, s, vs, bs, e, h, sx, ep, sh, a),
        +us => a1 => go(1n+p, 1n+s, l, two, b, xs, q, us, bs, e, Equal.trans(Nat, Nat.add(1n+p, 8n+Pa.Start(s)), Nat.add(8n+(1n+p), Pa.Start(s)), m, shift(p, Pa.Start(s)), i), stage.next(1n+s, K.le.trans(9n+Pa.Start(s), m, 64n, c, g)), g, ep, sh, a1))

# The statement
# -------------

# before the first pass nothing is read
def at.first(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +xs: Xs(), k: Bt.Knows(vs, bs, two, l, b, e), c: Bt.Cleared(vs), j: Bt.Vars.has(vs, G.J(), Gr.U(List.length(&2, U32, xs)))) -> Tu.At(vs, l, two, b, xs, Pa.Start(0n), Gr.U(1n)):
  match k c:
    case Tuple{r, (_, (ba, (re, (tw, (bk, _)))))} Tuple{(t2, (u0, st)), (fl, (fh, (ol, (oh, (pl, (ph, (ql, (qh, ru))))))))}:
      (r, (t2, (u0, (st, (fl, (fh, (ol, (oh, (pl, (ph, (ql, (qh, (j, (ba, (re, (tw, (bk, (ru, Unit{}))))))))))))))))))

def epoch(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, k: Bt.Knows(vs, bs, two, l, b, e)) -> Bt.Slot.is(bs, two, l, 47n, e):
  match k:
    case (_, (_, (_, (_, (_, (_, s)))))):
      s

def reads() -> Bt.Reads():
  +vs => +bs => +two => +l => +b => +e => +xs => +q => +g => +k => c => j => +sh =>
    go(List.length(&2, U32, xs), 0n, l, two, b, xs, q, vs, bs, e, K.add.zero(List.length(&2, U32, xs)), {==}, g, epoch(vs, bs, two, l, b, e, k), sh, at.first(vs, bs, two, l, b, e, xs, k, c, j))
